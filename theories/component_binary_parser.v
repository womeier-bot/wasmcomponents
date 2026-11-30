(** Strict, ordered component binary parsing for the synchronous scalar subset.
    Unsupported syntax is an error; no declaration is replaced by a placeholder.
    Rust: wasm-tools@cdc92a8/crates/wasmparser/src/readers/component/
    Spec: component-model@9a183e5/design/mvp/Binary.md *)
From Stdlib Require Import String List NArith ZArith.
From compcert Require Import Integers.
From Wasm Require Import datatypes binary_format_parser pp utf8.
From wasmcomponents Require Import component_ast.
Import ListNotations.
Open Scope N_scope.
Open Scope string_scope.
Open Scope N_scope.

Definition component_result (A : Type) : Type := A + string.
Definition component_ok {A} (x : A) : component_result A := inl x.
Definition component_err {A} (msg : string) : component_result A := inr msg.
Definition parser (A : Type) := list byte -> option (A * list byte).
Definition bind {A B} (p : parser A) (f : A -> parser B) : parser B :=
  fun bs => match p bs with Some (x, rest) => f x rest | None => None end.
Definition pure {A} (x : A) : parser A := fun bs => Some (x, bs).
Notation "'letp' x ':=' p 'in' q" := (bind p (fun x => q))
  (at level 200, x pattern, p at level 100, q at level 200).

(** u32 LEB128: reject overflow in the fifth byte, including overlong encodings.
    Non-minimal but in-range encodings remain legal.
    Rust: wasmparser/src/binary_reader.rs *)
Fixpoint parse_u32leb_aux (fuel : nat) (shift acc : N) : parser N :=
  fun bs =>
    match fuel, bs with
    | S fuel', b :: rest =>
        let v := Z.to_N (Byte.unsigned b) in
        if (N.eqb shift 28 && N.leb 16 v)%bool then None else
        let acc' := acc + N.shiftl (v mod 128) shift in
        if v <? 128 then Some (acc', rest)
        else parse_u32leb_aux fuel' (shift + 7) acc' rest
    | _, _ => None
    end.
Definition parse_u32leb : parser N := parse_u32leb_aux 5 0 0.
Definition parse_byte : parser N :=
  fun bs => match bs with
  | b :: rest => Some (Z.to_N (Byte.unsigned b), rest)
  | [] => None end.
Definition expect (n : N) : parser unit :=
  letp b := parse_byte in fun rest =>
    if N.eqb b n then Some (tt, rest) else None.
Definition split_bytes (n : N) (bs : list byte) :=
  if Nat.leb (N.to_nat n) (List.length bs)
  then Some (List.firstn (N.to_nat n) bs, List.skipn (N.to_nat n) bs)
  else None.

(** Vectors are bounded by remaining bytes before recursion. Every element
    parser used here consumes at least one byte, so huge truncated counts fail
    without allocating a count-sized list. *)
Fixpoint parse_items {A} (p : parser A) (n : nat) : parser (list A) :=
  match n with
  | O => pure []
  | S n' => letp x := p in letp xs := parse_items p n' in pure (x :: xs)
  end.
Definition parse_vector {A} (p : parser A) : parser (list A) :=
  letp count := parse_u32leb in fun bs =>
    if Nat.leb (N.to_nat count) (List.length bs)
    then parse_items p (N.to_nat count) bs else None.

(** Names use WasmCert's UTF-8 validity predicate.
    Rust: wasmparser/src/binary_reader.rs#read_string *)
Definition parse_string : parser string :=
  letp len := parse_u32leb in
  letp bytes := split_bytes len in
  fun rest =>
    let chars := List.map byte_of_compcert_byte bytes in
    if utf8_valid chars then Some (String.string_of_list_byte chars, rest) else None.

(** Discriminated external names accept both historical discriminants, as does
    the pinned upstream reader. *)
Definition parse_extern_name : parser string :=
  letp tag := parse_byte in
  if (N.eqb tag 0 || N.eqb tag 1)%bool then parse_string else fun _ => None.

Definition parse_core_sort : parser sort :=
  letp b := parse_byte in
  match b with
  | 0 => pure SortCoreFunc | 1 => pure SortCoreTable
  | 2 => pure SortCoreMemory | 3 => pure SortCoreGlobal
  | _ => fun _ => None end.
Definition parse_component_sort : parser sort :=
  letp b := parse_byte in
  match b with
  | 0 => letp _ := expect 17 in pure SortCoreModule
  | 1 => pure SortFunc | 2 => pure SortValue | 3 => pure SortType
  | 4 => pure SortComponent | 5 => pure SortInstance
  | _ => fun _ => None end.
Definition parse_core_arg : parser (string * N) :=
  letp name := parse_string in letp _ := expect 18 in
  letp idx := parse_u32leb in pure (name, idx).
Definition parse_core_export : parser (string * sort * N) :=
  letp name := parse_string in letp kind := parse_core_sort in
  letp idx := parse_u32leb in pure (name, kind, idx).
Definition parse_component_arg : parser (string * sort * N) :=
  letp name := parse_string in letp kind := parse_component_sort in
  letp idx := parse_u32leb in pure (name, kind, idx).
Definition parse_instance_export : parser (string * sort * N) :=
  letp name := parse_extern_name in letp kind := parse_component_sort in
  letp idx := parse_u32leb in pure (name, kind, idx).
Definition parse_core_instance : parser core_instance :=
  letp tag := parse_byte in
  match tag with
  | 0 => letp idx := parse_u32leb in
         letp args := parse_vector parse_core_arg in pure (CoreInstantiate idx args)
  | 1 => letp es := parse_vector parse_core_export in pure (CoreFromExports es)
  | _ => fun _ => None end.
Definition parse_instance : parser instance :=
  letp tag := parse_byte in
  match tag with
  | 0 => letp idx := parse_u32leb in
         letp args := parse_vector parse_component_arg in pure (ComponentInstantiate idx args)
  | 1 => letp es := parse_vector parse_instance_export in pure (ComponentFromExports es)
  | _ => fun _ => None end.

(** Alias sort interpretation depends on its target (core, component, outer).
    Rust: wasmparser/src/readers/component/aliases.rs *)
Definition parse_alias : parser alias :=
  letp b := parse_byte in
  letp second := (if N.eqb b 0 then parse_byte else pure 256) in
  letp target := parse_byte in
  let kind :=
    match b, second, target with
    | 0, 0, 1 => Some SortCoreFunc | 0, 1, 1 => Some SortCoreTable
    | 0, 2, 1 => Some SortCoreMemory | 0, 3, 1 => Some SortCoreGlobal
    | 0, 17, 0 => Some SortCoreModule
    | 1, _, 0 => Some SortFunc | 2, _, 0 => Some SortValue
    | 3, _, 0 => Some SortType | 4, _, 0 => Some SortComponent
    | 5, _, 0 => Some SortInstance
    | 0, 16, 2 => Some SortCoreType | 0, 17, 2 => Some SortCoreModule
    | 3, _, 2 => Some SortType | 4, _, 2 => Some SortComponent
    | _, _, _ => None end in
  match kind with
  | None => fun _ => None
  | Some k =>
      letp idx := parse_u32leb in
      match target with
      | 0 => letp name := parse_string in pure (AliasExport k idx name)
      | 1 => letp name := parse_string in pure (AliasCoreExport k idx name)
      | 2 => letp item := parse_u32leb in pure (AliasOuter k idx item)
      | _ => fun _ => None end
  end.

(** Initial type subset: synchronous functions, primitive and small indexed
    value types, and enum/result definitions used by the CertiRocq boundary.
    Rust: wasmparser/src/readers/component/types.rs *)
Definition parse_valtype : parser component_valtype :=
  letp tag := parse_byte in
  match tag with
  | 127 => pure CVBool | 126 => pure CVS8 | 125 => pure CVU8
  | 124 => pure CVS16 | 123 => pure CVU16 | 122 => pure CVS32
  | 121 => pure CVU32 | 120 => pure CVS64 | 119 => pure CVU64
  | 118 => pure CVF32 | 117 => pure CVF64 | 116 => pure CVChar
   | 115 => pure CVString
   (* Single-byte, nonnegative s33 type index. Multi-byte indices outside
      this initial profile are rejected rather than mistaken for primitives. *)
   | _ => if N.ltb tag 64 then pure (CVIndex tag) else fun _ => None end.
Definition parse_param : parser (string * component_valtype) :=
  letp name := parse_string in letp t := parse_valtype in pure (name, t).
Definition parse_results : parser (list (string * component_valtype)) :=
  letp tag := parse_byte in
  match tag with
  | 0 => letp t := parse_valtype in pure [("", t)]
  | 1 => letp _ := expect 0 in pure []
  | _ => fun _ => None end.
Definition parse_optional_valtype : parser (option component_valtype) :=
  letp tag := parse_byte in match tag with
  | 0 => pure None | 1 => letp t := parse_valtype in pure (Some t)
  | _ => fun _ => None end.
Definition parse_defined_type (tag : N) : parser component_type :=
  match tag with
  | 109 => letp cases := parse_vector parse_string in pure (CTDefined (CVEnum cases))
  | 106 => letp ok := parse_optional_valtype in letp err := parse_optional_valtype in
           pure (CTDefined (CVResult ok err))
  | _ => fun _ => None end.
Definition parse_instance_type_member : parser component_typedef :=
  letp tag := parse_byte in match tag with
  | 1 => letp kind := parse_byte in letp t := parse_defined_type kind in
         pure (CTDDefine t)
  | 4 => letp name := parse_extern_name in letp _ := expect 3 in
         letp _ := expect 0 in letp idx := parse_u32leb in pure (CTDExportEq name idx)
  | _ => fun _ => None end.
Definition parse_component_type : parser component_type :=
  letp tag := parse_byte in match tag with
  | 66 => letp members := parse_vector parse_instance_type_member in pure (CTInstance members)
  | 64 =>
  letp params := parse_vector parse_param in letp results := parse_results in
  pure (CTFunc {| cf_params := params; cf_results := results |})
  | _ => parse_defined_type tag end.
Definition parse_typeref : parser component_typeref :=
  letp kind := parse_component_sort in
  match kind with
  | SortCoreModule | SortFunc | SortInstance | SortComponent =>
       letp idx := parse_u32leb in pure (CTR kind idx)
  | SortType => letp _ := expect 0 in letp idx := parse_u32leb in pure (CTR SortType idx)
  | _ => fun _ => None end.
Definition parse_import : parser import :=
  letp name := parse_extern_name in letp t := parse_typeref in pure (name, t).
Definition parse_export : parser export :=
  letp name := parse_extern_name in letp kind := parse_component_sort in
  letp idx := parse_u32leb in letp tag := parse_byte in
  match tag with
  | 0 => pure (name, kind, idx, None)
  | 1 => letp t := parse_typeref in pure (name, kind, idx, Some t)
  | _ => fun _ => None end.
Definition parse_canonopt : parser canonopt :=
  letp tag := parse_byte in
  match tag with
  | 0 => pure (CanonOptStringEncoding StringEncodingUtf8)
  | 1 => pure (CanonOptStringEncoding StringEncodingUtf16)
  | 2 => pure (CanonOptStringEncoding StringEncodingCompactUtf16)
  | 3 => letp idx := parse_u32leb in pure (CanonOptMemory idx)
  | 4 => letp idx := parse_u32leb in pure (CanonOptRealloc idx)
  | 5 => letp idx := parse_u32leb in pure (CanonOptPostReturn idx)
  | _ => fun _ => None end.
Definition parse_canon : parser canon :=
  letp tag := parse_byte in
  match tag with
  | 0 => letp _ := expect 0 in letp idx := parse_u32leb in
         letp opts := parse_vector parse_canonopt in
         letp t := parse_u32leb in pure (CanonLift idx opts t)
  | 1 => letp _ := expect 0 in letp idx := parse_u32leb in
         letp opts := parse_vector parse_canonopt in pure (CanonLower idx opts)
  | 2 => letp idx := parse_u32leb in pure (CanonResourceNew idx)
  | 3 => letp idx := parse_u32leb in pure (CanonResourceDrop idx)
  | 4 => letp idx := parse_u32leb in pure (CanonResourceRep idx)
  | _ => fun _ => None end.
Definition parse_start : parser start :=
  letp f := parse_u32leb in letp args := parse_vector parse_u32leb in
  letp results := parse_u32leb in
  pure {| start_func := f; start_args := args; start_results := results |}.

(** A section must be consumed completely. *)
Definition finish {A} (p : parser A) (bs : list byte) : component_result A :=
  match p bs with
  | Some (x, []) => inl x
  | _ => inr "malformed or unsupported component declaration"
  end.
Definition parse_preamble (bs : list byte) : component_result (list byte) :=
  match parse_items parse_byte 8 bs with
  | Some ([0;97;115;109;13;0;1;0], rest) => inl rest
  | _ => inr "invalid preamble: expected 00 61 73 6d 0d 00 01 00" end.

(** Recursive section traversal preserves interleaving, which determines all
    component index spaces. Nested components share the byte-derived fuel.
    Core type definitions are deliberately unsupported until their module-type
    syntax can be represented faithfully. *)
Fixpoint parse_sections_aux (fuel : nat) (bs : list byte)
  (seen_start : bool) : component_result (list component_decl) :=
  match bs, fuel with
  | [], _ => inl []
  | _, O => inr "component parser fuel exhausted"
  | sid :: tail, S fuel' =>
      match parse_u32leb tail with
      | None => inr "malformed u32 LEB128 section length"
      | Some (len, after_len) =>
        match split_bytes len after_len with
        | None => inr "section length exceeds remaining bytes"
        | Some (payload, rest) =>
          let tag := Z.to_N (Byte.unsigned sid) in
          let parsed :=
            match tag with
            | 0 => match finish parse_string payload with
                   | inl _ => inl []
                   | inr _ =>
                     (* Custom data follows the name, so only the name must parse. *)
                     match parse_string payload with
                     | Some _ => inl [] | None => inr "malformed custom section" end
                   end
            | 1 => match run (List.map byte_of_compcert_byte payload) (fun _ => parse_module) with
                   | Some m => inl [DeclCoreModule m]
                   | None => inr "malformed core module" end
            | 2 => finish (letp xs := parse_vector parse_core_instance in
                           pure (List.map DeclCoreInstance xs)) payload
            | 4 => match parse_preamble payload with
                   | inr e => inr e
                   | inl inner => match parse_sections_aux fuel' inner false with
                     | inl ds => inl [DeclComponent (Build_component ds)]
                     | inr e => inr e end end
            | 5 => finish (letp xs := parse_vector parse_instance in pure (List.map DeclInstance xs)) payload
            | 6 => finish (letp xs := parse_vector parse_alias in pure (List.map DeclAlias xs)) payload
            | 7 => finish (letp xs := parse_vector parse_component_type in pure (List.map DeclType xs)) payload
            | 8 => finish (letp xs := parse_vector parse_canon in pure (List.map DeclCanon xs)) payload
            | 9 => if seen_start then inr "duplicate component start" else
                   finish (letp s := parse_start in pure [DeclStart s]) payload
            | 10 => finish (letp xs := parse_vector parse_import in pure (List.map DeclImport xs)) payload
            | 11 => finish (letp xs := parse_vector parse_export in pure (List.map DeclExport xs)) payload
            | _ => inr "unsupported component section" end in
          match parsed with
          | inr e => inr e
          | inl ds => match parse_sections_aux fuel' rest (seen_start || N.eqb tag 9)%bool with
                     | inr e => inr e | inl more => inl (ds ++ more)%list end
          end
        end
      end
  end.
Definition run_parse_component (bs : list byte) : component_result component :=
  match parse_preamble bs with
  | inr e => inr e
  | inl rest => match parse_sections_aux (List.length rest) rest false with
                | inl ds => inl (Build_component ds) | inr e => inr e end
  end.
Definition run_parse_component_str (s : string) : component_result component :=
  run_parse_component (List.map compcert_byte_of_byte (String.list_byte_of_string s)).
