(** Concrete binary -> parsed declarations -> instantiated WasmCert store.
    Spec: component-model/design/mvp/{Explainer,CanonicalABI}.md *)
From Stdlib Require Import String List NArith ZArith Lia.
From Wasm Require Import datatypes numerics operations opsem.
From Wasm Require Import interpreter_ctx.
From wasmcomponents Require Import component_ast component_binary_parser component_execution component_execution_proofs.
From wasmcomponents.examples Require Import caller_provider_binary.
Import ListNotations.
Open Scope string_scope.
Open Scope N_scope.

Definition caller_provider : component :=
  Eval vm_compute in
    match run_parse_component caller_provider_bytes with
    | inl c => c | inr _ => Build_component [] end.
Example binary_parses :
  run_parse_component caller_provider_bytes = inl caller_provider.
Proof. vm_compute. reflexivity. Qed.
Definition caller_provider_instance :=
  Eval vm_compute in instantiate_component 100 caller_provider.
Example binary_instantiates : caller_provider_instance <> None.
Proof. discriminate. Qed.
Example reject_out_of_range :
  run_component_export 100 caller_provider "run" [4294967296;1] = None.
Proof. vm_compute. reflexivity. Qed.
Example reject_wrong_arity :
  run_component_export 100 caller_provider "run" [1] = None.
Proof. vm_compute. reflexivity. Qed.

(** Expose the actual instantiated store for the symbolic execution lemma.
    The successful-instantiation theorem above rules out the fallback case. *)
Definition caller_provider_store :=
  match caller_provider_instance with
  | Some (s,_) => s | None => empty_component_store end.
Definition caller_provider_run :=
  match caller_provider_instance with
  | Some (_,es) => named "run" es | None => None end.
Example concrete_call_path :
  List.length caller_provider_store.(s_funcs) = 3%nat /\
  option_map scalar_address caller_provider_run = Some 2.
Proof. vm_compute. split; reflexivity. Qed.

(** Closures are projected from the store produced by parsing/instantiating the
    reference binary, not reconstructed from a second hand-written program. *)
Definition concrete_inst (addr : N) : moduleinst :=
  match lookup_N caller_provider_store.(s_funcs) addr with
  | Some (FC_func_native _ inst _) => inst | _ => empty_moduleinst end.
Definition concrete_code (addr : N) : module_func :=
  match lookup_N caller_provider_store.(s_funcs) addr with
  | Some (FC_func_native _ _ code) => code
  | _ => Build_module_func 0 [] [] end.
Definition pair_type := Tf [T_num T_i32;T_num T_i32] [T_num T_i32].
Lemma concrete_lookup addr :
  (addr = 0 \/ addr = 1 \/ addr = 2) ->
  lookup_N caller_provider_store.(s_funcs) addr =
    Some (FC_func_native pair_type (concrete_inst addr) (concrete_code addr)).
Proof. intros H; destruct H as [H|[H|H]]; subst addr; vm_compute; reflexivity. Qed.

Lemma provider_call (a b : i32) f :
  core_steps caller_provider_store f
    (v_to_e_list [VAL_num (VAL_int32 a);VAL_num (VAL_int32 b)] ++ [AI_invoke 0])%list
    (v_to_e_list [VAL_num (VAL_int32 (Wasm_int.Int32.isub a b))]).
Proof.
  eapply native_call_composition with
    (inst := concrete_inst 0) (code := concrete_code 0)
    (ts1 := [T_num T_i32;T_num T_i32]) (ts2 := [T_num T_i32]).
  - apply concrete_lookup. auto.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - change (core_steps caller_provider_store
      (Build_frame [VAL_num (VAL_int32 a);VAL_num (VAL_int32 b)] (concrete_inst 0))
      [AI_basic (BI_local_get 0);AI_basic (BI_local_get 1);
       AI_basic (BI_binop T_i32 (Binop_i BOI_sub))]
      (v_to_e_list [VAL_num (VAL_int32 (Wasm_int.Int32.isub a b))])).
    eapply core_steps_trans; [apply load_pair |].
    apply core_steps_one. apply r_simple.
    apply rs_binop_success; reflexivity.
Qed.

(** Universal arithmetic statement, including unsigned wraparound. *)
Lemma lift_subtraction a b :
  a < 4294967296 -> b < 4294967296 ->
  lift_u32 (VAL_num (VAL_int32 (Wasm_int.Int32.isub
    (Wasm_int.Int32.repr (Z.of_N a)) (Wasm_int.Int32.repr (Z.of_N b))))) =
  Some (Z.to_N ((Z.of_N a - Z.of_N b) mod 4294967296)).
Proof.
  intros Ha Hb.
  unfold lift_u32, Wasm_int.Int32.isub, Wasm_int.Int32.sub.
  rewrite Wasm_int.Int32.unsigned_repr_eq.
  rewrite !Wasm_int.Int32.unsigned_repr.
  - reflexivity.
  - change (0 <= Z.of_N b <= 4294967295)%Z. lia.
  - change (0 <= Z.of_N a <= 4294967295)%Z. lia.
Qed.

Lemma lowered_provider_call (a b : i32) f :
  core_steps caller_provider_store f
    (v_to_e_list [VAL_num (VAL_int32 a);VAL_num (VAL_int32 b)] ++ [AI_invoke 1])%list
    (v_to_e_list [VAL_num (VAL_int32 (Wasm_int.Int32.isub a b))]).
Proof.
  eapply native_call_composition with
    (inst := concrete_inst 1) (code := concrete_code 1)
    (ts1 := [T_num T_i32;T_num T_i32]) (ts2 := [T_num T_i32]).
  - apply concrete_lookup. auto.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - change (core_steps caller_provider_store
      (Build_frame [VAL_num (VAL_int32 a);VAL_num (VAL_int32 b)] (concrete_inst 1))
      (to_e_list [BI_local_get 0;BI_local_get 1;BI_call 0])
      (v_to_e_list [VAL_num (VAL_int32 (Wasm_int.Int32.isub a b))])).
    eapply forward_pair_body with (addr := 0).
    + reflexivity.
    + intros. apply provider_call.
Qed.

(** This is a statement about WasmCert execution, not an abstract equation
    assigned to an imported function. The middle function is the canonical
    lower trampoline, and the provider/forwarder are parsed original modules. *)
Lemma caller_provider_core (a b : i32) :
  core_steps caller_provider_store empty_frame
    [AI_basic (BI_const_num (VAL_int32 a));
     AI_basic (BI_const_num (VAL_int32 b)); AI_invoke 2]
  [AI_basic (BI_const_num (VAL_int32 (Wasm_int.Int32.isub a b)))].
Proof.
  change (core_steps caller_provider_store empty_frame
    (v_to_e_list [VAL_num (VAL_int32 a);VAL_num (VAL_int32 b)] ++ [AI_invoke 2])%list
    (v_to_e_list [VAL_num (VAL_int32 (Wasm_int.Int32.isub a b))])).
  eapply native_call_composition with
    (inst := concrete_inst 2) (code := concrete_code 2)
    (ts1 := [T_num T_i32;T_num T_i32]) (ts2 := [T_num T_i32]).
  - apply concrete_lookup. auto.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - change (core_steps caller_provider_store
      (Build_frame [VAL_num (VAL_int32 a);VAL_num (VAL_int32 b)] (concrete_inst 2))
      (to_e_list [BI_local_get 0;BI_local_get 1;BI_call 0])
      (v_to_e_list [VAL_num (VAL_int32 (Wasm_int.Int32.isub a b))])).
    eapply forward_pair_body with (addr := 1).
    + reflexivity.
    + intros. apply lowered_provider_call.
Qed.

Theorem caller_provider_correct a b :
  a < 4294967296 -> b < 4294967296 ->
  scalar_export_reduces caller_provider "run" [a;b]
    [Z.to_N ((Z.of_N a - Z.of_N b) mod 4294967296)].
Proof.
  intros Ha Hb.
  let instance := (eval vm_compute in caller_provider_instance) in
  assert (Hinstance : instantiate_component 100 caller_provider = instance).
  { vm_compute. reflexivity. }
  unfold scalar_export_reduces.
  eexists caller_provider_store, _, _,
    [VAL_num (VAL_int32 (Wasm_int.Int32.repr (Z.of_N a)));
     VAL_num (VAL_int32 (Wasm_int.Int32.repr (Z.of_N b)))],
    [VAL_num (VAL_int32 (Wasm_int.Int32.isub
      (Wasm_int.Int32.repr (Z.of_N a)) (Wasm_int.Int32.repr (Z.of_N b))))].
  split; [exact Hinstance |].
  split; [reflexivity |].
  split; [reflexivity |].
  split; [reflexivity |].
  split.
  - unfold traverse, lower_u32.
    rewrite (proj2 (N.ltb_lt _ _) Ha), (proj2 (N.ltb_lt _ _) Hb).
    reflexivity.
  - split.
    + apply caller_provider_core.
    + unfold traverse. rewrite lift_subtraction by assumption. reflexivity.
Qed.

Print Assumptions caller_provider_correct.

(** A fixed fuel budget suffices for every pair of i32 bit patterns. Projecting
    step certificates avoids normalizing opaque correctness proofs. Arithmetic
    is kept symbolic; this is not enumeration of a finite test set. *)
Lemma caller_provider_executor_core (a b : i32) :
  run_multi_step_raw no_host_call_correct tt 100 caller_provider_store empty_frame
    [AI_basic (BI_const_num (VAL_int32 a));
     AI_basic (BI_const_num (VAL_int32 b)); AI_invoke 2] =
  inr [VAL_num (VAL_int32 (Wasm_int.Int32.isub a b))].
Proof.
  remember (Wasm_int.Int32.isub a b) as result eqn:Hresult.
  let initial := (eval vm_compute in
    (proj1_sig (interp_cfg_of_wasm (caller_provider_store,
      (empty_frame, [AI_basic (BI_const_num (VAL_int32 a));
                    AI_basic (BI_const_num (VAL_int32 b)); AI_invoke 2]))))) in
  change (run_multi_step_ctx no_host_call_correct 100 tt initial 0 =
    inr [VAL_num (VAL_int32 result)]).
  repeat (
    rewrite scalar_interpreter_unfold;
    match goal with
    | |- context [scalar_interpreter_tick ?hs ?cfg ?depth] =>
        let focus := (eval cbn in (snd cfg)) in
        lazymatch focus with
        | Some (AI_basic (BI_binop T_i32 (Binop_i BOI_sub))) =>
            let step := (eval lazy -[Wasm_int.Int32.sub Wasm_int.Int32.isub] in
              (scalar_interpreter_tick hs cfg depth)) in
            change (scalar_interpreter_tick hs cfg depth) with step;
            fold (Wasm_int.Int32.isub a b); rewrite <- Hresult
        | _ =>
            let step := (eval vm_compute in (scalar_interpreter_tick hs cfg depth)) in
            change (scalar_interpreter_tick hs cfg depth) with step
        end
    end;
    cbn -[run_multi_step_ctx]).
  reflexivity.
Qed.

(** The actual executor returns the same result as the operational theorem,
    including wraparound, with an explicit sufficient fuel budget. *)
Theorem caller_provider_executor_correct a b :
  a < 4294967296 -> b < 4294967296 ->
  run_component_export 100 caller_provider "run" [a;b] =
    Some [Z.to_N ((Z.of_N a - Z.of_N b) mod 4294967296)].
Proof.
  intros Ha Hb.
  unfold run_component_export.
  let f := (eval vm_compute in caller_provider_run) in
  lazymatch f with
  | Some ?func =>
      change (invoke_scalar 100 caller_provider_store func [a;b] =
        Some [Z.to_N ((Z.of_N a - Z.of_N b) mod 4294967296)])
  end.
  unfold invoke_scalar.
  cbn [scalar_signature cf_params List.length Nat.eqb].
  cbn [traverse].
  unfold lower_u32.
  rewrite (proj2 (N.ltb_lt _ _) Ha), (proj2 (N.ltb_lt _ _) Hb).
  cbn [obind scalar_address v_to_e_list v_to_e List.app].
  cbv [v_to_e_list seq.map v_to_e List.app].
  rewrite caller_provider_executor_core.
  cbn [scalar_signature cf_results List.length Nat.eqb traverse].
  rewrite lift_subtraction by assumption. reflexivity.
Qed.

Print Assumptions caller_provider_executor_correct.

(** The public binary executor parses and executes the reference artifact. *)
Theorem caller_provider_binary_executor_correct a b :
  a < 4294967296 -> b < 4294967296 ->
  run_component_binary 100
    (String.string_of_list_byte (List.map byte_of_compcert_byte caller_provider_bytes))
    "run" [a;b] =
    Some [Z.to_N ((Z.of_N a - Z.of_N b) mod 4294967296)].
Proof.
  intros Ha Hb.
  assert (Hparse :
    run_parse_component_str
      (String.string_of_list_byte (List.map byte_of_compcert_byte caller_provider_bytes)) =
    inl caller_provider).
  { vm_compute. reflexivity. }
  unfold run_component_binary. rewrite Hparse.
  apply caller_provider_executor_correct; assumption.
Qed.

(** Explicit binary-to-interaction corollary: the parsed artifact, not just a
    separate AST, has the proved behavior. *)
Theorem caller_provider_binary_correct a b :
  a < 4294967296 -> b < 4294967296 ->
  exists c,
    run_parse_component caller_provider_bytes = inl c /\
    scalar_export_reduces c "run" [a;b]
      [Z.to_N ((Z.of_N a - Z.of_N b) mod 4294967296)].
Proof.
  intros Ha Hb. exists caller_provider. split.
  - apply binary_parses.
  - apply caller_provider_correct; assumption.
Qed.
