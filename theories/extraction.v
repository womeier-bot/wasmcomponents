From Stdlib Require Import Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ExtrOcamlString.
From Stdlib Require Import ExtrOcamlNatInt.
From Stdlib Require Import Strings.String.

From wasmcomponents Require Import wit_ast component_ast component_binary_parser wit_parser component_execution.

(** Qualify OCaml's machine-int type: WasmCert's numeric modules also declare
    a type called [int], which otherwise shadows the nat extraction in .mli. *)
Extract Inductive nat => "Stdlib.Int.t" [ "0" "(fun x -> x + 1)" ]
  "(fun fO fS n -> if n=0 then fO () else fS (n-1))".

(** WasmCert's SIMD operations are axiomatized. This executor rejects SIMD
    instructions before instantiation; keep fail-closed, delayed stubs so the
    extracted interpreter can load, without supplying invented semantics. *)
Extract Constant Wasm.simd_execute.SIMD_ops.app_vunop_str =>
  "(fun _ _ -> failwith ""SIMD unsupported"")".
Extract Constant Wasm.simd_execute.SIMD_ops.app_vbinop_str =>
  "(fun _ _ _ -> failwith ""SIMD unsupported"")".
Extract Constant Wasm.simd_execute.SIMD_ops.app_vternop_str =>
  "(fun _ _ _ _ -> failwith ""SIMD unsupported"")".
Extract Constant Wasm.simd_execute.SIMD_ops.app_vtestop_str =>
  "(fun _ _ -> failwith ""SIMD unsupported"")".
Extract Constant Wasm.simd_execute.SIMD_ops.app_vshiftop_str =>
  "(fun _ _ _ -> failwith ""SIMD unsupported"")".

Set Extraction Output Directory "src/extraction".

Separate Extraction parse_wit run_parse_component_str run_component_binary.
