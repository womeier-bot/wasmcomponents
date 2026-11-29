(** Reusable execution/composition lemmas for the scalar executor.
    The relation below is a restricted transitive closure of WasmCert [reduce],
    not an independently specified behavior for the imported provider.
    Spec: component-model/design/mvp/CanonicalABI.md *)
From Stdlib Require Import String List NArith ZArith Lia Relations.Relation_Operators.
From Wasm Require Import datatypes numerics operations opsem.
From Wasm Require Import interpreter_ctx.
From wasmcomponents Require Import component_ast component_execution.
Import ListNotations.
Open Scope N_scope.

(** One executable step with proof certificates projected away. *)
Definition scalar_interpreter_tick hs cfg depth :
  option (unit * cfg_tuple_ctx * N) + list value :=
  match run_one_step_ctx no_host_call_correct hs cfg depth with
  | RSC_normal hs' cfg' depth' _ _ =>
      match run_step_cfg_ctx_reform cfg' with
      | Some cfg'' => inl (Some (hs', cfg'', depth'))
      | None => inl None
      end
  | RSC_value _ _ vs _ => inr vs
  | _ => inl None
  end.

(** Expose the interpreter's executable configuration reform independently of
    the opaque proof that the reform succeeds. This is an equation for the
    existing WasmCert interpreter, not a replacement execution semantics. *)
Lemma scalar_interpreter_unfold fuel hs cfg depth :
  run_multi_step_ctx no_host_call_correct (S fuel) hs cfg depth =
  match scalar_interpreter_tick hs cfg depth with
  | inl (Some (hs', cfg', depth')) =>
      run_multi_step_ctx no_host_call_correct fuel hs' cfg' depth'
  | inr vs => inr vs
  | inl None => inl None
  end.
Proof.
  unfold scalar_interpreter_tick.
  cbn [run_multi_step_ctx].
  unfold run_one_step.
  destruct (run_one_step_ctx no_host_call_correct hs cfg depth)
    as [hs' [[[s ccs] sc] oe] depth' Hreduce Hvalid | | | |];
    try reflexivity.
  match goal with
  | |- context [run_step_reform_valid s sc oe ?H] =>
      destruct (run_step_reform_valid s sc oe H)
        as [cfg' [Hreform [Heq Hvalid']]]
  end.
  rewrite Hreform. reflexivity.
Qed.

Inductive core_steps (s : store_record) (f : frame) :
  list administrative_instruction -> list administrative_instruction -> Prop :=
  | core_refl es : core_steps s f es es
  | core_step es mid last :
      reduce tt s f es tt s f mid ->
      core_steps s f mid last ->
      core_steps s f es last.

Lemma core_steps_trans s f es mid last :
  core_steps s f es mid -> core_steps s f mid last -> core_steps s f es last.
Proof. intros H; induction H; eauto using core_steps. Qed.
Lemma core_steps_one s f es es' :
  reduce tt s f es tt s f es' -> core_steps s f es es'.
Proof. intros; eauto using core_steps. Qed.
Lemma core_steps_wasmcert s f es es' :
  core_steps s f es es' ->
  reduce_trans (tt,s,f,es) (tt,s,f,es').
Proof.
  intros H; induction H.
  - apply rt_refl.
  - eapply rt_trans with (y := (tt,s,f,mid)).
    + apply rt_step. exact H.
    + exact IHcore_steps.
Qed.
Lemma core_steps_context s f es es' vs suffix :
  core_steps s f es es' ->
  core_steps s f (v_to_e_list vs ++ es ++ suffix)%list
                 (v_to_e_list vs ++ es' ++ suffix)%list.
Proof.
  intros H; induction H.
  - constructor.
  - eapply core_step; [eapply r_label with (lh := LH_base vs suffix); eauto | exact IHcore_steps].
Qed.
Lemma core_steps_label s f es es' n :
  core_steps s f es es' ->
  core_steps s f [AI_label n [] es] [AI_label n [] es'].
Proof.
  intros H; induction H.
  - constructor.
  - eapply core_step.
    + eapply r_label with (lh := LH_rec [] n [] (LH_base [] []) []).
      * exact H.
      * simpl. now rewrite !app_nil_r.
      * simpl. now rewrite !app_nil_r.
    + exact IHcore_steps.
Qed.
Lemma core_steps_frame s f f0 es es' n :
  core_steps s f es es' ->
  core_steps s f0 [AI_frame n f es] [AI_frame n f es'].
Proof.
  intros H; induction H; eauto using core_steps, r_frame.
Qed.
Lemma const_values vs : const_list (v_to_e_list vs) = true.
Proof.
  induction vs as [|v vs IH]; [reflexivity|].
  destruct v as [[| | | ]| |[| | ]]; simpl in *; assumption.
Qed.

(** Generic native-call composition: an actual native body execution can be
    substituted into a caller, without assuming an abstract imported function. *)
Lemma native_call_composition s f addr inst code ts1 ts2 args results :
  lookup_N s.(s_funcs) addr = Some (FC_func_native (Tf ts1 ts2) inst code) ->
  code.(modfunc_locals) = [] ->
  List.length args = List.length ts1 ->
  List.length results = List.length ts2 ->
  core_steps s (Build_frame args inst) (to_e_list code.(modfunc_body)) (v_to_e_list results) ->
  core_steps s f (v_to_e_list args ++ [AI_invoke addr])%list (v_to_e_list results).
Proof.
  intros Hlookup Hlocals Hargs Hresults Hbody.
  eapply core_steps_trans with
    (mid := [AI_frame (List.length ts2) (Build_frame args inst)
      [AI_label (List.length ts2) [] (to_e_list code.(modfunc_body))]]).
  - apply core_steps_one.
    destruct code as [x locals body]; simpl in *; subst locals.
    replace args with (args ++ [])%list at 2 by apply app_nil_r.
    eapply r_invoke_native with (vs := args) (defaults := []) (k := 0%nat);
      simpl; eauto.
  - eapply core_steps_trans.
    + apply core_steps_frame. apply core_steps_label. exact Hbody.
    + eapply core_step.
      * apply r_frame. apply r_simple. apply rs_label_const. apply const_values.
      * apply core_steps_one. apply r_simple. apply rs_local_const.
        -- apply const_values.
        -- unfold v_to_e_list. rewrite length_map. exact Hresults.
Qed.

(** Shared prologue for the provider, lower trampoline, and caller. *)
Lemma load_pair s inst a b tail :
  core_steps s (Build_frame [a;b] inst)
    (AI_basic (BI_local_get 0) :: AI_basic (BI_local_get 1) :: tail)
    (v_to_e_list [a;b] ++ tail)%list.
Proof.
  eapply core_step with (mid := v_to_e a :: AI_basic (BI_local_get 1) :: tail).
  - eapply r_label with (lh := LH_base [] (AI_basic (BI_local_get 1) :: tail)).
    + apply r_local_get with (j := 0) (v := a). reflexivity.
    + reflexivity.
    + reflexivity.
  - apply core_steps_one.
    eapply r_label with (lh := LH_base [a] tail).
    + apply r_local_get with (j := 1) (v := b). reflexivity.
    + reflexivity.
    + reflexivity.
Qed.
Lemma forward_pair_body s inst addr a b results :
  lookup_N inst.(inst_funcs) 0 = Some addr ->
  (forall f, core_steps s f (v_to_e_list [a;b] ++ [AI_invoke addr])%list
                            (v_to_e_list results)) ->
  core_steps s (Build_frame [a;b] inst)
    (to_e_list [BI_local_get 0; BI_local_get 1; BI_call 0])
    (v_to_e_list results).
Proof.
  intros Haddr Hcallee.
  eapply core_steps_trans; [apply load_pair |].
  eapply core_steps_trans with (mid := (v_to_e_list [a;b] ++ [AI_invoke addr])%list).
  - apply core_steps_one.
    eapply r_label with (lh := LH_base [a;b] []).
    + apply r_call with (i := 0) (a := addr). exact Haddr.
    + reflexivity.
    + reflexivity.
  - apply Hcallee.
Qed.

(** The u32 boundary is a bijection between valid component integers and core
    i32 bit patterns. *)
Lemma lift_lower_u32 n :
  n < 4294967296 ->
  obind (lower_u32 n) lift_u32 = Some n.
Proof.
  intros H.
  unfold lower_u32. rewrite (proj2 (N.ltb_lt _ _) H).
  unfold obind, lift_u32.
  rewrite Wasm_int.Int32.unsigned_repr.
  - now rewrite N2Z.id.
  - split; [lia|].
    change (Z.of_N n <= 4294967295)%Z. lia.
Qed.
Lemma lower_lift_i32 n :
  obind (lift_u32 (VAL_num (VAL_int32 n))) lower_u32 =
    Some (VAL_num (VAL_int32 n)).
Proof.
  unfold lift_u32, obind, lower_u32.
  assert (Hr := Wasm_int.Int32.unsigned_range n).
  assert (Hb : Z.to_N (Wasm_int.Int32.unsigned n) <? 4294967296 = true).
  { apply N.ltb_lt. change (0 <= Wasm_int.Int32.unsigned n < 4294967296)%Z in Hr. lia. }
  rewrite Hb, Z2N.id by lia.
  rewrite Wasm_int.Int32.repr_unsigned. reflexivity.
Qed.

(** A concrete exported component interaction: successful actual instantiation,
    name/index resolution, canonical arguments, core reduction, canonical
    results. No abstract hypothesis about an imported function is required. *)
Definition scalar_export_reduces (c : component) (name : string)
  (args results : list N) : Prop :=
  exists s es f vs outs,
    instantiate_component 100 c = Some (s,es) /\
    named name es = Some f /\
    List.length args = List.length f.(scalar_signature).(cf_params) /\
    List.length results = List.length f.(scalar_signature).(cf_results) /\
    traverse lower_u32 args = Some vs /\
    core_steps s empty_frame
      (v_to_e_list vs ++ [AI_invoke f.(scalar_address)])%list
      (v_to_e_list outs) /\
    traverse lift_u32 outs = Some results.
