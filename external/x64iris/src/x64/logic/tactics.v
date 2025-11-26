From stdpp Require Import fin_maps.
From iris.proofmode Require Import tactics.
From iris.program_logic Require Export language ectx_language ectxi_language.
From x64iris Require Import  lang.

(* ------------------------------------------------------------------------ *)

(* A few general-purpose tactics. *)

Ltac dup h :=
  generalize h; intro.

Ltac splits :=
  repeat lazymatch goal with |- _ ∧ _ => split end.

Ltac cases :=
  repeat lazymatch goal with h: _ ∨ _ |- _ => destruct h end.

Ltac unpack :=
  repeat lazymatch goal with
  | h: ∃ x, _ |- _ => destruct h
  | h: _ ∧ _  |- _ => destruct h
  end.

(* ------------------------------------------------------------------------ *)

(* Inversion tactics for some of the reduction relations. *)

(* The relation [step] is defined by Iris. *)

Ltac inv_step :=
  let Hf := fresh in
  match goal with h: step _ _ _ |- _ =>
    inversion h as [????????? Hf]; clear h; rename Hf into h;
    simpl in h;
    simplify_eq
  end.
 Ltac inv_mem_head_step_no_mapeq :=
  repeat
   match goal with
  (* | _ =>
       progress simplify_map_eq /= *)
   | H:to_val _ = Some _ |- _ => apply of_to_val in H
   | H:_ = of_val ?v |- _ => is_var v; destruct v; (first [ discriminate H | injection H as H ])
   | H:lang.head_step ?e _ _ _ _ _ |- _ => try (is_var e; fail 1); (let φ := fresh "φ" in
                                                                    inversion H as [| φ]; subst φ; clear H)
   end.

  Ltac inv_mem_head_step :=
  repeat match goal with
         | _ => progress simplify_map_eq/= (* simplify memory stuff *)
         | H : to_val _ = Some _ |- _ => apply of_to_val in H
         | H : _ = of_val ?v |- _ =>
           is_var v; destruct v; first[discriminate H|injection H as H]
         | H : lang.head_step ?e _ _ _ _ _ |- _ =>
           try (is_var e; fail 1); (* inversion yields many goals if [e] is a variable *)
           (*    and can thus better be avoided. *)
           let φ := fresh "φ" in
           inversion H as [| φ]; subst φ; clear H
         end.


  Ltac iFailCore fail_case_name :=
      iPureIntro;
      econstructor; eauto;
      eapply fail_case_name ; eauto.

  Ltac iFailWP Hcont fail_case_name :=
        by (cbn; iFrame; iApply Hcont; iFrame; iFailCore fail_case_name).


    
(* The relation [head_step] *)
(*
Ltac inv_x64_head_step :=
  simpl head_step in *;
  let Hf := fresh in
  let Hgc := fresh in
  match goal with h: head_step _ _ _ _ _ _ _|- _ =>
    inversion h as [? ? ? ? ? ? ? Hf]; clear h; rename Hf into h;
    simplify_eq
  end.
*)

  (** *Deprecated *)
(* The tactic [inv_head_step] performs inversion on hypotheses of the
   shape [head_step]. It refutes head reductions that start at a
   value. TODO is that useful? *)
(*
Ltac inv_head_step :=
  repeat match goal with
  | H : to_val ?i = Some _ |- _ => apply of_to_val in H; subst i
  | H : lang.head_step ?i _ _ _ _ _ |- _ =>
     (* Avoid inverting [H] if [i] is a variable. *)
     try (is_var i; fail 1);
     inversion H; subst; clear H
  | _ => progress simplify_eq
  end.
 *)
  
(* ------------------------------------------------------------------------ *)

(* The tactic [reshape_expr e tac] decomposes the instruction [i] into an
   evaluation context [K] and a subinstruction [i']. It calls the tactic
   [tac K i'] for each possible decomposition until [tac] succeeds or
   until there are no more possibilities. Note the use of [match], wich
   has backtracking semantics. *)
(** *Achtung! commented out *)
(*
Ltac reshape_expr e tac :=
  let rec go K e :=
    match e with
    | _                            => tac K e
    | ISeq ?i1 ?i2                 => add_item (KSeq i2) K i1
    end
  with add_item Ki K e :=
    go (Ki :: K) e
  in
  go (@nil ectx_item) e.
*)
(* ------------------------------------------------------------------------ *)

(* An evaluation context [K] either is empty or has a bottom frame [item]. *)

Lemma ectx_case_bottom_frame (K : list ectx_item) :
  K = [] ∨ ∃ K' item, K = K' ++ [item].
Proof.
  assert (exists K'', K = rev K'') as [K'' ->].
  { eexists (rev K). by rewrite rev_involutive //. }
  destruct K''; eauto.
Qed.

(** The tactic [inv_head_step] performs inversion on hypotheses of the shape
[head_step]. The tactic will discharge head-reductions starting from values, and
simplifies hypothesis related to conversions from and to values, and finite map
operations. This tactic is slightly ad-hoc and tuned for proving our lifting
lemmas. *)
Ltac inv_head_step :=
  repeat match goal with
  | _ => progress simplify_map_eq/= (* simplify memory stuff *)
  | H : IntoVal _ _ |- _ => apply of_to_val in H
  | H : AsVal _ |- _ => destruct H
  | H : context [to_val (of_val _)] |- _ => rewrite to_of_val in H
  | H : to_val _ = Some _ |- _ => progress rewrite (of_to_val _ _ H)
  | H : of_val ?v _ = _ |- _ =>
     is_var v; destruct v; first[discriminate H|injection H as H]
  | H : head_step _ ?e _ _ _ _ _ |- _ =>
     try (is_var e; fail 1); (* inversion yields many goals if [e] is a variable
     and can thus better be avoided. *)
     inversion H; subst; clear H
  end.
(** *Deprecated *)
(* [ISkip] cannot take a step. *)
(*
Lemma invert_prim_step_skip i1 σ1 κ i2 σ2 fk :
  prim_step i1 σ1 κ i2 σ2 fk →
  i1 ≠ ISkip.
Proof.
  inversion 1. intro. subst i1. simpl in *.
  destruct (ectx_case_bottom_frame K) as [| (? & item & ?) ]; subst K.
  { simpl in *.   inv_mem_head_step. }
  {   rewrite / ectxi_language.fill !foldl_app in H3; simpl in H3 .
    destruct item; simpl in *. congruence. }
Qed.

Print prim_step.


Local Hint Resolve invert_prim_step_skip : core.
Check ectx_language.head_step.
 *)

(* An inversion lemma for [prim_step]. *)
(*
Lemma invert_prim_step i1 σ1 κ i2 σ2 fk :
  prim_step i1 σ1 κ i2 σ2 fk →
  (  head_step i1 σ1 κ i2 σ2 fk)
  ∨ (
   ∃ i i1' i2',
    i1 = ISeq i1' i ∧
    i2 = ISeq i2' i ∧
    prim_step i1' σ1 κ i2' σ2 fk ∧
    i1' ≠ ISkip
      ) 
.
Proof.
  destruct 1; subst.
  Print ectx_case_bottom_frame.
  (* The context [K] either is empty or has a bottom frame [item]. *)
  destruct (ectx_case_bottom_frame K) as [| (K' & item & ?) ].
  (* Case: [K] is empty. *)
  { subst. simpl.  left. eauto. }
  (* Case: [K] has a bottom frame. *)
  { subst.  destruct item as [ i ].
    right.
    rewrite /fill. simpl.
    unfold ectxi_language.fill.
    rewrite foldl_app.
    rewrite foldl_app.
    simpl.
    exists i.
    exists (foldl (flip fill_item) e1' K').
    exists (foldl (flip fill_item) e2' K').
    do 2 (split; try reflexivity).

    assert (Hnotskip :forall x, x ≠ ISkip -> foldl (flip fill_item) x K' ≠ ISkip).
    { induction K'; auto.
      destruct a. simpl.
      intros x Hneq.
      apply IHK'.
      discriminate.
    }

    induction H1.
    { split. econstructor.
      - simpl. reflexivity.
      - simpl. reflexivity.
      - constructor.
      - simpl. apply Hnotskip. discriminate.
    }
    { split. econstructor; eauto. constructor. assumption. apply Hnotskip. discriminate. }
  }
Qed.
*)
(* ------------------------------------------------------------------------ *)

(* The tactic [inv_prim_step] inverts a [prim_step] hypothesis. *)

(* The relation [prim_step] is defined by Iris. *)
(*
Ltac inv_prim_step :=
  let Hf := fresh in
  repeat match goal with
  | h: prim_step _ _ _ _ _ _ |- _ =>
      (* Apply [invert_prim_step] if we can prove that only one of the three
         alternatives in its conclusion is possible. *)
      apply invert_prim_step in h;
      cases; try solve [ exfalso; unpack; congruence ];
      []
  | h: prim_step _ _ _ _ _ _ |- _ =>
      inversion h as [????? Hf]; clear h; rename Hf into h;
      simpl in *;
      subst
  end.

(* A test. *)
Goal
  ∀ i1 σ1 κ i2 σ2 fk,
  prim_step (ISingleton i1) σ1 κ i2 σ2 fk →
  head_step (ISingleton i1) σ1 κ i2 σ2 fk.
Proof.
  intros. inv_prim_step. assumption.
Qed.
*)
