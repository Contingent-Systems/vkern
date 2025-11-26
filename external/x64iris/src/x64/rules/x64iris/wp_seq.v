(*
---------------------------------------------------------------------------------
| Title: wpd_seq.v                                                               |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |                                                                       
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| Desc: This file includes the proof rule for sequencing instructions            |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
|                                                                                |
-------------------------------------------------------------------------------
 *)

From x64iris Require Import wp_state_interp tactics pointwise gen_reg reg_rules machine_base.

From iris.bi Require Export weakestpre.
From iris.prelude Require Import options.
Import uPred.

From iris.bi Require Export derived_laws derived_connectives.
From stdpp Require Import gmap gmultiset.
From iris.algebra Require Import monoid cmra.
From iris.base_logic Require Import upred bi own.
From x64iris Require Import CC_ectx_lifting
     CC_ectxi_language CC_ectx_lifting weakestpre.
From x64iris Require Export lang wp_hoare_d.
From iris.proofmode Require Import tactics.
From stdpp Require Import fin_maps.

Import interface.bi.

Import derived_laws.bi.
Import derived_laws_later.bi.


(** *Depracated Tactics : close the prim_step inversion tactic *)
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

Ltac inv_head_step :=
  repeat
   match goal with
   | H:to_val ?i = Some _ |- _ => apply of_to_val in H; subst i
   | H:lang.head_step ?i _ _ _ _ _ |- _ => try (is_var i; fail 1); inversion H; subst; clear H
   | _ => progress simplify_eq
   end.

 *)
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

Local Hint Extern 0 (atomic _) => solve_atomic.
Local Hint Extern 0 (head_reducible _ _) => eexists _, _, _, _, _; simpl.

Local Hint Constructors head_step.
Local Hint Resolve to_of_val.

Section lifting.
Context `{heapG Σ}.
Implicit Types P Q : iProp Σ.
Implicit Types Φ : val → iProp Σ.

Implicit Types efs : list expr.
(*Implicit Types σ : state.*)

Hint Extern 1 =>
  match goal with
  | |- ∀ σ, head_nonthrow_reducible _ _ σ => repeat econstructor
  end.

Hint Extern 1 =>
  match goal with
  | _ : head_step _ _ _ _ _ _ _ |- _ => inv_head_step
  end.

(*
Lemma wp_seq_skip `{!heapG Σ} s E i Φ :
  ▷ WP i @ s; E {{ Φ }} ⊢ WP (ISeq ISkip i) @ s; E {{ Φ }}.
Proof.

  iIntros "HWP".
  (* This is not an "atomic" step, because [ISeq ISkip i] reduces to [i],
     which is an arbitrary instruction. This is also not a "pure" step. Thus, we have to use
     one of the lowest-level lifting lemmas. *)
  iApply wp_lift_step; first done.
  iIntros (σ1 κ ns κs nt) "Hstate".
  iApply fupd_mask_intro; first set_solver. iIntros "Hclose". iSplit.

  (* First, prove that this instruction is reducible. *)
  {
    destruct s; [| eauto ].
    head_reducible.
    eapply seq_skip_exec.
  }

  (* Then, examine an arbitrary reduction step. (Lots happening here.) *)
  Print examine_step.
  simpl language.expr in *.
  simpl language.observation in *.
  simpl language.to_val in *.
  simpl language.prim_step.
  simpl ectx_language.state in *.
  simpl ectx_language.expr.
  simpl ectx_language.head_step.
  iNext;
  iIntros ( i2 σ2 fk Hstep ).
  inv_prim_step.
  simpl ectx_language.head_step.
  destruct_state_interp.
  rewrite state_interp_def.
  
  (* Invert the head reduction step. *)
  inv_mem_head_step.
  inv_head_step.
  (** Achtung! Here we need to either existentially quantify the next step σ' or prove a lemma just for this none pure reduction*) 
  (* Conclude. *)
  iMod "Hclose" as "_".
  iModIntro.

  iFrame. eauto.
Qed.
*)
(* As a corollary, we obtain a standard rule for sequencing. *)
Lemma wp_seq K E e1 e2 Φ : AsVal e1 →
   WP fill K e2 @ E {{ Φ }} ⊢ WP fill K (Seq e1 e2) @ E {{ Φ }}.
Proof.
  intros [].
  rewrite -(wp_lift_nonthrow_pure_det_head_step_no_fork' K (Seq _ _)) /=;
  eauto.
Qed.


End lifting.
