From iris.algebra Require Export auth gmap frac agree excl vector list.

From stdpp Require Import nat_cancel.
From iris.proofmode Require Import base tactics modality_instances classes.
From iris.bi Require Export interface derived_laws derived_connectives.
From iris.algebra Require Import monoid cmra.
Import interface.bi.
Import derived_laws.bi.
Import derived_laws_later.bi.


Global Set Default Proof Using "Type".
Global Set Printing Projections.

Polymorphic Global Instance dist_pred {X:Type}{PROP:bi} : Dist (X -> @bi_car PROP) := fun n P Q => (forall x, @bi_dist PROP n (P x) (Q x)).
Polymorphic Global Instance equiv_pred {X:Type}{PROP:bi} : Equiv (X -> @bi_car PROP) := fun P Q => (forall x, @bi_equiv PROP (P x) (Q x)).

Module OldStyle.
  (** This is the initial definition, which is logically correct, but since the elements
      aren't fixed definitions but instead general terms, it can cause problems for the
      canonical instance machinery. *)
  Polymorphic Definition predicate_bi {X:Type}{PROP:bi} : bi.
  refine (
      {| bi_car := X -> @bi_car PROP;
         bi_dist := dist_pred;
         bi_equiv := equiv_pred;
         bi_entails P Q := forall (x:X), bi_entails (P x) (Q x) ;
         bi_emp := fun (x:X) => bi_emp;
         bi_pure ϕ := fun (x:X) => @bi_pure PROP ϕ;
         bi_and P Q := fun (x:X) => bi_and (P x) (Q x);
         bi_or P Q := fun (x:X) => bi_or (P x) (Q x);
         bi_impl P Q := fun (x:X) => bi_impl (P x) (Q x);
         bi_forall A P := fun (x:X) => @bi_forall PROP A (fun (a:A) => (fun a0 => P a0 x) a);
         bi_exist A P := fun (x:X) => @bi_exist PROP A (fun (a:A) => (fun a0 => P a0 x) a);
         bi_sep P Q := fun (x:X) => bi_sep (P x) (Q x);
         bi_wand P Q := fun x => bi_wand (P x) (Q x);
         bi_persistently P := fun x => bi_persistently (P x);
         bi_later P := fun x => bi_later (P x);
         bi_ofe_mixin := _; (* inferred to be an existing mixin for discrete funs *)
         bi_cofe := _; (* similar *)
         bi_bi_mixin := _;
         bi_bi_later_mixin := _;
      |}
  ).
  { unfold dist_pred; unfold equiv_pred; constructor;
      destruct (bi_bi_mixin PROP).
    - split.
      + intros P x. reflexivity.
      + intros P Q R Ha Hb x. transitivity (Q x); eauto.
    - intros P Q. split; intro H.
      + split; intro x; destruct (bi_mixin_equiv_entails (P x) (Q x)).
        * destruct (H0 (H x)); assumption.
        * destruct (H0 (H x)); assumption.
      + intro x; destruct (bi_mixin_equiv_entails (P x) (Q x)). apply H1. destruct H. eauto.
    - intro n. red. red. intros p q Hpq x. apply bi_mixin_pure_ne; eauto.
    - repeat intro. apply bi_mixin_and_ne; eauto; firstorder.
    - repeat intro. apply bi_mixin_or_ne; eauto; firstorder.
    - repeat intro. apply bi_mixin_impl_ne; eauto; firstorder.
    - repeat intro. apply bi_mixin_forall_ne; eauto; firstorder.
    - repeat intro. apply bi_mixin_exist_ne; eauto; firstorder.
    - repeat intro. apply bi_mixin_sep_ne; eauto; firstorder.
    - repeat intro. apply bi_mixin_wand_ne; eauto; firstorder.
    - repeat intro. apply bi_mixin_persistently_ne; eauto; firstorder.
    - repeat intro. eapply bi_mixin_pure_intro; eauto; firstorder.
    - repeat intro. eapply bi_mixin_pure_elim'; eauto; firstorder.
    - repeat intro. eapply bi_mixin_and_elim_l; eauto; firstorder.
    - repeat intro. eapply bi_mixin_and_elim_r; eauto; firstorder.
    - repeat intro. eapply bi_mixin_and_intro; eauto; firstorder.
    - repeat intro. eapply bi_mixin_or_intro_l; eauto; firstorder.
    - repeat intro. eapply bi_mixin_or_intro_r; eauto; firstorder.
    - repeat intro. eapply bi_mixin_or_elim; eauto; firstorder.
    - repeat intro. eapply bi_mixin_impl_intro_r; eauto; firstorder.
    - repeat intro. eapply bi_mixin_impl_elim_l'; eauto; firstorder.
    - repeat intro. eapply bi_mixin_forall_intro; eauto; firstorder.
    - repeat intro. eapply (bi_mixin_forall_elim A (fun a0 => Ψ a0 x)); eauto; firstorder.
    - repeat intro. eapply (bi_mixin_exist_intro A (fun a0 => Ψ a0 x)); eauto; firstorder.
    - repeat intro. eapply bi_mixin_exist_elim; eauto; firstorder.
    - repeat intro. eapply bi_mixin_sep_mono; eauto; firstorder.
    - repeat intro. eapply bi_mixin_emp_sep_1; eauto; firstorder.
    - repeat intro. eapply bi_mixin_emp_sep_2; eauto; firstorder.
    - repeat intro. eapply bi_mixin_sep_comm'; eauto; firstorder.
    - repeat intro. eapply bi_mixin_sep_assoc'; eauto; firstorder.
    - repeat intro. eapply bi_mixin_wand_intro_r; eauto; firstorder.
    - repeat intro. eapply bi_mixin_wand_elim_l'; eauto; firstorder.
    - repeat intro. eapply bi_mixin_persistently_mono; eauto; firstorder.
    - repeat intro. eapply bi_mixin_persistently_idemp_2; eauto; firstorder.
    - repeat intro. eapply bi_mixin_persistently_emp_2; eauto; firstorder.
    - repeat intro. eapply bi_mixin_persistently_forall_2; eauto; firstorder.
    - repeat intro. eapply bi_mixin_persistently_exist_1; eauto; firstorder.
    - repeat intro. eapply bi_mixin_persistently_absorbing; eauto; firstorder.
    - repeat intro. eapply bi_mixin_persistently_and_sep_elim; eauto; firstorder.
  }
  { constructor; unfold dist_pred; unfold equiv_pred; destruct (bi_bi_later_mixin PROP).
    - repeat intro. eapply bi_mixin_later_ne; eauto; firstorder.
    - repeat intro. eapply bi_mixin_later_mono; eauto; firstorder.
    - repeat intro. eapply bi_mixin_later_intro; eauto; firstorder.
    - repeat intro. eapply bi_mixin_later_forall_2; eauto; firstorder.
    - repeat intro. eapply bi_mixin_later_exist_false; eauto; firstorder.
    - repeat intro. eapply bi_mixin_later_sep_1; eauto; firstorder.
    - repeat intro. eapply bi_mixin_later_sep_2; eauto; firstorder.
    - repeat intro. eapply bi_mixin_later_persistently_1; eauto; firstorder.
    - repeat intro. eapply bi_mixin_later_persistently_2; eauto; firstorder.
    - repeat intro. eapply bi_mixin_later_false_em; eauto; firstorder.
  }
  Defined.

End OldStyle.


(** Named definitions for the pieces of the [bi], in service to canonical instances. *)
Section basics.
  Polymorphic Context {X:Type}.
  Polymorphic Context {PROP:bi}.
  Polymorphic Definition pointwise_bi_car := X -> @bi_car PROP.
  Polymorphic Definition pointwise_bi_dist := @dist_pred X PROP.
  Polymorphic Definition pointwise_bi_equiv := @equiv_pred X PROP.
  Polymorphic Definition pointwise_bi_entails (P Q : X -> PROP) := forall (x:X), bi_entails (P x) (Q x) .
  Polymorphic Definition pointwise_bi_emp : pointwise_bi_car := fun (x:X) => bi_emp.
  Polymorphic Definition pointwise_bi_pure ϕ := fun (x:X) => @bi_pure PROP ϕ.
  Polymorphic Definition pointwise_bi_and P Q : pointwise_bi_car := fun (x:X) => bi_and (P x) (Q x).
  Polymorphic Definition pointwise_bi_or P Q : pointwise_bi_car := fun (x:X) => bi_or (P x) (Q x).
  Polymorphic Definition pointwise_bi_impl P Q : pointwise_bi_car := fun (x:X) => bi_impl (P x) (Q x).
  Print bi.
  Polymorphic Definition pointwise_bi_forall A (P:A->X->PROP) : pointwise_bi_car := fun (x:X) => @bi_forall PROP A (fun (a:A) => P a x).
  Polymorphic Definition pointwise_bi_exist A P : pointwise_bi_car := fun (x:X) => @bi_exist PROP A (fun (a:A) => P a x).
  Polymorphic Definition pointwise_bi_sep P Q : pointwise_bi_car := fun (x:X) => bi_sep (P x) (Q x).
  Polymorphic Definition pointwise_bi_wand P Q : pointwise_bi_car := fun x => bi_wand (P x) (Q x).
  Polymorphic Definition pointwise_bi_persistently P : pointwise_bi_car := fun x => bi_persistently (P x).
  Polymorphic Definition pointwise_bi_later P : pointwise_bi_car := fun x => bi_later (P x).

  (* These show up when working with affine and absorbing modalities *)
  Polymorphic Definition pointwise_bi_affinely P := pointwise_bi_and pointwise_bi_emp P.
  Polymorphic Definition pointwise_bi_absorbingly P := pointwise_bi_sep (pointwise_bi_pure True) P.

  (* We don't need (or use) this, it's just a check that we can reuse the existing
     discrete_fun stuff *)
  Polymorphic Definition pointwise_bi_ofe_mixin : OfeMixin pointwise_bi_car := discrete_fun_ofe_mixin.

  Polymorphic Lemma pointwise_bi_bi_mixin : BiMixin pointwise_bi_entails pointwise_bi_emp pointwise_bi_pure pointwise_bi_and pointwise_bi_or pointwise_bi_impl pointwise_bi_forall pointwise_bi_exist pointwise_bi_sep pointwise_bi_wand pointwise_bi_persistently.
  Proof.
    unfold pointwise_bi_entails.
    unfold dist_pred; unfold equiv_pred; constructor;
      destruct (bi_bi_mixin PROP).
    - split.
      + intros P x. reflexivity.
      + intros P Q R Ha Hb x. transitivity (Q x); eauto.
    - intros P Q. split; intro H.
      + split; intro x; destruct (bi_mixin_equiv_entails (P x) (Q x)).
        * destruct (H0 (H x)); assumption.
        * destruct (H0 (H x)); assumption.
      + intro x; destruct (bi_mixin_equiv_entails (P x) (Q x)). apply H1. destruct H. eauto.
    - intro n. red. red. intros p q Hpq x. apply bi_mixin_pure_ne; eauto.
    - repeat intro. apply bi_mixin_and_ne; eauto; firstorder.
    - repeat intro. apply bi_mixin_or_ne; eauto; firstorder.
    - repeat intro. apply bi_mixin_impl_ne; eauto; firstorder.
    - repeat intro. apply bi_mixin_forall_ne; eauto; firstorder.
    - repeat intro. apply bi_mixin_exist_ne; eauto; firstorder.
    - repeat intro. apply bi_mixin_sep_ne; eauto; firstorder.
    - repeat intro. apply bi_mixin_wand_ne; eauto; firstorder.
    - repeat intro. apply bi_mixin_persistently_ne; eauto; firstorder.
    - repeat intro. eapply bi_mixin_pure_intro; eauto; firstorder.
    - repeat intro. eapply bi_mixin_pure_elim'; eauto; firstorder.
    - repeat intro. eapply bi_mixin_and_elim_l; eauto; firstorder.
    - repeat intro. eapply bi_mixin_and_elim_r; eauto; firstorder.
    - repeat intro. eapply bi_mixin_and_intro; eauto; firstorder.
    - repeat intro. eapply bi_mixin_or_intro_l; eauto; firstorder.
    - repeat intro. eapply bi_mixin_or_intro_r; eauto; firstorder.
    - repeat intro. eapply bi_mixin_or_elim; eauto; firstorder.
    - repeat intro. eapply bi_mixin_impl_intro_r; eauto; firstorder.
    - repeat intro. eapply bi_mixin_impl_elim_l'; eauto; firstorder.
    - repeat intro. eapply bi_mixin_forall_intro; eauto; firstorder.
    - repeat intro. eapply (bi_mixin_forall_elim A (fun a0 => Ψ a0 x)); eauto; firstorder.
    - repeat intro. eapply (bi_mixin_exist_intro A (fun a0 => Ψ a0 x)); eauto; firstorder.
    - repeat intro. eapply bi_mixin_exist_elim; eauto; firstorder.
    - repeat intro. eapply bi_mixin_sep_mono; eauto; firstorder.
    - repeat intro. eapply bi_mixin_emp_sep_1; eauto; firstorder.
    - repeat intro. eapply bi_mixin_emp_sep_2; eauto; firstorder.
    - repeat intro. eapply bi_mixin_sep_comm'; eauto; firstorder.
    - repeat intro. eapply bi_mixin_sep_assoc'; eauto; firstorder.
    - repeat intro. eapply bi_mixin_wand_intro_r; eauto; firstorder.
    - repeat intro. eapply bi_mixin_wand_elim_l'; eauto; firstorder.
    - repeat intro. eapply bi_mixin_persistently_mono; eauto; firstorder.
    - repeat intro. eapply bi_mixin_persistently_idemp_2; eauto; firstorder.
    - repeat intro. eapply bi_mixin_persistently_emp_2; eauto; firstorder.
    - repeat intro. eapply bi_mixin_persistently_forall_2; eauto; firstorder.
    - repeat intro. eapply bi_mixin_persistently_exist_1; eauto; firstorder.
    - repeat intro. eapply bi_mixin_persistently_absorbing; eauto; firstorder.
    - repeat intro. eapply bi_mixin_persistently_and_sep_elim; eauto; firstorder.
  Qed.
  Polymorphic Lemma pointwise_bi_bi_later_mixin : BiLaterMixin pointwise_bi_entails pointwise_bi_pure pointwise_bi_or pointwise_bi_impl pointwise_bi_forall pointwise_bi_exist pointwise_bi_sep pointwise_bi_persistently pointwise_bi_later.
  Proof.
    constructor; unfold dist_pred; unfold equiv_pred; destruct (bi_bi_later_mixin PROP).
    - repeat intro. eapply bi_mixin_later_ne; eauto; firstorder.
    - repeat intro. eapply bi_mixin_later_mono; eauto; firstorder.
    - repeat intro. eapply bi_mixin_later_intro; eauto; firstorder.
    - repeat intro. eapply bi_mixin_later_forall_2; eauto; firstorder.
    - repeat intro. eapply bi_mixin_later_exist_false; eauto; firstorder.
    - repeat intro. eapply bi_mixin_later_sep_1; eauto; firstorder.
    - repeat intro. eapply bi_mixin_later_sep_2; eauto; firstorder.
    - repeat intro. eapply bi_mixin_later_persistently_1; eauto; firstorder.
    - repeat intro. eapply bi_mixin_later_persistently_2; eauto; firstorder.
    - repeat intro. eapply bi_mixin_later_false_em; eauto; firstorder.
  Qed.

End basics.

(** The pointwise lifting of a BI-algebra to predicates in that type *)
Polymorphic Definition pointwise_bi {X:Type}{PROP:bi} : bi :=
    {| bi_car := @pointwise_bi_car X PROP;
       bi_dist := pointwise_bi_dist;
       bi_equiv := pointwise_bi_equiv;
       bi_entails := pointwise_bi_entails;
       bi_emp := pointwise_bi_emp;
       bi_pure := pointwise_bi_pure;
       bi_and := pointwise_bi_and;
       bi_or := pointwise_bi_or;
       bi_impl := pointwise_bi_impl;
       bi_forall := pointwise_bi_forall;
       bi_exist := pointwise_bi_exist;
       bi_sep := pointwise_bi_sep;
       bi_wand := pointwise_bi_wand;
       bi_persistently := pointwise_bi_persistently;
       bi_later := pointwise_bi_later;
       bi_ofe_mixin := discrete_fun_ofe_mixin;
       bi_cofe := discrete_fun_cofe;
       bi_bi_mixin := pointwise_bi_bi_mixin;
       bi_bi_later_mixin := pointwise_bi_bi_later_mixin;
    |}.

Global Polymorphic Canonical Structure pointwise_lift (X:Type)(PROP:bi) : bi := @pointwise_bi X PROP.

(** We'll need a couple facts for rewriting later *)

Polymorphic Lemma pointwise_affinely_def {X}{PROP:bi} : @bi_affinely (@pointwise_bi X PROP) = pointwise_bi_affinely.
Proof.
  reflexivity.
Qed.
Polymorphic Lemma pointwise_absorbingly_def {X}{PROP:bi} : @bi_absorbingly (@pointwise_bi X PROP) = pointwise_bi_absorbingly.
Proof.
  reflexivity.
Qed.

(** Iris Proof Mode uses a range of typeclasses in various tactics to perform goal manipulation.
    Chief among these are BiAffine, BiPositive, BiLöb, and BiPureForall, which are typeclasses
    witnessing general properties of the full logic. (There is also BiPersistentlyForall in newer
    Iris versions, but we're working with a slightly older version where that property is built
    directly into the [bi] type.
    These generally pair with typeclasses that refer to _individual propositions_, which are typically derived
    from the typeclasses above and the core [bi] axioms.
*)

Polymorphic Global Instance pointwise_aff {X:Type}{PROP:bi}(P:X->PROP) : (∀ x, Affine (P x)) -> @Affine (@pointwise_bi X PROP) P.
Proof.
  iIntros (HA x) "H".
  assert (Hrwr: @interface.bi_emp (@pointwise_bi X PROP) = pointwise_bi_emp) by reflexivity.
  rewrite Hrwr. unfold pointwise_bi_emp.
  specialize (HA x).
  iApply affine; eauto.
Qed.
Polymorphic Global Instance pointwise_aff_true {X:Type}{PROP:bi} `(@Affine PROP True) : @Affine (@pointwise_bi X PROP) True.
  iIntros (x) "H".
  assert (Hrwr: @interface.bi_emp (@pointwise_bi X PROP) = pointwise_bi_emp) by reflexivity.
  rewrite Hrwr. unfold pointwise_bi_emp.
iApply affine; eauto.
Qed.

Polymorphic Global Instance pointwise_lob {X:Type}{PROP:bi}{bl:BiLöb PROP} : (*(∀ x, BiLob (P x)) ->*) @BiLöb (@pointwise_bi X PROP).
Proof.
  intro P.
  assert (Hrwr: @interface.bi_entails (@pointwise_bi X PROP) = pointwise_bi_entails) by reflexivity. rewrite Hrwr. unfold pointwise_bi_entails. clear Hrwr.
  assert (Hrwr: @interface.bi_later (@pointwise_bi X PROP) = pointwise_bi_later) by reflexivity. rewrite Hrwr. unfold pointwise_bi_later. clear Hrwr.
  assert (Hrwr: @interface.bi_pure (@pointwise_bi X PROP) = pointwise_bi_pure) by reflexivity. rewrite Hrwr. unfold pointwise_bi_pure. clear Hrwr.
  intro Hg.
  iIntros (x) "Ht".
  specialize (Hg x).
  iApply löb_weak; eauto.
Qed.

Polymorphic Global Instance pointwise_biaffine {X:Type}{PROP:bi}{bl:BiAffine PROP} : @BiAffine (@pointwise_bi X PROP).
Proof.
  intro.
  iIntros (x) "H".
  assert (Hrwr: @interface.bi_emp (@pointwise_bi X PROP) = pointwise_bi_emp) by reflexivity. rewrite Hrwr. unfold pointwise_bi_emp.
  specialize (bl (Q x)).
  iApply affine; eauto.
Qed.

Polymorphic Global Instance pointwise_bipos {X:Type}{PROP:bi}{bl:BiPositive PROP} : @BiPositive (@pointwise_bi X PROP).
Proof.
  intros P Q.
  rewrite pointwise_affinely_def. unfold pointwise_bi_affinely.
  assert (Hrwr: @interface.bi_sep (@pointwise_bi X PROP) = pointwise_bi_sep) by reflexivity. rewrite Hrwr. unfold pointwise_bi_sep. clear Hrwr.
  assert (Hrwr: @interface.bi_entails (@pointwise_bi X PROP) = pointwise_bi_entails) by reflexivity. rewrite Hrwr. unfold pointwise_bi_entails. clear Hrwr.
  unfold pointwise_bi_and.
  unfold pointwise_bi_emp.
  intro x.
  iIntros "[Hp Hq]".
  (* suggests I shouldn't have unfolded all bi_affinely earlier *)
  specialize (bl (P x) (Q x)).
  assert ((bi_affinely (P x)) = bi_and bi_emp (P x)) by reflexivity.
  rewrite H in bl.
  iApply bl.
  iAssumption.
Qed.

Polymorphic Global Instance pointwise_bipureforall {X:Type}{PROP:bi}{bl:BiPureForall PROP} : @BiPureForall (@pointwise_bi X PROP).
Proof.
  intros A φ x.
  assert (Hrwr: @interface.bi_pure (@pointwise_bi X PROP) = pointwise_bi_pure) by reflexivity. rewrite Hrwr. unfold pointwise_bi_pure. clear Hrwr.
  assert (Hrwr: @interface.bi_forall (@pointwise_bi X PROP) = pointwise_bi_forall) by reflexivity. rewrite Hrwr. unfold pointwise_bi_forall. clear Hrwr.
  iIntros "H". iApply pure_forall_2. iAssumption.
Qed.

Section Contractiveness.
  Context {PROP : bi}.
  (*Context {bi_later_contractive : ∀ (n : nat), Proper (dist_later n ==> dist n) (@bi_later PROP)}.*)
  Context `{bi_later_contractive : Contractive (@bi_later PROP)}.
  (* Need to prove the [bi_later_contractive] property lifts pointwise, then need to register this as a global instance *)
  Polymorphic Global Instance pointwise_later_contractive {X:Type}
    : (*∀ (n : nat), Proper (dist_later n ==> dist n) (@bi_later (@pointwise_bi X PROP)).*) Contractive (@bi_later (@pointwise_bi X PROP)).
  Proof using PROP bi_later_contractive.
    intros.
    assert (Hrwr: @interface.bi_later (@pointwise_bi X PROP) = pointwise_bi_later) by reflexivity. rewrite Hrwr. unfold pointwise_bi_later. clear Hrwr.
    intros x y Hdist.
    unfold dist.
    unfold dist_pred in *.
    intros.
    apply bi_later_contractive.
    unfold dist_later in Hdist.
    unfold dist in Hdist.
    destruct n.
    - exact I.
    - apply Hdist.
  Qed.
End Contractiveness.

Notation "A '-b>' B" := (@pointwise_bi A B) (right associativity, at level 55).
