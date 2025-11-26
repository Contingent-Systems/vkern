(*
---------------------------------------------------------------------------------
| Title: gen_flagset.v                                                           |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |                                                                       
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| Desc: Ghost map for flags points to assertions                                 |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
|                                                                                |
-------------------------------------------------------------------------------
 *)

From iris.algebra Require Import gmap_view frac.
From iris.algebra Require Export dfrac.
From iris.bi.lib Require Import fractional.
From iris.proofmode Require Import tactics.
From iris.base_logic.lib Require Export own.
From iris.prelude Require Import options.

From x64iris Require Import addr_reg lang iris_extra machine_base vprop .

Set Default Proof Using "Type".
Import uPred.

Class gen_flagGpreS (L V : Type) (Σ : gFunctors) `{Countable L} := {
  gen_flagGpreS_inG :> inG Σ (gmap_viewR L (leibnizO V));
}.

Class gen_flagGS (L V : Type) (Σ : gFunctors) `{Countable L} := GenFlagGS {
  gen_flag_inG :> gen_flagGpreS L V Σ;
  gen_flag_name : gname;
                                                                  }.
Global Arguments GenFlagGS L V Σ {_ _ _} _ : assert.
Global Arguments gen_flag_name {L V Σ _ _} _ : assert.

Definition gen_flagΣ (L V : Type) `{Countable L} : gFunctors := #[
  GFunctor (gmap_viewR L (leibnizO V))
].

Global Instance subG_gen_flagGpreS {Σ L V} `{Countable L} :
  subG (gen_flagΣ L V) Σ → gen_flagGpreS L V Σ.
Proof. solve_inG. Qed.

Section definitions.
  Context `{Countable L, hG : !gen_flagGS L V Σ}.

  Definition gen_flag_interp (σ : gmap L V) : iProp Σ :=
    own (gen_flag_name hG) (gmap_view_auth  1 (σ : gmap L (leibnizO V))).

  Definition flag_mapsto_def (l : L) (dq : dfrac) (v: V) : iProp Σ :=
    own (gen_flag_name hG) (gmap_view_frag l dq (v : leibnizO V)).
  Definition flag_mapsto_aux : seal (@flag_mapsto_def). Proof. by eexists. Qed.
  Definition flag_mapsto := flag_mapsto_aux.(unseal).
  Definition flag_mapsto_eq : @flag_mapsto = @flag_mapsto_def := flag_mapsto_aux.(seal_eq).
End definitions.

Section gen_heap_flag.
  Context  `{!gen_flagGS flags nat Σ}.
  Implicit Types (P Q : iProp Σ).
  Implicit Types (Φ : nat → iProp Σ).
  Implicit Types (σ : gmap flags nat) (l : flags) (v : nat).
  
  Lemma mapsto_valid_2 l dq1 dq2 v1 v2 : flag_mapsto_def l dq1 v1 -∗ flag_mapsto_def l dq2 v2 -∗ ⌜✓ (dq1 ⋅ dq2) ∧ v1 = v2⌝.
  Proof.
    rewrite /flag_mapsto_def. rewrite /flag_mapsto_eq. iIntros "H1 H2".
    iDestruct (own_valid_2 with "H1 H2") as %[??]%gmap_view_frag_op_valid_L.
    auto.
  Qed.
  
  (** Almost all the time, this is all you really need. *)
  Lemma mapsto_agree l dq1 dq2 v1 v2 : flag_mapsto_def l dq1 v1 -∗ flag_mapsto_def l dq2 v2 -∗ ⌜v1 = v2⌝.
  Proof.
    iIntros "H1 H2".
    iDestruct (mapsto_valid_2 with "H1 H2") as %[_ ?].
    done.
  Qed.

  Definition gen_flag_interp_ctx (σ: gmap flags nat): iProp Σ :=
               gen_flag_interp σ.

  (** Update lemmas *)
  Lemma gen_flag_alloc σ l v :
    σ !! l = None →
    gen_flag_interp σ ==∗ gen_flag_interp (<[l:=v]>σ) ∗ flag_mapsto_def l (DfracOwn 1) v.
  Proof.
    iIntros (Hσl).
    rewrite /gen_heap_interp. rewrite /flag_mapsto_eq /flag_mapsto_def /=.
    iIntros "Hσ".
    iMod (own_update with "Hσ") as "[Hσ Hl]".
    { eapply (gmap_view_alloc _ l (DfracOwn 1)); done. }
    iModIntro. iFrame.
  Qed.

  Lemma gen_flag_valid σ l dq v : gen_flag_interp σ -∗ flag_mapsto_def l dq v -∗ ⌜σ !! l = Some v⌝.
  Proof.
    iIntros "Hσ Hl".
    rewrite /gen_heap_interp. rewrite /flag_mapsto_eq.
    by iDestruct (own_valid_2 with "Hσ Hl") as %[??]%gmap_view_both_valid_L.
  Qed.

  Lemma gen_flag_update σ l v1 v2 :
    gen_flag_interp σ -∗ flag_mapsto_def l (DfracOwn 1) v1 ==∗ gen_flag_interp (<[l:=v2]>σ) ∗ flag_mapsto_def l (DfracOwn 1) v2.
  Proof.
    iIntros "Hσ Hl".
    rewrite /gen_heap_interp /flag_mapsto_eq /mapsto_def.
    iDestruct (own_valid_2 with "Hσ Hl") as %[_ Hl]%gmap_view_both_valid_L.
    iMod (own_update_2 with "Hσ Hl") as "[Hσ Hl]".
    { eapply gmap_view_update. }
    iModIntro. iFrame.
  Qed.

   Lemma gen_flag_update' σ l v1 v2 :
    gen_flag_interp σ ∗ flag_mapsto_def l (DfracOwn 1) v1 ==∗ gen_flag_interp (<[l:=v2]>σ) ∗ flag_mapsto_def l (DfracOwn 1) v2.
  Proof.
    iIntros "Hσ".    rewrite /gen_heap_interp /flag_mapsto_eq /mapsto_def.
    iDestruct "Hσ" as "[H1 H2]".
    iDestruct (own_valid_2 with "H1 H2") as %[_ Hl]%gmap_view_both_valid_L.
    iMod (own_update_2 with "H1 H2") as "[H1 H2]".
    { eapply gmap_view_update. }
    iModIntro. iFrame.
  Qed.
  
Lemma gen_flag_init `{!gen_flagGpreS flags nat Σ} σ :
  ⊢ |==> ∃ _ : gen_flagGS flags nat Σ, gen_flag_interp σ.
Proof.
  iMod (own_alloc (gmap_view_auth  1 (σ : gmap flags (leibnizO nat)))) as (γ) "Hσ".
  { exact: gmap_view_auth_valid.  }
  iExists (GenFlagGS _ _ _ γ).
  done.
Qed.


End  gen_heap_flag.

Section gen_heap_flag_lifted.
  Context  `{Countable L, !gen_flagGS flags nat Σ}.
  Implicit Types (P Q : iProp Σ).
  Implicit Types (Φ : nat → iProp Σ).
  Implicit Types (σ : gmap flags nat) (l : flags) (v : nat).

   Definition gen_flag_interp_v (σ: gmap flags nat): vProp Σ :=
           λ cr3val,    gen_flag_interp σ.

  Definition gen_flag_interp_ctx_v (σ: gmap flags nat): vProp Σ :=
               gen_flag_interp_v σ.


  Check (num (wzero 64)).
  
   Definition flag_mapsto_def_v l (dq : dfrac) v : vProp Σ :=
     λ cr3val,(  flag_mapsto_def l dq v       )%I.

   (*
  Lemma gen_flag_alloc_v `{!BiBUpd _} σ l (v':word 64) :
    σ !! l = None →
    gen_flag_interp_v σ ==∗ gen_flag_interp_v (<[l:=(num v')]>σ) ∗ flag_mapsto_def_v l (DfracOwn 1) (num v').
  Proof.
    intro H0.
    intros x.
    iIntros "Hσ".
    rewrite /gen_heap_interp. rewrite /flag_mapsto_eq /flag_mapsto_def /=.
    rewrite (vprop_bupd _ x).
    rewrite (vprop_bupd_dist _ _ x).

    
    
    iMod (own_update with "Hσ") as "[Hσ Hl]".
    { eapply (gmap_view_alloc _ l (DfracOwn 1)); done. }
    iModIntro. iFrame.
  Qed.*)

  Lemma gen_flag_valid_v σ l dq v : gen_flag_interp_v σ -∗ flag_mapsto_def_v l dq v -∗ ⌜σ !! l = Some v⌝.
  Proof.
    intro x.
    iIntros "Hσ Hl".
    
    rewrite /gen_flag_interp_v. rewrite /gen_heap_interp. rewrite /flag_mapsto_def_v. rewrite /flag_mapsto_eq.

    by iDestruct (own_valid_2 with "Hσ Hl") as %[??]%gmap_view_both_valid_L.
  Qed.
  Lemma gen_flag_valid_v_non_drop σ l dq v : gen_flag_interp_v σ -∗ flag_mapsto_def_v l dq v -∗ ⌜σ !! l = Some v⌝.
  Proof.
    intro x.
    iIntros "Hσ Hl".
    
    rewrite /gen_flag_interp_v. rewrite /gen_heap_interp. rewrite /flag_mapsto_def_v. rewrite /flag_mapsto_eq.

    by iDestruct (own_valid_2 with "Hσ Hl") as %[??]%gmap_view_both_valid_L.
  Qed.

  
Definition Pflags_random q :vProp Σ :=
  (
    ∃ bzf bof bpf bsf, 
      flag_mapsto_def_v ZF q bzf  ∗
        flag_mapsto_def_v OF q bof  ∗
        flag_mapsto_def_v PF q bpf  ∗
        flag_mapsto_def_v SF q bsf )%I.

  (*
  Lemma gen_flag_update_v `{!BiBUpd _} σ l v1 v2 :
    gen_flag_interp_v σ -∗ flag_mapsto_def_v l (DfracOwn 1) v1 ==∗ gen_flag_interp_v (<[l:=v2]>σ) ∗ flag_mapsto_def_v l (DfracOwn 1) v2.
  Proof.
    intro x.
    iIntros "Hσ Hl".
    unfold gen_flag_interp.
    rewrite (vprop_bupd _ x).
    rewrite (vprop_bupd_dist _ _ x).
      
    unfold flag_mapsto_def_v.
    rewrite /gen_heap_interp /flag_mapsto_eq /mapsto_def.
    iDestruct (own_valid_2 with "Hσ Hl") as %[_ Hl]%gmap_view_both_valid_L.
    
    iMod (own_update_2 with "Hσ Hl") as "[Hσ Hl]".
    { eapply gmap_view_update. }
    iModIntro. iFrame.
  Qed.
   *)

  Lemma exploit_flag_mapsto_non_drop_v σr l q b :
    gen_flag_interp_v σr -∗ flag_mapsto_def_v l q b  -∗ ⌜σr !! l = Some b⌝ ∗ gen_flag_interp_v σr ∗ flag_mapsto_def_v l q b .
    Proof.
      intro x.
      iIntros "Hh Hmapsto".
      iDestruct (gen_flag_valid_v with "Hh Hmapsto") as %?.
      iSplitR.
      {
        iPureIntro.
        done.
      }
      
    iFrame.
  Qed.

 
End gen_heap_flag_lifted.

Notation "r ↦f{ q } w" := (flag_mapsto_def_v r q w)
  (at level 20, q at level 50, format "r  ↦f{ q }  w") : bi_scope.
Notation "r ↦f w" := (flag_mapsto_def_v r (DfracOwn 1) w) (at level 20) : bi_scope.
