
From iris.algebra Require Import gmap_view frac.
From iris.algebra Require Export dfrac.
From iris.bi.lib Require Import fractional.
From iris.proofmode Require Import tactics.
From iris.base_logic.lib Require Export own.
From iris.prelude Require Import options.

From x64iris Require Import addr_reg lang iris_extra machine_base vprop .

Set Default Proof Using "Type".
Import uPred.



Class gen_stackGpreS (L V : Type) (Σ : gFunctors) `{Countable L} := {
  gen_stackGpreS_inG :> inG Σ (gmap_viewR L (leibnizO V));
}.

Class gen_stackGS (L V : Type) (Σ : gFunctors) `{Countable L} := GenStackGS {
  gen_stack_inG :> gen_stackGpreS L V Σ;
  gen_stack_name : gname;
                                                                  }.
Global Arguments GenStackGS L V Σ {_ _ _} _ : assert.
Global Arguments gen_stack_name {L V Σ _ _} _ : assert.

Definition gen_stackΣ (L V : Type) `{Countable L} : gFunctors := #[
  GFunctor (gmap_viewR L (leibnizO V))
].

Global Instance subG_gen_stackGpreS {Σ L V} `{Countable L} :
  subG (gen_stackΣ L V) Σ → gen_stackGpreS L V Σ.
Proof. solve_inG. Qed.

Section definitions.
  Context `{Countable L, hG : !gen_stackGS L V Σ}.

  Definition gen_stack_interp (σ : gmap L V) : iProp Σ :=
    own (gen_stack_name hG) (gmap_view_auth  1 (σ : gmap L (leibnizO V))).

  Definition stack_mapsto_def (l : L) (dq : dfrac) (v: V) : iProp Σ :=
    own (gen_stack_name hG) (gmap_view_frag l dq (v : leibnizO V)).
  Definition stack_mapsto_aux : seal (@stack_mapsto_def). Proof. by eexists. Qed.
  Definition stack_mapsto := stack_mapsto_aux.(unseal).
  Definition stack_mapsto_eq : @stack_mapsto = @stack_mapsto_def := stack_mapsto_aux.(seal_eq).
End definitions.

Section gen_heap_stack.
  Context  `{Countable L, !gen_stackGS (word 64) (word 64) Σ}.
  Implicit Types (P Q : iProp Σ).
  Implicit Types (Φ : (word 64) → iProp Σ).
  Implicit Types (σ : gmap (word 64) (word 64)) (l : (word 64)) (v : (word 64)).

  (** General properties of mapsto *)
  (*Instance mapsto_timeless l dq v : Timeless (l ↦ᵣ{dq} v).
  Proof. rewrite /stack_mapsto_def. stack_mapsto_eq. apply _. Qed.
   *)
  
  Lemma mapsto_valid_2 l dq1 dq2 v1 v2 : stack_mapsto_def l dq1 v1 -∗ stack_mapsto_def l dq2 v2 -∗ ⌜✓ (dq1 ⋅ dq2) ∧ v1 = v2⌝.
  Proof.
    rewrite /stack_mapsto_def. rewrite /stack_mapsto_eq. iIntros "H1 H2".
    iDestruct (own_valid_2 with "H1 H2") as %[??]%gmap_view_frag_op_valid_L.
    auto.
  Qed.
  
  (** Almost all the time, this is all you really need. *)
  Lemma mapsto_agree l dq1 dq2 v1 v2 : stack_mapsto_def l dq1 v1 -∗ stack_mapsto_def l dq2 v2 -∗ ⌜v1 = v2⌝.
  Proof.
    iIntros "H1 H2".
    iDestruct (mapsto_valid_2 with "H1 H2") as %[_ ?].
    done.
  Qed.

  Definition gen_stack_interp_ctx (σ: gmap (word 64) (word 64)): iProp Σ :=
               gen_stack_interp σ.

  (** Update lemmas *)
  Lemma gen_stack_alloc σ l v :
    σ !! l = None →
    gen_stack_interp σ ==∗ gen_stack_interp (<[l:=v]>σ) ∗ stack_mapsto_def l (DfracOwn 1) v.
  Proof.
    iIntros (Hσl).
    rewrite /gen_heap_interp. rewrite /stack_mapsto_eq /stack_mapsto_def /=.
    iIntros "Hσ".
    iMod (own_update with "Hσ") as "[Hσ Hl]".
    { eapply (gmap_view_alloc _ l (DfracOwn 1)); done. }
    iModIntro. iFrame.
  Qed.

  Lemma gen_stack_valid σ l dq v : gen_stack_interp σ -∗ stack_mapsto_def l dq v -∗ ⌜σ !! l = Some v⌝.
  Proof.
    iIntros "Hσ Hl".
    rewrite /gen_heap_interp. rewrite /stack_mapsto_eq.
    by iDestruct (own_valid_2 with "Hσ Hl") as %[??]%gmap_view_both_valid_L.
  Qed.

  Lemma gen_stack_update σ l v1 v2 :
    gen_stack_interp σ -∗ stack_mapsto_def l (DfracOwn 1) v1 ==∗ gen_stack_interp (<[l:=v2]>σ) ∗ stack_mapsto_def l (DfracOwn 1) v2.
  Proof.
    iIntros "Hσ Hl".
    rewrite /gen_heap_interp /stack_mapsto_eq /mapsto_def.
    iDestruct (own_valid_2 with "Hσ Hl") as %[_ Hl]%gmap_view_both_valid_L.
    iMod (own_update_2 with "Hσ Hl") as "[Hσ Hl]".
    { eapply gmap_view_update. }
    iModIntro. iFrame.
  Qed.

Lemma gen_stack_init `{!gen_stackGpreS (word 64) (word 64) Σ} σ :
  ⊢ |==> ∃ _ : gen_stackGS (word 64) (word 64) Σ, gen_stack_interp σ.
Proof.
  iMod (own_alloc (gmap_view_auth  1 (σ : gmap (word 64) (leibnizO (word 64))))) as (γ) "Hσ".
  { exact: gmap_view_auth_valid.  }
  iExists (GenStackGS _ _ _ γ).
  done.
Qed.


End  gen_heap_stack.

Section gen_heap_stack_lifted.
  Context  `{Countable L, !gen_stackGS (word 64) (word 64) Σ}.
  Implicit Types (P Q : iProp Σ).
  Implicit Types (Φ : (word 64) → iProp Σ).
  Implicit Types (σ : gmap (word 64) (word 64)) (l : (word 64)) (v : (word 64)).

   Definition gen_stack_interp_v (σ: gmap (word 64) (word 64)): vProp Σ :=
           λ cr3val,    gen_stack_interp σ.

  Definition gen_stack_interp_ctx_v (σ: gmap (word 64) (word 64)): vProp Σ :=
               gen_stack_interp_v σ.


  Check (num (wzero 64)).
  
   Definition stack_mapsto_def_v l (dq : dfrac) v : vProp Σ :=
     λ cr3val,(  stack_mapsto_def l dq v (*∗ ⌜  (cr cr3) = l -> (num cr3val) = v   ⌝ *)   )%I.

   (*
  Lemma gen_stack_alloc_v `{!BiBUpd _} σ l (v':word 64) :
    σ !! l = None →
    gen_stack_interp_v σ ==∗ gen_stack_interp_v (<[l:=(num v')]>σ) ∗ stack_mapsto_def_v l (DfracOwn 1) (num v').
  Proof.
    intro H0.
    intros x.
    iIntros "Hσ".
    rewrite /gen_heap_interp. rewrite /stack_mapsto_eq /stack_mapsto_def /=.
    rewrite (vprop_bupd _ x).
    rewrite (vprop_bupd_dist _ _ x).

    
    
    iMod (own_update with "Hσ") as "[Hσ Hl]".
    { eapply (gmap_view_alloc _ l (DfracOwn 1)); done. }
    iModIntro. iFrame.
  Qed.*)

  Lemma gen_stack_valid_v σ l dq v : gen_stack_interp_v σ -∗ stack_mapsto_def_v l dq v -∗ ⌜σ !! l = Some v⌝.
  Proof.
    intro x.
    iIntros "Hσ Hl".
    
    rewrite /gen_stack_interp_v. rewrite /gen_heap_interp. rewrite /stack_mapsto_def_v. rewrite /stack_mapsto_eq.
    by iDestruct (own_valid_2 with "Hσ Hl") as %[??]%gmap_view_both_valid_L.
  Qed.

  (*
  Lemma gen_stack_update_v `{!BiBUpd _} σ l v1 v2 :
    gen_stack_interp_v σ -∗ stack_mapsto_def_v l (DfracOwn 1) v1 ==∗ gen_stack_interp_v (<[l:=v2]>σ) ∗ stack_mapsto_def_v l (DfracOwn 1) v2.
  Proof.
    intro x.
    iIntros "Hσ Hl".
    unfold gen_stack_interp.
    rewrite (vprop_bupd _ x).
    rewrite (vprop_bupd_dist _ _ x).
      
    unfold stack_mapsto_def_v.
    rewrite /gen_heap_interp /stack_mapsto_eq /mapsto_def.
    iDestruct (own_valid_2 with "Hσ Hl") as %[_ Hl]%gmap_view_both_valid_L.
    
    iMod (own_update_2 with "Hσ Hl") as "[Hσ Hl]".
    { eapply gmap_view_update. }
    iModIntro. iFrame.
  Qed.
   *)

  Lemma gen_stack_valid_v_non_drop σ l dq v : gen_stack_interp_v σ -∗ stack_mapsto_def_v l dq v -∗ ⌜σ !! l = Some v⌝.
  Proof.
    intro x.
    iIntros "Hσ Hl".
    
    rewrite /gen_stack_interp_v. rewrite /gen_heap_interp. rewrite /stack_mapsto_def_v. rewrite /stack_mapsto_eq.

    by iDestruct (own_valid_2 with "Hσ Hl") as %[??]%gmap_view_both_valid_L.
  Qed.

  Lemma exploit_stack_mapsto_non_drop_v σr l q b :
    gen_stack_interp_v σr -∗ stack_mapsto_def_v l q b  -∗ ⌜σr !! l = Some b⌝ ∗ gen_stack_interp_v σr ∗ stack_mapsto_def_v l q b .
    Proof.
      intro x.
      iIntros "Hh Hmapsto".
      iDestruct (gen_stack_valid_v with "Hh Hmapsto") as %?.
      iSplitR.
      {
        iPureIntro.
        done.
      }
      
    iFrame.
    Qed.
    
 
End gen_heap_stack_lifted.

