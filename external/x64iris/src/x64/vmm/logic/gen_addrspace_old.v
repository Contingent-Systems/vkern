From RecordUpdate Require Import RecordSet.
Import RecordSetNotations.

From stdpp Require Import finite.
From iris.algebra Require Import gmap agree dfrac.
From iris.proofmode Require Import base tactics classes.
From iris.base_logic Require Export lib.own.
From iris.bi.lib Require Import fractional.
From x64iris Require Import  machine_base rules_base  machine_defs machine_lemmas current_axioms gen_mem mem_rules wp_state_interp wp_hoare_d.
From x64iris Require Import Map ghost_map gmap_own vprop.
From x64iris Require Import  pointwise.

From AMD64 Require Import Word PhysMem.

Definition fiveonetwo : Qp := ((1/2)*(1/2)*(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2))%Qp.
  Definition onek : Qp := ((1/2)*(1/2)*(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2)*(1/2))%Qp.
  Definition twok : Qp := ((1/2)*(1/2)*(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2)*(1/2)*(1/2))%Qp.
  Definition frk : Qp := ((1/2)*(1/2)*(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2)*(1/2)*(1/2)*(1/2))%Qp.

  
Set Implicit Arguments.
(** *GHOST RESOURCES *)
Class addrspaceG (Σ: gFunctors) :=
  {
    addrspace_tablesummaryG :> ghost_mapG Σ (word 64) (word 64);
    
  }.

Definition addrspaceΣ : gFunctors :=
  #[
     ghost_mapΣ (word 64) (word 64)
   ].

#[global]
Instance subG_addrspaceΣ Σ : subG addrspaceΣ Σ → addrspaceG Σ.
Proof. solve_inG. Qed.

Record addrspace_names := {
    addrspace_tablesummary : gname;
}.

Global Instance addrspace_names_eta : Settable _ :=
  settable! (@Build_addrspace_names) <addrspace_tablesummary >.

Section definitions.
Context `{!addrspaceG Σ} .

Definition stablemap_auth (γ:addrspace_names) (m:gmap (word 64) (word 64))  : iProp Σ :=
  ghost_map_auth γ.(addrspace_tablesummary) 1 m.

Definition stable_ptsto (γ:addrspace_names) (k:word 64) (v:word 64) q: iProp Σ :=
  ghost_map_elem γ.(addrspace_tablesummary) k (DfracOwn q%Qp) v.

Definition stable_ptstos (γ:addrspace_names) (m:gmap (word 64) (word 64)) q : iProp Σ :=
  [∗ map] k ↦ v ∈ m, stable_ptsto  γ k v q .

End definitions.

Section lemmas.
Context  `{!addrspaceG Σ} `{!x64hG Σ} .

Check DfracDiscarded.

Lemma addrspace_init  :
  ⊢ |==> ∃ γ ,
      stablemap_auth γ ∅  ∗ ( [∗ map] k ↦ v ∈ ∅, stable_ptsto γ k v 1) .


  iMod (ghost_map_alloc (∅ : gmap (word 64) (word 64))) as (stable) "[Hstable _]".
  

  set γspace :=
    {|
      addrspace_tablesummary := stable;
    |}.
      
  iExists γspace.
  iFrame.

  iFrame.

  
    iModIntro.
    iApply big_sepM_empty.
    done.

Qed.

Lemma smap_lookup τ m k v q :
  stablemap_auth τ m  -∗
  stable_ptsto τ k v q -∗
  ⌜m !! k = Some v⌝.
Proof. iApply ghost_map_lookup. Qed.

(*
Lemma smap_lookup_non_drop τ m k v q :
  stablemap_auth τ m  -∗
  stable_ptsto τ k v q -∗
  ⌜m !! k = Some v⌝ ∗  stablemap_auth τ m  ∗ stable_ptsto τ k v q
 .
Proof. iApply ghost_map_lookup_non_drop. Qed.
*)

Lemma smap_lookup_big τ m m' :
  stablemap_auth τ m -∗
  stable_ptstos τ m' 1 -∗
  ⌜m' ⊆ m⌝.
Proof. iApply ghost_map_lookup_big. Qed.

Lemma smap_update {τ m k v} w :
  stablemap_auth τ m  -∗
  stable_ptsto τ k v 1 ==∗
  stablemap_auth τ (<[ k := w ]> m)  ∗
  stable_ptsto τ k w 1.
Proof.
  iApply ghost_map_update. Qed.

 Lemma smap_insert {γ m} k v :
    m !! k = None →
    stablemap_auth γ m  ==∗ stablemap_auth γ (<[k := v]> m)  ∗ stable_ptsto γ k v 1.
 Proof.
   intros ?.
   iIntros "Hctx".
   
   iMod (ghost_map_insert k  v with "Hctx") as "(Hghctx & Hl4ptsto)"; [auto|].  
   iModIntro.
   iFrame.
 Qed.
 
  Lemma smap_delete {γ m k v} :
    stablemap_auth γ m  -∗ stable_ptsto γ k v 1 ==∗ stablemap_auth γ (delete k m).
  Proof.
    iIntros "Hctx".
    iApply (ghost_map_delete with "Hctx").
  Qed.

  
  Lemma smap_insert_big {γ m} m' :
    m' ##ₘ m →
    stablemap_auth γ m  ==∗
    stablemap_auth γ (m' ∪ m)  ∗ ([∗ map] k ↦ v ∈ m', stable_ptsto γ k v 1).
  Proof.
    intros ?.
    iIntros "Hctx".
    iApply (ghost_map_insert_big with "Hctx");auto.

  Qed.

  Theorem smap_update_big {γ m} m0 m1 :
    dom (gset _) m0 = dom (gset _) m1 →
    stablemap_auth γ m  -∗
    ([∗ map] k↦v ∈ m0, stable_ptsto γ k v 1) ==∗
    stablemap_auth γ  (m1 ∪ m)  ∗
        [∗ map] k↦v ∈ m1, stable_ptsto γ k v 1.
  Proof.
    iIntros (?) "Hauth Hfrag".
    iApply (ghost_map_update_big with "Hauth Hfrag");first auto.
  Qed.

   Lemma smap_delete_big {γ m} m0 :
    stablemap_auth γ  m -∗
    ([∗ map] k↦v ∈ m0, stable_ptsto γ k v 1) ==∗
    stablemap_auth γ  (m ∖ m0) .
  Proof.
    iIntros "Hctx".
    iApply (ghost_map_delete_big with "Hctx").
  Qed.
  
End lemmas.

Section definitions_lifted.
  Context  `{!heapG Σ}  `{!addrspaceG Σ} .

  
      
  Definition stablemap_auth_v (γ:addrspace_names) (m:gmap (word 64) (word 64))  : vProp Σ :=
  λ cr3val, ghost_map_auth γ.(addrspace_tablesummary) 1 m.

  
  Definition stable_ptsto_v (γ:addrspace_names) (k:word 64) (v:word 64) q: vProp Σ :=
    λ cr3val,  (ghost_map_elem γ.(addrspace_tablesummary) k (DfracOwn q%Qp) v (*∗
                                    (∃ (entry entry0 entry1 :word 64), L4_L1_ttable_pointstos cr3val k entry entry0 entry1 v )*) )%I .

  Definition stable_ptsto_v_own (γ:addrspace_names) (k:word 64) (v:word 64) q: vProp Σ :=
    λ cr3val,  (ghost_map_elem γ.(addrspace_tablesummary) k (DfracOwn q%Qp) v  )%I .

  Definition stable_ptstos_v (γ:addrspace_names) (m:gmap (word 64) (word 64)) q : vProp Σ :=
  λ cr3val, ([∗ map] k ↦ v ∈ m, stable_ptsto  γ k v q (*∗
                                    (∃ (entry entry0 entry1 :word 64), L4_L1_ttable_pointstos cr3val k entry entry0 entry1 v )*))%I.

End definitions_lifted.

Section lemmas_lifted.
Context  `{!addrspaceG Σ} `{!heapG Σ}  `{!x64hG Σ} .

Check DfracDiscarded.

Lemma smap_lookup_v τ m k v q :
  stablemap_auth_v τ m  -∗
  stable_ptsto_v τ k v q -∗
  ⌜m !! k = Some v⌝.
Proof.
  intro x.

  iIntros "Hauth".
  iIntros "Hptsto".
  
  iApply (ghost_map_lookup with "Hauth").
  unfold stable_ptsto_v.
  iDestruct "Hptsto" as "[Hptsto Hexistentia]".
  iFrame.
Qed.


Lemma smap_lookup_non_drop_v τ m k v q :
  stablemap_auth_v τ m  -∗
  stable_ptsto_v τ k v q -∗
  ⌜m !! k = Some v⌝ ∗  stablemap_auth_v τ m  ∗ stable_ptsto_v τ k v q
 .
 Proof. intro x.
        iIntros "Hauth".

        unfold stable_ptsto_v.
        
        simpl.
        iIntros "Hptsto".
        iDestruct "Hptsto" as "[Hptsto Hl41]".
        iFrame "Hl41".
        iApply (ghost_map_lookup_non_drop with "Hauth").
        iFrame "Hptsto".
 Qed.

Lemma smap_insert_v_v   {γa lsmap} maddr cr3val  fpaddr :
lsmap !! maddr = None →
ghost_map.ghost_map_auth γa.(addrspace_tablesummary) 1 lsmap  -∗  |==>
(stablemap_auth_v γa (<[maddr:=fpaddr]> lsmap) ∗ stable_ptsto_v γa maddr fpaddr 1) cr3val .
Proof.   
 intros ?.
   iIntros "Hctx".
    unfold stablemap_auth_v.
    unfold stable_ptsto_v.
    
   iMod (ghost_map_insert maddr  fpaddr with "Hctx") as "(Hghctx & Hl4ptsto)" ; [auto|].  
   iModIntro.
   iFrame.

(*   iExists entry,entry0,entry1.
   iFrame.                                                          *)
 Qed.

(*
Lemma smap_lookup_big_v τ m m' :
  stablemap_auth_v τ m -∗
  stable_ptstos_v τ m' 1 -∗
  ⌜m' ⊆ m⌝.
Proof.
  intro x.
  iIntros.
  iApply ghost_map_lookup_big.
  iFrame.
Qed.

Lemma smap_update_v  `{!BiBUpd _} {τ m k v} w :
 ( stablemap_auth_v τ m  -∗
  stable_ptsto_v τ k v 1  ==∗
  stablemap_auth_v τ (<[ k := w ]> m)  ∗
  stable_ptsto_v τ k w 1).
Proof.
  intro x.
  iIntros "Hauth".
  iIntros "Hfrag".
  iEval (unfold stablemap_auth_v) in "Hauth".
  iEval (unfold stable_ptsto_v) in "Hfrag".
  rewrite (vprop_bupd _ x).
  rewrite (vprop_bupd_dist _ _ x).
  
  unfold stablemap_auth_v.
  unfold stable_ptsto_v.
  iFrame.
  iApply (ghost_map_update with "Hauth").
  iFrame.
Qed.

 Lemma smap_insert_v  `{!BiBUpd _} {γ m} k v :
   m !! k = None →
   stablemap_auth_v γ m  ==∗ stablemap_auth_v γ (<[k := v]> m)  ∗ stable_ptsto_v γ k v 1.
 Proof.
   intros H x.
   iIntros "Hauth".
   rewrite (vprop_bupd _ x).
   rewrite (vprop_bupd_dist _ _ x).

   unfold stablemap_auth_v.
   unfold stable_ptsto_v.

   iMod (ghost_map_insert k  v with "Hauth") as "(Hghctx & Hl4ptsto)"; [auto|].  
   iModIntro.
   iFrame.
 Qed.
 
  Lemma smap_delete_v  `{!BiBUpd _} {γ m k v} :
   stablemap_auth_v γ m  -∗ stable_ptsto_v γ k v 1 ==∗ stablemap_auth_v γ (delete k m).
  Proof.
    intros x .
    iIntros "Hauth".

    iIntros "Hfrag".
    
   rewrite (vprop_bupd _ x).
   
   unfold stablemap_auth_v.
   iApply (ghost_map_delete with "Hauth").
   iFrame.
  Qed.

  
  Lemma smap_insert_big_v  `{!BiBUpd _} {γ m} m' :
    m' ##ₘ m →
    stablemap_auth_v γ m ==∗
    stablemap_auth_v γ (m' ∪ m)  ∗ ([∗ map] k ↦ v ∈ m', stable_ptsto_v γ k v 1).
  Proof. 
    intros H x.
    iIntros "Hctx".
    
    rewrite (vprop_bupd _ x).
   rewrite (vprop_bupd_dist _ _ x).

   unfold stablemap_auth_v.
   unfold stable_ptsto_v.

    iApply (ghost_map_insert_big with "[Hctx]");auto.
    iApply (H with "Hctx").
    done.

  Qed.

  Theorem smap_update_big_v  `{!BiBUpd _} {γ m} m0 m1 :
    BUpd (dom (gset _) m0 = dom (gset _) m1 →
    stablemap_auth_v γ m  -∗
    [∗ map] k↦v ∈ m0, stable_ptsto_v γ k v 1 ==∗
    stablemap_auth_v γ  (m1 ∪ m)  ∗
        [∗ map] k↦v ∈ m1, stable_ptsto_v γ k v 1).
  Proof.
    intros H x.
    intros x' .
    iIntros "Hauth".

    iApply (H  with "Hauth").
    done.
  Qed.

   Lemma smap_delete_big_v  `{!BiBUpd _} {γ m} m0 :
   BUpd( stablemap_auth_v γ  m -∗
    [∗ map] k↦v ∈ m0, stable_ptsto_v γ k v 1 ==∗
    stablemap_auth_v γ  (m ∖ m0)) .
   Proof.
     intros H x .
     iIntros "Hctx".
     iApply (H with "Hctx").
  Qed.
*)
  
End lemmas_lifted.
