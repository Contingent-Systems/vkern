(*
---------------------------------------------------------------------------------
| Title: gen_direct_paddrs.v                                                     |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |                                                                       
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| Desc: This file includes the definition of ghost map for direct mappings for   |
| constructing the virtual points to assertions for page table addresses         |
| Ξ in Figure 9
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
| gen_direct_paddrs.v implements the ghost map Ξ                                 |
|                                                                                |
-------------------------------------------------------------------------------
 *)

From RecordUpdate Require Import RecordSet.
Import RecordSetNotations.

From stdpp Require Import finite.
From iris.algebra Require Import gmap agree dfrac.
From iris.proofmode Require Import base tactics classes.
From iris.base_logic Require Export lib.own.
From iris.bi.lib Require Import fractional.
From x64iris Require Import  machine_base (*rules_base*)  machine_defs machine_lemmas current_axioms gen_addrspace gen_mem mem_rules wp_state_interp wp_hoare_d.
From x64iris Require Import Map ghost_map gmap_own vprop.
From x64iris Require Import  pointwise.

From AMD64 Require Import Word PhysMem.

Definition fiveonetwo : Qp := ((1/2)*(1/2)*(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2))%Qp.
  Definition onek : Qp := ((1/2)*(1/2)*(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2)*(1/2))%Qp.
  Definition twok : Qp := ((1/2)*(1/2)*(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2)*(1/2)*(1/2))%Qp.
  Definition frk : Qp := ((1/2)*(1/2)*(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2)*(1/2)*(1/2)*(1/2))%Qp.

  
Set Implicit Arguments.
(** *GHOST RESOURCES *)
Class directmappingG (Σ: gFunctors) :=
  {
    directmapping_tablesummaryG :> ghost_mapG Σ (word 64) nat;
    
  }.

Definition directmappingΣ : gFunctors :=
  #[
     ghost_mapΣ (word 64) nat
   ].

#[global]
Instance subG_directmappingΣ Σ : subG directmappingΣ Σ → directmappingG Σ.
Proof. solve_inG. Qed.
(*
Record directmapping_names := {
    directmapping_tablesummary : gname;
}.

Global Instance directmapping_names_eta : Settable _ :=
  settable! (@Build_directmapping_names) <directmapping_tablesummary >.
*)
Section definitions.
Context `{!addrspaceG Σ} `{!directmappingG Σ} .

Definition directtablemap_auth (γ:addrspace_names) (m:gmap (word 64) nat)  : iProp Σ :=
  ghost_map_auth γ.(addrspace_tablesummary) 1 m.

Definition directtable_ptsto (γ:addrspace_names) (k:word 64) (v:nat) q: iProp Σ :=
  ghost_map_elem γ.(addrspace_tablesummary) k (DfracOwn q%Qp) v.

Definition directtable_ptstos (γ:addrspace_names) (m:gmap (word 64) nat) q : iProp Σ :=
  [∗ map] k ↦ v ∈ m, directtable_ptsto  γ k v q .

End definitions.

Section lemmas.
Context  `{!directmappingG Σ} `{!x64hG Σ} .

Check DfracDiscarded.

Lemma directmapping_init  :
  ⊢ |==> ∃ γ ,
      directtablemap_auth γ ∅  ∗ ( [∗ map] k ↦ v ∈ ∅, directtable_ptsto γ k v 1) .


  iMod (ghost_map_alloc (∅ : gmap (word 64) nat)) as (directtable) "[Hdirecttable _]".
  

  set γspace :=
    {|
      addrspace_tablesummary := directtable;
    |}.
      
  iExists γspace.
  iFrame.

  iFrame.

  
    iModIntro.
    iApply big_sepM_empty.
    done.

Qed.

Lemma dmap_lookup τ m k v q :
  directtablemap_auth τ m  -∗
  directtable_ptsto τ k v q -∗
  ⌜m !! k = Some v⌝.
Proof. iApply ghost_map_lookup. Qed.


Lemma dmap_lookup_non_drop τ m k v q :
  directtablemap_auth τ m  -∗
  directtable_ptsto τ k v q -∗
  ⌜m !! k = Some v⌝ ∗  directtablemap_auth τ m  ∗ directtable_ptsto τ k v q
 .
Proof. iApply ghost_map_lookup_non_drop. Qed.


Lemma dmap_lookup_big τ m m' :
  directtablemap_auth τ m -∗
  directtable_ptstos τ m' 1 -∗
  ⌜m' ⊆ m⌝.
Proof. iApply ghost_map_lookup_big. Qed.

Lemma dmap_update {τ m k v} w :
  directtablemap_auth τ m  -∗
  directtable_ptsto τ k v 1 ==∗
  directtablemap_auth τ (<[ k := w ]> m)  ∗
  directtable_ptsto τ k w 1.
Proof.
  iApply ghost_map_update. Qed.

 Lemma dmap_insert {γ m} k v :
    m !! k = None →
    directtablemap_auth γ m  ==∗ directtablemap_auth γ (<[k := v]> m)  ∗ directtable_ptsto γ k v 1.
 Proof.
   intros ?.
   iIntros "Hctx".
   
   iMod (ghost_map_insert k  v with "Hctx") as "(Hghctx & Hl4ptsto)"; [auto|].  
   iModIntro.
   iFrame.
 Qed.
 
  Lemma dmap_delete {γ m k v} :
    directtablemap_auth γ m  -∗ directtable_ptsto γ k v 1 ==∗ directtablemap_auth γ (delete k m).
  Proof.
    iIntros "Hctx".
    iApply (ghost_map_delete with "Hctx").
  Qed.

  
  Lemma dmap_insert_big {γ m} m' :
    m' ##ₘ m →
    directtablemap_auth γ m  ==∗
    directtablemap_auth γ (m' ∪ m)  ∗ ([∗ map] k ↦ v ∈ m', directtable_ptsto γ k v 1).
  Proof.
    intros ?.
    iIntros "Hctx".
    iApply (ghost_map_insert_big with "Hctx");auto.

  Qed.

  Theorem dmap_update_big {γ m} m0 m1 :
    dom (gset _) m0 = dom (gset _) m1 →
    directtablemap_auth γ m  -∗
    ([∗ map] k↦v ∈ m0, directtable_ptsto γ k v 1) ==∗
    directtablemap_auth γ  (m1 ∪ m)  ∗
        [∗ map] k↦v ∈ m1, directtable_ptsto γ k v 1.
  Proof.
    iIntros (?) "Hauth Hfrag".
    iApply (ghost_map_update_big with "Hauth Hfrag");first auto.
  Qed.

   Lemma dmap_delete_big {γ m} m0 :
    directtablemap_auth γ  m -∗
    ([∗ map] k↦v ∈ m0, directtable_ptsto γ k v 1) ==∗
    directtablemap_auth γ  (m ∖ m0) .
  Proof.
    iIntros "Hctx".
    iApply (ghost_map_delete_big with "Hctx").
  Qed.
  
End lemmas.

Section definitions_lifted.
  Context  `{!heapG Σ}  `{!directmappingG Σ} .

  
      
  Definition directtablemap_auth_v (γ:addrspace_names) (m:gmap (word 64) nat)  : vProp Σ :=
  λ cr3val, ghost_map_auth γ.(addrspace_tablesummary) 1 m.

  
  Definition directtable_ptsto_v (γ:addrspace_names) (k:word 64) (v:nat) q: vProp Σ :=
    λ cr3val,  (ghost_map_elem γ.(addrspace_tablesummary) k (DfracOwn q%Qp) v (*∗
                                    (∃ (entry entry0 entry1 :word 64), L4_L1_ttable_pointstos cr3val k entry entry0 entry1 v )*) )%I .

  Definition directtable_ptsto_v_own (γ:addrspace_names) (k:word 64) (v:nat) q: vProp Σ :=
    λ cr3val,  (ghost_map_elem γ.(addrspace_tablesummary) k (DfracOwn q%Qp) v  )%I .

  Definition directtable_ptstos_v (γ:addrspace_names) (m:gmap (word 64) nat) q : vProp Σ :=
  λ cr3val, ([∗ map] k ↦ v ∈ m, directtable_ptsto  γ k v q (*∗
                                    (∃ (entry entry0 entry1 :word 64), L4_L1_ttable_pointstos cr3val k entry entry0 entry1 v )*))%I.

End definitions_lifted.

Section lemmas_lifted.
Context  `{!directmappingG Σ} `{!heapG Σ}  `{!x64hG Σ} .

Check DfracDiscarded.

Lemma dmap_lookup_v τ m k v q :
  directtablemap_auth_v τ m  -∗
  directtable_ptsto_v τ k v q -∗
  ⌜m !! k = Some v⌝.
Proof.
  intro x.

  iIntros "Hauth".
  iIntros "Hptsto".
  
  iApply (ghost_map_lookup with "Hauth").
  unfold directtable_ptsto_v.
  iDestruct "Hptsto" as "[Hptsto Hexistentia]".
  iFrame.
Qed.


Lemma dmap_lookup_non_drop_v τ m k v q :
  directtablemap_auth_v τ m  -∗
  directtable_ptsto_v τ k v q -∗
  ⌜m !! k = Some v⌝ ∗  directtablemap_auth_v τ m  ∗ directtable_ptsto_v τ k v q
 .
 Proof. intro x.
        iIntros "Hauth".

        unfold directtable_ptsto_v.
        
        simpl.
        iIntros "Hptsto".
        iDestruct "Hptsto" as "[Hptsto Hl41]".
        iFrame "Hl41".
        iApply (ghost_map_lookup_non_drop with "Hauth").
        iFrame "Hptsto".
 Qed.

Lemma dmap_insert_v_v   {γa ldmap} maddr cr3val  fpaddr :
ldmap !! maddr = None →
ghost_map.ghost_map_auth γa.(addrspace_tablesummary) 1 ldmap  -∗  |==>
(directtablemap_auth_v γa (<[maddr:=fpaddr]> ldmap) ∗ directtable_ptsto_v γa maddr fpaddr 1) cr3val .
Proof.   
 intros ?.
   iIntros "Hctx".
    unfold directtablemap_auth_v.
    unfold directtable_ptsto_v.
    
   iMod (ghost_map_insert maddr  fpaddr with "Hctx") as "(Hghctx & Hl4ptsto)" ; [auto|].  
   iModIntro.
   iFrame.

(*   iExists entry,entry0,entry1.
   iFrame.                                                          *)
 Qed.

(*
Lemma dmap_lookup_big_v τ m m' :
  directtablemap_auth_v τ m -∗
  directtable_ptstos_v τ m' 1 -∗
  ⌜m' ⊆ m⌝.
Proof.
  intro x.
  iIntros.
  iApply ghost_map_lookup_big.
  iFrame.
Qed.

Lemma dmap_update_v  `{!BiBUpd _} {τ m k v} w :
 ( directtablemap_auth_v τ m  -∗
  directtable_ptsto_v τ k v 1  ==∗
  directtablemap_auth_v τ (<[ k := w ]> m)  ∗
  directtable_ptsto_v τ k w 1).
Proof.
  intro x.
  iIntros "Hauth".
  iIntros "Hfrag".
  iEval (unfold directtablemap_auth_v) in "Hauth".
  iEval (unfold directtable_ptsto_v) in "Hfrag".
  rewrite (vprop_bupd _ x).
  rewrite (vprop_bupd_dist _ _ x).
  
  unfold directtablemap_auth_v.
  unfold directtable_ptsto_v.
  iFrame.
  iApply (ghost_map_update with "Hauth").
  iFrame.
Qed.

 Lemma dmap_insert_v  `{!BiBUpd _} {γ m} k v :
   m !! k = None →
   directtablemap_auth_v γ m  ==∗ directtablemap_auth_v γ (<[k := v]> m)  ∗ directtable_ptsto_v γ k v 1.
 Proof.
   intros H x.
   iIntros "Hauth".
   rewrite (vprop_bupd _ x).
   rewrite (vprop_bupd_dist _ _ x).

   unfold directtablemap_auth_v.
   unfold directtable_ptsto_v.

   iMod (ghost_map_insert k  v with "Hauth") as "(Hghctx & Hl4ptsto)"; [auto|].  
   iModIntro.
   iFrame.
 Qed.
 
  Lemma dmap_delete_v  `{!BiBUpd _} {γ m k v} :
   directtablemap_auth_v γ m  -∗ directtable_ptsto_v γ k v 1 ==∗ directtablemap_auth_v γ (delete k m).
  Proof.
    intros x .
    iIntros "Hauth".

    iIntros "Hfrag".
    
   rewrite (vprop_bupd _ x).
   
   unfold directtablemap_auth_v.
   iApply (ghost_map_delete with "Hauth").
   iFrame.
  Qed.

  
  Lemma dmap_insert_big_v  `{!BiBUpd _} {γ m} m' :
    m' ##ₘ m →
    directtablemap_auth_v γ m ==∗
    directtablemap_auth_v γ (m' ∪ m)  ∗ ([∗ map] k ↦ v ∈ m', directtable_ptsto_v γ k v 1).
  Proof. 
    intros H x.
    iIntros "Hctx".
    
    rewrite (vprop_bupd _ x).
   rewrite (vprop_bupd_dist _ _ x).

   unfold directtablemap_auth_v.
   unfold directtable_ptsto_v.

    iApply (ghost_map_insert_big with "[Hctx]");auto.
    iApply (H with "Hctx").
    done.

  Qed.

  Theorem dmap_update_big_v  `{!BiBUpd _} {γ m} m0 m1 :
    BUpd (dom (gset _) m0 = dom (gset _) m1 →
    directtablemap_auth_v γ m  -∗
    [∗ map] k↦v ∈ m0, directtable_ptsto_v γ k v 1 ==∗
    directtablemap_auth_v γ  (m1 ∪ m)  ∗
        [∗ map] k↦v ∈ m1, directtable_ptsto_v γ k v 1).
  Proof.
    intros H x.
    intros x' .
    iIntros "Hauth".

    iApply (H  with "Hauth").
    done.
  Qed.

   Lemma dmap_delete_big_v  `{!BiBUpd _} {γ m} m0 :
   BUpd( directtablemap_auth_v γ  m -∗
    [∗ map] k↦v ∈ m0, directtable_ptsto_v γ k v 1 ==∗
    directtablemap_auth_v γ  (m ∖ m0)) .
   Proof.
     intros H x .
     iIntros "Hctx".
     iApply (H with "Hctx").
  Qed.
*)
  
End lemmas_lifted.
