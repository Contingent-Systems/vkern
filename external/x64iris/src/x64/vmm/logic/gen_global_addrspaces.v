(*
---------------------------------------------------------------------------------
| Title: gen_global_addrspaces.v                                                 |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |                                                                       
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| Desc: This file includes the definition of ghost resources for bag of          |
| bag of address spaces m                                                        |
| in Figure 9                                                                    |
|                                                                                |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
| gen_global_addrspaces ghost map of address spaces  m                           |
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
From x64iris Require Import  machine_base (*rules_base*) gen_mem mem_rules gen_addrspace vprop pointwise.
From x64iris Require Import Map ghost_map gmap_own.

From AMD64 Require Import Word PhysMem.

Definition fiveonetwo : Qp := ((1/2)*(1/2)*(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2))%Qp.
  Definition onek : Qp := ((1/2)*(1/2)*(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2)*(1/2))%Qp.
  Definition twok : Qp := ((1/2)*(1/2)*(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2)*(1/2)*(1/2))%Qp.
  Definition frk : Qp := ((1/2)*(1/2)*(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2)*(1/2)*(1/2)*(1/2))%Qp.

  
Set Implicit Arguments.
(** *GHOST RESOURCES *)
Class MaddrspaceG (Σ: gFunctors) :=
  {
    Maddrspace_tablesummaryG :> ghost_mapG Σ (word 64) addrspace_names;
    
  }.

Definition MaddrspaceΣ : gFunctors :=
  #[
     ghost_mapΣ (word 64) addrspace_names
   ].

#[global]
Instance subG_MaddrspaceΣ Σ : subG MaddrspaceΣ Σ → MaddrspaceG Σ.
Proof. solve_inG. Qed.

Record Maddrspace_names := {
    Maddrspace_tablesummary : gname;
}.

Global Instance Maddrspace_names_eta : Settable _ :=
  settable! (@Build_Maddrspace_names) <Maddrspace_tablesummary >.

Section definitions.
Context `{!addrspaceG Σ} `{!MaddrspaceG Σ}.

Definition Mstablemap_auth (γ:Maddrspace_names) (m:gmap (word 64) addrspace_names)  : iProp Σ :=
  ghost_map_auth γ.(Maddrspace_tablesummary) 1 m.

Definition Mstable_ptsto (γ:Maddrspace_names) (k:word 64) (v:addrspace_names) q: iProp Σ :=
  ghost_map_elem γ.(Maddrspace_tablesummary) k (DfracOwn q%Qp) v.

Definition Mstable_ptstos (γ:Maddrspace_names) (m:gmap (word 64) addrspace_names) q : iProp Σ :=
  [∗ map] k ↦ v ∈ m, Mstable_ptsto  γ k v q .


End definitions.

Section lemmas.
Context  `{!addrspaceG Σ} `{!MaddrspaceG Σ}  (* `{!x64hG Σ}*) .

Check DfracDiscarded.

Lemma Maddrspace_init  :
  ⊢ |==> ∃ γ ,
      Mstablemap_auth γ ∅  ∗ ( [∗ map] k ↦ v ∈ ∅, Mstable_ptsto γ k v 1) .


  iMod (ghost_map_alloc (∅ : gmap (word 64) addrspace_names)) as (stable) "[Hstable _]".
  set γspace :=
    {|
      Maddrspace_tablesummary := stable;
      
       |}.
      
  iExists γspace.
  iFrame.

  iFrame.
  iModIntro.
    iApply big_sepM_empty.
    done.

Qed.

Lemma Msmap_lookup τ m k v q :
  Mstablemap_auth τ m  -∗
  Mstable_ptsto τ k v q -∗
  ⌜m !! k = Some v⌝.
Proof. iApply ghost_map_lookup. Qed.

Lemma Msmap_lookup_non_drop τ m k v q :
  Mstablemap_auth τ m  -∗
  Mstable_ptsto τ k v q -∗
  ⌜m !! k = Some v⌝ ∗  Mstablemap_auth τ m  ∗ Mstable_ptsto τ k v q
 .
Proof. iApply ghost_map_lookup_non_drop. Qed.


Lemma Msmap_lookup_big τ m m' :
  Mstablemap_auth τ m -∗
  Mstable_ptstos τ m' 1 -∗
  ⌜m' ⊆ m⌝.
Proof. iApply ghost_map_lookup_big. Qed.

Lemma Msmap_update {τ m k v} w :
  Mstablemap_auth τ m  -∗
  Mstable_ptsto τ k v 1 ==∗
  Mstablemap_auth τ (<[ k := w ]> m)  ∗
  Mstable_ptsto τ k w 1.
Proof. iApply ghost_map_update. Qed.

 Lemma Msmap_insert {γ m} k v :
    m !! k = None →
    Mstablemap_auth γ m  ==∗ Mstablemap_auth γ (<[k := v]> m)  ∗ Mstable_ptsto γ k v 1.
 Proof.
   intros ?.
   iIntros "Hctx".
   
   iMod (ghost_map_insert k  v with "Hctx") as "(Hghctx & Hl4ptsto)"; [auto|].  
   iModIntro.
   iFrame.
 Qed.
 
  Lemma Msmap_delete {γ m k v} :
    Mstablemap_auth γ m  -∗ Mstable_ptsto γ k v 1 ==∗ Mstablemap_auth γ (delete k m).
  Proof.
    iIntros "Hctx".
    iApply (ghost_map_delete with "Hctx").
  Qed.

  
  Lemma Msmap_insert_big {γ m} m' :
    m' ##ₘ m →
    Mstablemap_auth γ m  ==∗
    Mstablemap_auth γ (m' ∪ m)  ∗ ([∗ map] k ↦ v ∈ m', Mstable_ptsto γ k v 1).
  Proof.
    intros ?.
    iIntros "Hctx".
    iApply (ghost_map_insert_big with "Hctx");auto.

  Qed.

  Theorem Msmap_update_big {γ m} m0 m1 :
    dom (gset _) m0 = dom (gset _) m1 →
    Mstablemap_auth γ m  -∗
    ([∗ map] k↦v ∈ m0, Mstable_ptsto γ k v 1) ==∗
    Mstablemap_auth γ  (m1 ∪ m)  ∗
        [∗ map] k↦v ∈ m1, Mstable_ptsto γ k v 1.
  Proof.
    iIntros (?) "Hauth Hfrag".
    iApply (ghost_map_update_big with "Hauth Hfrag");first auto.
  Qed.

   Lemma Msmap_delete_big {γ m} m0 :
    Mstablemap_auth γ  m -∗
    ([∗ map] k↦v ∈ m0, Mstable_ptsto γ k v 1) ==∗
    Mstablemap_auth γ  (m ∖ m0) .
  Proof.
    iIntros "Hctx".
    iApply (ghost_map_delete_big with "Hctx").
  Qed.
  
End lemmas.

Section definitions_lifted.
  Context  `{!addrspaceG Σ} `{!MaddrspaceG Σ}  (*`{!x64hG Σ}*) .
  
  Definition Mstablemap_auth_v (γ:Maddrspace_names) (m:gmap (word 64) addrspace_names)  : vProp Σ :=
  λ cr3val, Mstablemap_auth γ m.

  
  Definition Mstable_ptsto_v (γ:Maddrspace_names)  (v:addrspace_names) q: vProp Σ :=
    λ cr3val, Mstable_ptsto γ cr3val v q .
  

End definitions_lifted.

Section lemmas_lifted.
  Context  `{!addrspaceG Σ} `{!MaddrspaceG Σ} (* `{!x64hG Σ}*) .

  Lemma Msmap_lookup_v τ m v q :
    Mstablemap_auth_v τ m  -∗
    Mstable_ptsto_v τ  v q -∗
    (∃ x, ⌜m !! x = Some v⌝).
  Proof.
    intro k.
    
    iIntros "HMstable_auth".
    
    iIntros "HMstable_ptsto".
    
    unfold Mstablemap_auth_v.
    unfold Mstable_ptsto_v.

    iExists k.
    iApply (ghost_map_lookup with "[HMstable_auth]").
    {
      iFrame.
    }
    iFrame.
  Qed.
  
  (*
  Lemma Msmap_lookup_non_drop_v τ m v q :
  Mstablemap_auth_v τ m  -∗
  Mstable_ptsto_v τ v q -∗
  (∃ k, ⌜m !! k = Some v⌝) ∗  Mstablemap_auth_v τ m  ∗ Mstable_ptsto_v τ v q .
 Proof.
   intro k.
   
   iIntros "HMstable_auth".
   
   iIntros "HMstable_ptsto".
   
   unfold Mstablemap_auth_v.
   unfold Mstable_ptsto_v.

   
   iExists k.
   iApply (ghost_map_lookup_non_drop with "[HMstable_auth ]").
   {
     iFrame.
   }
   

   iFrame.
 Qed.

 Lemma Msmap_lookup_big_v τ m m' :
   Mstablemap_auth_v τ m -∗
   Mstable_ptstos_v τ m' 1 -∗
  ⌜m' ⊆ m⌝.
 Proof. intro x. iApply ghost_map_lookup_big. Qed.
*)
 (*
 
 Lemma Msmap_update_v  `{!BiBUpd _} {τ m k v} w :
   Mstablemap_auth_v τ m  -∗  Mstable_ptsto_v τ k v 1 ==∗
     Mstablemap_auth_v τ (<[ k := w ]> m)  ∗ Mstable_ptsto_v τ k w 1.
 Proof.
 intro x.
  iIntros "Hauth".
  iIntros "Hfrag".
  iEval (unfold Mstablemap_auth_v) in "Hauth".
  iEval (unfold Mstable_ptsto_v) in "Hfrag".
  rewrite (vprop_bupd _ x).
  rewrite (vprop_bupd_dist _ _ x).
  
  unfold Mstablemap_auth_v.
  unfold Mstable_ptsto_v.
  iFrame.
  iApply (ghost_map_update with "Hauth").
  iFrame.
   
 Qed.

 Lemma Msmap_insert_v  `{!BiBUpd _} {γ m} k v :
   
    m !! k = None →
    Mstablemap_auth_v γ m  ==∗ Mstablemap_auth_v γ (<[k := v]> m)  ∗ Mstable_ptsto_v γ k v 1.
 Proof.
   intros H x.
   iIntros "Hauth".
   rewrite (vprop_bupd _ x).
   rewrite (vprop_bupd_dist _ _ x).

   unfold Mstablemap_auth_v.
   unfold Mstable_ptsto_v.

   iMod (ghost_map_insert k  v with "Hauth") as "(Hghctx & Hl4ptsto)"; [auto|].  
   iModIntro.
   iFrame.

 Qed.

  Lemma Msmap_delete_v `{!BiBUpd _} {γ m k v} :
     Mstablemap_auth_v γ m  -∗ Mstable_ptsto_v γ k v 1 ==∗
                        Mstablemap_auth_v γ (delete k m).
  Proof.
    intros x .
    iIntros "Hauth".
     
    iIntros "Hfrag".
    
   rewrite (vprop_bupd _ x).
   
   unfold Mstablemap_auth_v.
   iApply (ghost_map_delete with "Hauth").
   iFrame.
    
  Qed.
*)
  (*
  Lemma Msmap_insert_big_v  `{!BiBUpd _} {γ m} m' :
   BUpd ( m' ##ₘ m →
    Mstablemap_auth γ m ==∗
    Mstablemap_auth γ (m' ∪ m)  ∗ ([∗ map] k ↦ v ∈ m', Mstable_ptsto γ k v 1)).
  Proof.
    intros H ts.

    iIntros "Hctx".
    iApply (H with "Hctx");auto.

  Qed.

  Theorem Msmap_update_big_v  `{!BiBUpd _} {γ m} m0 m1 :
    BUpd(
        dom (gset _) m0 = dom (gset _) m1 →
       Mstablemap_auth_v γ m  -∗
    [∗ map] k↦v ∈ m0, Mstable_ptsto_v γ k v 1 ==∗
   ( Mstablemap_auth_v γ  (m1 ∪ m)  ∗
        [∗ map] k↦v ∈ m1, Mstable_ptsto_v γ k v 1)).
  Proof.
    intros H ts sa.
    iIntros "Hauth".
    iApply (H with "Hauth").
    done.

  Qed.

   Lemma Msmap_delete_big_v  `{!BiBUpd _} {γ m} m0 :
   BUpd( Mstablemap_auth_v γ  m -∗
    ([∗ map] k↦v ∈ m0, Mstable_ptsto_v γ k v 1) ==∗
    Mstablemap_auth_v γ  (m ∖ m0) ).
   Proof.
     intros H x .
     iIntros "Hctx".
     iApply (H with "Hctx").
   Qed.
   *)
  
  End lemmas_lifted.
