(*
---------------------------------------------------------------------------------
| Title: pte_pointsto.v                                                          |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |                                                                       
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| Desc: This file includes the virtual pte pointsto --vpte--> in Section 5.2     |
|                                                                                |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
| pte_pointsto.v implements --vpte--> in Section 5.2                             |
|                                                                                |
-------------------------------------------------------------------------------
 *)

From RecordUpdate Require Import RecordSet.
Import RecordSetNotations.

From stdpp Require Import finite.
From iris.algebra Require Import gmap agree dfrac.
From iris.proofmode Require Import base tactics classes.
From iris.base_logic Require Export lib.own lib.ghost_map.
From iris.bi.lib Require Import fractional.

From x64iris Require Import  machine_base (*rules_base *) mem_rules.
From x64iris Require Import Map ghost_map gmap_own.
From x64iris Require Import current_axioms pointwise
  wp_state_interp
  addr_reg
  lang
  iris_extra
  machine_base
  gen_mem
  gen_reg
  mem_rules
  gen_addrspace
 (* reg_rules*)
  wp_hoare_d
  phys_mem_pointsto
  gen_global_addrspaces vprop.

From AMD64 Require Import Word PhysMem.


Section pte_pointsto.
  Context `{!heapG Σ}   `{!addrspaceG Σ} `{!MaddrspaceG Σ}   .


   
    
  Definition pte_pointsto  (γ: Maddrspace_names) (vaddr :word 64) (paddr:word 64) (val:word 64) (q:Qp)   : vProp Σ :=
    ( ∃ (γa:addrspace_names),
        Mstable_ptsto_v  γ   γa 1  ∗ 
        stable_ptsto_v γa vaddr  q paddr ∗  
        pmapsto paddr  1 val)%I.

  Definition pte_pointsto_q (γ: Maddrspace_names) (vaddr :word 64) (paddr:word 64) (val:word 64) (q:Qp)   : vProp Σ :=
    ( ∃ (γa:addrspace_names) qvalid, Mstable_ptsto_v γ  γa 1%Qp∗ 
    
        stable_ptsto_v γa vaddr   q paddr  ∗  
        pmapsto paddr  qvalid val)%I.

    Definition pte_pointsto_qs_qp (γ: Maddrspace_names) (vaddr :word 64) (paddr:word 64) (val:word 64) (q:Qp) (qvalid:Qp)  : vProp Σ :=
    ( ∃ (γa:addrspace_names) , Mstable_ptsto_v γ γa 1 ∗ 
    
        stable_ptsto_v γa vaddr   q paddr  ∗  
        pmapsto paddr  qvalid val)%I.
    
    Definition pte_pointsto_qm_qp (γ: Maddrspace_names) (vaddr :word 64) (paddr:word 64) (val:word 64) (q:Qp) (qm:Qp)  : vProp Σ :=
    ( ∃ (γa:addrspace_names) , Mstable_ptsto_v γ γa qm ∗ 
    
        stable_ptsto_v γa vaddr   q paddr  ∗  
        pmapsto paddr  1 val)%I.
    Definition pte_pointsto_qm_qs_qp (γ: Maddrspace_names) (vaddr :word 64) (paddr:word 64) (val:word 64) qp (qs:Qp) (qm:Qp)  : vProp Σ :=
    ( ∃ (γa:addrspace_names) , Mstable_ptsto_v γ γa qm ∗ 
    
        stable_ptsto_v γa vaddr   qs paddr  ∗  
        pmapsto paddr  qp val)%I.
    
    
   
End pte_pointsto.
