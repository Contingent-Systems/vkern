(*
---------------------------------------------------------------------------------
| Title: pte_defs.v                                                              |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |                                                                       
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| Desc: This file includes page table tree specific definitions and              |
| continue to expand. These definitions are related to indices to page tables    |
| shifts for the fields accesses etc.                                            |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
| pte_defs.v implements Figure 14                                                |
|                                                                                |
-------------------------------------------------------------------------------
 *)
From iris.bi Require Import plainly.
From iris.proofmode Require Import proofmode modality_instances.
From iris.prelude Require Import options.

From iris.algebra Require Import excl_auth   gmap_view gset .

From stdpp Require Import numbers list_numbers.
From iris.base_logic Require Import invariants .
From AMD64 Require Import   Word Instructions .


Require Import List.
Require Import AMD64.PhysMem.

Section pte_defs.
  Parameter G_PAGEEX : word 64.
  Parameter G_PTE_ADDR_TO_PHYS_PFN : word 64.
  Parameter avalid2 : (ge 64 2).
  Parameter avalid1 : (ge 64 1).
  Parameter avalid3 : (ge 64 3).
  Parameter avalid52 : (ge 64 52).
  Parameter L_alloc_failed : word 64.
  Parameter L_entry_not_present : word 64.
  Parameter L_exit :word 64.
  Parameter L_skipalloc : word 64.
  Parameter G_pte_init : word 64.
  Parameter L_skip_alloc : word 64.

  Parameter L_skip_alloc_off : word 32.
  Parameter KERNBASE : nat.
  Definition offset := (natToWord 64 KERNBASE).
  Definition offsetmin := (^~ (natToWord 64 KERNBASE)).


  Parameter min_alloc : word 64.
 Parameter max_alloc : word 64.
    

     
    Print dfrac.
    Print Qp.
    Check big_sepM_lookup_acc.

    Parameter Zero : nat .
    Parameter Stale : nat.
    Print seq.

    Definition consta := (natToWord 32 18446744073709551613).
    Definition constb := (natToWord 32 18446744073709551611).
    Definition constc := (natToWord 64 1099511627775).
    Definition constd := (natToWord 64 18442240474082185215).
    Definition conste := (natToWord 32 18446744073709551614).
    Definition constf := (natToWord 64 1099511627775).
  
    Definition entrypfn entry  := (wshiftll (wshiftll entry (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                    (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))).

    
    Definition wnegate {sz:nat} (w:word sz) : word sz := (wnot w) ^+ (wone sz).
    Parameter KERN_BASE : word 64.
    
    Parameter L_alloc_failed_off : word 32.
    Parameter L_exit_off: word 32.
    Parameter L_p2v: word 64.                                  
    Parameter G_PML4EX : word 64.
    Parameter G_PDPEX  : word 64.
    
    Parameter G_PDEX : word 64.
    Parameter G_PTEX : word 64.
    Parameter G_pte_get_next_table : word 64.
    Parameter L_walkpgdir_exit : word 64 . 
    Parameter G_walkpgdir : word 64.
    Parameter L_page_table_not_found : word 64. 
    Parameter L_entry_present_off : word 32.
    Parameter L_alloc_not_successfull_off:word 32. 
    (*  Parameter min_alloc : word 64 .
  Parameter max_alloc :     word 64.*)
    
    
    Parameter L_pte_init_off : word 64.
    
    Parameter L_pte_init_func :word 64.
    Parameter L_alloc_path : word 64.
    Definition d1 := (DfracOwn 1).
    
    Definition of8 : Qp := ((1/2)*(1/2)*(1/2)). 
    Definition q8 q : Qp := (q*of8)%Qp.
    Definition w16_64 := WordImpl.concat (WordImpl.zero 59) (WordImpl.concat (WordImpl.one 1) (WordImpl.zero 4)).
    Definition w32_64 := WordImpl.concat (WordImpl.zero 58) (WordImpl.concat (WordImpl.one 1) (WordImpl.zero 5)).
    Definition w24_64 := WordImpl.concat (WordImpl.zero 59) (WordImpl.concat (WordImpl.one 1) (WordImpl.concat (WordImpl.one 1) (WordImpl.zero 3))).
    
    Definition w36_64 := WordImpl.concat (WordImpl.zero 58) (WordImpl.concat (WordImpl.one 1) (WordImpl.concat (WordImpl.zero 2) (WordImpl.concat (WordImpl.one 1) (WordImpl.zero 2)))).
    
    Definition pte_initialized_dep E :=
      ((((E
            ^& WordImpl.concat (WordImpl.zero 32) consta
            ^| WordImpl.concat (WordImpl.zero 32) (natToWord 32 2))
           ^& WordImpl.concat (WordImpl.zero 32) constb
           ^| WordImpl.concat (WordImpl.zero 32) (natToWord 32 4))
          ^& WordImpl.concat (WordImpl.zero 32) conste) ^| 
         wone 64).
  Definition pte_initialized E := (E ^| wone 64).
  
  Definition table_root E :=
    (wshiftll
       (wshiftll
          E
          (WordImpl.concat (WordImpl.zero 56)
             (WordImpl.from_nat 8 12
                ^& WordImpl.concat (WordImpl.zero 2)
                WO~1~1~1~1~1~1)) ^& constf)
       (WordImpl.concat (WordImpl.zero 56)
          (natToWord 8 12
             ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))
       ^+ natToWord 64 KERNBASE).
  
  
  Definition offset_of_vaddr_l4 va :=
    wshiftll (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 39 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
      (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)).
  
  (** *accessing an l3 index of an address va whose l4 index is already accessed *)
  Definition offset_of_vaddr_l3 va :=
    (wshiftll
       (wshiftll va
          (WordImpl.concat (WordImpl.zero 56)
             (WordImpl.from_nat 8 15 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))
          ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
       (WordImpl.concat (WordImpl.zero 56)
          (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))).
  
  
  Definition offset_of_vaddr_l2 va :=
    (wshiftll
       (wshiftll va
          (WordImpl.concat (WordImpl.zero 56)
             (WordImpl.from_nat 8 12
                ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))
          ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
       (WordImpl.concat (WordImpl.zero 56)
          (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))).
                   
End pte_defs.
