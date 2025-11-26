(*
---------------------------------------------------------------------------------
| Title: modal_virt.v                                                            |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |                                                                       
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| Desc: This file includes the definitions for address space modality  [r]P      |
|                                                                                |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
| modal_virt.v implements [r]P                                                   |
|                                                                                |
-------------------------------------------------------------------------------
 *)

From iris.algebra Require Export auth gmap frac agree excl list.
From iris.proofmode Require Import base tactics classes.

From x64iris Require Import notation x64semantics wp_state_interp.
From x64iris Require Import gen_addrspace addr_reg lang iris_extra machine_base pte_pointsto virtual_pointsto pointwise  vprop.

Import interface.bi.
Import derived_laws.bi.
Import derived_laws_later.bi.

Set Default Proof Using "Type".

Section defs.
  Context `{!heapG Σ}  .

  (** *[p]P *)
  Definition lp_virtmem_def (p:word 64) (P:vProp Σ): vProp Σ:= λ _, P p.
  
  Notation "◇[ p ] P" := (lp_virtmem_def p P) (at level 20, p at level 9, P at level 20,
                           format "◇[ p ] P").

  Lemma modalvirt_sep p (P Q:vProp Σ) : ◇[ p ] (P ∗ Q) ⊣⊢ ◇[ p ] P ∗ ◇[ p ] Q.
  Proof.
    rewrite /lp_virtmem_def. apply (anti_symm _); auto using sep_mono.
  Qed.
  Lemma modalvirt_mono p P Q : (P  ⊢ Q ) →  ◇[ p ] P ⊢ ◇[ p ] Q.
  Proof.
    intro H.
    intro x.
    iIntros.
    unfold lp_virtmem_def.
    iApply H.
    
    done.
  Qed.
        
  Lemma modalvirt_True p : ◇[ p ] True ⊣⊢ True.
  Proof.
    unfold lp_virtmem_def. apply (anti_symm _); auto.
  Qed.
  
  
  Lemma modalvirt_emp  `{!BiAffine PROP}  p : ◇[ p ]  emp ⊣⊢ emp.
  Proof.
    
    rewrite   modalvirt_True.
    done.
  Qed.
  
  Lemma modalvirt_or p P Q : ◇[ p ] (P ∨ Q) ⊣⊢ ◇[ p ] P ∨ ◇[ p ] Q.
  Proof.
    rewrite /lp_virtmem_def. apply (anti_symm _); auto. 
  Qed.
  
  Lemma modalvirt_and p P Q : ◇[ p ] (P ∧ Q) ⊣⊢ ◇[ p ] P ∧ ◇[ p ] Q.
  Proof.
    rewrite /lp_virtmem_def. apply (anti_symm _); auto. 
  Qed.
    
  
(* Coercion *) 
 Definition pure_vprop (P : iPropI Σ) : vProp Σ := fun _=> P.
 Definition Fact (P : vProp Σ) :=   forall r r', P r ⊣⊢ P r'.
   
 Lemma modalvirt_noncontextual_unfold p (P : iPropI Σ) :
  Fact (pure_vprop P) ->  ◇[ p ] (pure_vprop P) ⊣⊢ (pure_vprop P) .
 Proof.
   
   intro H.
   
   intro x.
   unfold lp_virtmem_def.
   unfold pure_vprop.
   done.
 Qed.
 

End defs.

  
