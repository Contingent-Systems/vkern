(*
---------------------------------------------------------------------------------
| Title: virtual_pointsto.v                                                      |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |                                                                       
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| Desc: This file defines virtual pointsto --v--> in Figure 3                    |
|                                                                                |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
| virtual_pointsto.v defines virtual pointsto --v--> in Figure 3                 |
|                                                                                |
-------------------------------------------------------------------------------
 *)


From RecordUpdate Require Import RecordSet.
Import RecordSetNotations.

From iris.bi Require Export weakestpre.
From iris.prelude Require Import options.

From iris.bi Require Export derived_laws derived_connectives.
From stdpp Require Import gmap gmultiset.
From iris.algebra Require Import monoid cmra.
From iris.base_logic Require Import upred bi own.
From stdpp Require Import finite fin_maps.
From iris.algebra Require Import gmap agree dfrac.
From iris.proofmode Require Import base tactics classes.
From iris.base_logic Require Export lib.own.
From iris.bi.lib Require Import fractional .
From x64iris Require Import  machine_base (*rules_base*).
From x64iris Require Import Map ghost_map gmap_own.
From x64iris Require Import wp_state_interp tactics pointwise gen_reg reg_rules machine_base.

From iris.bi Require Export weakestpre.
From iris.prelude Require Import options.
Import uPred.

From iris.bi Require Export derived_laws derived_connectives.
From stdpp Require Import gmap gmultiset.
From iris.algebra Require Import monoid cmra.
From iris.base_logic Require Import upred bi own.
From x64iris Require Import CC_ectx_lifting
  CC_ectxi_language CC_ectx_lifting weakestpre
  gen_addrspace gen_global_addrspaces vprop
  gen_mem
  gen_reg
  mem_rules
  phys_mem_pointsto.
From x64iris Require Export lang .
From iris.proofmode Require Import tactics.
From stdpp Require Import fin_maps.

Import interface.bi.

Import derived_laws.bi.
Import derived_laws_later.bi.
  (*current_axioms
  wp_state_interp
  weakestpre
  addr_reg
  CC_ectx_lifting
  CC_ectxi_language CC_ectx_lifting
  lang
  iris_extra
  machine_base
  gen_mem
  gen_reg
  mem_rules
  gen_addrspace
  reg_rules
  wp_hoare_d
  phys_mem_pointsto
  pointwise
  gen_global_addrspaces vprop.*)

From AMD64 Require Import Word PhysMem.
Import interface.bi.

Import derived_laws.bi.
Import derived_laws_later.bi.

Section virtual_pointsto.
  Context `{!heapG Σ} `{!addrspaceG Σ}  `{!MaddrspaceG Σ} . 
  Print DfracOwn.
  
  Parameter instrDecode : (list (word 8)) -> expr.
  Definition virtual_pointsto (γ: Maddrspace_names)  (maddr :word 64) (v:word 64) (qm q:Qp) : vProp Σ :=
    (∃ (paddr :word 64)  (γa: addrspace_names),
       Mstable_ptsto_v γ γa qm ∗
         stable_ptsto_v γa maddr  q paddr ∗
          pmapsto paddr  1 v
                   )%I.

  Definition virtual_pointsto_qm  (γ: Maddrspace_names)   (maddr :word 64) (v:word 64) q: vProp Σ :=
    (∃ (paddr :word 64)   (γa: addrspace_names),
       Mstable_ptsto_v γ  γa q  ∗
         stable_ptsto_v γa maddr q paddr  ∗
          pmapsto paddr  1 v
    )%I.

  
  Definition virtual_pointsto_qs_qp (γ: Maddrspace_names)   (maddr :word 64) (v:word 64) (qs:Qp) (qp:Qp) : vProp Σ :=
    (∃ (paddr :word 64)  (γa: addrspace_names),
       Mstable_ptsto_v γ γa qp ∗
         stable_ptsto_v γa maddr  qs paddr  ∗
          pmapsto paddr  (qp) v
    )%I.
  Definition virtual_pointsto_qm_qs_qp  (γ: Maddrspace_names)  (maddr :word 64) (v:word 64) (qm:Qp)(qs:Qp) (qp:Qp) : vProp Σ :=
    (∃ (paddr :word 64)   (γa: addrspace_names),
       Mstable_ptsto_v γ  γa qm∗
         stable_ptsto_v γa maddr   qs paddr  ∗
          pmapsto paddr  (qp) v
    )%I.

  Definition virtual_pointsto_qs  (γ: Maddrspace_names)  (maddr :word 64) (v:word 64) (qs:Qp): vProp Σ :=
    (∃ (paddr :word 64)   (γa: addrspace_names) (qp:Qp),
       Mstable_ptsto_v γ γa qp ∗
         stable_ptsto_v γa maddr  qs paddr  ∗
          pmapsto paddr  (qp) v
                   )%I.


  Notation "w ↦v{ q } vm" := (virtual_pointsto w  q vm)
  (at level 20, q at level 50, format "w ↦v{ q } vm") : bi_scope.
  Notation "w  ↦v vm" := (virtual_pointsto w  1 vm) (at level 20) : bi_scope.

  Notation "w ↦v{ q } -" := (∃ vm, w ↦v{ q } vm)%I
  (at level 20, q at level 50, format "w ↦v{ q }  -") : bi_scope.
  Notation "w  ↦v -" := (w  ↦v{0} -)%I (at level 20) : bi_scope.

  Lemma two_minus0plus1lt64minus0 : (2 - 0 + 1 < 64 - 0)%nat. Proof. simpl. repeat constructor. Defined.

   
  Definition ByteIndexInWord w := WordImpl.bitrange w 0 2 VirtMemImpl.zero_le2 VirtMemImpl.zero_lt64 two_minus0plus1lt64minus0.

  Definition of8 : Qp := ((1/2)*(1/2)*(1/2)). 
  Definition q8 q : Qp := (q*of8)%Qp.

  
  Definition PInstr bytes es : vProp Σ :=  ⌜ instrDecode bytes = es ⌝.
  Definition word64_to_word8s_raw_ctx (w:word 64) : gmap nat  (word 8) :=
    (<[ (wordToNat w) := (fst (word_partition 56 w) ) ]>
    
         ( <[  ((wordToNat w) + 8)%nat := (fst (word_partition 48 (snd (word_partition 56 w) ))) ]> 
        
          (
             <[  ((wordToNat w) + 16)%nat := (fst (word_partition 40 (snd (word_partition 48 (snd (word_partition 56 w) ))))) ]>
            
                 (  <[ ( (wordToNat w) + 24)%nat := (fst (word_partition 32 (snd (word_partition 40 (snd (word_partition 48 (snd (word_partition 56 w) ))))))) ]>
                  
                    ( <[ ( (wordToNat w) + 32)%nat := (fst (word_partition 24 (snd (word_partition 32 (snd (word_partition 40 (snd (word_partition 48 (snd (word_partition 56 w) ))))))))) ]>
                    
                      
                        ( <[ ( (wordToNat w) + 40)%nat := (fst (word_partition 16 (snd (word_partition 24 (snd (word_partition 32 (snd (word_partition 40 (snd (word_partition 48 (snd (word_partition 56 w) ))))))))))) ]>
                        
                          
                            ( <[  ((wordToNat w) + 48)%nat := (fst (word_partition 8 (snd (word_partition 16 (snd (word_partition 24 (snd (word_partition 32 (snd (word_partition 40 (snd (word_partition 48 (snd (word_partition 56 w) ))))))))))))) ]>
                               ( <[ ((wordToNat w) + 56)%nat := (snd (word_partition 8 (snd (word_partition 16 (snd (word_partition 24 (snd (word_partition 32 (snd (word_partition 40 (snd (word_partition 48 (snd (word_partition 56 w) ))))))))))))) ]> ∅ )
                            )
                       )
                   )
                )
         )
    )
 ).

 
  
   Definition virtual_byte_pointsto_i (γ: Maddrspace_names)   (maddr :word 64) (v:word 8) : vProp Σ :=
    (∃ (wordofbytes :word 64) (qm q:Qp),
        ⌜Some v = word64_to_word8s_raw_ctx (wordofbytes) !! (wordToNat (ByteIndexInWord maddr)) %nat⌝ ∗
        virtual_pointsto γ maddr  wordofbytes  q qm  )%I.

       Definition PBytesAt (γaspace:Maddrspace_names) (l: word 64)  (bytes:gmap nat (word 8)) : vProp Σ :=
    [∗ map]  off ↦ v ∈ bytes, virtual_byte_pointsto_i γaspace (WordImpl.wplus l (sign_extend_to (natToWord 8 off) 64 le_8_64 le_1_8))  v  .

  End virtual_pointsto.
