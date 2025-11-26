(*
---------------------------------------------------------------------------------
| Title: pte_p2v.v                                                               |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |                                                                       
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| C-Signature: add rcx rax                                                       |
| Desc: This file proves the addition of KERNBASE in rcx to address stored in rax|
| to compute the virtual address for the page table access                       |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
| pte_p2v.v implements Figure 11                                                 |
|                                                                                |
-------------------------------------------------------------------------------
 *)
From iris.bi Require Import plainly.
From iris.proofmode Require Import proofmode modality_instances.
From iris.prelude Require Import options.

From iris.algebra Require Import excl_auth   gmap_view gset .

From stdpp Require Import numbers list_numbers.
From iris.base_logic Require Import invariants .
From x64iris Require Import addr_reg notation
             pointwise
  x64semantics
  current_axioms
  Qextra
  machine_defs
  machine_lemmas
  wp_state_interp
  gen_reg gen_mem
  reg_rules
  wp_seq
  phys_mem_pointsto
  gen_addrspace
  gen_global_addrspaces
  gen_direct_paddrs
  gen_flagset
  gen_stack
  mem_rules
  virtual_pointsto
  wp_hoare_d
  pte_defs
  addrspace
  mem_rules
  addrspace
  wp_hoare_d phys_mem_pointsto virtual_pointsto
  pte_pointsto gen_addrspace 
  wpd_call_ind
  wpd_ret
  wpd_cmp_reg64_reg64
  wpd_jmp_je32
  wpd_add_reg64_imm32
  wpd_add_reg64_reg64
  wpd_sub_reg64_imm32
  wpd_sub_reg64_reg64
  wpd_and_reg64_imm32
  wpd_and_reg64_reg64
  wpd_or_reg64_imm32
  wpd_or_reg64_reg64
  wpd_shl_reg64_imm8
  wpd_shr_reg64_imm8
 
  wpd_cmp_reg64_reg64
  wpd_mov_ptemem64_reg64_base
  wpd_mov_reg64_reg64
  wpd_mov_reg64_ctl
  wpd_mov_reg64_vmem64_base
  wpd_mov_reg64_vmem64_off
  wpd_mov_vmem64_reg64_base
  wpd_mov_vmem64_reg64_off
  wpd_mov_reg64_imm64
  wpd_push_reg64
  wpd_pop_reg64
  vprop.

From AMD64 Require Import   Word Instructions .


Require Import List.
Require Import AMD64.PhysMem.

 Section pte_p2v.
    Context `{!heapG Σ} `{!addrspaceG Σ} `{!MaddrspaceG  Σ} 
      `{!gen_memG (word 64) (nat) (word 8) Σ}  `{!gen_flagGS flags nat Σ} `{!directmappingG Σ} .

    Definition children  mvalid γa (paddr:word 64) v : vProp Σ:= 
      (λ (cr3val:word 64),
        (⌜(wordToN ( mvalid ^& wone 64) + wordToN (^~ (wone 64)))%N = 0%N ∧v > 1 ⌝ -∗
                   [∗ list] i ∈ seq 0 511,  directtable_ptsto γa (natToWord 64 (wordToNat paddr + i * 8)) (v-1) 1%Qp (* ∗
                                     (⌜ (q = 1%Qp ↔ (∃ p : positive, (wordToN ( mchildval ^& wone 64) + wordToN (^~ (wone 64)))%N = N.pos p)) ⌝)*)
        )
          )%I.
          
        
Definition P2V  γ γa flagslist  paddr   m lsmap (paddrs:gmap (word 64) nat) r rk iv    qm P_frame   : vProp Σ :=
    Mstable_ptsto_v γ γa qm ∗
    (ir rip ) ↦ᵣ (num iv) ∗ 
    (fl rflags)  ↦ᵣ (flg flagslist)∗ 
    
    (ir r)  ↦ᵣ (num paddr) ∗ 
    (ir rk)↦ᵣ (num (natToWord 64 KERNBASE)) ∗ 
    P_gasi_id_changed γ m  lsmap paddrs   ∗
    P_frame .

  Definition P2V'  γ γa (paddr:word 64)  m lsmap (paddrs:gmap (word 64) nat)  r rk iv  qm  P_frame : vProp Σ :=
   ( ∃ flagslist (*qvld (mvld:word 64)*) ,
      (ir rip ) ↦ᵣ (num (WordImpl.wplus iv (WordImpl.from_nat 64 3))) ∗ 
      (fl rflags)  ↦ᵣ (flg flagslist)∗

      ( ∃ w  b,⌜  NToWord_overflow 64 (wordToN paddr + wordToN (natToWord 64 KERNBASE)) = (w , b) ⌝  ∗
                                                                
      (ir r)  ↦ᵣ num w ) ∗
      (ir rk)↦ᵣ (num (natToWord 64 KERNBASE)) ∗
 
      (** *  directtable_ptsto_v γa paddr v qd ∗  *)
      (** *Achtung! we have to exchange this token to get the stuff out of invariant*) 
      Mstable_ptsto_v  γ  γa qm ∗ 
   
     P_gasi_id_changed γ m  lsmap paddrs        ∗ 
     P_frame 
     )%I.  
   
  Lemma wpd_P2V  es s E   γ γa  m lsmap (paddrs:gmap (word 64) nat)   flagslist  paddr    r rk iv qm P_frame cr3val :
    wpd_def  es s E (P2V'  γ γa paddr   m lsmap paddrs  r rk iv  qm    P_frame ) cr3val -∗
       wpd_def ((ISingleton (add (arith_reg64_reg64 r rk)));;es) s E (P2V   γ γa flagslist  paddr   m lsmap  paddrs    r rk  iv  qm P_frame  ) cr3val.
Proof.
   iIntros "HPost".
    
    iIntros "%".
    
    iIntros "HP".
    iDestruct "HP" as "[Hcr3 HP2V]".
    unfold P2V.
    (*iDestruct "HP2V" as "[% Hpaddr]".
    iDestruct "Hpaddr" as "[Hzerocheckpaddr Hpaddr_id]".
    iDestruct "Hzerocheckpaddr" as (p b) "%".*)
    
    iDestruct "HP2V" as "[Hmpointsto [Hrip [Hflagslist [Hr [Hrk  [HPgasi HPframe]]]]]]".

     iApply(wpd_add_reg64_reg64 _ _ _ _ _ _ _ _ _ _ P_frame with "[HPost  HPgasi Hmpointsto
   ]").
   3:{
     unfold wpd_add_reg64_reg64.P.
     iFrame "Hrip".
     iFrame "Hcr3".
     iFrame "Hflagslist".
     iFrame "Hrk".
     iFrame "Hr".
     iFrame "HPframe".
   }
   2:{
     done.
   }

     unfold wpd_def.
    iIntros "%".
    iIntros "HPostsub".


    unfold wpd_sub_reg64_imm32.P'.
    iDestruct "HPostsub" as "[Hcr3 HPostsub]".
    iDestruct "HPostsub" as (flaglist') "[Hrip [Hrflags [Hrk [Hzerocheck  HPframe ]]]]".
    iDestruct "Hzerocheck" as (wz bz)"[% Hr]".
    iApply "HPost".
    {
      done.

    }
   
    iFrame "Hcr3".

    (** *base on the discussion we had on Friday Jul 19 - this is closed *)
    iDestruct "HPgasi" as "[HGasiauthsmap Haspace]".

    unfold is_addrspace_extended_id.
    unfold addr_space_pickup_id.
    iDestruct "Haspace" as "[Haspace HL4L1s]".


    unfold addr_space_pickup_id_changed.
    
    iDestruct "Haspace" as  (γa0) "[% Hrest]".
    
    iAssert (⌜ m !! cr3val = Some γa0⌝)%I as "Haspacelookup";first by done.
    iDestruct "Hrest" as "[Hstableauth [Hdauth [Hoffset [% Hrest]]]]".
    
    iDestruct (Msmap_lookup_non_drop with "HGasiauthsmap") as "HH".
    iSpecialize ("HH" with "Hmpointsto").
    iDestruct "HH" as "[% [HGasiauthsmap HMspacepointsto]]".

    rewrite H2 in H4.
    inversion H4.
    iAssert(P_gasi_id_changed γ m lsmap paddrs cr3val)%I with "[Hrest HGasiauthsmap HL4L1s Hstableauth Hdauth Hoffset]" as "HGasiauthsmap".
    {
      unfold P_gasi_id_changed.
      iSplitL "HGasiauthsmap".
      {
        
      iFrame.
      }
      unfold is_addrspace_extended_id.
      unfold addr_space_pickup_id_changed.
      unfold addr_space_pickup_id_changed.
      
      iSplitR "HL4L1s".
      2:{
        iFrame.
      }
      iExists γa.
      iSplitR.
      {
        iPureIntro.
        rewrite <- H6.
        done.
      }

      iSplitL "Hstableauth".
      {
        iFrame.
      }
      iFrame "Hdauth".
      
        
      iFrame.
      iPureIntro.
      done.
  

    }

    
    
    
    iFrame "Hrip".

    iExists flaglist'.

    iFrame "Hrflags".
    iFrame "HPframe".
    iFrame "HGasiauthsmap".
    iFrame "Hrk".
    iFrame "HMspacepointsto".
    iExists wz.
    iExists bz.
         

     

   
     destruct H3 as (H71&H72).
     
     

     specialize (H72
                  paddr
                  
                  offset  wz bz
                ).
     specialize (H72 H1).
     rewrite H72.
     unfold P2V'.
     
    iSplitR "Hr".
    {
      iPureIntro.
      
      rewrite  H72 in H1.
      done.
    }
    iFrame.
Qed.

End pte_p2v.
