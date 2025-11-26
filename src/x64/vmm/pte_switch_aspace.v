(*
---------------------------------------------------------------------------------
| Title: pte_switch_aspace.v                                                     |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |                                                                       
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| C-Signature: mov cr3 reg                                                       |
| Desc: This file proves the address space switch via updating the cr3 register  |
|                                                                                |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
| pte_swithc_aspace.v implements Figure 15                                       |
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
  addrspace
  mem_rules
  pte_defs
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
 wpd_mov_ctl_reg64_modal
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
  modal_virt
  vprop.

From vkern Require Import  
pte_get_next_table_verbose.

From AMD64 Require Import   Word Instructions .


Require Import List.
Require Import AMD64.PhysMem.

Section proof_switch_addr_space_hd.
    Context `{!heapG Σ} `{!addrspaceG Σ} `{!MaddrspaceG Σ}  `{!gen_memG (word 64) (nat) (word 8) Σ}  `{!gen_flagGS flags nat Σ} `{!directmappingG  Σ}.


(** * Current State of the Machine*)
Definition P_all_current (γas:Maddrspace_names) aspacec aspaceo m lsmapc paddrsc 
                                                                                   rsid0v rsid8v rsid16v rsid24v rsid32v rsid40v rsid48v rsid56v
                                                                                    rbxv  rcxv rsbpv rbpv r12v r13v r14v r15v  cr3val  q Pcurrent_aspace : vProp Σ := 
  P_gasi_id γas m lsmapc paddrsc ∗ 

  (** *Register resources: not vprop sensitive resources *)
  (ir rdi ↦ᵣ num aspacec) ∗ 
  (ir rsi ↦ᵣ num aspaceo) ∗
 
  (ir rbx ↦ᵣ num rsid0v) ∗
  (ir rcx ↦ᵣ num rcxv)∗
  (ir rsp ↦ᵣ num rsid8v) ∗
  (ir rbp ↦ᵣ num rsid16v)∗
  (ir r14 ↦ᵣ num rsid40v)∗
  (ir r12 ↦ᵣ num rsid24v)∗
  (ir r13 ↦ᵣ num rsid32v)∗
  (ir r15 ↦ᵣ num rsid48v)∗
  (** *Virtual Pointsto Relations *)
  virtual_pointsto γas   (aspacec ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 0)) rbxv q q  ∗
  virtual_pointsto γas   (aspacec ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 8)) rsbpv q q  ∗
  virtual_pointsto γas   (aspacec ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 16)) rbpv q q  ∗ 
  virtual_pointsto γas   (aspacec ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 24)) r12v q q ∗
  virtual_pointsto γas   (aspacec ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)) r13v q q ∗
  virtual_pointsto γas   (aspacec ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 40)) r14v q q ∗
  virtual_pointsto γas   (aspacec ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 48)) r15v q q ∗
  virtual_pointsto γas   (aspacec ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 56)) cr3val q q ∗
  virtual_pointsto γas   (aspaceo ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 0)) rsid0v q q ∗
  virtual_pointsto γas   (aspaceo ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 8)) rsid8v q q ∗
  virtual_pointsto γas   (aspaceo ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 16)) rsid16v q q ∗ 
  virtual_pointsto γas   (aspaceo ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 24)) rsid24v q q ∗
  virtual_pointsto γas   (aspaceo ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)) rsid32v q q ∗
  virtual_pointsto γas   (aspaceo ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 40)) rsid40v q q ∗
  virtual_pointsto γas   (aspaceo ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 48)) rsid48v q q ∗
  virtual_pointsto γas   (aspaceo ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 56)) rsid56v q q ∗
  (** *Frame *)
  Pcurrent_aspace.

 Definition switch_addr_space_L1  amode := 
   ISingleton (mov (mov_mem64_reg64 amode rbx)).
 
 Definition switch_addr_space_L2 amode := 
   ISingleton (mov (mov_mem64_reg64 amode rsp)).
 
 Definition switch_addr_space_L3 amode := 
   ISingleton (mov (mov_mem64_reg64 amode rbp)).
 
 Definition switch_addr_space_L4 amode := 
   ISingleton (mov (mov_mem64_reg64 amode r12)).
 
 Definition switch_addr_space_L5 amode := 
   ISingleton (mov (mov_mem64_reg64 amode r13)).
 
 Definition switch_addr_space_L6 amode := 
   ISingleton (mov (mov_mem64_reg64 amode r14)).

 Definition switch_addr_space_L7 amode := 
   ISingleton (mov (mov_mem64_reg64 amode r15)).
 
 Definition switch_addr_space_L8   := 
   ISingleton (movctl (movctl_reg64_ctl rax cr3)).
 
 Definition switch_addr_space_L80   amode := 
   ISingleton (mov (mov_mem64_reg64 amode rax)).

 
 Definition switch_addr_space_L9 amode := 
   ISingleton (mov (mov_reg64_mem64 rbx amode)).

 Definition switch_addr_space_L10 amode := 
   ISingleton (mov (mov_reg64_mem64 rsp amode)).
 
 Definition switch_addr_space_L11 amode := 
   ISingleton (mov (mov_reg64_mem64 rbp amode)).
 
 Definition switch_addr_space_L12 amode := 
   ISingleton (mov (mov_reg64_mem64 r12 amode)).
 
 Definition switch_addr_space_L13 amode := 
   ISingleton (mov (mov_reg64_mem64 r13 amode)).
 
 Definition switch_addr_space_L14 amode := 
   ISingleton (mov (mov_reg64_mem64 r14 amode)).
 
 Definition switch_addr_space_L15 amode := 
   ISingleton (mov (mov_reg64_mem64 r15 amode)).
 
 Definition switch_addr_space_L160  amode := 
   ISingleton (mov (mov_reg64_mem64  rax amode)).
 
 Definition switch_addr_space_L16  := 
   ISingleton (movctl (movctl_ctl_reg64  cr3 rax)).

 Theorem wpd_switch_aspace s E es (γas:Maddrspace_names) aspacec aspaceo m lsmapo paddrso lsmapc paddrsc iv rdi0v rdi8v rdi16v rdi24v rdi32v rdi40v rdi48v rdi56v
                                                                                   rsid0v rsid8v rsid16v rsid24v rsid32v rsid40v rsid48v rsid56v
                                                                                   raxv rbpv rbxv rcxv rsbpv r12v r13v r14v r15v  cr3val  q  (Pcurrent_aspace Pother_aspace: vProp Σ) :  

   wpd_def es s E 
      ( 
       (ir rax ↦ᵣ num rsid56v) ∗
       Pother_aspace  ∗ (ir rip)  ↦ᵣ (num (WordImpl.wplus
                  (WordImpl.wplus
                     (WordImpl.wplus
                        (WordImpl.wplus
                           (WordImpl.wplus
                              (WordImpl.wplus
                                 (WordImpl.wplus
                                    (WordImpl.wplus
                                       (WordImpl.wplus
                                          (WordImpl.wplus
                                             (WordImpl.wplus
                                                (WordImpl.wplus
                                                   (WordImpl.wplus
                                                      (WordImpl.wplus
                                                         (WordImpl.wplus
                                                            (WordImpl.wplus
                                                               (WordImpl.wplus
                                                                  (WordImpl.wplus iv (WordImpl.from_nat 64 7))
                                                                  (WordImpl.from_nat 64 7))
                                                               (WordImpl.from_nat 64 7))
                                                            (WordImpl.from_nat 64 7))
                                                         (WordImpl.from_nat 64 7))
                                                      (WordImpl.from_nat 64 7))
                                                   (WordImpl.from_nat 64 7))
                                                (WordImpl.from_nat 64 4))
                                             (WordImpl.from_nat 64 7))
                                          (WordImpl.from_nat 64 7))
                                       (WordImpl.from_nat 64 7))
                                    (WordImpl.from_nat 64 7))
                                 (WordImpl.from_nat 64 7))
                              (WordImpl.from_nat 64 7))
                           (WordImpl.from_nat 64 7))
                        (WordImpl.from_nat 64 7))
                     (WordImpl.from_nat 64 7))
                  (WordImpl.from_nat 64 4))) ∗
       P_gasi_id γas m lsmapo paddrso ∗ 
         lp_virtmem_def cr3val  (P_all_current γas aspacec aspaceo m lsmapc paddrsc rsid0v rsid8v rsid16v rsid24v rsid32v rsid40v rsid48v rsid56v rbxv  rcxv rsbpv rbpv r12v r13v r14v r15v  cr3val  q  Pcurrent_aspace ))  rsid56v  -∗
   wpd_def (
                                                              
      (switch_addr_space_L1 (addressing_offset (natToWord 32 0) rdi));; 
      (switch_addr_space_L2 (addressing_offset (natToWord 32 8) rdi));;
      (switch_addr_space_L3 (addressing_offset (natToWord 32 16) rdi));;
      (switch_addr_space_L4 (addressing_offset (natToWord 32 24) rdi));;
      (switch_addr_space_L5 (addressing_offset (natToWord 32 32) rdi));;
      (switch_addr_space_L6 (addressing_offset (natToWord 32 40) rdi));;
      (switch_addr_space_L7 (addressing_offset (natToWord 32 48) rdi));;
       switch_addr_space_L8;; 
      (switch_addr_space_L80 (addressing_offset (natToWord 32 56) rdi));;
       (switch_addr_space_L9 (addressing_offset (natToWord 32 0) rsi));;
      (switch_addr_space_L10 (addressing_offset (natToWord 32 8) rsi));;
      (switch_addr_space_L11 (addressing_offset (natToWord 32 16) rsi));;
      (switch_addr_space_L12 (addressing_offset (natToWord 32 24) rsi));;
      (switch_addr_space_L13 (addressing_offset (natToWord 32 32) rsi));;
      (switch_addr_space_L14 (addressing_offset (natToWord 32 40) rsi ));;
      (switch_addr_space_L15 (addressing_offset (natToWord 32 48) rsi));;
      (switch_addr_space_L160 (addressing_offset (natToWord 32 56) rsi));;      
      switch_addr_space_L16 ;;es ) s E
   (

     P_gasi_id γas m lsmapc paddrsc ∗
       (ir rip  ↦ᵣnum iv) ∗ 
       (ir rdi) ↦ᵣ (num aspacec) ∗
       (ir rsi) ↦ᵣ (num aspaceo) ∗
       
     (ir rax)  ↦ᵣ  (num raxv) ∗
     (ir rbx)  ↦ᵣ  (num rbxv) ∗
     (ir rcx) ↦ᵣ   (num rcxv) ∗
     (ir rsp) ↦ᵣ (num rsbpv) ∗                                                               
     (ir rbp) ↦ᵣ (num rbpv) ∗
     (ir r14) ↦ᵣ (num r14v) ∗                            
     (ir r12) ↦ᵣ (num r12v) ∗
     (ir r13) ↦ᵣ (num r13v) ∗
     (ir r15) ↦ᵣ (num r15v) ∗ 
       
     (virtual_pointsto γas   (aspacec ^+ WordImpl.concat (WordImpl.zero 32) (wzero 32))  rdi0v q q)  ∗         
     (virtual_pointsto γas   (aspacec ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 8)) rdi8v q q)  ∗
     (virtual_pointsto γas   (aspacec ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 16)) rdi16v q q)  ∗
     (virtual_pointsto γas   (aspacec ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 24)) rdi24v q q)  ∗
     (virtual_pointsto γas   (aspacec ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)) rdi32v q q)  ∗
     (virtual_pointsto γas   (aspacec ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 40)) rdi40v q q)  ∗
     (virtual_pointsto γas   (aspacec ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 48)) rdi48v q q)  ∗
     (virtual_pointsto γas   (aspacec ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 56)) rdi56v q q)  ∗
    
     (virtual_pointsto γas   (aspaceo ^+ WordImpl.concat (WordImpl.zero 32) (wzero 32)) rsid0v q q)  ∗
     (virtual_pointsto γas   (aspaceo ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 8)) rsid8v q q) ∗
     (virtual_pointsto γas   (aspaceo ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 16)) rsid16v q q)∗
     (virtual_pointsto γas   (aspaceo ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 24)) rsid24v q q) ∗
     (virtual_pointsto γas   (aspaceo ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)) rsid32v q q) ∗
     (virtual_pointsto γas   (aspaceo ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 40))rsid40v q q) ∗
     (virtual_pointsto γas   (aspaceo ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 48)) rsid48v q q) ∗
     (virtual_pointsto γas   (aspaceo ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 56)) rsid56v q q)  ∗ 
     
     Pcurrent_aspace  ∗
     (lp_virtmem_def rsid56v (P_gasi_id γas m lsmapo paddrso ∗ Pother_aspace))
       
       
    ) cr3val.
 Proof using MaddrspaceG0 addrspaceG0 heapG0 Σ.
   
   iIntros "HPost".
   unfold wpd_def.
   

   iIntros "%".
   iIntros "[Hcr3val HPre]".
   
   iDestruct "HPre" as "[HPGasic  [Hrip [Hrdi [Hrsi [Hrax [Hrbx [Hrcx [Hrsp [Hrbp [Hr14 [Hr12 [Hr13 [Hr15 [Hvrdi0 [Hvrdi8 [Hvrdi16 [Hvrdi24 [ Hvrdi32 [Hvrdi40 [Hvrdi48 [Hvrdi56 [Hvrsid0 [Hvrsid8 [Hvrsid16 [Hvrsid24 [Hvrsid32 [Hvrsid40 [Hvrsid48 [Hvrsid56 [HPcurrent Hmodaladdrspace]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]".
   
   iApply (wpd_mov_vmem64_reg64_off _ _ _ _  rdi _ _ _ (natToWord 32 0) rbx iv rbxv aspacec _ cr3val _ q  Pcurrent_aspace with
                  "[  Hrsi Hrax Hrcx Hrsp Hrbp Hr14 Hr12 Hr13 Hr15  Hvrdi8 Hvrdi16 Hvrdi24 Hvrdi32 Hvrdi40 Hvrdi48 Hvrdi56 Hvrsid0 Hvrsid8 Hvrsid16 Hvrsid24 Hvrsid32 Hvrsid40 Hvrsid48 Hvrsid56 Hmodaladdrspace HPost]");last first.
   {
    
     unfold  wpd_mov_vmem64_reg64_off.P.
     iFrame "Hcr3val".
     
     iFrame.
   }
   {
     done.
   }

   
   iIntros "%".

   iIntros "[Hcr3val Hpost]".
   unfold  wpd_mov_vmem64_reg64_off.P'.
   

   iDestruct "Hpost" as "[Hrip [Hrbx [Hrdi [Hvrdi0 [HPGasic HPcurrent]]]]]".
   
   iApply (wpd_mov_vmem64_reg64_off _ _ _ _ rdi _ _ _ (natToWord 32 8) rsp (WordImpl.wplus iv (WordImpl.from_nat 64 7)) rsbpv aspacec _ cr3val _ q  Pcurrent_aspace with
                  "[ Hrbp Hrsi Hrax Hrbx Hrcx Hr14 Hr12 Hr13 Hr15  Hvrdi0 Hvrdi16 Hvrdi24 Hvrdi32 Hvrdi40 Hvrdi48 Hvrdi56 Hvrsid0 Hvrsid8 Hvrsid16 Hvrsid24 Hvrsid32 Hvrsid40 Hvrsid48 Hvrsid56 Hmodaladdrspace HPost]");last first.
   {
     unfold  wpd_mov_vmem64_reg64_off.P.
     iFrame.
   }
   {
     done.
   }

   iIntros "%".
   iIntros "[Hcr3val Hpost]".
   unfold  wpd_mov_vmem64_reg64_off.P'.
   iDestruct "Hpost" as "[Hrip [Hrsp [Hrdi [Hvrdi8 [HPGasic HPcurrent]]]]]".

   unfold switch_addr_space_L3.

   iApply (wpd_mov_vmem64_reg64_off _ _ _ _ rdi _ _ _ (natToWord 32 16) rbp (WordImpl.wplus (WordImpl.wplus iv (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) rbpv aspacec _ cr3val _ q  Pcurrent_aspace with
            "[Hrsi Hrax  Hrbx Hrcx Hrsp Hr14 Hr12 Hr13 Hr15 Hvrdi0 Hvrdi8 Hvrdi24 Hvrdi32 Hvrdi40 Hvrdi48 Hvrdi56 Hvrsid0 Hvrsid8 Hvrsid16 Hvrsid24 Hvrsid32 Hvrsid40 Hvrsid48 Hvrsid56  Hmodaladdrspace HPost]");last first.
   {
     unfold  wpd_mov_vmem64_reg64_off.P.
     iFrame "HPcurrent".
     iFrame "HPGasic".
     iFrame "Hcr3val".
     
     iFrame "Hrdi".
     iFrame "Hrbp".
     iFrame.
   }
   {
     done.
   }

   iIntros "%".
   iIntros "[Hcr3val Hpost]".
   unfold  wpd_mov_vmem64_reg64_off.P'.
   iDestruct "Hpost" as "[Hrip [Hrbp [Hrdi [Hvrdi16 [HPGasic HPcurrent]]]]]".

   iApply (wpd_mov_vmem64_reg64_off _ _ _ _ rdi _ _ _ (natToWord 32 24) r12 (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus iv (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) r12v aspacec _ cr3val _ q  Pcurrent_aspace with
               "[ Hrbp Hrsi Hrax Hrbx Hrcx Hrsp Hr14 Hr13 Hr15 Hvrdi0 Hvrdi8 Hvrdi16  Hvrdi32 Hvrdi40 Hvrdi48 Hvrdi56 Hvrsid0 Hvrsid8 Hvrsid16 Hvrsid24 Hvrsid32 Hvrsid40 Hvrsid48 Hvrsid56  Hmodaladdrspace HPost]");last first.
   {
     unfold  wpd_mov_vmem64_reg64_off.P.
     iFrame "HPcurrent".
     iFrame "HPGasic".
     iFrame "Hcr3val".
     iFrame.
   }
   {
     done.
   }
   
   iIntros "%".
   iIntros "[Hcr3val Hpost]".
   unfold  wpd_mov_vmem64_reg64_off.P'.
   iDestruct "Hpost" as "[Hrip [Hr12 [Hrdi [Hvrdi24 [HPGasic HPcurrent]]]]]".
   
   iApply (wpd_mov_vmem64_reg64_off _ _ _ _ rdi _ _ _ (natToWord 32 32) r13 (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus iv (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) r13v aspacec _ cr3val _ q  Pcurrent_aspace with
                "[ Hrbp Hrsi Hrax Hrbx Hrcx Hrsp Hr14 Hr12  Hr15 Hvrdi0 Hvrdi8 Hvrdi16 Hvrdi24  Hvrdi40 Hvrdi48 Hvrdi56 Hvrsid0 Hvrsid8 Hvrsid16 Hvrsid24 Hvrsid32 Hvrsid40 Hvrsid48 Hvrsid56  Hmodaladdrspace HPost]");last first.
   {
     unfold  wpd_mov_vmem64_reg64_off.P.
     iFrame "HPcurrent".
     iFrame "HPGasic".
     iFrame "Hcr3val".
     iFrame.
   }
   {
     done.
   }
   
   iIntros "%".
   iIntros "[Hcr3val Hpost]".
   unfold  wpd_mov_vmem64_reg64_off.P'.
   iDestruct "Hpost" as "[Hrip [Hr13 [Hrdi [Hvrdi32 [HPGasic HPcurrent]]]]]".

   
   iApply (wpd_mov_vmem64_reg64_off _ _ _ _ rdi _ _ _ (natToWord 32 40) r14 (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus iv (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) r14v aspacec _ cr3val _ q  Pcurrent_aspace with
               "[Hrbp Hrsi Hrax Hrbx Hrcx Hrsp Hr12 Hr13 Hr15 Hvrdi0 Hvrdi8 Hvrdi16 Hvrdi24 Hvrdi32 Hvrdi48 Hvrdi56 Hvrsid0 Hvrsid8 Hvrsid16 Hvrsid24 Hvrsid32 Hvrsid40 Hvrsid48 Hvrsid56 Hmodaladdrspace HPost]");last first.
   {
     unfold  wpd_mov_vmem64_reg64_off.P.
     iFrame "HPcurrent".
     iFrame "HPGasic".
     iFrame "Hcr3val".
     iFrame.
   }
   {
     done.
   }
   
   iIntros "%".
   iIntros "[Hcr3val Hpost]".
   unfold  wpd_mov_vmem64_reg64_off.P'.
   iDestruct "Hpost" as "[Hrip [Hr14 [Hrdi [Hvrdi40 [HPGasic HPcurrent]]]]]".
   
   iApply (wpd_mov_vmem64_reg64_off _ _ _ _ rdi _ _ _ (natToWord 32 48) r15 (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus iv (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) r15v aspacec _ cr3val _ q  Pcurrent_aspace with
               
   "[Hrbp Hrsi Hrax Hrbx Hrcx Hrsp Hr14 Hr12 Hr13 Hvrdi0 Hvrdi8 Hvrdi16 Hvrdi24 Hvrdi32 Hvrdi40 Hvrdi56 Hvrsid0 Hvrsid8 Hvrsid16 Hvrsid24 Hvrsid32 Hvrsid40 Hvrsid48 Hvrsid56 Hmodaladdrspace HPost]");last first.
   {
     unfold  wpd_mov_vmem64_reg64_off.P.
     iFrame "HPcurrent".
     iFrame "HPGasic".
     iFrame "Hcr3val".
     iFrame.
   }
   {
     done.
   }
   
   iIntros "%".
   iIntros "[Hcr3val Hpost]".
   unfold  wpd_mov_vmem64_reg64_off.P'.
   iDestruct "Hpost" as "[Hrip [Hr15 [Hrdi [Hvrdi48 [HPGasic HPcurrent]]]]]".

   unfold switch_addr_space_L8.

   
   iApply (wpd_mov_reg64_ctl.wpd_mov_reg64_ctl  with "[HPGasic  Hrdi Hrsi  Hrbx Hrcx Hrsp Hrbp Hr14 Hr12 Hr13 Hr15 Hvrdi0 Hvrdi8 Hvrdi16 Hvrdi24  Hvrdi32 Hvrdi40 Hvrdi48 Hvrdi56 Hvrsid0 Hvrsid8 Hvrsid16 Hvrsid24 Hvrsid32 Hvrsid40 Hvrsid48 Hvrsid56 Hmodaladdrspace HPost]");last first.
   {
     unfold P. iFrame "Hcr3val". iFrame "Hrax".
     iFrame. done.
   }
   {
     done.
   }

   
    
   iIntros "%".
   iIntros "[Hcr3val Hpost]".
   unfold P'.
   iDestruct "Hpost" as "[Hrip [Hrax HPcurrent]]".

   
     iApply (wpd_mov_vmem64_reg64_off _ _ _ _ rdi _ _ _ (natToWord 32 56) rax (WordImpl.wplus
                    (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus iv (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
                       (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 4)) cr3val aspacec _ cr3val _ q  Pcurrent_aspace with
               
   "[Hrbp Hrsi  Hrbx Hrcx Hrsp  Hr14 Hr12 Hr13 Hr15 Hvrdi0 Hvrdi8 Hvrdi16 Hvrdi24 Hvrdi32 Hvrdi40 Hvrdi48  Hvrsid0 Hvrsid8 Hvrsid16 Hvrsid24 Hvrsid32 Hvrsid40 Hvrsid48 Hvrsid56  Hmodaladdrspace HPost]");last first.
   {
     unfold  wpd_mov_vmem64_reg64_off.P.
     iFrame "HPcurrent".
     iFrame "HPGasic".
     iFrame "Hcr3val".
     iFrame.
   }
   {
     done.
   }
   
   iIntros "%".
   iIntros "[Hcr3val Hpost]".
   unfold  wpd_mov_vmem64_reg64_off.P'.
   iDestruct "Hpost" as "[Hrip [Hrax [Hrdi [Hvrdi56 [HPGasic HPcurrent]]]]]".

   unfold switch_addr_space_L9.


  iApply( wpd_mov_reg64_vmem64_off_rx  _ _ _ _ rsi _ _ _ (natToWord 32 0)  rbx (WordImpl.wplus
                    (WordImpl.wplus
                       (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus iv (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
                          (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 4)) (WordImpl.from_nat 64 7))
            rbxv aspaceo _    cr3val Pcurrent_aspace q
          with   "[ Hrdi Hrbp Hrax  Hrcx Hrsp  Hr14 Hr12 Hr13 Hr15 Hvrdi0 Hvrdi8 Hvrdi16 Hvrdi24 Hvrdi32 Hvrdi40 Hvrdi48 Hvrdi56 Hvrsid8 Hvrsid16 Hvrsid24 Hvrsid32 Hvrsid40 Hvrsid48 Hvrsid56  Hmodaladdrspace HPost]");last first.

  {
    iFrame.
  }
  {
    done.
  }
  iIntros "%".
  iIntros "[Hcr3val Hpost]".
   unfold  wpd_mov_reg64_vmem64_off.P'.
   iDestruct "Hpost" as "[Hrip [Hrbx [Hrsi [Hvrsid0 [HPGasic HPcurrent]]]]]".

  unfold switch_addr_space_L10.

  
  iApply( wpd_mov_reg64_vmem64_off_rx  _ _ _ _ rsi _ _ _ (natToWord 32 8)  rsp (WordImpl.wplus
                    (WordImpl.wplus
                       (WordImpl.wplus
                          (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus iv (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
                             (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 4)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
            rsbpv aspaceo _    cr3val Pcurrent_aspace q
          with     "[ Hrdi Hrbp Hrax Hrbx Hrcx  Hr14 Hr12 Hr13 Hr15 Hvrdi0 Hvrdi8 Hvrdi16 Hvrdi24 Hvrdi32 Hvrdi40 Hvrdi48 Hvrdi56 Hvrsid0 Hvrsid16 Hvrsid24 Hvrsid32 Hvrsid40 Hvrsid48 Hvrsid56 Hmodaladdrspace HPost]"
);last first.

  {
    iFrame.
  }
  {
    done.
  }
  iIntros "%".
  iIntros "[Hcr3val Hpost]".
  unfold  wpd_mov_reg64_vmem64_off.P'.

  iDestruct "Hpost" as "[Hrip [Hrsp [Hrsi [Hvrsid8 [HPGasic HPcurrent]]]]]".

  unfold switch_addr_space_L11.
  iApply( wpd_mov_reg64_vmem64_off_rx  _ _ _ _ rsi _ _ _ (natToWord 32 16)  rbp (WordImpl.wplus
                    (WordImpl.wplus
                       (WordImpl.wplus
                          (WordImpl.wplus
                             (WordImpl.wplus
                                (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus iv (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
                                (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 4)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
            _ aspaceo _    cr3val Pcurrent_aspace q
          with      "[Hrdi  Hrax Hrcx Hrbx Hrsp  Hr14 Hr12 Hr13 Hr15 Hvrdi0 Hvrdi8 Hvrdi16 Hvrdi24 Hvrdi32 Hvrdi40 Hvrdi48 Hvrdi56 Hvrsid0 Hvrsid8 Hvrsid24 Hvrsid32 Hvrsid40 Hvrsid48 Hvrsid56  Hmodaladdrspace HPost]");last first.

  {
    iFrame.
  }
  {
    done.
  }
  
  iIntros "%".
  iIntros "[Hcr3val Hpost]".
  unfold  wpd_mov_reg64_vmem64_off.P'.
  iDestruct "Hpost" as "[Hrip [Hrbp [Hrsi [Hvrsid16 [HPGasic HPcurrent]]]]]".


  iApply( wpd_mov_reg64_vmem64_off_rx _ _ _ _ rsi _ _ _ (natToWord 32 24)  r12
            (WordImpl.wplus
                    (WordImpl.wplus
                       (WordImpl.wplus
                          (WordImpl.wplus
                             (WordImpl.wplus
                                (WordImpl.wplus
                                   (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus iv (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
                                   (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 4)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
            r12v aspaceo _    cr3val Pcurrent_aspace q
          with      "[Hrdi Hrbp Hrax Hrbx Hrcx Hrsp  Hr14 Hr13  Hr15 Hvrdi0 Hvrdi8 Hvrdi16 Hvrdi24 Hvrdi32 Hvrdi40 Hvrdi48 Hvrdi56 Hvrsid0 Hvrsid8 Hvrsid16 Hvrsid32  Hvrsid40 Hvrsid48 Hvrsid56  Hmodaladdrspace HPost]");last first.

  {
    iFrame.
  }
  {
    done.
  }
  
  iIntros "%".
  iIntros "[Hcr3val Hpost]".
  unfold  wpd_mov_reg64_vmem64_off.P'.
  iDestruct "Hpost" as "[Hrip [Hr12 [Hrsi [Hvrsid24 [HPGasic HPcurrent]]]]]".

  iApply( wpd_mov_reg64_vmem64_off_rx _ _ _ _ rsi _ _ _ (natToWord 32 32)  r13 (WordImpl.wplus
                    (WordImpl.wplus
                       (WordImpl.wplus
                          (WordImpl.wplus
                             (WordImpl.wplus
                                (WordImpl.wplus
                                   (WordImpl.wplus
                                      (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus iv (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
                                      (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 4)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
            r13v aspaceo _    cr3val Pcurrent_aspace q
          with      "[Hrdi Hrbp Hrax Hrbx Hrcx Hrsp  Hr14 Hr12  Hr15 Hvrdi0 Hvrdi8 Hvrdi16 Hvrdi24 Hvrdi32 Hvrdi40 Hvrdi48 Hvrdi56 Hvrsid0 Hvrsid8 Hvrsid16 Hvrsid24  Hvrsid40 Hvrsid48 Hvrsid56  Hmodaladdrspace HPost]");last first.

  {
    iFrame.
  }
  {
    done.
  }
  
  iIntros "%".
  iIntros "[Hcr3val Hpost]".
  unfold  wpd_mov_reg64_vmem64_off.P'.
  iDestruct "Hpost" as "[Hrip [Hr13 [Hrsi [Hvrsid32 [HPGasic HPcurrent]]]]]".

  iApply( wpd_mov_reg64_vmem64_off_rx _ _ _ _ rsi _ _ _ (natToWord 32 40)  r14  (WordImpl.wplus
                    (WordImpl.wplus
                       (WordImpl.wplus
                          (WordImpl.wplus
                             (WordImpl.wplus
                                (WordImpl.wplus
                                   (WordImpl.wplus
                                      (WordImpl.wplus
                                         (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus iv (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
                                         (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 4)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
            r14v aspaceo _    cr3val Pcurrent_aspace q
          with      "[Hrdi Hrbp Hrax Hrbx Hrcx Hrsp  Hr13 Hr12  Hr15 Hvrdi0 Hvrdi8 Hvrdi16 Hvrdi24 Hvrdi32 Hvrdi40 Hvrdi48 Hvrdi56 Hvrsid0 Hvrsid8 Hvrsid16 Hvrsid24  Hvrsid32 Hvrsid48 Hvrsid56  Hmodaladdrspace HPost]");last first.

  {
    iFrame.
  }
  {
    done.
  }
  
  iIntros "%".
  iIntros "[Hcr3val Hpost]".
  unfold  wpd_mov_reg64_vmem64_off.P'.
  iDestruct "Hpost" as "[Hrip [Hr14 [Hrsi [Hvrsid40 [HPGasic HPcurrent]]]]]".

  iApply( wpd_mov_reg64_vmem64_off_rx _ _ _ _ rsi _ _ _ (natToWord 32 48)  r15 (WordImpl.wplus
                    (WordImpl.wplus
                       (WordImpl.wplus
                          (WordImpl.wplus
                             (WordImpl.wplus
                                (WordImpl.wplus
                                   (WordImpl.wplus
                                      (WordImpl.wplus
                                         (WordImpl.wplus
                                            (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus iv (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
                                            (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 4)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
            r15v aspaceo _    cr3val Pcurrent_aspace q
          with      "[Hrdi Hrbp Hrax Hrbx Hrcx Hrsp  Hr13 Hr12  Hr14 Hvrdi0 Hvrdi8 Hvrdi16 Hvrdi24 Hvrdi32 Hvrdi40 Hvrdi48 Hvrdi56 Hvrsid0 Hvrsid8 Hvrsid16 Hvrsid24  Hvrsid32 Hvrsid40 Hvrsid56  Hmodaladdrspace HPost]");last first.

  {
    iFrame.
  }
  {
    done.
  }
  
  iIntros "%".
  iIntros "[Hcr3val Hpost]".
  unfold  wpd_mov_reg64_vmem64_off.P'.
  iDestruct "Hpost" as "[Hrip [Hr15 [Hrsi [Hvrsid48 [HPGasic HPcurrent]]]]]".

  unfold switch_addr_space_L160.

  iApply( wpd_mov_reg64_vmem64_off_rx _ _ _ _ rsi _ _ _ (natToWord 32 56)  rax (WordImpl.wplus
                    (WordImpl.wplus
                       (WordImpl.wplus
                          (WordImpl.wplus
                             (WordImpl.wplus
                                (WordImpl.wplus
                                   (WordImpl.wplus
                                      (WordImpl.wplus
                                         (WordImpl.wplus
                                            (WordImpl.wplus
                                               (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus iv (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
                                                  (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 4)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
                       (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
            _ aspaceo _    cr3val Pcurrent_aspace q
          with      "[Hrdi Hrbp  Hrbx Hrcx Hrsp  Hr13 Hr12  Hr14 Hr15 Hvrdi0 Hvrdi8 Hvrdi16 Hvrdi24 Hvrdi32 Hvrdi40 Hvrdi48 Hvrdi56 Hvrsid0 Hvrsid8 Hvrsid16 Hvrsid24  Hvrsid32 Hvrsid40 Hvrsid48  Hmodaladdrspace HPost]");last first.

  {
    iFrame.
  }
  {
    done.
  }
  
  iIntros "%".
  iIntros "[Hcr3val Hpost]".
  unfold  wpd_mov_reg64_vmem64_off.P'.
  iDestruct "Hpost" as "[Hrip [Hrax [Hrsi [Hvrsid56 [HPGasic HPcurrent]]]]]".

 
   unfold switch_addr_space_L16.

iAssert((P_all_current γas aspacec aspaceo m lsmapc paddrsc
           rsid0v rsid8v rsid16v rsid24v rsid32v rsid40v rsid48v rsid56v rbxv  rcxv rsbpv rbpv r12v r13v r14v r15v  cr3val  q Pcurrent_aspace)cr3val  ) %I with
     "[HPGasic  Hrdi Hrsi Hrbx Hrcx Hrsp Hrbp Hr14 Hr12 Hr13 Hr15 Hvrdi0 Hvrdi8 Hvrdi16 Hvrdi24 Hvrdi32 Hvrdi40 Hvrdi48 Hvrdi56 Hvrsid0 Hvrsid8 Hvrsid16 Hvrsid24 Hvrsid32 Hvrsid40 Hvrsid48 Hvrsid56 HPcurrent ]" as "HPall_current".
   {
     iFrame.
   }

   iApply (wpd_mov_ctl_reg64_modal _ _ _ rax (WordImpl.wplus
                    (WordImpl.wplus
                       (WordImpl.wplus
                          (WordImpl.wplus
                             (WordImpl.wplus
                                (WordImpl.wplus
                                   (WordImpl.wplus
                                      (WordImpl.wplus
                                         (WordImpl.wplus
                                            (WordImpl.wplus
                                               (WordImpl.wplus
                                                  (WordImpl.wplus
                                                     (WordImpl.wplus
                                                        (WordImpl.wplus
                                                           (WordImpl.wplus
                                                              (WordImpl.wplus
                                                                 (WordImpl.wplus iv (WordImpl.from_nat 64 7))
                                                                 (WordImpl.from_nat 64 7))
                                                              (WordImpl.from_nat 64 7))
                                                           (WordImpl.from_nat 64 7))
                                                        (WordImpl.from_nat 64 7))
                                                     (WordImpl.from_nat 64 7))
                                                  (WordImpl.from_nat 64 7))
                                               (WordImpl.from_nat 64 4))
                                            (WordImpl.from_nat 64 7))
                                         (WordImpl.from_nat 64 7))
                                      (WordImpl.from_nat 64 7))
                                   (WordImpl.from_nat 64 7))
                                (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
                          (WordImpl.from_nat 64 7))
                       (WordImpl.from_nat 64 7))
                    (WordImpl.from_nat 64 7)) rsid56v  cr3val  (P_all_current γas aspacec aspaceo m lsmapc paddrsc rsid0v rsid8v rsid16v rsid24v rsid32v rsid40v rsid48v rsid56v rbxv rcxv rsbpv rbpv r12v r13v r14v r15v cr3val q Pcurrent_aspace) (P_gasi_id γas m lsmapo paddrso ∗ Pother_aspace)   _ with "[HPost]");last first.
   {
     iFrame.
     
   }
   {
     done.
   }
   unfold wpd_def.
   iIntros "H".

   iIntros "Hp".
   

     
   iDestruct "Hp" as "[Hcr3 [Hmodalcurrent [HPgasiother [Hrip  [ HPother Hpct']]]]]".
   iApply "HPost".
   {
     done.
   }
   
     iFrame "Hcr3".
     iFrame "Hpct'".
     iFrame "HPgasiother".
     iFrame "HPother".
     iDestruct "Hrip" as "[Hgasio Hrip]".
     iFrame "Hrip".
     unfold P_all_current.
     iFrame "Hmodalcurrent".
     iFrame "Hgasio".
     

   
 Qed.
 
End proof_switch_addr_space_hd.
