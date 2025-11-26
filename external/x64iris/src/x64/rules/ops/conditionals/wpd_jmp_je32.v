(*
---------------------------------------------------------------------------------
| Title: wpd_jmp_je32.v                                                          |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |   
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
|                                                                                |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
|  wpd_jmp_je32.v                                                                |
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

From x64iris Require Import current_axioms tactics notation x64semantics wp_state_interp gen_addrspace gen_direct_paddrs gen_reg gen_mem gen_flagset reg_rules mem_rules
                            addrspace wp_hoare_d machine_defs machine_lemmas  phys_mem_pointsto phys_mem_bytes_pointsto wp_seq vprop virtual_pointsto .
From x64iris Require Import gen_global_addrspaces gen_addrspace Map ghost_map gmap_own.
From AMD64 Require Import Word Instructions PhysMem VirtMem .
Require Import Setoid.
Require Import Coq.Init.Logic.

Section wpd_je_rel32.
  
  Context `{!heapG Σ}
    `{!addrspaceG Σ}
    `{!MaddrspaceG Σ}
    `{!gen_memG (word 64) (nat) (word 8) Σ}
    `{!gen_flagGS flags nat Σ}  `{!directmappingG Σ}.

Check wp_seq.
       Definition PTrue : vProp Σ := ⌜ True ⌝.
  
Lemma exploit_register_flagset_regval σr σm  q v :
     (flg v) = (regset_get (regToregset σr) (fl rflags)) -> 
     x64h_interp  σm  σr ∗
       reg_mapsto_def (fl rflags) q (flg v) -∗
                               ⌜ σr !! (fl rflags) = Some (flg v)   ⌝.
   Proof.
     iIntros (Hregflags)  "(Hh & Hc )".
     iDestruct (exploit_reg_mapsto σr  (fl rflags)  q (regset_get (regToregset σr) (fl rflags))  with "[Hh]") as "HH".
     {
       iFrame.
       rewrite /x64h_interp.
       iDestruct "Hh" as "[Hmh Hrh]".
       iFrame.
     }

     rewrite Hregflags.
     iDestruct ("HH" with "Hc") as "Hcv".
     iFrame.
   Qed.



   Definition P_gasi_id γ m lsmap  paddrs (*qp*): vProp Σ :=
    Mstablemap_auth_v  γ m ∗
      is_addrspace_extended_id_flags  m lsmap   paddrs (*qp*).
                                        
   Definition qone := 1%Qp.

   Print dfrac.
   Definition PCodeAt  γ s E  (Pnext:vProp Σ)  (ip:word 64)  off (*(q:dfrac)*)  (*(γ:Maddrspace_names) *) m (flagsmap:gmap flags nat) lsmap  paddrs flaglist  : vProp Σ:=
     ∃ es (bytes:gmap nat (word 8)) v0, ⌜ bytes !! 0 = Some v0⌝ ∗
        ( PTrue -∗
           wpd_def es s E  (Pnext ∗  (ir rip) ↦ᵣ (num (WordImpl.wplus ip (sign_extend_to off 64 le_32_64 le_1_32))) ∗
               (fl rflags)  ↦ᵣ (flg  flaglist) ∗
               gen_flag_interp_v (<[ZF:=1]>flagsmap) ∗
               (flag_mapsto_def_v  ZF  (DfracOwn 1) 1)  ∗ 
               P_gasi_id γ m lsmap  paddrs (*q *)))  ∗
        PBytesAt γ (WordImpl.wplus ip (sign_extend_to off 64 le_32_64 le_1_32))   bytes ∗
        PInstr (map_to_list bytes).*2 es .

     Definition Pirp ip (*flagslist*)  : vProp Σ :=  (ir rip) ↦ᵣ (num ip) (*∗ (fl rflags)  ↦ᵣ (flg flagslist) ∗  ⌜(flags_set_contains flagslist ZF)⌝*).      

     Print flag_mapsto_def_v.
   Definition Pjmp γ Pn (m:gmap (word 64) addrspace_names) flaglist flagsmap bzf lsmap  paddrs  s E ip off (*(q:dfrac)*) (*(γ:Maddrspace_names)*) : vProp Σ :=
     Pn  ∗  Pirp ip  ∗  (fl rflags)  ↦ᵣ (flg  flaglist) ∗
       gen_flag_interp_v  (<[ZF:=bzf]>flagsmap) ∗
       ((*∃ bzf,*) flag_mapsto_def_v  ZF  (DfracOwn 1) bzf) ∗
       P_gasi_id γ m lsmap  paddrs (*q*) ∗
       PCodeAt γ s E  Pn  ip off  (*q*) (*γ*) m flagsmap lsmap paddrs flaglist (* ∗
       PCodeAt  s E 0 Pn (WordImpl.wplus ip (WordImpl.from_nat 64 5))  (*q*) (*γ*) m flagsmap lsmap paddrs flaglist *)
  .

   Definition Pjmpf   γ Pn ip  (*q*)  m flaglist flagsmap lflagsmap  paddrs: vProp Σ :=
     
    (Pn ∗
       ( gen_flag_interp_v (<[ZF:=0]> flagsmap) ∗  flag_mapsto_def_v  ZF  (DfracOwn 1) 0 ∗  ⌜ flags_set_contains flaglist ZF = false⌝ ) ∗
      (ir rip  ↦ᵣ num  (WordImpl.wplus ip (WordImpl.from_nat 64 5))) ∗
      (fl rflags)  ↦ᵣ (flg  flaglist) ∗
       P_gasi_id γ m lflagsmap  paddrs  ) %I.

Lemma wpd_je_rel32 γ E  es  s (off:word 32) ip (cr3val:word 64)  (*q *) Pn   m flaglist flagsmap bzf lflagsmap  paddrs :
  ((wpd_def es s E (Pjmpf  γ Pn ip  (*q*)  m flaglist flagsmap lflagsmap  paddrs) ) cr3val)-∗   ((wpd_def (ISeq (ISingleton  (je (jccrel32 off))) es) s E    (Pjmp  γ Pn m flaglist flagsmap bzf  lflagsmap  paddrs s E ip off (*q *)   ))  cr3val)%I.
Proof.
Admitted.

End wpd_je_rel32.  
