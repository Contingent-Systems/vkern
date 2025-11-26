(*
---------------------------------------------------------------------------------
| Title: wpd_reg64_ptemem64.v                                                    |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |   
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| ASM-Signature: mov mem64 (addressing base reg64) reg64                         |      
| Desc: This file includes the proof rule updating the registe value             |
| with a value in a memory location referenced by --vpte--> pointso with a       |
| register value in the base addressing mode                                     |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
|                                                                                |
|                                                                                |
-------------------------------------------------------------------------------
 *)
From iris.algebra Require Import excl_auth .
From x64iris Require Import tactics current_axioms machine_defs machine_lemmas notation x64semantics wp_state_interp addrspace gen_addrspace gen_global_addrspaces gen_direct_paddrs gen_reg gen_mem reg_rules mem_rules wp_hoare_d  phys_mem_pointsto wp_seq pte_pointsto  pointwise vprop virtual_pointsto.
From x64iris Require Import x64.rules.ops.util.walk_pgtable_ro_base.
From x64iris Require Import x64.rules.ops.util.walk_pgtable_base.
From AMD64 Require Import Word Instructions.
Require Import Setoid.
Require Import Coq.Init.Logic.



Section wpd_mov_reg64_ptemem64_base.
  Context `{!heapG Σ} `{!addrspaceG Σ} `{!MaddrspaceG Σ}  `{!directmappingG Σ}.

  
 Definition P_gasi_id γ m lsmap  paddrs (*qp*): vProp Σ :=
    Mstablemap_auth_v γ m ∗
      is_addrspace_extended_id  m lsmap   paddrs (*qp*).
 Definition Pid  γ  raddr maddr  m lsmap  paddrs r  iv paddr rv mv qm qs qp P_frame : vProp Σ :=
      (
       (ir rip)  ↦ᵣ (num iv) ∗
       (ir r) ↦ᵣ (num rv) ∗     
       (ir raddr) ↦ᵣ (num maddr) ∗
       pte_pointsto_qm_qs_qp γ maddr paddr mv qp qs qm ∗ 
       P_gasi_id γ m lsmap  paddrs (*(DfracOwn qp)*)  ∗
       P_frame  
      )%I.
 
 Print exploit_register_regval.
    Definition qone := 1%Qp.

    
    Definition P'id γ  raddr maddr  m lsmap  paddrs r  iv paddr mv qm qs qp P_frame : vProp Σ :=
      (
       (((⌜ raddr ≠ rax ∧ raddr ≠ rbx ∧ raddr ≠ rcx ∧ raddr ≠ rdx ∧  raddr ≠ rdi ∧ raddr ≠ rsi ∧ raddr ≠ r8 ∧ raddr ≠ r9 ∧ raddr ≠ r10 ∧ raddr ≠ r11 ∧ raddr ≠ r14 ∧ raddr ≠ r15 ∧raddr ≠ rip⌝) ∗
          (ir rip)  ↦ᵣ (num (WordImpl.wplus iv (WordImpl.from_nat 64 4)))) ∨
         ( (⌜raddr ≠ rsp ∧ raddr ≠ r12 ∧ raddr ≠ rbp ∧ raddr ≠ r13⌝) ∗  (ir rip)  ↦ᵣ (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))))   ∗
       (ir r) ↦ᵣ (num mv) ∗     
       (ir raddr) ↦ᵣ (num maddr) ∗
       pte_pointsto_qm_qs_qp γ maddr paddr mv qp qs qm ∗   
       P_gasi_id γ m  lsmap  paddrs (*(DfracOwn qp)*)  ∗
       P_frame  
   )%I.
  

    Lemma wpd_mov_reg64_ptemem64_base_id γ  (s:stuckness) (E:coPset) es raddr   m lsmap  paddrs r (iv rv:word 64) (maddr  :word 64) (paddr mv:word 64)  (P_frame: vProp Σ)  cr3val qm qs qp :
      wpd_def es  s E  (P'id γ  raddr maddr  m lsmap  paddrs r  iv paddr mv qm qs qp P_frame )  cr3val  -∗
                        wpd_def (ISeq (ISingleton (mov (mov_reg64_mem64 r (addressing_base raddr)))) es)  s E  (Pid γ  raddr maddr  m lsmap  paddrs r  iv paddr rv mv qm qs qp P_frame  ) cr3val  .
  Proof.

    iIntros "Hpost".

    iDestruct ("Hpost" with "[% //]") as "Hpost".

   
    iIntros (HT) "Hpre".
    
    iDestruct "Hpre" as "[Hcr3 [Hrip [Hrsrc  [Hraddr [Htablemapsto [HGasiauthsmap Hpframe]]]]]]".
    
    
    unfold virtual_pointsto.
          
       unfold virtual_pointsto.
       
       iDestruct "HGasiauthsmap" as "[HMspacesauthmap [HGasiauthsmap HL4L1s]]".
       
       unfold addr_space_pickup.
       iDestruct "HGasiauthsmap" as (γa) "[% HGasiauthsmap]".
       rename H into Hgammalookup.
       
       iDestruct "Htablemapsto" as ( γa') "[Hpteaspaces[Hfracsmap Hpaddrmapsto]]".

       unfold Mstable_ptsto_v.
       unfold Mstablemap_auth_v.
       iDestruct (Msmap_lookup_non_drop with "HMspacesauthmap") as "HH".
       iSpecialize ("HH" with "Hpteaspaces").
       iDestruct "HH" as "[% [HMspacesauthmap HMspacepointsto]]".
       
       rename H into Hgammalookup'.
       
       assert ( γa = γa' ). 
       {
         rewrite Hgammalookup in Hgammalookup'.
         inversion Hgammalookup'.
         done.
       }

       replace γa' with γa.
       rename H into Hgammaeq.

       iDestruct "HGasiauthsmap" as "[HGasiauthsmap [Hdmapsto Hisaspaceextended]]".
       iDestruct (smap_lookup_non_drop_v γa lsmap (maddr)  paddr qs  with "HGasiauthsmap")  as "Hfracsmaplookup ".

      
      iSpecialize ("Hfracsmaplookup" with "Hfracsmap") .

      iDestruct "Hfracsmaplookup" as "[% [HGasiauthsmap Hstablemapsto]]".

      (*
      iDestruct (big_sepM_lookup_acc_v lsmap  (maddr ^+ WordImpl.concat (WordImpl.zero 32) off) paddr cr3val with "[HL4L1s]") as "[HL4L1 HlookupL4L1]".
      {
        done.
      }
      {
        iFrame.
      }
       *)

        set Φ := λ k v , (∃ entry entry0 entry1 entry2 : word 64, addrspace.L4_L1_ttable_pointstos  k entry entry0 entry1 entry2 v ∗ ⌜ pte_paddr_def entry2 k = v⌝)%I.

      iDestruct (big_sepM_lookup_acc Φ lsmap  (maddr ) paddr H with "[HL4L1s]") as "[HL4L1 HlookupL4L1]".
      {
        iFrame.
      }      
      unfold Φ.    
      
      (*iDestruct "Hstablemapsto" as "[Hstablemapsto HL4L1]".*)
          

  iDestruct "HL4L1" as (entry entry0 entry1 entry2) "[HL4L1 Haddrl1]".

      
      iAssert (wtraversal_mapsto_qp maddr entry entry0 entry1 entry2 paddr mv _ cr3val )%I with "[HL4L1 Hpaddrmapsto]" as "Htablemapsto".
      {
        unfold wtable_mapsto.
        unfold L4_L1_ttable_pointstos.

        unfold pmapsto.
        iDestruct "HL4L1" as "[% [H4 [H3 [H2 H1]]]]".
        unfold wtraversal_mapsto.

        iDestruct "H1" as "[H1 %]".
        
        iFrame.
        done.
      }

      
      iApply (wpd_walk_pgtable_ro_base_id _ _ _ raddr _ _ _ _ paddr  r _ _ _ _ cr3val P_frame   with "[Hpost HMspacepointsto HMspacesauthmap HGasiauthsmap Hstablemapsto Haddrl1  HlookupL4L1 Hisaspaceextended Hdmapsto]").
      3: {
        unfold walk_pgtable_ro_base.P.
        iFrame.
        
      }
      2: {
        done.
      }

      iIntros "%".
      iIntros "[Hcr3 Hphysicalwalk]".

      iApply "Hpost".
      iFrame.

      iDestruct "Hphysicalwalk" as "[Hrip [Hrsrc [Hraddr [Htablemapsto HPframe]]]]".
      iDestruct "Htablemapsto" as "[Hgetbit HL4L1]".

      iDestruct "HL4L1" as "[HL4 [HL3 [HL2 [HL1 [Hpaddr %]]]]]".

      
      iSpecialize ("HlookupL4L1" with "[HL4 HL3 HL2 HL1 Hgetbit Haddrl1]").
      {
              
        iExists _, _ , _ ,_.
        
        unfold L4_L1_ttable_pointstos.
        
        iFrame "Hgetbit".

        iFrame.
        done.
      }
      
      iFrame.

      unfold virtual_pointsto.
     
      iSplitL " Hstablemapsto  HMspacepointsto".
      {
        
        iExists γa.

        iFrame.
      }

      unfold addr_space_pickup.
      iExists γa.
      iFrame.
      iPureIntro.
      done.  
Qed.

 
End wpd_mov_reg64_ptemem64_base.
