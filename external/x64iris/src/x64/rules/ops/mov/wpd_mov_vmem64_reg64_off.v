(*
---------------------------------------------------------------------------------
| Title: wpd_mov_mem64_reg64_off.v                                             |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |                                                                       
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| ASM-Signature: mov mem64 (addressing off) reg64                                |
| Desc: This file includes the proof rule for updating the in a memory location  |
| referenced with --v--> virtual pointsto with a value in a register             |
| Addressing is offseted                                                         |
|                                                                                |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
|                                                                                |
-------------------------------------------------------------------------------
 *)
From iris.algebra Require Import excl_auth .
From x64iris Require Import current_axioms machine_defs machine_lemmas notation x64semantics wp_state_interp addrspace gen_addrspace gen_direct_paddrs gen_global_addrspaces gen_reg gen_mem reg_rules mem_rules wp_hoare_d  phys_mem_pointsto wp_seq virtual_pointsto  pointwise vprop.
From x64iris Require Import x64.rules.ops.util.walk_pgtable.
From AMD64 Require Import Word Instructions.
Require Import Setoid.
Require Import Coq.Init.Logic.


Section wpd_mov_vmem64_reg64_off.
  Context `{!heapG Σ} `{!addrspaceG Σ} `{!MaddrspaceG Σ} `{!directmappingG Σ}.

   Lemma x64h_reg_update_1_dep_1  `{!x64hG Σ} σr  l b b' :
  σr !! l = Some b →
  let σreg := <[l := b']> σr in
 gen_reg_interp  σr    ∗ reg_mapsto_def l (DfracOwn 1) b   ==∗
  gen_reg_interp  σreg ∗ reg_mapsto_def l (DfracOwn 1) b'.
Proof.
  intros Hl ?. 
  (* Perform a ghost state update. *)
  iIntros "(Hh & Hmapsto)".
  iAssert ( ⌜σr !! l = Some b⌝)%I as "Hreglookup".
  {
    iPureIntro.
    done.
  }
  
  iMod (gen_reg_update _ l _ b' with "Hh Hmapsto") as "(Hh & Hmapsto)".
  iModIntro.
  
  iFrame.
Qed.
   Lemma two_minus0plus1lt64minus0 : (2 - 0 + 1 < 64 - 0)%nat. Proof. simpl. repeat constructor. Defined.


   Definition P_gasi_id γ m lsmap paddrs (*qp*): vProp Σ :=
    Mstablemap_auth_v γ m ∗
      is_addrspace_extended_id  m lsmap  paddrs (*qp*).


    Definition P γ raddr off maddr m lsmap paddrs r iv rv mv qm qp P_frame : vProp Σ :=
      (
        (ir rip) ↦ᵣ (num iv) ∗
       (ir r) ↦ᵣ (num rv) ∗     
       (ir raddr) ↦ᵣ (num maddr) ∗
       (virtual_pointsto  γ (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) mv qm qp) ∗    
       P_gasi_id γ m lsmap paddrs (*(DfracOwn qp) *)∗
       P_frame  
   )%I.
    
    Definition P' γ raddr off maddr  m lsmap paddrs r iv  rv qm qp P_frame : vProp Σ :=
      (
         (ir rip) ↦ᵣ (num (WordImpl.wplus iv (WordImpl.from_nat 64 7))) ∗
       (ir r) ↦ᵣ (num rv) ∗     
       (ir raddr) ↦ᵣ (num maddr) ∗
       virtual_pointsto   γ (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) rv qm qp  ∗    
       P_gasi_id γ m  lsmap paddrs (*(DfracOwn qp)*)  ∗
       P_frame  
   )%I.
  
    Definition qone := 1%Qp.
    Lemma wpd_mov_vmem64_reg64_off γ s E es raddr   m lsmap  paddrs (off:word 32) r  (iv rv:word 64) (maddr :word 64) (mv :word 64) (cr3val:word 64)  qm qp  P_frame:
      wpd_def es  s E ( P' γ raddr off maddr  m lsmap paddrs  r iv rv qm qp P_frame ) cr3val -∗  
          wpd_def (ISeq (ISingleton (mov (mov_mem64_reg64 (addressing_offset off raddr) r))) es) s E ( P γ raddr off maddr  m lsmap paddrs r iv rv mv qm qp P_frame) cr3val.
  Proof.

    iIntros "Hpost".    
    
    iDestruct ("Hpost" with "[% //]") as "Hpost".
    
    iIntros (HT) "Hpre".
    iDestruct "Hpre" as  "[Hcr3[ Hrip [Hrsrc  [Hraddr [Htablemapsto [HGasi HPframe]]]]]]".  

          (*head reducible*)
      unfold virtual_pointsto.
      iDestruct "HGasi" as "HGasiauthsmap".

      unfold virtual_pointsto.

      iDestruct "HGasiauthsmap" as "[HMspacesauthmap [HGasiauthsmap HL4L1s]]".

      unfold addr_space_pickup.
      iDestruct "HGasiauthsmap" as (γa) "[% HGasiauthsmap]".
      rename H into Hgammalookup.
      
      iDestruct "Htablemapsto" as (paddr γa') "[Hpteaspaces[Hfracsmap Hpaddrmapsto]]".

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

      iDestruct "HGasiauthsmap" as "[HGasiauthsmap Hisaspaceextended]".
      iDestruct (smap_lookup_non_drop_v γa lsmap (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32))  paddr  qp with "HGasiauthsmap")  as "Hfracsmaplookup ".

      
      iSpecialize ("Hfracsmaplookup" with "Hfracsmap") .

      iDestruct "Hfracsmaplookup" as "[% [HGasiauthsmap Hstablemapsto]]".
     (*
      iDestruct (big_sepM_lookup_acc_v  lsmap  (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) paddr cr3val with "[HL4L1s]") as "[HL4L1 HlookupL4L1]".
      {
        done.
      }
      {
        iFrame.
      }
      *)
      set Φ := λ k v , (∃ entry entry0 entry1 entry2 : word 64, addrspace.L4_L1_ttable_pointstos  k entry entry0 entry1 entry2 v ∗ ⌜pte_paddr_def entry2 k = v⌝)%I.
      iDestruct (big_sepM_lookup_acc Φ lsmap  (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32))  paddr H with "[HL4L1s]") as "[HL4L1 HlookupL4L1]".
      {
        iFrame.
      }      
      unfold Φ.    

      iDestruct "HL4L1" as (entry entry0 entry1 entry2) "[HL4L1 Haddrl1]".

      
      iAssert (wtraversal_mapsto_o off maddr entry entry0 entry1 entry2 paddr mv cr3val )%I with "[HL4L1 Hpaddrmapsto]" as "Htablemapsto".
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
      
      iApply (wpd_page_table_walk_off with "[Hpost HMspacepointsto HMspacesauthmap HGasiauthsmap Hstablemapsto Haddrl1 HlookupL4L1 Hisaspaceextended]").
      3: {
        unfold walk_pgtable.P.
        
        iFrame.
        done.
      }
      2: {
        done.
      }

      iIntros "%".
      iIntros "[Hcr3 Hphysicalwalk]".

      iApply "Hpost".
      iFrame.
      unfold walk_pgtable.P'.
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
      iSplitL "Hpaddr Hstablemapsto HMspacepointsto".
      {
        
        iExists paddr.
        iExists γa.

        iFrame.
      }

      unfold addr_space_pickup.
      iExists γa.
      iFrame.
      iPureIntro.
      done.

    
    
  Qed.

End  wpd_mov_vmem64_reg64_off.
