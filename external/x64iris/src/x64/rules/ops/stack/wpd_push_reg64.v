(*
---------------------------------------------------------------------------------
| Title: wpd_push_reg64.v                                                        |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |                                                                       
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| ASM-Signature: push reg64                                                      |
| Desc: This file includes the proof rule for updating the memory location       |
| shown by the stack pointer with the value from the register value              |
| and decrements the stack pointer                                               |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
|                                                                                |
-------------------------------------------------------------------------------
 *)
From iris.algebra Require Import excl_auth .
From x64iris Require Import current_axioms 
                            notation
                            x64semantics
                            wp_state_interp
                            gen_addrspace vprop
                            gen_reg gen_mem gen_addrspace gen_global_addrspaces gen_direct_paddrs addrspace machine_defs machine_lemmas
                            reg_rules mem_rules
                            phys_mem_pointsto wp_seq  wp_hoare_d virtual_pointsto.
From AMD64 Require Import Word Instructions.
Require Import Setoid.
Require Import Coq.Init.Logic.


 
Section phys_mem_pointsto_wo_reg.
  Context `{!heapG Σ} `{!addrspaceG Σ} `{!MaddrspaceG  Σ} `{!directmappingG Σ}.

 
  Definition wtable_lookups (σ:machine_base.state)  (cr3val:word 64) (entry entry0 entry1 entry2 paddr :word 64)  maddr (v :word 64)  :=
     σ.(reg) !! (cr cr3) = Some (num cr3val) ∧
     ∃ (σd4 σd3 σd2 σd1 σd0 : gmap (word 12) ( word 64)),
             σ.(mem) !! (l4M52 maddr cr3val) = Some σd4 ∧
             σd4 !! (l4off maddr cr3val) = Some entry ∧
             σ.(mem) !! (l3M52 maddr entry) = Some σd3 ∧
             σd3 !! (l3off maddr entry) = Some entry0 ∧
             σ.(mem) !! (l2M52 maddr entry0) = Some σd2 ∧
             σd2 !! (l2off maddr entry0) =   Some entry1  ∧
             σ.(mem) !! (l1M52 maddr entry1) = Some σd1 ∧
             σd1 !! (l1off maddr entry1) = Some entry2  ∧
             σ.(mem) !! ( PhysMemWordImpl.pfn paddr)  = Some σd0 ∧
               σd0 !!( PhysMemWordImpl.page_off paddr)  = Some v ∧ ( pte_paddr_def entry2 maddr) =paddr .
  
  Lemma wexploit_table_traversal_addr maddr entry entry0 entry1 entry2 paddr cr3val  (v:word 64) σ :
  x64h_interp  σ.(mem)  σ.(reg) -∗
       ((cr cr3) ↦ᵣ (num cr3val)) cr3val -∗
       (wtraversal_mapsto maddr entry entry0 entry1 entry2 paddr v) cr3val   -∗

       ( x64h_interp  σ.(mem)  σ.(reg) ∗
        (⌜ wtable_lookups σ  cr3val entry entry0 entry1 entry2 paddr maddr v⌝ )∗
        ((cr cr3 )↦ᵣ num cr3val ∗
           wtraversal_mapsto maddr entry entry0 entry1 entry2 paddr v)cr3val ).
  Proof.
    iIntros "Hx64h_context".
  iIntros "Hcr3val".

  iIntros  "Htravelmapsto".
  
  rewrite /wtraversal_mapsto.
  unfold wtable_lookups.
  iDestruct "Htravelmapsto"  as  "[Hgetbits [Hlm4ptsto [Hlm3ptsto [Hlm2ptsto [Hlm1ptsto [Hpaddr %]]]]]]".
  
(*  destruct H as (Hentry&Hentry0&Hentry1&Hpaddr).*)

  rewrite /reg_mapsto_def_v.
  iDestruct "Hcr3val" as "[Hcr3val %]".

  iDestruct (exploit_register_regval_non_drop σ.(reg) σ.(mem) (cr cr3) _ (num cr3val) with "[Hx64h_context Hcr3val ]") as "[% [Hx64h_context Hcr3val]]".
  {
    iFrame.
    

  }

  

  iDestruct "Hx64h_context" as "[Hx64h_context_mem Hx64h_context_reg]".

  
  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
  {
    iFrame.
  }

  iSpecialize ("H" with "Hlm4ptsto").

  iDestruct "H" as  "[% [Hx64h_context_mem Hlm4ptsto]]".

  
  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
  {
    iFrame.
  }

  iSpecialize ("H" with "Hlm3ptsto").

  iDestruct "H" as  "[% [Hx64h_context_mem Hlm3ptsto]]".

  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
  {
    iFrame.
  }

  iSpecialize ("H" with "Hlm2ptsto").

  iDestruct "H" as  "[% [Hx64h_context_mem Hlm2ptsto]]".

  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
  {
    iFrame.
  }

  iSpecialize ("H" with "Hlm1ptsto").

  iDestruct "H" as  "[% [Hx64h_context_mem Hlm1ptsto]]".

  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem]") as "H".
  {
    iFrame.
  }

  rewrite /pmapsto.


  iSpecialize ("H" with "Hpaddr").

  iDestruct "H" as  "[% [Hx64h_context_mem Hpaddr]]".

  
  iFrame.
  

  iSplitR.
  {
    iPureIntro.
  split
    + done.
  
  
  
  + done.
  +
    
    -  destruct H2 as (σd4 & H10 & H11).
       destruct H3 as (σd3 & H20 & H21).
       destruct H4 as (σd2 & H30 & H31).
       destruct H5 as (σd1 & H40 & H41).
       destruct H6 as (σdp & H50 & H51).
       exists σd4, σd3, σd2, σd1, σdp.
       split.
       * done.
       * done.
  }

  iPureIntro.
  done.
Qed.   
   
  
End phys_mem_pointsto_wo_reg.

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

                                                                                                             
Section wpd_pushreg64. 
  Context `{!heapG Σ} `{!addrspaceG Σ} `{!MaddrspaceG Σ} `{!directmappingG Σ} .

  
   Definition P_gasi_id  γ m lsmap  paddrs (*qp*): vProp Σ :=
    Mstablemap_auth_v  γ m ∗
      is_addrspace_extended_id   m lsmap   paddrs (*qp*).


    Definition P  γ maddr  m lsmap  paddrs r  iv rv mv qm qp P_frame: vProp Σ :=
      (
       (ir rip)  ↦ᵣ (num iv) ∗
       (ir r) ↦ᵣ (num rv) ∗
       (ir rsp) ↦ᵣ (num maddr) ∗
       (virtual_pointsto  γ (proj1_sig (VirtMemImpl.address_minus (exist _ maddr I)  w8_64_aligned)) mv qm qp) ∗    
       P_gasi_id  γ m lsmap  paddrs (*(DfracOwn qp)*)  ∗
       P_frame  
   )%I.

    Definition P'  γ maddr  m lsmap  paddrs r  iv rv qm qp P_frame : vProp Σ :=
      (
       (ir rip) ↦ᵣ (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))∗
          
       (ir r) ↦ᵣ (num rv) ∗
       (ir rsp) ↦ᵣ (num (proj1_sig (VirtMemImpl.address_minus (exist _ maddr I)  w8_64_aligned))) ∗
        virtual_pointsto γ (proj1_sig (VirtMemImpl.address_minus (exist _ maddr I)  w8_64_aligned)) rv qm qp  ∗    
        P_gasi_id γ  m  lsmap   paddrs (*(DfracOwn qp)*) ∗
        P_frame  
   )%I.


 Lemma wpd_push_reg64 γ (s:stuckness) (E:coPset) es    m lsmap  paddrs r  (iv rv:word 64) (maddr  :word 64) (mv:word 64)  (Pframe: vProp Σ)  cr3val qm qp :
  wpd_def es  s E  (P'  γ maddr  m lsmap  paddrs r  iv rv qm qp Pframe ) cr3val  -∗ wpd_def (ISeq (ISingleton (push (push_reg64 r ))) es)  s E (P  γ maddr  m lsmap  paddrs r  iv rv mv qm qp Pframe  ) cr3val  .
 Proof.
  iIntros "Hpost".

    iDestruct ("Hpost" with "[% //]") as "Hpost".
    
    

    iIntros (HT) "Hpre".
    
    iDestruct "Hpre" as "[Hcr3 [Hrip [Hrsrc  [Hraddr [Htablemapsto [HGasiauthsmap Hpframe]]]]]]".

    iApply wp_seq.
    iApply wp_lift_atomic_head_step_no_fork; first done.
    iIntros (σ1 ns κ κs n) "Hstate". iModIntro. iSplit.
    (* First, prove that this instruction is reducible. *)
    {
      
      intro_state_interp.

      unfold P_gasi_id.
      unfold virtual_pointsto.

      iDestruct "HGasiauthsmap" as "[HMspacesauthmap [HGasiauthsmap HL4L1s]]".

      unfold addr_space_pickup.
      iDestruct "HGasiauthsmap" as (γa ) "[% HGasiauthsmap]".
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
      iDestruct "HGasiauthsmap" as "[HGasiauthsmap [Hdauth Hisaspaceextended]]".
      iDestruct (smap_lookup_non_drop_v γa lsmap (proj1_sig (VirtMemImpl.address_minus (exist _ maddr I)  w8_64_aligned))  paddr qp with "HGasiauthsmap")  as "Hfracsmaplookup ".
      
      iSpecialize ("Hfracsmaplookup" with "Hfracsmap") .
       

      iDestruct "Hfracsmaplookup" as "[% [HGasiauthsmap Hstablemapsto]]".
     (*
      iDestruct (big_sepM_lookup_acc_v lsmap  maddr paddr cr3val  with "HL4L1s") as "[HL4L1 HlookupL4L1]".
      {
        done.
      }
      *)

        set Φ := λ k v , (∃ entry entry0 entry1 entry2 : word 64, L4_L1_ttable_pointstos  k entry entry0 entry1 entry2 v ∗  ⌜pte_paddr_def entry2 k = v⌝ )%I.

      iDestruct (big_sepM_lookup_acc Φ lsmap  (proj1_sig (VirtMemImpl.address_minus (exist _ maddr I)  w8_64_aligned)) paddr H with "[HL4L1s]") as "[HL4L1 HlookupL4L1]".
      {
        iFrame.
        
      }      
      unfold Φ.    
      (*iDestruct "Hstablemapsto" as "[Hstablemapsto HL4L1]".*)
          
      iDestruct "HL4L1" as (entry entry0 entry1 entry2) "[HL4L1 %]".
      rename H0 into Hpaddr_eq.
      
      
      iAssert (wtraversal_mapsto (proj1_sig (VirtMemImpl.address_minus (exist _ maddr I)  w8_64_aligned)) entry entry0 entry1 entry2 paddr  mv cr3val )%I with "[HL4L1 Hpaddrmapsto]" as "Htablemapsto".
      {
        unfold wtable_mapsto.
        unfold L4_L1_ttable_pointstos.

        unfold pmapsto.
        iDestruct "HL4L1" as "[H4 [H3 [H2 H1]]]".
        unfold wtraversal_mapsto.
        rewrite Hpaddr_eq.
        iFrame.
        
      }
      iDestruct (wexploit_table_traversal_addr  (proj1_sig (VirtMemImpl.address_minus (exist _ maddr I)  w8_64_aligned)) entry entry0 entry1 entry2 paddr cr3val  mv σ1  with "[$]") as "Htablelookups".
      

      
      unfold wtable_mapsto.
      iSpecialize ("Htablelookups" with "[Hcr3]").
      {
        iFrame.
      }

      
      

      (*clear entry. clear entry0. clear entry1.  *)
      iDestruct "Htablemapsto" as (*(entry entry0 entry1 )*) "Htablemapsto".      
      unfold wtraversal_mapsto.
      iSpecialize ("Htablelookups" with "Htablemapsto").

      iDestruct "Htablelookups" as "[Hph Htablelookups]".
      unfold wtable_lookups.
      iDestruct "Htablelookups" as "[Htablelookups Hpointers]".
      
    
      iDestruct "Htablelookups" as (σd4 σd3 σd2 σd1 σd0) "[% [% [%[% [% [% [% [%  [% [% [% %]]]]]]]]]]]".
      rename H10 into Hpaddr_eq'.
      iDestruct "Hpointers" as "[Hcr3 [Hgetbit Hpointers]]".
      iDestruct "Hgetbit" as "%".
      
      destruct H10 as (Hbit4 & Hbit3 & Hbit2 & Hbit1).

      iDestruct "Hraddr" as "[Hraddr Hraddrpure]".
      iDestruct (exploit_register_regval _ _ (ir rsp) _ _ with "[$]") as "%".

      set grsrc := (ir r).
      iDestruct "Hrsrc" as "[Hrsrc Hrsrcpure]".
      iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
      
      set grcr3 := (cr cr3).
      iDestruct "Hcr3" as "[Hcr3 Hcr3pure]".
      iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
  
      
    iPureIntro. red.
    (*head_reducible.*)

    assert (Hnew:
             Some
               {|
                 machine_base.cpu := σ1.(machine_base.cpu);
                 reg := maptoreg (regset_add_rip_nat (regset_replace (regToregset σ1.(reg)) (ir rsp) (num (WordImpl.wminus maddr w8_64))) 3);
                 mem := PhysMemTomem (<[PhysMemWordImpl.pfn paddr:=<[PhysMemWordImpl.page_off paddr:=rv]> σd5]> σ1.(mem)) |}
             = exec_step (push (push_reg64 r )) σ1). 

      unfold exec_step.
      unfold exec_state.
      unfold exec_instr.
      unfold pop_instr.
      unfold push_instr.
      unfold memory_stack_push.

      destruct (ireg_lookup_eq σ1.(reg) r rv);first by auto.
      destruct (creg_lookup_eq σ1.(reg) cr3 cr3val); first by done.
      destruct (ireg_lookup_eq σ1.(reg) rsp maddr);first by auto.

      simpl.
      unfold VirtMemImpl.address_minus.
     
      erewrite core_page_walk_replace.
      done.
      rewrite H0;done.
      rewrite H1;done.
      rewrite H2;done.
      rewrite H3;done.
      rewrite H4;done.
      rewrite H5;done.
      rewrite H6;done.
      rewrite H7;done.
      rewrite H8;done.
      rewrite H9;done.
      rewrite Hpaddr_eq;done.
      done.
      done.
      done.
      done.
   exists []. exists ISkip.  exists  {|
           machine_base.cpu := σ1.(machine_base.cpu);
           reg := maptoreg (regset_add_rip_nat (regset_replace (regToregset σ1.(reg)) (ir rsp) (num (WordImpl.wminus maddr w8_64))) 3);
           mem := PhysMemTomem (<[PhysMemWordImpl.pfn paddr:=<[PhysMemWordImpl.page_off paddr:=rv]> σd5]> σ1.(mem)) |}.  exists []. constructor. assumption.
    }

  unfold wtraversal_mapsto. (*unfold resolve_ttable_mapsto.*)
  unfold wtraversal_mapsto.
  
  simpl language.expr in *.
  simpl language.observation in *.
  simpl language.to_val in *.
  simpl language.prim_step.
  simpl ectx_language.state in *.
  simpl ectx_language.expr.
  simpl ectx_language.head_step.
  iNext;
    
  iIntros ( i2 σ2 fk Hstep ).
  inv_prim_step.
  simpl ectx_language.head_step. 
  destruct_state_interp.
  
  set grsp := (ir rsp).
  iDestruct "Hraddr" as "[Hraddr Hraddrpure]".
  iDestruct (exploit_register_regval _ _ grsp _ _ with "[$]") as "%".

  set grsrc := (ir r).
  iDestruct "Hrsrc" as "[Hrsrc Hrsrcpure]".
  iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
  

  set grcr3 := (cr cr3).
  iDestruct "Hcr3" as "[Hcr3 Hcr3pure]".
  iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
  
  unfold P_gasi_id.
  unfold virtual_pointsto.

  iDestruct "HGasiauthsmap" as "[HMspacesauthmap [HGasiauthsmap HL4L1s]]".
  
  unfold addr_space_pickup.
  iDestruct "HGasiauthsmap" as (γa) "[% HGasiauthsmap]".
  
  rename H2 into Hgammalookup.
      
  iDestruct "Htablemapsto" as (paddr γa') "[Hpteaspaces[Hfracsmap Hpaddrmapsto]]".
  
  unfold Mstable_ptsto_v.
  unfold Mstablemap_auth_v.
  iDestruct (Msmap_lookup_non_drop with "HMspacesauthmap") as "HH".
  iSpecialize ("HH" with "Hpteaspaces").
  iDestruct "HH" as "[% [HMspacesauthmap HMspacepointsto]]".

  
  rename H2 into Hgammalookup'.
  
  assert ( γa = γa' ). 
  {
    rewrite Hgammalookup in Hgammalookup'.
    inversion Hgammalookup'.
    done.
  }
  
  replace γa' with γa.
  rename H2 into Hgammaeq.
  
  iDestruct "HGasiauthsmap" as "[HGasiauthsmap Hisaspaceextended]".

    
  iDestruct (smap_lookup_non_drop_v γa lsmap (proj1_sig (VirtMemImpl.address_minus (exist _ maddr I)  w8_64_aligned))  paddr qp with "HGasiauthsmap")  as "Hfracsmaplookup ".

  
          
  
  (*    
   iDestruct (smap_lookup_non_drop γa lsmap maddr paddr qp with "HGasiauthsmap")  as "Hfracsmaplookup".
   iSpecialize ("Hfracsmaplookup" with "Hstablemapsto") .

   iDestruct "Hfracsmaplookup" as "[Hfracsmaplookup [HGasiauthsmap Hstablemapsto]]".
    iAssert (⌜ lsmap !! maddr = Some paddr ⌝)%I with "Hfracsmaplookup" as "%".
   iDestruct (big_sepM_lookup_acc with "HL4L1s") as "[HL4L1 HlookupL4L1]".
   {
     done.
   }

   
   iDestruct "HL4L1" as (entry entry0 entry1) "HL4L1".
   *)

      
  (*unfold resolve_ttable_mapsto.*)
  (*iDestruct "Hresolvettablemapsto" as  (γaddrspace) "[Hl4pmapsto [Hl3pmapsto [Hl2Hresolve Hl1pmapsto]]]".*)
     
  (*
  unfold exec_step in H2.
  unfold exec_state in H2.
  unfold exec_instr in H2.
  unfold pop_instr in H2.
  unfold memory_stack_pop in H2.
  unfold memory_stack_push in H2.  
  unfold mov_instr in H2.
  unfold move_arith in H2.
  unfold arith_instr in H2.
  unfold push_instr in H2.
  unfold memory_stack_push in H2.  

  unfold reg_mem in H2.
  unfold memory_get_by_mode in H2.
  unfold memory_get in H2.
  unfold memory_replace in H2.
  unfold VirtMemImpl.load in H2.
  
  unfold VirtMemImpl.store in H2.
  
  unfold VirtMemImpl.translate in H2.
  unfold VirtMemImpl.translate_top_level in H2.
  unfold VirtMemImpl.translate_using_linear_addr_range in H2.
  
  unfold VirtMemImpl.translate_from_pml4e in H2.
  unfold  VirtMemImpl.check_fault_and_continue in H2.
  unfold VirtMemImpl.translate_using_linear_addr_range in H2.
  unfold VirtMemImpl.translate_from_pdpte in H2.
  unfold VirtMemImpl.check_fault_and_continue in H2.
  unfold VirtMemImpl.translate_using_linear_addr_range in H2.
  unfold VirtMemImpl.translate_from_pde in H2.
  unfold  VirtMemImpl.check_fault_and_continue in H2.
  unfold VirtMemImpl.translate_using_linear_addr_range in H2.

  
  unfold VirtMemImpl.translate_from_pte in H2.
  unfold  PhysMemWordImpl.load in H2.
  
  unfold  VirtMemImpl.check_fault_and_continue in H2.
  unfold VirtMemImpl.translate_using_linear_addr_range in H2.
  
  unfold VirtMemImpl.fix_for_pte in H2.
  unfold addressing_mode_effective in H2.
*)
  
    
  
  iSpecialize ("Hfracsmaplookup" with "Hfracsmap") .
  
  
  iDestruct "Hfracsmaplookup" as "[% [HGasiauthsmap Hstablemapsto]]".

  
  set Φ := λ k v , (∃ entry entry0 entry1 entry2 : word 64, L4_L1_ttable_pointstos  k entry entry0 entry1 entry2 v ∗  ⌜pte_paddr_def entry2 k = v⌝)%I.
  
  iDestruct (big_sepM_lookup_acc Φ lsmap  (proj1_sig (VirtMemImpl.address_minus (exist _ maddr I)  w8_64_aligned)) paddr H2  with "[HL4L1s]") as "[HL4L1 HlookupL4L1]".
  {
    iFrame.
  }      
  unfold Φ.    
  
  (*iDestruct "Hstablemapsto" as "[Hstablemapsto HL4L1]".*)
  iDestruct "HL4L1" as (entry entry0 entry1 entry2) "[HL4L1 %]".

  rename H3 into Hpaddr_eq.

  
  iAssert (wtraversal_mapsto  (proj1_sig (VirtMemImpl.address_minus (exist _ maddr I)  w8_64_aligned)) entry entry0 entry1 entry2 paddr  mv cr3val )%I with "[HL4L1 Hpaddrmapsto]" as "Htablemapsto".
  {
    unfold wtable_mapsto.
    unfold L4_L1_ttable_pointstos.
    
    unfold pmapsto.
    iDestruct "HL4L1" as "[% [H4 [H3 [H2 [ H1 %] ]]]]".
    unfold wtraversal_mapsto.
    iFrame.
    iPureIntro.
    done.
  }
  
  
  iDestruct (wexploit_table_traversal_addr  (proj1_sig (VirtMemImpl.address_minus (exist _ maddr I)  w8_64_aligned)) entry entry0 entry1 entry2 paddr cr3val  mv σ1  with "[$]") as "Htablelookups".
 

  unfold wtable_mapsto.
  iSpecialize ("Htablelookups" with "[Hcr3]").
  {
    unfold reg_mapsto_def_v.
    iFrame.
    done.
  }
  
        
  (*clear entry. clear entry0. clear entry1.  *)
  iDestruct "Htablemapsto" as (*(entry entry0 entry1 )*) "Htablemapsto".      
  unfold wtraversal_mapsto.
  iSpecialize ("Htablelookups" with "Htablemapsto").
  
  iDestruct "Htablelookups" as "[Hph Htablelookups]".
  unfold wtable_lookups.
  iDestruct "Htablelookups" as "[Htablelookups Hpointers]".
  
  iDestruct "Htablelookups" as (σd4 σd3 σd2 σd1 σd0) "[% [% [%[% [% [% [% [% [% [% [% %  ]]]]]]]]]]]".
  rename H13 into Hpaddr_refl.
  
  iDestruct "Hpointers" as "[Hcr3 [% Hpointers]]".
  destruct H13 as (Hbit4 &Hbit3 &Hbit2 &Hbit1).  



  (******************)
  iDestruct "Hpointers" as "[Hlm4 [Hlm3 [Hlm2 [Hlm1 Hpaddr ]]]]".
            
          
             simpl in H2.

             
                 iMod  (x64h_mem_update_1_dep (reg σ1) (mem σ1)  σd5 (PhysMemWordImpl.pfn paddr) (PhysMemWordImpl.page_off paddr)  _ rv

                    with "[Hph Hpaddr ]")
              as "(Hx64h & Hdst)".
  
            {
              auto.
            }
            {
              iFrame.
             iDestruct "Hpaddr" as "[Hpaddr %]". 
             done.
            }

            iDestruct "Hdst" as "[Hreg Hpmasto]".
            iMod  (x64h_reg_update_1_dep_1 σ1.(reg) grsp (num maddr) (num (proj1_sig (VirtMemImpl.address_minus (exist _ maddr I)  w8_64_aligned)))
                      with "[Hreg Hraddr ]")
              as "(Hx64hreg & Hrsp)".
            {
              auto.
            }
            {
              iFrame.
            }


              set grip := (ir rip).
            iDestruct "Hrip" as "[Hrip Hrippure]".
            iDestruct (exploit_register_regval _ _ grip _ _ with "[$]") as "%".

            
            
            
            iMod  (x64h_reg_update_1_dep_1 (<[grsp:=num(proj1_sig (VirtMemImpl.address_minus (exist _ maddr I)  w8_64_aligned))]> σ1.(reg))
                     (ir rip) (num iv) (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                      with "[Hx64hreg Hrip ]")
              as "(Hx64hreg & Hrip)".
            {
              auto.
            }
            {
              iFrame.
            }

            assert(Hnew:
                Some {|
                 machine_base.cpu := σ1.(machine_base.cpu);
                 reg := maptoreg (regset_add_rip_nat (regset_replace (regToregset σ1.(reg)) (ir rsp) (num (WordImpl.wminus maddr w8_64))) 3);
                 mem := PhysMemTomem (<[PhysMemWordImpl.pfn paddr:=<[PhysMemWordImpl.page_off paddr:=rv]> σd5]> σ1.(mem)) |}
                = exec_step (push (push_reg64 r )) σ1).

              unfold exec_step.
              unfold exec_state.
              unfold exec_instr.
              unfold pop_instr.
              unfold push_instr.
              unfold memory_stack_push.
              
              destruct (ireg_lookup_eq σ1.(reg) r rv);first by auto.
              destruct (creg_lookup_eq σ1.(reg) cr3 cr3val); first by done.
              destruct (ireg_lookup_eq σ1.(reg) rsp maddr);first by auto.
              
              simpl.
              unfold VirtMemImpl.address_minus.
              
              erewrite core_page_walk_replace.
              done.
              rewrite H3;done.
              rewrite H4;done.
              rewrite H5;done.
              rewrite H6;done.
              rewrite H7;done.
              rewrite H8;done.
              rewrite H9;done.
              rewrite H10;done.
              rewrite H11;done.
              rewrite H12;done.
              rewrite Hpaddr_eq;done.
              done.
              done.
              done.
              done.
      
            
            
              inv_mem_head_step_no_mapeq.
              
            rewrite <- Hnew in H14.
            inversion H14.

            destruct σ2 as [Hcpu2 [ Hreg2  Hmem2]].
            
            (*rewrite Hreg2.
            rewrite Hmem2.
             *)
            
             



              
            iModIntro. iSplit=> //.
            
            unfold x64h_interp.
            


            
             iSplitL "Hx64h Hx64hreg ".
            {

              iSplitL "Hx64h".
              {
                iFrame.
              }
              
              
              (************)
              (* (σ1 : machine_base.state) (mv : WordImpl.word 64) (r : ireg), <[ir r:=num mv]> σ1.(reg) = maptoreg (regset_replace (regToregset σ1.(reg)) (ir r) (num mv)) ) *)
              

              unfold regset_add_rip_nat.
              unfold regset_add_rip.
              unfold regset_set_rip.

              
              (* <[ir rip:=num nv]> (<[ir rp:=num (WordImpl.wminus (regset_get_num (regToregset σ) (ir rp)) w8_64)]> σ) =

              maptoreg    
                 (regset_replace (regset_replace (regToregset σ) (ir rp) (num (WordImpl.wminus (regset_get_num (regToregset σ) (ir rp)) w8_64))) (ir rn)
                 (num (WordImpl.wplus (regset_get_num (regset_replace (regToregset σ) (ir rp) (num (WordImpl.wminus (regset_get_num (regToregset σ) (ir rp)) w8_64))) (ir rn)) n))) ]
               *)
              rewrite   (regset_includes_2_n σ1.(reg)  rip  rsp iv (proj1_sig (VirtMemImpl.address_minus (exist _ maddr I)  w8_64_aligned))   3).
              iFrame.
              done.
              
            }
            
            iApply "Hpost".
            iNext.

            unfold P'.
            iFrame.
            unfold is_addrspace_extended.
            unfold L4_L1_ttable_pointstos.

            iSpecialize ("HlookupL4L1" with "[Hlm4 Hlm3 Hlm2 Hlm1 ]").
            {
              unfold L4_L1_ttable_pointstos.

              iExists entry, entry0, entry1, entry2.
                 
              iFrame.
              done.
            }

            iSplitR.
            done.
            iSplitR.
            done.
            iFrame.
            
            unfold addr_space_pickup.
            iFrame.
            iSplitR "HGasiauthsmap Hisaspaceextended ".
            2:{
              iExists γa.
              iSplitR.
              {
                
                done.
              }
              iFrame.
              (**)
            }
            unfold virtual_pointsto.
            iExists paddr ,γa.
              
            iFrame.
  
Qed.

End wpd_pushreg64.
  
