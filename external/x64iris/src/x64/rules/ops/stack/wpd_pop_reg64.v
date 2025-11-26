(*
---------------------------------------------------------------------------------
| Title: wpd_pop_reg64.v                                                         |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |                                                                       
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| ASM-Signature: pop reg64                                                       |
| Desc: This file includes the proof rule for register value with the one in     |
| in the memory location shown by the stack pointer                              |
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


Section wpd_pop_reg64. 
  Context `{!heapG Σ}  `{!addrspaceG Σ} `{!MaddrspaceG Σ}  `{!directmappingG Σ}. 

  
   Definition P_gasi_id γ  m lsmap  paddrs (*qp*): vProp Σ :=
    Mstablemap_auth_v γ  m ∗
       is_addrspace_extended_id   m  lsmap  paddrs (*qp*).


    Definition P  γ maddr  m lsmap  paddrs r iv rv mv qm qp P_frame : vProp Σ :=
      (
       (ir rip) ↦ᵣ (num iv) ∗ 
       (ir r) ↦ᵣ (num rv) ∗     
       (ir rsp) ↦ᵣ (num maddr) ∗
       (virtual_pointsto γ maddr mv qm qp) ∗    
       P_gasi_id  γ m lsmap   paddrs (*(DfracOwn qp)*) ∗
       P_frame  
   )%I.


Print VirtMemImpl.address.
    Definition P' γ maddr  m lsmap  paddrs r iv  mv qm qp P_frame : vProp Σ :=
      (
        (ir rip) ↦ᵣ (num (WordImpl.wplus iv (WordImpl.from_nat 64 (S (pop_reg_to_length r))))) ∗
                 
       (ir r) ↦ᵣ (num mv) ∗     
       (ir rsp) ↦ᵣ (num (wplus maddr  w8_64)) ∗
       virtual_pointsto  γ maddr mv qm qp  ∗    
       P_gasi_id  γ m  lsmap  paddrs (*(DfracOwn qp)*) ∗
       P_frame  
   )%I.

 Lemma wpd_pop_reg64 γ (s:stuckness) (E:coPset) es    m lsmap  paddrs  r (iv rv:word 64) (maddr  :word 64) (mv:word 64)  (Pframe: vProp Σ)  cr3val qm qp :
  wpd_def es  s E  (P' γ  maddr  m lsmap  paddrs r iv mv qm qp Pframe ) cr3val  -∗ wpd_def (ISeq (ISingleton (pop (pop_reg64 r ))) es)  s E (P   γ maddr  m lsmap   paddrs r iv rv mv qm qp Pframe  ) cr3val  .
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
     
      unfold addr_space_pickup_id_changed.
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

      iDestruct "HGasiauthsmap" as "[HGasiauthsmap [Hdauth Hisaspaceextended]]".
      iDestruct (smap_lookup_non_drop_v γa lsmap maddr  paddr  qp with "HGasiauthsmap")  as "Hfracsmaplookup ".
      
      iSpecialize ("Hfracsmaplookup" with "Hfracsmap") .
       

      iDestruct "Hfracsmaplookup" as "[% [HGasiauthsmap Hstablemapsto]]".
     (*
      iDestruct (big_sepM_lookup_acc_v lsmap  maddr paddr cr3val  with "HL4L1s") as "[HL4L1 HlookupL4L1]".
      {
        done.
      }
      *)

        set Φ := λ k v , (∃ entry entry0 entry1 entry2 : word 64, L4_L1_ttable_pointstos  k entry entry0 entry1 entry2 v ∗  ⌜pte_paddr_def entry2 k = v⌝ )%I.

      iDestruct (big_sepM_lookup_acc Φ lsmap  maddr paddr H with "[HL4L1s]") as "[HL4L1 HlookupL4L1]".
      {
        iFrame.
        
      }      
      unfold Φ.    
      (*iDestruct "Hstablemapsto" as "[Hstablemapsto HL4L1]".*)
          
      iDestruct "HL4L1" as (entry entry0 entry1 entry2) "[HL4L1 %]".
      rename H0 into Hpaddr_eq.
      
      
      iAssert (wtraversal_mapsto maddr entry entry0 entry1 entry2 paddr  mv cr3val )%I with "[HL4L1 Hpaddrmapsto]" as "Htablemapsto".
      {
        unfold wtable_mapsto.
        unfold L4_L1_ttable_pointstos.

        unfold pmapsto.
        iDestruct "HL4L1" as "[H4 [H3 [H2 H1]]]".
        unfold wtraversal_mapsto.
        rewrite Hpaddr_eq.
        iFrame.
        
      }
      
      
      iDestruct (wexploit_table_traversal  (ir rsp)  maddr entry entry0 entry1 entry2 paddr cr3val  mv σ1  with "[$]") as "Htablelookups".
      

      
      unfold wtable_mapsto.
      iSpecialize ("Htablelookups" with "[Hcr3]").
      {
        iFrame.
      }

      iSpecialize ("Htablelookups" with "[Hraddr]");iFrame.


      (*clear entry. clear entry0. clear entry1.  *)
      iDestruct "Htablemapsto" as (*(entry entry0 entry1 )*) "Htablemapsto".      
      unfold wtraversal_mapsto.
      iSpecialize ("Htablelookups" with "Htablemapsto").

      iDestruct "Htablelookups" as "[Hph Htablelookups]".
      unfold wtable_lookups.
      iDestruct "Htablelookups" as "[Htablelookups Hpointers]".
    
      iDestruct "Htablelookups" as (σd4 σd3 σd2 σd1 σd0) "[% [% [%[% [% [% [% [% [% [% [% [% %]]]]]]]]]]]]".
      rename H10 into Hpaddr_eq'.
      iDestruct "Hpointers" as "[Hcr3 [Hraddr [Hgetbit Hpointers]]]".
      iDestruct "Hgetbit" as "%".
      destruct H10 as (Hbit4 & Hbit3 & Hbit2 & Hbit1).
      Print Ltac head_reducible.
    iPureIntro. red.
    (*head_reducible.*)

    assert (Hnew: Some {|
    machine_base.cpu := σ1.(machine_base.cpu);
    reg := <[ir rip:=num
                       (WordImpl.wplus (regset_get_num (<[ir r:=num mv]> (<[ir rsp:=num (WordImpl.wplus maddr w8_64)]> (regToregset σ1.(reg)))) (ir rip))
                          (WordImpl.from_nat 64 (S (pop_reg_to_length r))))]> (<[ir r:=num mv]> (<[ir rsp:=num (WordImpl.wplus maddr w8_64)]> (regToregset σ1.(reg))));
    mem := PhysMemTomem (memToPhysMem σ1.(mem)) |} = exec_step (pop (pop_reg64 r )) σ1). {
      unfold exec_step.
      unfold exec_state.
      unfold exec_instr.
      unfold pop_instr.
      unfold memory_stack_pop.
       destruct (ireg_lookup_eq σ1.(reg) rsp maddr); first by done.
       destruct (creg_lookup_eq σ1.(reg) cr3 cr3val); first by done.
       erewrite core_page_walk.
       unfold sret.

       unfold bind at 3.
       unfold bind at 2.
       unfold bind at 1.
       unfold bind at 1.
       unfold regset_add_rip_nat. unfold regset_add_rip. unfold regset_set_rip. unfold regset_replace.
       unfold maptoreg.
       done.
       rewrite H0;done.
       rewrite H1;done.
       rewrite H2;done.
       rewrite H3;done.
       rewrite H4;done.
       rewrite H5;done.
       rewrite H6;done.
       rewrite H7;done.
       rewrite <- H8;done.
       rewrite H9;done.
       rewrite Hpaddr_eq;done.
       done.
       done.
       done.
       done.
    }
    exists []. exists ISkip. exists {|
           machine_base.cpu := σ1.(machine_base.cpu);
           reg := <[ir rip:=num
                              (WordImpl.wplus (regset_get_num (<[ir r:=num mv]> (<[ir rsp:=num (WordImpl.wplus maddr w8_64)]> (regToregset σ1.(reg)))) (ir rip))
                                 (WordImpl.from_nat 64 (S (pop_reg_to_length r))))]> (<[ir r:=num mv]> (<[ir rsp:=num (WordImpl.wplus maddr w8_64)]> (regToregset σ1.(reg))));
           mem := PhysMemTomem (memToPhysMem σ1.(mem)) |}. exists []. constructor. assumption.
    }
    
  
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
  
  

  set grcr3 := (cr cr3).
  iDestruct "Hcr3" as "[Hcr3 Hcr3pure]".
  iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".


  iDestruct "Hrip" as "[Hrip Hrippure]".
  iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".

  rename H1 into Hriplookup.
  
  unfold P_gasi_id.
      unfold virtual_pointsto.

      iDestruct "HGasiauthsmap" as "[HMspacesauthmap [HGasiauthsmap HL4L1s]]".

      unfold addr_space_pickup.
      iDestruct "HGasiauthsmap" as (γa ) "[% HGasiauthsmap]".
      rename H1 into H2.
      rename H2 into Hgammalookup.
      
      iDestruct "Htablemapsto" as (paddr γa') "[Hpteaspaces[Hfracsmap Hpaddrmapsto]]".

      unfold Mstable_ptsto_v.
      unfold Mstablemap_auth_v.
      iDestruct (Msmap_lookup_non_drop with "HMspacesauthmap") as "HH".
      iSpecialize ("HH" with "Hpteaspaces").
      iDestruct "HH" as "[% [HMspacesauthmap HMspacepointsto]]".

      rename H1 into H2.
      rename H2 into Hgammalookup'.
      
      assert ( γa = γa' ). 
      {
        rewrite Hgammalookup in Hgammalookup'.
        inversion Hgammalookup'.
        done.
      }

      replace γa' with γa.
      rename H1 into H2.
      rename H2 into Hgammaeq.


      iDestruct "HGasiauthsmap" as "[HGasiauthsmap Hisaspaceextended]".
       iDestruct (smap_lookup_non_drop_v γa lsmap maddr  paddr qp with "HGasiauthsmap")  as "Hfracsmaplookup ".

      
       iSpecialize ("Hfracsmaplookup" with "Hfracsmap") .
       

      iDestruct "Hfracsmaplookup" as "[% [HGasiauthsmap Hstablemapsto]]".

      set Φ := λ k v , (∃ entry entry0 entry1 entry2 : word 64, L4_L1_ttable_pointstos  k entry entry0 entry1 entry2 v ∗  ⌜pte_paddr_def entry2 k = v⌝)%I.
      rename H1 into H2.

      iDestruct (big_sepM_lookup_acc Φ lsmap  maddr paddr H2  with "[HL4L1s]") as "[HL4L1 HlookupL4L1]".
      {
        iFrame.
      }      
      unfold Φ.    
      
      (*iDestruct "Hstablemapsto" as "[Hstablemapsto HL4L1]".*)
      rename H2 into H3.
      iDestruct "HL4L1" as (entry entry0 entry1 entry2) "[HL4L1 %]".
      rename H3 into Hpaddr_eq.
      
          
      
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
  (*inv_mem_head_step_no_mapeq.
  
  unfold exec_step in H2.
  unfold exec_state in H2.
  unfold exec_instr in H2.
  unfold pop_instr in H2.
  unfold memory_stack_pop in H2.
  
  unfold mov_instr in H2.
  unfold move_arith in H2.
  unfold arith_instr in H2.
  unfold reg_mem in H2.
  unfold memory_get_by_mode in H2.
  unfold memory_get in H2.
  unfold VirtMemImpl.load in H2.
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
  unfold addressing_mode_effective in H2.*)

  iDestruct "HL4L1" as "[% [H4 [H3 [H2 [H1 %]]]]]".

  rename H3 into Hpaddr_eq'.
  iAssert (wtraversal_mapsto  maddr entry entry0 entry1 entry2 (pte_paddr_def entry2 maddr) mv cr3val )%I with "[H4 H3 H2 H1 Hpaddrmapsto]" as "Htablemapsto".
  {
    unfold wtable_mapsto.
    unfold L4_L1_ttable_pointstos.
    
    unfold pmapsto.
    
    rewrite Hpaddr_eq'.
    iFrame.
    iPureIntro.
    done.
  }
  
  
  iDestruct (wexploit_table_traversal grsp  maddr entry entry0 entry1 entry2 (pte_paddr_def entry2 maddr) cr3val  mv σ1  with "[$]") as "Htablelookups".
 

  unfold wtable_mapsto.
  iSpecialize ("Htablelookups" with "[Hcr3]").
  {
    unfold reg_mapsto_def_v.
    iFrame.
    done.
  }
  
  iSpecialize ("Htablelookups" with "[Hraddr]");iFrame.
  {
    done.
  }
  


      
  (*clear entry. clear entry0. clear entry1.  *)
  iDestruct "Htablemapsto" as (*(entry entry0 entry1 )*) "Htablemapsto".      
  unfold wtraversal_mapsto.
  iSpecialize ("Htablelookups" with "Htablemapsto").
  
  iDestruct "Htablelookups" as "[Hph Htablelookups]".
  unfold wtable_lookups.
  iDestruct "Htablelookups" as "[Htablelookups Hpointers]".
  
  iDestruct "Htablelookups" as (σd4 σd3 σd2 σd1 σd0) "[% [% [%[% [% [% [% [% [% [% [% [% %] ]]]]]]]]]]]".
  rename H13 into Hpaddr_refl.
  
  iDestruct "Hpointers" as "[Hcr3 [Hraddr [% Hpointers]]]".
  destruct H13 as (Hbit4 &Hbit3 &Hbit2 &Hbit1).  

            
                 iMod  (x64h_store_reg_dep σ1.(reg) (mem σ1)  grsp (num maddr) (num (WordImpl.wplus (regset_get_num (regToregset σ1.(reg)) (ir rsp)) w8_64))
                      with "[Hph Hraddr ]")
              as "(Hx64h & Hdstrsp)".
            {
              auto.
            }
            {
              iFrame.
              unfold reg_mapsto_def_v.
              iDestruct "Hraddr" as "[Hraddr Hcr3pure]".
              iFrame.
            }

            set grsrc := (ir r).
            Check exploit_register_regval.
            iDestruct "Hrsrc" as "[Hrsrc Hrsrcpure]".
            
            iDestruct (exploit_register_regval (<[grsp:=num (WordImpl.wplus (regset_get_num (regToregset σ1.(reg)) (ir rsp)) w8_64)]> σ1.(reg)) σ1.(mem) grsrc _ _ with "[$]") as "%".
            
            iMod  (x64h_store_reg_dep (maptoreg (regset_replace (regToregset σ1.(reg)) (ir rsp) (num (WordImpl.wplus (regset_get_num (regToregset σ1.(reg)) (ir rsp)) w8_64))))
                     (mem σ1)  grsrc (num rv)
                     (num mv)
                    with "[Hx64h Hrsrc ]")
              as "(Hx64h & Hdst)".
            {

              (*
                 ∀ (σ1 : machine_base.state) (rsrc rdst : ireg) (n : nat),
         <[ir rdst:=num (regset_get_num (regToregset σ1.(reg)) (ir rsrc))]> σ1.(reg) =
         maptoreg
           (regset_add_rip_nat
              (regset_replace (regToregset σ1.(reg)) (ir rdst) (num (wsecond 64 (regset_get_num (regToregset σ1.(reg)) (ir rdst)) (regset_get_num (regToregset σ1.(reg)) (ir rsrc))))) n)

               *)
              subst grsp.
              rewrite <- (regset_includes_general σ1.(reg) (WordImpl.wplus (regset_get_num (regToregset σ1.(reg)) (ir rsp)) w8_64) (ir rsp) ).
              auto.
            }
            {
              rewrite <- (regset_includes_general σ1.(reg) (WordImpl.wplus (regset_get_num (regToregset σ1.(reg)) (ir rsp)) w8_64) (ir rsp) ).
              iFrame.
              
            }

            iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
            rename H14 into Hriplookupupdated.

            iMod  (x64h_store_reg_dep
                     (<[grsrc:=num mv]> (maptoreg (regset_replace (regToregset σ1.(reg)) (ir rsp) (num (WordImpl.wplus (regset_get_num (regToregset σ1.(reg)) (ir rsp)) w8_64)))))
                     
                     (mem σ1)  (ir rip) (num iv)
                    (num (WordImpl.wplus iv (WordImpl.from_nat 64 (S (pop_reg_to_length r)))))
                    with "[Hx64h Hrip ]")
              as "(Hx64h & Hripdst)".
            {

              (*
                 ∀ (σ1 : machine_base.state) (rsrc rdst : ireg) (n : nat),
         <[ir rdst:=num (regset_get_num (regToregset σ1.(reg)) (ir rsrc))]> σ1.(reg) =
         maptoreg
           (regset_add_rip_nat
              (regset_replace (regToregset σ1.(reg)) (ir rdst) (num (wsecond 64 (regset_get_num (regToregset σ1.(reg)) (ir rdst)) (regset_get_num (regToregset σ1.(reg)) (ir rsrc))))) n)

               *)
              auto.

            }
            {
              iFrame.
              
            }

            assert(Hnew:
                    Some {|
                        machine_base.cpu := σ1.(machine_base.cpu);
                        reg := <[ir rip:=num
                                           (WordImpl.wplus (regset_get_num (<[ir r:=num mv]> (<[ir rsp:=num (WordImpl.wplus maddr w8_64)]> (regToregset σ1.(reg)))) (ir rip))
                                              (WordImpl.from_nat 64 (S (pop_reg_to_length r))))]> (<[ir r:=num mv]> (<[ir rsp:=num (WordImpl.wplus maddr w8_64)]> (regToregset σ1.(reg))));
                        mem := PhysMemTomem (memToPhysMem σ1.(mem)) |} = exec_step (pop (pop_reg64 r )) σ1).
      unfold exec_step.
      unfold exec_state.
      unfold exec_instr.
      unfold pop_instr.
      unfold memory_stack_pop.
       destruct (ireg_lookup_eq σ1.(reg) rsp maddr); first by done.
       destruct (creg_lookup_eq σ1.(reg) cr3 cr3val); first by done.
       erewrite core_page_walk.
       unfold sret.

       unfold bind at 3.
       unfold bind at 2.
       unfold bind at 1.
       unfold bind at 1.
       unfold regset_add_rip_nat. unfold regset_add_rip. unfold regset_set_rip. unfold regset_replace.
       unfold maptoreg.
       done.
       rewrite H3;done.
       rewrite H4;done.
       rewrite H5;done.
       rewrite H6;done.
       rewrite H7;done.
       rewrite H8;done.
       rewrite H9;done.
       rewrite H10;done.
       rewrite <- H11;done.
       rewrite H12;done.
       rewrite Hpaddr_eq';done.
       done.
       done.
       done.
       done.
                                                                              
       inv_mem_head_step_no_mapeq.
       rewrite <- Hnew in H14.
       
       (** *inversion on r   *)
       
            rewrite <- (regset_includes_general σ1.(reg) (WordImpl.wplus (regset_get_num (regToregset σ1.(reg)) (ir rsp)) w8_64) (ir rsp) ).
            iModIntro. iSplit=> //.

            unfold x64h_interp.
            iDestruct "Hx64h" as "[Hx64mem Hx64reg]".
            destruct (ireg_lookup_eq σ1.(reg) rsp maddr);first by auto.

         (*   iEval (rewrite   (regset_includes_3_n_ir σ1.(reg) (S (pop_reg_to_length r)) rip r rsp
                                                          iv
                                                          mv
                                                          (WordImpl.wplus maddr w8_64)
                                                          )) in "Hx64reg".*)



        (*        rewrite Hstate2.
           rewrite (pmemTomem σ1). 
         *)
             iSplitL "Hx64mem Hx64reg ".
            {
              iSplitR "Hx64reg".
              {
                destruct r;
                inversion H14;
                simpl;
                iFrame.
              }


              unfold maptoreg in Hriplookupupdated.
              subst grsrc.
              unfold regset_get_num in H14.
              unfold regset_get in H14.
              unfold regToregset in H14.
              
              rewrite  Hriplookupupdated in H14.
              destruct r;
                inversion H14;
                simpl;
                iFrame.
            }
  iApply "Hpost".
  
  iNext.

  
  
  rewrite /wtraversal_mapsto.


  
  unfold wtraversal_mapsto_o.

  
  iDestruct "Hpointers" as "[Hlm4ptr [Hlm3ptr [Hlm2ptr [Hlm1ptr Hphypageptr]]]]".
  unfold P'.
  
  iFrame.
  iSplitR.
  {
    iPureIntro.
    inversion 1.
  }


  
   iSpecialize( "HlookupL4L1" with "[Hlm4ptr Hlm3ptr Hlm2ptr Hlm1ptr]").
  {

    
    
    unfold L4_L1_ttable_pointstos.
    iExists entry, entry0, entry1, entry2.
              iFrame.
              iPureIntro.
              
              done.
            }
            
            unfold virtual_pointsto.
  

  
            iFrame.
            unfold addr_space_pickup.
            unfold reg_mapsto_def_v.
            subst grsp.
            
            iSplitR.
            {
              iPureIntro.
              done.
            } 
            iSplitR.
            {
              iPureIntro.
              done.
            }
            iSplitL "Hstablemapsto Hphypageptr HMspacepointsto ".
            {
              
              iExists paddr.
              
              iExists γa.
                iDestruct "Hphypageptr" as "[Hphypageptr %]". 
                iFrame.
                rewrite H1.
                iFrame.
            }
            iExists γa.
            iFrame.
            done.            
Qed.

End wpd_pop_reg64.
  
