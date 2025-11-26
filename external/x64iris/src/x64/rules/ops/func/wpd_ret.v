(*
---------------------------------------------------------------------------------
| Title: wpd_ret.v                                                               |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |   
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |                                                                |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
|  wpd_ret.v  _                                                                  |
|                                                                                |
-------------------------------------------------------------------------------
 *)
From iris.algebra Require Import excl_auth .
From x64iris Require Import current_axioms 
                            notation
                            tactics
                            x64semantics
                            wp_state_interp
                            gen_addrspace gen_direct_paddrs vprop
                            gen_reg gen_mem gen_addrspace gen_global_addrspaces addrspace machine_defs machine_lemmas
                            reg_rules mem_rules
                            phys_mem_pointsto wp_seq  wp_hoare_d virtual_pointsto.
From AMD64 Require Import Word Instructions.
Require Import Setoid.
Require Import Coq.Init.Logic.



Section wpd_ret. 
  Context `{!heapG Σ}  `{!addrspaceG Σ} `{!MaddrspaceG Σ}
    `{!gen_memG (word 64) (nat) (word 8) Σ}  `{!directmappingG Σ}.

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

  Definition P_gasi_id  γ m lsmap  paddrs (*qp *) : vProp Σ :=
       Mstablemap_auth_v γ m ∗   
       is_addrspace_extended_id  m lsmap  paddrs (*qp*)  .

  
  Definition Pirp ip (*flagslist*)  : vProp Σ :=  (ir rip) ↦ᵣ (num ip) (*∗ (fl rflags)  ↦ᵣ (flg flagslist) ∗  ⌜(flags_set_contains flagslist ZF)⌝*).

  
Definition PBytesAt (γaspace:Maddrspace_names)  (l: word 64) (bytes:gmap nat (word 8)) : vProp Σ :=
    [∗ map]  off ↦ v ∈ bytes, virtual_byte_pointsto_i γaspace (WordImpl.wplus l (sign_extend_to (natToWord 8 off) 64 le_8_64 le_1_8))  v  .


  Definition PCodeAt  γ s E (Pnext:vProp Σ)  (ip:word 64)  (q:Qp)  (*(γ:Maddrspace_names) *) m lsmap  paddrs : vProp Σ:=
     ∃ es (bytes:gmap nat (word 8)) v0, ⌜ bytes !! 0 = Some v0⌝ ∗ ( PTrue -∗  wpd_def es s E  (Pnext ∗  (ir rip) ↦ᵣ (num ip ) ∗ P_gasi_id γ m lsmap  paddrs (*(DfracOwn q) *)))  ∗ PBytesAt γ ip   bytes ∗
                                    PInstr (map_to_list bytes).*2 es .
   

  Definition P  γ(*s E*) Pn  iv maddr  m lsmap  paddrs  mv qm qp P_frame : vProp Σ :=
    (
      Pn ∗ 
      (ir rip)  ↦ᵣ (num iv) ∗ 
       (ir rsp) ↦ᵣ (num maddr) ∗
       (virtual_pointsto γ maddr mv qm qp) ∗
       (** *we do not need to prove the post-condition again and again *)
       (∃ es (bytes:gmap nat (word 8)) v0,  ⌜ bytes !! 0 = Some v0⌝ ∗ PBytesAt γ mv bytes ∗  PInstr (map_to_list bytes).*2 es) ∗
       P_gasi_id  γ m lsmap  paddrs (*(DfracOwn qp) *)∗
       P_frame  
   )%I.


  Print VirtMemImpl.address.
  
    Definition P'  γ Pn  maddr  m lsmap   paddrs  mv qm qp P_frame : vProp Σ :=
      (
        Pn ∗ 
        (ir rip)  ↦ᵣ (num mv) ∗

        (ir rsp) ↦ᵣ (num (WordImpl.wplus maddr w8_64)) ∗
                     
       virtual_pointsto γ maddr mv qm qp  ∗    
       P_gasi_id γ m  lsmap  paddrs (* (DfracOwn qp)*)  ∗
       P_frame  
   )%I.

 Lemma wpd_ret γ (s:stuckness) (E:coPset) es  Pn  m lsmap  paddrs  (iv maddr  :word 64) (mv:word 64)  (Pframe: vProp Σ)  cr3val qm qp :
  wpd_def es  s E  (P' γ (*es s E *) Pn maddr  m lsmap   paddrs mv qm qp Pframe ) cr3val  -∗ wpd_def (ISeq (ISingleton ret ) es)  s E (P γ  Pn iv  maddr  m lsmap   paddrs  mv qm qp Pframe  ) cr3val  .
 Proof.
  iIntros "Hpost".

    iDestruct ("Hpost" with "[% //]") as "Hpost".
    
    

    iIntros (HT) "Hpre".
    
    iDestruct "Hpre" as "[Hcr3 [HPn [Hrip   [Hraddr [Htablemapsto  [HPcodeat [HGasiauthsmap Hpframe]]]]]]]".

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
      
      
      iDestruct (smap_lookup_non_drop_v γa lsmap maddr  paddr qp with "HGasiauthsmap")  as "Hfracsmaplookup ".
      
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

       (** *put the stuff back  *)
      iAssert( (L4_L1_ttable_pointstos  maddr entry entry0 entry1 entry2 paddr ∗  ⌜paddr = pte_paddr_def entry2 maddr ⌝) cr3val)%I with "[Hpointers]" as "[HL4L1 Hpaddrmapsto]".
      {
        iDestruct "Hpointers" as "[Hpointers0 [Hpointers1 [Hpointers2 [Hpointers3 [Hpointers4 Hpteaddr]]]]]".
        unfold L4_L1_ttable_pointstos.
        iSplitR "Hpteaddr".
        2:{
          unfold pte_paddr_def.
          iFrame.
        }
        iFrame.
        iPureIntro.
        done.
      }
      iSpecialize ("HlookupL4L1" with "[HL4L1 Hpaddrmapsto]").
      {
        iExists  entry, entry0, entry1, entry2.
        iFrame.
        done.
      }

      iAssert( (Mstablemap_auth_v  γ m ∗ is_addrspace_extended γ m lsmap)cr3val )%I with "[HGasiauthsmap HMspacesauthmap HlookupL4L1]" as "HGasiauthsmap".
      {
        unfold is_addrspace_extended.
        unfold addr_space_pickup.
        iFrame.
        iExists γa.
        iFrame.
        done.
      }

      iDestruct "HGasiauthsmap" as "[HMspacesauthmap [HGasiauthsmap HL4L1s]]".

      
      unfold addr_space_pickup.


      
      iDestruct "HGasiauthsmap" as (γar) "[% HGasiauthsmap]".
      
      rename H10 into rHgammalookup.

      unfold PCodeAt.
      unfold PBytesAt.

      
      iDestruct "HPcodeat" as (es0 bytes v0) "[%  [HPbytesat HPInstr]]".
      rename H10 into HBytes0.
      
      
      set Φv := λ k v, virtual_byte_pointsto_i γ (WordImpl.wplus mv (sign_extend_to (natToWord 8 k) 64 le_8_64 le_1_8)) v
                          %I.

      
      iDestruct (big_sepM_lookup_acc Φv bytes 0 v0  _ with "[HPbytesat]") as "[HPvirtualbytespointsto HPBytesatacc]".
      {
        unfold Φv.
        
        iFrame.
        
      }      
      unfold Φv.
      (*iDestruct "HPbytesat" as "[HPvirtualbytespointsto HPbyteisin]".*)
      iDestruct "HPvirtualbytespointsto" as (w) "HPvirtbyte".
      
      
      
      unfold virtual_pointsto.
      
      iDestruct "HPvirtbyte" as (qm' q') "[HPbyteisthebyte HPvirtualbytespointsto]".
      
(*      iDestruct "HPvirtualbytespointsto" as "[HPstablemapsto HPvirtualbytespointsto]".*)

      
      iDestruct "HPvirtualbytespointsto" as (ipaddr iγa) "[HMaspacepointstov Hstablemapstov]".
      


      unfold is_addrspace_extended.

      unfold addr_space_pickup.

     
      
       
      unfold Mstable_ptsto_v.
      unfold Mstablemap_auth_v.
      
      iDestruct (Msmap_lookup_non_drop with "HMspacesauthmap") as "HH".
      

       iSpecialize ("HH" with "HMaspacepointstov" ).
      iDestruct "HH" as "[% [HMspacesauthmapv HMspacepointstov]]".

      rename H10 into iHgammalookup'.

      (*
      iDestruct "Haspacepickup" as (γa') "[% Nstableauth]".
      rename H into Hgammaeq.
      assert ( γa = γa' ). 
      {
        rewrite Hgammalookup' in Hgammaeq.
        inversion Hgammaeq.
        done.
      }
      replace γa' with γa.
*)
  

   
      
      Unshelve.
      2:{
        done.
      }
      


      rename H into Hlsmappaddrlookup.
      
      
             
     (*
      iDestruct (big_sepM_lookup_acc_v lsmap  maddr paddr cr3val  with "HL4L1s") as "[HL4L1 HlookupL4L1]".
      {
        done.
      }
      *)


      
      assert ( iγa = γa ). 
      {
        rewrite Hgammalookup in iHgammalookup'.
        inversion iHgammalookup'.
        done.
      }

      replace iγa with γa.
      rename H into iHgammaeq.

            assert ( γar = γa ). 
      {
        rewrite Hgammalookup in rHgammalookup.
        inversion rHgammalookup.
        done.
      }

      replace γar with γa.


       iDestruct (smap_lookup_non_drop_v γa lsmap mv  ipaddr qm' with "HGasiauthsmap")  as "Hfracsmaplookup ".

       iDestruct "Hstablemapstov" as "[Hpteaspacesv Hpaddrmapstov]".
       
      iSpecialize ("Hfracsmaplookup" with "[Hpteaspacesv]") .
      {
        iEval (rewrite (plus_abs0_eq mv)) in "Hpteaspacesv".
        iFrame.

      }
      
      iDestruct "Hfracsmaplookup" as "[% [HGasiauthsmapv Hstablemapstov]]".
      rename H10 into Hlsmapipaddrlookup.
      
      iDestruct (big_sepM_lookup_acc Φ lsmap  mv ipaddr Hlsmapipaddrlookup with "[HL4L1s]") as "[HL4L1 HlookupL4L1]".
      {
        iFrame.
        
      }      
      unfold Φ.    
      (*iDestruct "Hstablemapsto" as "[Hstablemapsto HL4L1]".*)
          
      iDestruct "HL4L1" as (entry3 entry4 entry5 entry6) "[HL4L1 %]".
      rename H10 into Hipaddr_eq.
      
      iAssert (wtraversal_mapsto mv entry3 entry4 entry5 entry6  ipaddr  w cr3val )%I with "[HL4L1 Hpaddrmapstov]" as "Htablemapstov".
      {
        unfold wtable_mapsto.
        unfold L4_L1_ttable_pointstos.

        unfold pmapsto.
        iDestruct "HL4L1" as "[H4 [H3 [H2 H1]]]".
        unfold wtraversal_mapsto.
        iFrame.
        rewrite Hipaddr_eq.
        iFrame.
        
      }
      

         iDestruct "Hrip" as "[Hrsrc Hrsrcpure]".   
      iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
      
      iDestruct "Hraddr" as "[Hraddr Hraddrpure]".   
      iDestruct (exploit_register_regval _ _ (ir rsp) _ _ with "[$]") as "%".
      
      iDestruct "Hcr3" as "[Hrcr3 Hrcr3pure]".   
      iDestruct (exploit_register_regval _ _ (cr cr3) _ _ with "[$]") as "%".
      
      rename H10 into Hriplookup.
      rename H11 into Hraddrlookup.
      rename H12 into Hcr3lookup.

      unfold x64h_interp.
      iDestruct "Hph" as "[Hmem Hreg]".
      iMod  (x64h_reg_update_1_dep_1 σ1.(reg)  (ir rsp) (num maddr) (num (WordImpl.wplus (regset_get_num (regToregset σ1.(reg)) (ir rsp)) w8_64))
              with "[Hreg Hraddr ]")
        as "(Hx64h & Hdstrsp)".
      {
        auto.
      }
      {
        iFrame.
      }

      set σreg := (<[ir rsp:=num (WordImpl.wplus (regset_get_num (regToregset σ1.(reg)) (ir rsp)) w8_64)]> σ1.(reg)).

            iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
      
      iDestruct (exploit_register_regval _ _ (ir rsp) _ _ with "[$]") as "%".

      (**)

      rename H10 into Hirplookupu.
      rename H11 into Hrsplookupu.
      
      

      
        iMod (x64h_reg_update_1_dep_1  σreg  (ir rip) (num iv) (num mv )
             with "[Hx64h Hrsrc ]")
        as "(Hx64h & Hdst)".
      
            
      {
        auto.
        
      }
      {
        iFrame.        
      }

      iDestruct (exploit_register_regval _ _ (ir rsp) _ _ with "[$]") as "%".
      

      iDestruct (exploit_register_regval _ _ (cr cr3) _ _ with "[$]") as "%".

      
      iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".

      rename H10 into Hrsplookupupdated.
        rename H11  into Hcr3lookupupdated.
        rename H12 into Hriplookupupdated.
      
      iDestruct (wexploit_table_traversal_sep  (ir rip) mv entry3 entry4 entry5 entry6 ipaddr  cr3val w  (<[ir rip:=num mv]> σreg) σ1.(mem)  with "[$]") as "Htablelookups".

      unfold wtraversal_mapsto.

    
      
      unfold wtable_mapsto.
      iSpecialize ("Htablelookups" with "[Hrcr3]");first by iFrame.

      iSpecialize ("Htablelookups" with "[Hdst]");first by iFrame.


      (*clear entry. clear entry0. clear entry1.  *)
      iDestruct "Htablemapsto" as (*(entry entry0 entry1 )*) "Htablemapsto".      
      unfold wtraversal_mapsto.
      iSpecialize ("Htablelookups" with "Htablemapstov").

      iDestruct "Htablelookups" as "[Hph Htablelookups]".
      unfold wtable_lookups.
      iDestruct "Htablelookups" as "[Htablelookups Hpointers]".
    
      iDestruct "Htablelookups" as (vσd4 vσd3 vσd2 vσd1 vσd0) "[% [% [%[% [% [% [% [% [% [% [% [% %]]]]]]]]]]]]".
      rename H20 into vHpaddr_eq'.
      iDestruct "Hpointers" as "[Hcr3v [Hrip [Hgetbitv Hpointersv]]]".
      iDestruct "Hgetbitv" as "%".
      destruct H20 as (vHbit4 & vHbit3 & vHbit2 & vHbit1).
      

      Print Ltac head_reducible.
      iPureIntro. red.
      
    (*head_reducible.*)

    assert (Hnew:
          Some
           {|
    machine_base.cpu := σ1.(machine_base.cpu);
    reg := maptoreg
             (regset_set_rip (regset_replace σ1.(reg) (ir rsp) (num (WordImpl.wplus maddr w8_64))) mv);
    mem := PhysMemTomem (memToPhysMem σ1.(mem)) |} = exec_step (ret) σ1). 
      unfold exec_step.
      unfold exec_state.
      unfold exec_instr.
      unfold pop_instr.
      unfold ret_instr.
      unfold memory_stack_pop.
      unfold regset_get_num. unfold regToregset. unfold regset_get.
      
      rewrite Hraddrlookup.
      rewrite Hcr3lookup.
      unfold VirtMemImpl.address_plus.
      simpl.
      

      erewrite core_page_walk. simpl.
      erewrite core_page_walk_probe.
      
      unfold sret.
      
      simpl.
      done.
      rewrite H10; done.

      rewrite H11; done.
      rewrite H12; done.

      rewrite H13; done.

      rewrite H14; done.
      rewrite H15; done.
      
      rewrite H16; done.
      
      rewrite H17; done.
      rewrite <- H18; done.
      rewrite H19; done.
      rewrite vHpaddr_eq';done.
      try eassumption.
      try eassumption.
      try eassumption.
      try eassumption.

      rewrite H0;done.
      rewrite H1;done.
      rewrite H2;done.
      rewrite H3;done.
      rewrite H4;done.
      rewrite H5;done.
      rewrite H6;done.
      rewrite H7;done.
      rewrite <- H8; done.
      rewrite H9. done.
        
      try eassumption.
      try eassumption.
      try eassumption.
      try eassumption.
      try eassumption.
      try eassumption.
      try eassumption.

   exists []. exists ISkip. exists {|
           machine_base.cpu := σ1.(machine_base.cpu);
           reg := maptoreg
                    (regset_set_rip
                       (regset_replace σ1.(reg) (ir rsp) (num (WordImpl.wplus maddr w8_64))) mv);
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


  unfold virtual_pointsto.

      iDestruct "HGasiauthsmap" as "[HMspacesauthmap [HGasiauthsmap HL4L1s]]".

      unfold addr_space_pickup.
      iDestruct "HGasiauthsmap" as (γa) "[% HGasiauthsmap]".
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

       iDestruct (smap_lookup_non_drop_v γa lsmap maddr paddr qp with "HGasiauthsmap")  as "Hfracsmaplookup ".

      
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
      
          
      iDestruct "HL4L1" as "[% [H4 [H3 [H2 [H1 %]]]]]".
  
      destruct H2 as [Hgetbit4 [Hgetbit3[ Hgetbit2 Hgetbit1]]].
      rename H3 into Hpaddr_eq'.
      iAssert (wtraversal_mapsto  maddr entry entry0 entry1 entry2 (pte_paddr_def entry2 maddr) mv cr3val )%I with "[H4 H3 H2 H1 Hpaddrmapsto]" as "Htablemapsto".
      {
        unfold wtable_mapsto.
        unfold L4_L1_ttable_pointstos.
        
        unfold pmapsto.
        
        unfold wtraversal_mapsto.
        iFrame.
        iSplitR.
        {
          done.
    }
    iFrame.
        rewrite Hpaddr_eq'.
        iFrame.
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
      

      iDestruct "Htablemapsto" as (*(entry entry0 entry1 )*) "Htablemapsto".      
      unfold wtraversal_mapsto.
      iSpecialize ("Htablelookups" with "Htablemapsto").
  
      iDestruct "Htablelookups" as "[Hph Htablelookups]".
      unfold wtable_lookups.
      iDestruct "Htablelookups" as "[Htablelookups Hpointers]".
      
      iDestruct "Htablelookups" as (σd4 σd3 σd2 σd1 σd0) "[% [% [%[% [% [% [% [% [% [% [% [% %] ]]]]]]]]]]]".
      rename H12 into H14.
      rename H14 into Hpaddr_refl.
      
      iDestruct "Hpointers" as "[Hcr3 [Hraddr [% Hpointers]]]".
      rename H12 into H14.
      destruct H14 as (Hbit4 &Hbit3 &Hbit2 &Hbit1).  
      iDestruct "Hpointers" as "[Hpointers0 [Hpointers1 [Hpointers2 [Hpointers3 [Hpointers4 Hpteaddr]]]]]".
      
      iAssert( (L4_L1_ttable_pointstos  maddr entry entry0 entry1 entry2  (pte_paddr_def entry2 maddr) ) cr3val)%I with "[Hpointers0 Hpointers1 Hpointers2 Hpointers3]" as "[% HL4L1 ]".
      {
        unfold L4_L1_ttable_pointstos.
        iFrame.
        iPureIntro.
        done.
      }
      iSpecialize ("HlookupL4L1" with "[HL4L1 ]").
      {
        iExists  entry, entry0, entry1, entry2.
        iFrame.

        unfold L4_L1_ttable_pointstos.
        iSplitL "HL4L1".
        {
          iSplitR.
          {
            done.
          }
          
          iFrame.
          iDestruct "HL4L1" as "[H4 [H3 [H2 [H1  %]]]]".
          rename H13 into Hpeq.
          iFrame.
          rewrite H1.
          done.
      }
      rewrite H1.
        done.
      }
      
      iAssert( (Mstablemap_auth_v γ m ∗ is_addrspace_extended_id   m lsmap  paddrs (*(DfracOwn qp) *) )cr3val )%I with "[HGasiauthsmap HMspacesauthmap HlookupL4L1 Hisaspaceextended]" as "HGasiauthsmap".
      {
        unfold is_addrspace_extended.
        unfold addr_space_pickup.
        iFrame.
        iExists γa .
        iFrame.
        done.
      }

      
      iDestruct "HGasiauthsmap" as "[HMspacesauthmap [HGasiauthsmap HL4L1s]]".

      
      unfold addr_space_pickup.


      
      iDestruct "HGasiauthsmap" as (γar) "[% HGasiauthsmap]".
      
      rename H10 into rHgammalookup.

      unfold PCodeAt.
      unfold PBytesAt.

      
      iDestruct "HPcodeat" as (es0 bytes v0) "[%  [HPbytesat HPInstr]]".
      rename H10 into HBytes0.
      
      
      set Φv := λ k v, virtual_byte_pointsto_i  γ (WordImpl.wplus mv (sign_extend_to (natToWord 8 k) 64 le_8_64 le_1_8)) v
                          %I.

      
      iDestruct (big_sepM_lookup_acc Φv bytes 0 v0  _ with "[HPbytesat]") as "[HPvirtualbytespointsto HPBytesatacc]".
      {
        unfold Φv.
        
        iFrame.
        
      }      
      unfold Φv.
      (*iDestruct "HPbytesat" as "[HPvirtualbytespointsto HPbyteisin]".*)
      iDestruct "HPvirtualbytespointsto" as (w) "HPvirtbyte".
      
      
      
      unfold virtual_pointsto.
      
      iDestruct "HPvirtbyte" as (qm' q') "[HPbyteisthebyte HPvirtualbytespointsto]".
      
      iDestruct "HPvirtualbytespointsto" as (ipaddr iγa) "[HMaspacepointstov Hstablemapstov]".
      


      unfold is_addrspace_extended.

      unfold addr_space_pickup.

     
      
       
      unfold Mstable_ptsto_v.
      unfold Mstablemap_auth_v.
      
      iDestruct (Msmap_lookup_non_drop with "HMspacesauthmap") as "HH".
      

       iSpecialize ("HH" with "HMaspacepointstov" ).
      iDestruct "HH" as "[% [HMspacesauthmapv HMspacepointstov]]".

      rename H10 into iHgammalookup'.

      (*
      iDestruct "Haspacepickup" as (γa') "[% Nstableauth]".
      rename H into Hgammaeq.
      assert ( γa = γa' ). 
      {
        rewrite Hgammalookup' in Hgammaeq.
        inversion Hgammaeq.
        done.
      }
      replace γa' with γa.
*)
  

   
      
      Unshelve.
      2:{
        done.
      }
      


      rename H into Hlsmappaddrlookup.
      
      
             
     (*
      iDestruct (big_sepM_lookup_acc_v lsmap  maddr paddr cr3val  with "HL4L1s") as "[HL4L1 HlookupL4L1]".
      {
        done.
      }
      *)


      
      assert ( iγa = γa' ). 
      {
        rewrite Hgammalookup in iHgammalookup'.
        inversion iHgammalookup'.
        rewrite <- Hgammaeq.
        done.
      }

      replace iγa with γa'.
      rename H into iHgammaeq.

      iDestruct "HGasiauthsmap" as "[HGasiauthsmap [Hdmapping Hisaspaceextended]]".
            
      assert ( γar = γa' ). 
      {
        rewrite iHgammalookup' in H13.
        inversion H13.
        inversion iHgammaeq in H10.
        done.
      }
      replace γar with γa'.

       iDestruct (smap_lookup_non_drop_v γa' lsmap mv  ipaddr  qm' with "HGasiauthsmap")  as "Hfracsmaplookup ".

       iDestruct "Hstablemapstov" as "[Hpteaspacesv Hpaddrmapstov]".
       
      iSpecialize ("Hfracsmaplookup" with "[Hpteaspacesv]") .
      {
        iEval (rewrite (plus_abs0_eq mv)) in "Hpteaspacesv".
        iFrame.

      }
      
      iDestruct "Hfracsmaplookup" as "[% [HGasiauthsmapv Hstablemapstov]]".
      rename H10 into Hlsmapipaddrlookup.
      
      iDestruct (big_sepM_lookup_acc Φ lsmap  mv ipaddr Hlsmapipaddrlookup with "[HL4L1s]") as "[HL4L1 HlookupL4L1]".
      {
        iFrame.
        
      }      
      unfold Φ.    
      (*iDestruct "Hstablemapsto" as "[Hstablemapsto HL4L1]".*)
          
      iDestruct "HL4L1" as (entry3 entry4 entry5 entry6) "[HL4L1 %]".
      rename H10 into Hipaddr_eq.
      
      iAssert (wtraversal_mapsto mv entry3 entry4 entry5 entry6  ipaddr  w cr3val )%I with "[HL4L1 Hpaddrmapstov]" as "Htablemapstov".
      {
        unfold wtable_mapsto.
        unfold L4_L1_ttable_pointstos.

        unfold pmapsto.
        iDestruct "HL4L1" as "[H4 [H3 [H2 H1]]]".
        unfold wtraversal_mapsto.
        iFrame.
        rewrite Hipaddr_eq.
        iFrame.
        
      }
      

         iDestruct "Hrip" as "[Hrsrc Hrsrcpure]".   
      iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".

      subst grsp.
          iDestruct "Hraddr" as "[Hraddr' Hraddrpure']".   
          iDestruct (exploit_register_regval _ _ (ir rsp) _ _ with "[$]") as "%".
          iDestruct "Hraddr'" as "Hraddr".

            
      
      iDestruct "Hcr3" as "[Hrcr3 Hrcr3pure]".   
      iDestruct (exploit_register_regval _ _ (cr cr3) _ _ with "[$]") as "%".
      
      rename H10 into Hriplookup.
      rename H11 into Hraddrlookup.
      rename H12 into Hcr3lookup.


      unfold x64h_interp.
      iDestruct "Hph" as "[Hmem Hreg]".
      
       iMod  (x64h_reg_update_1_dep_1 σ1.(reg)  (ir rsp) (num maddr) (num (WordImpl.wplus (regset_get_num (regToregset σ1.(reg)) (ir rsp)) w8_64))
              with "[Hreg Hraddr ]")
        as "(Hx64h & Hdstrsp)".
      {
        auto.
      }
      {
        iFrame.
      }

      set σreg := (<[ir rsp:=num (WordImpl.wplus (regset_get_num (regToregset σ1.(reg)) (ir rsp)) w8_64)]> σ1.(reg)).

      iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
      iDestruct (exploit_register_regval _ _ (ir rsp) _ _ with "[$]") as "%".

      rename H10 into Hriplookupupdated.
      rename H11 into Hrsplookupdated.
      
        iMod (x64h_reg_update_1_dep_1 σreg  (ir rip) (num iv) (num mv )
             with "[Hx64h Hrsrc ]")
        as "(Hx64h & Hdst)".
      
            
      {
        auto.
        
      }
      {
        iFrame.        
      }

      iDestruct (exploit_register_regval _ _ (ir rsp) _ _ with "[$]") as "%".
      

      iDestruct (exploit_register_regval _ _ (cr cr3) _ _ with "[$]") as "%".

      
      iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
      

      rename H10 into Hrsplookupdated'.
      rename H11 into Hcr3lookupupdate'.
      rename H12 into Hriplookupupdated'.
      
      iDestruct (wexploit_table_traversal_sep  (ir rip) mv entry3 entry4 entry5 entry6 ipaddr  cr3val w (<[ir rip:=num mv]> σreg) σ1.(mem)  with "[$]") as "Htablelookups".

      
      unfold wtraversal_mapsto.

    
      
      unfold wtable_mapsto.
      iSpecialize ("Htablelookups" with "[Hrcr3]");first by iFrame.

      iSpecialize ("Htablelookups" with "[Hdst]");first by iFrame.


      (*clear entry. clear entry0. clear entry1.  *)
      iDestruct "Htablemapsto" as (*(entry entry0 entry1 )*) "Htablemapsto".      
      unfold wtraversal_mapsto.
      iSpecialize ("Htablelookups" with "Htablemapstov").

      iDestruct "Htablelookups" as "[Hph Htablelookups]".
      unfold wtable_lookups.
      iDestruct "Htablelookups" as "[Htablelookups Hpointers]".
    
      iDestruct "Htablelookups" as (vσd4 vσd3 vσd2 vσd1 vσd0) "[% [% [%[% [% [% [% [% [% [% [% [% %]]]]]]]]]]]]".
      rename H23 into vHpaddr_eq'.
      iDestruct "Hpointers" as "[Hcr3v [Hrip [Hgetbitv Hpointersv]]]".
      iDestruct "Hgetbitv" as "%".
      destruct H23 as (vHbit4 & vHbit3 & vHbit2 & vHbit1).

      assert (Hnew:
               Some
                 {|
                   machine_base.cpu := σ1.(machine_base.cpu);
                   reg := maptoreg
                            (regset_set_rip (regset_replace σ1.(reg) (ir rsp) (num (WordImpl.wplus maddr w8_64))) mv);
                   mem := PhysMemTomem (memToPhysMem σ1.(mem)) |} = exec_step (ret) σ1).
      
      
      unfold exec_step.
      unfold exec_instr.
      unfold exec_instr.
      unfold pop_instr.
      unfold ret_instr.
      unfold memory_stack_pop.
      unfold regset_get_num. unfold regToregset. unfold regset_get.
      rewrite H14.
      rewrite H15.
      unfold VirtMemImpl.address_plus.
      simpl.
      

      erewrite core_page_walk. simpl.
      erewrite core_page_walk_probe.
      
      unfold sret.
      
      simpl.
      done.
      
      rewrite H10; done.

      rewrite H11; done.
      rewrite H12; done.

      rewrite H16; done.

      rewrite H17; done.
      rewrite H18; done.
      
      rewrite H19; done.
      
      rewrite H20; done.
      rewrite <- H21; done.
      rewrite H22; done.
      rewrite vHpaddr_eq';done.
      try eassumption.
      try eassumption.
      try eassumption.
      try eassumption.

      rewrite H2;done.
      rewrite H3;done.
      rewrite H4;done.
      rewrite H5;done.
      rewrite H6;done.
      rewrite H7;done.
      rewrite H8;done.
      rewrite H9;done.
      rewrite <- rHgammalookup; done.
      rewrite Hraddrlookup. done.
        
      try eassumption.
      try eassumption.
      try eassumption.
      try eassumption.
      try eassumption.
 


      
            
      destruct (creg_lookup_eq  σ1.(reg) cr3 cr3val);first by done.
      
            
      set regstate :=
              maptoreg
                  (regset_replace (regset_replace (regToregset σ1.(reg)) (ir rsp) (num (WordImpl.wplus (regset_get_num (regToregset σ1.(reg)) (ir rsp)) w8_64))) (ir rip)
                     (num mv)).
            (*****************)
         


            destruct (ireg_lookup_eq σ1.(reg) rsp maddr);first by auto.
            unfold σreg.
            unfold regstate.

            inv_mem_head_step_no_mapeq.
            iModIntro. iSplit=> //.

              unfold x64h_interp.
            rewrite <- Hnew in H23.

            destruct σ2 as [reg2 [mem2 state2]].
            inversion H23.
            rename H32 into Hmem2.
            rename H31 into Hreg2.
            iSplitL "Hph".
            {

              iDestruct "Hph" as "[Hphm Hphr]".
              iFrame "Hphm".
               simpl.
              unfold gen_reg_interp_ctx.
              unfold gen_reg_interp.
              rewrite Hreg2.
              unfold maptoreg.
                unfold regset_add_rip_nat.
              unfold regset_add_rip.
              unfold regset_set_rip.
              unfold regset_get_num.
              unfold regset_get.
              unfold σreg.
              simpl.
              rewrite (regset_includes_general σ1.(reg) (WordImpl.wplus maddr w8_64) (ir rsp)).
              unfold maptoreg.
              rewrite (regset_includes_general (regset_replace (regToregset σ1.(reg)) (ir rsp) (num (WordImpl.wplus maddr w8_64)))  mv (ir rip)).
              iFrame.
            }
            
            
  
            iApply "Hpost".
            
            iNext.

  
  
  rewrite /wtraversal_mapsto.


  
  unfold wtraversal_mapsto_o.
  
  iDestruct "Hpointersv" as "[Hlm4ptr [Hlm3ptr [Hlm2ptr [Hlm1ptr Hphypageptr]]]]".
  unfold P'.
  
  iFrame.
  iSplitR.
  {
    iPureIntro.
    done.
  }


  
  iSpecialize( "HlookupL4L1" with "[Hlm4ptr Hlm3ptr Hlm2ptr Hlm1ptr]").
  {
    iExists entry3, entry4, entry5, entry6.
    iFrame.
    done.
  }

  unfold virtual_pointsto.
  unfold is_addrspace_extended.
  iFrame "HlookupL4L1".

  
  iSplitL "HMspacepointsto Hstablemapsto  Hpointers4 ".
  {
    
  iExists paddr, γa.
  iFrame.
  rewrite Hpaddr_eq'.
  iFrame.
  }

  iExists γa'.

  
    
  iSplitR.
  {
    iPureIntro.
    
    done.
  }   
  
  iFrame "HGasiauthsmapv".
  iFrame "Hisaspaceextended".
  iFrame "Hdmapping".
  
Qed.

End wpd_ret.
  
