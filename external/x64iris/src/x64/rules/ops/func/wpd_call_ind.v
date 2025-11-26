(*
---------------------------------------------------------------------------------
| Title: wpd_call_ind.v                                                          |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |   
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
|  wpd_call_ind.v                                                                |
|                                                                                |
-------------------------------------------------------------------------------
 *)
From iris.algebra Require Import excl_auth .
From x64iris Require Import CC_ectx_lifting
  CC_ectxi_language CC_ectx_lifting weakestpre tactics wp_ctrlxfer.

From x64iris Require Import current_axioms 
                            notation
                            tactics
                            x64semantics
                            wp_state_interp
                            gen_addrspace gen_direct_paddrs vprop
                            gen_reg gen_mem gen_addrspace gen_global_addrspaces addrspace machine_defs machine_lemmas
                            reg_rules mem_rules
                            phys_mem_pointsto wp_seq  wp_hoare_d virtual_pointsto walk_pgtable.
From AMD64 Require Import Word Instructions.
Require Import Setoid.
Require Import Coq.Init.Logic.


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


Section phys_mem_pointsto_wo_reg.
  Context `{!heapG Σ}`{!addrspaceG Σ} .


  Print machine_base.state.
  Definition wtable_lookups_sep (σmem:Mem) (σreg:Reg)  (cr3val:word 64) (entry entry0 entry1 entry2 paddr :word 64)  maddr (v :word 64)  :=
     σreg !! (cr cr3) = Some (num cr3val) ∧
     ∃ (σd4 σd3 σd2 σd1 σd0 : gmap (word 12) ( word 64)),
             σmem !! (l4M52 maddr cr3val) = Some σd4 ∧
             σd4 !! (l4off maddr cr3val) = Some entry ∧
             σmem !! (l3M52 maddr entry) = Some σd3 ∧
             σd3 !! (l3off maddr entry) = Some entry0 ∧
             σmem !! (l2M52 maddr entry0) = Some σd2 ∧
             σd2 !! (l2off maddr entry0) =   Some entry1  ∧
             σmem !! (l1M52 maddr entry1) = Some σd1 ∧
             σd1 !! (l1off maddr entry1) = Some entry2  ∧
             σmem !! ( PhysMemWordImpl.pfn paddr)  = Some σd0 ∧
               σd0 !!( PhysMemWordImpl.page_off paddr)  = Some v ∧ ( pte_paddr_def entry2 maddr) =paddr .
  
  Lemma wexploit_table_traversal_addr maddr entry entry0 entry1 entry2 paddr cr3val  (v:word 64) (σmem:Mem) (σreg:Reg) :
  x64h_interp  σmem  σreg -∗
       ((cr cr3) ↦ᵣ (num cr3val)) cr3val -∗
       (wtraversal_mapsto maddr entry entry0 entry1 entry2 paddr v) cr3val   -∗

       ( x64h_interp  σmem  σreg ∗
        (⌜ wtable_lookups_sep σmem σreg  cr3val entry entry0 entry1 entry2 paddr maddr v⌝ )∗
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

  iDestruct (exploit_register_regval_non_drop σreg σmem (cr cr3) _ (num cr3val) with "[Hx64h_context Hcr3val ]") as "[% [Hx64h_context Hcr3val]]".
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



  
Section wpd_callind. 
  Context `{!heapG Σ} `{!addrspaceG Σ} `{!MaddrspaceG Σ} `{!gen_memG (word 64) (nat) (word 8) Σ}  `{!directmappingG  Σ}.

    Definition zerocheck (w: word 64)  : vProp Σ :=   (λ (cr3val:word 64),  ⌜(arith_flags.res_overflow_to_flags w true).(arith_flags.ZF) = true ⌝)%I.
 
   Definition P_gasi_id  γ m lsmap  paddrs (*qp*): vProp Σ :=
    Mstablemap_auth_v  γ m ∗
      is_addrspace_extended_id  m lsmap   paddrs (*qp*).
   

   Definition PHoldsAtReturn γ es  E Q (off ip:word 64) (qm q:Qp)   m lsmap  paddrs  maddr r  (*w *) : vProp Σ:=
     (
       ∃  (bytes:gmap nat (word 8)) v0,
        (PTrue -∗  wpd_def es  E
         (  Q ∗  (ir r)  ↦ᵣ (num off) ∗
        (ir rip) ↦ᵣ (num (wplus ip (WordImpl.from_nat 64 2)))∗
        (ir rsp)  ↦ᵣ (num maddr)     ∗
        virtual_pointsto  γ (WordImpl.wminus maddr w8_64) (wplus ip (WordImpl.from_nat 64 2) ) qm q ∗ 
        P_gasi_id γ m lsmap    paddrs (*(DfracOwn qp)*))) -∗
        
         PBytesAt γ (wplus ip (WordImpl.from_nat 64 2))   bytes ∗ ⌜ bytes !! 0 = Some v0⌝ ∗  PInstr (map_to_list bytes).*2 es
     )%I.

   Definition PHoldAtTarget γ esret  E  Q iv off  qm q   m lsmap  paddrs  maddr  r : vProp Σ :=
     
     ((*  (∃ es(bytes:gmap nat (word 8)) v0,*)
         (ir r)  ↦ᵣ (num off ) ∗
            (ir rip) ↦ᵣ (num off  ) ∗
            (ir rsp) ↦ᵣ (num (wminus maddr  w8_64)) ∗
            virtual_pointsto γ (WordImpl.wminus maddr w8_64)  (wplus iv (WordImpl.from_nat 64 2) ) qm q ∗
            P_gasi_id γ m lsmap    paddrs ∗
            PHoldsAtReturn γ esret  E  Q off iv  qm q  (*(γ:Maddrspace_names)*) m lsmap  paddrs  maddr r (*(DfracOwn qp)*) 
            (*  PBytesAt (*γ*) off   bytes ∗ ⌜ bytes !! 0 = Some v0⌝ ∗  PInstr (map_to_list bytes).*2 es*)
     )%I.
     
  Definition PHoldsAtTarget γ esret  E  (*Pn*) Q (*mv*)  (off:word 64) iv (qm q:Qp) (* (γ:Maddrspace_names)*) r m lsmap  paddrs  maddr  : vProp Σ:=
(∃ es (bytes:gmap nat (word 8)) v0,
  ( 
   
    ((PTrue -∗ wpd_def es  E  (PHoldAtTarget γ esret  E Q iv off  qm q (*γ*) m lsmap  paddrs  maddr r )))) ∗
      PBytesAt γ off   bytes ∗ ⌜ bytes !! 0 = Some v0⌝ ∗  PInstr (map_to_list bytes).*2 es). 


  (** * What is expected under a modality *)
  (** Q and the following rsp rip are what is expected after the return  to the saved address *)
  Definition P'callind γ  es E Q  maddr   m lsmap  paddrs  r  off  iv   qm q  : vProp Σ :=
    ((PTrue -∗ wpd_def es  E
              (PTrue -∗  wpd_def es  E
                  (  Q ∗  (ir r)  ↦ᵣ (num off) ∗
                       (ir rip) ↦ᵣ (num (wplus iv (WordImpl.from_nat 64 2)))∗
                       (ir rsp)  ↦ᵣ (num maddr)     ∗
                       virtual_pointsto γ  (WordImpl.wminus maddr w8_64)
                                              (wplus iv (WordImpl.from_nat 64 2) )  qm q ∗ 
                       P_gasi_id γ m lsmap    paddrs (*(DfracOwn qp)*))))
       )%I.


 (** * P'Callind without being under WPD modality *)
 (** Q and the following rsp rip are what is expected after the return  to the saved address *)
 Definition P'callindPost (*γ m lsmap paddrs*)  Q  maddr       r  off  iv   (*qm q*)  : vProp Σ :=
       (
         (  Q ∗  (ir r)  ↦ᵣ (num off) ∗
        (ir rip) ↦ᵣ (num (wplus iv (WordImpl.from_nat 64 2)))∗
        (ir rsp)  ↦ᵣ (num maddr)     
      (*  virtual_pointsto γ  (WordImpl.wminus maddr w8_64) (wplus iv (WordImpl.from_nat 64 2) )  qm q ∗ 
        P_gasi_id γ m lsmap   paddrs (*(DfracOwn qp)*) *) ))%I.
 
   Definition Pcallind γ es  E  Pn Q maddr mv  m lsmap  paddrs  r off iv   qm qp : vProp Σ :=     
     (
     (** *this cannot be -∗  *)
    (*   P'callind s es E Q  maddr   m lsmap paddrs  r  off  iv  qm qp ∗*)

         (Pn ∗
        (ir r)  ↦ᵣ (num off) ∗
         (ir rip)  ↦ᵣ (num iv) ∗
         (ir rsp) ↦ᵣ (num maddr) ∗
         
         (virtual_pointsto γ (WordImpl.wminus maddr w8_64) mv  qm qp) ∗    
         P_gasi_id γ  m lsmap    paddrs (*(DfracOwn qp)*) ∗ 
             PHoldsAtTarget γ es  E (*Pn*)  Q (* mv*)  off iv   qm qp  r m lsmap  paddrs maddr )
             
         
         
     )%I.

 Lemma wpd_call_ind γ  K (E:coPset) es    m lsmap  paddrs r   off (iv :word 64) (maddr  :word 64) (mv:word 64)   Pn Q   cr3val  qm qp :
  ( (wpd_def es  E (P'callindPost (*γ m lsmap paddrs*) Q maddr    r off iv  (*qm qp*)) )cr3val)
 -∗ (  wpd_def  (Seq (ICall r) (CtrlXfer es (Cont K)))  E (Pcallind γ es  E  Pn Q maddr mv m lsmap  paddrs r  off iv   qm qp  )) cr3val  .
 Proof.
   iIntros "Hpost".    
   iDestruct ("Hpost" with "[% //]") as "Hpost".
   unfold wpd_def.      
   iIntros (HT K') "Hpre".
      

   iDestruct "Hpre" as "     [Hcr3 [HPn [Hraddr [Hrip [Hrsp [Htablemapsto [ HGasiauthsmap HPcodeat]]]]]]]".
                             

   iApply wp_seq.
   {
     admit.
   }
   iApply wp_ctrlxfer.
   iApply (wp_lift_nonthrow_atomic_head_step_no_fork  K (CtrlXfer es (ICall r)) ); first by done.
   
    
   
   iIntros (σ1) "Hstate !>". iSplit .
   {
      unfold PHoldsAtTarget.
      unfold Pcallind.
      unfold PBytesAt.

      
      (*iSpecialize ("HPcodeat" with "HPn").*)
      (*iSpecialize ("HPcodeat" with "Hrsrc").
      iSpecialize ("HPcodeat" with "Hrip").
      iSpecialize ("HPcodeat" with "Hraddr").
      
      iSpecialize ("HPcodeat" with "Htablemapsto").
      *)
      
      (*iDestruct "HPcodeat" as "[HQ HPcodeat]".*)

      iDestruct "HPcodeat" as (es0 bytes v0) "HPcodeat".
      
              
      
      iDestruct "HPcodeat" as "[Himpl [HPnextassert [% HPInstr]]]".
      rename H into HBytesat.
(*      iDestruct "HQ" as " [Hrsrc [Hrip [Hraddr Htablemapsto ]]]".*)

      (*iSpecialize ("HPnextassert" with "HPTrue").*)
      unfold wpd_def.
      unfold P'callind.
      
      (*
iDestruct "HPInstr" as "[% HPInstr]".
      rename H into HBytes0.

      *)
      
      set Φv := λ k v, virtual_byte_pointsto_i  γ (WordImpl.wplus  off (sign_extend_to (natToWord 8 k) 64 le_8_64 le_1_8)) v %I.

      
      iDestruct (big_sepM_lookup_acc Φv bytes 0 v0  _ with "[HPnextassert]") as "[HPvirtualbytespointsto HPBytesatacc]".
      {
        unfold Φv.
        
        iFrame.
        
      }      
      unfold Φv.
      (*iDestruct "HPbytesat" as "[HPvirtualbytespointsto HPbyteisin]".*)
      unfold virtual_byte_pointsto_i.
      iDestruct "HPvirtualbytespointsto" as (w qm' q') "HPvirtbyte".
      
      
      
      iDestruct "HPvirtbyte" as "[HPbyteisthebyte HPvirtualbytespointsto]".

      
      iDestruct "HPvirtualbytespointsto" as "HPstablemapsto". (* "[HPstablemapsto HPvirtualbytespointsto]".*)

      
      iDestruct "HPstablemapsto" as (paddr γa) "[HMaspacepointsto Hstablemapsto]".
      


      iDestruct "HGasiauthsmap" as "[HMspacesauthmap HAspaceextenden]".
      unfold is_addrspace_extended.

      
      iDestruct "HAspaceextenden" as "[Haspacepickup HL4L1s]".

      unfold addr_space_pickup_id.

      unfold virtual_pointsto.
      iDestruct "Htablemapsto" as (ipaddr γiaddrv) "Htablemapsto".
      unfold Mstable_ptsto_v.
      
      iDestruct "Htablemapsto" as
        "[Hiaddrv_mstable_pointsto[ Hiaddrv_stable_pointsto Hipaddr_mapsto]]".
     
       
      
      iDestruct (Msmap_lookup_non_drop with "HMspacesauthmap") as "HH".

      
      (*iSpecialize ("HH" with "HMaspacepointsto").*)
      iSpecialize ("HH" with "Hiaddrv_mstable_pointsto").
      iDestruct "HH" as "[% [HMspacesauthmapip HMspacepointstoip]]".

      
      iDestruct (Msmap_lookup_non_drop _ _ cr3val _ _  with "HMspacesauthmapip") as "HH".
      
       iSpecialize ("HH" with "HMaspacepointsto" ).
      iDestruct "HH" as "[% [HMspacesauthmap HMspacepointsto]]".

      rename H into Hgammalookup'.
      rename H0 into Hgammalookup.
      
      iDestruct "Haspacepickup" as (γa') "[% [Nstableauth Haspaceextended]]".
      assert ( γiaddrv = γa ). 
      {
        rewrite Hgammalookup in Hgammalookup'.
        inversion Hgammalookup'.
        done.
      }
      rename H into Hgammaeq.
      assert ( γa = γa' ). 
      {
        rewrite Hgammalookup in Hgammaeq.
        inversion Hgammaeq.
        done.
      }
      replace γa' with γa.

      Print smap_lookup_non_drop_v.
      iDestruct (smap_lookup_non_drop_v  γa  lsmap (WordImpl.wplus off  (sign_extend_to (natToWord 8 0) 64 le_8_64 le_1_8))  paddr qm'  with "Nstableauth")  as "Hfracsmaplookup ".    
      iDestruct "Hstablemapsto" as "[Hstablemapsto Hpaddrmapsto]".

      
      iDestruct "Hraddr" as "[Hraddr Hraddrpure]".   
      iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
      iDestruct "Hrsp" as "[Hrsp Hrsppure]".   
      iDestruct (exploit_register_regval _ _ (ir rsp) _ _ with "[$]") as "%".

      
      iDestruct "Hrip" as "[Hrip Hrippure]".   
      iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
      
      iDestruct "Hcr3" as "[Hrcr3 Hrcr3pure]".   
      iDestruct (exploit_register_regval _ _ (cr cr3) _ _ with "[$]") as "%".
      
      rename H1 into Hrsplookup.
      rename H2 into Hrlookup.
      rename H3 into Hriplookup.
      rename H4 into Hcr3lookup.

      
      iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (ir rip) (num iv) (num (WordImpl.wplus  off  (sign_extend_to (natToWord 8 0) 64 le_8_64 le_1_8)) )
             with "[Hstate Hrip ]")
        as "(Hx64h & Hdst)".
      
            
      {
        auto.
        
      }
      {
        iFrame.        
      }
      

      iSpecialize ("Hfracsmaplookup" with "Hstablemapsto") .
        
      iDestruct "Hfracsmaplookup" as "[% [HGasiauthsmap Hstablemapsto]]".




      assert ( γiaddrv = γa ). 
      {
        rewrite Hgammalookup in Hgammalookup'.
        inversion Hgammalookup.
        done.
      }
      rename H0 into Hgammaipeq.
      replace γiaddrv with γa.
      
      iDestruct (smap_lookup_non_drop_v γa lsmap (proj1_sig (VirtMemImpl.address_minus (exist _ maddr I)  w8_64_aligned))   ipaddr qp with "[HGasiauthsmap]")  as "Hfracsmaplookup ".
      {
        iFrame.
      }
      
      iSpecialize ("Hfracsmaplookup" with "[Hiaddrv_stable_pointsto]") .
      {
        iFrame.
      }
      
      
      iDestruct "Hfracsmaplookup" as "[% [HGasiauthsmapip Hstablemapstoip]]".
      rename H0 into Hlsmapiplookup.
      
             
     (*
      iDestruct (big_sepM_lookup_acc_v lsmap  maddr paddr cr3val  with "HL4L1s") as "[HL4L1 HlookupL4L1]".
      {
        done.
      }
      *)

        set Φ := λ k v , (∃ entry entry0 entry1 entry2 : word 64, L4_L1_ttable_pointstos  k entry entry0 entry1 entry2 v ∗  ⌜pte_paddr_def entry2 k = v⌝ )%I.

      iDestruct (big_sepM_lookup_acc Φ lsmap  (WordImpl.wplus  off  (sign_extend_to (natToWord 8 0) 64 le_8_64 le_1_8)) paddr H1 with "[HL4L1s]") as "[HL4L1 HlookupL4L1]".
      {
        iFrame.
        
      }      
      unfold Φ.    
      (*iDestruct "Hstablemapsto" as "[Hstablemapsto HL4L1]".*)

      
      iDestruct "HL4L1" as (entry entry0 entry1 entry2) "[HL4L1 %]".

      rename H0 into Hpaddr_eq.

      
      iAssert (wtraversal_mapsto (WordImpl.wplus  off  (sign_extend_to (natToWord 8 0) 64 le_8_64 le_1_8)) entry entry0 entry1 entry2 paddr w cr3val )%I with "[HL4L1 Hpaddrmapsto]" as "Htablemapsto".
      {
        unfold wtable_mapsto.
        unfold L4_L1_ttable_pointstos.

        unfold pmapsto.
        iDestruct "HL4L1" as "[H4 [H3 [H2 H1]]]".
        unfold wtraversal_mapsto.
        rewrite Hpaddr_eq.
        iFrame.
        
      }

      set σreg := (<[ir rip:=num (WordImpl.wplus  off  (sign_extend_to (natToWord 8 0) 64 le_8_64 le_1_8))]> σ1.(reg)).
      iDestruct (wexploit_table_traversal_addr  (WordImpl.wplus  off  (sign_extend_to (natToWord 8 0) 64 le_8_64 le_1_8)) entry entry0 entry1 entry2 paddr cr3val  w  σ1.(mem) σreg with "[$]") as "Htablelookups".
      
      unfold wtable_mapsto.

      
      iSpecialize ("Htablelookups" with "[Hrcr3]").
      {
        iFrame.
        done.
      }

      iDestruct "Hdst" as "HPnext".
      
      iSpecialize ("Htablelookups" with "[Htablemapsto]");iFrame.
      


      
      iDestruct "Htablelookups" as "[Hph Htablelookups]".
      unfold wtable_lookups.
      iDestruct "Htablelookups" as "[Htablelookups Hpointers]".

      iDestruct "Hpointers" as "[Hcr3 Hpointers]".
      unfold wtable_lookups_sep.
      iDestruct "Htablelookups" as "[% Htablelookups]".

      iDestruct "Htablelookups" as (σd4 σd3 σd2 σd1 σd0) "[%  [% [%[% [% [% [% [% [% [% %]]]]]]]]]]".
      rename H13 into Hpaddr_eq'.
      unfold wtraversal_mapsto.

      iDestruct "Hpointers" as "[Hgetbit Hpointers]".
      
      iDestruct "Hgetbit" as "%".
      destruct H13 as (Hbit4 & Hbit3 & Hbit2 & Hbit1).
      iDestruct "Hpointers" as "[Hlm4 [Hlm3 [Hlm2 [Hlm1 [Hpaddrmapsto %]]]]]".
      iSpecialize( "HlookupL4L1"  with "[Hlm4 Hlm3 Hlm2 Hlm1]").
      {
        iExists entry, entry0, entry1, entry2.
        iSplitL.
        {
          unfold L4_L1_ttable_pointstos.
          iSplitR;first by done.
          iAssert (⌜ pte_paddr_def entry2(WordImpl.wplus  off  (sign_extend_to (natToWord 8 0) 64 le_8_64 le_1_8)) = paddr ⌝)%I as "Hpaddreq";first by done.
          iFrame .
          iPureIntro.
          done.
        }
        done.
      }
      
      (********************************************************************************************)
      
      (** *1. Collect stuff back for w *)
      
      iAssert((Mstablemap_auth_v  γ m ∗ is_addrspace_extended_id   m lsmap paddrs (*(DfracOwn qp)*)) cr3val)%I with "[HMspacesauthmap  HlookupL4L1 HGasiauthsmapip Haspaceextended]" as "HPGasi".
      {
        iFrame "HMspacesauthmap".
        unfold is_addrspace_extended_id.
        iFrame "HlookupL4L1".
        unfold addr_space_pickup.
        
        
        iExists γa.
        iFrame "HGasiauthsmapip".
        iSplitR.
        {
          done.
        }
        
        iFrame.
      }
      
      iAssert ((virtual_byte_pointsto_i  γ (WordImpl.wplus  off  (sign_extend_to (natToWord 8 0) 64 le_8_64 le_1_8)) v0 ) cr3val )%I with "[ Hpaddrmapsto HPbyteisthebyte HMspacepointsto Hstablemapsto]" as "HBbyt".
      {

        iFrame.
        iExists w.
        iExists qm'.
        unfold virtual_pointsto.
        iFrame.
        iExists q' ,paddr, γa.
        
        iFrame.
      }

      iSpecialize ("HPBytesatacc" with "HBbyt").
(*      iDestruct "HPBytesatacc" as "HPbytesat".*)

      
      (** *Collection ends *)

      (** *Now do the stuff fow w *)

      iDestruct "HPGasi" as "[HMspacesauthmap HAspaceextenden]".
      unfold is_addrspace_extended.

      iDestruct "HAspaceextenden" as "[Haspacepickup HL4L1s]".

      unfold addr_space_pickup.

       
      unfold Mstable_ptsto_v.
      unfold Mstablemap_auth_v.

      
      iDestruct (big_sepM_lookup_acc Φ lsmap  (proj1_sig (VirtMemImpl.address_minus (exist _ maddr I)  w8_64_aligned)) ipaddr _ with "[HL4L1s]") as "[HL4L1 HlookupL4L1]".
      {
        iFrame.
        
      }      
      unfold Φ.    
      iDestruct "HL4L1" as (ientry ientry0 ientry1 ientry2) "[HL4L1 %]".
      rename H13 into Hpaddr_eq''.
      rename H14 into Hpaddr_eqi.

      iAssert (wtraversal_mapsto  (proj1_sig (VirtMemImpl.address_minus (exist _ maddr I)  w8_64_aligned)) ientry ientry0 ientry1 ientry2 ipaddr _ cr3val )%I with "[HL4L1 Hipaddr_mapsto]" as "Htablemapsto".
      {
        unfold wtable_mapsto.
        unfold L4_L1_ttable_pointstos.
        unfold pmapsto.
        iDestruct "HL4L1" as "[H4 [H3 [H2 H1]]]".
        unfold wtraversal_mapsto.
        rewrite Hpaddr_eqi.
        iFrame.
        
      }

      iDestruct (wexploit_table_traversal_addr   (proj1_sig (VirtMemImpl.address_minus (exist _ maddr I)  w8_64_aligned))  ientry ientry0 ientry1 ientry2 ipaddr cr3val  _  σ1.(mem) σreg  with "[$]") as "Htablelookups".
      
      unfold wtable_mapsto.

      
      iSpecialize ("Htablelookups" with "Hcr3").


      
      iSpecialize ("Htablelookups" with "[Htablemapsto]");iFrame.
      
      (*clear entry. clear entry0. clear entry1.  *)
      iDestruct "Htablemapsto" as (*(entry entry0 entry1 )*) "Htablemapsto".      

      iDestruct "Htablelookups" as "[Hph Htablelookups]".
      unfold wtable_lookups.
      iDestruct "Htablelookups" as "[Htablelookups [Hcr3 Hpointers]]".

      unfold wtable_lookups_sep.
      iDestruct "Htablelookups" as  " [% %]".
      destruct H14 as (σd7 &σd8 &σd9 &σd10 &σd11 & Hilookups) .
      destruct Hilookups as [H71 [H72 [H81 [H82 [H91 [H92 [H101 [H102 [H111 [H112  Hpaddr_eqi']]]]]]]]]].

      iDestruct "Hpointers" as "[Hgetbit Hpointers]".
      iDestruct "Hgetbit" as "%".
      destruct H14 as (Hbit4i & Hbit3i & Hbit2i & Hbit1i).
      
      iSpecialize( "HlookupL4L1"  with "[Hpointers]").
      {
        iExists ientry, ientry0, ientry1, ientry2.
        iSplitL.
        {
          unfold L4_L1_ttable_pointstos.
          iSplitR;first by done.
          iAssert (⌜ pte_paddr_def ientry2 (proj1_sig (VirtMemImpl.address_minus (exist _ maddr I)  w8_64_aligned)) = ipaddr ⌝)%I as "Hpaddreqi".
          {
            iPureIntro.
            done.
          }
          
          iDestruct "Hpointers" as "[Hlm4 [Hlm3 [Hlm2 [Hlm1 Hphypage]]]]".
          iFrame .

          iPureIntro.
          done.
        }
        done.
      }
      
      iPureIntro. red.

      assert(
          Hnew:
          Some
            {|
              machine_base.cpu := σ1.(machine_base.cpu);
              reg := maptoreg (regset_replace (regset_replace σ1.(reg) (ir rsp) (num (WordImpl.wminus maddr w8_64))) (ir rip) (num off));
              mem := PhysMemTomem
             (<[PhysMemWordImpl.pfn ipaddr:=<[PhysMemWordImpl.page_off ipaddr:=iv
                                                ^+ WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~0]>
                                              σd11]> σ1.(mem)) |}
          =       exec_step (call (callind r )) σ1).
      unfold exec_step.
      unfold exec_state.
      unfold exec_instr.
      unfold call_instr.
      unfold memory_stack_push.

      unfold regset_get_num. unfold regToregset. unfold regset_get.
      rewrite Hriplookup.
      rewrite Hrlookup.
      rewrite Hcr3lookup.
      
      rewrite Hrsplookup.
      simpl.
      
      unfold VirtMemImpl.address_minus.
      simpl.
      
      erewrite core_page_walk_update;try eassumption.
      unfold bind at 3.
      
      unfold sret.
      unfold bind at 2.
      simpl.
      unfold regset_set_rip.

      rewrite (plus_abs0_eq off) in H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 Hpaddr_eq .
      erewrite core_page_walk_probe; try eassumption.
      
      done.


      exists CtrlXferMode.
      exists es.
      exists {|
           machine_base.cpu := σ1.(machine_base.cpu);
           reg := maptoreg (regset_replace (regset_replace σ1.(reg) (ir rsp) (num (WordImpl.wminus maddr w8_64))) (ir rip) (num off));
           mem := PhysMemTomem
                    (<[PhysMemWordImpl.pfn ipaddr:=<[PhysMemWordImpl.page_off ipaddr:=iv ^+ WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~0]>
                         σd11]> σ1.(mem)) |}.
      exists []. constructor. constructor. assumption.
    }
 
 Admitted.
 
End wpd_callind.
  
