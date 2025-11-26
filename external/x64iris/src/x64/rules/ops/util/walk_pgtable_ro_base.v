(*
---------------------------------------------------------------------------------
| Title: wpd_pgtable_ro_base.v                                                   |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |                                                                       
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| Desc: This file includes a lemma for updating a register value from            |
| the memory location with physical address                                      |
| Addressing is base                                                             |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
|                                                                                |
-------------------------------------------------------------------------------
 *)

From iris.algebra Require Import excl_auth .
From x64iris Require Import current_axioms machine_defs machine_lemmas notation x64semantics wp_state_interp  gen_reg gen_mem reg_rules mem_rules wp_hoare_d  phys_mem_pointsto wp_seq   pointwise vprop.
From AMD64 Require Import Word Instructions.
Require Import Setoid.
Require Import Coq.Init.Logic.
From x64iris Require Import walk_pgtable_base.

Section  wpd_page_table_walk_ro_base.
  Context `{!heapG Σ}  .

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
  
   
  Definition P raddr r (iv rv:word 64) (maddr  entry entry0 entry1 entry2 paddr : word 64) (mv:word 64)   (Pf:vProp Σ)   : vProp Σ := 
    (ir rip)  ↦ᵣ (num iv) ∗

    (ir r) ↦ᵣ (num rv) ∗
    (ir raddr) ↦ᵣ (num maddr) ∗
    wtraversal_mapsto maddr entry entry0 entry1 entry2 paddr mv  ∗
    Pf.

  
  Definition P' raddr   r (iv rv:word 64) (maddr  entry entry0 entry1 entry2 paddr : word 64) (mv:word 64)   (Pf:vProp Σ)  : vProp Σ := 
    (((⌜raddr ≠ rax ∧ raddr ≠ rbx ∧ raddr ≠ rcx ∧ raddr ≠ rdx ∧  raddr ≠ rdi ∧ raddr ≠ rsi ∧ raddr ≠ r8 ∧ raddr ≠ r9 ∧ raddr ≠ r10 ∧ raddr ≠ r11 ∧ raddr ≠ r14 ∧ raddr ≠ r15 ∧raddr ≠ rip⌝) ∗
          (ir rip)  ↦ᵣ (num (WordImpl.wplus iv (WordImpl.from_nat 64 4)))) ∨
         ( (⌜raddr ≠ rsp ∧ raddr ≠ r12 ∧ raddr ≠ rbp ∧ raddr ≠ r13⌝) ∗  (ir rip)  ↦ᵣ (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))))∗
    (ir r) ↦ᵣ (num mv) ∗
      (ir raddr) ↦ᵣ (num maddr) ∗
      wtraversal_mapsto maddr entry entry0 entry1 entry2 paddr mv ∗ Pf.

 Lemma  wpd_walk_pgtable_ro_base  (s:stuckness) (E:coPset) es raddr entry entry0 entry1 entry2 paddr   r (iv rv:word 64) (maddr:word 64) (mv:word 64)  cr3val  Pf:
  wpd_def es  s E  (P' raddr  r iv rv maddr entry entry0 entry1 entry2 paddr  mv Pf  )  cr3val  -∗ wpd_def (ISeq (ISingleton (mov (mov_reg64_mem64 r (addressing_base  raddr)))) es)  s E (P  raddr r iv rv maddr entry entry0 entry1 entry2 paddr mv Pf   ) cr3val  .
  Proof.

    

    iIntros "Hpost".    
    
    iDestruct ("Hpost" with "[% //]") as "Hpost".
    
    iIntros (HT) "Hpre".
    iDestruct "Hpre" as  "[Hcr3 [Hrip [Hrsrc  [Hraddr [Htablemapsto HPframe]]]]]".  

    iApply wp_seq.
    
    iApply wp_lift_atomic_head_step_no_fork; first done.
    iIntros (σ1 ns κ κs n) "Hstate". iModIntro. iSplit.
    {
      intro_state_interp.
      (*head reducible*)
      
      unfold wtable_mapsto.
      iDestruct (wexploit_table_traversal (ir raddr)  maddr entry entry0 entry1 entry2 paddr cr3val  mv σ1  with "[$]") as "Htablelookups".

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
    
      iDestruct "Htablelookups" as (σd4 σd3 σd2 σd1 σd0) "[% [% [%[% [% [% [% [% [% [% [% [% % ]]]]]]]]]]]]".
      rename H9 into Hpaddr_eq.
      iDestruct "Hpointers" as "[Hcr3 [Hraddr [% Hpointers]]]".
      destruct H9 as (Hbit4 &Hbit3 &Hbit2 &Hbit1).
      (* Need to keep around info about register r *)
      iDestruct "Hrsrc" as "[Hrsrc Hrsrcpure]".   
      iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%Hr".
      iPureIntro. red.
      (*head_reducible.*)

      assert (Some {|
                  machine_base.cpu := σ1.(machine_base.cpu);
                  reg := <[ir rip:=num
                                     (WordImpl.wplus (regset_get_num (<[ir r:=num mv]> σ1.(reg)) (ir rip))
                                                     (WordImpl.from_nat 64
                                                                        (mov_ops_to_length (mov_reg64_mem64 r (addressing_base raddr)))))]>
                           (<[ir r:=num mv]> σ1.(reg));
                  mem := PhysMemTomem σ1.(mem) |} =
                exec_step (mov (mov_reg64_mem64 r (addressing_base raddr))) σ1). {
     {
      unfold exec_step.
      unfold exec_instr.
      unfold mov_instr.
      unfold move_arith.
      unfold arith_instr.
      unfold reg_mem .

      (* simplify cr3 register lookup sooner *)
      unfold regset_get_num. unfold regToregset. unfold regset_get. rewrite σd3.


      unfold memory_get_by_mode.
      unfold addressing_mode_effective.
      unfold regset_get_num. unfold regset_get.
      rewrite σd4.
      (* Simplify core walk *)
      erewrite core_page_walk; try eassumption.
      
      (* Get the register; old version of proof skipped this due to axiom usage *)
      rewrite Hr.

      unfold sret. 
      assert (Hnon_overflowing_wsecond : forall x y, non_overflowing wsecond 64 x y = (y, false)). {
         clear. intros. reflexivity.
      }
      unfold bind at 4.
      rewrite Hnon_overflowing_wsecond.
      

      unfold proj1_sig.
      unfold bind at 3.
      unfold bind at 2.
      unfold bind.
      unfold exec_state.
      unfold maptoreg. unfold regset_add_rip_nat. unfold regset_add_rip. unfold regset_set_rip.
      unfold regset_replace.
      reflexivity.
     }
      }
      exists []. exists ISkip.
      eexists. exists []. constructor. eassumption.
    
    }

  iNext.
   unfold wtable_mapsto. 
  unfold wtraversal_mapsto.
  
  simpl language.expr in *.
  simpl language.observation in *.
  simpl language.to_val in *.
  simpl language.prim_step.
  simpl ectx_language.state in *.
  simpl ectx_language.expr.
  simpl ectx_language.head_step.
    
  iIntros ( i2 σ2 fk Hstep ).
  inv_prim_step.
  simpl ectx_language.head_step. 
  destruct_state_interp.
  
  set grsrc := (ir r).
  iDestruct "Hrsrc" as "[Hrsrc Hrsrcpure]".   
  iDestruct (exploit_register_regval _ _ grsrc _ _ with "[$]") as "%".
  set graddr := (ir raddr).
    iDestruct "Hraddr" as "[Hraddr Hraddrpure]".

  iDestruct (exploit_register_regval _ _ graddr _ _ with "[$]") as "%".
  set grcr3 := (cr cr3).
    iDestruct "Hcr3" as "[Hcr3 Hcr3pure]".

    iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".

   iDestruct "Hrip" as "[Hrip Hrippure]". 
  iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
  rename H2 into Hriplookup.
  
  
 

      
      iDestruct (wexploit_table_traversal  (ir raddr)  maddr entry entry0 entry1 entry2 paddr cr3val  mv σ1  with "[$]") as "Htablelookups".
      

      
      unfold wtable_mapsto.
      iSpecialize ("Htablelookups" with "[Hcr3 Hcr3pure]").
      {
        iFrame.
      }

      iSpecialize ("Htablelookups" with "[Hraddr Hraddrpure]");iFrame.


      (*clear entry. clear entry0. clear entry1.  *)
      iDestruct "Htablemapsto" as (*(entry entry0 entry1 )*) "Htablemapsto".      
      unfold wtraversal_mapsto.
      iSpecialize ("Htablelookups" with "Htablemapsto").

      iDestruct "Htablelookups" as "[Hph Htablelookups]".
      unfold wtable_lookups.
      iDestruct "Htablelookups" as "[Htablelookups Hpointers]".
    
      iDestruct "Htablelookups" as (σd4 σd3 σd2 σd1 σd0) "[% [% [%[% [% [% [% [% [% [% [% [% %] ]]]]]]]]]]]".

      rename H12 into Hpaddr_eq.
      iDestruct "Hpointers" as "[Hcr3 [Hraddr [% Hpointers]]]".
  destruct H12 as (Hbit4 &Hbit3 &Hbit2 &Hbit1).  

    (* TODO: refactor to lemma rather than copy-paste-tweaking *)
    assert (Hnew : Some {|
                machine_base.cpu := σ1.(machine_base.cpu);
                reg := <[ir rip:=num
                                   (WordImpl.wplus (regset_get_num (<[ir r:=num mv]> σ1.(reg)) (ir rip))
                                                   (WordImpl.from_nat 64
                                                                      (mov_ops_to_length (mov_reg64_mem64 r (addressing_base raddr)))))]>
                         (<[ir r:=num mv]> σ1.(reg));
                mem := PhysMemTomem σ1.(mem) |} =
              exec_step (mov (mov_reg64_mem64 r (addressing_base raddr))) σ1). {
      {
        unfold exec_step.
        unfold exec_instr.
        unfold mov_instr.
        unfold move_arith.
        unfold arith_instr.
        unfold reg_mem .
        (* simplify cr3 register lookup sooner *)
        unfold regset_get_num. unfold regToregset. unfold regset_get. rewrite σd3.


        unfold memory_get_by_mode.
        unfold addressing_mode_effective.
        unfold regset_get_num. unfold regset_get.
        rewrite σd4.
        (* simplify core walk *)
        erewrite core_page_walk; try eassumption.


        unfold sret. 
        assert (Hnon_overflowing_wsecond : forall x y, non_overflowing wsecond 64 x y = (y, false)). {
          clear. intros. reflexivity.
        }
        unfold bind at 4.
        rewrite Hnon_overflowing_wsecond.
        
        
        unfold proj1_sig.
        unfold bind at 3.
        unfold bind at 2.
        unfold bind.
        unfold exec_state.
        unfold maptoreg. unfold regset_add_rip_nat. unfold regset_add_rip. unfold regset_set_rip.
        unfold regset_replace.
        reflexivity.
      }
    }

    iDestruct "Hpointers" as "[Hlm4 [Hlm3 [Hlm2 [Hlm1 [Hpaddr  %]]]]]".
    
    (*** * you should take a step when every update is done *)
    
    (*iMod  (x64h_store_reg_dep (reg σ1) (mem σ1)  σd6 (PhysMemWordImpl.pfn paddr) (PhysMemWordImpl.page_off paddr) _ rv *)
    iMod (x64h_store_reg_dep (reg σ1) (mem σ1) (ir r) (num rv) (num mv) H
            with "[Hph Hrsrc ]")
      as "(Hx64h & Hdst)".
    
    {
      iFrame.
    }

    iDestruct (exploit_register_regval _ _ grsrc _ _ with "[$]") as "%Hgrsrclookupupdated".
    iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%Hriplookupupdated".

    iDestruct "Hx64h" as "[Hx64hmem Hx64hreg ]".
    

    set ripinc := (WordImpl.from_nat 64 (mov_ops_to_length (mov_reg64_mem64 r (addressing_base raddr)))).
    iMod (x64h_reg_update_1_dep_1 (<[(ir r):=num mv]> σ1.(reg)) (ir rip) (num iv) (num (WordImpl.wplus iv ripinc))
           with "[Hx64hreg Hrip]")
      as "(Hx64hreg & Hripdst)".
    { auto. }
    { iFrame. }
    iDestruct (exploit_register_regval _ _ grsrc _ _ with "[$]") as "%Hgrsrclookupupdatedupdated".
    iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%Hriplookupupdatedupdated".

    inversion Hstep; subst.


    (*** *the following tactic is much faster as I closed progress on map eq *)
    inv_mem_head_step_no_mapeq.
    
    (*rewrite <- Hnew in H2. inversion H2; subst.*)
    
    
    iModIntro. iSplit=> //.
    
    unfold x64h_interp.
    unfold gen_mem_ctx.
    unfold gen_reg_interp_ctx. unfold gen_reg_interp.
    
    
    rewrite <- Hnew in H14. subst.
    destruct σ2 as [reg2 [mem2 state2]].
    (*inversion H14. <-- takes FOREVER, much longer than walk_pgtable_base for some reason
    rename H23 into Hmem2.
    rename H21 into Hreg2.*)
    assert (Htmp : reg2 = σ1.(machine_base.cpu) ∧
                     {| gmap_car := mem2; gmap_prf := state2 |} = <[ir rip:=num
                                                                              (WordImpl.wplus (regset_get_num (<[ir r:=num mv]> σ1.(reg)) (ir rip))
                                                                                              (WordImpl.from_nat 64
                                                                                                                 (mov_ops_to_length (mov_reg64_mem64 r (addressing_base raddr)))))]>
                                                                    (<[ir r:=num mv]> σ1.(reg)) ∧
                     mem = σ1.(machine_base.mem)). {
      clear -H14.
      assert (forall (x y:machine_base.state), Some x = Some y -> x = y) by (intros x y H; inversion H; auto).
      apply H in H14.
      assert (forall a b c x y z, {| machine_base.cpu := a; reg := b; mem := c |} = {| machine_base.cpu := x; reg := y; mem := z |} -> a = x ∧ b = y ∧ c = z).
      { intros. inversion H0. auto. }
      apply H0. assumption.
    }

    destruct Htmp as [Hcpu2 [Hreg2 Hmem2]].
    subst mem. subst reg2.
    rewrite Hreg2.

    iSplitL "Hx64hmem Hx64hreg".
    {
      
      iSplitL "Hx64hmem".
      {
        unfold gen_mem_ctx.
        simpl.
        iApply "Hx64hmem".
      }
      
      unfold gen_reg_interp_ctx.
      unfold gen_reg_interp.
      assert (Htmp : forall x y z, {|machine_base.cpu:=x; reg:=y; mem:=z|}.(reg) = y) by (intros; reflexivity).
      rewrite Htmp.
      unfold ripinc.

      unfold regset_get_num.
      unfold regset_get.
      rewrite Hriplookupupdated.
      iApply "Hx64hreg".
    }
    
    iApply "Hpost".
    iNext.
    
    iFrame.
    iSplitL "Hripdst".
    {
      destruct raddr.
      iRight; iFrame; iSplitL; done.
      iRight; iFrame; iSplitL; done.
      iRight; iFrame; iSplitL; done.
      iRight; iFrame; iSplitL; done.
      iRight; iFrame; iSplitL; done.
      iRight; iFrame; iSplitL; done.
      iLeft; iFrame; iSplitL; done.
      iLeft; iFrame; iSplitL; done.
      iRight; iFrame; iSplitL; done.
      iRight; iFrame; iSplitL; done.
      iRight; iFrame; iSplitL; done.
      iRight; iFrame; iSplitL; done.
      iLeft; iFrame; iSplitL; done.
      iLeft; iFrame; iSplitL; done.
      iRight; iFrame; iSplitL; done.
      iRight; iFrame; iSplitL; done.
      iRight; iFrame; iSplitL; done.
    }
    done.
  Qed.

  Print Assumptions wpd_walk_pgtable_ro_base.

    Definition Pid raddr r (iv rv:word 64) (maddr  entry entry0 entry1 entry2 paddr : word 64) (mv:word 64)   (Pf:vProp Σ) qp   : vProp Σ := 
    (ir rip)  ↦ᵣ (num iv) ∗

    (ir r) ↦ᵣ (num rv) ∗
    (ir raddr) ↦ᵣ (num maddr) ∗
    wtraversal_mapsto_qp maddr entry entry0 entry1 entry2 paddr mv  qp ∗
    Pf.

  
  Definition P'id raddr   r (iv rv:word 64) (maddr  entry entry0 entry1 entry2 paddr : word 64) (mv:word 64)   (Pf:vProp Σ) qp  : vProp Σ := 
    (((⌜raddr ≠ rax ∧ raddr ≠ rbx ∧ raddr ≠ rcx ∧ raddr ≠ rdx ∧  raddr ≠ rdi ∧ raddr ≠ rsi ∧ raddr ≠ r8 ∧ raddr ≠ r9 ∧ raddr ≠ r10 ∧ raddr ≠ r11 ∧ raddr ≠ r14 ∧ raddr ≠ r15 ∧raddr ≠ rip⌝) ∗
          (ir rip)  ↦ᵣ (num (WordImpl.wplus iv (WordImpl.from_nat 64 4)))) ∨
         ( (⌜raddr ≠ rsp ∧ raddr ≠ r12 ∧ raddr ≠ rbp ∧ raddr ≠ r13⌝) ∗  (ir rip)  ↦ᵣ (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))))∗
    (ir r) ↦ᵣ (num mv) ∗
      (ir raddr) ↦ᵣ (num maddr) ∗
      wtraversal_mapsto_qp maddr entry entry0 entry1 entry2 paddr mv qp ∗ Pf.

 Lemma  wpd_walk_pgtable_ro_base_id  (s:stuckness) (E:coPset) es raddr entry entry0 entry1 entry2 paddr   r (iv rv:word 64) (maddr:word 64) (mv:word 64)  cr3val  Pf qp:
   wpd_def es  s E  (P'id raddr  r iv rv maddr entry entry0 entry1 entry2 paddr  mv Pf qp )  cr3val  -∗ wpd_def (ISeq (ISingleton (mov (mov_reg64_mem64 r (addressing_base  raddr)))) es)  s E (Pid  raddr r iv rv maddr entry entry0 entry1 entry2 paddr mv Pf  qp ) cr3val  .
 
 Proof.
   
    

    iIntros "Hpost".    
    
    iDestruct ("Hpost" with "[% //]") as "Hpost".
    
    iIntros (HT) "Hpre".
    iDestruct "Hpre" as  "[Hcr3 [Hrip [Hrsrc  [Hraddr [Htablemapsto HPframe]]]]]".  

    iApply wp_seq.
    
    iApply wp_lift_atomic_head_step_no_fork; first done.
    iIntros (σ1 ns κ κs n) "Hstate". iModIntro. iSplit.
    {
      intro_state_interp.
      (*head reducible*)
      
      unfold wtable_mapsto.
      iDestruct (wexploit_table_traversal_id (ir raddr)  maddr entry entry0 entry1 entry2 paddr cr3val  mv σ1  qp  with "[$]") as "Htablelookups".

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
    
      iDestruct "Htablelookups" as (σd4 σd3 σd2 σd1 σd0) "[% [% [%[% [% [% [% [% [% [% [% [% % ]]]]]]]]]]]]".
      rename H9 into Hpaddr_eq.
      iDestruct "Hpointers" as "[Hcr3 [Hraddr [% Hpointers]]]".
      destruct H9 as (Hbit4 &Hbit3 &Hbit2 &Hbit1).
      (* Need to keep around info about register r *)
      iDestruct "Hrsrc" as "[Hrsrc Hrsrcpure]".   
      iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%Hr".
      iPureIntro. red.
      (*head_reducible.*)

      assert (Some {|
                  machine_base.cpu := σ1.(machine_base.cpu);
                  reg := <[ir rip:=num
                                     (WordImpl.wplus (regset_get_num (<[ir r:=num mv]> σ1.(reg)) (ir rip))
                                                     (WordImpl.from_nat 64
                                                                        (mov_ops_to_length (mov_reg64_mem64 r (addressing_base raddr)))))]>
                           (<[ir r:=num mv]> σ1.(reg));
                  mem := PhysMemTomem σ1.(mem) |} =
                exec_step (mov (mov_reg64_mem64 r (addressing_base raddr))) σ1). {
     {
      unfold exec_step.
      unfold exec_instr.
      unfold mov_instr.
      unfold move_arith.
      unfold arith_instr.
      unfold reg_mem .

      (* simplify cr3 register lookup sooner *)
      unfold regset_get_num. unfold regToregset. unfold regset_get. rewrite σd3.


      unfold memory_get_by_mode.
      unfold addressing_mode_effective.
      unfold regset_get_num. unfold regset_get.
      rewrite σd4.
      (* Simplify core walk *)
      erewrite core_page_walk; try eassumption.
      
      (* Get the register; old version of proof skipped this due to axiom usage *)
      rewrite Hr.

      unfold sret. 
      assert (Hnon_overflowing_wsecond : forall x y, non_overflowing wsecond 64 x y = (y, false)). {
         clear. intros. reflexivity.
      }
      unfold bind at 4.
      rewrite Hnon_overflowing_wsecond.
      

      unfold proj1_sig.
      unfold bind at 3.
      unfold bind at 2.
      unfold bind.
      unfold exec_state.
      unfold maptoreg. unfold regset_add_rip_nat. unfold regset_add_rip. unfold regset_set_rip.
      unfold regset_replace.
      reflexivity.
     }
      }
      exists []. exists ISkip.
      eexists. exists []. constructor. eassumption.
    
    }

  iNext.
   unfold wtable_mapsto. 
  unfold wtraversal_mapsto.
  
  simpl language.expr in *.
  simpl language.observation in *.
  simpl language.to_val in *.
  simpl language.prim_step.
  simpl ectx_language.state in *.
  simpl ectx_language.expr.
  simpl ectx_language.head_step.
    
  iIntros ( i2 σ2 fk Hstep ).
  inv_prim_step.
  simpl ectx_language.head_step. 
  destruct_state_interp.
  
  set grsrc := (ir r).
  iDestruct "Hrsrc" as "[Hrsrc Hrsrcpure]".   
  iDestruct (exploit_register_regval _ _ grsrc _ _ with "[$]") as "%".
  set graddr := (ir raddr).
    iDestruct "Hraddr" as "[Hraddr Hraddrpure]".

  iDestruct (exploit_register_regval _ _ graddr _ _ with "[$]") as "%".
  set grcr3 := (cr cr3).
    iDestruct "Hcr3" as "[Hcr3 Hcr3pure]".

    iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".

   iDestruct "Hrip" as "[Hrip Hrippure]". 
  iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
  rename H2 into Hriplookup.
  
  
 

      
      iDestruct (wexploit_table_traversal_id  (ir raddr)  maddr entry entry0 entry1 entry2 paddr cr3val  mv σ1  qp with "[$]") as "Htablelookups".
      

      
      unfold wtable_mapsto.
      iSpecialize ("Htablelookups" with "[Hcr3 Hcr3pure]").
      {
        iFrame.
      }

      iSpecialize ("Htablelookups" with "[Hraddr Hraddrpure]");iFrame.


      (*clear entry. clear entry0. clear entry1.  *)
      iDestruct "Htablemapsto" as (*(entry entry0 entry1 )*) "Htablemapsto".      
      unfold wtraversal_mapsto.
      iSpecialize ("Htablelookups" with "Htablemapsto").

      iDestruct "Htablelookups" as "[Hph Htablelookups]".
      unfold wtable_lookups.
      iDestruct "Htablelookups" as "[Htablelookups Hpointers]".
    
      iDestruct "Htablelookups" as (σd4 σd3 σd2 σd1 σd0) "[% [% [%[% [% [% [% [% [% [% [% [% %] ]]]]]]]]]]]".

      rename H12 into Hpaddr_eq.
      iDestruct "Hpointers" as "[Hcr3 [Hraddr [% Hpointers]]]".
  destruct H12 as (Hbit4 &Hbit3 &Hbit2 &Hbit1).  

    (* TODO: refactor to lemma rather than copy-paste-tweaking *)
    assert (Hnew : Some {|
                machine_base.cpu := σ1.(machine_base.cpu);
                reg := <[ir rip:=num
                                   (WordImpl.wplus (regset_get_num (<[ir r:=num mv]> σ1.(reg)) (ir rip))
                                                   (WordImpl.from_nat 64
                                                                      (mov_ops_to_length (mov_reg64_mem64 r (addressing_base raddr)))))]>
                         (<[ir r:=num mv]> σ1.(reg));
                mem := PhysMemTomem σ1.(mem) |} =
              exec_step (mov (mov_reg64_mem64 r (addressing_base raddr))) σ1). {
      {
        unfold exec_step.
        unfold exec_instr.
        unfold mov_instr.
        unfold move_arith.
        unfold arith_instr.
        unfold reg_mem .
        (* simplify cr3 register lookup sooner *)
        unfold regset_get_num. unfold regToregset. unfold regset_get. rewrite σd3.


        unfold memory_get_by_mode.
        unfold addressing_mode_effective.
        unfold regset_get_num. unfold regset_get.
        rewrite σd4.
        (* simplify core walk *)
        erewrite core_page_walk; try eassumption.


        unfold sret. 
        assert (Hnon_overflowing_wsecond : forall x y, non_overflowing wsecond 64 x y = (y, false)). {
          clear. intros. reflexivity.
        }
        unfold bind at 4.
        rewrite Hnon_overflowing_wsecond.
        
        
        unfold proj1_sig.
        unfold bind at 3.
        unfold bind at 2.
        unfold bind.
        unfold exec_state.
        unfold maptoreg. unfold regset_add_rip_nat. unfold regset_add_rip. unfold regset_set_rip.
        unfold regset_replace.
        reflexivity.
      }
    }

    iDestruct "Hpointers" as "[Hlm4 [Hlm3 [Hlm2 [Hlm1 [Hpaddr  %]]]]]".
    
    (*** * you should take a step when every update is done *)
    
    (*iMod  (x64h_store_reg_dep (reg σ1) (mem σ1)  σd6 (PhysMemWordImpl.pfn paddr) (PhysMemWordImpl.page_off paddr) _ rv *)
    iMod (x64h_store_reg_dep (reg σ1) (mem σ1) (ir r) (num rv) (num mv) H
            with "[Hph Hrsrc ]")
      as "(Hx64h & Hdst)".
    
    {
      iFrame.
    }

    iDestruct (exploit_register_regval _ _ grsrc _ _ with "[$]") as "%Hgrsrclookupupdated".
    iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%Hriplookupupdated".

    iDestruct "Hx64h" as "[Hx64hmem Hx64hreg ]".
    

    set ripinc := (WordImpl.from_nat 64 (mov_ops_to_length (mov_reg64_mem64 r (addressing_base raddr)))).
    iMod (x64h_reg_update_1_dep_1 (<[(ir r):=num mv]> σ1.(reg)) (ir rip) (num iv) (num (WordImpl.wplus iv ripinc))
           with "[Hx64hreg Hrip]")
      as "(Hx64hreg & Hripdst)".
    { auto. }
    { iFrame. }
    iDestruct (exploit_register_regval _ _ grsrc _ _ with "[$]") as "%Hgrsrclookupupdatedupdated".
    iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%Hriplookupupdatedupdated".

    inversion Hstep; subst.


    (*** *the following tactic is much faster as I closed progress on map eq *)
    inv_mem_head_step_no_mapeq.
    
    (*rewrite <- Hnew in H2. inversion H2; subst.*)
    
    
    iModIntro. iSplit=> //.
    
    unfold x64h_interp.
    unfold gen_mem_ctx.
    unfold gen_reg_interp_ctx. unfold gen_reg_interp.
    
    
    rewrite <- Hnew in H14. subst.
    destruct σ2 as [reg2 [mem2 state2]].
    (*inversion H14. <-- takes FOREVER, much longer than walk_pgtable_base for some reason
    rename H23 into Hmem2.
    rename H21 into Hreg2.*)
    assert (Htmp : reg2 = σ1.(machine_base.cpu) ∧
                     {| gmap_car := mem2; gmap_prf := state2 |} = <[ir rip:=num
                                                                              (WordImpl.wplus (regset_get_num (<[ir r:=num mv]> σ1.(reg)) (ir rip))
                                                                                              (WordImpl.from_nat 64
                                                                                                                 (mov_ops_to_length (mov_reg64_mem64 r (addressing_base raddr)))))]>
                                                                    (<[ir r:=num mv]> σ1.(reg)) ∧
                     mem = σ1.(machine_base.mem)). {
      clear -H14.
      assert (forall (x y:machine_base.state), Some x = Some y -> x = y) by (intros x y H; inversion H; auto).
      apply H in H14.
      assert (forall a b c x y z, {| machine_base.cpu := a; reg := b; mem := c |} = {| machine_base.cpu := x; reg := y; mem := z |} -> a = x ∧ b = y ∧ c = z).
      { intros. inversion H0. auto. }
      apply H0. assumption.
    }

    destruct Htmp as [Hcpu2 [Hreg2 Hmem2]].
    subst mem. subst reg2.
    rewrite Hreg2.

    iSplitL "Hx64hmem Hx64hreg".
    {
      
      iSplitL "Hx64hmem".
      {
        unfold gen_mem_ctx.
        simpl.
        iApply "Hx64hmem".
      }
      
      unfold gen_reg_interp_ctx.
      unfold gen_reg_interp.
      assert (Htmp : forall x y z, {|machine_base.cpu:=x; reg:=y; mem:=z|}.(reg) = y) by (intros; reflexivity).
      rewrite Htmp.
      unfold ripinc.

      unfold regset_get_num.
      unfold regset_get.
      rewrite Hriplookupupdated.
      iApply "Hx64hreg".
    }
    
    iApply "Hpost".
    iNext.
    
    iFrame.
    iSplitL "Hripdst".
    {
      destruct raddr.
      iRight; iFrame; iSplitL; done.
      iRight; iFrame; iSplitL; done.
      iRight; iFrame; iSplitL; done.
      iRight; iFrame; iSplitL; done.
      iRight; iFrame; iSplitL; done.
      iRight; iFrame; iSplitL; done.
      iLeft; iFrame; iSplitL; done.
      iLeft; iFrame; iSplitL; done.
      iRight; iFrame; iSplitL; done.
      iRight; iFrame; iSplitL; done.
      iRight; iFrame; iSplitL; done.
      iRight; iFrame; iSplitL; done.
      iLeft; iFrame; iSplitL; done.
      iLeft; iFrame; iSplitL; done.
      iRight; iFrame; iSplitL; done.
      iRight; iFrame; iSplitL; done.
      iRight; iFrame; iSplitL; done.
    }
    done.
    Qed.
End  wpd_page_table_walk_ro_base.
