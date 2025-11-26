(*
---------------------------------------------------------------------------------
| Title: wpd_pgtable.v                                                           |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |                                                                       
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| Desc: This file includes a lemma for updating the memory location with physical|
| reference with a register value.                                               |
| Addressing is offsetted                                                        |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
|                                                                                |
-------------------------------------------------------------------------------
 *)
From iris.algebra Require Import excl_auth .
From x64iris Require Import current_axioms machine_defs machine_lemmas notation x64semantics wp_state_interp  gen_reg gen_mem reg_rules mem_rules wp_hoare_d  phys_mem_pointsto wp_seq   pointwise vprop.
From x64iris Require Import CC_ectx_lifting
     CC_ectxi_language CC_ectx_lifting weakestpre tactics.
From x64iris Require Export lang .

From AMD64 Require Import Word Instructions.
Require Import Setoid.
Require Import Coq.Init.Logic.


Section  wpd_page_table_walk_off.
  Context `{!heapG Σ} . 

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
  
  
    Definition P raddr r (iv rv:word 64) (maddr  entry entry0 entry1 entry2 paddr : word 64) (mv:word 64) off  (Pf:vProp Σ): vProp Σ :=
      (

        (ir rip) ↦ᵣ (num iv) ∗
          (ir r) ↦ᵣ (num rv) ∗     
          (ir raddr) ↦ᵣ (num maddr) ∗
          wtraversal_mapsto_o off maddr entry entry0 entry1 entry2 paddr mv  ∗    
          Pf
   ).
    
    Definition P' raddr r (iv rv:word 64) (maddr  entry entry0 entry1 entry2 paddr : word 64)  off  (Pf:vProp Σ): vProp Σ :=
      (
        (ir rip) ↦ᵣ (num (WordImpl.wplus iv (WordImpl.from_nat 64 7))) ∗
          (ir r) ↦ᵣ (num rv) ∗     
          (ir raddr) ↦ᵣ (num maddr) ∗
          wtraversal_mapsto_o off maddr entry entry0 entry1 entry2 paddr rv  ∗    
          Pf  
      ).

  
    Definition qone := 1%Qp.
    Print wpd_def.

    
    Lemma wpd_page_table_walk_off  E  entry entry0 entry1 entry2 paddr raddr   (off:word 32) r  (iv rv:word 64) (maddr :word 64) (mv :word 64) (cr3val:word 64)  P_frame:
     
     wpd_def Unit   E ( P'  raddr r iv rv maddr entry entry0 entry1 entry2 paddr  off  P_frame )  cr3val -∗  
          wpd_def (IStoreMemReg64Off raddr  off r)  E ( P raddr r iv rv maddr  entry entry0 entry1 entry2 paddr mv off P_frame) cr3val.
    Proof.
      iIntros "Hpost".    
      iDestruct ("Hpost" with "[% //]") as "Hpost".
      unfold wpd_def.      
      iIntros (HT K) "Hpre".
      
      iApply wp_lift_nonthrow_atomic_head_step_no_fork; first done.
      iDestruct "Hpre" as  "[Hcr3 [Hrip [Hrsrc  [Hraddr [Htablemapsto HPframe]]]]]".
 
      iIntros (σ1) "Hstate !>". iSplit.
      
      unfold wtable_mapsto.
      iDestruct (wexploit_table_traversal_o off (ir raddr)  maddr entry entry0 entry1 entry2 paddr cr3val  mv σ1  with "[$]") as "Htablelookups".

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
      reg := maptoreg
               (regset_add_rip_nat σ1.(reg)
                  (mov_ops_to_length
                     (mov_mem64_reg64 (addressing_offset off raddr ) r)));
      mem := PhysMemTomem
               (<[PhysMemWordImpl.pfn paddr:=<[PhysMemWordImpl.page_off paddr:=rv]>
                                               σd6]> σ1.(mem)) |} = exec_step (mov (mov_mem64_reg64 (addressing_offset off raddr ) r)) σ1). {
      unfold exec_step.
      unfold exec_instr.
      unfold mov_instr.
      unfold move_arith.
      unfold arith_instr.
      unfold mem_reg .
      
      (* simplify cr3 register lookup sooner *)
      unfold regset_get_num. unfold regToregset. unfold regset_get. rewrite σd3.
      
      
      unfold memory_get_by_mode.
      unfold addressing_mode_effective.
      unfold regset_get_num. unfold regset_get.
      rewrite σd4.
      (* simplify core walk *)
      erewrite core_page_walk; try eassumption.
      
      (* Get the register; old version of proof skipped this due to axiom usage *)
      rewrite Hr.
      
      unfold sret. 
      assert (Hnon_overflowing_wsecond : forall x y, non_overflowing wsecond 64 x y = (y, false)). {
        clear. intros. reflexivity.
      }
      unfold bind at 4.
      rewrite Hnon_overflowing_wsecond.
      
      (* write back to memory *)
      unfold memory_replace_by_mode.
      unfold addressing_mode_effective.
      unfold regset_get_num. unfold regset_get.
      rewrite σd4.
      
      (* try new update lemma here *)
      erewrite core_page_walk_update; try eassumption.
      unfold bind at 4.
      unfold sret.
      unfold bind at 3.
      unfold bind at 2.
      unfold bind.
      unfold exec_state.
      reflexivity.
      }
      
      exists NormalMode. exists  Unit. eexists. exists []. constructor. constructor. constructor.      
      eassumption .

       unfold wtable_mapsto. 
  unfold wtraversal_mapsto.
  
  simpl language.expr in *.
  simpl language.observation in *.
  simpl language.to_val in *.
  simpl language.prim_step.
  simpl ectx_language.state in *.
  simpl ectx_language.expr.
  simpl ectx_language.head_step.
    

  simpl ectx_language.head_step.
  iNext; iIntros ( rm i2 σ2 fk Hstep ); inv_head_step.
  
  simpl ectx_language.head_step. 
  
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
  inv_mem_head_step.

  iDestruct (wexploit_table_traversal_o off (ir raddr)  maddr entry entry0 entry1 entry2 paddr cr3val  mv σ1  with "[$]") as "Htablelookups".
  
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
  
  rename H12 into Hpaddr_eq.
  iDestruct "Hpointers" as "[Hcr3 [Hraddr [% Hpointers]]]".
  destruct H12 as (Hbit4 &Hbit3 &Hbit2 &Hbit1).
  
  (* TODO: refactor this before the goal split rather than copy-pasting the proof. with tweaks *)
  assert (Hnew : Some {|
                     machine_base.cpu := σ1.(machine_base.cpu);
                     reg := maptoreg
                              (regset_add_rip_nat σ1.(reg)
                                                       (mov_ops_to_length
                                                          (mov_mem64_reg64 (addressing_offset off raddr ) r)));
                     mem := PhysMemTomem
                              (<[PhysMemWordImpl.pfn paddr:=<[PhysMemWordImpl.page_off paddr:=rv]>
                                   σd6]> σ1.(mem)) |}
                 = exec_step (mov (mov_mem64_reg64 (addressing_offset off raddr ) r)) σ1). {
  unfold exec_step.
    
  unfold exec_instr.
  unfold mov_instr.
  unfold move_arith.
  unfold arith_instr.
  unfold mem_reg .

  unfold regset_get_num. unfold regToregset. unfold regset_get. rewrite σd3.
  
  
  unfold memory_get_by_mode.
  unfold addressing_mode_effective.
  unfold regset_get_num. unfold regset_get.
  rewrite σd4.
  
  erewrite core_page_walk; try eassumption.
  
  
  (* Get the register; old version of proof skipped this due to axiom usage *)
  rewrite H.
  
  unfold sret. 
  assert (Hnon_overflowing_wsecond : forall x y, non_overflowing wsecond 64 x y = (y, false)). {
    clear. intros. reflexivity.
  }
  unfold bind at 4.
  rewrite Hnon_overflowing_wsecond.
  
  (* write back to memory *)
  unfold memory_replace_by_mode.
  unfold addressing_mode_effective.
  unfold regset_get_num. unfold regset_get.
  rewrite σd4.
  
  (* try new update lemma here *)
  erewrite core_page_walk_update; try eassumption.
  unfold bind at 4.
  unfold sret.
  unfold bind at 3.
  unfold bind at 2.
  unfold bind.
  unfold exec_state.
  reflexivity.
   }
   iDestruct "Hpointers" as "[Hlm4 [Hlm3 [Hlm2 [Hlm1 [Hpaddr  %]]]]]".
   
   (*** * you should take a step when every update is done *)
   
   iMod  (x64h_mem_update_1_dep (reg σ1) (mem σ1)  σd6 (PhysMemWordImpl.pfn paddr) (PhysMemWordImpl.page_off paddr) _ rv                              
           with "[Hph Hpaddr ]")
     as "(Hx64h & Hdst)".
   {
     auto.
   }
   {
     iFrame.
   }
   
   iDestruct "Hdst" as "[Hphreg Hdst]".
   
   (* Can't hard-code 3 here, need to make it parametric over choice of raddr *)
   (*iMod (x64h_reg_update_1_dep_1  (reg σ1)  (ir rip) (num iv) (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))*)
   set ripinc := (WordImpl.from_nat 64 (mov_ops_to_length (mov_mem64_reg64 (addressing_offset off raddr ) r))).
   iMod (x64h_reg_update_1_dep_1  (reg σ1)  (ir rip) (num iv) (num (WordImpl.wplus iv ripinc))
          with "[Hphreg Hrip ]")
     as "(Hx64hreg & Hripdst)".
   
   {
     auto.
   }
   {
     iFrame.
   }
   
   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
   iModIntro. iSplit=> //.
            
   unfold x64h_interp.
   unfold gen_mem_ctx.
   unfold gen_reg_interp_ctx. unfold gen_reg_interp.

             
   rewrite <- Hnew in H8.
   destruct σ2 as [reg2 [mem2 state2]].
   assert (Htmp : reg2 = σ1.(machine_base.cpu) ∧
                    {| gmap_car := mem2; gmap_prf := state2 |} = maptoreg
                                                                   (regset_add_rip_nat σ1.(reg)
                                                                                            (mov_ops_to_length
                                                                                               (mov_mem64_reg64 (addressing_offset off raddr ) r))) ∧
                    mem = (<[PhysMemWordImpl.pfn paddr:=<[PhysMemWordImpl.page_off paddr:=rv]>
                               σd6]> 
                             σ1.(machine_base.mem))). {
     clear -H8.
     assert (forall (x y:machine_base.state), Some x = Some y -> x = y) by (intros x y H; inversion H; auto).
     apply H in H8.
     assert (forall a b c x y z, {| machine_base.cpu := a; reg := b; mem := c |} = {| machine_base.cpu := x; reg := y; mem := z |} -> a = x ∧ b = y ∧ c = z).
     { intros. inversion H0. auto. }
     apply H0. assumption.
   }
   
   destruct Htmp as [Hcpu2 [Hreg2 Hmem2]].
   subst mem. subst reg2.
   rewrite Hreg2.
   
   
   iSplitL "Hx64h Hx64hreg".
   {
     
     iSplitL "Hx64h".
     {
       (*subst memnew.*)
       (*simpl.*)
       
       unfold gen_mem_ctx.
       iAssumption.
       
     }
     
     unfold gen_reg_interp_ctx.
     unfold gen_reg_interp.
     (*simpl.*)
     (*rewrite H22.*)
     unfold maptoreg.
     
     unfold regset_add_rip_nat.
     unfold regset_add_rip.
     unfold regset_set_rip.
     unfold regset_get_num.
     unfold regset_get.
     rewrite Hriplookup.
     destruct (ireg_lookup_eq σ1.(reg) rip iv);first by auto.
     rewrite (regset_includes_general σ1.(reg) (WordImpl.wplus iv ripinc) (ir rip)).
     
     unfold maptoreg.
     iApply "Hx64hreg".
   }
   
   iApply "Hpost".
   
   iFrame.
   
   done.
  Qed.

   
End  wpd_page_table_walk_off.


