(*
---------------------------------------------------------------------------------
| Title: wpd_mov_reg64_ctl.v                                                     |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |   
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| ASM-Signature: mov reg64 cr3                                                   |
| Description: This is a proof rule for updating the general purpose register    |
| with a value hold in control register                                          |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
|                                                                                |
|                                                                                |
-------------------------------------------------------------------------------
 *)
From iris.algebra Require Import excl_auth .
From x64iris Require Import addr_reg notation x64semantics wp_state_interp  gen_reg gen_mem reg_rules  phys_mem_pointsto wp_hoare_d.

From x64iris Require Import  current_axioms machine_defs machine_lemmas.
From x64iris Require Import wp_seq wp_skip vprop wp_hoare_d.
From AMD64 Require Import Word Instructions.

Require Import List.
Require Import AMD64.PhysMem.


Section wpd_mov_reg64_ctl.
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
  Lemma x64h_reg_update_1_dep_1_1  `{!x64hG Σ} σr  l b b' :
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

(*
rip -- r2
r -- r1
rlookup cr3

r1v -- cr3val
*)
   
   Definition P  r (iv rv:word 64)   Pframe : vProp Σ :=
      (ir rip) ↦ᵣ (num iv) ∗   (ir r) ↦ᵣ (num rv) ∗ Pframe.

   Definition P'  r  iv cr3val Pframe : vProp Σ :=
      (ir rip) ↦ᵣ (num (WordImpl.wplus
                           iv
                           (WordImpl.from_nat 64 4))) ∗
                        (ir r) ↦ᵣ (num cr3val) ∗ Pframe.

  Lemma wpd_mov_reg64_ctl s E es r (iv rv:word 64) (cr3val:word 64) Pframe  :   
wpd_def es s E (P'  r  iv cr3val Pframe) cr3val -∗
    wpd_def (ISeq (ISingleton (movctl (movctl_reg64_ctl r cr3 ))) es) s E (P  r iv rv Pframe ) cr3val.
   Proof.
     iIntros "Hpost".

    iDestruct ("Hpost" with "[% //]") as "Hpost".
    iIntros (HT) "Hpre".
    iDestruct "Hpre" as  "[Hrsrc [Hrip [Hrdst Hpframe]]]".

    iApply wp_seq.
     iApply wp_lift_atomic_head_step_no_fork; first done.
     iIntros (σ1 ns κ κs n) "Hstate". iModIntro. iSplit.
     (* First, prove that this instruction is reducible. *)
     {
       destruct_state_interp. 
       head_reducible.
       simpl ectx_language.head_step.
       (* ∀ (σ : machine_base.state) (i : instr) (σ' : machine_base.state), σ' = exec_step i σ → lang.head_step (ISingleton i) σ [[]]%V (skip)%E σ' [[]]%V *)
       
       apply seq_single_exec.
       unfold exec_step.
       
       unfold exec_state.
       done.
       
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
     
     set grsrc := (cr cr3).
     iDestruct "Hrsrc" as "[Hrsrc Hrsrcpure]".  
     iDestruct (exploit_register_regval _ _ grsrc _ _ with "[$]") as "%".
     set grdst := (ir r).
     iDestruct "Hrdst" as "[Hrdst Hrsdstpure]".
     
     iDestruct (exploit_register_regval _ _ grdst _ _ with "[$]") as "%".

      iDestruct "Hrip" as "[Hrip  Hrippure]".
     
     iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".

     rename H1 into Hriplookup.
     intro_state_interp.
     
     iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  grdst (num rv) (num cr3val)
            with "[Hph Hrdst ]")
       as "(Hx64h & Hdst)".
     
     {
       auto.
     }
     {
       iFrame.
     }


     iDestruct (exploit_register_regval _ _ grsrc _ _ with "[$]") as "%".
     
     iDestruct (exploit_register_regval _ _ grdst _ _ with "[$]") as "%".

     iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".

     rename H1 into Hrsrclookupupdated.
     rename H2 into Hrdstlookupupdated.
     rename H3 into Hriplookupupdated.
     
     iDestruct "Hx64h" as "[ Hx64hmem Hx64hreg]".

     iMod (x64h_reg_update_1_dep_1  (<[grdst:=num cr3val]> σ1.(reg))
             (ir rip) (num iv) (num (WordImpl.wplus iv (WordImpl.from_nat 64 4)))
                    with "[Hx64hreg Hrip ]")
       as "(Hx64hreg & Hripdst)".
     {
       auto.
     }

     {
       iFrame.
     }
     (*
     iDestruct (exploit_register_regval _ _ grsrc _ _ with "[$]") as "%".
     
     iDestruct (exploit_register_regval _ _ grdst _ _ with "[$]") as "%".
      *)

     iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".

     rename H1 into Hriplookupupdatedupdated.
     (*rename H2 into Hrdstlookupupdatedupdated.
     rename H3 into Hriplookupupdatedupdated.*)
     
     
     intro_state_interp.
     
     inv_mem_head_step.
     
     iModIntro. iSplit=> //.
     unfold  exec_step in H1.
     unfold exec_state in H1.
     unfold exec_instr in H1.
     simpl in H1.
     unfold regset_add_rip_nat in H1.
     unfold regset_add_rip in H1.
     unfold regset_set_rip in H1.
     subst grdst.

     destruct(ireg_lookup_eq σ1.(reg) r rv);first by auto.
     destruct(creg_lookup_eq σ1.(reg) cr3 cr3val);first by auto.
     
                             
     destruct (some_state_eq σ2
                             {|
         machine_base.cpu := σ1.(machine_base.cpu);
         reg := maptoreg
                  (regset_replace
                     (regset_replace (regToregset σ1.(reg)) (ir r)
                        (num (wsecond 64 rv cr3val))) (ir rip)
                     (num
                        (WordImpl.wplus
                           (regset_get_num
                              (regset_replace (regToregset σ1.(reg)) 
                                 (ir r) (num (wsecond 64 rv cr3val))) 
                              (ir rip)) (WordImpl.from_nat 64 4))));
         mem := PhysMemTomem (memToPhysMem σ1.(mem)) |}
              ) in H1; first auto.
     set mv := (wsecond 64 (regset_get_num (regToregset σ1.(reg)) (ir r))
                                  (regset_get_num (regToregset σ1.(reg)) (cr cr3))).
     destruct H3 as [Hreg [Hmem Hstateeq]].
     rewrite  Hstateeq.
     rewrite pmemTomem.

     unfold x64h_interp.
     iFrame "Hx64hmem".
       rewrite <- ( reg_includes_with_ir_nested σ1.(reg) (ir  r) (ir rip) (wsecond 64 rv cr3val) (WordImpl.from_nat 64 4)).
     (*
       regset_includes_2_n : forall σreg rip r v1 cr3val n ,
    <[ir r2:=num v2]> σreg !! ir r1 = Some (num v1) ->
    gen_reg_interp (<[ir r1:=num (WordImpl.wplus v1 (WordImpl.from_nat 64 n))]> (<[ir r2:=num v2]> σreg))
                            = 
  gen_reg_interp_ctx
    (maptoreg
    (regset_replace (regset_replace (regToregset σreg)
    (ir r2) (num v2)) (ir r1)
    (num (WordImpl.wplus (regset_get_num (regset_replace (regToregset σreg) (ir r2) (num v2)) (ir r1))
    (WordImpl.from_nat 64 n))))).

      *)

     iSplitL "Hx64hreg".
     {
       destruct (ireg_lookup_eq (<[ir r:=num (wsecond 64 rv cr3val)]> σ1.(reg)) rip iv);first by auto.
       iFrame.
     }
     iApply "Hpost".
     iFrame.

     iModIntro.
     iPureIntro.
     done.

Qed.
  
End wpd_mov_reg64_ctl.
