(*
---------------------------------------------------------------------------------
| Title: wpd_mov_reg64_imm64.v                                                   |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |   
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| ASM-Signature: mov reg64 imm64                                                 |      
| Desc: This file includes the proof rule updating the register value with       |
| with an inmmediate value                                                       |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
|                                                                                |
|                                                                                |
-------------------------------------------------------------------------------
 *)
From iris.algebra Require Import excl_auth .
From x64iris Require Import current_axioms machine_defs machine_lemmas notation x64semantics wp_state_interp gen_reg gen_mem reg_rules mem_rules wp_seq wp_hoare_d vprop.
From AMD64 Require Import Word Instructions.

Section mov_reg64_imm64.

  Context  `{!heapG Σ} .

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

(*Lemma wp_mov_reg64_reg64 s E (rsrc rdst:ireg) (rv:regval) (rvsome:regval) (q:dfrac) :
  {{{
      (▷ (ir rsrc) ↦ᵣ{q} rv) ∗
                               
      (▷ (ir rdst) ↦ᵣ rvsome)
  }}}
    ISingleton (mov (mov_reg64_reg64 rdst rsrc)) @ s; E
  {{{ RET tt; 
      ( (ir rsrc) ↦ᵣ{q} rv) ∗
      ( (ir rdst) ↦ᵣ rv )
  }}}.
Proof.
  iIntros (Φ) "(>Hsrc & >Hdst) HΦ".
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
  
  set grsrc := (ir rsrc).
   iDestruct (exploit_register_regval _ _ grsrc _ _ with "[$]") as "%".
  set grdst := (ir rdst).
  iDestruct (exploit_register_regval _ _ grdst _ _ with "[$]") as "%".
 

  Check maptoreg.
    Check x64h_store_reg_dep.
 (* unfold map52toreg.
*)
  intro_state_interp.
  
  iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  grdst rvsome rv
    with "[Hph Hdst ]")
    as "(Hx64h & Hdst)".
  
  {
    auto.
  }
  {
    iFrame.
  }

  intro_state_interp.

  inv_mem_head_step.
  
  iModIntro. iSplit=> //.
  unfold  exec_step in H1.
  unfold exec_state in H1.
  unfold exec_instr in H1.
  simpl in H1.
  
  destruct (some_state_eq σ2
                         {|
                           machine_base.cpu := machine_base.cpu σ1;
                           reg := maptoreg
                                    (regset_add_rip_nat
                                       (regset_replace (regToregset (reg σ1)) (ir rdst)
                                          (num (wsecond 64 (regset_get_num (regToregset (reg σ1))
                                                              (ir rdst)) (regset_get_num (regToregset (reg σ1)) (ir rsrc))))) 3);
                           mem := PhysMemTomem (memToPhysMem (mem σ1)) |} ) in H1; first auto.
  destruct H3 as [Hreg [Hmem Hstateeq]]. 
  rewrite  Hstateeq.
  rewrite pmemTomem.
  rewrite <- (regset_includes σ1 rsrc rdst).
  subst grsrc.
  rewrite <- (reg_lookup σ1 rsrc) in H.
  rewrite (some_word_eq (num (regset_get_num (regToregset (reg σ1)) (ir rsrc))) rv);last auto.
  subst grdst.
  iFrame.

  iApply "HΦ".
  iFrame.

Qed.
*)
  Definition P  (rdst:ireg) (iv rv:word 64) (rvsome:word 64)  Pframe : vProp Σ :=
   (ir rip) ↦ᵣ (num iv)  ∗

    (ir rdst) ↦ᵣ (num rvsome) ∗ Pframe .
  Definition P'  (rdst:ireg) (iv rv:word 64)   Pframe : vProp Σ :=
     (ir rip) ↦ᵣ (num (WordImpl.wplus iv
                          (WordImpl.from_nat 64 11))) ∗
  
     (ir rdst) ↦ᵣ (num rv) ∗ Pframe.

Lemma wpd_mov_reg64_imm64 s E es ( rdst:ireg) (iv rv: word 64) (rvsome:word 64)  (Pframe : vProp Σ) cr3val :
  wpd_def es s E (P'  rdst iv rv  Pframe) cr3val -∗
  wpd_def  (ISeq (ISingleton (mov (mov_reg64_imm64 rdst rv))) es) s E (P  rdst iv rv rvsome Pframe) cr3val.
Proof.
  iIntros "Hpost".

    iDestruct ("Hpost" with "[% //]") as "Hpost".
    iIntros (HT) "Hpre".
    iDestruct "Hpre" as "[Hcr3val [Hrip [Hrdst HPframe]]]".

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
    
  set grdst := (ir rdst).
  iDestruct "Hrdst" as "[Hrdst Hrdstpure]".   
  iDestruct (exploit_register_regval _ _ grdst _ _ with "[$]") as "%".

   iDestruct "Hrip" as "[Hrip Hrippure]".   
   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
   rename H0 into Hriplookup.


  intro_state_interp.


  unfold x64h_interp.
  iDestruct "Hph" as "[Hmem Hph]".
  
  iMod (x64h_reg_update_1_dep_1 (reg σ1)  grdst  (num rvsome) (num rv)
    with "[Hph Hrdst ]")
    as "(Hx64h & Hdst)".
  
  {
    auto.
  }
  {
    iFrame.
  }

  
  iDestruct (exploit_register_regval _ _ grdst _ _ with "[$]") as "%".

   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".

   rename H0 into Hrdstlookup'.
   rename H1 into Hriplookup'.

   
    iMod (x64h_reg_update_1_dep_1 (<[grdst:=num rv]> σ1.(reg))  (ir rip)  (num iv) (num (WordImpl.wplus iv (WordImpl.from_nat 64 11)))
    with "[Hx64h Hrip ]")
    as "(Hx64h & Hripupdated)".
  
  {
    auto.
  }
  {
    iFrame.
  }
  
  
  inv_mem_head_step.
  
  iModIntro. iSplit=> //.
  unfold  exec_step in H0.
  unfold exec_state in H0.
  unfold exec_instr in H0.
  unfold mov_instr in H0.
  unfold move_arith in H0.
  simpl in H0.
  destruct (ireg_lookup_eq σ1.(reg) rdst rvsome);first by auto.

  unfold regset_add_rip_nat in H0.
  unfold regset_add_rip in H0.
  
  unfold regset_set_rip in H0.
  destruct (some_state_eq σ2
                         {|
         machine_base.cpu := σ1.(machine_base.cpu);
         reg := maptoreg
                  (regset_replace (regset_replace (regToregset σ1.(reg)) (ir rdst) (num (wsecond 64 rvsome rv))) 
                     (ir rip)
                     (num
                        (WordImpl.wplus
                           (regset_get_num (regset_replace (regToregset σ1.(reg)) (ir rdst) (num (wsecond 64 rvsome rv))) (ir rip))
                           (WordImpl.from_nat 64 11))));
                           mem := PhysMemTomem (memToPhysMem σ1.(mem)) |} ).
  {
    rewrite H0 .
    done.
  }

  
  destruct H2 as [Hreg [Hmem Hstateeq]].
  rewrite Hstateeq.
  rewrite pmemTomem in Hmem.


  unfold x64h_interp.
  rewrite <- (regset_includes_2_n σ1.(reg) rip rdst iv (wsecond 64 rvsome rv)  11);last by done.
  iFrame "Hx64h".
  
     
  iSplitL "Hmem".
  {
    rewrite pmemTomem .
    iFrame.
  }
    iApply "Hpost".
  iNext.
  unfold P'.
  iFrame. 

  done.
Qed.

End mov_reg64_imm64.
