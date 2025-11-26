(*
---------------------------------------------------------------------------------
| Title: wpd_mov_ctl_reg64_modal.v                                               |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |   
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| ASM-Signature: mov cr3 reg64                                                   |
| Desc: This file includes the proof rule for updating the cr3 register          |
| uses address space modality                                                    |
| This rule is used in pte_switch_addrspace.v                                    |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
|  wpd_mov_ctl_reg64_modal.v  uses modal address space specfication              
|                                                                                |
-------------------------------------------------------------------------------
 *)
From iris.algebra Require Import excl_auth .
From x64iris Require Import current_axioms addr_reg notation machine_lemmas machine_defs machine_base x64semantics wp_state_interp gen_addrspace addrspace gen_global_addrspaces gen_reg gen_mem reg_rules  phys_mem_pointsto wp_hoare_d  virtual_pointsto pointwise.


From x64iris Require Import  modal_virt vprop .
From x64iris Require Import wp_seq wp_skip.
From AMD64 Require Import Word Instructions.
Require Import List.
Require Import AMD64.PhysMem.

Section wpd_modal_ctl_reg.
 Context `{!heapG Σ} `{!addrspaceG Σ} `{!MaddrspaceG Σ}  .
 
 Definition w0_12 : WordImpl.word 12 := WordImpl.zero 12.
 Definition w2_52 := WordImpl.one 52.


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



 Definition Pctl r (rv:word 64)  q : vProp Σ :=
   (ir r) ↦ᵣ{q} (num rv) .

   Definition Pctl' r (rv:word 64)  q : vProp Σ :=
   (ir r) ↦ᵣ{q} (num rv) .
  

Lemma wpd_mov_ctl_reg64_modal s E es    r (iv  rv:word 64)  (cr3val:word 64)   Pcurrent_space Pother_space  q :   
  wpd_def  es s E ( (lp_virtmem_def cr3val ( Pcurrent_space)) ∗
                      ( (ir rip) ↦ᵣ (num (WordImpl.wplus iv (WordImpl.from_nat 64 4))) ∗  Pother_space ∗ Pctl'  r rv q  )) rv -∗

      wpd_def (ISeq (ISingleton (movctl (movctl_ctl_reg64 cr3 r))) es) s E
      (  ( Pctl  r rv  q   ∗  (ir rip) ↦ᵣ (num iv) ∗  Pcurrent_space) ∗
           (lp_virtmem_def rv ( Pother_space)) ) cr3val.
   Proof.
    iIntros "HPost".
    unfold wpd_def.
   

    iIntros "%".
    iIntros "[Hcr3val HPre]".

    iDestruct "HPre" as "[HPcurrent  Hmodalother]".
    iDestruct "HPcurrent" as "[ HPctl [Hrip HPcurrentspace]]".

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

       unfold Pctl.

       set grsrc := (ir r ).
     iDestruct "HPctl" as "[HPctl HPctlpure]".     
     iDestruct (exploit_register_regval _ _ grsrc _ _ with "[$]") as "%".

     set gripsrc := (ir rip).
     iDestruct "Hrip" as "[Hripsrc Hrippure]".     
     iDestruct (exploit_register_regval _ _ gripsrc _ _ with "[$]") as "%".
     
     set grdst := (cr cr3).
     iDestruct "Hcr3val" as "[Hcurrentcr3 Hcurrentcr3pure]".
     iDestruct (exploit_register_regval _ _ grdst _ _ with "[$]") as "%".

     
     
     intro_state_interp.

     Check x64h_store_reg_dep.
     iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  grdst (num cr3val) (num rv)
            with "[Hph Hcurrentcr3 ]")
       as "(Hx64h & Hdst)".
     
     {
       auto.
     }
     {
       iFrame.
     }
        iDestruct (exploit_register_regval _ _ grsrc _ _ with "[$]") as "%".

      iDestruct (exploit_register_regval _ _ grdst _ _ with "[$]") as "%".
   
      iDestruct (exploit_register_regval _ _ gripsrc _ _ with "[$]") as "%".
      

     iDestruct "Hx64h" as "[Hx64hmem Hx64hreg ]".
     iMod  (x64h_reg_update_1_dep_1  (<[grdst:=num rv]> σ1.(reg))  (ir rip) _
              (num (WordImpl.wplus iv (WordImpl.from_nat 64 4)) )
             with "[Hripsrc Hx64hreg ]")
       as "(Hx64hreg & Hrsp)".
     {
       subst gripsrc.
       done.
     }
     {
       iFrame.

     }
     
     intro_state_interp.
     
     inv_mem_head_step.
     
     iModIntro. iSplit=> //.
     unfold  exec_step in H6.
     unfold exec_state in H6.
     unfold exec_instr in H6.
     simpl in H6.

     unfold regset_add_rip_nat in H6.
     unfold regset_add_rip in H6.
     unfold regset_set_rip in H6.

     destruct (some_state_eq σ2
                             {|
                               machine_base.cpu := σ1.(machine_base.cpu);
                               reg :=  maptoreg
                  (regset_replace
                     (regset_replace (regToregset σ1.(reg)) (cr cr3) (num (regset_get_num (regToregset σ1.(reg)) (ir r))))
                     (ir rip)
                     (num
                        (WordImpl.wplus
                           (regset_get_num
                              (regset_replace (regToregset σ1.(reg)) (cr cr3)
                                 (num (regset_get_num (regToregset σ1.(reg)) (ir r)))) (ir rip)) 
                           (WordImpl.from_nat 64 4))));
                               mem := PhysMemTomem (memToPhysMem σ1.(mem)) |} ) in H6;first by auto.
     
     
     destruct H8 as [Hreg [Hmem Hstateeq]]. 
     rewrite  Hstateeq.
     rewrite pmemTomem.
     subst grdst.
     subst gripsrc.
     (*rewrite (ireg_lookup_eq (<[cr cr3:=num rv]> σ1.(reg)) rip iv).  
     rewrite  (regset_includes_general_cr σ1 rv cr3).*)
     destruct (ireg_lookup_eq σ1.(reg) r rv);first by auto.
     
     rewrite <- ( reg_includes_with_ir_nested σ1.(reg)  (cr cr3) (ir rip) rv (WordImpl.from_nat 64 4)).

     iFrame.
     iSplitL "Hx64hreg".
     {
       destruct (ireg_lookup_eq (<[cr cr3:=num rv]> σ1.(reg)) rip iv);first by auto.
       iFrame.
     }
    
    iApply "HPost";last first.

    
     {
       iNext.
       unfold lp_virtmem_def.
       iFrame "Hdst".
       iFrame "Hmodalother".
       iFrame "Hrsp".
       iFrame "HPcurrentspace".
       unfold Pctl'.
       iFrame "HPctl".
       done.
    }
    done.    
   Qed.



End  wpd_modal_ctl_reg.
