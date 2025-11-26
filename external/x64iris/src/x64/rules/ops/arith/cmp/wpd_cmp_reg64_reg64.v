(*
---------------------------------------------------------------------------------
| Title: wpd_cmp_reg64_reg64.v                                                   |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |                                                                       
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| ASM-Signature: cmp reg64 reg64                                                 |
| Desc: This file proves the compare instructino which subs two registers values |
| and sets the zero flag accordingly                                             |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
| wpd_cmp_reg64_reg64.v  sets the zero flags base on the subtraction between     |
| register value                                                                 |
|                                                                                |
-------------------------------------------------------------------------------
 *)
From x64iris Require Import current_axioms machine_defs machine_lemmas notation x64semantics wp_state_interp  gen_reg gen_mem gen_flagset reg_rules mem_rules wp_hoare_d  phys_mem_pointsto wp_seq   pointwise vprop  .
From AMD64 Require Import Word Instructions.
Require Import Setoid ListSet.
Require Import Coq.Init.Logic.
                                
Section wpd_cmp_reg64_reg64.
  Context `{!heapG Σ}

    `{!gen_flagGS flags nat Σ}. 

  
  Definition Pflag_applied_pre (w:word 64) b  : vProp  Σ :=
    (⌜( arith_flags.ZF  (arith_flags.res_overflow_to_flags w b ) ) ⌝) ∗ 
                                                                                                                                               
                                                                                                                                               
  (⌜ ( arith_flags.OF  (arith_flags.res_overflow_to_flags w b)  ) ⌝) ∗


   (⌜( arith_flags.SF  (arith_flags.res_overflow_to_flags w b)  )⌝) ∗


    (⌜( arith_flags.PF  (arith_flags.res_overflow_to_flags w b) ) ⌝).


  Definition Pflag_applied_old (w:word 64) b flagslist : vProp  Σ :=

     (⌜ (arith_flags.ZF  (arith_flags.res_overflow_to_flags w b) = true  ∧ flags_set_contains flagslist ZF)  ∨ (arith_flags.ZF  (arith_flags.res_overflow_to_flags w b) = false  ∧ ¬ flags_set_contains flagslist ZF) ⌝) ∗ 
       (⌜ (arith_flags.OF  (arith_flags.res_overflow_to_flags w b) = true  ∧ flags_set_contains flagslist OF)  ∨ (arith_flags.OF  (arith_flags.res_overflow_to_flags w b) = false  ∧ ¬ flags_set_contains flagslist OF) ⌝) ∗
       (⌜ (arith_flags.SF  (arith_flags.res_overflow_to_flags w b) = true  ∧ flags_set_contains flagslist SF)  ∨ (arith_flags.SF  (arith_flags.res_overflow_to_flags w b) = false  ∧ ¬ flags_set_contains flagslist SF) ⌝) ∗
       (⌜ (arith_flags.PF  (arith_flags.res_overflow_to_flags w b) = true  ∧ flags_set_contains flagslist PF)  ∨ (arith_flags.PF  (arith_flags.res_overflow_to_flags w b) = false  ∧ ¬ flags_set_contains flagslist PF) ⌝).

    Definition Pflag_applied (w:word 64) b (*flagslist*) : vProp  Σ :=
     (⌜ (arith_flags.ZF  (arith_flags.res_overflow_to_flags w b) = true   ∨ arith_flags.ZF  (arith_flags.res_overflow_to_flags w b) = false )⌝) ∗ 
       (⌜ (arith_flags.OF  (arith_flags.res_overflow_to_flags w b) = true  ∨ arith_flags.OF  (arith_flags.res_overflow_to_flags w b) = false ) ⌝) ∗
       (⌜ (arith_flags.SF  (arith_flags.res_overflow_to_flags w b) = true  ∨ arith_flags.SF  (arith_flags.res_overflow_to_flags w b) = false ) ⌝) ∗
       (⌜ (arith_flags.PF  (arith_flags.res_overflow_to_flags w b) = true  ∨ arith_flags.PF  (arith_flags.res_overflow_to_flags w b) = false ) ⌝).

    Print arith_flags.res_overflow_to_flags.
    Print arith_flags.result.
  (*  Definition Parith_applied_0 (rv mv:word 64) flagslist : vProp  Σ :=      
  ⌜   (wordToN rv + wordToN (^~ mv))%N  = 0%N  ⌝ ∗ Pflag_applied (wzero' 64) false  flagslist .

    Definition Parith_applied_N (rv mv:word 64) flagslist : vProp  Σ :=
      ∃ p w b,
      ⌜ (wordToN rv + wordToN (^~ mv))%N  = N.pos p ∧ ( (w,b) = posToWord_overflow 64 p) ⌝ ∗ Pflag_applied w b flagslist.
   *)
    (*
       gen_flag_interp_v flagsmap ∗
       Pflags_random (DfracOwn 1)

     *)
     Definition Parith_applied_0_pre (rv mv:word 64) (*flagslist*) : vProp  Σ :=
      
  ⌜   (wordToN rv + wordToN (^~ mv))%N  = 0%N  ⌝ (*flagslist*) .

    Definition Parith_applied_N_pre (rv mv:word 64) (*flagslist *): vProp  Σ :=
      ∃ p w b,

        ⌜ (wordToN rv + wordToN (^~ mv))%N  = N.pos p ∧ ( (w,b) = posToWord_overflow 64 p) ⌝ .
    
    Definition P raddr r  mv  rv iv   flagslist flagsmap P_frame : vProp Σ :=
      (
        (ir rip)  ↦ᵣ (num iv) ∗
        (ir raddr)  ↦ᵣ ( num mv) ∗
        (fl rflags)  ↦ᵣ (flg flagslist) ∗
        (∃ bzf, gen_flag_interp_v flagsmap ∗ flag_mapsto_def_v ZF (DfracOwn 1) bzf) ∗ (*( ( Parith_applied_N_pre rv mv(* flagslist*)) ∨ ( Parith_applied_0_pre rv mv (*flagslist*))) ∗*)
      (ir r )  ↦ᵣ (num rv) ∗ 
       P_frame  
   )%I.

    (** *set applied  *)
    
    Definition set_ZF_applied flagslist := set_union flagseq_dec [ZF]  flagslist .
    Definition set_PF_applied flagslist := set_diff flagseq_dec  flagslist [PF].
    Definition set_OF_applied flagslist := set_diff flagseq_dec  flagslist [OF].
    Definition set_SF_applied flagslist := set_union flagseq_dec [SF]  flagslist .
    Definition set_flags_applied flagslist :=  set_SF_applied (set_PF_applied (set_OF_applied (set_ZF_applied flagslist) )).
    
    Definition P'  raddr r (rv :word 64)  (mv:word 64) (iv:word 64) flagsmap   P_frame : vProp Σ :=
      (
        ∃ (flaglistpost:flags_set) ,
          (ir rip)  ↦ᵣ (num (WordImpl.wplus iv (WordImpl.from_nat 64 3))) ∗
            (ir raddr)  ↦ᵣ (num mv) ∗ 
            (fl rflags)  ↦ᵣ (flg  flaglistpost ) ∗
             (ir r )  ↦ᵣ (num rv) ∗ 
          (*( ( Parith_applied_N mv (WordImpl.concat (WordImpl.zero 32) imm) (set_flags_applied flagslist) ∨
              ( Parith_applied_0 mv (WordImpl.concat (WordImpl.zero 32) imm) (set_flags_applied flagslist)))) ∗*)

    (
    ( ⌜ ∃ p, (wordToN rv + wordToN (^~ mv))%N = N.pos p  ⌝  ∗ ⌜ (<[ZF:=0]>flagsmap) !! ZF = Some 0 ⌝ ∗ gen_flag_interp_v (<[ZF:=0]>flagsmap) ∗ flag_mapsto_def_v ZF (DfracOwn 1) 0)  ∨
       ( ⌜  (wordToN rv + wordToN (^~ mv))%N =  0%N  ⌝ ∗ ⌜ (<[ZF:= (S 0)]>flagsmap) !! ZF = Some (S 0) ⌝ ∗ gen_flag_interp_v (<[ZF:=(S 0)]>flagsmap) ∗ flag_mapsto_def_v ZF (DfracOwn 1) (S 0)) ) ∗ 
       P_frame  
   )%I.
  
    Definition qone := 1%Qp.
    Print mov_mem64_imm32.
    Lemma wpd_cmp_reg64_reg64 s E es raddr r flagslist flagsmap  (mv rv iv :word 64)   (cr3val:word 64)  P_frame:
      
     
      wpd_def es  s E ( P'  raddr r rv mv iv flagsmap P_frame ) cr3val -∗  
          wpd_def (ISeq (ISingleton (cmp (arith_reg64_reg64 r raddr))) es) s E ( P  raddr r mv  rv iv flagslist flagsmap  P_frame) cr3val.
  Proof.

    iIntros  "Hpost".    
    
    iDestruct ("Hpost" with "[% //]") as "Hpost".
    
    iIntros (HT) "Hpre".
    unfold P.
    iDestruct "Hpre" as  "[Hcr3 [Hrip [Hraddr  [Hflagslist  [Hflags [Hr  HPframe]]]]]]".
    

    (*   iDestruct "Hoverflow" as "[ HoverflowN  | Hoverflow0 ]".
       {

         iDestruct "HoverflowN" as (p w b) "[% %]".
         rename H into Hoverflow.
         rename H0 into HNpos.
         unfold Pflag_applied_pre.*)
         (*
         iDestruct "HflagsNapplied" as "[% [%  [% % ]]]".
         rename H into Hzf. rename H0 into Hof . rename H1 into Hsf.  rename H2 into Hpf.
         *)
         
        iApply wp_seq; try solve[intro Hbad; inversion Hbad].
         
         iApply wp_lift_atomic_head_step_no_fork; first done.
         iIntros (σ1 ns κ κs n) "Hstate". iModIntro. iSplit.
         {

              iDestruct "Hflagslist" as "[Hflagslist Hflagslistpure]".   
         iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
         
         
         iDestruct "Hcr3" as "[Hcr3 Hcr3pure]".
         iDestruct (exploit_register_regval _ _ (cr cr3) _ _ with "[$]") as "%".
         
         iDestruct "Hr" as "[Hr Hrpure]".
         iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
         
         iDestruct "Hrip" as "[Hrip Hrippure]".
         iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
         
         iDestruct "Hraddr" as "[Hraddr Hraddrpure]".
         iDestruct (exploit_register_regval _ _ (ir raddr) _ _ with "[$]") as "%".
                 
           intro_state_interp.
             iPureIntro. red.
    (*head_reducible.*)

    (* ∀ (σ : machine_base.state) (i : instr) (σ' : machine_base.state), σ' = exec_step i σ → lang.head_step (ISingleton i) σ [[]]%V (skip)%E σ' [[]]%V *)

    destruct (ireg_lookup_eq σ1.(reg) r rv);first by auto.
    destruct (ireg_lookup_eq σ1.(reg) raddr mv);first by auto.
    unfold NToWord_overflow.
    destruct (wordToN rv + wordToN (^~ mv))%N eqn:Hzeroeqn.
    
   {
      
     
    (*head_reducible.*)
    assert (Hnew :  Some   {|
      machine_base.cpu := σ1.(machine_base.cpu);
      reg := maptoreg
               (regset_add_rip_nat
                  (regset_replace (regToregset σ1.(reg)) (fl rflags)
                     (regset_get
                        (regset_replace (apply_arith_flags (regToregset σ1.(reg)) {| arith_flags.ZF := true; arith_flags.OF := false; arith_flags.PF := true; arith_flags.SF := false |}) (ir r)
                           (num WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0)) (fl rflags))) 3);
                        mem := PhysMemTomem (memToPhysMem σ1.(mem)) |} = exec_step (cmp (arith_reg64_reg64 r raddr)) σ1).
    {
      
     
    unfold exec_step.

    unfold exec_state.
    unfold exec_instr.
    unfold cmp_instr.
    unfold arith_instr.
    unfold arith_instr_new.
    unfold arith_instr.
    unfold reg_reg.
    unfold wminus_check.
    unfold wplus_check.
    unfold wordBin_check.
    unfold bind at 3.
     destruct (ireg_lookup_eq σ1.(reg) r rv);first by auto.
     destruct (ireg_lookup_eq σ1.(reg) raddr mv);first by auto.
     destruct (creg_lookup_eq σ1.(reg) cr3 cr3val);first by auto.
     destruct (flaglist_lookup_eq σ1.(reg)  flagslist); first by auto.
      

    unfold regset_get_num. unfold regToregset. unfold regset_get. unfold regset_replace.
    simpl.
    unfold sret.
    
         unfold bind at 2.
     simpl.
     
     unfold bind at 1.
  
    simpl.

    unfold NToWord_overflow.
    rewrite Hzeroeqn.
    simpl.
    done.
    }

   exists []. exists ISkip. exists {|
           machine_base.cpu := σ1.(machine_base.cpu);
           reg := maptoreg
                    (regset_add_rip_nat
                       (regset_replace (regToregset σ1.(reg)) (fl rflags)
                          (regset_get
                             (regset_replace (apply_arith_flags (regToregset σ1.(reg)) {| arith_flags.ZF := true; arith_flags.OF := false; arith_flags.PF := true; arith_flags.SF := false |}) (ir r)
                                (num WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0)) (fl rflags))) 3);
           mem := PhysMemTomem (memToPhysMem σ1.(mem)) |}. exists []. constructor. assumption.
     }

       {
      
     
         (*head_reducible.*)
         destruct  (posToWord_overflow 64 p) eqn:Hoverflow.
         {
           
           assert (Hnew :  Some   {|
                               machine_base.cpu := σ1.(machine_base.cpu);
                               reg := maptoreg (regset_add_rip_nat (<[fl rflags:=match <[ir r:=num w]> (apply_arith_flags σ1.(reg) (arith_flags.res_overflow_to_flags w b)) !! fl rflags with
                                                                                 | Some v => v
                                                                                 | None => num (WordImpl.zero 64)
                                                                                 end]> σ1.(reg)) 3);
                               mem := PhysMemTomem (memToPhysMem σ1.(mem)) |} = exec_step (cmp (arith_reg64_reg64 r raddr)) σ1).
           
           
           
           unfold exec_step.
           
           unfold exec_state.
           unfold exec_instr.
           unfold cmp_instr.
           unfold arith_instr.
           unfold arith_instr_new.
           unfold arith_instr.
           unfold reg_reg.
           unfold wminus_check.
           unfold wplus_check.
           unfold wordBin_check.
           unfold bind at 3.
           destruct (ireg_lookup_eq σ1.(reg) r rv);first by auto.
           destruct (ireg_lookup_eq σ1.(reg) raddr mv);first by auto.
           destruct (creg_lookup_eq σ1.(reg) cr3 cr3val);first by auto.
           destruct (flaglist_lookup_eq σ1.(reg)  flagslist); first by auto.
           
           
           unfold regset_get_num. unfold regToregset. unfold regset_get. unfold regset_replace.
           simpl.
           unfold sret.
           unfold bind at 2.
           simpl.
           
           unfold bind at 1.
           
           simpl.
           
           unfold NToWord_overflow.
           
           rewrite  Hzeroeqn.
           rewrite Hoverflow.
           simpl.
           done.
           exists []. exists ISkip. exists {|
               machine_base.cpu := σ1.(machine_base.cpu);
               reg := maptoreg (regset_add_rip_nat (<[fl rflags:=match <[ir r:=num w]> (apply_arith_flags σ1.(reg) (arith_flags.res_overflow_to_flags w b)) !! fl rflags with
                                                                 | Some v => v
                                                             | None => num (WordImpl.zero 64)
                                                                 end]> σ1.(reg)) 3);
               mem := PhysMemTomem (memToPhysMem σ1.(mem)) |}. exists []. constructor. assumption.
         }

         
     }
         }

         (**  *reducibility ends  *)
         
         unfold wtable_mapsto. 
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
         
         
         
         
         iDestruct "Hflagslist" as "[Hflagslist Hflagslistpure]".   
         iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
         
         
         iDestruct "Hcr3" as "[Hcr3 Hcr3pure]".
         iDestruct (exploit_register_regval _ _ (cr cr3) _ _ with "[$]") as "%".
         
         iDestruct "Hr" as "[Hr Hrpure]".
         iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
         
         iDestruct "Hrip" as "[Hrip Hrippure]".
         iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
         
         iDestruct "Hraddr" as "[Hraddr Hraddrpure]".
         iDestruct (exploit_register_regval _ _ (ir raddr) _ _ with "[$]") as "%".
         
         rename H3 into Hrdlookup.
         rename H into Hrflagslookup.
         rename H0 into Hcr3lookup.
         rename H1 into Hraddrlookup.
         rename H2 into Hriplookup .
         
       
         
 
         inv_mem_head_step.
  


         rename H into H0.
         unfold  exec_step in H0.
         unfold exec_state in H0.
         simpl in H0.
         
         unfold exec_step in H0.
         unfold exec_step in H0.
         unfold exec_instr in H0.
         unfold mov_instr in H0.
         unfold move_arith in H0.
         unfold cmp_instr in H0.
         
         unfold arith_instr in H0.
         unfold arith_instr_new in H0.
         unfold arith_instr in H0.
         
         unfold reg_reg in H0.
        
        
         iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
         
         set grcr3 := (cr cr3).
         
         iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
         
         iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
         
         iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
         iDestruct (exploit_register_regval _ _ (ir raddr) _ _ with "[$]") as "%".
         
         rename H4 into Hrdlookup_.
         rename H into Hrflagslookup_.
         rename H2 into Hriplookup_.
         rename H1 into Hcr3lookup_.
         rename H3 into Hraddrlookup_.
         
         
         destruct (ireg_lookup_eq σ1.(reg) r rv);first by auto.
         destruct (ireg_lookup_eq σ1.(reg) raddr mv);first by auto.
         unfold wminus_check in H0.
         unfold wplus_check in H0.
         unfold wordBin_check in H0.
         unfold NToWord_overflow in H0.
         iDestruct "Hflags" as (bzf) "[Hflags Hzf]".
         iDestruct (exploit_flag_mapsto_non_drop_v flagsmap ZF (DfracOwn 1) bzf with "[ Hflags]") as "Hflagsofzf".
         {
           iFrame.
         }
         iSpecialize ("Hflagsofzf" with "Hzf").
         iDestruct "Hflagsofzf" as "[#Hzfp[ Hflags Hzf]]".
        
         destruct(bzf) eqn:Hbzfeqn.

         {
           
         destruct (wordToN rv + wordToN (^~ mv))%N eqn:Haddcheck.
         (*destruct (wordBin_check N.add rv (^~ mv))*)
         
          2:{
            
          unfold reg_reg in H0.
          simpl in H0.
                     
          unfold apply_arith_flags in H0.
          destruct (posToWord_overflow 64 p ) eqn:Hp .
          destruct ( arith_flags.ZF  (arith_flags.res_overflow_to_flags w b )) eqn :Hzf.
          {
   
             destruct ( arith_flags.OF ((arith_flags.res_overflow_to_flags w b)  )) eqn :Hof.
             {
               destruct ( arith_flags.PF  (arith_flags.res_overflow_to_flags w b)) eqn :Hpf.
               
               {
                 
                 destruct ( arith_flags.SF  (arith_flags.res_overflow_to_flags w b) ) eqn :Hsf.
                 {
               
                   iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (fl rflags)  (flg flagslist) (flg (flags_set_add flagslist ZF))
                          with "[Hph Hflagslist]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated.
                   rename H1 into Hcr3lookupzfupdated.
                   rename H2 into Hriplookupzfupdated.
                   rename H3 into Hrlookupupdated.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))  (mem σ1)  (fl rflags)  (flg (flags_set_add flagslist ZF)) (flg (flags_set_add  (flags_set_add flagslist ZF) OF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   rename H into Hrflagslookupzfupdated'.
                   rename H1 into Hcr3lookupzfupdated'.
                   rename H2 into Hriplookupzfupdated'.
                   rename H3 into Hrlookupupdated'.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))  (mem σ1)  (fl rflags)  (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                           (flg (flags_set_add (flags_set_add  (flags_set_add flagslist ZF) OF) PF ))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
                   rename H into Hrflagslookupzfupdated''.
                   rename H1 into Hcr3lookupzfupdated''.
                   rename H2 into Hriplookupzfupdated''.
                   rename H3 into Hrlookupupdated''.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_add (flags_set_add  (flags_set_add flagslist ZF) OF) PF ))
                           (flg (flags_set_add (flags_set_add (flags_set_add  (flags_set_add flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.

                   
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }

                   
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            0
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }
                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hzflookup [Hflagsmapauth Hfla]]".
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.
                     
                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     (*rewrite Hzf in H0.*)
                     
                     
                     
                     unfold regset_set_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (flags_set_add flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_add flagslist ZF) OF))) (flags_set_add (flags_set_add flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_add flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)))
                                 (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) );first by auto.
                     
                     

                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_add flagslist ZF)
                                                     (flags_set_add (flags_set_add flagslist ZF) OF)
                                                     (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)
                                                     (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in H0.
                     (*
                     iMod  (x64h_store_reg_dep
                              ( (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]>
                                    (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                              (mem σ1)  (ir rip)
                              (num iv)
                              (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                             with "[Hph' Hrip ]")
                       as "(Hph' & Hripdst)".
                     {
                       auto.
                       
                     }
                     {
                       iFrame.
                     }
*)
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                         (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                         (flg (flags_set_add flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF).
                           (*iExists  (<[ZF:=1]> flagsmap).*)

                           (*iExists (arith_flags.Build_result true true  true true). *)
                           iFrame.
                           
                           iSplitR.
                           {
                             
                             done.

                           }
                           iSplitR.
                           {
                             
                             done.

                           }
                           
                           
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
(*                 
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               left.
               done.
             }
             split.
             {
               left.
               done.
             }
             split.
             {
               left.
               done.
             }
             left.
             done.
           }*)
                           
    }
                 {
               
                   iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (fl rflags)  (flg flagslist) (flg (flags_set_add flagslist ZF))
                          with "[Hph Hflagslist]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated.
                   rename H1 into Hcr3lookupzfupdated.
                   rename H2 into Hriplookupzfupdated.
                   rename H3 into Hrlookupupdated.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))  (mem σ1)  (fl rflags)  (flg (flags_set_add flagslist ZF)) (flg (flags_set_add  (flags_set_add flagslist ZF) OF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   rename H into Hrflagslookupzfupdated'.
                   rename H1 into Hcr3lookupzfupdated'.
                   rename H2 into Hriplookupzfupdated'.
                   rename H3 into Hrlookupupdated'.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))  (mem σ1)  (fl rflags)  (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                           (flg (flags_set_add (flags_set_add  (flags_set_add flagslist ZF) OF) PF ))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
                   rename H into Hrflagslookupzfupdated''.
                   rename H1 into Hcr3lookupzfupdated''.
                   rename H2 into Hriplookupzfupdated''.
                   rename H3 into Hrlookupupdated''.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_add (flags_set_add  (flags_set_add flagslist ZF) OF) PF ))
                           (flg (flags_set_remove (flags_set_add (flags_set_add  (flags_set_add flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }


                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            0
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }
                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hzflookup [Hflagsmapauth Hfla]]".
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.


                   
                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.
                     *)
                     
                     unfold regset_set_flag in H0.
                     unfold regset_clear_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (flags_set_add flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_add flagslist ZF) OF))) (flags_set_add (flags_set_add flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_add flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)))
                                 (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_add flagslist ZF)
                                                     (flags_set_add (flags_set_add flagslist ZF) OF)
                                                     (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)
                                                     (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in H0.
                     (*
                     iMod  (x64h_store_reg_dep
                              ( (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]>
                                    (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                              (mem σ1)  (ir rip)
                              (num iv)
                              (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                             with "[Hph' Hrip ]")
                       as "(Hph' & Hripdst)".
                     {
                       auto.
                       
                     }
                     {
                       iFrame.
                     }
*)
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                         (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                         (flg (flags_set_add flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF).
                           (*iExists ((<[ZF:=1]> flagsmap)).
                           iExists (arith_flags.Build_result true true  true false). *)
                           (*
                             iSplitL "Hripdst";iFrame.
                           done.
                            *)
                           iFrame.
                           iSplitR.
                           {
                             
                             done.
                           }
                           iSplitR.
                           {
                             
                             done.
                           }
                           
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               left.
               done.
             }
             split.
             {
               left.
               done.
             }
             split.
             {
               right.
               done.
             }
             left.
             done.
           }*)
                 }
           }
           {
               
                   iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (fl rflags)  (flg flagslist) (flg (flags_set_add flagslist ZF))
                          with "[Hph Hflagslist]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated.
                   rename H1 into Hcr3lookupzfupdated.
                   rename H2 into Hriplookupzfupdated.
                   rename H3 into Hrlookupupdated.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))  (mem σ1)  (fl rflags)  (flg (flags_set_add flagslist ZF)) (flg (flags_set_add  (flags_set_add flagslist ZF) OF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   rename H into Hrflagslookupzfupdated'.
                   rename H1 into Hcr3lookupzfupdated'.
                   rename H2 into Hriplookupzfupdated'.
                   rename H3 into Hrlookupupdated'.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))  (mem σ1)  (fl rflags)  (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                           (flg (flags_set_remove (flags_set_add  (flags_set_add flagslist ZF) OF) PF ))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
                   rename H into Hrflagslookupzfupdated''.
                   rename H1 into Hcr3lookupzfupdated''.
                   rename H2 into Hriplookupzfupdated''.
                   rename H3 into Hrlookupupdated''.

                   destruct ( arith_flags.SF  (arith_flags.res_overflow_to_flags w b ) ) eqn :Hsf.
                   {
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_remove (flags_set_add  (flags_set_add flagslist ZF) OF) PF ))
                           (flg (flags_set_add (flags_set_remove (flags_set_add  (flags_set_add flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }
                     (*iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            0
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }
                   

                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.

                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   
                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.*)
                     
                     
                     unfold regset_set_flag in H0.
                     unfold regset_clear_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (flags_set_add flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_add flagslist ZF) OF))) (flags_set_add (flags_set_add flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_add flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)))
                                 (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_add flagslist ZF)
                                                     (flags_set_add (flags_set_add flagslist ZF) OF)
                                                     (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)
                                                     (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in H0.
                   
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                         (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                         (flg (flags_set_add flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           iSplitR.
                           {
                             done.
                           }
                           iExists (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF).
                           (*iExists (<[ZF:=1]>flagsmap).
                           iExists (arith_flags.Build_result true true  false true). *)
                           (*iSplitL "Hripdst";iFrame.
                           done.
                            *)
                           iFrame.
                           iSplitR.
                           {
                             
                             done.
                           }
                           iSplitR.
                           {
                             done.

                           }
                           
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               left.
               done.
             }
             split.
             {
               left.
               done.
             }
             split.
             {
               left.
               done.
             }
             right.
             done.
           }*)
    }
                   {
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_remove (flags_set_add  (flags_set_add flagslist ZF) OF) PF ))
                           (flg (flags_set_remove (flags_set_remove (flags_set_add  (flags_set_add flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }

                      (*iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   
                  iMod  (gen_flag_update'
                            flagsmap  ZF
                            0
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }

                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }

                   

                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.

                  iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   
                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.
                     
  *)                   
                     unfold regset_set_flag in H0.
                     unfold regset_clear_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (flags_set_add flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_add flagslist ZF) OF))) (flags_set_add (flags_set_add flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_add flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)))
                                 (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_add flagslist ZF)
                                                     (flags_set_add (flags_set_add flagslist ZF) OF)
                                                     (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)
                                                     (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in H0.
                   
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                         (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                         (flg (flags_set_add flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF).
                          (* iExists (<[ZF:=1]>flagsmap).
                           iExists (arith_flags.Build_result true true  false false). *)
                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                           
                           iSplitR.
                           {
                             
                             done.
                           }
                            *)
                           iFrame.
                           iSplitR.
                           {
                             done.
                           }
                           iSplitR.
                           {
                             done.
                           }
                           
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               left.
               done.
             }
             split.
             {
               left.
               done.
             }
             split.
             {
               right.
               done.
             }
             right.
             done.
           }*)
    }  
              }
             }
             {
               destruct ( arith_flags.PF  (arith_flags.res_overflow_to_flags w b ) ) eqn :Hpf.
               {
                 
                 destruct ( arith_flags.SF  (arith_flags.res_overflow_to_flags w b ) ) eqn :Hsf.
                 {
               
                   iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (fl rflags)  (flg flagslist) (flg (flags_set_add flagslist ZF))
                          with "[Hph Hflagslist]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated.
                   rename H1 into Hcr3lookupzfupdated.
                   rename H2 into Hriplookupzfupdated.
                   rename H3 into Hrlookupupdated.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))  (mem σ1)  (fl rflags)  (flg (flags_set_add flagslist ZF)) (flg (flags_set_remove  (flags_set_add flagslist ZF) OF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   rename H into Hrflagslookupzfupdated'.
                   rename H1 into Hcr3lookupzfupdated'.
                   rename H2 into Hriplookupzfupdated'.
                   rename H3 into Hrlookupupdated'.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))  (mem σ1)  (fl rflags)  (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                           (flg (flags_set_add (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
                   rename H into Hrflagslookupzfupdated''.
                   rename H1 into Hcr3lookupzfupdated''.
                   rename H2 into Hriplookupzfupdated''.
                   rename H3 into Hrlookupupdated''.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_add (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ))
                           (flg (flags_set_add (flags_set_add (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }

                   (*iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            0
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }

                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.

                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   
                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     
                    (*rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.
                     rewrite  Hsf in H0.*)
                     
                     unfold regset_clear_flag in H0.
                     unfold regset_set_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (flags_set_add flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (flags_set_remove (flags_set_add flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)))
                                 (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_add flagslist ZF)
                                                     (flags_set_remove (flags_set_add flagslist ZF) OF)
                                                     (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)
                                                     (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in H0.

                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                         (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                         (flg (flags_set_add flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove(flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF).
                         (*  iExists (<[ZF:=1]>flagsmap).
                           iExists (arith_flags.Build_result true false  true true). *)
                           
                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                           
                           iSplitR.
                           {
                             
                             done.
                           }
                            *)
                           iFrame.
                           iSplitR.
                           {
                             done.
                           }
                           iSplitR.
                           {
                             done.
                           }
                           
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               left.
               done.
             }
             split.
             {
               right.
               done.
             }
             split.
             {
               left.
               done.
             }
             left.
             done.
           }*)
    }
                 {
               
                   iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (fl rflags)  (flg flagslist) (flg (flags_set_add flagslist ZF))
                          with "[Hph Hflagslist]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated.
                   rename H1 into Hcr3lookupzfupdated.
                   rename H2 into Hriplookupzfupdated.
                   rename H3 into Hrlookupupdated.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))  (mem σ1)  (fl rflags)  (flg (flags_set_add flagslist ZF)) (flg (flags_set_remove  (flags_set_add flagslist ZF) OF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   rename H into Hrflagslookupzfupdated'.
                   rename H1 into Hcr3lookupzfupdated'.
                   rename H2 into Hriplookupzfupdated'.
                   rename H3 into Hrlookupupdated'.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))  (mem σ1)  (fl rflags)  (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                           (flg (flags_set_add (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }

                     (*iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            0
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }

                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
                   rename H into Hrflagslookupzfupdated''.
                   rename H1 into Hcr3lookupzfupdated''.
                   rename H2 into Hriplookupzfupdated''.
                   rename H3 into Hrlookupupdated''.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_add (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ))
                           (flg (flags_set_remove (flags_set_add (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }


                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.

                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.*)
                     
                     
                     unfold regset_set_flag in H0.
                     unfold regset_clear_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (flags_set_add flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (flags_set_remove (flags_set_add flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)))
                                 (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_add flagslist ZF)
                                                     (flags_set_remove (flags_set_add flagslist ZF) OF)
                                                     (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)
                                                     (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in H0.
                     (*
                     iMod  (x64h_store_reg_dep
                              ( (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]>
                                    (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                              (mem σ1)  (ir rip)
                              (num iv)
                              (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                             with "[Hph' Hrip ]")
                       as "(Hph' & Hripdst)".
                     {
                       auto.
                       
                     }
                     {
                       iFrame.
                     }
*)
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                         (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                         (flg (flags_set_add flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF).
                        (*   iExists (<[ZF := 1]> flagsmap).
                           iExists (arith_flags.Build_result true false  true false). *)
                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                            *)
                           iFrame.
                           iSplitR.
                           {
                             
                             done.
                           }
                           iSplitR.
                           {
                             done.
                           }
                           
                           
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               left.
               done.
             }
             split.
             {
               right.
               done.
             }
             split.
             {
               right.
               done.
             }
             left.
             done.
           }*)
                 }
           }
               {
               
                   iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (fl rflags)  (flg flagslist) (flg (flags_set_add flagslist ZF))
                          with "[Hph Hflagslist]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated.
                   rename H1 into Hcr3lookupzfupdated.
                   rename H2 into Hriplookupzfupdated.
                   rename H3 into Hrlookupupdated.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))  (mem σ1)  (fl rflags)  (flg (flags_set_add flagslist ZF)) (flg (flags_set_remove  (flags_set_add flagslist ZF) OF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   rename H into Hrflagslookupzfupdated'.
                   rename H1 into Hcr3lookupzfupdated'.
                   rename H2 into Hriplookupzfupdated'.
                   rename H3 into Hrlookupupdated'.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))  (mem σ1)  (fl rflags)  (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                           (flg (flags_set_remove (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
                   rename H into Hrflagslookupzfupdated''.
                   rename H1 into Hcr3lookupzfupdated''.
                   rename H2 into Hriplookupzfupdated''.
                   rename H3 into Hrlookupupdated''.

                   destruct ( arith_flags.SF  (arith_flags.res_overflow_to_flags w b ) ) eqn :Hsf.
                   {
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_remove (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ))
                           (flg (flags_set_add (flags_set_remove (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }


                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.

                    (*iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            0
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }


                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   
                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.*)
                     
                     
                     unfold regset_set_flag in H0.
                     unfold regset_clear_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (flags_set_add flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (flags_set_remove (flags_set_add flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)))
                                 (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_add flagslist ZF)
                                                     (flags_set_remove (flags_set_add flagslist ZF) OF)
                                                     (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)
                                                     (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in H0.
                   
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                         (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                         (flg (flags_set_add flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF).
                        (*   iExists (<[ZF:=1]>flagsmap).
                           iExists (arith_flags.Build_result true false  false true). *)
                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                            *)
                           iFrame.
                           iSplitR.
                           {
                             
                             done.
                           }
                           iSplitR.
                           {
                             done.
                           }
                           
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               left.
               done.
             }
             split.
             {
               right.
               done.
             }
             split.
             {
               left.
               done.
             }
             right.
             done.
           }*)
    }
                   {
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_remove (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ))
                           (flg (flags_set_remove (flags_set_remove (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }


                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.

                   (*iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            0
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }


                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.
                     *)
                     
                     unfold regset_set_flag in H0.
                     unfold regset_clear_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (flags_set_add flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (flags_set_remove (flags_set_add flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)))
                                 (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_add flagslist ZF)
                                                     (flags_set_remove (flags_set_add flagslist ZF) OF)
                                                     (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)
                                                     (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in H0.
                   
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                         (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                         (flg (flags_set_add flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove(flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF).
                         (*  iExists (<[ZF:=1]>flagsmap).
                           iExists (arith_flags.Build_result true false  false false). *)
                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                            *)
                           iFrame.
                           iSplitR.
                           {
                             
                             done.
                           }
                           iSplitR.
                           {
                             done.
                           }
                           
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           (*
                           iLeft.
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               left.
               done.
             }
             split.
             {
               right.
               done.
             }
             split.
             {
               right.
               done.
             }
             right.
             done.
           }*)
    }  
              }
              }

           }

           {

             

             destruct ( arith_flags.OF  (arith_flags.res_overflow_to_flags w b ) ) eqn :Hof.
             {
               destruct ( arith_flags.PF  (arith_flags.res_overflow_to_flags w b ) ) eqn :Hpf.
               
               {
                 
                 destruct ( arith_flags.SF  (arith_flags.res_overflow_to_flags w b ) ) eqn :Hsf.
                 {
               
                   iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (fl rflags)  (flg flagslist) (flg (flags_set_remove flagslist ZF))
                          with "[Hph Hflagslist]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated.
                   rename H1 into Hcr3lookupzfupdated.
                   rename H2 into Hriplookupzfupdated.
                   rename H3 into Hrlookupupdated.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))  (mem σ1)  (fl rflags)  (flg (flags_set_remove flagslist ZF)) (flg (flags_set_add  (flags_set_remove flagslist ZF) OF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   rename H into Hrflagslookupzfupdated'.
                   rename H1 into Hcr3lookupzfupdated'.
                   rename H2 into Hriplookupzfupdated'.
                   rename H3 into Hrlookupupdated'.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))  (mem σ1)  (fl rflags)  (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                           (flg (flags_set_add (flags_set_add  (flags_set_remove flagslist ZF) OF) PF ))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
                   rename H into Hrflagslookupzfupdated''.
                   rename H1 into Hcr3lookupzfupdated''.
                   rename H2 into Hriplookupzfupdated''.
                   rename H3 into Hrlookupupdated''.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_add (flags_set_add  (flags_set_remove flagslist ZF) OF) PF ))
                           (flg (flags_set_add (flags_set_add (flags_set_add  (flags_set_remove flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }


                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.

                     (*iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            0
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }

                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   
                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.
                      *)
                     
                     unfold regset_clear_flag in H0.
                     
                     unfold regset_set_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (flags_set_remove flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_remove flagslist ZF) OF))) (flags_set_add (flags_set_remove flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_remove flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)))
                                 (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_remove flagslist ZF)
                                                     (flags_set_add (flags_set_remove flagslist ZF) OF)
                                                     (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)
                                                     (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in H0.
                     (*
                     iMod  (x64h_store_reg_dep
                              ( (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]>
                                    (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                              (mem σ1)  (ir rip)
                              (num iv)
                              (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                             with "[Hph' Hrip ]")
                       as "(Hph' & Hripdst)".
                     {
                       auto.
                       
                     }
                     {
                       iFrame.
                     }
*)
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                         (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                         (flg (flags_set_remove flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF).
                        (*   iExists (<[ZF:=0]> flagsmap).
                           iExists (arith_flags.Build_result false true  true true). *)
                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                            *)
                           iFrame.
                           iSplitR.
                           {
                             
                             done.
                           }
                           iSplitR.
                           {
                             done.
                           }
                           
                             
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               right.
               done.
             }
             split.
             {
               left.
               done.
             }
             split.
             {
               left.
               done.
             }
             left.
             done.
           }*)
    }
                 {
               
                   iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (fl rflags)  (flg flagslist) (flg (flags_set_remove flagslist ZF))
                          with "[Hph Hflagslist]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated.
                   rename H1 into Hcr3lookupzfupdated.
                   rename H2 into Hriplookupzfupdated.
                   rename H3 into Hrlookupupdated.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))  (mem σ1)  (fl rflags)  (flg (flags_set_remove flagslist ZF)) (flg (flags_set_add  (flags_set_remove flagslist ZF) OF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   rename H into Hrflagslookupzfupdated'.
                   rename H1 into Hcr3lookupzfupdated'.
                   rename H2 into Hriplookupzfupdated'.
                   rename H3 into Hrlookupupdated'.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))  (mem σ1)  (fl rflags)  (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                           (flg (flags_set_add (flags_set_add  (flags_set_remove flagslist ZF) OF) PF ))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
                   rename H into Hrflagslookupzfupdated''.
                   rename H1 into Hcr3lookupzfupdated''.
                   rename H2 into Hriplookupzfupdated''.
                   rename H3 into Hrlookupupdated''.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_add (flags_set_add  (flags_set_remove flagslist ZF) OF) PF ))
                           (flg (flags_set_remove (flags_set_add (flags_set_add  (flags_set_remove flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }


                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.

                   (* iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            0
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }

                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.
                     *)
                     
                     unfold regset_set_flag in H0.
                     unfold regset_clear_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (flags_set_remove flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_remove flagslist ZF) OF))) (flags_set_add (flags_set_remove flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_remove flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)))
                                 (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_remove flagslist ZF)
                                                     (flags_set_add (flags_set_remove flagslist ZF) OF)
                                                     (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)
                                                     (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in H0.
                     (*
                     iMod  (x64h_store_reg_dep
                              ( (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]>
                                    (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                              (mem σ1)  (ir rip)
                              (num iv)
                              (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                             with "[Hph' Hrip ]")
                       as "(Hph' & Hripdst)".
                     {
                       auto.
                       
                     }
                     {
                       iFrame.
                     }
*)
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                         (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                         (flg (flags_set_remove flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF).
                         (*  iExists (<[ZF:=0]>flagsmap).
                           iExists (arith_flags.Build_result false true  true false). *)

                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                            *)
                           iFrame.
                           iSplitR.
                           {
                             
                             done.
                           }
                           iSplitR.
                           {
                             done.
                           }
                           
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               right.
               done.
             }
             split.
             {
               left.
               done.
             }
             split.
             {
               right.
               done.
             }
             left.
             done.
           }*)
                 }
           }
           {
               
                   iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (fl rflags)  (flg flagslist) (flg (flags_set_remove flagslist ZF))
                          with "[Hph Hflagslist]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated.
                   rename H1 into Hcr3lookupzfupdated.
                   rename H2 into Hriplookupzfupdated.
                   rename H3 into Hrlookupupdated.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))  (mem σ1)  (fl rflags)  (flg (flags_set_remove flagslist ZF)) (flg (flags_set_add  (flags_set_remove flagslist ZF) OF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   rename H into Hrflagslookupzfupdated'.
                   rename H1 into Hcr3lookupzfupdated'.
                   rename H2 into Hriplookupzfupdated'.
                   rename H3 into Hrlookupupdated'.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))  (mem σ1)  (fl rflags)  (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                           (flg (flags_set_remove (flags_set_add  (flags_set_remove flagslist ZF) OF) PF ))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
                   rename H into Hrflagslookupzfupdated''.
                   rename H1 into Hcr3lookupzfupdated''.
                   rename H2 into Hriplookupzfupdated''.
                   rename H3 into Hrlookupupdated''.

                   destruct ( arith_flags.SF  (arith_flags.res_overflow_to_flags w b ) ) eqn :Hsf.
                   {
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_remove (flags_set_add  (flags_set_remove flagslist ZF) OF) PF ))
                           (flg (flags_set_add (flags_set_remove (flags_set_add  (flags_set_remove flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }


                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.

                    (*iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            0
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }

                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.
                     *)
                     
                     unfold regset_set_flag in H0.
                     unfold regset_clear_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (flags_set_remove flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_remove flagslist ZF) OF))) (flags_set_add (flags_set_remove flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_remove flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)))
                                 (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_remove flagslist ZF)
                                                     (flags_set_add (flags_set_remove flagslist ZF) OF)
                                                     (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)
                                                     (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in H0.
                   
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                         (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                         (flg (flags_set_remove flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF).
                        (*   iExists (<[ZF:=0]>flagsmap).
                           iExists (arith_flags.Build_result false true  false true). *)
                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                            *)
                           iFrame.
                           iSplitR.
                           {
                             
                             done.
                           }
                           iSplitR.
                           {
                             done.
                           }
                           
                           
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               right.
               done.
             }
             split.
             {
               left.
               done.
             }
             split.
             {
               left.
               done.
             }
             right.
             done.
           }*)
    }
                   {
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_remove (flags_set_add  (flags_set_remove flagslist ZF) OF) PF ))
                           (flg (flags_set_remove (flags_set_remove (flags_set_add  (flags_set_remove flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }


                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.

                   (*  iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            0
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }

                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   
                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.
                     *)
                     
                     unfold regset_set_flag in H0.
                     unfold regset_clear_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (flags_set_remove flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_remove flagslist ZF) OF))) (flags_set_add (flags_set_remove flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_remove flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)))
                                 (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_remove flagslist ZF)
                                                     (flags_set_add (flags_set_remove flagslist ZF) OF)
                                                     (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)
                                                     (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in H0.
                   
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                         (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                         (flg (flags_set_remove flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF).
                         (*  iExists (<[ZF:=0]>flagsmap).
                           iExists (arith_flags.Build_result false true  false false). *)
                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                            *)
                           iFrame.
                           iSplitR.
                           {
                             
                             done.
                           }
                           iSplitR.
                           {
                             done.
                           }
                                                      
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               right.
               done.
             }
             split.
             {
               left.
               done.
             }
             split.
             {
               right.
               done.
             }
             right.
             done.
           }*)
    }  
              }
             }
             {
               destruct ( arith_flags.PF  (arith_flags.res_overflow_to_flags w b ) ) eqn :Hpf.
               {
                 
                 destruct ( arith_flags.SF  (arith_flags.res_overflow_to_flags w b ) ) eqn :Hsf.
                 {
               
                   iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (fl rflags)  (flg flagslist) (flg (flags_set_remove flagslist ZF))
                          with "[Hph Hflagslist]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated.
                   rename H1 into Hcr3lookupzfupdated.
                   rename H2 into Hriplookupzfupdated.
                   rename H3 into Hrlookupupdated.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))  (mem σ1)  (fl rflags)  (flg (flags_set_remove flagslist ZF)) (flg (flags_set_remove  (flags_set_remove flagslist ZF) OF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   rename H into Hrflagslookupzfupdated'.
                   rename H1 into Hcr3lookupzfupdated'.
                   rename H2 into Hriplookupzfupdated'.
                   rename H3 into Hrlookupupdated'.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))  (mem σ1)  (fl rflags)  (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                           (flg (flags_set_add (flags_set_remove  (flags_set_remove flagslist ZF) OF) PF ))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
                   rename H into Hrflagslookupzfupdated''.
                   rename H1 into Hcr3lookupzfupdated''.
                   rename H2 into Hriplookupzfupdated''.
                   rename H3 into Hrlookupupdated''.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_add (flags_set_remove  (flags_set_remove flagslist ZF) OF) PF ))
                           (flg (flags_set_add (flags_set_add (flags_set_remove  (flags_set_remove flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }


                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.

                   (* iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            0
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }

                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.
                      *)
                     
                     unfold regset_clear_flag in H0.
                     unfold regset_set_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (flags_set_remove flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))) (flags_set_remove (flags_set_remove flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)))
                                 (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_remove flagslist ZF)
                                                     (flags_set_remove (flags_set_remove flagslist ZF) OF)
                                                     (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)
                                                     (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in H0.

                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                         (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                         (flg (flags_set_remove flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove(flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF).
                        (*   iExists (<[ZF:=0]>flagsmap).
                           iExists (arith_flags.Build_result false false  true true). *)
                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                            *)
                           iFrame.
                           iSplitR.
                           {
                             
                             done.
                           }
                           iSplitR.
                           {
                             done.
                           }
                           
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               right.
               done.
             }
             split.
             {
               right.
               done.
             }
             split.
             {
               left.
               done.
             }
             left.
             done.
           }*)
    }
                 {
               
                   iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (fl rflags)  (flg flagslist) (flg (flags_set_remove flagslist ZF))
                          with "[Hph Hflagslist]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated.
                   rename H1 into Hcr3lookupzfupdated.
                   rename H2 into Hriplookupzfupdated.
                   rename H3 into Hrlookupupdated.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))  (mem σ1)  (fl rflags)  (flg (flags_set_remove flagslist ZF)) (flg (flags_set_remove  (flags_set_remove flagslist ZF) OF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   rename H into Hrflagslookupzfupdated'.
                   rename H1 into Hcr3lookupzfupdated'.
                   rename H2 into Hriplookupzfupdated'.
                   rename H3 into Hrlookupupdated'.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))  (mem σ1)  (fl rflags)  (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                           (flg (flags_set_add (flags_set_remove  (flags_set_remove flagslist ZF) OF) PF ))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
                   rename H into Hrflagslookupzfupdated''.
                   rename H1 into Hcr3lookupzfupdated''.
                   rename H2 into Hriplookupzfupdated''.
                   rename H3 into Hrlookupupdated''.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_add (flags_set_remove  (flags_set_remove flagslist ZF) OF) PF ))
                           (flg (flags_set_remove (flags_set_add (flags_set_remove  (flags_set_remove flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }


                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.

                   (*  iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            0
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }


                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.
                     *)
                     
                     unfold regset_set_flag in H0.
                     unfold regset_clear_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (flags_set_remove flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))) (flags_set_remove (flags_set_remove flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)))
                                 (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_remove flagslist ZF)
                                                     (flags_set_remove (flags_set_remove flagslist ZF) OF)
                                                     (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)
                                                     (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in H0.
                     (*
                     iMod  (x64h_store_reg_dep
                              ( (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]>
                                    (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                              (mem σ1)  (ir rip)
                              (num iv)
                              (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                             with "[Hph' Hrip ]")
                       as "(Hph' & Hripdst)".
                     {
                       auto.
                       
                     }
                     {
                       iFrame.
                     }
*)
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                         (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                         (flg (flags_set_remove flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF).
                        (*   iExists (<[ZF:=0]>flagsmap).
                           iExists (arith_flags.Build_result false false  true false). *)
                           iFrame.
                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                           *)
                           iSplitR.
                           {
                             
                             done.
                           }
                           iSplitR.
                           {
                             done.
                           }
                           
                                                        
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               right.
               done.
             }
             split.
             {
               right.
               done.
             }
             split.
             {
               right.
               done.
             }
             left.
             done.
           }*)
                 }
           }
               {
               
                   iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (fl rflags)  (flg flagslist) (flg (flags_set_remove flagslist ZF))
                          with "[Hph Hflagslist]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated.
                   rename H1 into Hcr3lookupzfupdated.
                   rename H2 into Hriplookupzfupdated.
                   rename H3 into Hrlookupupdated.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))  (mem σ1)  (fl rflags)  (flg (flags_set_remove flagslist ZF)) (flg (flags_set_remove  (flags_set_remove flagslist ZF) OF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   rename H into Hrflagslookupzfupdated'.
                   rename H1 into Hcr3lookupzfupdated'.
                   rename H2 into Hriplookupzfupdated'.
                   rename H3 into Hrlookupupdated'.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))  (mem σ1)  (fl rflags)  (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                           (flg (flags_set_remove (flags_set_remove  (flags_set_remove flagslist ZF) OF) PF ))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
                   rename H into Hrflagslookupzfupdated''.
                   rename H1 into Hcr3lookupzfupdated''.
                   rename H2 into Hriplookupzfupdated''.
                   rename H3 into Hrlookupupdated''.

                   destruct ( arith_flags.SF  (arith_flags.res_overflow_to_flags w b ) ) eqn :Hsf.
                   {
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_remove (flags_set_remove  (flags_set_remove flagslist ZF) OF) PF ))
                           (flg (flags_set_add (flags_set_remove (flags_set_remove  (flags_set_remove flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }

                  (*   iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            0
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }


                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.
                     
                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.
                     *)
                     
                     unfold regset_set_flag in H0.
                     unfold regset_clear_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (flags_set_remove flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))) (flags_set_remove (flags_set_remove flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)))
                                 (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_remove flagslist ZF)
                                                     (flags_set_remove (flags_set_remove flagslist ZF) OF)
                                                     (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)
                                                     (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in H0.
                   
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                         (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                         (flg (flags_set_remove flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF).
                          (* iExists (<[ZF:=0]>flagsmap).
                           
                           iExists (arith_flags.Build_result  false false false true). *)
                           iFrame.
                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                           *)
                           iSplitR.
                           {
                             
                             done.
                           }
                           iSplitR.
                           {
                             
                             done.
                           }
                           
                           
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               right.
               done.
             }
             split.
             {
               right.
               done.
             }
             split.
             {
               left.
               done.
             }
             right.
             done.
           }*)
    }
                   {
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_remove (flags_set_remove  (flags_set_remove flagslist ZF) OF) PF ))
                           (flg (flags_set_remove (flags_set_remove (flags_set_remove  (flags_set_remove flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }


                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.

                  (*   iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            0
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }

                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.
                     *)
                     
                     unfold regset_set_flag in H0.
                     unfold regset_clear_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (flags_set_remove flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))) (flags_set_remove (flags_set_remove flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)))
                                 (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_remove flagslist ZF)
                                                     (flags_set_remove (flags_set_remove flagslist ZF) OF)
                                                     (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)
                                                     (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in H0.
                   
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                         (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                         (flg (flags_set_remove flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove(flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF).
                         (*  iExists (<[ZF:=0]>flagsmap).
                           iExists (arith_flags.Build_result  false false false false). *)
                           
                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                            *)
                           iFrame.
                           iSplitR.
                           {
                             
                             done.
                           }
                           
                           iSplitR.
                           {
                             
                             done.
                           }
                           
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                   }
               }

             }
           }

          }
          (**)

          {
            unfold apply_arith_flags in H0.
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     simpl in H0.
                   iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (fl rflags)  (flg flagslist) (flg (flags_set_add flagslist ZF))
                          with "[Hph Hflagslist]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated.
                   rename H1 into Hcr3lookupzfupdated.
                   rename H2 into Hriplookupzfupdated.
                   rename H3 into Hrlookupupdated.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))  (mem σ1)  (fl rflags)  (flg (flags_set_add flagslist ZF)) (flg (flags_set_remove  (flags_set_add flagslist ZF) OF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   rename H into Hrflagslookupzfupdated'.
                   rename H1 into Hcr3lookupzfupdated'.
                   rename H2 into Hriplookupzfupdated'.
                   rename H3 into Hrlookupupdated'.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))  (mem σ1)  (fl rflags)  (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                           (flg (flags_set_add (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
                   rename H into Hrflagslookupzfupdated''.
                   rename H1 into Hcr3lookupzfupdated''.
                   rename H2 into Hriplookupzfupdated''.
                   rename H3 into Hrlookupupdated''.


                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_add (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ))
                           (flg (flags_set_remove (flags_set_add (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }

                  (*   iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            0
                            1
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }


                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=1]> flagsmap) ZF (DfracOwn 1) 1 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.
                     
                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.
                     *)
                     
                     unfold regset_set_flag in H0.
                     unfold regset_clear_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (flags_set_add flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (flags_set_remove (flags_set_add flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)))
                                 (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_add flagslist ZF)
                                                     (flags_set_remove (flags_set_add flagslist ZF) OF)
                                                     (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)
                                                     (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in H0.
                   
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                         (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                         (flg (flags_set_add flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                     assert( <[ir r:=num (WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0)]>
                               (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                 (num WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                    rewrite  <- (flaglist_lookup_eq  (<[ir r:=num WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0]>
                                                       (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF).
                          (* iExists (<[ZF:=0]>flagsmap).
                           
                           iExists (arith_flags.Build_result  false false false true). *)
                           iFrame.
                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                           *)
                           iSplitR.
                           {
                             
                             done.
                           }
                           iSplitR.
                           {
                             
                             done.
                           }

          
                           
                           iRight.
                           iFrame.
                           iPureIntro.
                           simpl.
                           done.
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               right.
               done.
             }
             split.
             {
               right.
               done.
             }
             split.
             {
               left.
               done.
             }
             right.
             done.
           }*)
          }
         }

         
         (** *bzf ******* *)
         
            {
           
         destruct (wordToN rv + wordToN (^~ mv))%N eqn:Haddcheck.
         (*destruct (wordBin_check N.add rv (^~ mv))*)
         
          2:{
            
          unfold reg_reg in H0.
          simpl in H0.
                     
          unfold apply_arith_flags in H0.
          destruct (posToWord_overflow 64 p ) eqn:Hp .
          destruct ( arith_flags.ZF  (arith_flags.res_overflow_to_flags w b )) eqn :Hzf.
          {
   
             destruct ( arith_flags.OF ((arith_flags.res_overflow_to_flags w b)  )) eqn :Hof.
             {
               destruct ( arith_flags.PF  (arith_flags.res_overflow_to_flags w b)) eqn :Hpf.
               
               {
                 
                 destruct ( arith_flags.SF  (arith_flags.res_overflow_to_flags w b) ) eqn :Hsf.
                 {
               
                   iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (fl rflags)  (flg flagslist) (flg (flags_set_add flagslist ZF))
                          with "[Hph Hflagslist]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated.
                   rename H1 into Hcr3lookupzfupdated.
                   rename H2 into Hriplookupzfupdated.
                   rename H3 into Hrlookupupdated.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))  (mem σ1)  (fl rflags)  (flg (flags_set_add flagslist ZF)) (flg (flags_set_add  (flags_set_add flagslist ZF) OF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   rename H into Hrflagslookupzfupdated'.
                   rename H1 into Hcr3lookupzfupdated'.
                   rename H2 into Hriplookupzfupdated'.
                   rename H3 into Hrlookupupdated'.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))  (mem σ1)  (fl rflags)  (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                           (flg (flags_set_add (flags_set_add  (flags_set_add flagslist ZF) OF) PF ))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
                   rename H into Hrflagslookupzfupdated''.
                   rename H1 into Hcr3lookupzfupdated''.
                   rename H2 into Hriplookupzfupdated''.
                   rename H3 into Hrlookupupdated''.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_add (flags_set_add  (flags_set_add flagslist ZF) OF) PF ))
                           (flg (flags_set_add (flags_set_add (flags_set_add  (flags_set_add flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.

                   
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }


                   
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            (S n0)
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }
                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hzflookup [Hflagsmapauth Hfla]]".
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.
                     
                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     (*rewrite Hzf in H0.*)
                     
                     
                     
                     unfold regset_set_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (flags_set_add flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_add flagslist ZF) OF))) (flags_set_add (flags_set_add flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_add flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)))
                                 (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) );first by auto.
                     
                     

                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_add flagslist ZF)
                                                     (flags_set_add (flags_set_add flagslist ZF) OF)
                                                     (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)
                                                     (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in H0.
                     (*
                     iMod  (x64h_store_reg_dep
                              ( (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]>
                                    (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                              (mem σ1)  (ir rip)
                              (num iv)
                              (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                             with "[Hph' Hrip ]")
                       as "(Hph' & Hripdst)".
                     {
                       auto.
                       
                     }
                     {
                       iFrame.
                     }
*)
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                         (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                         (flg (flags_set_add flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF).
                           (*iExists  (<[ZF:=1]> flagsmap).*)

                           (*iExists (arith_flags.Build_result true true  true true). *)
                           iFrame.
                           
                           iSplitR.
                           {
                             
                             done.

                           }
                           iSplitR.
                           {
                             
                             done.

                           }
                           
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
(*                 
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               left.
               done.
             }
             split.
             {
               left.
               done.
             }
             split.
             {
               left.
               done.
             }
             left.
             done.
           }*)
                           
    }
                 {
               
                   iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (fl rflags)  (flg flagslist) (flg (flags_set_add flagslist ZF))
                          with "[Hph Hflagslist]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated.
                   rename H1 into Hcr3lookupzfupdated.
                   rename H2 into Hriplookupzfupdated.
                   rename H3 into Hrlookupupdated.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))  (mem σ1)  (fl rflags)  (flg (flags_set_add flagslist ZF)) (flg (flags_set_add  (flags_set_add flagslist ZF) OF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   rename H into Hrflagslookupzfupdated'.
                   rename H1 into Hcr3lookupzfupdated'.
                   rename H2 into Hriplookupzfupdated'.
                   rename H3 into Hrlookupupdated'.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))  (mem σ1)  (fl rflags)  (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                           (flg (flags_set_add (flags_set_add  (flags_set_add flagslist ZF) OF) PF ))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
                   rename H into Hrflagslookupzfupdated''.
                   rename H1 into Hcr3lookupzfupdated''.
                   rename H2 into Hriplookupzfupdated''.
                   rename H3 into Hrlookupupdated''.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_add (flags_set_add  (flags_set_add flagslist ZF) OF) PF ))
                           (flg (flags_set_remove (flags_set_add (flags_set_add  (flags_set_add flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }


                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            (S n0)
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }
                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hzflookup [Hflagsmapauth Hfla]]".
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.


                   
                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.
                     *)
                     
                     unfold regset_set_flag in H0.
                     unfold regset_clear_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (flags_set_add flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_add flagslist ZF) OF))) (flags_set_add (flags_set_add flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_add flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)))
                                 (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_add flagslist ZF)
                                                     (flags_set_add (flags_set_add flagslist ZF) OF)
                                                     (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)
                                                     (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in H0.
                     (*
                     iMod  (x64h_store_reg_dep
                              ( (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]>
                                    (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                              (mem σ1)  (ir rip)
                              (num iv)
                              (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                             with "[Hph' Hrip ]")
                       as "(Hph' & Hripdst)".
                     {
                       auto.
                       
                     }
                     {
                       iFrame.
                     }
*)
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                         (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                         (flg (flags_set_add flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF).
                           (*iExists ((<[ZF:=1]> flagsmap)).
                           iExists (arith_flags.Build_result true true  true false). *)
                           (*
                             iSplitL "Hripdst";iFrame.
                           done.
                            *)
                           iFrame.
                           iSplitR.
                           {
                             
                             done.
                           }
                           iSplitR.
                           {
                             
                             done.
                           }
                           
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               left.
               done.
             }
             split.
             {
               left.
               done.
             }
             split.
             {
               right.
               done.
             }
             left.
             done.
           }*)
                 }
           }
           {
               
                   iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (fl rflags)  (flg flagslist) (flg (flags_set_add flagslist ZF))
                          with "[Hph Hflagslist]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated.
                   rename H1 into Hcr3lookupzfupdated.
                   rename H2 into Hriplookupzfupdated.
                   rename H3 into Hrlookupupdated.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))  (mem σ1)  (fl rflags)  (flg (flags_set_add flagslist ZF)) (flg (flags_set_add  (flags_set_add flagslist ZF) OF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   rename H into Hrflagslookupzfupdated'.
                   rename H1 into Hcr3lookupzfupdated'.
                   rename H2 into Hriplookupzfupdated'.
                   rename H3 into Hrlookupupdated'.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))  (mem σ1)  (fl rflags)  (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                           (flg (flags_set_remove (flags_set_add  (flags_set_add flagslist ZF) OF) PF ))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
                   rename H into Hrflagslookupzfupdated''.
                   rename H1 into Hcr3lookupzfupdated''.
                   rename H2 into Hriplookupzfupdated''.
                   rename H3 into Hrlookupupdated''.

                   destruct ( arith_flags.SF  (arith_flags.res_overflow_to_flags w b ) ) eqn :Hsf.
                   {
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_remove (flags_set_add  (flags_set_add flagslist ZF) OF) PF ))
                           (flg (flags_set_add (flags_set_remove (flags_set_add  (flags_set_add flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }
                     (*iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            (S n0)
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }
                   

                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.

                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   
                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.*)
                     
                     
                     unfold regset_set_flag in H0.
                     unfold regset_clear_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (flags_set_add flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_add flagslist ZF) OF))) (flags_set_add (flags_set_add flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_add flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)))
                                 (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_add flagslist ZF)
                                                     (flags_set_add (flags_set_add flagslist ZF) OF)
                                                     (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)
                                                     (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in H0.
                   
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                         (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                         (flg (flags_set_add flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           iSplitR.
                           {
                             done.
                           }
                           iExists (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF).
                           (*iExists (<[ZF:=1]>flagsmap).
                           iExists (arith_flags.Build_result true true  false true). *)
                           (*iSplitL "Hripdst";iFrame.
                           done.
                            *)
                           iFrame.
                           iSplitR.
                           {
                             
                             done.
                           }
                           iSplitR.
                           {
                             done.

                           }
                           
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               left.
               done.
             }
             split.
             {
               left.
               done.
             }
             split.
             {
               left.
               done.
             }
             right.
             done.
           }*)
    }
                   {
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_remove (flags_set_add  (flags_set_add flagslist ZF) OF) PF ))
                           (flg (flags_set_remove (flags_set_remove (flags_set_add  (flags_set_add flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }

                      (*iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   
                  iMod  (gen_flag_update'
                            flagsmap  ZF
                            (S n0)
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }

                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }

                   

                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.

                  iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   
                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.
                     
  *)                   
                     unfold regset_set_flag in H0.
                     unfold regset_clear_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (flags_set_add flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_add flagslist ZF) OF))) (flags_set_add (flags_set_add flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_add flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)))
                                 (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_add flagslist ZF)
                                                     (flags_set_add (flags_set_add flagslist ZF) OF)
                                                     (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)
                                                     (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in H0.
                   
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                         (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                         (flg (flags_set_add flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF).
                          (* iExists (<[ZF:=1]>flagsmap).
                           iExists (arith_flags.Build_result true true  false false). *)
                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                           
                           iSplitR.
                           {
                             
                             done.
                           }
                            *)
                           iFrame.
                           iSplitR.
                           {
                             done.
                           }
                           iSplitR.
                           {
                             done.
                           }
                           
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               left.
               done.
             }
             split.
             {
               left.
               done.
             }
             split.
             {
               right.
               done.
             }
             right.
             done.
           }*)
    }  
              }
             }
             {
               destruct ( arith_flags.PF  (arith_flags.res_overflow_to_flags w b ) ) eqn :Hpf.
               {
                 
                 destruct ( arith_flags.SF  (arith_flags.res_overflow_to_flags w b ) ) eqn :Hsf.
                 {
               
                   iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (fl rflags)  (flg flagslist) (flg (flags_set_add flagslist ZF))
                          with "[Hph Hflagslist]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated.
                   rename H1 into Hcr3lookupzfupdated.
                   rename H2 into Hriplookupzfupdated.
                   rename H3 into Hrlookupupdated.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))  (mem σ1)  (fl rflags)  (flg (flags_set_add flagslist ZF)) (flg (flags_set_remove  (flags_set_add flagslist ZF) OF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   rename H into Hrflagslookupzfupdated'.
                   rename H1 into Hcr3lookupzfupdated'.
                   rename H2 into Hriplookupzfupdated'.
                   rename H3 into Hrlookupupdated'.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))  (mem σ1)  (fl rflags)  (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                           (flg (flags_set_add (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
                   rename H into Hrflagslookupzfupdated''.
                   rename H1 into Hcr3lookupzfupdated''.
                   rename H2 into Hriplookupzfupdated''.
                   rename H3 into Hrlookupupdated''.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_add (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ))
                           (flg (flags_set_add (flags_set_add (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }

                   (*iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            (S n0)
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }

                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.

                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   
                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     
                    (*rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.
                     rewrite  Hsf in H0.*)
                     
                     unfold regset_clear_flag in H0.
                     unfold regset_set_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (flags_set_add flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (flags_set_remove (flags_set_add flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)))
                                 (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_add flagslist ZF)
                                                     (flags_set_remove (flags_set_add flagslist ZF) OF)
                                                     (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)
                                                     (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in H0.

                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                         (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                         (flg (flags_set_add flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove(flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF).
                         (*  iExists (<[ZF:=1]>flagsmap).
                           iExists (arith_flags.Build_result true false  true true). *)
                           
                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                           
                           iSplitR.
                           {
                             
                             done.
                           }
                            *)
                           iFrame.
                           iSplitR.
                           {
                             done.
                           }
                           iSplitR.
                           {
                             done.
                           }
                           
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               left.
               done.
             }
             split.
             {
               right.
               done.
             }
             split.
             {
               left.
               done.
             }
             left.
             done.
           }*)
    }
                 {
               
                   iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (fl rflags)  (flg flagslist) (flg (flags_set_add flagslist ZF))
                          with "[Hph Hflagslist]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated.
                   rename H1 into Hcr3lookupzfupdated.
                   rename H2 into Hriplookupzfupdated.
                   rename H3 into Hrlookupupdated.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))  (mem σ1)  (fl rflags)  (flg (flags_set_add flagslist ZF)) (flg (flags_set_remove  (flags_set_add flagslist ZF) OF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   rename H into Hrflagslookupzfupdated'.
                   rename H1 into Hcr3lookupzfupdated'.
                   rename H2 into Hriplookupzfupdated'.
                   rename H3 into Hrlookupupdated'.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))  (mem σ1)  (fl rflags)  (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                           (flg (flags_set_add (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }

                     (*iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            (S n0)
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }

                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
                   rename H into Hrflagslookupzfupdated''.
                   rename H1 into Hcr3lookupzfupdated''.
                   rename H2 into Hriplookupzfupdated''.
                   rename H3 into Hrlookupupdated''.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_add (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ))
                           (flg (flags_set_remove (flags_set_add (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }


                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.

                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.*)
                     
                     
                     unfold regset_set_flag in H0.
                     unfold regset_clear_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (flags_set_add flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (flags_set_remove (flags_set_add flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)))
                                 (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_add flagslist ZF)
                                                     (flags_set_remove (flags_set_add flagslist ZF) OF)
                                                     (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)
                                                     (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in H0.
                     (*
                     iMod  (x64h_store_reg_dep
                              ( (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]>
                                    (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                              (mem σ1)  (ir rip)
                              (num iv)
                              (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                             with "[Hph' Hrip ]")
                       as "(Hph' & Hripdst)".
                     {
                       auto.
                       
                     }
                     {
                       iFrame.
                     }
*)
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                         (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                         (flg (flags_set_add flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF).
                        (*   iExists (<[ZF := 1]> flagsmap).
                           iExists (arith_flags.Build_result true false  true false). *)
                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                            *)
                           iFrame.
                           iSplitR.
                           {
                             
                             done.
                           }
                           iSplitR.
                           {
                             done.
                           }
                           
                           
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               left.
               done.
             }
             split.
             {
               right.
               done.
             }
             split.
             {
               right.
               done.
             }
             left.
             done.
           }*)
                 }
           }
               {
               
                   iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (fl rflags)  (flg flagslist) (flg (flags_set_add flagslist ZF))
                          with "[Hph Hflagslist]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated.
                   rename H1 into Hcr3lookupzfupdated.
                   rename H2 into Hriplookupzfupdated.
                   rename H3 into Hrlookupupdated.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))  (mem σ1)  (fl rflags)  (flg (flags_set_add flagslist ZF)) (flg (flags_set_remove  (flags_set_add flagslist ZF) OF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   rename H into Hrflagslookupzfupdated'.
                   rename H1 into Hcr3lookupzfupdated'.
                   rename H2 into Hriplookupzfupdated'.
                   rename H3 into Hrlookupupdated'.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))  (mem σ1)  (fl rflags)  (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                           (flg (flags_set_remove (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
                   rename H into Hrflagslookupzfupdated''.
                   rename H1 into Hcr3lookupzfupdated''.
                   rename H2 into Hriplookupzfupdated''.
                   rename H3 into Hrlookupupdated''.

                   destruct ( arith_flags.SF  (arith_flags.res_overflow_to_flags w b ) ) eqn :Hsf.
                   {
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_remove (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ))
                           (flg (flags_set_add (flags_set_remove (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }


                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.

                    (*iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            (S n0)
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }


                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   
                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.*)
                     
                     
                     unfold regset_set_flag in H0.
                     unfold regset_clear_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (flags_set_add flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (flags_set_remove (flags_set_add flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)))
                                 (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_add flagslist ZF)
                                                     (flags_set_remove (flags_set_add flagslist ZF) OF)
                                                     (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)
                                                     (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in H0.
                   
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                         (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                         (flg (flags_set_add flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF).
                        (*   iExists (<[ZF:=1]>flagsmap).
                           iExists (arith_flags.Build_result true false  false true). *)
                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                            *)
                           iFrame.
                           iSplitR.
                           {
                             
                             done.
                           }
                           iSplitR.
                           {
                             done.
                           }
                           
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               left.
               done.
             }
             split.
             {
               right.
               done.
             }
             split.
             {
               left.
               done.
             }
             right.
             done.
           }*)
    }
                   {
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_remove (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ))
                           (flg (flags_set_remove (flags_set_remove (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }


                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.

                   (*iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            (S n0)
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }


                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.
                     *)
                     
                     unfold regset_set_flag in H0.
                     unfold regset_clear_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (flags_set_add flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (flags_set_remove (flags_set_add flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)))
                                 (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_add flagslist ZF)
                                                     (flags_set_remove (flags_set_add flagslist ZF) OF)
                                                     (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)
                                                     (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in H0.
                   
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                         (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                         (flg (flags_set_add flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove(flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF).
                         (*  iExists (<[ZF:=1]>flagsmap).
                           iExists (arith_flags.Build_result true false  false false). *)
                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                            *)
                           iFrame.
                           iSplitR.
                           {
                             
                             done.
                           }
                           iSplitR.
                           {
                             done.
                           }
                           
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           (*
                           iLeft.
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               left.
               done.
             }
             split.
             {
               right.
               done.
             }
             split.
             {
               right.
               done.
             }
             right.
             done.
           }*)
    }  
              }
              }

           }

           {

             

             destruct ( arith_flags.OF  (arith_flags.res_overflow_to_flags w b ) ) eqn :Hof.
             {
               destruct ( arith_flags.PF  (arith_flags.res_overflow_to_flags w b ) ) eqn :Hpf.
               
               {
                 
                 destruct ( arith_flags.SF  (arith_flags.res_overflow_to_flags w b ) ) eqn :Hsf.
                 {
               
                   iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (fl rflags)  (flg flagslist) (flg (flags_set_remove flagslist ZF))
                          with "[Hph Hflagslist]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated.
                   rename H1 into Hcr3lookupzfupdated.
                   rename H2 into Hriplookupzfupdated.
                   rename H3 into Hrlookupupdated.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))  (mem σ1)  (fl rflags)  (flg (flags_set_remove flagslist ZF)) (flg (flags_set_add  (flags_set_remove flagslist ZF) OF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   rename H into Hrflagslookupzfupdated'.
                   rename H1 into Hcr3lookupzfupdated'.
                   rename H2 into Hriplookupzfupdated'.
                   rename H3 into Hrlookupupdated'.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))  (mem σ1)  (fl rflags)  (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                           (flg (flags_set_add (flags_set_add  (flags_set_remove flagslist ZF) OF) PF ))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
                   rename H into Hrflagslookupzfupdated''.
                   rename H1 into Hcr3lookupzfupdated''.
                   rename H2 into Hriplookupzfupdated''.
                   rename H3 into Hrlookupupdated''.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_add (flags_set_add  (flags_set_remove flagslist ZF) OF) PF ))
                           (flg (flags_set_add (flags_set_add (flags_set_add  (flags_set_remove flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }


                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.

                     (*iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            (S n0)
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }

                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   
                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.
                      *)
                     
                     unfold regset_clear_flag in H0.
                     
                     unfold regset_set_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (flags_set_remove flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_remove flagslist ZF) OF))) (flags_set_add (flags_set_remove flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_remove flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)))
                                 (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_remove flagslist ZF)
                                                     (flags_set_add (flags_set_remove flagslist ZF) OF)
                                                     (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)
                                                     (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in H0.
                     (*
                     iMod  (x64h_store_reg_dep
                              ( (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]>
                                    (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                              (mem σ1)  (ir rip)
                              (num iv)
                              (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                             with "[Hph' Hrip ]")
                       as "(Hph' & Hripdst)".
                     {
                       auto.
                       
                     }
                     {
                       iFrame.
                     }
*)
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                         (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                         (flg (flags_set_remove flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF).
                        (*   iExists (<[ZF:=0]> flagsmap).
                           iExists (arith_flags.Build_result false true  true true). *)
                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                            *)
                           iFrame.
                           iSplitR.
                           {
                             
                             done.
                           }
                           iSplitR.
                           {
                             done.
                           }
                           
                             
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               right.
               done.
             }
             split.
             {
               left.
               done.
             }
             split.
             {
               left.
               done.
             }
             left.
             done.
           }*)
    }
                 {
               
                   iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (fl rflags)  (flg flagslist) (flg (flags_set_remove flagslist ZF))
                          with "[Hph Hflagslist]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated.
                   rename H1 into Hcr3lookupzfupdated.
                   rename H2 into Hriplookupzfupdated.
                   rename H3 into Hrlookupupdated.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))  (mem σ1)  (fl rflags)  (flg (flags_set_remove flagslist ZF)) (flg (flags_set_add  (flags_set_remove flagslist ZF) OF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   rename H into Hrflagslookupzfupdated'.
                   rename H1 into Hcr3lookupzfupdated'.
                   rename H2 into Hriplookupzfupdated'.
                   rename H3 into Hrlookupupdated'.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))  (mem σ1)  (fl rflags)  (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                           (flg (flags_set_add (flags_set_add  (flags_set_remove flagslist ZF) OF) PF ))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
                   rename H into Hrflagslookupzfupdated''.
                   rename H1 into Hcr3lookupzfupdated''.
                   rename H2 into Hriplookupzfupdated''.
                   rename H3 into Hrlookupupdated''.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_add (flags_set_add  (flags_set_remove flagslist ZF) OF) PF ))
                           (flg (flags_set_remove (flags_set_add (flags_set_add  (flags_set_remove flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }


                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.

                   (* iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            (S n0)
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }

                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.
                     *)
                     
                     unfold regset_set_flag in H0.
                     unfold regset_clear_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (flags_set_remove flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_remove flagslist ZF) OF))) (flags_set_add (flags_set_remove flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_remove flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)))
                                 (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_remove flagslist ZF)
                                                     (flags_set_add (flags_set_remove flagslist ZF) OF)
                                                     (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)
                                                     (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in H0.
                     (*
                     iMod  (x64h_store_reg_dep
                              ( (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]>
                                    (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                              (mem σ1)  (ir rip)
                              (num iv)
                              (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                             with "[Hph' Hrip ]")
                       as "(Hph' & Hripdst)".
                     {
                       auto.
                       
                     }
                     {
                       iFrame.
                     }
*)
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                         (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                         (flg (flags_set_remove flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF).
                         (*  iExists (<[ZF:=0]>flagsmap).
                           iExists (arith_flags.Build_result false true  true false). *)

                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                            *)
                           iFrame.
                           iSplitR.
                           {
                             
                             done.
                           }
                           iSplitR.
                           {
                             done.
                           }
                           
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               right.
               done.
             }
             split.
             {
               left.
               done.
             }
             split.
             {
               right.
               done.
             }
             left.
             done.
           }*)
                 }
           }
           {
               
                   iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (fl rflags)  (flg flagslist) (flg (flags_set_remove flagslist ZF))
                          with "[Hph Hflagslist]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated.
                   rename H1 into Hcr3lookupzfupdated.
                   rename H2 into Hriplookupzfupdated.
                   rename H3 into Hrlookupupdated.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))  (mem σ1)  (fl rflags)  (flg (flags_set_remove flagslist ZF)) (flg (flags_set_add  (flags_set_remove flagslist ZF) OF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   rename H into Hrflagslookupzfupdated'.
                   rename H1 into Hcr3lookupzfupdated'.
                   rename H2 into Hriplookupzfupdated'.
                   rename H3 into Hrlookupupdated'.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))  (mem σ1)  (fl rflags)  (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                           (flg (flags_set_remove (flags_set_add  (flags_set_remove flagslist ZF) OF) PF ))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
                   rename H into Hrflagslookupzfupdated''.
                   rename H1 into Hcr3lookupzfupdated''.
                   rename H2 into Hriplookupzfupdated''.
                   rename H3 into Hrlookupupdated''.

                   destruct ( arith_flags.SF  (arith_flags.res_overflow_to_flags w b ) ) eqn :Hsf.
                   {
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_remove (flags_set_add  (flags_set_remove flagslist ZF) OF) PF ))
                           (flg (flags_set_add (flags_set_remove (flags_set_add  (flags_set_remove flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }


                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.

                    (*iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            (S n0)
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }

                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.
                     *)
                     
                     unfold regset_set_flag in H0.
                     unfold regset_clear_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (flags_set_remove flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_remove flagslist ZF) OF))) (flags_set_add (flags_set_remove flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_remove flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)))
                                 (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_remove flagslist ZF)
                                                     (flags_set_add (flags_set_remove flagslist ZF) OF)
                                                     (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)
                                                     (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in H0.
                   
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                         (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                         (flg (flags_set_remove flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF).
                        (*   iExists (<[ZF:=0]>flagsmap).
                           iExists (arith_flags.Build_result false true  false true). *)
                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                            *)
                           iFrame.
                           iSplitR.
                           {
                             
                             done.
                           }
                           iSplitR.
                           {
                             done.
                           }
                           
                           
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               right.
               done.
             }
             split.
             {
               left.
               done.
             }
             split.
             {
               left.
               done.
             }
             right.
             done.
           }*)
    }
                   {
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_remove (flags_set_add  (flags_set_remove flagslist ZF) OF) PF ))
                           (flg (flags_set_remove (flags_set_remove (flags_set_add  (flags_set_remove flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }


                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.

                   (*  iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            (S n0)
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }

                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   
                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.
                     *)
                     
                     unfold regset_set_flag in H0.
                     unfold regset_clear_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (flags_set_remove flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_remove flagslist ZF) OF))) (flags_set_add (flags_set_remove flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_remove flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)))
                                 (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_remove flagslist ZF)
                                                     (flags_set_add (flags_set_remove flagslist ZF) OF)
                                                     (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)
                                                     (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in H0.
                   
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                         (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                         (flg (flags_set_remove flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF).
                         (*  iExists (<[ZF:=0]>flagsmap).
                           iExists (arith_flags.Build_result false true  false false). *)
                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                            *)
                           iFrame.
                           iSplitR.
                           {
                             
                             done.
                           }
                           iSplitR.
                           {
                             done.
                           }
                                                      
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               right.
               done.
             }
             split.
             {
               left.
               done.
             }
             split.
             {
               right.
               done.
             }
             right.
             done.
           }*)
    }  
              }
             }
             {
               destruct ( arith_flags.PF  (arith_flags.res_overflow_to_flags w b ) ) eqn :Hpf.
               {
                 
                 destruct ( arith_flags.SF  (arith_flags.res_overflow_to_flags w b ) ) eqn :Hsf.
                 {
               
                   iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (fl rflags)  (flg flagslist) (flg (flags_set_remove flagslist ZF))
                          with "[Hph Hflagslist]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated.
                   rename H1 into Hcr3lookupzfupdated.
                   rename H2 into Hriplookupzfupdated.
                   rename H3 into Hrlookupupdated.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))  (mem σ1)  (fl rflags)  (flg (flags_set_remove flagslist ZF)) (flg (flags_set_remove  (flags_set_remove flagslist ZF) OF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   rename H into Hrflagslookupzfupdated'.
                   rename H1 into Hcr3lookupzfupdated'.
                   rename H2 into Hriplookupzfupdated'.
                   rename H3 into Hrlookupupdated'.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))  (mem σ1)  (fl rflags)  (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                           (flg (flags_set_add (flags_set_remove  (flags_set_remove flagslist ZF) OF) PF ))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
                   rename H into Hrflagslookupzfupdated''.
                   rename H1 into Hcr3lookupzfupdated''.
                   rename H2 into Hriplookupzfupdated''.
                   rename H3 into Hrlookupupdated''.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_add (flags_set_remove  (flags_set_remove flagslist ZF) OF) PF ))
                           (flg (flags_set_add (flags_set_add (flags_set_remove  (flags_set_remove flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }


                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.

                   (* iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            (S n0)
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }

                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.
                      *)
                     
                     unfold regset_clear_flag in H0.
                     unfold regset_set_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (flags_set_remove flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))) (flags_set_remove (flags_set_remove flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)))
                                 (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_remove flagslist ZF)
                                                     (flags_set_remove (flags_set_remove flagslist ZF) OF)
                                                     (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)
                                                     (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in H0.

                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                         (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                         (flg (flags_set_remove flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove(flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF).
                        (*   iExists (<[ZF:=0]>flagsmap).
                           iExists (arith_flags.Build_result false false  true true). *)
                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                            *)
                           iFrame.
                           iSplitR.
                           {
                             
                             done.
                           }
                           iSplitR.
                           {
                             done.
                           }
                           
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               right.
               done.
             }
             split.
             {
               right.
               done.
             }
             split.
             {
               left.
               done.
             }
             left.
             done.
           }*)
    }
                 {
               
                   iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (fl rflags)  (flg flagslist) (flg (flags_set_remove flagslist ZF))
                          with "[Hph Hflagslist]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated.
                   rename H1 into Hcr3lookupzfupdated.
                   rename H2 into Hriplookupzfupdated.
                   rename H3 into Hrlookupupdated.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))  (mem σ1)  (fl rflags)  (flg (flags_set_remove flagslist ZF)) (flg (flags_set_remove  (flags_set_remove flagslist ZF) OF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   rename H into Hrflagslookupzfupdated'.
                   rename H1 into Hcr3lookupzfupdated'.
                   rename H2 into Hriplookupzfupdated'.
                   rename H3 into Hrlookupupdated'.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))  (mem σ1)  (fl rflags)  (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                           (flg (flags_set_add (flags_set_remove  (flags_set_remove flagslist ZF) OF) PF ))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
                   rename H into Hrflagslookupzfupdated''.
                   rename H1 into Hcr3lookupzfupdated''.
                   rename H2 into Hriplookupzfupdated''.
                   rename H3 into Hrlookupupdated''.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_add (flags_set_remove  (flags_set_remove flagslist ZF) OF) PF ))
                           (flg (flags_set_remove (flags_set_add (flags_set_remove  (flags_set_remove flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }


                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.

                   (*  iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            (S n0)
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }


                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.
                     *)
                     
                     unfold regset_set_flag in H0.
                     unfold regset_clear_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (flags_set_remove flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))) (flags_set_remove (flags_set_remove flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)))
                                 (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_remove flagslist ZF)
                                                     (flags_set_remove (flags_set_remove flagslist ZF) OF)
                                                     (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)
                                                     (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in H0.
                     (*
                     iMod  (x64h_store_reg_dep
                              ( (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]>
                                    (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                              (mem σ1)  (ir rip)
                              (num iv)
                              (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                             with "[Hph' Hrip ]")
                       as "(Hph' & Hripdst)".
                     {
                       auto.
                       
                     }
                     {
                       iFrame.
                     }
*)
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                         (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                         (flg (flags_set_remove flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF).
                        (*   iExists (<[ZF:=0]>flagsmap).
                           iExists (arith_flags.Build_result false false  true false). *)
                           iFrame.
                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                           *)
                           iSplitR.
                           {
                             
                             done.
                           }
                           iSplitR.
                           {
                             done.
                           }
                           
                                                        
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               right.
               done.
             }
             split.
             {
               right.
               done.
             }
             split.
             {
               right.
               done.
             }
             left.
             done.
           }*)
                 }
           }
               {
               
                   iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (fl rflags)  (flg flagslist) (flg (flags_set_remove flagslist ZF))
                          with "[Hph Hflagslist]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated.
                   rename H1 into Hcr3lookupzfupdated.
                   rename H2 into Hriplookupzfupdated.
                   rename H3 into Hrlookupupdated.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))  (mem σ1)  (fl rflags)  (flg (flags_set_remove flagslist ZF)) (flg (flags_set_remove  (flags_set_remove flagslist ZF) OF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   rename H into Hrflagslookupzfupdated'.
                   rename H1 into Hcr3lookupzfupdated'.
                   rename H2 into Hriplookupzfupdated'.
                   rename H3 into Hrlookupupdated'.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))  (mem σ1)  (fl rflags)  (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                           (flg (flags_set_remove (flags_set_remove  (flags_set_remove flagslist ZF) OF) PF ))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
                   rename H into Hrflagslookupzfupdated''.
                   rename H1 into Hcr3lookupzfupdated''.
                   rename H2 into Hriplookupzfupdated''.
                   rename H3 into Hrlookupupdated''.

                   destruct ( arith_flags.SF  (arith_flags.res_overflow_to_flags w b ) ) eqn :Hsf.
                   {
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_remove (flags_set_remove  (flags_set_remove flagslist ZF) OF) PF ))
                           (flg (flags_set_add (flags_set_remove (flags_set_remove  (flags_set_remove flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }

                  (*   iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            (S n0)
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }


                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.
                     
                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.
                     *)
                     
                     unfold regset_set_flag in H0.
                     unfold regset_clear_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (flags_set_remove flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))) (flags_set_remove (flags_set_remove flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)))
                                 (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_remove flagslist ZF)
                                                     (flags_set_remove (flags_set_remove flagslist ZF) OF)
                                                     (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)
                                                     (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in H0.
                   
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                         (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                         (flg (flags_set_remove flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF).
                          (* iExists (<[ZF:=0]>flagsmap).
                           
                           iExists (arith_flags.Build_result  false false false true). *)
                           iFrame.
                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                           *)
                           iSplitR.
                           {
                             
                             done.
                           }
                           iSplitR.
                           {
                             
                             done.
                           }
                           
                           
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               right.
               done.
             }
             split.
             {
               right.
               done.
             }
             split.
             {
               left.
               done.
             }
             right.
             done.
           }*)
    }
                   {
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_remove (flags_set_remove  (flags_set_remove flagslist ZF) OF) PF ))
                           (flg (flags_set_remove (flags_set_remove (flags_set_remove  (flags_set_remove flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }


                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.

                  (*   iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            (S n0)
                            0
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }

                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.
                     *)
                     
                     unfold regset_set_flag in H0.
                     unfold regset_clear_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (flags_set_remove flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))) (flags_set_remove (flags_set_remove flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)))
                                 (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_remove flagslist ZF)
                                                     (flags_set_remove (flags_set_remove flagslist ZF) OF)
                                                     (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)
                                                     (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in H0.
                   
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                         (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                         (flg (flags_set_remove flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove(flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                    assert( <[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                 (num w)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                     rewrite  <- (flaglist_lookup_eq  (<[ir r:=num w]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                                   (flg (flags_set_remove flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF).
                         (*  iExists (<[ZF:=0]>flagsmap).
                           iExists (arith_flags.Build_result  false false false false). *)
                           
                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                            *)
                           iFrame.
                           iSplitR.
                           {
                             
                             done.
                           }
                           
                           iSplitR.
                           {
                             
                             done.
                           }

                           
                           iLeft.
                           iFrame.
                           iPureIntro.
                           exists p.
                           done.
                   }
               }

             }
           }

          }
          (**)

          {
            unfold apply_arith_flags in H0.
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     simpl in H0.
                   iMod (x64h_store_reg_dep (reg σ1) (mem σ1)  (fl rflags)  (flg flagslist) (flg (flags_set_add flagslist ZF))
                          with "[Hph Hflagslist]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated.
                   rename H1 into Hcr3lookupzfupdated.
                   rename H2 into Hriplookupzfupdated.
                   rename H3 into Hrlookupupdated.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))  (mem σ1)  (fl rflags)  (flg (flags_set_add flagslist ZF)) (flg (flags_set_remove  (flags_set_add flagslist ZF) OF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   rename H into Hrflagslookupzfupdated'.
                   rename H1 into Hcr3lookupzfupdated'.
                   rename H2 into Hriplookupzfupdated'.
                   rename H3 into Hrlookupupdated'.
                   
                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))  (mem σ1)  (fl rflags)  (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                           (flg (flags_set_add (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      
                   rename H into Hrflagslookupzfupdated''.
                   rename H1 into Hcr3lookupzfupdated''.
                   rename H2 into Hriplookupzfupdated''.
                   rename H3 into Hrlookupupdated''.


                   iMod (x64h_store_reg_dep   (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))
                           (mem σ1)
                           (fl rflags)
                           (flg (flags_set_add (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ))
                           (flg (flags_set_remove (flags_set_add (flags_set_remove  (flags_set_add flagslist ZF) OF) PF ) SF))
                          with "[Hph Hdst]")
                     as "(Hph & Hdst)".
                   
                   {
                     auto.
                   }
                   {
                     iFrame.
                   }
                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
                   
                   
                   rename H into Hrflagslookupzfupdated'''.
                   rename H1 into Hcr3lookupzfupdated'''.
                   rename H2 into Hriplookupzfupdated'''.
                   rename H3 into Hrlookupupdated'''.
              
                   iMod  (x64h_store_reg_dep
                            ((<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]>
                                  (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                            (mem σ1)  (ir rip)
                            (num iv)
                            (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                           with "[Hph Hrip ]")
                     as "(Hph' & Hripdst)".
                   {
                     auto.
                     
                   }
                   {
                     iFrame.
                   }

                  (*   iDestruct "Hflags" as (bzf) "[Hflagsmapauth Hflagzf]".*)
                   iMod  (gen_flag_update'
                            flagsmap  ZF
                            (S n0)
                            1
                           with "[Hflags Hzf ]")
                     as "(Hflagsmapauth & Hflagzf)".
                   {
                     iFrame.                     
                   }


                   iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=1]> flagsmap) ZF (DfracOwn 1) 1 with "Hflagsmapauth") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hflagzf").
                   iDestruct "Hzflookup" as "[Hlookup [Hflagsmapauth Hflagzf]]".

                   
                   iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
                   
                   iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".

                   rename H into Hrflagslookupzfupdated''''.
                   rename H1 into Hcr3lookupzfupdated''''.
                   rename H2 into Hriplookupzfupdated''''.
                     
                   unfold exec_step in H0.
                   unfold exec_step in H0.
                   unfold exec_state in H0.
                   unfold exec_instr in H0.
                   unfold mov_instr in H0.
                   unfold move_arith in H0.
                   unfold cmp_instr in H0.
                   unfold arith_instr in H0.
                   unfold arith_instr_new in H0.
                   unfold arith_instr in H0.
                   
                   
                   unfold reg_reg in H0.
                   

                   
                   
     
                     
                     simpl in H0.
                     unfold wminus_check in H0.
                     unfold wplus_check in H0.
                     simpl .
                     
                     unfold  NToWord_overflow in H0.
                     unfold apply_arith_flags in H0.
                  
            
                     unfold apply_arith_flags in H0.
                     unfold wordBin_check in H0.
                     
                     
                     unfold apply_arith_flags in H0.
                     
                     unfold wordBin_check in H0.
                     
                     (*
                     rewrite  Hsf in H0.
                     rewrite  Hpf in H0.
                     rewrite  Hof in H0.
                     rewrite  Hzf in H0.
                     *)
                     
                     unfold regset_set_flag in H0.
                     unfold regset_clear_flag in H0.
                     destruct (flaglist_lookup_eq  (regToregset σ1.(reg)) flagslist ); first by auto .

                     destruct (flaglist_lookup_eq  (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (flags_set_add flagslist ZF) ); first by auto.
                     destruct   (flaglist_lookup_eq
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (flags_set_remove (flags_set_add flagslist ZF) OF) );first by auto.
                     
                     destruct (flaglist_lookup_eq 
                                 
                                 (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (fl rflags)
                                    (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)))
                                 (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) );first by auto.
                     
                     
                     
                     rewrite   (regset_regmap_eq σ1.(reg)
                                                     (flags_set_add flagslist ZF)
                                                     (flags_set_remove (flags_set_add flagslist ZF) OF)
                                                     (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)
                                                     (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)
                              )   in H0.
                     
                     
                     
                     rewrite  <-  (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in H0.
                   
                     
                     iEval (rewrite <- (map_nested_eq (fl rflags)
                                         (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                         (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                         (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                         (flg (flags_set_add flagslist ZF))
                                         σ1.(reg))) in "Hph'".
                    
                     
                     unfold regset_add_rip_nat in H0.
                     unfold regset_add_rip in H0.
                     unfold regset_set_rip in H0.
                     
                     unfold maptoreg in H0.
                     unfold regset_replace in H0.
                     unfold regToregset in H0.
                     
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated''''.
                     
             
                     rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated''''.
                     

                     assert( <[ir r:=num (WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0)]>
                               (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) !! fl rflags =
                               Some (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))).
                    {
                      rewrite (reg_lookup_eq_ext
                                 (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                 (fl rflags) (ir r)
                                 (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                 (num WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0)).
                      done.
                      done.
                      rewrite    <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hrflagslookupzfupdated'''.
                      done.
                    }

                    
                    rewrite  <- (flaglist_lookup_eq  (<[ir r:=num WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0]>
                                                       (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                                 (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF) ) in H0;last by auto.


                     
                    rewrite  <- (map_nested_eq (fl rflags)
                                   (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                                   (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                                   (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                                   (flg (flags_set_add flagslist ZF))
                                   σ1.(reg)) in Hriplookupzfupdated'''.

                       
                     assert (regset_get_num (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)) (ir rip) = iv).
                     {
                       
                       unfold regset_get_num.
                       
                       unfold regset_get.
                       
                       rewrite Hriplookupzfupdated'''.
                       done.
                     }
                     rewrite H1 in H0.
                     (*
rewrite   (regset_includes_general  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                                                        
                                 w
                                 (ir r))   in H0.
                       *)
                     destruct σ2 as [Hcpu2 [Hreg2 Hmem2]].
                     
                     inversion H0.
                     
                     rename H6 into Hmem.
                     rename H5 into Hreg.
                     
                     iModIntro. iSplit=> //.
                     

                     iSplitL "Hph'".
                     {
                       iDestruct "Hph'" as "[Hphm Hphr]".
                       iFrame "Hphm".
                       unfold gen_reg_interp_ctx.
                       unfold gen_reg_interp.
                       rewrite Hreg.
                       simpl.
                       iFrame.
                     }
                     
                     iApply "Hpost".
                           
                     iNext.
                           
                           iFrame "Hcr3".
                           unfold P'.
                           iSplitR.
                           {
                             done.
                           }
                           
                           iExists (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF).
                          (* iExists (<[ZF:=0]>flagsmap).
                           
                           iExists (arith_flags.Build_result  false false false true). *)
                           iFrame.
                           (*
                           iSplitL "Hripdst";iFrame.
                           done.
                           *)
                           iSplitR.
                           {
                             
                             done.
                           }
                           iSplitR.
                           {
                             
                             done.
                           }
                           
                           iRight.
                           iFrame.
                           iPureIntro.
                           done.
                           (*
                           unfold wordBin_check in Haddcheck.
                           iExists w, b.
                           
                           
                           iSplitR.
                           {
                             
             done.
           }
           iFrame.
           
           unfold Pflag_applied.
           {
             
             iPureIntro.
             split.
             {
               right.
               done.
             }
             split.
             {
               right.
               done.
             }
             split.
             {
               left.
               done.
             }
             right.
             done.
           }*)
          }
         }

    
Qed.

End  wpd_cmp_reg64_reg64.
