(*
---------------------------------------------------------------------------------
| Title: wpd_and_reg64_reg64.v                                                   |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |   
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| ASM-Signature: and reg64 reg64                                                 |
| Desc: This file includes the proof of the instruction bitwise-anding           |
| a register value with another register value, sets the rflags register         |
|                                                                                |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
| wpd_and_reg64_reg64.v just sets the rflags register and returns the bitwise    |
|                                                                                |
-------------------------------------------------------------------------------
 *)
From iris.algebra Require Import excl_auth .
From iris.algebra Require Import mono_nat mono_list gmap_view gset.

From x64iris Require Import current_axioms machine_defs machine_lemmas notation x64semantics wp_state_interp
   gen_reg gen_mem reg_rules mem_rules wp_hoare_d  phys_mem_pointsto wp_seq   pointwise vprop .
From AMD64 Require Import Word Instructions.
Require Import Setoid ListSet.
Require Import Coq.Init.Logic.

  
Section wpd_and_reg64_reg64.
  Context `{!heapG Σ}  . 

     
         Definition Pflag_applied_pre (w:word 64) b  : vProp  Σ :=
      (⌜( arith_flags.ZF  (arith_flags.res_overflow_to_flags w b ) ) = true (*∨
    ( ¬ arith_flags.ZF  (arith_flags.res_overflow_to_flags w b))  *)⌝) ∗ 


  (⌜(*( arith_flags.OF  (arith_flags.res_overflow_to_flags w b)  ) ∨*)
     ( arith_flags.OF  (arith_flags.res_overflow_to_flags w b)  ) = false ⌝) ∗


   (⌜( arith_flags.SF  (arith_flags.res_overflow_to_flags w b)  ) = true (*∨
      ( ¬ arith_flags.SF  (arith_flags.res_overflow_to_flags w b)  )*)⌝) ∗


    (⌜( arith_flags.PF  (arith_flags.res_overflow_to_flags w b) ) = false(*∨
       ( ¬ arith_flags.PF  (arith_flags.res_overflow_to_flags w b)  )*)⌝).

     
   Definition Pflag_applied (w:word 64) b flagslist : vProp  Σ :=
     ⌜ arith_flags.ZF  (arith_flags.res_overflow_to_flags w b) = true  ∧ flags_set_contains flagslist ZF  ⌝  ∗ 


    ⌜ arith_flags.OF  (arith_flags.res_overflow_to_flags w b) = false  ∧ ¬ flags_set_contains flagslist OF  ⌝ ∗


   ⌜ arith_flags.SF  (arith_flags.res_overflow_to_flags w b) = true  ∧ flags_set_contains flagslist SF ⌝  ∗
 

    ⌜ arith_flags.PF  (arith_flags.res_overflow_to_flags w b) = false  ∧ ¬ flags_set_contains flagslist PF ⌝.
    
    Definition Parith_applied_0 (rv mv:word 64) flagslist : vProp  Σ :=      
  ⌜   (wordToN rv + wordToN ( mv))%N  = 0%N  ⌝ ∗ Pflag_applied (wzero' 64) false  flagslist .

    Definition Parith_applied_N (rv mv:word 64) flagslist : vProp  Σ :=
      ∃ p w b,
      ⌜ (wordToN rv + wordToN ( mv))%N  = N.pos p ∧ ( (w,b) = posToWord_overflow 64 p) ⌝ ∗ Pflag_applied w b flagslist.

     Definition Parith_applied_0_pre (rv mv:word 64) (*flagslist*) : vProp  Σ :=
      
  ⌜   (wordToN rv + wordToN ( mv))%N  = 0%N  ⌝ (*flagslist*) .

    Definition Parith_applied_N_pre (rv mv:word 64) (*flagslist *): vProp  Σ :=
      ∃ p w b,

        ⌜ (wordToN rv + wordToN ( mv))%N  = N.pos p ∧ ( (w,b) = posToWord_overflow 64 p) ⌝ .
    
    Definition P raddr r  mv  rv iv   flagslist P_frame : vProp Σ :=
      (
        (ir rip)  ↦ᵣ (num iv) ∗
        (ir raddr)  ↦ᵣ ( num mv) ∗
        (fl rflags)  ↦ᵣ (flg flagslist) ∗ 
      (ir r )  ↦ᵣ (num rv) ∗ 
       P_frame  
   )%I.

    (** *set applied  *)
    
    Definition set_ZF_applied flagslist := set_union flagseq_dec [ZF]  flagslist .
    Definition set_PF_applied flagslist := set_diff flagseq_dec  flagslist [PF].
    Definition set_OF_applied flagslist := set_diff flagseq_dec  flagslist [OF].
    Definition set_SF_applied flagslist := set_union flagseq_dec [SF]  flagslist .
    Definition set_flags_applied flagslist :=  set_SF_applied (set_PF_applied (set_OF_applied (set_ZF_applied flagslist) )).
    
    Definition P'  raddr r (rv :word 64)  (mv:word 64) (iv:word 64)   P_frame : vProp Σ :=
      (
        ∃ (flaglistpost:flags_set),
          (ir rip)  ↦ᵣ (num (WordImpl.wplus iv (WordImpl.from_nat 64 3))) ∗
            (ir raddr)  ↦ᵣ (num mv) ∗ 
          (fl rflags)  ↦ᵣ (flg  flaglistpost ) ∗
          (*( ( Parith_applied_N mv (WordImpl.concat (WordImpl.zero 32) imm) (set_flags_applied flagslist) ∨
              ( Parith_applied_0 mv (WordImpl.concat (WordImpl.zero 32) imm) (set_flags_applied flagslist)))) ∗*)

      (ir r )  ↦ᵣ num (rv ^& mv)       ∗ 
       P_frame  
   )%I.
  
    Definition qone := 1%Qp.
    Print mov_mem64_imm32.
    Lemma wpd_and_reg64_reg64 s E es raddr r flagslist  (mv rv iv :word 64)   (cr3val:word 64)   P_frame:
      
     
      wpd_def es  s E ( P'  raddr r rv mv iv P_frame ) cr3val -∗  
          wpd_def (ISeq (ISingleton (Instructions.and (arith_reg64_reg64 r raddr))) es) s E ( P  raddr r mv  rv iv flagslist  P_frame) cr3val.
  Proof.

    iIntros  "Hpost".    
    
    iDestruct ("Hpost" with "[% //]") as "Hpost".
    
    iIntros (HT) "Hpre".
    iDestruct "Hpre" as  "[Hcr3 [Hrip [Hraddr  [Hflagslist   [Hr  HPframe]]]]]".
    
   (*
         iDestruct "HflagsNapplied" as "[% [%  [% % ]]]".
         rename H into Hzf. rename H0 into Hof . rename H1 into Hsf.  rename H2 into Hpf.
         *)
         
         iApply wp_seq.
         
         iApply wp_lift_atomic_head_step_no_fork; first done.
         iIntros (σ1 ns κ κs n) "Hstate". iModIntro. iSplit.
         {
           iDestruct "Hr" as "[Hr Hrpure]".
           iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
           iDestruct "Hraddr" as "[Hraddr Hraddrpure]".
           iDestruct (exploit_register_regval _ _ (ir raddr) _ _ with "[$]") as "%".
                 
           intro_state_interp.
             iPureIntro. red.
    (*head_reducible.*)

    (* ∀ (σ : machine_base.state) (i : instr) (σ' : machine_base.state), σ' = exec_step i σ → lang.head_step (ISingleton i) σ [[]]%V (skip)%E σ' [[]]%V *)

     
     
    (*head_reducible.*)
    assert (exists σ', Some σ' = exec_step (Instructions.and (arith_reg64_reg64 r raddr)) σ1). {
     {
    unfold exec_step.

    unfold exec_state.
    unfold exec_instr.
    unfold and_instr.
    unfold arith_instr.
    unfold arith_instr_new.
    unfold arith_instr.
    unfold reg_reg.
    unfold wminus_check.
    unfold wplus_check.
    unfold wordBin_check.
    
    destruct (ireg_lookup_eq σ1.(reg) r rv);first by auto.
    destruct (ireg_lookup_eq σ1.(reg) raddr mv);first by auto.
    simpl.

    eexists _. done.



     }
    }
    
      destruct H1 as [σ' Heq].

   exists []. exists ISkip. exists σ'. exists []. constructor. assumption.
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
         iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
         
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
         unfold and_instr in H0.
         
         unfold arith_instr in H0.
         unfold arith_instr_new in H0.
         unfold arith_instr in H0.
         
         unfold reg_reg in H0.
     

         unfold apply_arith_flags in H0.
        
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
      
      destruct ( arith_flags.ZF  (arith_flags.res_overflow_to_flags (rv ^& mv) false ) ) eqn :Hzf.
      {

        destruct ( arith_flags.OF  (arith_flags.res_overflow_to_flags (rv ^& mv) false ) ) eqn :Hof.
        {
          destruct ( arith_flags.PF  (arith_flags.res_overflow_to_flags (rv ^& mv) false ) ) eqn :Hpf.
          
           {
              
            destruct ( arith_flags.SF  (arith_flags.res_overflow_to_flags (rv ^& mv) false ) ) eqn :Hsf.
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

      iMod (x64h_store_reg_dep   ( <[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]>
                         (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)]>
                            (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]>
                               (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))))
              (mem σ1)
              (ir r)
              (num rv)
              (num  (rv ^& mv))
            with "[Hph Hr]")
       as "(Hr' & Hrdst)".
     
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
     rename H3 into Hrlookupupdated''''.
     
  unfold exec_step in H0.
  unfold exec_step in H0.
  unfold exec_state in H0.
  unfold exec_instr in H0.
  unfold mov_instr in H0.
  unfold move_arith in H0.
  unfold and_instr in H0.
  unfold arith_instr in H0.
  unfold arith_instr_new in H0.
  unfold arith_instr in H0.

  
  unfold reg_reg in H0.


  
    
   
            unfold regset_set_flag in H0.
            rewrite <- (reg_lookup_flaglist_imp σ1.(reg) (regToregset σ1.(reg)) flagslist) in H0;  auto .
            unfold regset_clear_flag in H0.
            rewrite <- (reg_lookup_flaglist_imp ( <[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)) (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (flags_set_add flagslist ZF)) in H0;   auto.
            
            
            rewrite  <- (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_add flagslist ZF) OF))) (flags_set_add (flags_set_add flagslist ZF) OF)) in H0 ;  auto.

            
            
            rewrite <-  (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))

                         (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_add flagslist ZF) OF))) (fl rflags)
                                                (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)))
                         (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)) in H0.
            2:{
             auto.
            }

            
  
            rewrite  (regset_regmap_eq σ1.(reg)
                                              
                                              (flags_set_add flagslist ZF)
                                              (flags_set_add (flags_set_add flagslist ZF) OF)

                                              (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)

                                              (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)
                                )   in H0.

            
          
          

          rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                  (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                  (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                  (flg (flags_set_add flagslist ZF))
                  σ1.(reg)) in H0.
                
          simpl in H0.
          
          rewrite <-  (regset_fold (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                            r
                            (rv ^& mv)) in H0.
              
          
                      


         iMod  (x64h_store_reg_dep
(<[ir r:=num (rv ^& mv)]>
               (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]>
                  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)]>
                     (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]>
                        (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                      
                      (mem σ1)  (ir rip)
                      (num iv)
                    (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                    with "[Hr' Hrip ]")
              as "(Hph & Hripdst)".
                {
                  auto.
                  
                }
                {
                  iFrame.
                }


             

                  iEval (rewrite <- (map_nested_eq (fl rflags)
                  (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                  (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                  (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                  (flg (flags_set_add flagslist ZF))
                  σ1.(reg))) in "Hph".


                
                unfold regset_add_rip_nat in H0.
                
                unfold regset_add_rip in H0.
                unfold regset_set_rip in H0.
 
(*               *)
                 rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                  (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                  (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                  (flg (flags_set_add flagslist ZF))
                  σ1.(reg)) in Hriplookupzfupdated''''.

                rewrite <- (ireg_lookup_eq  (<[ir r:=num (rv ^& mv)]>
                                              (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                             rip iv) in H0.
                2:{
                  auto.
                }
                
               rewrite <- (regset_includes_general_reg (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                 
                            (WordImpl.wplus iv (WordImpl.from_nat 64 3))
                            rip) in H0.
                   
                destruct (some_state_eq σ2
                                         {|
         machine_base.cpu := σ1.(machine_base.cpu);
         reg := <[ir rip:=num (WordImpl.wplus iv (WordImpl.from_nat 64 3))]>
                  (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)));
         mem := PhysMemTomem (memToPhysMem σ1.(mem)) |}) in H0; first auto.
                
                
            destruct H1 as [Hreg [Hmem Hstateeq]]. 
            rewrite  Hstateeq.
            rewrite pmemTomem.
           
            iFrame "Hph".
            
           iModIntro. iSplit=> //.
           

           iApply "Hpost".
           
           iNext.

           iFrame "Hcr3".
           unfold P'.
           iSplitR.
           {
             done.
           }
           
           iExists (flags_set_add (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF).
           iSplitL "Hripdst";iFrame.
           done.
          
           iSplitR.
           {
             
             done.
           }
           
           
           done.
           done.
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

     
      iMod (x64h_store_reg_dep   ( <[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]>
                         (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)]>
                            (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]>
                               (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))))
              (mem σ1)
              (ir r)
              (num rv)
              (num (rv ^& mv) )
            with "[Hph Hr]")
       as "(Hr' & Hrdst)".
     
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
     rename H3 into Hrlookupupdated''''.
  unfold exec_step in H0.
  unfold exec_step in H0.
  unfold exec_state in H0.
  unfold exec_instr in H0.
  unfold mov_instr in H0.
  unfold move_arith in H0.
  unfold and_instr in H0.
  unfold arith_instr in H0.
  unfold arith_instr_new in H0.
  unfold arith_instr in H0.

  
  unfold reg_reg in H0.

  

            unfold regset_set_flag in H0.
            rewrite <- (reg_lookup_flaglist_imp σ1.(reg) (regToregset σ1.(reg)) flagslist) in H0;  auto .
            unfold regset_clear_flag in H0.

            rewrite <- (reg_lookup_flaglist_imp ( <[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)) (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (flags_set_add flagslist ZF)) in H0;   auto.
            
            
            rewrite  <- (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_add flagslist ZF) OF))) (flags_set_add (flags_set_add flagslist ZF) OF)) in H0 ;  auto.

            
            
            rewrite <-  (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))

                         (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_add flagslist ZF) OF))) (fl rflags)
                                                (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)))
                         (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)) in H0.
            2:{
             auto.
            }
          
  

                 rewrite  (regset_regmap_eq σ1.(reg)
                                              
                                              (flags_set_add flagslist ZF)
                                              (flags_set_add (flags_set_add flagslist ZF) OF)

                                              (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)

                                              (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)
                                )   in H0.

            
          
          

          rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                  (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                  (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                  (flg (flags_set_add flagslist ZF))
                  σ1.(reg)) in H0.
                
          simpl in H0.
          
          rewrite <-  (regset_fold (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                            r
                            (rv ^& mv)) in H0.
              
          
                      


         iMod  (x64h_store_reg_dep
(<[ir r:=num (rv ^& mv)]>
               (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]>
                  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF)]>
                     (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]>
                        (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                      
                      (mem σ1)  (ir rip)
                      (num iv)
                    (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                    with "[Hr' Hrip ]")
              as "(Hph & Hripdst)".
                {
                  auto.
                  
                }
                {
                  iFrame.
                }


             

                  iEval (rewrite <- (map_nested_eq (fl rflags)
                  (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                  (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                  (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                  (flg (flags_set_add flagslist ZF))
                  σ1.(reg))) in "Hph".


                
                unfold regset_add_rip_nat in H0.
                
                unfold regset_add_rip in H0.
                unfold regset_set_rip in H0.
                
                 rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                  (flg (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                  (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                  (flg (flags_set_add flagslist ZF))
                  σ1.(reg)) in Hriplookupzfupdated''''.

                rewrite <- (ireg_lookup_eq  (<[ir r:=num (rv ^& mv)]>
                                              (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                             rip iv) in H0.
                2:{
                  auto.
                }
                
               rewrite <- (regset_includes_general_reg (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                 
                            (WordImpl.wplus iv (WordImpl.from_nat 64 3))
                            rip) in H0.
                   
                destruct (some_state_eq σ2
                                         {|
         machine_base.cpu := σ1.(machine_base.cpu);
         reg := <[ir rip:=num (WordImpl.wplus iv (WordImpl.from_nat 64 3))]>
                  (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)));
         mem := PhysMemTomem (memToPhysMem σ1.(mem)) |}) in H0; first auto.
                
                
            destruct H1 as [Hreg [Hmem Hstateeq]]. 
            rewrite  Hstateeq.
            rewrite pmemTomem.
           
            iFrame "Hph".
            
           iModIntro. iSplit=> //.
           

           iApply "Hpost".
           
           iNext.

           iFrame "Hcr3".
           unfold P'.
           iSplitR.
           {
             done.
           }
           
           iExists (flags_set_remove (flags_set_add (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF).
           iSplitL "Hripdst";iFrame.
           done.
          
           iSplitR.
           {
             
             done.
           }
           
           done.
           done.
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
      

             rename H3 into Hrlookupupdated.
             rename H into Hrflagslookupzfupdated.
             rename H1 into Hcr3lookupzfupdated.
             rename H2 into Hriplookupzfupdated.
      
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
      

             rename H3 into Hrlookupupdated'.
           
      rename H into Hrflagslookupzfupdated'.
      rename H1 into Hcr3lookupzfupdated'.
      rename H2 into Hriplookupzfupdated'.
      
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
      

             rename H3 into Hrlookupupdated''.
           
      rename H into Hrflagslookupzfupdated''.
      rename H1 into Hcr3lookupzfupdated''.
      rename H2 into Hriplookupzfupdated''.

        iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
     
     iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".

     iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".

     iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
       
   
     rename H into Hrflagslookupzfupdated''''.
     rename H1 into Hcr3lookupzfupdated''''.
     rename H2 into Hriplookupzfupdated''''.
     rename H3 into Hrlookupupdated''''.

     
      (** *destruct SF *)

      destruct ((arith_flags.res_overflow_to_flags (rv ^& mv) false).(arith_flags.SF)) eqn:Hsfinner.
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
      

             rename H3 into _Hrlookupupdated''.
           
      rename H into _Hrflagslookupzfupdated''.
      rename H1 into _Hcr3lookupzfupdated''.
      rename H2 into _Hriplookupzfupdated''.

       iMod (x64h_store_reg_dep   ( <[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]>
                         (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)]>
                            (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]>
                               (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))))
              (mem σ1)
              (ir r)
              (num rv)
              (num (rv ^& mv) )
            with "[Hph Hr]")
       as "(Hr' & Hrdst)".
     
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

       
   
     rename H into _Hrflagslookupzfupdated''''.
     rename H1 into _Hcr3lookupzfupdated''''.
     rename H2 into _Hriplookupzfupdated''''.
     rename H3 into _Hrlookupupdated''''.

   (*** * sti *)
 unfold exec_step in H0.
  unfold exec_step in H0.
  unfold exec_state in H0.
  unfold exec_instr in H0.
  unfold mov_instr in H0.
  unfold move_arith in H0.
  unfold and_instr in H0.
  unfold arith_instr in H0.
  unfold arith_instr_new in H0.
  unfold arith_instr in H0.

  
  unfold reg_reg in H0.
  

  

            unfold regset_set_flag in H0.
            rewrite <- (reg_lookup_flaglist_imp σ1.(reg) (regToregset σ1.(reg)) flagslist) in H0;  auto .
            unfold regset_clear_flag in H0.
            rewrite <- (reg_lookup_flaglist_imp ( <[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)) (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (flags_set_add flagslist ZF)) in H0;   auto.
            
            
            rewrite  <- (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_add flagslist ZF) OF))) (flags_set_add (flags_set_add flagslist ZF) OF)) in H0 ;  auto.

            
            
            rewrite <-  (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))

                         (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_add flagslist ZF) OF))) (fl rflags)
                                                (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)))
                         (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)) in H0.
            2:{
             auto.
            }
          
  
               rewrite  (regset_regmap_eq σ1.(reg)
                                              
                                              (flags_set_add flagslist ZF)
                                              (flags_set_add (flags_set_add flagslist ZF) OF)

                                              (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)

                                              (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)
                                )   in H0.

            
          
          

          rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                  (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                  (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                  (flg (flags_set_add flagslist ZF))
                  σ1.(reg)) in H0.
                
          simpl in H0.
          
          rewrite <-  (regset_fold (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                            r
                            (rv ^& mv)) in H0.
              
          
                      


         iMod  (x64h_store_reg_dep
(<[ir r:=num (rv ^& mv)]>
               (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]>
                  (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)]>
                     (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]>
                        (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                      
                      (mem σ1)  (ir rip)
                      (num iv)
                    (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                    with "[Hr' Hrip ]")
              as "(Hph & Hripdst)".
                {
                  auto.
                  
                }
                {
                  iFrame.
                }


             

                  iEval (rewrite <- (map_nested_eq (fl rflags)
                  (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                  (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                  (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                  (flg (flags_set_add flagslist ZF))
                  σ1.(reg))) in "Hph".


                
                unfold regset_add_rip_nat in H0.
                
                unfold regset_add_rip in H0.
                unfold regset_set_rip in H0.
                
                 rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                  (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                  (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                  (flg (flags_set_add flagslist ZF))
                  σ1.(reg)) in _Hriplookupzfupdated''''.

                rewrite <- (ireg_lookup_eq  (<[ir r:=num (rv ^& mv)]>
                                              (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                             rip iv) in H0.
                2:{
                  auto.
                }
                
               rewrite <- (regset_includes_general_reg (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                 
                            (WordImpl.wplus iv (WordImpl.from_nat 64 3))
                            rip) in H0.
                   
                destruct (some_state_eq σ2
                                         {|
         machine_base.cpu := σ1.(machine_base.cpu);
         reg := <[ir rip:=num (WordImpl.wplus iv (WordImpl.from_nat 64 3))]>
                  (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)));
         mem := PhysMemTomem (memToPhysMem σ1.(mem)) |}) in H0; first auto.
                
                
            destruct H1 as [Hreg [Hmem Hstateeq]]. 
            rewrite  Hstateeq.
            rewrite pmemTomem.
           
            iFrame "Hph".
            
           iModIntro. iSplit=> //.
           

           iApply "Hpost".
           
           iNext.

           iFrame "Hcr3".
           unfold P'.
           iSplitR.
           {
             done.
           }
           
           iExists (flags_set_add (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF).
           iSplitL "Hripdst";iFrame.
           done.
          
           iSplitR.
           {
             
             done.
           }
           done.
           done.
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
       iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
  
      iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".

      iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".
  iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
      

             rename H3 into _Hrlookupupdated''.
           
      rename H into _Hrflagslookupzfupdated''.
      rename H1 into _Hcr3lookupzfupdated''.
      rename H2 into _Hriplookupzfupdated''.

       iMod (x64h_store_reg_dep   ( <[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]>
                         (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)]>
                            (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]>
                               (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))))
              (mem σ1)
              (ir r)
              (num rv)
              (num (rv ^& mv) )
            with "[Hph Hr]")
       as "(Hr' & Hrdst)".
     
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

       
   
     rename H into _Hrflagslookupzfupdated''''.
     rename H1 into _Hcr3lookupzfupdated''''.
     rename H2 into _Hriplookupzfupdated''''.
     rename H3 into _Hrlookupupdated''''.

   (*** * sti *)
 unfold exec_step in H0.
  unfold exec_step in H0.
  unfold exec_state in H0.
  unfold exec_instr in H0.
  unfold mov_instr in H0.
  unfold move_arith in H0.
  unfold and_instr in H0.
  unfold arith_instr in H0.
  unfold arith_instr_new in H0.
  unfold arith_instr in H0.

  
  unfold reg_reg in H0.
  

  

            unfold regset_set_flag in H0.
            rewrite <- (reg_lookup_flaglist_imp σ1.(reg) (regToregset σ1.(reg)) flagslist) in H0;  auto .
            unfold regset_clear_flag in H0.
            rewrite <- (reg_lookup_flaglist_imp ( <[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)) (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (flags_set_add flagslist ZF)) in H0;   auto.
            
            
            rewrite  <- (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_add flagslist ZF) OF))) (flags_set_add (flags_set_add flagslist ZF) OF)) in H0 ;  auto.

            
            
            rewrite <-  (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))

                         (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_add flagslist ZF) OF))) (fl rflags)
                                                (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)))
                         (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)) in H0.
            2:{
             auto.
            }
          
  
               rewrite  (regset_regmap_eq σ1.(reg)
                                              
                                              (flags_set_add flagslist ZF)
                                              (flags_set_add (flags_set_add flagslist ZF) OF)

                                              (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)

                                              (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)
                                )   in H0.

            
          
          

          rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                  (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                  (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                  (flg (flags_set_add flagslist ZF))
                  σ1.(reg)) in H0.
                
          simpl in H0.
          
          rewrite <-  (regset_fold (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                            r
                            (rv ^& mv)) in H0.
              
          
                      


         iMod  (x64h_store_reg_dep
(<[ir r:=num (rv ^& mv)]>
               (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]>
                  (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF)]>
                     (<[fl rflags:=flg (flags_set_add (flags_set_add flagslist ZF) OF)]>
                        (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                      
                      (mem σ1)  (ir rip)
                      (num iv)
                    (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                    with "[Hr' Hrip ]")
              as "(Hph & Hripdst)".
                {
                  auto.
                  
                }
                {
                  iFrame.
                }


             

                  iEval (rewrite <- (map_nested_eq (fl rflags)
                  (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                  (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                  (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                  (flg (flags_set_add flagslist ZF))
                  σ1.(reg))) in "Hph".


                
                unfold regset_add_rip_nat in H0.
                
                unfold regset_add_rip in H0.
                unfold regset_set_rip in H0.
                  rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF))
                  (flg (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF))
                  (flg (flags_set_add (flags_set_add flagslist ZF) OF))
                  (flg (flags_set_add flagslist ZF))
                  σ1.(reg)) in _Hriplookupzfupdated''''.

                rewrite <- (ireg_lookup_eq  (<[ir r:=num (rv ^& mv)]>
                                              (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                             rip iv) in H0.
                2:{
                  auto.
                }
                
               rewrite <- (regset_includes_general_reg (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                 
                            (WordImpl.wplus iv (WordImpl.from_nat 64 3))
                            rip) in H0.
                   
                destruct (some_state_eq σ2
                                         {|
         machine_base.cpu := σ1.(machine_base.cpu);
         reg := <[ir rip:=num (WordImpl.wplus iv (WordImpl.from_nat 64 3))]>
                  (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)));
         mem := PhysMemTomem (memToPhysMem σ1.(mem)) |}) in H0; first auto.
                
                
            destruct H1 as [Hreg [Hmem Hstateeq]]. 
            rewrite  Hstateeq.
            rewrite pmemTomem.
           
            iFrame "Hph".
            
           iModIntro. iSplit=> //.
           

           iApply "Hpost".
           
           iNext.

           iFrame "Hcr3".
           unfold P'.
           iSplitR.
           {
             done.
           }
           
           iExists (flags_set_remove (flags_set_remove (flags_set_add (flags_set_add flagslist ZF) OF) PF) SF).
           iSplitL "Hripdst";iFrame.
           done.
          
           iSplitR.
           {
             
             done.
           }
         
           done.
           done.
           }  
           }
           }

      

        {
          

          destruct ( arith_flags.PF  (arith_flags.res_overflow_to_flags (rv ^& mv) false ) ) eqn :Hpf.
          
          {
              
            destruct ( arith_flags.SF  (arith_flags.res_overflow_to_flags (rv ^& mv) false ) ) eqn :Hsf.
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
      

       rename H3 into Hrlookupupdated.
       
      rename H into Hrflagslookupzfupdated.
      rename H1 into Hcr3lookupzfupdated.
      rename H2 into Hriplookupzfupdated.

      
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
      

             rename H3 into Hrlookupupdated'.

      rename H into Hrflagslookupzfupdated'.
      rename H1 into Hcr3lookupzfupdated'.
      rename H2 into Hriplookupzfupdated'.
      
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
      

             rename H3 into Hrlookupupdated''.

      rename H into Hrflagslookupzfupdated''.
      rename H1 into Hcr3lookupzfupdated''.
      rename H2 into Hriplookupzfupdated''.
  
      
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
      

             rename H3 into Hrlookupupdated'''.

       
   
     rename H into Hrflagslookupzfupdated'''.
     rename H1 into Hcr3lookupzfupdated'''.
     rename H2 into Hriplookupzfupdated'''.

       iMod (x64h_store_reg_dep   ( <[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]>
                         (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]>
                            (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]>
                               (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))))
              (mem σ1)
              (ir r)
              (num rv)
              (num (rv ^& mv) )
            with "[Hph Hr]")
       as "(Hr' & Hrdst)".
     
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

       
   
     rename H into _Hrflagslookupzfupdated''''.
     rename H1 into _Hcr3lookupzfupdated''''.
     rename H2 into _Hriplookupzfupdated''''.
     rename H3 into _Hrlookupupdated''''.

     
         
    unfold exec_step in H0.
  unfold exec_step in H0.
  unfold exec_state in H0.
  unfold exec_instr in H0.
  unfold mov_instr in H0.
  unfold move_arith in H0.
  unfold and_instr in H0.
  unfold arith_instr in H0.
  unfold arith_instr_new in H0.
  unfold arith_instr in H0.

  
  unfold reg_reg in H0.
  


            unfold regset_set_flag in H0.

            rewrite <- (reg_lookup_flaglist_imp σ1.(reg) (regToregset σ1.(reg)) flagslist) in H0.
           2: {
             auto .
           }
           
            unfold regset_clear_flag in H0.
         
            rewrite  <- (reg_lookup_flaglist_imp ( <[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)) (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (flags_set_add flagslist ZF)) in H0;   auto.
            
            
            
            rewrite  <- (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (flags_set_remove (flags_set_add flagslist ZF) OF)) in H0 ;  auto.

            
            
            rewrite <-  (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))

                         (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (fl rflags)
                                                (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)))
                         (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)) in H0.
            2:{
             auto.
            }
          
  
               rewrite  (regset_regmap_eq σ1.(reg)
                                              
                                              (flags_set_add flagslist ZF)
                                              (flags_set_remove (flags_set_add flagslist ZF) OF)

                                              (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)

                                              (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)
                                )   in H0.

            
          
          

          rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                  (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                  (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                  (flg (flags_set_add flagslist ZF))
                  σ1.(reg)) in H0.
                
          simpl in H0.
          
          rewrite <-  (regset_fold (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                            r
                            (rv ^& mv)) in H0.
              
          
                      


         iMod  (x64h_store_reg_dep
(<[ir r:=num (rv ^& mv)]>
               (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]>
                  (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]>
                     (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]>
                        (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                      
                      (mem σ1)  (ir rip)
                      (num iv)
                    (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                    with "[Hr' Hrip ]")
              as "(Hph & Hripdst)".
                {
                  auto.
                  
                }
                {
                  iFrame.
                }


             

                  iEval (rewrite <- (map_nested_eq (fl rflags)
                  (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                  (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                  (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                  (flg (flags_set_add flagslist ZF))
                  σ1.(reg))) in "Hph".


                
                unfold regset_add_rip_nat in H0.
                
                unfold regset_add_rip in H0.
                unfold regset_set_rip in H0.
                 rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                  (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                  (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                  (flg (flags_set_add flagslist ZF))
                  σ1.(reg)) in _Hriplookupzfupdated''''.

                rewrite <- (ireg_lookup_eq  (<[ir r:=num (rv ^& mv)]>
                                              (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                             rip iv) in H0.
                2:{
                  auto.
                }
                
               rewrite <- (regset_includes_general_reg (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                 
                            (WordImpl.wplus iv (WordImpl.from_nat 64 3))
                            rip) in H0.
                   
                destruct (some_state_eq σ2
                                         {|
         machine_base.cpu := σ1.(machine_base.cpu);
         reg := <[ir rip:=num (WordImpl.wplus iv (WordImpl.from_nat 64 3))]>
                  (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)));
         mem := PhysMemTomem (memToPhysMem σ1.(mem)) |}) in H0; first auto.
                
                
            destruct H1 as [Hreg [Hmem Hstateeq]]. 
            rewrite  Hstateeq.
            rewrite pmemTomem.
           
            iFrame "Hph".
            
           iModIntro. iSplit=> //.
           

           iApply "Hpost".
           
           iNext.

           iFrame "Hcr3".
           unfold P'.
           iSplitR.
           {
             done.
           }
           
           iExists (flags_set_add (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF).
           iSplitL "Hripdst";iFrame.
           done.
          
           iSplitR.
           {
             
             done.
           }
         
           done.
           done.
           done.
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
      

       rename H3 into Hrlookupupdated.
       
      rename H into Hrflagslookupzfupdated.
      rename H1 into Hcr3lookupzfupdated.
      rename H2 into Hriplookupzfupdated.

      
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
      

             rename H3 into Hrlookupupdated'.

      rename H into Hrflagslookupzfupdated'.
      rename H1 into Hcr3lookupzfupdated'.
      rename H2 into Hriplookupzfupdated'.
      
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
      

             rename H3 into Hrlookupupdated''.

      rename H into Hrflagslookupzfupdated''.
      rename H1 into Hcr3lookupzfupdated''.
      rename H2 into Hriplookupzfupdated''.
  
      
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
      

             rename H3 into Hrlookupupdated'''.

       
   
     rename H into Hrflagslookupzfupdated'''.
     rename H1 into Hcr3lookupzfupdated'''.
     rename H2 into Hriplookupzfupdated'''.

       iMod (x64h_store_reg_dep   ( <[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]>
                         (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]>
                            (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]>
                               (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))))
              (mem σ1)
              (ir r)
              (num rv)
              (num (rv ^& mv) )
            with "[Hph Hr]")
       as "(Hr' & Hrdst)".
     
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

       
   
     rename H into _Hrflagslookupzfupdated''''.
     rename H1 into _Hcr3lookupzfupdated''''.
     rename H2 into _Hriplookupzfupdated''''.
     rename H3 into _Hrlookupupdated''''.

     
         
    unfold exec_step in H0.
  unfold exec_step in H0.
  unfold exec_state in H0.
  unfold exec_instr in H0.
  unfold mov_instr in H0.
  unfold move_arith in H0.
  unfold and_instr in H0.
  unfold arith_instr in H0.
  unfold arith_instr_new in H0.
  unfold arith_instr in H0.

  
  unfold reg_reg in H0.
  

            unfold regset_set_flag in H0.

            rewrite <- (reg_lookup_flaglist_imp σ1.(reg) (regToregset σ1.(reg)) flagslist) in H0.
           2: {
             auto .
           }
           
            unfold regset_clear_flag in H0.
         
            rewrite  <- (reg_lookup_flaglist_imp ( <[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)) (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (flags_set_add flagslist ZF)) in H0;   auto.
            
            
            
            rewrite  <- (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (flags_set_remove (flags_set_add flagslist ZF) OF)) in H0 ;  auto.

            
            
            rewrite <-  (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))

                         (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (fl rflags)
                                                (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)))
                         (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)) in H0.
            2:{
             auto.
            }
          
  
               rewrite  (regset_regmap_eq σ1.(reg)
                                              
                                              (flags_set_add flagslist ZF)
                                              (flags_set_remove (flags_set_add flagslist ZF) OF)

                                              (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)

                                              (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)
                                )   in H0.

            
          
          

          rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                  (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                  (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                  (flg (flags_set_add flagslist ZF))
                  σ1.(reg)) in H0.
                
          simpl in H0.
          
          rewrite <-  (regset_fold (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                            r
                            (rv ^& mv)) in H0.
              
          
                      


         iMod  (x64h_store_reg_dep
(<[ir r:=num (rv ^& mv)]>
               (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]>
                  (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]>
                     (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]>
                        (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                      
                      (mem σ1)  (ir rip)
                      (num iv)
                    (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                    with "[Hr' Hrip ]")
              as "(Hph & Hripdst)".
                {
                  auto.
                  
                }
                {
                  iFrame.
                }


             

                  iEval (rewrite <- (map_nested_eq (fl rflags)
                  (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                  (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                  (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                  (flg (flags_set_add flagslist ZF))
                  σ1.(reg))) in "Hph".


                
                unfold regset_add_rip_nat in H0.
                
                unfold regset_add_rip in H0.
                unfold regset_set_rip in H0.
                 rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                  (flg (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                  (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                  (flg (flags_set_add flagslist ZF))
                  σ1.(reg)) in _Hriplookupzfupdated''''.

                rewrite <- (ireg_lookup_eq  (<[ir r:=num (rv ^& mv)]>
                                              (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                             rip iv) in H0.
                2:{
                  auto.
                }
                
               rewrite <- (regset_includes_general_reg (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                 
                            (WordImpl.wplus iv (WordImpl.from_nat 64 3))
                            rip) in H0.
                   
                destruct (some_state_eq σ2
                                         {|
         machine_base.cpu := σ1.(machine_base.cpu);
         reg := <[ir rip:=num (WordImpl.wplus iv (WordImpl.from_nat 64 3))]>
                  (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)));
         mem := PhysMemTomem (memToPhysMem σ1.(mem)) |}) in H0; first auto.
                
                
            destruct H1 as [Hreg [Hmem Hstateeq]]. 
            rewrite  Hstateeq.
            rewrite pmemTomem.
           
            iFrame "Hph".
            
           iModIntro. iSplit=> //.
           

           iApply "Hpost".
           
           iNext.

           iFrame "Hcr3".
           unfold P'.
           iSplitR.
           {
             done.
           }
           
           iExists (flags_set_remove (flags_set_add (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF).
           iSplitL "Hripdst";iFrame.
           done.
          
           iSplitR.
           {
             
             done.
           }
           done.
           done.
           done.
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
      

       rename H3 into Hrlookupupdated.
       
      rename H into Hrflagslookupzfupdated.
      rename H1 into Hcr3lookupzfupdated.
      rename H2 into Hriplookupzfupdated.

      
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
      

       rename H3 into Hrlookupupdated'.
       
      rename H into Hrflagslookupzfupdated'.
      rename H1 into Hcr3lookupzfupdated'.
      rename H2 into Hriplookupzfupdated'.
      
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
      

       rename H3 into Hrlookupupdated''.
      rename H into Hrflagslookupzfupdated''.
      rename H1 into Hcr3lookupzfupdated''.
      rename H2 into Hriplookupzfupdated''.
  
      destruct ((arith_flags.res_overflow_to_flags (rv ^& mv) false).(arith_flags.SF)) eqn:Hsfinner.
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
      

       rename H3 into Hrlookupupdated'''.
   
     rename H into Hrflagslookupzfupdated'''.
     rename H1 into Hcr3lookupzfupdated'''.
     rename H2 into Hriplookupzfupdated'''.

     
       iMod (x64h_store_reg_dep   ( <[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]>
                         (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]>
                            (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]>
                               (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))))
              (mem σ1)
              (ir r)
              (num rv)
              (num (rv ^& mv) )
            with "[Hph Hr]")
       as "(Hr' & Hrdst)".
     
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

       
   
     rename H into _Hrflagslookupzfupdated''''.
     rename H1 into _Hcr3lookupzfupdated''''.
     rename H2 into _Hriplookupzfupdated''''.
     rename H3 into _Hrlookupupdated''''.
         
    unfold exec_step in H0.
  unfold exec_step in H0.
  unfold exec_state in H0.
  unfold exec_instr in H0.
  unfold mov_instr in H0.
  unfold move_arith in H0.
  unfold and_instr in H0.
  unfold arith_instr in H0.
  unfold arith_instr_new in H0.
  unfold arith_instr in H0.

  
  unfold reg_reg in H0.
  
  

            unfold regset_set_flag in H0.

            rewrite <- (reg_lookup_flaglist_imp σ1.(reg) (regToregset σ1.(reg)) flagslist) in H0.
           2: {
             auto .
           }
           
            unfold regset_clear_flag in H0.
         
            rewrite  <- (reg_lookup_flaglist_imp ( <[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)) (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (flags_set_add flagslist ZF)) in H0;   auto.
            
            
            
            rewrite  <- (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (flags_set_remove (flags_set_add flagslist ZF) OF)) in H0 ;  auto.

            
            
            rewrite <-  (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))

                         (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (fl rflags)
                                                (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)))
                         (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)) in H0.
            2:{
             auto.
            }


                 rewrite  (regset_regmap_eq σ1.(reg)
                                              
                                              (flags_set_add flagslist ZF)
                                              (flags_set_remove (flags_set_add flagslist ZF) OF)

                                              (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)

                                              (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)
                                )   in H0.

            
          
          

          rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                  (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                  (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                  (flg (flags_set_add flagslist ZF))
                  σ1.(reg)) in H0.
                
          simpl in H0.
          
          rewrite <-  (regset_fold (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                            r
                            (rv ^& mv)) in H0.
              
          
                      


         iMod  (x64h_store_reg_dep
(<[ir r:=num (rv ^& mv)]>
               (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]>
                  (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]>
                     (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]>
                        (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                      
                      (mem σ1)  (ir rip)
                      (num iv)
                    (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                    with "[Hr' Hrip ]")
              as "(Hph & Hripdst)".
                {
                  auto.
                  
                }
                {
                  iFrame.
                }


             

                  iEval (rewrite <- (map_nested_eq (fl rflags)
                  (flg (flags_set_add (flags_set_remove(flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                  (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                  (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                  (flg (flags_set_add flagslist ZF))
                  σ1.(reg))) in "Hph".


                
                unfold regset_add_rip_nat in H0.
                
                unfold regset_add_rip in H0.
                unfold regset_set_rip in H0.
                 rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                  (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                  (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                  (flg (flags_set_add flagslist ZF))
                  σ1.(reg)) in _Hriplookupzfupdated''''.

                rewrite <- (ireg_lookup_eq  (<[ir r:=num (rv ^& mv)]>
                                              (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                             rip iv) in H0.
                2:{
                  auto.
                }
                
               rewrite <- (regset_includes_general_reg (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                 
                            (WordImpl.wplus iv (WordImpl.from_nat 64 3))
                            rip) in H0.
                   
                destruct (some_state_eq σ2
                                         {|
         machine_base.cpu := σ1.(machine_base.cpu);
         reg := <[ir rip:=num (WordImpl.wplus iv (WordImpl.from_nat 64 3))]>
                  (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)));
         mem := PhysMemTomem (memToPhysMem σ1.(mem)) |}) in H0; first auto.
                
                
            destruct H1 as [Hreg [Hmem Hstateeq]]. 
            rewrite  Hstateeq.
            rewrite pmemTomem.
           
            iFrame "Hph".
            
           iModIntro. iSplit=> //.
           

           iApply "Hpost".
           
           iNext.

           iFrame "Hcr3".
           unfold P'.
           iSplitR.
           {
             done.
           }
           
           iExists (flags_set_add (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF).
           iSplitL "Hripdst";iFrame.
           done.
          
           iSplitR.
           {
             
             done.
           }
          
           done.
           done.
           done.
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
      

       rename H3 into Hrlookupupdated'''.
   
     rename H into Hrflagslookupzfupdated'''.
     rename H1 into Hcr3lookupzfupdated'''.
     rename H2 into Hriplookupzfupdated'''.


     

     
       iMod (x64h_store_reg_dep   ( <[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]>
                         (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]>
                            (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]>
                               (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))))
              (mem σ1)
              (ir r)
              (num rv)
              (num (rv ^& mv) )
            with "[Hph Hr]")
       as "(Hr' & Hrdst)".
     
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

       
   
     rename H into _Hrflagslookupzfupdated''''.
     rename H1 into _Hcr3lookupzfupdated''''.
     rename H2 into _Hriplookupzfupdated''''.
     rename H3 into _Hrlookupupdated''''.

     
        unfold exec_step in H0.
  unfold exec_step in H0.
  unfold exec_state in H0.
  unfold exec_instr in H0.
  unfold mov_instr in H0.
  unfold move_arith in H0.
  unfold and_instr in H0.
  unfold arith_instr in H0.
  unfold arith_instr_new in H0.
  unfold arith_instr in H0.

  
  unfold reg_reg in H0.
  

 

            unfold regset_set_flag in H0.

            rewrite <- (reg_lookup_flaglist_imp σ1.(reg) (regToregset σ1.(reg)) flagslist) in H0.
           2: {
             auto .
           }
           
            unfold regset_clear_flag in H0.
         
            rewrite  <- (reg_lookup_flaglist_imp ( <[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)) (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (flags_set_add flagslist ZF)) in H0;   auto.
            
            
            
            rewrite  <- (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg)))
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (flags_set_remove (flags_set_add flagslist ZF) OF)) in H0 ;  auto.

            
            
            rewrite <-  (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))

                         (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_add flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_add flagslist ZF) OF))) (fl rflags)
                                                (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)))
                         (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)) in H0.
            2:{
             auto.
            }


               rewrite  (regset_regmap_eq σ1.(reg)
                                              
                                              (flags_set_add flagslist ZF)
                                              (flags_set_remove (flags_set_add flagslist ZF) OF)

                                              (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)

                                              (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)
                                )   in H0.

            
          
          

          rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                  (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                  (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                  (flg (flags_set_add flagslist ZF))
                  σ1.(reg)) in H0.
                
          simpl in H0.
          
          rewrite <-  (regset_fold (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg))
                            r
                            (rv ^& mv)) in H0.
              
          
                      


         iMod  (x64h_store_reg_dep
(<[ir r:=num (rv ^& mv)]>
               (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]>
                  (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF)]>
                     (<[fl rflags:=flg (flags_set_remove (flags_set_add flagslist ZF) OF)]>
                        (<[fl rflags:=flg (flags_set_add flagslist ZF)]> σ1.(reg))))))
                      
                      (mem σ1)  (ir rip)
                      (num iv)
                    (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                    with "[Hr' Hrip ]")
              as "(Hph & Hripdst)".
                {
                  auto.
                  
                }
                {
                  iFrame.
                }


             

                  iEval (rewrite <- (map_nested_eq (fl rflags)
                  (flg (flags_set_remove (flags_set_remove(flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                  (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                  (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                  (flg (flags_set_add flagslist ZF))
                  σ1.(reg))) in "Hph".


                
                unfold regset_add_rip_nat in H0.
                
                unfold regset_add_rip in H0.
                unfold regset_set_rip in H0.
                 rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF))
                  (flg (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF))
                  (flg (flags_set_remove (flags_set_add flagslist ZF) OF))
                  (flg (flags_set_add flagslist ZF))
                  σ1.(reg)) in _Hriplookupzfupdated''''.

                rewrite <- (ireg_lookup_eq  (<[ir r:=num (rv ^& mv)]>
                                              (<[fl rflags:=flg (flags_set_remove(flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                             rip iv) in H0.
                2:{
                  auto.
                }
                
               rewrite <- (regset_includes_general_reg (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                 
                            (WordImpl.wplus iv (WordImpl.from_nat 64 3))
                            rip) in H0.
                   
                destruct (some_state_eq σ2
                                         {|
         machine_base.cpu := σ1.(machine_base.cpu);
         reg := <[ir rip:=num (WordImpl.wplus iv (WordImpl.from_nat 64 3))]>
                  (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF)]> σ1.(reg)));
         mem := PhysMemTomem (memToPhysMem σ1.(mem)) |}) in H0; first auto.
                
                
            destruct H1 as [Hreg [Hmem Hstateeq]]. 
            rewrite  Hstateeq.
            rewrite pmemTomem.
           
            iFrame "Hph".
            
           iModIntro. iSplit=> //.
           

           iApply "Hpost".
           
           iNext.

           iFrame "Hcr3".
           unfold P'.
           iSplitR.
           {
             done.
           }
           
           iExists (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_add flagslist ZF) OF) PF) SF).
           iSplitL "Hripdst";iFrame.
           done.
          
           iSplitR.
           {
             
             done.
           }
          
           done.
           done.
           done.
          }  
          

    }
    }

    }
        {

        destruct ( arith_flags.OF  (arith_flags.res_overflow_to_flags (rv ^& mv) false ) ) eqn :Hof.
        {
          destruct ( arith_flags.PF  (arith_flags.res_overflow_to_flags (rv ^& mv) false ) ) eqn :Hpf.
          
           {
              
            destruct ( arith_flags.SF  (arith_flags.res_overflow_to_flags (rv ^& mv) false ) ) eqn :Hsf.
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

      iMod (x64h_store_reg_dep   ( <[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]>
                         (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]>
                            (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]>
                               (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))))
              (mem σ1)
              (ir r)
              (num rv)
              (num (rv ^& mv) )
            with "[Hph Hr]")
       as "(Hr' & Hrdst)".
     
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
     rename H3 into Hrlookupupdated''''.
     
  unfold exec_step in H0.
  unfold exec_step in H0.
  unfold exec_state in H0.
  unfold exec_instr in H0.
  unfold mov_instr in H0.
  unfold move_arith in H0.
  unfold and_instr in H0.
  unfold arith_instr in H0.
  unfold arith_instr_new in H0.
  unfold arith_instr in H0.

  
  unfold reg_reg in H0.
  
  
    
  

            unfold regset_clear_flag in H0.
            rewrite <- (reg_lookup_flaglist_imp σ1.(reg) (regToregset σ1.(reg)) flagslist) in H0;  auto .
            unfold regset_set_flag in H0.
            rewrite <- (reg_lookup_flaglist_imp ( <[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)) (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (flags_set_remove flagslist ZF)) in H0;   auto.
            
            
            rewrite  <- (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_remove flagslist ZF) OF))) (flags_set_add (flags_set_remove flagslist ZF) OF)) in H0 ;  auto.

            
            
            rewrite <-  (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))

                         (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_remove flagslist ZF) OF))) (fl rflags)
                                                (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)))
                         (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)) in H0.
            2:{
             auto.
            }

            
  
            rewrite  (regset_regmap_eq σ1.(reg)
                                              
                                              (flags_set_remove flagslist ZF)
                                              (flags_set_add (flags_set_remove flagslist ZF) OF)

                                              (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)

                                              (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)
                                )   in H0.

            
          
          

          rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                  (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                  (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                  (flg (flags_set_remove flagslist ZF))
                  σ1.(reg)) in H0.
                
          simpl in H0.
          
          rewrite <-  (regset_fold (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                            r
                            (rv ^& mv)) in H0.
              
          
                      


         iMod  (x64h_store_reg_dep
(<[ir r:=num (rv ^& mv)]>
               (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]>
                  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]>
                     (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]>
                        (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                      
                      (mem σ1)  (ir rip)
                      (num iv)
                    (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                    with "[Hr' Hrip ]")
              as "(Hph & Hripdst)".
                {
                  auto.
                  
                }
                {
                  iFrame.
                }


             

                  iEval (rewrite <- (map_nested_eq (fl rflags)
                  (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                  (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                  (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                  (flg (flags_set_remove flagslist ZF))
                  σ1.(reg))) in "Hph".


                
                unfold regset_add_rip_nat in H0.
                
                unfold regset_add_rip in H0.
                unfold regset_set_rip in H0.
                 rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                  (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                  (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                  (flg (flags_set_remove flagslist ZF))
                  σ1.(reg)) in Hriplookupzfupdated''''.

                rewrite <- (ireg_lookup_eq  (<[ir r:=num (rv ^& mv)]>
                                              (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                             rip iv) in H0.
                2:{
                  auto.
                }
                
               rewrite <- (regset_includes_general_reg (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                 
                            (WordImpl.wplus iv (WordImpl.from_nat 64 3))
                            rip) in H0.
                   
                destruct (some_state_eq σ2
                                         {|
         machine_base.cpu := σ1.(machine_base.cpu);
         reg := <[ir rip:=num (WordImpl.wplus iv (WordImpl.from_nat 64 3))]>
                  (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)));
         mem := PhysMemTomem (memToPhysMem σ1.(mem)) |}) in H0; first auto.
                
                
            destruct H1 as [Hreg [Hmem Hstateeq]]. 
            rewrite  Hstateeq.
            rewrite pmemTomem.
           
            iFrame "Hph".
            
           iModIntro. iSplit=> //.
           

           iApply "Hpost".
           
           iNext.

           iFrame "Hcr3".
           unfold P'.
           iSplitR.
           {
             done.
           }
           
           iExists (flags_set_add (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF).
           iSplitL "Hripdst";iFrame.
           done.
          
           iSplitR.
           {
             
             done.
           }
      
           done.
           done.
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

     
      iMod (x64h_store_reg_dep   ( <[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]>
                         (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]>
                            (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]>
                               (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))))
              (mem σ1)
              (ir r)
              (num rv)
              (num (rv ^& mv) )
            with "[Hph Hr]")
       as "(Hr' & Hrdst)".
     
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
     rename H3 into Hrlookupupdated''''.
  unfold exec_step in H0.
  unfold exec_step in H0.
  unfold exec_state in H0.
  unfold exec_instr in H0.
  unfold mov_instr in H0.
  unfold move_arith in H0.
  unfold and_instr in H0.
  unfold arith_instr in H0.
  unfold arith_instr_new in H0.
  unfold arith_instr in H0.

  
  unfold reg_reg in H0.
  
 

            unfold regset_clear_flag in H0.
            rewrite <- (reg_lookup_flaglist_imp σ1.(reg) (regToregset σ1.(reg)) flagslist) in H0;  auto .
            unfold regset_set_flag in H0.

            rewrite <- (reg_lookup_flaglist_imp ( <[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)) (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (flags_set_remove flagslist ZF)) in H0;   auto.
            
            
            rewrite  <- (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_remove flagslist ZF) OF))) (flags_set_add (flags_set_remove flagslist ZF) OF)) in H0 ;  auto.

            
            
            rewrite <-  (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))

                         (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_remove flagslist ZF) OF))) (fl rflags)
                                                (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)))
                         (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)) in H0.
            2:{
             auto.
            }
          
  

                 rewrite  (regset_regmap_eq σ1.(reg)
                                              
                                              (flags_set_remove flagslist ZF)
                                              (flags_set_add (flags_set_remove flagslist ZF) OF)

                                              (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)

                                              (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)
                                )   in H0.

            
          
          

          rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                  (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                  (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                  (flg (flags_set_remove flagslist ZF))
                  σ1.(reg)) in H0.
                
          simpl in H0.
          
          rewrite <-  (regset_fold (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                            r
                            (rv ^& mv)) in H0.
              
          
                      


         iMod  (x64h_store_reg_dep
(<[ir r:=num (rv ^& mv)]>
               (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]>
                  (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]>
                     (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]>
                        (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                      
                      (mem σ1)  (ir rip)
                      (num iv)
                    (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                    with "[Hr' Hrip ]")
              as "(Hph & Hripdst)".
                {
                  auto.
                  
                }
                {
                  iFrame.
                }


             

                  iEval (rewrite <- (map_nested_eq (fl rflags)
                  (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                  (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                  (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                  (flg (flags_set_remove flagslist ZF))
                  σ1.(reg))) in "Hph".


                
                unfold regset_add_rip_nat in H0.
                
                unfold regset_add_rip in H0.
                unfold regset_set_rip in H0.
                 rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                  (flg (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                  (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                  (flg (flags_set_remove flagslist ZF))
                  σ1.(reg)) in Hriplookupzfupdated''''.

                rewrite <- (ireg_lookup_eq  (<[ir r:=num (rv ^& mv)]>
                                              (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                             rip iv) in H0.
                2:{
                  auto.
                }
                
               rewrite <- (regset_includes_general_reg (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                 
                            (WordImpl.wplus iv (WordImpl.from_nat 64 3))
                            rip) in H0.
                   
                destruct (some_state_eq σ2
                                         {|
         machine_base.cpu := σ1.(machine_base.cpu);
         reg := <[ir rip:=num (WordImpl.wplus iv (WordImpl.from_nat 64 3))]>
                  (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)));
         mem := PhysMemTomem (memToPhysMem σ1.(mem)) |}) in H0; first auto.
                
                
            destruct H1 as [Hreg [Hmem Hstateeq]]. 
            rewrite  Hstateeq.
            rewrite pmemTomem.
           
            iFrame "Hph".
            
           iModIntro. iSplit=> //.
           

           iApply "Hpost".
           
           iNext.

           iFrame "Hcr3".
           unfold P'.
           iSplitR.
           {
             done.
           }
           
           iExists (flags_set_remove (flags_set_add (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF).
           iSplitL "Hripdst";iFrame.
           done.
          
           iSplitR.
           {
             
             done.
           }
        
           done.
           done.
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
      

             rename H3 into Hrlookupupdated.
             rename H into Hrflagslookupzfupdated.
             rename H1 into Hcr3lookupzfupdated.
             rename H2 into Hriplookupzfupdated.
      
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
      

             rename H3 into Hrlookupupdated'.
           
      rename H into Hrflagslookupzfupdated'.
      rename H1 into Hcr3lookupzfupdated'.
      rename H2 into Hriplookupzfupdated'.
      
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
      

             rename H3 into Hrlookupupdated''.
           
      rename H into Hrflagslookupzfupdated''.
      rename H1 into Hcr3lookupzfupdated''.
      rename H2 into Hriplookupzfupdated''.

        iDestruct (exploit_register_regval _ _ (fl rflags)  _ _ with "[$]") as "%".
     
     iDestruct (exploit_register_regval _ _ grcr3 _ _ with "[$]") as "%".

     iDestruct (exploit_register_regval _ _ (ir rip) _ _ with "[$]") as "%".

     iDestruct (exploit_register_regval _ _ (ir r) _ _ with "[$]") as "%".
       
   
     rename H into Hrflagslookupzfupdated''''.
     rename H1 into Hcr3lookupzfupdated''''.
     rename H2 into Hriplookupzfupdated''''.
     rename H3 into Hrlookupupdated''''.

     
      (** *destruct SF *)

      destruct ((arith_flags.res_overflow_to_flags (rv ^& mv) false).(arith_flags.SF)) eqn:Hsfinner.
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
      

             rename H3 into _Hrlookupupdated''.
           
      rename H into _Hrflagslookupzfupdated''.
      rename H1 into _Hcr3lookupzfupdated''.
      rename H2 into _Hriplookupzfupdated''.

       iMod (x64h_store_reg_dep   ( <[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]>
                         (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]>
                            (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]>
                               (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))))
              (mem σ1)
              (ir r)
              (num rv)
              (num (rv ^& mv) )
            with "[Hph Hr]")
       as "(Hr' & Hrdst)".
     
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

       
   
     rename H into _Hrflagslookupzfupdated''''.
     rename H1 into _Hcr3lookupzfupdated''''.
     rename H2 into _Hriplookupzfupdated''''.
     rename H3 into _Hrlookupupdated''''.

   (*** * sti *)
 unfold exec_step in H0.
  unfold exec_step in H0.
  unfold exec_state in H0.
  unfold exec_instr in H0.
  unfold mov_instr in H0.
  unfold move_arith in H0.
  unfold and_instr in H0.
  unfold arith_instr in H0.
  unfold arith_instr_new in H0.
  unfold arith_instr in H0.

  
  unfold reg_reg in H0.
  

  
  
            unfold regset_clear_flag in H0.
            rewrite <- (reg_lookup_flaglist_imp σ1.(reg) (regToregset σ1.(reg)) flagslist) in H0;  auto .
            unfold regset_set_flag in H0.
            rewrite <- (reg_lookup_flaglist_imp ( <[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)) (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (flags_set_remove flagslist ZF)) in H0;   auto.
            
            
            rewrite  <- (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_remove flagslist ZF) OF))) (flags_set_add (flags_set_remove flagslist ZF) OF)) in H0 ;  auto.

            
            
            rewrite <-  (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))

                         (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_remove flagslist ZF) OF))) (fl rflags)
                                                (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)))
                         (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)) in H0.
            2:{
             auto.
            }
          
  
               rewrite  (regset_regmap_eq σ1.(reg)
                                              
                                              (flags_set_remove flagslist ZF)
                                              (flags_set_add (flags_set_remove flagslist ZF) OF)

                                              (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)

                                              (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)
                                )   in H0.

            
          
          

          rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                  (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                  (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                  (flg (flags_set_remove flagslist ZF))
                  σ1.(reg)) in H0.
                
          simpl in H0.
          
          rewrite <-  (regset_fold (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                            r
                            (rv ^& mv)) in H0.
              
          
                      


         iMod  (x64h_store_reg_dep
(<[ir r:=num (rv ^& mv)]>
               (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]>
                  (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]>
                     (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]>
                        (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                      
                      (mem σ1)  (ir rip)
                      (num iv)
                    (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                    with "[Hr' Hrip ]")
              as "(Hph & Hripdst)".
                {
                  auto.
                  
                }
                {
                  iFrame.
                }


             

                  iEval (rewrite <- (map_nested_eq (fl rflags)
                  (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                  (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                  (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                  (flg (flags_set_remove flagslist ZF))
                  σ1.(reg))) in "Hph".


                
                unfold regset_add_rip_nat in H0.
                
                unfold regset_add_rip in H0.
                unfold regset_set_rip in H0.
                 rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                  (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                  (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                  (flg (flags_set_remove flagslist ZF))
                  σ1.(reg)) in _Hriplookupzfupdated''''.

                rewrite <- (ireg_lookup_eq  (<[ir r:=num (rv ^& mv)]>
                                              (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                             rip iv) in H0.
                2:{
                  auto.
                }
                
               rewrite <- (regset_includes_general_reg (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                 
                            (WordImpl.wplus iv (WordImpl.from_nat 64 3))
                            rip) in H0.
                   
                destruct (some_state_eq σ2
                                         {|
         machine_base.cpu := σ1.(machine_base.cpu);
         reg := <[ir rip:=num (WordImpl.wplus iv (WordImpl.from_nat 64 3))]>
                  (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)));
         mem := PhysMemTomem (memToPhysMem σ1.(mem)) |}) in H0; first auto.
                
                
            destruct H1 as [Hreg [Hmem Hstateeq]]. 
            rewrite  Hstateeq.
            rewrite pmemTomem.
           
            iFrame "Hph".
            
           iModIntro. iSplit=> //.
           

           iApply "Hpost".
           
           iNext.

           iFrame "Hcr3".
           unfold P'.
           iSplitR.
           {
             done.
           }
           
           iExists (flags_set_add (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF).
           iSplitL "Hripdst";iFrame.
           done.
          
           iSplitR.
           {
             
             done.
           }
         
           done.
           done.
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
      

             rename H3 into _Hrlookupupdated''.
           
      rename H into _Hrflagslookupzfupdated''.
      rename H1 into _Hcr3lookupzfupdated''.
      rename H2 into _Hriplookupzfupdated''.

       iMod (x64h_store_reg_dep   ( <[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]>
                         (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]>
                            (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]>
                               (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))))
              (mem σ1)
              (ir r)
              (num rv)
              (num (rv ^& mv) )
            with "[Hph Hr]")
       as "(Hr' & Hrdst)".
     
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

       
   
     rename H into _Hrflagslookupzfupdated''''.
     rename H1 into _Hcr3lookupzfupdated''''.
     rename H2 into _Hriplookupzfupdated''''.
     rename H3 into _Hrlookupupdated''''.

   (*** * sti *)
 unfold exec_step in H0.
  unfold exec_step in H0.
  unfold exec_state in H0.
  unfold exec_instr in H0.
  unfold mov_instr in H0.
  unfold move_arith in H0.
  unfold and_instr in H0.
  unfold arith_instr in H0.
  unfold arith_instr_new in H0.
  unfold arith_instr in H0.

  
  unfold reg_reg in H0.
  

  

            unfold regset_clear_flag in H0.
            rewrite <- (reg_lookup_flaglist_imp σ1.(reg) (regToregset σ1.(reg)) flagslist) in H0;  auto .
            unfold regset_set_flag in H0.
            rewrite <- (reg_lookup_flaglist_imp ( <[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)) (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (flags_set_remove flagslist ZF)) in H0;  auto.
            
            
            rewrite  <- (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_remove flagslist ZF) OF))) (flags_set_add (flags_set_remove flagslist ZF) OF)) in H0 ;  auto.

            
            
            rewrite <-  (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))

                         (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_add (flags_set_remove flagslist ZF) OF))) (fl rflags)
                                                (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)))
                         (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)) in H0.
            2:{
             auto.
            }
          
  
               rewrite  (regset_regmap_eq σ1.(reg)
                                              
                                              (flags_set_remove flagslist ZF)
                                              (flags_set_add (flags_set_remove flagslist ZF) OF)

                                              (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)

                                              (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)
                                )   in H0.

            
          
          

          rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                  (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                  (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                  (flg (flags_set_remove flagslist ZF))
                  σ1.(reg)) in H0.
                
          simpl in H0.
          
          rewrite <-  (regset_fold (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                            r
                            (rv ^& mv)) in H0.
              
          
                      


         iMod  (x64h_store_reg_dep
(<[ir r:=num (rv ^& mv)]>
               (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]>
                  (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF)]>
                     (<[fl rflags:=flg (flags_set_add (flags_set_remove flagslist ZF) OF)]>
                        (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                      
                      (mem σ1)  (ir rip)
                      (num iv)
                    (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                    with "[Hr' Hrip ]")
              as "(Hph & Hripdst)".
                {
                  auto.
                  
                }
                {
                  iFrame.
                }


             

                  iEval (rewrite <- (map_nested_eq (fl rflags)
                  (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                  (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                  (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                  (flg (flags_set_remove flagslist ZF))
                  σ1.(reg))) in "Hph".


                
                unfold regset_add_rip_nat in H0.
                
                unfold regset_add_rip in H0.
                unfold regset_set_rip in H0.
                 rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF))
                  (flg (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF))
                  (flg (flags_set_add (flags_set_remove flagslist ZF) OF))
                  (flg (flags_set_remove flagslist ZF))
                  σ1.(reg)) in _Hriplookupzfupdated''''.

                rewrite <- (ireg_lookup_eq  (<[ir r:=num (rv ^& mv)]>
                                              (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                             rip iv) in H0.
                2:{
                  auto.
                }
                
               rewrite <- (regset_includes_general_reg (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                 
                            (WordImpl.wplus iv (WordImpl.from_nat 64 3))
                            rip) in H0.
                   
                destruct (some_state_eq σ2
                                         {|
         machine_base.cpu := σ1.(machine_base.cpu);
         reg := <[ir rip:=num (WordImpl.wplus iv (WordImpl.from_nat 64 3))]>
                  (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)));
         mem := PhysMemTomem (memToPhysMem σ1.(mem)) |}) in H0; first auto.
                
                
            destruct H1 as [Hreg [Hmem Hstateeq]]. 
            rewrite  Hstateeq.
            rewrite pmemTomem.
           
            iFrame "Hph".
            
           iModIntro. iSplit=> //.
           

           iApply "Hpost".
           
           iNext.

           iFrame "Hcr3".
           unfold P'.
           iSplitR.
           {
             done.
           }
           
           iExists (flags_set_remove (flags_set_remove (flags_set_add (flags_set_remove flagslist ZF) OF) PF) SF).
           iSplitL "Hripdst";iFrame.
           done.
          
           iSplitR.
           {
             
             done.
           }
          
           done.
           done.
           }  
           }
           }
        
     {
          

          destruct ( arith_flags.PF  (arith_flags.res_overflow_to_flags (rv ^& mv) false ) ) eqn :Hpf.
          
          {
              
            destruct ( arith_flags.SF  (arith_flags.res_overflow_to_flags (rv ^& mv) false ) ) eqn :Hsf.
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
      

       rename H3 into Hrlookupupdated.
       
      rename H into Hrflagslookupzfupdated.
      rename H1 into Hcr3lookupzfupdated.
      rename H2 into Hriplookupzfupdated.

      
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
      

             rename H3 into Hrlookupupdated'.

      rename H into Hrflagslookupzfupdated'.
      rename H1 into Hcr3lookupzfupdated'.
      rename H2 into Hriplookupzfupdated'.
      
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
      

             rename H3 into Hrlookupupdated''.

      rename H into Hrflagslookupzfupdated''.
      rename H1 into Hcr3lookupzfupdated''.
      rename H2 into Hriplookupzfupdated''.
  
      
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
      

             rename H3 into Hrlookupupdated'''.

       
   
     rename H into Hrflagslookupzfupdated'''.
     rename H1 into Hcr3lookupzfupdated'''.
     rename H2 into Hriplookupzfupdated'''.

       iMod (x64h_store_reg_dep   ( <[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]>
                         (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]>
                            (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]>
                               (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))))
              (mem σ1)
              (ir r)
              (num rv)
              (num (rv ^& mv) )
            with "[Hph Hr]")
       as "(Hr' & Hrdst)".
     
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

       
   
     rename H into _Hrflagslookupzfupdated''''.
     rename H1 into _Hcr3lookupzfupdated''''.
     rename H2 into _Hriplookupzfupdated''''.
     rename H3 into _Hrlookupupdated''''.

     
         
    unfold exec_step in H0.
  unfold exec_step in H0.
  unfold exec_state in H0.
  unfold exec_instr in H0.
  unfold mov_instr in H0.
  unfold move_arith in H0.
  unfold and_instr in H0.
  unfold arith_instr in H0.
  unfold arith_instr_new in H0.
  unfold arith_instr in H0.

  
  unfold reg_reg in H0.
  unfold memory_get_by_mode in H0.
  unfold memory_get in H0.
  unfold VirtMemImpl.load in H0.
  unfold VirtMemImpl.translate in H0.
  
  unfold VirtMemImpl.translate_top_level in H0.
  unfold VirtMemImpl.translate_using_linear_addr_range in H0.
  
  unfold VirtMemImpl.translate_from_pml4e in H0.
  unfold  VirtMemImpl.check_fault_and_continue in H0.
  unfold VirtMemImpl.translate_using_linear_addr_range in H0.
  unfold VirtMemImpl.translate_from_pdpte in H0.
  unfold VirtMemImpl.check_fault_and_continue in H0.
  unfold VirtMemImpl.translate_using_linear_addr_range in H0.
  unfold VirtMemImpl.translate_from_pde in H0.
  unfold  VirtMemImpl.check_fault_and_continue in H0.
  unfold VirtMemImpl.translate_using_linear_addr_range in H0.
  
  unfold VirtMemImpl.translate_from_pte in H0.
  unfold  PhysMemWordImpl.load in H0.
  
  unfold  VirtMemImpl.check_fault_and_continue in H0.
  unfold VirtMemImpl.translate_using_linear_addr_range in H0.
  
  unfold VirtMemImpl.fix_for_pte in H0.
 

            unfold regset_set_flag in H0.
 unfold regset_clear_flag in H0.
            rewrite <- (reg_lookup_flaglist_imp σ1.(reg) (regToregset σ1.(reg)) flagslist) in H0.
           2: {
             auto .
           }
           
           
         
            rewrite  <- (reg_lookup_flaglist_imp ( <[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)) (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (flags_set_remove flagslist ZF)) in H0;  auto.
            
            
            
            rewrite  <- (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))) (flags_set_remove (flags_set_remove flagslist ZF) OF)) in H0 ;  auto.

            
            
            rewrite <-  (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))

                         (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))) (fl rflags)
                                                (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)))
                         (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)) in H0.
            2:{
             auto.
            }
          
  
               rewrite  (regset_regmap_eq σ1.(reg)
                                              
                                              (flags_set_remove flagslist ZF)
                                              (flags_set_remove (flags_set_remove flagslist ZF) OF)

                                              (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)

                                              (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)
                                )   in H0.

            
          
          

          rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                  (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                  (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                  (flg (flags_set_remove flagslist ZF))
                  σ1.(reg)) in H0.
                
          simpl in H0.
          
          rewrite <-  (regset_fold (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                            r
                            (rv ^& mv)) in H0.
              
          
                      


         iMod  (x64h_store_reg_dep
(<[ir r:=num (rv ^& mv)]>
               (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]>
                  (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]>
                     (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]>
                        (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                      
                      (mem σ1)  (ir rip)
                      (num iv)
                    (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                    with "[Hr' Hrip ]")
              as "(Hph & Hripdst)".
                {
                  auto.
                  
                }
                {
                  iFrame.
                }


             

                  iEval (rewrite <- (map_nested_eq (fl rflags)
                  (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                  (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                  (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                  (flg (flags_set_remove flagslist ZF))
                  σ1.(reg))) in "Hph".


                
                unfold regset_add_rip_nat in H0.
                
                unfold regset_add_rip in H0.
                unfold regset_set_rip in H0.
                 rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                  (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                  (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                  (flg (flags_set_remove flagslist ZF))
                  σ1.(reg)) in _Hriplookupzfupdated''''.

                rewrite <- (ireg_lookup_eq  (<[ir r:=num (rv ^& mv)]>
                                              (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                             rip iv) in H0.
                2:{
                  auto.
                }
                
               rewrite <- (regset_includes_general_reg (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                 
                            (WordImpl.wplus iv (WordImpl.from_nat 64 3))
                            rip) in H0.
                   
                destruct (some_state_eq σ2
                                         {|
         machine_base.cpu := σ1.(machine_base.cpu);
         reg := <[ir rip:=num (WordImpl.wplus iv (WordImpl.from_nat 64 3))]>
                  (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)));
         mem := PhysMemTomem (memToPhysMem σ1.(mem)) |}) in H0; first auto.
                
                
            destruct H1 as [Hreg [Hmem Hstateeq]]. 
            rewrite  Hstateeq.
            rewrite pmemTomem.
           
            iFrame "Hph".
            
           iModIntro. iSplit=> //.
           

           iApply "Hpost".
           
           iNext.

           iFrame "Hcr3".
           unfold P'.
           iSplitR.
           {
             done.
           }
           
           iExists (flags_set_add (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF).
           iSplitL "Hripdst";iFrame.
           done.
          
           iSplitR.
           {
             
             done.
           }
        
           done.
           done.
           done.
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
      

       rename H3 into Hrlookupupdated.
       
      rename H into Hrflagslookupzfupdated.
      rename H1 into Hcr3lookupzfupdated.
      rename H2 into Hriplookupzfupdated.

      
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
      

             rename H3 into Hrlookupupdated'.

      rename H into Hrflagslookupzfupdated'.
      rename H1 into Hcr3lookupzfupdated'.
      rename H2 into Hriplookupzfupdated'.
      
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
      

             rename H3 into Hrlookupupdated''.

      rename H into Hrflagslookupzfupdated''.
      rename H1 into Hcr3lookupzfupdated''.
      rename H2 into Hriplookupzfupdated''.
  
      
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
      

             rename H3 into Hrlookupupdated'''.

       
   
     rename H into Hrflagslookupzfupdated'''.
     rename H1 into Hcr3lookupzfupdated'''.
     rename H2 into Hriplookupzfupdated'''.

       iMod (x64h_store_reg_dep   ( <[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]>
                         (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]>
                            (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]>
                               (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))))
              (mem σ1)
              (ir r)
              (num rv)
              (num (rv ^& mv) )
            with "[Hph Hr]")
       as "(Hr' & Hrdst)".
     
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

       
   
     rename H into _Hrflagslookupzfupdated''''.
     rename H1 into _Hcr3lookupzfupdated''''.
     rename H2 into _Hriplookupzfupdated''''.
     rename H3 into _Hrlookupupdated''''.

     
         
    unfold exec_step in H0.
  unfold exec_step in H0.
  unfold exec_state in H0.
  unfold exec_instr in H0.
  unfold mov_instr in H0.
  unfold move_arith in H0.
  unfold and_instr in H0.
  unfold arith_instr in H0.
  unfold arith_instr_new in H0.
  unfold arith_instr in H0.

  
  unfold reg_reg in H0.
  


   
            unfold regset_set_flag in H0.
 unfold regset_clear_flag in H0.
            rewrite <- (reg_lookup_flaglist_imp σ1.(reg) (regToregset σ1.(reg)) flagslist) in H0.
           2: {
             auto .
           }
           
           
         
            rewrite  <- (reg_lookup_flaglist_imp ( <[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)) (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (flags_set_remove flagslist ZF)) in H0;  auto.
            
            
            
            rewrite  <- (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))) (flags_set_remove (flags_set_remove flagslist ZF) OF)) in H0 ;  auto.

            
            
            rewrite <-  (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))

                         (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))) (fl rflags)
                                                (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)))
                         (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)) in H0.
            2:{
             auto.
            }
          
  
               rewrite  (regset_regmap_eq σ1.(reg)
                                              
                                              (flags_set_remove flagslist ZF)
                                              (flags_set_remove (flags_set_remove flagslist ZF) OF)

                                              (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)

                                              (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)
                                )   in H0.

            
          
          

          rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                  (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                  (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                  (flg (flags_set_remove flagslist ZF))
                  σ1.(reg)) in H0.
                
          simpl in H0.
          
          rewrite <-  (regset_fold (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                            r
                            (rv ^& mv)) in H0.
              
          
                      


         iMod  (x64h_store_reg_dep
(<[ir r:=num (rv ^& mv)]>
               (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]>
                  (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]>
                     (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]>
                        (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                      
                      (mem σ1)  (ir rip)
                      (num iv)
                    (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                    with "[Hr' Hrip ]")
              as "(Hph & Hripdst)".
                {
                  auto.
                  
                }
                {
                  iFrame.
                }


             

                  iEval (rewrite <- (map_nested_eq (fl rflags)
                  (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                  (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                  (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                  (flg (flags_set_remove flagslist ZF))
                  σ1.(reg))) in "Hph".


                
                unfold regset_add_rip_nat in H0.
                
                unfold regset_add_rip in H0.
                unfold regset_set_rip in H0.
                 rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                  (flg (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                  (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                  (flg (flags_set_remove flagslist ZF))
                  σ1.(reg)) in _Hriplookupzfupdated''''.

                rewrite <- (ireg_lookup_eq  (<[ir r:=num (rv ^& mv)]>
                                              (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                             rip iv) in H0.
                2:{
                  auto.
                }
                
               rewrite <- (regset_includes_general_reg (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                 
                            (WordImpl.wplus iv (WordImpl.from_nat 64 3))
                            rip) in H0.
                   
                destruct (some_state_eq σ2
                                         {|
         machine_base.cpu := σ1.(machine_base.cpu);
         reg := <[ir rip:=num (WordImpl.wplus iv (WordImpl.from_nat 64 3))]>
                  (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)));
         mem := PhysMemTomem (memToPhysMem σ1.(mem)) |}) in H0; first auto.
                
                
            destruct H1 as [Hreg [Hmem Hstateeq]]. 
            rewrite  Hstateeq.
            rewrite pmemTomem.
           
            iFrame "Hph".
            
           iModIntro. iSplit=> //.
           

           iApply "Hpost".
           
           iNext.

           iFrame "Hcr3".
           unfold P'.
           iSplitR.
           {
             done.
           }
           
           iExists (flags_set_remove (flags_set_add (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF).
           iSplitL "Hripdst";iFrame.
           done.
          
           iSplitR.
           {
             
             done.
           }
         
           done.
           done.
           done.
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
      

       rename H3 into Hrlookupupdated.
       
      rename H into Hrflagslookupzfupdated.
      rename H1 into Hcr3lookupzfupdated.
      rename H2 into Hriplookupzfupdated.

      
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
      

       rename H3 into Hrlookupupdated'.
       
      rename H into Hrflagslookupzfupdated'.
      rename H1 into Hcr3lookupzfupdated'.
      rename H2 into Hriplookupzfupdated'.
      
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
      

       rename H3 into Hrlookupupdated''.
      rename H into Hrflagslookupzfupdated''.
      rename H1 into Hcr3lookupzfupdated''.
      rename H2 into Hriplookupzfupdated''.
  
      destruct ((arith_flags.res_overflow_to_flags (rv ^& mv) false).(arith_flags.SF)) eqn:Hsfinner.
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
      

       rename H3 into Hrlookupupdated'''.
   
     rename H into Hrflagslookupzfupdated'''.
     rename H1 into Hcr3lookupzfupdated'''.
     rename H2 into Hriplookupzfupdated'''.

     
       iMod (x64h_store_reg_dep   ( <[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]>
                         (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]>
                            (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]>
                               (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))))
              (mem σ1)
              (ir r)
              (num rv)
              (num (rv ^& mv) )
            with "[Hph Hr]")
       as "(Hr' & Hrdst)".
     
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

       
   
     rename H into _Hrflagslookupzfupdated''''.
     rename H1 into _Hcr3lookupzfupdated''''.
     rename H2 into _Hriplookupzfupdated''''.
     rename H3 into _Hrlookupupdated''''.
         
    unfold exec_step in H0.
  unfold exec_step in H0.
  unfold exec_state in H0.
  unfold exec_instr in H0.
  unfold mov_instr in H0.
  unfold move_arith in H0.
  unfold and_instr in H0.
  unfold arith_instr in H0.
  unfold arith_instr_new in H0.
  unfold arith_instr in H0.

  
  unfold reg_reg in H0.
  


            unfold regset_set_flag in H0.
 unfold regset_clear_flag in H0.
            rewrite <- (reg_lookup_flaglist_imp σ1.(reg) (regToregset σ1.(reg)) flagslist) in H0.
           2: {
             auto .
           }
           
           
         
            rewrite  <- (reg_lookup_flaglist_imp ( <[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)) (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (flags_set_remove flagslist ZF)) in H0;  auto.
            
            
            
            rewrite  <- (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))) (flags_set_remove (flags_set_remove flagslist ZF) OF)) in H0 ;  auto.

            
            
            rewrite <-  (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))

                         (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))) (fl rflags)
                                                (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)))
                         (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)) in H0;  auto.
            


                 rewrite  (regset_regmap_eq σ1.(reg)
                                              
                                              (flags_set_remove flagslist ZF)
                                              (flags_set_remove (flags_set_remove flagslist ZF) OF)

                                              (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)

                                              (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)
                                )   in H0.

            
          
          

          rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                  (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                  (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                  (flg (flags_set_remove flagslist ZF))
                  σ1.(reg)) in H0.
                
          simpl in H0.
          
          rewrite <-  (regset_fold (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                            r
                            (rv ^& mv)) in H0.
              
          
                      


         iMod  (x64h_store_reg_dep
(<[ir r:=num (rv ^& mv)]>
               (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]>
                  (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]>
                     (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]>
                        (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                      
                      (mem σ1)  (ir rip)
                      (num iv)
                    (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                    with "[Hr' Hrip ]")
              as "(Hph & Hripdst)".
                {
                  auto.
                  
                }
                {
                  iFrame.
                }


             

                  iEval (rewrite <- (map_nested_eq (fl rflags)
                  (flg (flags_set_add (flags_set_remove(flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                  (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                  (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                  (flg (flags_set_remove flagslist ZF))
                  σ1.(reg))) in "Hph".


                
                unfold regset_add_rip_nat in H0.
                
                unfold regset_add_rip in H0.
                unfold regset_set_rip in H0.
                 rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                  (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                  (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                  (flg (flags_set_remove flagslist ZF))
                  σ1.(reg)) in _Hriplookupzfupdated''''.

                rewrite <- (ireg_lookup_eq  (<[ir r:=num (rv ^& mv)]>
                                              (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                             rip iv) in H0.
                2:{
                  auto.
                }
                
               rewrite <- (regset_includes_general_reg (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                 
                            (WordImpl.wplus iv (WordImpl.from_nat 64 3))
                            rip) in H0.
                   
                destruct (some_state_eq σ2
                                         {|
         machine_base.cpu := σ1.(machine_base.cpu);
         reg := <[ir rip:=num (WordImpl.wplus iv (WordImpl.from_nat 64 3))]>
                  (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)));
         mem := PhysMemTomem (memToPhysMem σ1.(mem)) |}) in H0; first auto.
                
                
            destruct H1 as [Hreg [Hmem Hstateeq]]. 
            rewrite  Hstateeq.
            rewrite pmemTomem.
           
            iFrame "Hph".
            
           iModIntro. iSplit=> //.
           

           iApply "Hpost".
           
           iNext.

           iFrame "Hcr3".
           unfold P'.
           iSplitR.
           {
             done.
           }
           
           iExists (flags_set_add (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF).
           iSplitL "Hripdst";iFrame.
           done.
          
           iSplitR.
           {
             
             done.
           }
          
           done.
           done.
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
      

       rename H3 into Hrlookupupdated'''.
   
     rename H into Hrflagslookupzfupdated'''.
     rename H1 into Hcr3lookupzfupdated'''.
     rename H2 into Hriplookupzfupdated'''.


     

     
       iMod (x64h_store_reg_dep   ( <[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]>
                         (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]>
                            (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]>
                               (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))))
              (mem σ1)
              (ir r)
              (num rv)
              (num (rv ^& mv) )
            with "[Hph Hr]")
       as "(Hr' & Hrdst)".
     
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

       
   
     rename H into _Hrflagslookupzfupdated''''.
     rename H1 into _Hcr3lookupzfupdated''''.
     rename H2 into _Hriplookupzfupdated''''.
     rename H3 into _Hrlookupupdated''''.

     
        unfold exec_step in H0.
  unfold exec_step in H0.
  unfold exec_state in H0.
  unfold exec_instr in H0.
  unfold mov_instr in H0.
  unfold move_arith in H0.
  unfold and_instr in H0.
  unfold arith_instr in H0.
  unfold arith_instr_new in H0.
  unfold arith_instr in H0.

  
  unfold reg_reg in H0.
  

 

            unfold regset_set_flag in H0.
 unfold regset_clear_flag in H0.
            rewrite <- (reg_lookup_flaglist_imp σ1.(reg) (regToregset σ1.(reg)) flagslist) in H0; auto .
           
           
           
         
            rewrite  <- (reg_lookup_flaglist_imp ( <[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)) (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (flags_set_remove flagslist ZF)) in H0;  auto.
            
            
            
            rewrite  <- (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg)))
                        (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))) (flags_set_remove (flags_set_remove flagslist ZF) OF)) in H0; auto.
            
            rewrite <-  (reg_lookup_flaglist_imp (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]> (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))

                         (regset_replace (regset_replace (regset_replace (regToregset σ1.(reg)) (fl rflags) (flg (flags_set_remove flagslist ZF))) (fl rflags) (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))) (fl rflags)
                                                (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)))
                         (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)) in H0;  auto.
            


               rewrite  (regset_regmap_eq σ1.(reg)
                                              
                                              (flags_set_remove flagslist ZF)
                                              (flags_set_remove (flags_set_remove flagslist ZF) OF)

                                              (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)

                                              (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)
                                )   in H0.

            
          
          

          rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                  (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                  (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                  (flg (flags_set_remove flagslist ZF))
                  σ1.(reg)) in H0.
                
          simpl in H0.
          
          rewrite <-  (regset_fold (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg))
                            r
                            (rv ^& mv)) in H0.
              
          
                      


         iMod  (x64h_store_reg_dep
(<[ir r:=num (rv ^& mv)]>
               (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]>
                  (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF)]>
                     (<[fl rflags:=flg (flags_set_remove (flags_set_remove flagslist ZF) OF)]>
                        (<[fl rflags:=flg (flags_set_remove flagslist ZF)]> σ1.(reg))))))
                      
                      (mem σ1)  (ir rip)
                      (num iv)
                    (num (WordImpl.wplus iv (WordImpl.from_nat 64 3)))
                    with "[Hr' Hrip ]")
              as "(Hph & Hripdst)".
                {
                  auto.
                  
                }
                {
                  iFrame.
                }


             

                  iEval (rewrite <- (map_nested_eq (fl rflags)
                  (flg (flags_set_remove (flags_set_remove(flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                  (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                  (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                  (flg (flags_set_remove flagslist ZF))
                  σ1.(reg))) in "Hph".


                
                unfold regset_add_rip_nat in H0.
                
                unfold regset_add_rip in H0.
                unfold regset_set_rip in H0.
                 rewrite  <- (map_nested_eq (fl rflags)
                  (flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF))
                  (flg (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF))
                  (flg (flags_set_remove (flags_set_remove flagslist ZF) OF))
                  (flg (flags_set_remove flagslist ZF))
                  σ1.(reg)) in _Hriplookupzfupdated''''.

                rewrite <- (ireg_lookup_eq  (<[ir r:=num (rv ^& mv)]>
                                              (<[fl rflags:=flg (flags_set_remove(flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                             rip iv) in H0.
                2:{
                  auto.
                }
                
               rewrite <- (regset_includes_general_reg (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)))
                 
                            (WordImpl.wplus iv (WordImpl.from_nat 64 3))
                            rip) in H0.
                   
                destruct (some_state_eq σ2
                                         {|
         machine_base.cpu := σ1.(machine_base.cpu);
         reg := <[ir rip:=num (WordImpl.wplus iv (WordImpl.from_nat 64 3))]>
                  (<[ir r:=num (rv ^& mv)]> (<[fl rflags:=flg (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF)]> σ1.(reg)));
         mem := PhysMemTomem (memToPhysMem σ1.(mem)) |}) in H0; first auto.
                
                
            destruct H1 as [Hreg [Hmem Hstateeq]]. 
            rewrite  Hstateeq.
            rewrite pmemTomem.
           
            iFrame "Hph".
            
           iModIntro. iSplit=> //.
           

           iApply "Hpost".
           
           iNext.

           iFrame "Hcr3".
           unfold P'.
           iSplitR.
           {
             done.
           }
           
           iExists (flags_set_remove (flags_set_remove (flags_set_remove (flags_set_remove flagslist ZF) OF) PF) SF).
           iSplitL "Hripdst";iFrame.
           done.
          
           iSplitR.
           {
             
             done.
           }
          
           done.
          }  
          

    }
    }
    }
    

     
Qed.

End  wpd_and_reg64_reg64.
