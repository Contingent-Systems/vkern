From iris.algebra Require Import auth gmap agree  gmap_view frac.
From iris.base_logic.lib Require Export own.
From iris.bi.lib Require Import fractional.
From iris.proofmode Require Import tactics.
From x64iris Require Import addr_reg lang iris_extra machine_base  wp_state_interp gen_reg.

Set Default Proof Using "Type".
Import uPred.

Section x64_reg_rules.

  Context `{ fG : !x64hG Σ }.
  
  Implicit Types σr :Reg.

    Lemma exploit_reg_mapsto_non_drop σr l q b :
    gen_reg_interp σr -∗ reg_mapsto_def l q b -∗ ⌜σr !! l = Some b⌝ ∗ gen_reg_interp σr ∗ reg_mapsto_def l q b .
    Proof.

      iIntros "Hh Hmapsto".
      iDestruct (gen_reg_valid with "Hh Hmapsto") as %?.
      iSplitR.
      {
        iPureIntro.
        done.
      }
      
    iFrame.
    Qed.
    
    Lemma exploit_reg_mapsto_non_drop_v σr l q b :
    gen_reg_interp_v σr -∗ l  ↦ᵣ{q} b -∗ ⌜σr !! l = Some b⌝ ∗ gen_reg_interp_v σr ∗ l  ↦ᵣ{q} b .
    Proof.
      intro x.
      iIntros "Hh Hmapsto".
      iDestruct (gen_reg_valid_v with "Hh Hmapsto") as %?.
      iSplitR.
      {
        iPureIntro.
        done.
      }
      
    iFrame.
  Qed.


    Lemma exploit_reg_mapsto σr l q b :
      gen_reg_interp σr -∗ reg_mapsto_def l q b -∗ ⌜σr !! l = Some b⌝.
    Proof.
      iIntros "Hh Hmapsto".
      iDestruct (gen_reg_valid with "Hh Hmapsto") as %?.
      eauto.
    Qed.

    Lemma exploit_reg_mapsto_v σr l q b :
      gen_reg_interp_v σr -∗ l  ↦ᵣ{q} b -∗ ⌜σr !! l = Some b⌝.
    Proof.
      intro x.
      iIntros "Hh Hmapsto".
      iDestruct (gen_reg_valid_v with "Hh Hmapsto") as %?.
      eauto.
    Qed.
    (*
    Lemma x64h_reg_alloc_v  `{!BiBUpd _} σr (l:greg) (b:word 64)  :
      σr !! l = None →
      gen_reg_interp_v σr ==∗
          gen_reg_interp_v (<[l:=(num b)]> σr) ∗
          l  ↦ᵣ (num b) .
    Proof.
     intro H0.
    intros x.
    iIntros "Hσ".
    rewrite /gen_heap_interp. rewrite /reg_mapsto_eq /reg_mapsto_def /=.
    rewrite (vprop_bupd _ x).
    rewrite (vprop_bupd_dist _ _ x).

    
    
    iMod (own_update with "Hσ") as "[Hσ Hl]".
    { eapply (gmap_view_alloc _ l (DfracOwn 1)); done. }
    iModIntro. iFrame. 
    Qed.
     *)
    Lemma x64h_reg_alloc   σr (l:greg) (b:word 64)  :
      σr !! l = None →
      gen_reg_interp σr ==∗
          gen_reg_interp (<[l:=(num b)]> σr) ∗
          reg_mapsto_def l (DfracOwn 1) (num b) .
    Proof.
     intro H0.
    iIntros "Hσ".
    rewrite /gen_heap_interp.
    rewrite /reg_mapsto_eq /reg_mapsto_def /=.
    
    iMod (own_update with "Hσ") as "[Hσ Hl]".
    { eapply (gmap_view_alloc _ l (DfracOwn 1)); done. }
    iModIntro. iFrame. 
    Qed.
    

  Lemma x64h_reg_update_dep  σr σm  l b b' :
  gen_mem.gen_mem_ctx σm ∗
  gen_reg_interp (<[l := b]> σr) ∗
  reg_mapsto_def l (DfracOwn 1) b ==∗
  gen_mem.gen_mem_ctx σm ∗
  gen_reg_interp (<[l := b']> σr) ∗
  reg_mapsto_def l  (DfracOwn 1) b'.
  Proof.
  iIntros "(Hhr & Hmapsto)".

  iDestruct "Hmapsto" as "[Hh Hmapsto]".
  (* Update [σ] with a mapping of [l] to [b']. *)
  iMod (gen_reg_update _ l _ b' with "Hh Hmapsto") as "(Hh & Hmapsto)".
  rewrite insert_insert.
    (* Conclude. *)
    iModIntro. iFrame. 
Qed.

  (*
  Lemma x64h_reg_update_dep_v  `{BiBUpd _} σr σm  l b b' :
  gen_mem.gen_mem_ctx_v σm ∗
  gen_reg_interp_v (<[l := b]> σr) ∗
  l  ↦ᵣ b ==∗
  gen_mem.gen_mem_ctx_v σm ∗
  gen_reg_interp_v (<[l := b']> σr) ∗
  l  ↦ᵣ b'.
  Proof.
    intro x .
  iIntros "(Hhr & Hmapsto)".

  iDestruct "Hmapsto" as "[Hh Hmapsto]".
  (* Update [σ] with a mapping of [l] to [b']. *)
   rewrite (vprop_bupd _ x).
   rewrite (vprop_bupd_dist _ _ x).
   
  iMod (gen_reg_update  _ l _ b' with "Hh Hmapsto") as "(Hh & Hmapsto)".
  rewrite insert_insert.
    (* Conclude. *)
    iModIntro. iFrame. 
Qed.
   *)
  
  Lemma exploit_register_regval_non_drop σr σm c q v :
  x64h_interp  σm  σr ∗
  reg_mapsto_def c q v -∗
  ⌜ σr !! c = Some v ⌝ ∗ x64h_interp σm σr ∗ reg_mapsto_def c q v.
Proof.
  iIntros  "(Hh & Hc)".

  iDestruct "Hh" as "[Hhmem Hhreg]".
  iDestruct (exploit_reg_mapsto_non_drop σr c q v with "[Hhreg]") as "HH".
  {
    iFrame.

    
  }
  
  iDestruct ("HH" with "Hc") as "Hcv".
  iDestruct "Hcv" as "[Hreflookup [Hreginterp Hcv]]".
  iAssert(x64h_interp σm σr)%I with "[Hhmem Hreginterp]" as "Hx64h".
  {    
    iFrame.
  }

  iFrame.
Qed.

Lemma exploit_register_regval_non_drop_v `{BiBUpd} σr σm c q v :
  x64h_interp_v  σm  σr ∗
  c ↦ᵣ{q} v -∗
  ⌜ σr !! c = Some v ⌝ ∗ x64h_interp_v σm σr ∗ c ↦ᵣ{q} v.
Proof.
  intro x.
  iIntros  "(Hh & Hc & %)".

  iDestruct "Hh" as "[Hhmem Hhreg]".
  
  iDestruct (exploit_reg_mapsto_non_drop σr c q v with "[Hhreg]") as "HH".
  {
    iFrame.

    
  }

  unfold reg_mapsto_def.
  iDestruct ("HH" with "Hc") as "Hcv".
  iDestruct "Hcv" as "[Hreflookup [Hreginterp Hcv]]".
  iAssert(x64h_interp σm σr)%I with "[Hhmem Hreginterp]" as "Hx64h".
  {    
    iFrame.
  }

  iFrame.
  done.
Qed.

Lemma exploit_register_regval_v σr σm c q v :
  x64h_interp_v  σm  σr ∗
  c ↦ᵣ{q} v -∗
  ⌜ σr !! c = Some v ⌝.
Proof.
  intro x.
  iIntros  "(Hh & Hc & %)".
  iDestruct (exploit_reg_mapsto σr c q v with "[Hh]") as "HH".
  {
    iFrame.
    rewrite /x64h_interp.
    iDestruct "Hh" as "[Hmh Hrh]".
    iFrame.
  }
  
  iDestruct ("HH" with "Hc") as "Hcv".
  iFrame.

Qed.

Lemma exploit_register_regval σr σm c q v :
  x64h_interp  σm  σr ∗
  reg_mapsto_def c q v -∗
  ⌜ σr !! c = Some v ⌝.
Proof.
  iIntros  "(Hh & Hc )".
  iDestruct (exploit_reg_mapsto σr c q v with "[Hh]") as "HH".
  {
    iFrame.
    rewrite /x64h_interp.
    iDestruct "Hh" as "[Hmh Hrh]".
    iFrame.
  }
  
  iDestruct ("HH" with "Hc") as "Hcv".
  iFrame.
Qed.

Ltac exploit_register_regval_ c :=
  iDestruct (exploit_register_regval _ c _ _ with "[$]") as %(?);
    [ eassumption |].

End x64_reg_rules.

(* ------------------------------------------------------------------------ *)

Lemma x64h_reg_update_1_dep  `{!x64hG Σ} σr σm l b b' :
  σr !! l = Some b →
  let σreg := <[l := b']> σr in
  x64h_interp σm σr   ∗ reg_mapsto_def l (DfracOwn 1) b   ==∗
  gen_mem.gen_mem_ctx σm ∗ gen_reg_interp  σreg ∗ reg_mapsto_def l (DfracOwn 1) b'.
Proof.
  intros Hl ?. 
  (* Perform a ghost state update. *)
  iIntros "(Hh & Hmapsto)".
  iAssert ( ⌜σr !! l = Some b⌝)%I as "Hreglookup".
  {
    iPureIntro.
    done.
  }
  
  iDestruct "Hh" as "[Hmemh Hregh]".
  iMod (x64h_reg_update_dep σr σm l b b' 
          with "[Hmemh Hregh Hmapsto Hreglookup]")
    as "(Hh & Hmapsto)".
  {
    iFrame "Hmemh".

    rewrite insert_id;auto.
    iFrame.
  }
  iModIntro.

  iFrame.
Qed.

Lemma x64h_store_reg_dep `{!x64hG Σ} σr σm c v w  :
   σr !! c = Some  v →
  let σreg := <[c := w]> σr in
  x64h_interp σm σr  ∗ reg_mapsto_def c (DfracOwn 1) v  ==∗
  x64h_interp σm σreg ∗ reg_mapsto_def c (DfracOwn 1) w  .
Proof.
  intros.
  unfold x64h_interp.
  iIntros "(Hgenm  & Hregptsto)".
  
  iDestruct (x64h_reg_update_1_dep σr σm c v w with "[Hgenm Hregptsto]") as ">Hupdated".
  {
    eauto.
  }
  {
    iFrame.
  }

  iModIntro.
  iDestruct "Hupdated" as "[Hhmem [Hregh Hcpts]]".
  iFrame "Hcpts".
  
  iFrame.
Qed.

Lemma x64h_store_sreg_dep `{!x64hG Σ} σr σm c b b' :
  let σreg := <[c := b']> σr in
  σr !! c = Some b →
  x64h_interp σm σr  ∗  reg_mapsto_def c (DfracOwn 1) b   ==∗
  x64h_interp σm σreg ∗ reg_mapsto_def c (DfracOwn 1) b' .
Proof.
  intros.
  rewrite /x64h_interp.
  
  iIntros "[Hinterp Hpts]".
  iDestruct( x64h_reg_update_1_dep _ _ _ b b' with "[Hinterp Hpts]") as ">Hupdt".
  {
    eauto.
  }
  {
    iFrame.
  }

  iModIntro.

   iDestruct "Hupdt" as "[Hhmem [Hregh Hcpts]]".
  iFrame "Hcpts".
  
  iFrame.
Qed.
