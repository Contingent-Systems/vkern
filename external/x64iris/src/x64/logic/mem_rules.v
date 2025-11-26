From iris.algebra Require Import auth gmap agree.
From iris.base_logic.lib Require Export own.
From iris.bi.lib Require Import fractional.
From iris.proofmode Require Import tactics.
From x64iris Require Import  addr_reg lang iris_extra machine_base (*rules_base*) gen_mem gen_reg vprop .

Set Default Proof Using "Type".
Import uPred.
Section gen_mem.
  Context `{gen_memG (word (64-12)) (word 12) (word 64) Σ}.
  Implicit Types P Q : iProp Σ.
  Implicit Types Φ : (word 64) → iProp Σ.
  Implicit Types σ : gmap (word (64-12)) (gmap (word 12) (word 64)).
  Implicit Types h g : gen_memUR (word (64-12)) (word 12) (word 64).
  Implicit Types v : (word 64).
  Implicit Types c d: (word (64-12)).
  Implicit Types f: (word 12).

 Definition fiveonetwo : Qp := ((1/2)*(1/2)*(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2))%Qp.
  Definition fiveonetwo2 : Qp := (fiveonetwo * fiveonetwo)%Qp.
  Definition fiveonetwo3 : Qp := (fiveonetwo * fiveonetwo * fiveonetwo)%Qp.
  Definition fiveonetwo4 : Qp := (fiveonetwo * fiveonetwo * fiveonetwo * fiveonetwo)%Qp.
  Definition fiveonetwo5 : Qp := (fiveonetwo * fiveonetwo * fiveonetwo * fiveonetwo * fiveonetwo)%Qp.

  (** General properties of mapsto *)
  Global Instance mapsto_timeless (l1: (word (64-12))) (l2: (word 12)) q v : Timeless (pmapsto_def l1  l2 q v).
  Proof. simpl.
         rewrite  /mapsto_def.
         
         apply _. Qed.
  Global Instance mapsto_fractional d f v : Fractional (λ q, pmapsto_def d f  q v)%I.
  Proof.
    intros p q. by rewrite /mapsto_def -own_op -auth_frag_op
      singleton_op singleton_op -pair_op agree_idemp.
  Qed.
  Global Instance mapsto_as_fractional d f q v :
    AsFractional (pmapsto_def d  f q v) (λ q, pmapsto_def d f q v)%I q.
  Proof. split. done. apply _. Qed.

  
Lemma pmapsto_q (l1 : (word (64-12)))  (l2:  (word 12)) (q:Qp)  (v: (word 64)) :
 (fiveonetwo + q)%Qp = 1%Qp ->    pmapsto_def l1 l2  1%Qp v ⊣⊢
     pmapsto_def l1  l2  fiveonetwo v ∗  pmapsto_def l1 l2  q v.
  Proof.

    intro Hsum.
    rewrite -mapsto_fractional.
    rewrite Hsum.
    done. 
Qed.

  Lemma mapsto_agree d f q1 q2 v1 v2 : pmapsto_def d  f q1 v1 -∗ pmapsto_def d f q2 v2 -∗ ⌜v1 = v2⌝.
  Proof.
    apply wand_intro_r.
    rewrite /mapsto_def.
    rewrite -own_op -auth_frag_op own_valid discrete_valid.
    rewrite auth_frag_valid. rewrite ?singleton_op ?singleton_valid -pair_op.
    f_equiv. by intros [_ ?%to_agree_op_inv_L].
  Qed.

 
  Check pmapsto_def.
  Lemma mapsto_valid d f (q:Qp) (v:word 64) : pmapsto_def d f q v -∗ ✓ q.
  Proof.
    rewrite /pmapsto_def own_valid !discrete_valid auth_frag_valid.
    apply pure_mono. rewrite ?singleton_valid. inversion 1; auto.
  Qed.

  Lemma mapsto_valid2 d f q1 q2 v1 v2 :
    pmapsto_def d f q1 v1 -∗ pmapsto_def d f  q2 v2 -∗ ✓ (q1 + q2)%Qp.
  Proof.
    iIntros "H1 H2". iDestruct (mapsto_agree with "H1 H2") as %->.
    iApply (mapsto_valid d f _ v2). iFrame.
  Qed.
  
    Lemma gen_mem_alloc1  σ d f v :
    σ !! d = None → gen_mem_ctx σ ==∗ gen_mem_ctx (<[d := {[f:=v]}]>σ) ∗  pmapsto_def d f 1 v.
  Proof. 
    
    iIntros (?) "Hσ". rewrite /gen_mem_ctx /pmapsto_def.
    iMod (own_update with "Hσ") as "[Hσ Hl]".
    { eapply auth_update_alloc,
        (alloc_singleton_local_update _ _ {[ f := (1%Qp, to_agree (v:leibnizO _))]})=> //.
        - by apply lookup_to_gen_mem_None.
        - by apply singleton_valid.
    }
    iModIntro.
    iFrame.
    unfold gen_mem_ctx.
    rewrite  to_gen_mem_insert1. rewrite /to_gen_heap map_fmap_singleton. iFrame.
  Qed.

  Lemma gen_mem_alloc2 σ σd d f v :
    σ !! d = Some σd →
    σd !! f = None →
    gen_mem_ctx σ ==∗ gen_mem_ctx (<[d := <[f:=v]> σd]>σ) ∗ pmapsto_def d  f 1 v.
  Proof.

    iIntros (??) "Hσ". rewrite /gen_mem_ctx  /pmapsto_def.
   
    iMod (own_update with "Hσ") as "[Hσ Hl]".
    { eapply auth_update_alloc.
      eapply insert_alloc_local_update.
      - by apply lookup_to_gen_mem_Some.
      - rewrite //=.
      - eapply (alloc_singleton_local_update _ _ (1%Qp, to_agree (v:leibnizO _))) => //=.
        by apply lookup_to_gen_heap_None.
    }
    iModIntro.
    iFrame.
    unfold gen_mem_ctx.
    rewrite to_gen_mem_insert1 to_gen_heap_insert. iFrame.
  Qed.
  
    Lemma gen_mem_dealloc  σ σd d f v :
    σ !! d = Some σd →
    gen_mem_ctx σ -∗ pmapsto_def d  f  1 v ==∗ gen_mem_ctx (<[d := delete f σd]> σ).
  Proof.
    
    iIntros (?) "Hσ Hl". rewrite /gen_mem_ctx /pmapsto_def.

    rewrite to_gen_mem_delete2.
    iMod (own_update_2 with "Hσ Hl") as "[$ Hl]"; last by auto.
    eapply auth_update, singleton_local_update.
    { by eapply lookup_to_gen_mem_Some. }
    eapply (delete_singleton_local_update _ _ _).
  Qed.


  Lemma gen_mem_valid_v σ d f q v :
    gen_mem_ctx_v σ -∗ d \~\ f  ↦ₐ{q} v -∗ ⌜ ∃ σd, σ !! d = Some σd ∧ σd !! f = Some v⌝.
  Proof.
    intro x.
    iIntros "Hσ Hl". rewrite /gen_mem_ctx_v /pmapsto_def_v.
    iDestruct (own_valid_2 with "Hσ Hl")
      as %[Hl%gen_mem_singleton_included _]%auth_both_valid_discrete; auto.
  Qed.

  
  Lemma gen_mem_valid σ d f q v :
    gen_mem_ctx σ -∗ pmapsto_def d  f q v -∗ ⌜ ∃ σd, σ !! d = Some σd ∧ σd !! f = Some v⌝.
  Proof.
    iIntros "Hσ Hl". rewrite /gen_mem_ctx_v /pmapsto_def_v.
    iDestruct (own_valid_2 with "Hσ Hl")
      as %[Hl%gen_mem_singleton_included _]%auth_both_valid_discrete; auto.
  Qed.

  
    Lemma gen_mem_valid_non_drop_v σ d f q v :
    gen_mem_ctx_v σ -∗ d \~\ f  ↦ₐ{q} v -∗ ⌜ ∃ σd, σ !! d = Some σd ∧ σd !! f = Some v⌝ ∗ gen_mem_ctx_v σ ∗ d \~\ f  ↦ₐ{q} v .
    Proof.
      intro x.
    iIntros "Hσ Hl". rewrite /gen_mem_ctx_v /pmapsto_def_v.
    iDestruct (own_valid_2 with "Hσ Hl")
      as %[Hl%gen_mem_singleton_included _]%auth_both_valid_discrete; auto.
    iFrame "Hσ".
    iFrame "Hl".
    iPureIntro.
    done.
  Qed.

    Lemma gen_mem_valid_non_drop σ d f q v :
    gen_mem_ctx σ -∗ pmapsto_def d  f q v -∗ ⌜ ∃ σd,  σ !! d = Some σd ∧ σd !! f = Some v⌝ ∗ gen_mem_ctx σ ∗ pmapsto_def d f  q v .
    Proof.
    iIntros "Hσ Hl". rewrite /gen_mem_ctx /pmapsto_def.
    iDestruct (own_valid_2 with "Hσ Hl")
      as %[Hl%gen_mem_singleton_included _]%auth_both_valid_discrete; auto.
    iFrame "Hσ".
    iFrame "Hl".
    iPureIntro.
    done.
  Qed.

    Lemma gen_mem_update  σ σd d f v1 v2 :
    σ !! d = Some σd →
    gen_mem_ctx σ -∗ pmapsto_def d f 1 v1 ==∗ gen_mem_ctx ((<[d := <[f:=v2]> σd]> σ)) ∗ pmapsto_def d f 1  v2.
  Proof.
    
    iIntros  (Hind) "Hσ Hl". rewrite /gen_mem_ctx /pmapsto_def.
    iDestruct (own_valid_2 with "Hσ Hl")
      as %[Hl%gen_mem_singleton_included _]%auth_both_valid_discrete.
    destruct Hl as (σd'&Hlookup&Hdf). assert (σd = σd') as <- by congruence.

    
    iMod (own_update_2 with "Hσ Hl") as "[Hσ Hl]".
    { eapply auth_update, singleton_local_update.
      { by eapply lookup_to_gen_mem_Some. }
      eapply singleton_local_update,
        (exclusive_local_update _ (1%Qp, to_agree (v2:leibnizO _)))=> //.
      by rewrite /to_gen_mem lookup_fmap Hdf. }
    iModIntro.
    unfold gen_mem_ctx.
    rewrite to_gen_mem_insert2. iFrame.
  Qed.

End gen_mem.

Section x64_mem_rules.

  Context `{ fG : !x64hG Σ }.

  Lemma exploit_mem_memval  (σr:Reg) (σm:Mem) (c:(word (64-12))) (f:(word 12)) q (v:(word 64)) :
  x64h_interp_v  σm  σr ∗
  c \~\ f  ↦ₐ{q} v -∗
  ⌜ ∃ σd, σm !! c = Some σd ∧ σd !! f = Some v⌝.
  Proof.
    intro x.
    iIntros  "(Hh & Hc)".

    rewrite /x64h_interp_v.
    iDestruct "Hh" as "[Hmh Hrh]".

    iDestruct (gen_mem_valid σm c f q v with "[Hmh]") as "Hmhh".
    {
      iFrame.
    }
    
    iSpecialize ("Hmhh" with "Hc").
    iFrame.
  Qed.

  Ltac exploit_mem_memval_ c :=
    iDestruct (exploit_mem_memval _ _ c _  _ _ with "[$]") as %(?);
    [ eassumption |].

  Lemma x64h_mem_update_dep σr σm σd d f  b b' :
  ((<[d := <[f:=b]> σd]> σm)) !! d = Some σd →
  gen_reg_interp_ctx σr ∗
  gen_mem_ctx ((<[d := <[f:=b]> σd]> σm)) ∗
  pmapsto_def d f 1 b ==∗
  gen_mem_ctx ((<[d := <[f:=b']> σd]> σm)) ∗                  
  gen_reg_interp_ctx σr ∗
  pmapsto_def d f  1 b'.
  Proof.
    iIntros (Hind) "(Hhr & Hhm)".

    iDestruct "Hhm" as "[Hmh Hmapsto]".
    
    iMod (gen_mem_update  _  σd  d f b b' with "Hmh Hmapsto") as "(Hmh & Hmapsto)".
    {
      auto.
      
    } 
    rewrite insert_insert.
    (* Conclude. *)
    iModIntro. iFrame. 
  Qed.

Lemma x64h_mem_update_1_dep  σr σm σd  d f b b' :
  σm !! d = Some σd  →
  let σmem :=  (<[d := <[f:=b']> σd]> σm) in
  x64h_interp σm σr   ∗  pmapsto_def d f  1 b   ==∗
  gen_mem.gen_mem_ctx σmem ∗ gen_reg_interp  σr ∗  pmapsto_def d  f 1 b'.
Proof.
  intros Hl ?. 
  (* Perform a ghost state update. *)
  iIntros "(Hh & Hmapsto)".
  iDestruct "Hh" as "[Hmemh Hregh]".
  iDestruct (gen_mem_valid_non_drop σm d f 1 b with "[Hmemh]") as "HH".
  {
    iFrame.
  }
  iSpecialize ("HH" with "Hmapsto").
  iDestruct "HH" as "[Hlookup [Hmemh Hmapsto]]".

  
  
  iDestruct "Hlookup" as (σd0) "[% %]".
  rewrite Hl in H.  
  assert ( σd = σd0).
  {
    inversion H.
    done.
  }
  
  iAssert ( ⌜σm !! d = Some σd⌝)%I as "Hreglookup".
  {
    iPureIntro.
    done.
  }
  
  iMod (x64h_mem_update_dep σr σm σd d f b b' 
          with "[Hmemh Hregh Hmapsto Hreglookup ]")
    as "(Hh & Hmapsto)".
  {
    
    
    rewrite insert_id;auto.
    
    
    rewrite insert_id;auto.

    rewrite <- H0.
    rewrite H1.
    
    done.    
  }

  {
    

       rewrite insert_id;auto.
       iFrame.
    
       rewrite insert_id;auto.
       rewrite H1.
       done.
  }

  unfold σmem.
  iModIntro.
  iFrame.

Qed.


  End x64_mem_rules.
