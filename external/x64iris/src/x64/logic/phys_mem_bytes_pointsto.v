From iris.algebra Require Import auth gmap agree.
From iris.base_logic.lib Require Export own.
From iris.bi.lib Require Import fractional.
From iris.proofmode Require Import tactics.
From iris.algebra Require Import excl_auth .
From x64iris Require Import  addr_reg lang iris_extra machine_base rules_base vprop phys_mem_pointsto .

From x64iris Require Import current_axioms
  notation
  x64semantics
  wp_state_interp
  gen_addrspace
  gen_reg gen_mem
  reg_rules
  gen_global_addrspaces
  mem_rules
  wp_hoare_d
  machine_defs
  machine_lemmas
  phys_mem_pointsto
  wp_seq vprop virtual_pointsto.
From x64iris Require Import    Map .
From AMD64 Require Import Word Instructions.
Require Import Setoid.
Require Import Coq.Init.Logic.

Set Default Proof Using "Type".
Import uPred.

Definition offset_set : list nat  := (cons 0 ( cons 8 (cons 16 (cons 24 (cons 32 (cons 40 (cons 48 (cons 56 nil)))))))).

Definition word64_to_word8s_indices (w:word 64): list (word 64) := (cons w
                                                          (cons (natToWord 64 ((wordToNat w) + 8))
                                                             (cons (natToWord 64 ((wordToNat w) + 16))
                                                                (cons (natToWord 64 ((wordToNat w) + 24))
                                                                   (cons (natToWord 64 ((wordToNat w) + 32))
                                                                      (cons (natToWord 64 ((wordToNat w) + 40))
                                                                         (cons (natToWord 64 ((wordToNat w) + 48))
                                                                               (cons (natToWord 64 ((wordToNat w) + 56)) nil)))))))).
Definition word64_to_word8s (w:word 64) : list (word 8) :=
 ( cons
    (fst (word_partition 56 w) )
    (
      cons
        (fst (word_partition 48 (snd (word_partition 56 w) )))
        (
          cons
            (fst (word_partition 40 (snd (word_partition 48 (snd (word_partition 56 w) )))))
            (
              cons
                (fst (word_partition 32 (snd (word_partition 40 (snd (word_partition 48 (snd (word_partition 56 w) )))))))
                (
                  cons
                    (fst (word_partition 24 (snd (word_partition 32 (snd (word_partition 40 (snd (word_partition 48 (snd (word_partition 56 w) )))))))))
                    (
                      cons
                        (fst (word_partition 16 (snd (word_partition 24 (snd (word_partition 32 (snd (word_partition 40 (snd (word_partition 48 (snd (word_partition 56 w) )))))))))))
                        (
                          cons
                            (fst (word_partition 8 (snd (word_partition 16 (snd (word_partition 24 (snd (word_partition 32 (snd (word_partition 40 (snd (word_partition 48 (snd (word_partition 56 w) )))))))))))))
                            (
                              cons
                                (snd (word_partition 8 (snd (word_partition 16 (snd (word_partition 24 (snd (word_partition 32 (snd (word_partition 40 (snd (word_partition 48 (snd (word_partition 56 w) ))))))))))))) nil)))))))).

Definition word64_to_word8s_raw_ctx (w:word 64) : gmap nat  (word 8) :=
  (<[ (wordToNat w) := (fst (word_partition 56 w) ) ]>
    
         ( <[  ((wordToNat w) + 8)%nat := (fst (word_partition 48 (snd (word_partition 56 w) ))) ]> 
        
          (
             <[  ((wordToNat w) + 16)%nat := (fst (word_partition 40 (snd (word_partition 48 (snd (word_partition 56 w) ))))) ]>
            
                 (  <[ ( (wordToNat w) + 24)%nat := (fst (word_partition 32 (snd (word_partition 40 (snd (word_partition 48 (snd (word_partition 56 w) ))))))) ]>
                  
                    ( <[ ( (wordToNat w) + 32)%nat := (fst (word_partition 24 (snd (word_partition 32 (snd (word_partition 40 (snd (word_partition 48 (snd (word_partition 56 w) ))))))))) ]>
                    
                      
                        ( <[ ( (wordToNat w) + 40)%nat := (fst (word_partition 16 (snd (word_partition 24 (snd (word_partition 32 (snd (word_partition 40 (snd (word_partition 48 (snd (word_partition 56 w) ))))))))))) ]>
                        
                          
                            ( <[  ((wordToNat w) + 48)%nat := (fst (word_partition 8 (snd (word_partition 16 (snd (word_partition 24 (snd (word_partition 32 (snd (word_partition 40 (snd (word_partition 48 (snd (word_partition 56 w) ))))))))))))) ]>
                               ( <[ ((wordToNat w) + 56)%nat := (snd (word_partition 8 (snd (word_partition 16 (snd (word_partition 24 (snd (word_partition 32 (snd (word_partition 40 (snd (word_partition 48 (snd (word_partition 56 w) ))))))))))))) ]> ∅ )
                            )
                       )
                   )
                )
         )
    )
 ).

Definition word64_to_word8s_ctx (w:word 64) : word 64 * list (word 8) :=  (w,  word64_to_word8s w ).

From iris.algebra Require Import auth gmap agree.
From iris.base_logic.lib Require Export own.
From iris.bi.lib Require Import fractional.
From iris.proofmode Require Import tactics.
From x64iris Require Import  addr_reg lang iris_extra machine_base rules_base gen_mem gen_reg vprop .

Set Default Proof Using "Type".
Import uPred.


Section gen_mem.
  Context `{gen_memG (word 64) (nat) (word 8) Σ}.
  Implicit Types P Q : iProp Σ.
  Implicit Types Φ : (word 64) → iProp Σ.
  Implicit Types σ : gmap (word 64) (gmap (nat) (word 8)).
  Implicit Types h g : gen_memUR (word 64) (nat) (word 8).
  Implicit Types v : (word 8).
  Implicit Types c d: (word 64).
  Implicit Types f: (nat).

 Definition fiveonetwo : Qp := ((1/2)*(1/2)*(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2))%Qp.
  Definition fiveonetwo2 : Qp := (fiveonetwo * fiveonetwo)%Qp.
  Definition fiveonetwo3 : Qp := (fiveonetwo * fiveonetwo * fiveonetwo)%Qp.
  Definition fiveonetwo4 : Qp := (fiveonetwo * fiveonetwo * fiveonetwo * fiveonetwo)%Qp.
  Definition fiveonetwo5 : Qp := (fiveonetwo * fiveonetwo * fiveonetwo * fiveonetwo * fiveonetwo)%Qp.

  (** General properties of mapsto *)
  Global Instance mapsto_timeless (l1: (word 64)) (l2: (nat)) q v : Timeless (pmapsto_def l1  l2 q v).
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

  
Lemma pmapsto_q (l1 : (word 64))  (l2:  (nat)) (q:Qp)  (v: (word 8)) :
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
  Lemma mapsto_valid d f (q:Qp) (v:word 8) : pmapsto_def d f q v -∗ ✓ q.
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

Section x64_mem_byte_rules.

  Context `{gen_memG (word 64) (nat) (word 8) Σ}  .

  Definition pmapsto_byte  (w:word 64) (off:nat) (q:Qp) (v:word 8)  : vProp Σ :=  
      pmapsto_def_v w off q v.    
 
  End x64_mem_byte_rules.
