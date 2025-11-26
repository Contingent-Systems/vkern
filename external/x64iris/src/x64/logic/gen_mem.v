(*
---------------------------------------------------------------------------------
| Title: gen_mem.v                                                           |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |                                                                       
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| Desc: Ghost map abstracting physical memory defined in Section 4               |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
|                                                                                |
-------------------------------------------------------------------------------
 *)
From iris.algebra Require Import auth gmap agree.
From iris.base_logic.lib Require Export own gen_heap.
From iris.bi.lib Require Import fractional.
From iris.proofmode Require Import tactics.
From x64iris Require Import vprop pointwise.
From x64iris Require Import CC_ectx_lifting
     CC_ectxi_language CC_ectx_lifting weakestpre.
From iris.prelude Require Import options.

  
Set Default Proof Using "Type".
Import uPred.

Definition fiveonetwo : Qp := ((1/2)*(1/2)*(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2))%Qp.
  Definition fiveonetwo2 : Qp := (fiveonetwo * fiveonetwo)%Qp.
  Definition fiveonetwo3 : Qp := (fiveonetwo * fiveonetwo * fiveonetwo)%Qp.
  Definition fiveonetwo4 : Qp := (fiveonetwo * fiveonetwo * fiveonetwo * fiveonetwo)%Qp.
  Definition fiveonetwo5 : Qp := (fiveonetwo * fiveonetwo * fiveonetwo * fiveonetwo * fiveonetwo)%Qp.
  
Definition gen_memUR (L1 L2 V : Type) `{Countable L1} `{Countable L2} : ucmra :=
  gmapUR L1 (gmapUR L2 (prodR fracR (agreeR (leibnizO V)))).

Definition gen_heapUR (L V : Type) `{Countable L} : ucmra :=
  gmapUR L (prodR fracR (agreeR (leibnizO V))).

Definition to_gen_heap {L V} `{Countable L} : gmap L V → gen_heapUR L V :=
  fmap (λ v, (1%Qp, to_agree (v : leibnizO V))).

Definition to_gen_mem {L1 L2 V} `{Countable L1} `{Countable L2} :
  gmap L1 (gmap L2 V) → gen_memUR L1 L2 V :=
  fmap (λ m, to_gen_heap m).

(** The CMRA we need. *)
Class gen_memG (L1 L2 V : Type) (Σ : gFunctors) `{Countable L1} `{Countable L2} := GenMemG {
  gen_mem_inG :> inG Σ (authR (gen_memUR L1 L2 V));
  gen_mem_name : gname
}.
Arguments gen_mem_name {_ _ _ _ _ _ _ _} _ : assert.

Class gen_memPreG (L1 L2 V : Type) (Σ : gFunctors) `{Countable L1} `{Countable L2} :=
  { gen_mem_preG_inG :> inG Σ (authR (gen_memUR L1 L2 V)) }.

Definition gen_memΣ (L1 L2 V : Type) `{Countable L1} `{Countable L2} : gFunctors :=
  #[GFunctor (authR (gen_memUR L1 L2 V))].

Instance subG_gen_memPreG {Σ L1 L2 V} `{Countable L1} `{Countable L2} :
  subG (gen_memΣ L1 L2 V) Σ → gen_memPreG L1 L2 V Σ.
Proof. solve_inG. Qed.

Section definitions.
  Context `{hG : gen_memG L1 L2 V Σ}.

  Definition gen_mem_ctx (σ : gmap L1 (gmap L2 V)) : iProp Σ :=
    own (gen_mem_name hG) (● (to_gen_mem σ)).

  Definition pmapsto_def (l1 : L1)  (l2: L2)  (q: Qp) (v: V) : iProp Σ :=
    own (gen_mem_name hG) (◯ {[ l1 := {[ l2 := (q, to_agree (v : leibnizO V)) ]} ]})  .

  
 
 
(*  
  Definition mapsto_aux : seal (@mapsto_def). by eexists. Qed.
  Definition mapsto := mapsto_aux.(unseal).
  Definition mapsto_eq : @mapsto = @mapsto_def := mapsto_aux.(seal_eq).*)
End definitions.

Section to_gen_heap.
  Context (L V : Type) `{Countable L}.
  Implicit Types σ : gmap L V.

   Context (L1 L2 : Type) `{Countable L1} `{Countable L2}.
   Implicit Types θ : gmap L1 (gmap L2 V).
   
  (** Conversion to heaps and back *)
  Lemma to_gen_heap_valid σ : ✓ to_gen_heap σ.
  Proof. intros l. rewrite lookup_fmap. by case (σ !! l). Qed.
  Lemma lookup_to_gen_heap_None σ l : σ !! l = None → to_gen_heap σ !! l = None.
  Proof. by rewrite /to_gen_heap lookup_fmap=> ->. Qed.

  Lemma to_gen_heap_insert l v σ :
    to_gen_heap (<[l:=v]> σ) = <[l:=(1%Qp, to_agree (v:leibnizO V))]> (to_gen_heap σ).
  Proof. by rewrite /to_gen_heap fmap_insert. Qed.
  Lemma to_gen_heap_delete l σ :
    to_gen_heap (delete l σ) = delete l (to_gen_heap σ).
  Proof. by rewrite /to_gen_heap fmap_delete. Qed.
End to_gen_heap.

Section to_gen_mem.
  Context (L1 L2 V : Type) `{Countable L1} `{Countable L2}.
  Implicit Types σ : gmap L1 (gmap L2 V).

  (** Conversion to mem map and back *)
  Lemma to_gen_mem_valid σ : ✓ to_gen_mem σ.
  Proof.
    intros l1. rewrite lookup_fmap.
    case (σ !! l1); last done.
    intros m l2. rewrite lookup_fmap.
    case (m !! l2); done.
  Qed.
  
  Lemma lookup_to_gen_mem_None σ l : σ !! l = None → to_gen_mem σ !! l = None.
  Proof. by rewrite /to_gen_mem lookup_fmap=> ->. Qed.
  Lemma lookup_to_gen_mem_Some σ σd l :
    σ !! l = Some σd → to_gen_mem σ !! l = Some (to_gen_heap σd).
  Proof. by rewrite /to_gen_mem lookup_fmap=> ->. Qed.

  (** *ASK COLIN: This does not make sense in our case , right? *)
  Lemma lookup_to_gen_mem_None2 σ σd l1 l2 :
    σ !! l1 = Some σd →
    σd !! l2 = None →
    to_gen_mem σ !! l1 = Some (to_gen_heap σd) /\
    to_gen_heap σd !! l2 = None.
  Proof. by intros ?%lookup_to_gen_mem_Some ?%lookup_to_gen_heap_None. Qed.
  Lemma gen_mem_singleton_included σ l1 l2 q v :
    {[l1 := {[ l2 := (q, to_agree v)]} ]} ≼ to_gen_mem σ →
    ∃ σd, σ !! l1 = Some σd ∧ σd !! l2 = Some v.
  Proof.
    rewrite singleton_included_l=> -[[q' av] []].
    rewrite /to_gen_mem lookup_fmap fmap_Some_equiv => -[σd [Hl ->]].
    move=>/Some_included_total. eauto using gen_heap_singleton_included.
  Qed.
  
  Lemma to_gen_mem_insert1 l1 m σ :
    to_gen_mem (<[l1 :=m]> σ) = <[l1:=to_gen_heap m]> (to_gen_mem σ).
  Proof. by rewrite /to_gen_mem fmap_insert. Qed.
  Lemma to_gen_mem_insert2 l1 l2 v (m: gmap L2 V) σ :
    to_gen_mem (<[l1 := <[l2 := v]> m]> σ) =
    <[l1:= (<[l2 := (1%Qp, to_agree (v: leibnizO V))]> (to_gen_heap m))]> (to_gen_mem σ).
  Proof. by rewrite to_gen_mem_insert1 to_gen_heap_insert. Qed.
  Lemma to_gen_mem_delete1 l σ :
    to_gen_mem (delete l σ) = delete l (to_gen_mem σ).
  Proof. by rewrite /to_gen_mem fmap_delete. Qed.
  Lemma to_gen_mem_delete2 (l1: L1) (l2: L2) (m: gmap L2 V) σ :
    to_gen_mem (<[l1 := delete l2 m]> σ) = <[l1 := delete l2 (to_gen_heap m) ]> (to_gen_mem σ).
  Proof. by rewrite to_gen_mem_insert1 to_gen_heap_delete. Qed.
End to_gen_mem.

Lemma gen_mem_init `{gen_memPreG L1 L2 V Σ} σ :
  ⊢ |==> ∃ _ : gen_memG L1 L2 V Σ, gen_mem_ctx σ.
Proof.
  iMod (own_alloc (● to_gen_mem σ)) as (γ) "Hh".
  { rewrite auth_auth_valid. exact: to_gen_mem_valid. }
  iModIntro. by iExists (GenMemG L1 L2 V Σ _ _ _ _ _ γ).
Qed.

Lemma gen_mem_strong_init `{gen_memPreG L1 L2 V Σ} σ :
  ⊢ |==> ∃ (H0 : gen_memG L1 L2 V Σ)
          (Hpf: @gen_mem_inG _ _ _ _ _ _ _ _ H0  = gen_mem_preG_inG), gen_mem_ctx σ ∗
    own (gen_mem_name H0) (◯ (to_gen_mem σ)).
Proof.
  iMod (own_alloc (● to_gen_mem σ ⋅ ◯ to_gen_mem σ)) as (γ) "(?&?)".
  { apply auth_both_valid_discrete; split; auto. exact: to_gen_mem_valid. }
  iModIntro. unshelve (iExists (GenMemG L1 L2 V Σ _ _ _ _ _ γ), _); auto. iFrame.
Qed.

Section gen_mem_lifted.
  Context `{hG : gen_memG L1 L2 V Σ}.
  Context {expr val ectx state} {Λ : CCEctxLanguage expr val ectx state}.
  Context `{irisG (CC_ectx_lang expr) Σ}.
    Definition gen_mem_ctx_v (σ : gmap L1 (gmap L2 V)) : vProp Σ :=
    λ cr3val, gen_mem_ctx σ.

    Definition pmapsto_def_v (l1 : L1)  (l2: L2)  (q: Qp) (v: V) : vProp Σ :=
       λ cr3val, pmapsto_def l1  l2 q v.

  
End gen_mem_lifted.


(* Points to predicates for memory *)

Notation "l1 \~\ l2 ↦ₐ{ q } v" := (pmapsto_def_v l1 l2 q v)
  (at level 20, q at level 50, format "l1 \~\ l2 ↦ₐ{ q } v") : bi_scope.
Notation "l1 \~\ l2 ↦ₐ v" := (pmapsto_def_v l1 l2 1 v) (at level 20) : bi_scope.

Notation "l1 \~\ l2 ↦ₐ{ q } -" := (∃ v, l1 \~\ l2 ↦ₐ{ q } v)%I
  (at level 20, q at level 50, format "l1 \~\ l2  ↦ₐ{ q }  -") : bi_scope.
Notation "l1 \~\ l2  ↦ₐ -" := (l1 \~\ l2  ↦ₐ{0} -)%I (at level 20) : bi_scope.
 
