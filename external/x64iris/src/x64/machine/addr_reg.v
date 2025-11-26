(*
---------------------------------------------------------------------------------
| Title: addr_reg.v                                                              |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |                                                                       
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| Desc: This file includes Eq Count. etc. predicates for                         |
| register, word Sz, operation types etc.                                        |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
|                                                                                |
-------------------------------------------------------------------------------
 *)
From iris.program_logic Require Import language ectx_language ectxi_language weakestpre.
From stdpp Require Import gmap fin_maps list.
From iris.base_logic Require Export own.
From iris.algebra Require Export dfrac.
From iris.base_logic.lib Require Export invariants.
From iris.base_logic.lib Require Export gen_heap.
From iris.algebra Require Export dfrac auth.
From iris Require Export proofmode.
From stdpp Require Export decidable finite namespaces countable.
From iris Require Import proofmode.tactics.
From iris.algebra Require Import csum excl auth lib.gmap_view cmra.
From AMD64 Require Export Instructions.
From AMD64 Require Export VirtMem.
From AMD64 Require Export PhysMem.
From AMD64 Require Export Word.

Require Import Arith Div2 NArith Bool ZArith.
Require Import Lia.
Require Import ListSet.
Print regval.

Print regset.

Definition iregR : cmra := csumR unitR unitR.
Definition to_iregR (x : ireg) : iregR :=
  match x with
  | rax => Cinl (())
  | _  => Cinr (())
  end.
Definition sregR : cmra := csumR unitR unitR.
Definition to_sregR (x : sreg) : sregR :=
  match x with
  | cs => Cinl (())
  | _  => Cinr (())
  end.
Definition cregR : cmra := csumR unitR unitR.
Definition to_cregR (x : creg) : cregR :=
  match x with
  | cr0 => Cinl (())
  | _  => Cinr (())
  end.
Definition fregR : cmra := unitR.
Definition flagsR : cmra := csumR unitR unitR.
Definition to_flagsR (x : flags) : flagsR :=
  match x with
  | CF => Cinl (())
  | _  => Cinr (())
  end.
Definition dregR : cmra := csumR unitR unitR.
Definition to_dregR (x : dreg) : dregR :=
  match x with
  | gdtr => Cinl (())
  | _  => Cinr (())
  end.
Inductive greg_equiv : Equiv greg :=
  | gregir D1 D2 : D1 = D2 → ir D1 ≡ ir D2
  | gregsr D1 D2 : D1 = D2 → sr D1 ≡ sr D2
  | gregcr D1 D2 : D1 = D2 → cr D1 ≡ cr D2
  | gregfl D1 D2 : D1 = D2 → fl D1 ≡ fl D2
  | gregdr D1 D2 : D1 = D2 → dr D1 ≡ dr D2.

Existing Instance greg_equiv.
Lemma greg_eq_sym (r1 r2 : greg) : r1 ≠ r2 → r2 ≠ r1. Proof. auto. Qed.


Instance greg_equiv_Equivalence : @Equivalence greg equiv.
Proof.
  split.
  - move => [| | | | ]; by constructor.
  - move => [? | | | | ]; inversion 1; subst; by constructor.
  - move => [? | | | | ]; inversion 1; inversion 1; subst; by constructor.
Qed. 

   
Canonical Structure gregC : ofe := discreteO greg.

Instance greg_dist : Dist greg := fun n x y  =>  x  ≡  y.
Definition greg_ofe_mixin : OfeMixin gregC.
  split.
  - intros. split.
    + intros. apply H.
    + intros. apply H. exact 0%nat.
    
      
  - intros. constructor.  firstorder. firstorder; inversion 1; subst;
    intros; exact. 
    intros. inversion 1; inversion 1; subst; by constructor.

  -
    intros. apply H.
Qed.


Canonical Structure greg0 := Ofe greg greg_ofe_mixin.
Compute (Valid greg).
Instance greg_pcore : PCore greg := fun _ => None.
Instance greg_valid : Valid greg := fun x => forall v v', v x  -> v' x -> (v = v').
Instance greg_validN : ValidN greg := fun n x => forall v v', v x -> v' x -> (v = v').

Print PhysMem.

Local Ltac count t_rec :=
  let rec go num f :=
      (let t := type of f in
       let t := eval cbv beta in t in
           lazymatch t with
           | nat -> _ => go constr:(S num) constr:(f num)
           | _ => f
           end) in
  go constr:(0%nat) constr:(t_rec (fun _ => nat)).

Local Ltac match_n num :=
  lazymatch num with
  | 0%nat => uconstr:(fun (n:nat) => _)
  | _ => let num' := (eval cbv in (Nat.pred num)) in
        let match_n' := match_n num' in
        uconstr:(fun (n:nat) => match n with
                       | O => _
                       | S n' => match_n' n'
                       end)
  end.

Ltac solve_countable rec num :=
  let inj := count rec in
  let dec := match_n num in
  unshelve (refine (inj_countable' inj dec _); intros []; reflexivity);
  constructor.

Global Existing Instance WordImpl.word_eqdecision.
Global Existing Instance WordImpl.word_countable.

Instance segsel_eq_dec : EqDecision segsel.
Proof.  solve_decision. Defined.
Instance segsel_countable : Countable segsel.
Proof.
rewrite /segsel. apply WordImpl.word_countable.
Defined.

Definition set_flags := set flags.
Instance set_flags_eq_dec : EqDecision set_flags.
Proof. solve_decision. Qed.
Print list_countable.
Global Program Instance list_countable_flags `{Countable flags} : Countable (list flags) :=
  {| encode xs := positives_flatten (encode <$> xs);
     decode p := positives ← positives_unflatten p;
                 mapM decode positives; |}.
Next Obligation.
  intros EqA CA xs.
  simpl.
  rewrite positives_unflatten_flatten.
  simpl.
  apply (mapM_fmap_Some _ _ _ decode_encode).
Qed.

Instance set_flags_countable : Countable (set flags).  
Proof. apply list_countable_flags. Qed.

Instance regval_eq_dec : EqDecision regval.
Proof.   solve_decision. Defined.

Instance regval_countable : Countable regval.
Proof.
  refine (inj_countable' (λ e, match e with

      | num w64 => inl w64
      | sel slg => inr (inl slg)
      | flg sflgs => inr ( inr (inl sflgs))
      | des w80 => inr (inr (inr  w80))
      end)
   (λ e, match e with
                 | inl w64 => num w64
                 | inr (inl slg) => sel slg
                 | inr ( inr (inl sflgs)) => flg sflgs
                 | inr (inr (inr  w80)) => des w80
                 end) _); by intros [].
Qed.

(* The list module does a pretty good first-order axiomatization of list membership, so firstorder solves most of these after some plumbing. *)
Instance regset_equiv : Equiv regset := fun x y => x = y. (*forall a, In a x <-> In a y.*)
(* I don't think we need the register set to be higher-order *)
Instance regset_dist : Dist regset := fun n x y => x ≡ y.
Definition regset_ofe_mixin : OfeMixin regset.
  split.
  - intros. split.
    + intros. apply H.
    + intros. apply H. exact 0%nat.
    
      
  - intros. constructor; try firstorder. intro; intros. unfold dist in *. unfold regset_dist in *. etransitivity; eauto. 
  - intros. apply H.
Defined.
Canonical Structure regset0 := Ofe regset regset_ofe_mixin.

Instance regset_equiv_equiv : Equivalence regset_equiv.
constructor; try firstorder.
- intros x y. unfold regset_equiv. auto.
- intros x y z. unfold regset_equiv. intros. subst. done.
Qed.

Instance regset_pcore : PCore regset := fun _ => Some ∅ .
Print EqDecision.
Check merge.
Print regset.
Definition regset_merge (x y : option regval) : option regval :=
  match (x, y) with
  | (Some x', Some y') => if (decide (x' = y')) then Some x' else None
  | (_, None) => x
  | (None, _) => y
  end.

Lemma regset_merge_none x : regset_merge x None = x.
Proof.
  unfold regset_merge.
  destruct x; reflexivity.
Qed.
Lemma regset_merge_none' x : regset_merge None x = x.
Proof.
  unfold regset_merge.
  destruct x; reflexivity.
Qed.

Instance PhysMemWordImpl_MemFail_eq_dec : EqDecision PhysMemWordImpl.MemFail. 
Proof.   solve_decision. Defined.

Print PhysMemWordImpl.MemFail.

Instance PhysMemWordImpl_MemFail_countable : Countable PhysMemWordImpl.MemFail. 
Proof.
  set encode := λ e, match e with
     | PhysMemWordImpl.NWrite => 1
     | PhysMemWordImpl.NRead => 2
     | PhysMemWordImpl.NExec => 3
     | PhysMemWordImpl.NPresent => 4
                     end%positive.
    set decode := λ p, match p with
     | 1 => Some PhysMemWordImpl.NWrite
     | 2 => Some PhysMemWordImpl.NRead
     | 3 => Some PhysMemWordImpl.NExec
     | 4 => Some PhysMemWordImpl.NPresent
     | _ => None
  end%positive.
  eapply (Build_Countable _ _ encode decode).
  intro p. destruct p; reflexivity.
Defined.

Instance fault_eq_dec : EqDecision fault.
Proof.   solve_decision. Defined.

Print VirtMemImpl.address.
Check {w : WordImpl.word 64 | PhysMemWordImpl.aligned w}.
Print PhysMemWordImpl.aligned.
Axiom setToW :  Countable (WordImpl.word 64) -> Countable VirtMemImpl.address . 

Global Instance VirtMemImpl_address : EqDecision VirtMemImpl.address.
Proof. solve_decision. Defined.
Global Instance VirtMemImpl_countable : Countable VirtMemImpl.address.
Proof.
  apply setToW.
  apply WordImpl.word_countable.
Qed.

Print fault.
Global Instance fault_countable :  Countable fault.
Proof.
  set (enc := λ e, match e with
                       
  | DE => GenNode 0 []
  | DB  => GenNode 1 []
  | NMI => GenNode 2 []
  | BP => GenNode 3 []
  | OFException => GenNode 4 []
  | BR => GenNode 5 []
  | UD => GenNode 6 []
  | NM => GenNode 8 []
  | DFault => GenNode 9 []
  | CSO => GenNode 10 []
  | TS => GenNode 11 []
  | NP => GenNode 12 []
  | SS => GenNode 13 []
  | GP => GenNode 14 []
  | PFault va => GenNode 15 [GenLeaf (inl va)]
  | MF => GenNode 16 []
  | ACException => GenNode 17 []
  | MC => GenNode 18 []
  | XM => GenNode 19 []
  | VE => GenNode 20 []
  | PhysMemFault pmemfail => GenNode 21 [GenLeaf (inr (inl pmemfail))] 
  | MissingInstruction w64 => GenNode 22 [GenLeaf (inr (inr w64)) ]
  | OutOfFuel => GenNode 23 []                                                       
  end).
  set (dec := λ e, match e with 
  | GenNode 0 [] => DE
  | GenNode 1 [] => DB
  | GenNode 2 [] => NMI
  | GenNode 3 [] => BP
  | GenNode 4 [] => OFException 
  | GenNode 5 [] => BR 
  | GenNode 6 [] => UD
  | GenNode 8 [] => NM
  | GenNode 9 [] => DFault
  | GenNode 10 [] => CSO
  | GenNode 11 [] => TS
  | GenNode 12 [] => NP
  | GenNode 13 [] => SS
  | GenNode 14 [] => GP
  | GenNode 15 [GenLeaf (inl va)] =>PFault va
  | GenNode 16 [] => MF
  | GenNode 17 [] => ACException
  | GenNode 18 [] => MC 
  | GenNode 19 [] => XM
  | GenNode 20 [] => VE
  | GenNode 21 [GenLeaf (inr (inl pmemfail))]  => PhysMemFault pmemfail
  | GenNode 22 [GenLeaf (inr (inr w64)) ] => MissingInstruction w64
  | _    => OutOfFuel
  end).
  refine (inj_countable' enc dec _).
  intros i. destruct i; simpl; done.
Defined.

Global Instance addressing_mode_eq_dec : EqDecision addressing_mode.
Proof .

  solve_decision.
Defined.

Print addressing_mode.
Print addressing_mode.
Check addressing_mode.

Definition ireg_w32_sum := (ireg + WordImpl.word 32)%type.
Global Instance sum_w32_ireg_eq_dec : EqDecision ireg_w32_sum.
Proof.
  solve_decision.
Defined.

Print privilege_level.
Global Instance privilege_eq_dec : EqDecision privilege_level.
Proof.
  solve_decision.
  Qed.
Global Instance tssdesc_eq_dec : EqDecision tssdesc.
Proof.
  solve_decision.
Qed.

Global Instance cpu_int_eq_dec : EqDecision cpu_int.
Proof. solve_decision. Qed.

Instance instrarg_eq_dec : EqDecision instrarg.
Proof. solve_decision. Qed.

Instance arith_ops_eq_dec : EqDecision arith_ops.
Proof.
  solve_decision.
Qed.

Instance shift_ops_eq_dec : EqDecision shift_ops.
Proof. solve_decision. Qed.

Instance mov_ops_eq_dec : EqDecision mov_ops.
Proof. solve_decision. Qed.

Instance movctl_ops_eq_dec : EqDecision movctl_ops.
Proof. solve_decision. Qed.

