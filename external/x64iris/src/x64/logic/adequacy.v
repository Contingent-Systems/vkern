(*
---------------------------------------------------------------------------------
| Title: adequacy.v                                                              |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |                                                                       
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| Desc: Soundness Theorem                                                        |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
|                                                                                |
-------------------------------------------------------------------------------
 *)
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From x64iris Require Import wp_state_interp.



(* ------------------------------------------------------------------------ *)

Class heapPreG Σ := HeapPreG {
  heapPreG_inv  :> invGpreS Σ;
  heapPreG_heap :> Initialization.x64hPreG Σ;
}.

(* This is our closed-world Σ. *)

Local Definition heapΣ : gFunctors :=
  #[invΣ; Initialization.x64hΣ ].

(* These instance declarations are (implicitly) used in the proof of the
   adequacy lemma that follows. *)

Local Instance subG_heapPreG {Σ} :
  subG heapΣ Σ -> heapPreG Σ.
Proof. solve_inG. Qed.

Local Instance heapPreG_heapΣ : heapPreG heapΣ.
Proof. eauto with typeclass_instances. Qed.

(* ------------------------------------------------------------------------ *)

(* A first adequacy lemma. If (under an arbitrary Σ and an arbitrary
   instance of [heapG Σ]) one can prove [WP i Q], then (starting from an
   initial machine state [σ] of the form the instruction [i]
   is adequate with respect to [Q]. This means that 1- if [i/σ] terminates
   then the final state satisfies [Q]; and 2- [i/σ] cannot become stuck, or
   spawn a thread that becomes stuck. *)
Lemma preliminary_adequacy_open Σ `{!heapPreG Σ} s i mcpu (Q : Prop) :
  let σ := init mcpu in
  (∀ (heapG0:heapG Σ),⊢ True -∗ WP i @ s; ⊤ {{ _, ⌜Q⌝ }}) ->
  adequate s i σ (λ (_: unit) _, Q).
Proof.
  intros ? Hwp.
  (* Apply Iris's generic adequacy theorem. *)
  eapply (wp_adequacy _ _). iIntros (Hinv κs) "".
  (* Initialize the heap. *)
  iMod (Initialization.x64h_init) as (?) "Hph".
  iModIntro.
  (* Yes, it looks as though the state interpretation predicate defined in
     wp.v is duplicated here. However, removing the duplication is
     difficult;I have tried and failed. *)
  iExists (fun σ κs =>
    (x64h_interp σ.(mem) σ.(reg)
          )%I), (λ _, True%I).
  
  iSplitL "Hph".
  { (* The physical and conceptual states initially coincide. *)
    iFrame "Hph".
  }

   iApply (Hwp (HeapG   _ _ _)).
done.    
Qed.

(* Same as above, without the hypothesis [heapPreG Σ]. *)

Local Lemma preliminary_adequacy_closed s i mcpu Q :
  let σ := init mcpu in
  (∀ `{!heapG Σ}, ⊢ True -∗ WP i @ s; ⊤ {{ _, ⌜Q⌝ }}) ->
  adequate s i σ (λ (_: unit) _, Q).
Proof.
  intros.
  eapply preliminary_adequacy_open; eauto with typeclass_instances.
Qed.

Theorem adequacy i maxsize :
  (∀ `{!heapG Σ}, ⊢ True -∗ WP i {{ _, True }}) ->
  forall threads σ,
  rtc erased_step ([i], init maxsize) (threads, σ) ->
  forall thread,
  thread ∈ threads ->
  not_stuck thread σ.
Proof.
  intros.
  (* [s] is instantiated with [NotStuck]. *)
  eapply adequate_not_stuck; eauto.
  eapply preliminary_adequacy_closed with (Q := True).
  assumption.
Qed.

