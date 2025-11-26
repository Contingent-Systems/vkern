From iris.algebra Require Import auth agree excl csum.
From iris.bi Require Export weakestpre.
From iris.proofmode Require Import base tactics classes.
From iris.base_logic Require Export invariants.
From x64iris Require Import wp_skip wp_seq wp_state_interp notation.

(** *Testing normal Hoare Triples *)
(* Several rules are stated in terms of WP in files [wp_*.v]. In this file, we
   state corresponding rules in terms of Hoare triple to make them easier to
   read.

   Note that these Hoare-triple-style rules are less suited for proof
   automation and slightly less general than the WP rules, because the latter
   allow for a finer control over the later modalities, which are useful to
   perform Löb inductions. *)

Notation "{{ P } } e {{ Φ } }" := (⊢ (□ (P -∗ WP e @ NotStuck; ⊤ {{ fun _ => Φ }}))%I)
  (at level 20, P, e, Φ at level 200,
   format "{{  P  } }  e   {{  Φ  } }") : stdpp_scope.

Context `{!heapG Σ}.

Lemma hoare_skip Ψ : {{ Ψ }} ISkip {{ Ψ }}.
Proof.
  iModIntro.
  iIntros "p".
  now iApply wp_skip.
Qed.

Print iexpr.
Lemma hoare_seq (Φ Χ Ψ : iProp Σ) (i1 i2 : iexpr) :
 {{ Φ }} i1 {{ Χ }} ->
 {{ Χ }} i2 {{ Ψ }} ->
 {{ Φ }} i1;; i2 {{ Ψ }}.
Proof.
  intros H1 H2;  iModIntro; iIntros "p".
  iApply wp_seq.
  iDestruct (H1 with "p") as "H1".
  iApply (wp_mono with "H1").
  iIntros ([]) "χ".
  iDestruct (H2 with "χ") as "H2".
  now iNext.
Qed.

(** *Testing normal Hoare Triples Ends *)

(** *Testing CPS style Triples ? *)
(* The remaining rules
    {{{ Φ }}} i {{{ RET tt; Ψ }}}
  with no hypothesis. This which is a notation for the CPS-style WP rule
    □(∀Φ, P -∗ ▷(Q -∗ Φ) -∗ wp i Φ)
  which is easier to automate inside Iris.

  We do not show the Hoare triple version for each of them, we only show the
  trivial implication from a Texan triples to a normal Hoare triple:
*)

Lemma texan_hoare (Φ Ψ : iProp Σ) (i : iexpr) : {{{ Φ }}} i {{{ RET tt; Ψ }}} -> {{ Φ }} i {{ Ψ }}.
Proof.
  intros H; iModIntro; iIntros "p".
  iApply (H with "p"). auto.
Qed.

