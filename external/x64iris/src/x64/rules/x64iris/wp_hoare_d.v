(*
---------------------------------------------------------------------------------
| Title: wpd_hoare_d.v                                                           |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |                                                                       
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| Desc: This file the definition of hoare double definition                      |
| in Section 4.4                                                                 |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
|                                                                                |
-------------------------------------------------------------------------------
 *)
From x64iris Require Import wp_state_interp tactics gen_reg vprop.
From x64iris Require Import CC_ectx_lifting
     CC_ectxi_language CC_ectx_lifting weakestpre.
From x64iris Require Export lang .
From iris.prelude Require Import options.

  
Section wp_hoare_d.
 (* Context {expr val ectx state} {Λ : CCEctxLanguage expr val ectx state}.
  Context `{irisG (CC_ectx_lang expr) Σ}.*)
  Context `{heapG Σ}.

Definition wpd_def (e:expr)  E1 (Φ:word 64 -> iProp Σ) (cr3val:word 64) : iProp Σ :=
    ⌜ True ⌝ -∗
    (∀ K,  
           (
               (((  (((cr cr3) ↦ᵣ (num cr3val)) cr3val) ∗ (Φ  cr3val)   ))%I(* -∗
                              WP fill K (of_val (VWord64 cr3val) ) @ E1 {{_, ⌜ True ⌝ }}%I *) )
           )
           -∗ WP fill K e%E @  E1 {{_, ⌜ True ⌝ }}
     )%I.

  (*
  Definition wpd_def_ind e s E1 Φ cr3val : iProp Σ :=
      (⌜ True ⌝ -∗ (((cr cr3) ↦ᵣ (num cr3val)) cr3val) -∗ (Φ cr3val)-∗ WP e%E @ s ; E1 {{_, ⌜ True ⌝ }})%I.

  Definition  wpd_def_split (e e1 e2: expr)  (s : stuckness)  (E1 : coPset) (Φ Ψ : WordImpl.word 64 → iPropI Σ) (cr3val : WordImpl.word 64):=
(( (  ((((cr cr3) ↦ᵣ (num cr3val)) cr3val) ∗  Φ cr3val)  -∗ WP e1 @ s; E1 {{ _, True }}) ∗ (True -∗  (((cr cr3) ↦ᵣ (num cr3val)) cr3val ∗ Φ cr3val) -∗ WP e @ s; E1 {{ _, True }}))    ∨
 (  (  ((((cr cr3) ↦ᵣ (num cr3val)) cr3val) ∗ Ψ cr3val) -∗  WP e2 @ s; E1 {{ _, True }}) ∗  (True -∗ ((((cr cr3) ↦ᵣ (num cr3val)) cr3val) ∗ Ψ cr3val) -∗ WP e @ s; E1 {{ _, True }}) ))%I.

  *)
  Notation "'WPD' e c s ; E1 {{ Φ } }" :=
    (wpd_def e s E1 Φ c)
      (at level 20, e, Φ at level 200) : bi_scope.
End wp_hoare_d.
