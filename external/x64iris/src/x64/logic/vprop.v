From iris.algebra Require Export dfrac.
From iris.base_logic.lib Require Export invariants.
From iris.program_logic Require Export weakestpre.
From iris.program_logic Require Export ectx_lifting.
From iris.proofmode Require Export tactics.
From x64iris Require Import addr_reg iris_extra machine_base pointwise.

From x64iris Require Import CC_ectx_lifting
     CC_ectxi_language CC_ectx_lifting weakestpre.
From iris.prelude Require Import options.

  
Section vprop.
  Context {expr val ectx state} {Λ : CCEctxLanguage expr val ectx state}.
  Context `{irisG (CC_ectx_lang expr) Σ}.
  
Definition vProp  Σ : bi := word 64 -b> iPropI  Σ.

End vprop.
