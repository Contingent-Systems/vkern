
From x64iris Require Import wp_state_interp tactics gen_reg vprop.
From x64iris Require Import CC_ectx_lifting
     CC_ectxi_language CC_ectx_lifting weakestpre.
From x64iris Require Export lang .
From iris.prelude Require Import options.

  
Section wp_ctrlxfer.
 (* Context {expr val ectx state} {Λ : CCEctxLanguage expr val ectx state}.
  Context `{irisG (CC_ectx_lang expr) Σ}.*)
  Context `{heapG Σ}.
  Check VWord64.

  Lemma wp_ctrlxfer K K' E e v Φ `{!IntoVal e v} :
  ▷ WP fill K' e @ E {{ Φ }}
  ⊢ WP fill K (CtrlXfer e (Cont K')) @ E {{ Φ }}.
Proof.
  rewrite -(wp_lift_throw_pure_det_head_step_no_fork' K (CtrlXfer _ _)) /=;
    eauto.
  - intros ?. repeat econstructor; eauto.
  - intros.
    inversion H0.
    repeat econstructor; eauto.

Qed.

End  wp_ctrlxfer.
