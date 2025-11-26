From x64iris Require Import lang tactics rules_base.

(* ------------------------------------------------------------------------ *)
(* [Atomic StronglyAtomic i] means that [i] can reduce (in one step) only to
   a "value", that is, only to [skip].

   [Atomic WeaklyAtomic e] means that [e] can reduce (in one step) only to
   an irreducible configuration. *)
Section atomic.

  Local Ltac solve_atomic :=
    apply strongly_atomic_atomic, ectx_language_atomic; [
      repeat intro; inv_x64_head_step; inv_mem_head_step; inv_head_step; naive_solver
    | eapply ectxi_language_sub_redexes_are_values; intros [] **; naive_solver
      ].
(*
  Definition is_atomic (e : iexpr) : Prop :=
    match e with
    | ISkip => True
    | _ => False
    end.


  Global Instance is_atomic_correct a (e : iexpr) : Atomic a e.
  Proof.
     apply strongly_atomic_atomic, ectx_language_atomic.
    - destruct e.
      + rewrite /Atomic; intros ????? Hstep.
          inversion Hstep.
        
(*        +  match goal with HH : step _ _ |- _ => inversion HH end; eauto.
        destruct (instr_atomic i σ) as [σstepped [Hst | [Hst | Hst]]];
          simplify_eq; rewrite Hst; simpl; eauto.*)
      +  destruct instr_atomic. admit.
      + admit.
        
    -apply  ectxi_language_sub_redexes_are_values; intros [] **. 
     intros K e' -> Hval%eq_None_not_Some.
      induction K using rev_ind; first done.
    destruct Hval. apply (fill_val K e'); simpl in *.
    destruct x. naive_solver.
  Admitted.

  Ltac solve_atomic_1 :=
  apply is_atomic_correct; simpl; repeat split;
    rewrite ?to_of_val; eapply mk_is_Some; fast_done.


  Global Instance singleton_atomic a i: Atomic a (ISingleton i).
  Proof.
    (**)
    solve_atomic.
  Admitted.
*)
End atomic.

(* ------------------------------------------------------------------------ *)

(* [PureExec φ n i1 i2] means that if φ (a pure Coq proposition) holds then
   [i1] reduces to [i2] in [n] pure steps. A pure step must not consult or
   affect the machine state and must be deterministic. *)

(* Because almost every instruction in our calculus reads or writes a stack
   cell, we have very few pure steps; in fact, we have no pure steps at all,
   except the reduction of [skip; i] to [i]. Even worse, because every
   reduction involves a GC step, we have no pure steps at all: every step
   can affect the machine state and is potentially nondeterministic. *)

(* So, the following tactics are now unused. *)

(* The reduction of [skip; i] to [i] is studied in the file [wp_skip.v]. *)

Section pure_exec.

  (* [solve_exec_safe] solves a goal of the form [head_reducible_no_obs]. *)

  Local Ltac solve_exec_safe :=
    intros; subst; do 3 eexists;
    eapply head_step; [
      | econstructor; eauto ].

  (* [solve_exec_puredet] solves a goal of the form [head_step ... → _]. *)

  Local Ltac solve_exec_puredet :=
    simpl; intros; inv_x64_head_step; inv_head_step; try done.

  Local Ltac solve_pure_exec :=
    subst; intros ?; apply nsteps_once, pure_head_step_pure_step;
      constructor; [ solve_exec_safe | solve_exec_puredet ].

End pure_exec.

(* ------------------------------------------------------------------------ *)

(* The LanguageCtx instances are useful in applications of [wp_bind]. *)

(*
Global Instance LanguageCtx_ISeq i2 : LanguageCtx (λ i1, ISeq i1 i2).
Proof.
  change (λ i1, ISeq i1 i2) with (ectxi_language.fill_item (KSeq i2)).
  apply ectxi_language.ectxi_lang_ctx_item.
Qed.
Global Instance into_val_val : IntoVal ISkip tt.
Proof. done. Qed.
*)
