From x64iris Require Export prelude.

Definition loc := positive.

Global Instance loc_dec_eq : EqDecision loc := _.

Inductive binop := Add | Sub | Eq | Le | Lt.

Global Instance binop_dec_eq : EqDecision binop.
Proof. solve_decision. Defined.
