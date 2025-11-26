From x64iris Require Export lang.

(*Bind Scope val_scope with val.
Bind Scope expr_scope with expr.
*)
(* ------------------------------------------------------------------------ *)

(* Notations for values. *)

(* These notations can produce ASTs of type [val] and [expr], and are active
   in the scopes [%V] and [%E]. *)

(* [()] denotes the unit value. *)

Notation "()" :=
  (UnitV)
: val_scope.

(* [#l] denotes the memory location [l], viewed as a value. *)

(*Notation "# l" :=
  (VLoc l%Z%V%stdpp)
  (at level 8, format "# l")
: val_scope.
*)
(* [e1 == e2] is location equality. *)

(* TODO: are [%V], [%E], [: expr_scope] useful and correct, since
[val] is not [value] and [expr] is not [instr]? *)


(* [λ: xs, i] denotes the function whose formal parameters are [xs]
   and whose body is [i]. The formal parameters must be expressed as a
   tuple, delimited with double square brackets. *)
(* This allows using tuple notation to construct a list of the formal
   parameters. *)

Notation "[[]]" :=
  (nil)
: binder_scope.

(* ------------------------------------------------------------------------ *)

(* Sequencing. *)

Notation "'skip'" :=
  (ISkip)
  (at level 10)
: expr_scope.

(* ------------------------------------------------------------------------ *)


(* This allows using tuple notation to construct a list of the actual
   parameters. *)

Notation "[[]]" :=
  (nil)
: val_scope.

(* ------------------------------------------------------------------------ *)

Notation "i1 ;; i2" :=
  (Seq i1 i2)
  (at level 100, i2 at level 200,
   format "'[' '[hv' '[' i1 ']' ;;  ']' '/' i2 ']'")
: expr_scope.
