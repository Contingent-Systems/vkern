From iris.algebra Require Import excl_auth .
From stdpp Require Import  list.
From x64iris Require Import  notation x64semantics wp_state_interp gen_reg  reg_rules machine_defs lang.
From AMD64 Require Import Word Instructions.
Require Import Coq.Program.Equality.

(** This file <i>used to</i> contain a bunch of axioms used to work around conversions between Coq's FMap or association list libraries,
    which were originally used for the interpreter semantics, and stdpp's gmaps, which are used extensively throughout Iris.

    We have now switched the semantics to use stdpp gmaps throughout, which makes most of the axioms trivially provable.

    There are 4 axioms left in this file; the others have been proven. Those last 4 are not provable, but also aren't necessary to prove;
    they are used for page table traversals, but we now have axiom-free proofs of those traversals in x86iris.x64.rules.ops.util, which
    we are gradually using to replace other traversal proofs. Once all proofs are updated these last 4 (in the LegacyMemory section)
    can be removed.
*)

Section NewHelpers.
  Lemma drop_past_lower_swap : forall (w:word 64) wn pf pf' pf'', WordImpl.shift_dropn (WordImpl.concat (WordImpl.shift_dropn w 3 pf) wn) 12 pf' = WordImpl.shift_dropn w 12 pf''.
  Proof.
    (* basically bit-blasting *)
    intros.
    unfold WordImpl.shift_dropn.
    unfold WordImpl.concat.
    (* "bit blasting" *)
    repeat (dependent destruction w).
    repeat (dependent destruction wn).
    reflexivity.
  Qed.

End NewHelpers.


Section Solved.
  Lemma pmemTomem : forall σ1 , (PhysMemTomem (memToPhysMem (mem σ1))) = (mem σ1).
  Proof.
    reflexivity.
  Qed.
  
  Lemma reg_lookup_eq  : forall σ1 rsrc maddr, σ1 !! rsrc = Some (num maddr) -> maddr = (regset_get_num (regToregset σ1) (rsrc)).
  Proof.
    intros.
    unfold regToregset. unfold regset_get_num. unfold regset_get.
    rewrite H.  reflexivity.
  Qed.

    Lemma reg_lookup_eq_ext  : forall (σ1:Reg) (rsrc:greg) raddr (maddr:regval) rv,  raddr ≠ rsrc -> σ1 !! rsrc = Some maddr -> (<[raddr:=rv]> σ1) !! rsrc = Some  maddr.
  Proof.
    intros.
    unfold regToregset. rewrite lookup_insert_Some.   right.  done.
  Qed.

  
  Lemma regset_includes_general : forall σ1 mv r , (<[r:=num mv]> σ1) = maptoreg (regset_replace (regToregset σ1)  r (num mv)).
  Proof.
    intros.
    reflexivity.
  Qed.

  Lemma regset_includes_general_reg : forall σ1 mv r , (<[(ir r):=num mv]> σ1) = maptoreg (regset_replace (regToregset σ1)  (ir r) (num mv)).
  Proof.
    intros.
    reflexivity.
  Qed.
  
  Lemma reg_includes_with_ir_nested: forall σreg  r1 r2 rv1 rv2, 
      (<[r2:=num (WordImpl.wplus (regset_get_num (regToregset (<[r1:=num rv1]> σreg)) (r2))  rv2)]>  (<[r1:=num rv1]> σreg)) =
        maptoreg (regset_replace  (regset_replace (regToregset σreg) (r1) (num rv1)) (r2)
                                  (num  (WordImpl.wplus (regset_get_num (regset_replace (regToregset σreg) (r1) (num rv1)) (r2)) rv2))).
  Proof.
    intros. reflexivity.
  Qed.

  Lemma regset_includes_2_n : forall σreg r1 r2 v1 v2 n ,
      <[ir r2:=num v2]> σreg !! ir r1 = Some (num v1) -> (<[ir r1:=num (WordImpl.wplus v1 (WordImpl.from_nat 64 n))]> (<[ir r2:=num v2]> σreg))  = 
                                                           (maptoreg (regset_replace (regset_replace (regToregset σreg) (ir r2) (num v2)) (ir r1)
                                                                                     (num (WordImpl.wplus (regset_get_num (regset_replace (regToregset σreg) (ir r2) (num v2)) (ir r1)) (WordImpl.from_nat 64 n))))).
  Proof.
    intros. unfold maptoreg. unfold regset_replace.
    unfold regToregset.
    unfold regset_get_num. unfold regset_get.
    rewrite H.
    reflexivity.
  Qed.

  Lemma regset_regmap_eq : forall σreg  flg1 flg2 flg3 flg4, 
      (regset_replace (regset_replace (regset_replace (regset_replace (regToregset σreg) (fl rflags) (flg  flg1)) (fl rflags) (flg  flg2)) (fl rflags)  (flg flg3)) (fl rflags) (flg  flg4)) =
        regToregset (<[fl rflags:=flg flg4]>  (<[fl rflags:=flg flg3]> (<[fl rflags:=flg flg2]> (<[fl rflags:=flg flg1]> σreg)))).
  Proof.
    intros.
    reflexivity.
  Qed.

  Lemma map_nested_eq : forall (r:greg) (v3 v2 v1 v0 :regval)  (σ:Reg),  (<[r := v3 ]>σ )  =  (<[r := v3 ]> (<[r := v2 ]>  (<[r := v1 ]> (<[r := v0]> σ)))).
  Proof.
    intros. 
    repeat rewrite insert_insert.
    reflexivity.
  Qed.
  
  (* TODO: many of the arithmetic files have a *different* version of regset_fold in them! *)
  Lemma regset_fold : forall σreg r w , regToregset (<[(ir r) := (num w)]>σreg) =  (regset_replace (regToregset σreg) (ir r) (num w)).
  Proof.
    intros. reflexivity.
  Qed.

    Lemma regset_fold_g : forall σreg r w , regToregset (<[r :=  w]>σreg) =  (regset_replace (regToregset σreg) r w).
  Proof.
    intros. reflexivity.
  Qed.
  (*
  Lemma regset_fold_ :  forall σreg fv r w ,

      (regset_replace (regToregset σ(<[ir r:=num w]> σreg))) (fl rflags) (regset_get (regToregset (<[ir r:=num w]> (<[(fl rflags):=fv]> σreg))) (fl rflags))) = (regToregset  (<[ir r:=num w]> (<[(fl rflags):=fv]> σreg))).
  Proof.
    intros.
    unfold regset_get.
    rewrite H.
    rewrite <- (regset_fold_g σreg (fl rflags) (regset_get (regToregset (<[ir r:=num w]> (<[(fl rflags):=fv]> σreg))) (fl rflags))).
    unfold regset_get.
    rewrite H.
    
  Admitted.*)
  

End Solved.

(** *TODO - ISO:  We don't need this -- a lemma put in chaos -- machine lemmas have a proper version of flaglist lookup *)
Section StatusTBD.
  (* It looks like every use of this lemma comes from a case where definitionally σ1 ≡ regs.
     Let's add an equality constraint and try updating uses. 
     Long term the right solution is to just drop regs entirely if these are always definitionally
     equal, but this seems easier to undo while experimenting.
   *)
  Lemma reg_lookup_flaglist_imp :
    forall (σ1:Reg)  regs flist,
      σ1 = regs -> (* put here so we can play the macro trick below *)
      ( σ1 !! (fl rflags)  = Some ( flg flist))   ->
      (flg flist = regset_get regs (fl rflags)) .
  Proof.
    intros.
    subst.
    unfold regset_get. rewrite H0. reflexivity.
  Qed.
End StatusTBD.
 Definition maddr' a:= (WordImpl.wminus a w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))).

(** *Ask help from Colin for these some addition substraction addition on word most of them same*)
 
Definition wring64 := wring 64.

Lemma plus_abs0_eq : forall ip  , (WordImpl.wplus ip (sign_extend_to (natToWord 8 0) 64 le_8_64 le_1_8)) =  ip.
Proof.
  intros.
  repeat dependent destruction ip.
  assert (H : (sign_extend_to (natToWord 8 0) 64 le_8_64 le_1_8) = wzero 64) by reflexivity.
  rewrite H.
  Search wzero.
  Locate wring.
  Print wring.
  simpl. unfold WordImpl.wplus.
  rewrite Radd_comm; try apply wring.
Qed.
  
Lemma plus_0_eq_32 : forall ip off , (WordImpl.wplus (WordImpl.wplus ip (sign_extend_to off 64 le_32_64 le_1_32))
                                     (sign_extend_to (natToWord 8 0) 64 le_8_64 le_1_8)) = (WordImpl.wplus ip (sign_extend_to off 64 le_32_64 le_1_32)).
Proof.
  intros.
  unfold WordImpl.wplus.
  simpl.
  rewrite Radd_comm; try apply wring.
Qed.
Print wring.
Print ring_theory.

Lemma cancellation64 : forall (w : word 64), (^~ w) ^+ w = wzero 64.
Proof.
  intros.
  rewrite (@Radd_comm _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
  rewrite (@Ropp_def _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
  reflexivity.
Qed.  
Lemma cancellation64' : forall (x y : word 64), x ^+ (^~ y) ^+ y = x.
Proof.
  intros.
  rewrite <- (@Radd_assoc _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
  rewrite cancellation64.
  rewrite (@Radd_comm _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
  rewrite (@Radd_0_l _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
  reflexivity.
Qed.
Lemma plus_minus_addr : forall maddr, (WordImpl.wplus (WordImpl.wminus maddr w8_64) w8_64) = maddr.
Proof.
  intros.
  apply cancellation64'.
Qed.  
Lemma lower_conc32 : WordImpl.concat (WordImpl.zero 32) (natToWord 32 32) = natToWord 64 32.
Proof.
  reflexivity.
Qed.
Lemma lower_conc64 : WordImpl.concat (WordImpl.zero 32) (natToWord 32 64) = natToWord 64 64.
Proof.
  reflexivity.
Qed.


Lemma dummy_8 : forall maddr,
    WordImpl.wminus maddr w8_64 =  (maddr ^- w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)) ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)).
Proof.
  intros.
  rewrite cancellation64'. reflexivity.
Qed.
Lemma dummy_eq : forall maddr,
    maddr = (maddr ^- w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)) ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 32) ^+ w8_64) .
Proof.
  intros.
  rewrite cancellation64'.
  rewrite cancellation64'.
  reflexivity.
Qed.
  
Lemma dummy_eq_1 : forall maddr, maddr = (WordImpl.wminus maddr w8_64 ^+ w8_64).
Proof.
  intros.
  rewrite cancellation64'.
  reflexivity.
Qed.

  
Lemma fold_n2w32 : (WordImpl.concat (WordImpl.zero 32) WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~0~0~0~0~0) = WordImpl.concat (WordImpl.zero 32) (natToWord 32 32).
Proof. reflexivity. Qed.

Lemma dummy_minus_2 : forall maddr ,
    (WordImpl.wminus (maddr ^- w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~0~0~0~0~0)) w8_64 ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)
                  ^+ w8_64)  = (WordImpl.wminus maddr w8_64).
Proof.
  intros.
  rewrite fold_n2w32.
  rewrite lower_conc32.
  unfold WordImpl.wminus.
  unfold wminus.
  rewrite <- (@Radd_assoc _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
  rewrite (@Radd_comm _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64) (natToWord 64 32) (w8_64)).
  rewrite (@Radd_assoc _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
  rewrite cancellation64'.
  rewrite cancellation64'.
  reflexivity.
Qed.
  

 

Lemma minus_plus_cancel : forall maddr  , 
    maddr ^- w8_64 = 
 (maddr ^- w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 16))
    ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 16)).
Proof.
  intros.
  rewrite <- Radd_assoc; try apply wring.
  rewrite (@Radd_comm _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
  rewrite (@Ropp_def _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
  rewrite (@Radd_0_l _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
  reflexivity.
Qed.

Lemma simpl_minus_plus : forall maddr ,
      maddr =
       (maddr ^- w8_64
                  ^+ ^~ (WordImpl.concat (WordImpl.zero 32) WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~0~0~0~0)
                  ^+ WordImpl.concat (WordImpl.zero 32) WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~0~0~0~0 ^+ w8_64).
Proof.
  intros.
  unfold wminus.
  rewrite (@Radd_comm _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
  rewrite <- (@Radd_assoc _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
  rewrite (@Radd_comm _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
  rewrite <- (@Radd_assoc _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
  rewrite (@Radd_comm _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
  rewrite <- (@Radd_assoc _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
  rewrite (@Radd_comm _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
  rewrite (@Radd_comm _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).

  assert (H : ^~ (WordImpl.concat (WordImpl.zero 32) WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~0~0~0~0)  ^+ WordImpl.concat (WordImpl.zero 32) WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~0~0~0~0 = wzero _). {
    simpl.
    rewrite (@Radd_comm _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
    rewrite (@Ropp_def _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
    reflexivity.
  }

  rewrite H. clear H.
  rewrite (@Radd_0_l _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
  rewrite (@Radd_comm _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
  
  rewrite <- (@Radd_assoc _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
 
  rewrite (@Radd_comm _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
  rewrite (@Radd_comm _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
  rewrite (@Radd_comm _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).

  assert (H : ^~ (w8_64)  ^+ w8_64 = wzero _). {
    simpl.
    rewrite (@Radd_comm _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
    rewrite (@Ropp_def _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
    reflexivity.
  }

  rewrite H.
  rewrite (@Radd_0_l _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).

  reflexivity.
Qed.

