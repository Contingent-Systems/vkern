(*
---------------------------------------------------------------------------------
| Title: machine_defs.v                                                          |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |                                                                       
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| Desc: This file definitions for insertions to the physical memory map,         |
| register map, and the injection lemma over physical state                      |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
|                                                                                |
-------------------------------------------------------------------------------
 *)
From iris.algebra Require Import excl_auth .
From x64iris Require Import  notation x64semantics wp_state_interp gen_reg  reg_rules.
From AMD64 Require Import Word Instructions.

Lemma some_state_eq : forall (σ1 σ2:machine_base.state) ,  (Some σ2 =  Some σ1 ) -> (σ2.(machine_base.cpu) = σ1.( machine_base.cpu) ∧ 
σ2.(reg) = σ1.(reg) ∧
    σ2.(mem) = σ1.(mem) ∧ σ1 = σ2).
Proof.
  intros σ1 σ2 H. inversion H; subst. auto.
Qed.

Lemma some_word_eq : forall (w1 w2: regval) , Some w1 = Some w2 -> w1 = w2.
Proof.
  intros w1 w2 H. inversion H; subst; auto.
Qed.
Lemma same_state_s : forall (σ2 σ :machine_base.state),
    Some σ2 = Some σ ->
        σ2 = σ.
Proof.
  intros σ2 σ H. inversion H; subst; auto.
Qed.

Lemma same_state : forall σ2 c r m, Some σ2 =
        Some
          {|
          machine_base.cpu := c;
          reg := r;
            mem := m |} -> σ2.(machine_base.cpu) = c ∧ σ2.(reg) = r ∧ σ2.(mem) = m ∧
                            σ2 = {| machine_base.cpu := c;
                                  reg := r;
                                  mem := m |} .
Proof.
  intros σ2 c r m H. inversion H; subst; auto.
Qed.

(* Wrapper to allow using older FMap-style specs with newer gmap-based semantics *)
Module PhysMemWordImpl.
  Module W52Map.
    Definition add (k: word 52) (v: gmap (word 12) (word 64)) (mem: Mem) : Mem := insert k v mem.
    Definition find (k: word 52) (mem: Mem) := lookup k mem.
  End W52Map.
End PhysMemWordImpl.

Definition fold_insert  σ1 raddr paddr r (phypage :gmap (word 12) (word 64)) :=
   PhysMemTomem (PhysMemWordImpl.W52Map.add
                 (PhysMemWordImpl.pfn
                    (WordImpl.concat
                       (WordImpl.shift_dropn
                          (WordImpl.concat VirtMemImpl.zero12
                             (WordImpl.concat
                                (WordImpl.concat
                                   (WordImpl.bitrange
                                      paddr 12 51 VirtMemImpl.twelve_le51
                                      VirtMemImpl.twelve_lt64 VirtMemImpl.fifty1_minus12plus1lt64minus12) (WordImpl.bitrange (regset_get_num (regToregset σ1.(reg)) (ir raddr)) 3 11 VirtMemImpl.three_le11 VirtMemImpl.three_lt64 VirtMemImpl.eleven_minus3plus1lt64minus3)) VirtMemImpl.zero3))
                          3 VirtMemImpl.three_lt64) (WordImpl.bitrange (regset_get_num (regToregset σ1.(reg)) (ir raddr)) 0 2 VirtMemImpl.zero_le2 VirtMemImpl.zero_lt64 VirtMemImpl.two_minus0plus1lt64minus0)))
                 (insert
                    (PhysMemWordImpl.page_off
                             (WordImpl.concat
                                (WordImpl.shift_dropn
                                   (WordImpl.concat VirtMemImpl.zero12
                                      (WordImpl.concat
                                         (WordImpl.concat
                                            (WordImpl.bitrange
                                               paddr 12 51 VirtMemImpl.twelve_le51
                                               VirtMemImpl.twelve_lt64 VirtMemImpl.fifty1_minus12plus1lt64minus12) (WordImpl.bitrange (regset_get_num (regToregset σ1.(reg)) (ir raddr)) 3 11 VirtMemImpl.three_le11 VirtMemImpl.three_lt64 VirtMemImpl.eleven_minus3plus1lt64minus3))
                                         VirtMemImpl.zero3)) 3 VirtMemImpl.three_lt64) (WordImpl.bitrange (regset_get_num (regToregset σ1.(reg)) (ir raddr)) 0 2 VirtMemImpl.zero_le2 VirtMemImpl.zero_lt64 VirtMemImpl.two_minus0plus1lt64minus0)))
                       
                        ( (regset_get_num (regToregset σ1.(reg)) (ir r))
                       ) phypage) (memToPhysMem σ1.(mem))).

Definition fold_insert_o  σ1 raddr off  paddr r (phypage :gmap (word 12) (word 64)) :=

                     PhysMemTomem
                   (PhysMemWordImpl.W52Map.add
                      (PhysMemWordImpl.pfn
                         (WordImpl.concat
                            (WordImpl.shift_dropn
                               (WordImpl.concat VirtMemImpl.zero12
                                  (WordImpl.concat
                                     (WordImpl.concat
                                        (WordImpl.bitrange
                                           paddr 12 51 VirtMemImpl.twelve_le51 VirtMemImpl.twelve_lt64 VirtMemImpl.fifty1_minus12plus1lt64minus12)
                                        (WordImpl.bitrange (regset_get_num (regToregset σ1.(reg)) (ir raddr) ^+ WordImpl.concat (WordImpl.zero 32) off) 3 11 VirtMemImpl.three_le11 VirtMemImpl.three_lt64 VirtMemImpl.eleven_minus3plus1lt64minus3)) VirtMemImpl.zero3)) 3
                               VirtMemImpl.three_lt64) (WordImpl.bitrange (regset_get_num (regToregset σ1.(reg)) (ir raddr) ^+ WordImpl.concat (WordImpl.zero 32) off) 0 2 VirtMemImpl.zero_le2 VirtMemImpl.zero_lt64 VirtMemImpl.two_minus0plus1lt64minus0)))
                      (insert
                         (PhysMemWordImpl.page_off
                                  (WordImpl.concat
                                     (WordImpl.shift_dropn
                                        (WordImpl.concat VirtMemImpl.zero12
                                           (WordImpl.concat
                                              (WordImpl.concat
                                                 (WordImpl.bitrange
                                                    paddr 12 51 VirtMemImpl.twelve_le51 VirtMemImpl.twelve_lt64
                                                    VirtMemImpl.fifty1_minus12plus1lt64minus12)
                                                 (WordImpl.bitrange (regset_get_num (regToregset σ1.(reg)) (ir raddr) ^+ WordImpl.concat (WordImpl.zero 32) off) 3 11 VirtMemImpl.three_le11 VirtMemImpl.three_lt64 VirtMemImpl.eleven_minus3plus1lt64minus3)) VirtMemImpl.zero3)) 3
                                        VirtMemImpl.three_lt64) (WordImpl.bitrange (regset_get_num (regToregset σ1.(reg)) (ir raddr) ^+ WordImpl.concat (WordImpl.zero 32) off) 0 2 VirtMemImpl.zero_le2 VirtMemImpl.zero_lt64 VirtMemImpl.two_minus0plus1lt64minus0)))
                            
                               (regset_get_num (regToregset σ1.(reg)) (ir r))
                           phypage) (memToPhysMem σ1.(mem))).
  Definition  fold_insert_v_v := 
λ (σ1 : machine_base.state) p  
  (v : word 64 ) ( rphypage: gmap (word 12) (word 64)),
  PhysMemTomem
    (PhysMemWordImpl.W52Map.add
       (PhysMemWordImpl.pfn
          p)
       (insert (PhysMemWordImpl.page_off p)
               v
               rphypage) (memToPhysMem σ1.(mem))).


   Definition  fold_insert_v := 
λ (σ1 : machine_base.state) (raddr : ireg) (paddr : WordImpl.word 64) 
  (v : word 64 ) (phypage : gmap (word 12) (word 64)),
  PhysMemTomem
    (PhysMemWordImpl.W52Map.add
       (PhysMemWordImpl.pfn
          (WordImpl.concat
             (WordImpl.shift_dropn
                (WordImpl.concat VirtMemImpl.zero12
                   (WordImpl.concat
                      (WordImpl.concat
                         (WordImpl.bitrange paddr 12 51 VirtMemImpl.twelve_le51
                            VirtMemImpl.twelve_lt64
                            VirtMemImpl.fifty1_minus12plus1lt64minus12)
                         (WordImpl.bitrange
                            (regset_get_num (regToregset σ1.(reg)) (ir raddr)) 3 11
                            VirtMemImpl.three_le11 VirtMemImpl.three_lt64
                            VirtMemImpl.eleven_minus3plus1lt64minus3))
                      VirtMemImpl.zero3)) 3 VirtMemImpl.three_lt64)
             (WordImpl.bitrange (regset_get_num (regToregset σ1.(reg)) (ir raddr)) 0 2
                VirtMemImpl.zero_le2 VirtMemImpl.zero_lt64
                VirtMemImpl.two_minus0plus1lt64minus0)))
       (insert
          (PhysMemWordImpl.page_off
                   (WordImpl.concat
                      (WordImpl.shift_dropn
                         (WordImpl.concat VirtMemImpl.zero12
                            (WordImpl.concat
                               (WordImpl.concat
                                  (WordImpl.bitrange paddr 12 51
                                     VirtMemImpl.twelve_le51 VirtMemImpl.twelve_lt64
                                     VirtMemImpl.fifty1_minus12plus1lt64minus12)
                                  (WordImpl.bitrange
                                     (regset_get_num (regToregset σ1.(reg)) (ir raddr))
                                     3 11 VirtMemImpl.three_le11 VirtMemImpl.three_lt64
                                     VirtMemImpl.eleven_minus3plus1lt64minus3))
                               VirtMemImpl.zero3)) 3 VirtMemImpl.three_lt64)
                      (WordImpl.bitrange
                         (regset_get_num (regToregset σ1.(reg)) (ir raddr)) 0 2
                         VirtMemImpl.zero_le2 VirtMemImpl.zero_lt64
                         VirtMemImpl.two_minus0plus1lt64minus0)))
             
                v
             phypage) (memToPhysMem σ1.(mem))).

   
  
