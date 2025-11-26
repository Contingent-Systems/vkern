(*
---------------------------------------------------------------------------------
| Title: machine_base.v                                                          |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |                                                                       
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| Desc: This file connects the operational semantics AMD64 with Iris             |
| Machine state and the relation changing execution step is defined.             |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
|                                                                                |
-------------------------------------------------------------------------------
 *)
From Coq Require Import ssreflect.
From stdpp Require Import gmap fin_maps list countable.
From x64iris Require Export addr_reg x64semantics.

Require Import BinNatDef.
Require Import Setoid RelationClasses.

Set Warnings "-redundant-canonical-projection".

Ltac inv H := inversion H; clear H; subst.

Definition Reg := gmap greg regval.
Definition Mem := gmap (word (64-12)) (gmap (word 12) (word 64)).

Notation Conf := (cpu_int * Reg * Mem)%type.

Definition cpu_int_access (σ:Conf) := fst (fst  σ).
Definition mem_access (σ:Conf) := snd σ.
Definition regs_access (σ:Conf) := snd (fst σ).

  (* Small-step operational semantics *)
Definition main_cpu := cpu (WordImpl.zero 2) (tssdesc_new true) None.

Definition regToregset (r:Reg) : regset := r.

Definition memToPhysMem : Mem -> PhysMemWordImpl.mem64 := fun x => x.
Definition maptoreg (rs:regset) : Reg := (*list_to_map*) rs.

Definition PhysMemTomem : PhysMemWordImpl.mem64 ->  Mem := fun x => x.

Global Instance conf_inhabited : Inhabited Conf :=
  populate (main_cpu,∅,∅).

(* ------------------------------------------------------------------------ *)

(*Definition size_mem_val (w : word 64) : nat := 64.

Definition size_mem (m:Mem) : nat :=
  map_fold (fun l w acc => acc + size_mem_val w)%nat 0%nat m.
*)

Record state : Type := {
    cpu : cpu_int; 
    reg : Reg;
    mem : Mem;
    
  }.

Global Instance state_inhabited : Inhabited state :=
  populate {| cpu:=main_cpu; reg:=inhabitant; mem:=inhabitant|}.


Definition init (c : cpu_int ) : state :=
  {| cpu:= c; reg:= ∅; mem:= ∅|}.


(* [state_upd_store f σ] applies the function [f] to the store component of
   the state [σ]. *)

Definition state_upd_mem f σ :=
  {| cpu:=σ.(cpu); reg:= σ.(reg);  mem := f σ.(mem) |}.


Notation "f '<$>' σ" :=
  (state_upd_mem f σ).

(* [state_upd_store f σ] applies the function [f] to the store component of
   the state [σ]. *)

Definition state_upd_reg f σ :=
  {| cpu:=σ.(cpu); reg:= f σ.(reg);  mem := σ.(mem)|}.

Notation "f '<$>' σ" :=
  (state_upd_reg f σ).

Definition inverted_state_option (x : option state)
  := match x with Some _ => state | _ => True end.

Definition invert_Somestate  (x : option state) : inverted_state_option x
                                                            
  := match x with Some v => v | None => I end.

Coercion invert_Somestate : option >-> inverted_state_option.

Definition exec_state(ir: (cpu_int * regset * VirtMemImpl.virtmem64 + fault_error)) : option state  :=
  match ir with
  | inl   ((c,r), (VirtMemImpl.virtmem m va)) => Some {|cpu := c ; reg:= (maptoreg r); mem:= (PhysMemTomem m)|}
  | inr (f,e) => None end.


Definition exec_step (i: instr) (σ:state) : option state :=
  exec_state (exec_instr i σ.(cpu) (regToregset σ.(reg)) (VirtMemImpl.virtmem (memToPhysMem σ.(mem)) (exist _ (regset_get_num (regToregset σ.(reg))  (cr cr3)) I))).
