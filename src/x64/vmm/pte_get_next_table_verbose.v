(*
---------------------------------------------------------------------------------
| Title: pte_get_next_table_verbose.v                                            |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |      
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| C-Signature: pte_t *get_next_table_succ(pte_t *entry)                          |
| Desc: This file proves the .s dump of the function accessing to allowing to    |
|       to access to the next level table address by knowing the current level   |
|       entry address                                                            |
|                                                                                |
|                                                                                |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
| pte_get_next_table_verbose.v implements Figure 8                               |
|                                                                                |
-------------------------------------------------------------------------------
 *)

From iris.bi Require Import plainly.
From iris.proofmode Require Import proofmode modality_instances.
From iris.prelude Require Import options.

From iris.algebra Require Import excl_auth   gmap_view gset .

From stdpp Require Import numbers list_numbers.
From iris.base_logic Require Import invariants .
From x64iris Require Import addr_reg notation
             pointwise
  x64semantics
  current_axioms
  Qextra
  machine_defs
  machine_lemmas
  wp_state_interp
  gen_reg gen_mem
  reg_rules
  wp_seq
  phys_mem_pointsto
  gen_addrspace
  gen_global_addrspaces
  gen_direct_paddrs
  gen_flagset
  gen_stack
  mem_rules
  virtual_pointsto
  wp_hoare_d
  pte_defs

  addrspace
  mem_rules
  addrspace
  wp_hoare_d phys_mem_pointsto virtual_pointsto
  pte_pointsto gen_addrspace 
  wpd_call_ind
  wpd_ret
  wpd_cmp_reg64_reg64
  wpd_jmp_je32
  wpd_add_reg64_imm32
  wpd_add_reg64_reg64
  wpd_sub_reg64_imm32
  wpd_sub_reg64_reg64
  wpd_and_reg64_imm32
  wpd_and_reg64_reg64
  wpd_or_reg64_imm32
  wpd_or_reg64_reg64
  wpd_shl_reg64_imm8
  wpd_shr_reg64_imm8
 
  wpd_cmp_reg64_reg64
  wpd_mov_ptemem64_reg64_base
  wpd_mov_reg64_ptemem64
  wpd_mov_reg64_reg64
  wpd_mov_reg64_ctl
  wpd_mov_reg64_vmem64_base
  wpd_mov_reg64_vmem64_off
  wpd_mov_vmem64_reg64_base
  wpd_mov_vmem64_reg64_off
  wpd_mov_reg64_imm64
  wpd_push_reg64
  wpd_pop_reg64
  vprop.

From vkern Require Import
  pte_p2v
  pte_initialize_verbose.


 
From AMD64 Require Import   Word Instructions .

Lemma lovely_simpl:
  forall entrypointer,

    (entrypointer ^- offset  ^+ offset ) = entrypointer.
Proof.
  (* was already proven in another file *)
  intros.
  unfold wminus.
  apply cancellation64'.
Qed.
Lemma minus_40 : forall maddr,
    (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32))) w8_64) =  (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 40))).
Proof.
  intros.
  assert (H : ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)) ^+ ^~ w8_64 = ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 40))). {
    reflexivity. 
  }
  assert (H' : forall y,
             (WordImpl.wminus (y ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32))) w8_64) =  (y ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 40)))). {
    unfold WordImpl.wminus. unfold wminus.
    intros.
    rewrite <- (@Radd_assoc _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
    rewrite H.
    reflexivity.
  }
  apply H'.
Qed.
(*
Lemma minus_48 : forall maddr,  (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48)))=
   (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32))) w8_64 ^+ sign_extend_to64 (^~ (natToWord 32 8))).
Proof.
  intros.
  unfold wminus. unfold WordImpl.wminus.
  assert (H :
           (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32))) =
           ( maddr ^+ ^~  (WordImpl.concat (WordImpl.zero 32) (natToWord 32 40))))
         . {
    rewrite <-minus_40.
    reflexivity. 
   }
  rewrite <- H.
  assert (H : ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32))  ^- w8_64 =  (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)) = wzero 64). {
    reflexivity. 
      }
      
  unfold sign_extend_to64 .
  unfold sign_extend_to.
  Qed.

*)
Lemma minus_32_8 : forall maddr,
    (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)) ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)) = (WordImpl.wminus maddr w8_64) .
Proof.
  intros.
    assert (H : ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)) ^+   (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)) = wzero 64). {
    reflexivity. 
  }
  assert (H' : forall y,
             ((y ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32))) ^+ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32))) =
               y ). {
    unfold WordImpl.wplus. unfold wplus.
    intros.
    rewrite <- (@Radd_assoc _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
    rewrite H.
    rewrite Radd_comm; try apply wring.
  }
  apply H'.
Qed.

Require Import List.
Require Import AMD64.PhysMem.

Section pte_get_next_table.
  Context `{!heapG Σ} `{!addrspaceG Σ} `{!MaddrspaceG Σ}  `{!gen_memG (word 64) (nat) (word 8) Σ}  `{!gen_flagGS flags nat Σ} `{!directmappingG  Σ}.

  Definition entrypfn (entry:word 64):=   
                  (wshiftll
                    (wshiftll entry (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                     (WordImpl.concat (WordImpl.zero 56)
                        (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))).


  Definition entry_present entry : vProp Σ :=  ⌜(wordToN (entry ^& wone 64) + wordToN (^~ (wone 64)))%N = 0%N⌝.
     
  Definition p2v es :=
    (ISeq   (ISingleton   (mov (mov_reg64_mem64 rax (addressing_offset (^~ (natToWord 32 8)) rbp ))))
       (ISeq   (ISingleton   (mov (mov_reg64_mem64 r8 (addressing_base rax))))
          (ISeq   (ISingleton   (mov (mov_reg64_reg64 rax r8)))    
             (ISeq   (ISingleton  (shr (shift_reg64_imm8 rax (WordImpl.from_nat 8 12))))
                (ISeq   (ISingleton   (mov (mov_reg64_imm64  rcx constf)))
                   (ISeq   (ISingleton   (Instructions.and (arith_reg64_reg64 rax rcx)))
                      (ISeq   (ISingleton   (shl (shift_reg64_imm8 rax (natToWord 8 12))))
                         (ISeq   (ISingleton   (mov (mov_mem64_reg64  (addressing_offset (^~ (natToWord 32 24)) rbp  ) rax)))
                            (*    uintptr_t next_virt_addr = (uintptr_t) P2V(next_phys_addr);*)
                            (ISeq   (ISingleton   (mov (mov_reg64_mem64 rax (addressing_offset (^~ (natToWord 32 24)) rbp )))) 
                               (ISeq   (ISingleton   (mov (mov_reg64_imm64 rcx (natToWord 64 KERNBASE))))
                                  (ISeq   (ISingleton   (add (arith_reg64_reg64 rax rcx)))
                                     (ISeq   (ISingleton   (mov (mov_mem64_reg64 (addressing_offset (^~ (natToWord 32 32 )) rbp ) rax )))  
                                        (*   next = (pte_t* ) next_virt_addr;*)
                                        (ISeq   (ISingleton   (mov (mov_reg64_mem64 rax (addressing_offset (^~ (natToWord 32 32 ))  rbp )))) 
                                           (ISeq   (ISingleton   (mov (mov_mem64_reg64 (addressing_offset (^~ (natToWord 32 16)) rbp ) rax)))
                                                   
                                              (*    return next;*)
                                              (ISeq   (ISingleton   (mov (mov_reg64_mem64 rax (addressing_offset (^~ (natToWord 32 16)) rbp ) )))
                                                 (ISeq   (ISingleton   (add (arith_reg64_imm32 rsp (natToWord 32 32))))
                                                    (ISeq   (ISingleton (pop (pop_reg64 rbp ))) 
                                                       (ISeq    (ISingleton ret) es )))))))))))))))))).
  
  Definition alloc_path es (*iv*) :=
    (ISeq (ISingleton  (mov (mov_reg64_mem64 rdi (addressing_offset (^~(natToWord 32 8)) rbp ))))
       (* callq  0 <pte_init> *)
       (ISeq  (ISingleton (mov (mov_reg64_imm64 rbx  L_pte_init_func )))
          (ISeq  (ISingleton (call (callind rbx )))       
             (ISeq   (ISingleton (mov (mov_reg64_mem64 rdi  (addressing_offset (^~(natToWord 32 8)) rbp ))))
                (ISeq    (ISingleton (mov (mov_reg64_mem64 rax (addressing_base rdi))))
                   (ISeq     (ISingleton (Instructions.and (arith_reg64_imm32 rax   consta)))
                      (ISeq     (ISingleton (Instructions.or  (arith_reg64_imm32 rax (natToWord 32 2))))
                         (ISeq     (ISingleton (mov (mov_mem64_reg64 (addressing_base rdi) rax)))
                            (* entry->user_acc = 1;*)
                                   
                            (ISeq    (ISingleton  (mov (mov_reg64_mem64 rax (addressing_offset (^~(natToWord 32 8)) rbp )))) 
                               (ISeq      (ISingleton  (mov (mov_reg64_mem64 rdi (addressing_base rax))))
                                  (*$0xfffffffffffffffb,%rdi*)
                                  (ISeq      (ISingleton  (Instructions.and (arith_reg64_imm32   rdi  constb )))
                                     (ISeq      (ISingleton  (Instructions.or (arith_reg64_imm32 rdi (natToWord 32 4))))
                                        (ISeq      (ISingleton  (mov (mov_mem64_reg64  (addressing_base rax) rdi)))
                                                   
                                           (*    entry->present *)
                                           (ISeq      (ISingleton  (mov (mov_reg64_mem64 rax (addressing_offset ( ^~(natToWord 32 8)) rbp ))))
                                              (ISeq      (ISingleton  (mov (mov_reg64_mem64 rdi (addressing_base rax))))
                                                 (ISeq      (ISingleton   (Instructions.and (arith_reg64_imm32 rdi conste)))
                                                    (ISeq      (ISingleton   (Instructions.or (arith_reg64_reg64 rdi r11)))
                                                       (ISeq      (ISingleton   (mov (mov_mem64_reg64 (addressing_base rax) rdi)))
                                                          (*    }
                                                                uintptr_t next_phys_addr = PTE_PFN_TO_ADDR(entry->p       fn);
                                                           *)
                                                          (ISeq   (ISingleton   (mov (mov_reg64_mem64 rax (addressing_offset (^~(natToWord 32 8)) rbp ))))
                                                             (*(ISingleton   (mov (mov_reg64_mem64 rax (addressing_base rax))));;*)
                                                             (ISeq   (ISingleton   (mov (mov_reg64_mem64 r8 (addressing_base rax))))
                                                                (ISeq   (ISingleton   (mov (mov_reg64_reg64 rax r8)))
                                                                        
                                                                   (ISeq   (ISingleton  (shr (shift_reg64_imm8 rax (WordImpl.from_nat 8 12))))
                                                                      (ISeq   (ISingleton   (mov (mov_reg64_imm64  rcx constf)))
                                                                         (ISeq   (ISingleton   (Instructions.and (arith_reg64_reg64 rax rcx)))
                                                                            (ISeq   (ISingleton   (shl (shift_reg64_imm8 rax (natToWord 8 12)))) 
                                                                               (ISeq   (ISingleton   (mov (mov_mem64_reg64  (addressing_offset ( ^~(natToWord 32 24)) rbp ) rax)))
                                                                                  (*    uintptr_t next_virt_addr = (uintptr_t) P2V(next_phys_addr);*)
                                                                                  (ISeq    (ISingleton   (mov (mov_reg64_mem64 rax (addressing_offset ( ^~(natToWord 32 24)) rbp ))))
                                                                                     (ISeq   (ISingleton   (mov (mov_reg64_imm64 rcx (natToWord 64 KERNBASE))))
                                                                                        (ISeq   (ISingleton   (add (arith_reg64_reg64 rax rcx)))
                                                                                           (ISeq    (ISingleton   (mov (mov_mem64_reg64 (addressing_offset (^~(natToWord 32 32 )) rbp ) rax )))
                                                                                              (*   next = (pte_t* ) next_virt_addr;*)
                                                                                              (ISeq    (ISingleton   (mov (mov_reg64_mem64 rax (addressing_offset ( ^~(natToWord 32 32)) rbp )))) 
                                                                                                 (ISeq    (ISingleton   (mov (mov_mem64_reg64 (addressing_offset (^~ (natToWord 32 16)) rbp ) rax)))
                                                                                                          
                                                                                                    (*    return next;*)
                                                                                                    (ISeq    (ISingleton   (mov (mov_reg64_mem64 rax (addressing_offset ( ^~(natToWord 32 16)) rbp ) )))
                                                                                                       (ISeq    (ISingleton   (add (arith_reg64_imm32 rsp (natToWord 32 32))))
                                                                                                          (ISeq    (ISingleton (pop (pop_reg64 rbp ))) 
                                                                                                             (ISeq     (ISingleton ret) es )))))))))))))))))))))))))))))))))))).
  
  Definition alloc_return es :=
    (ISeq  (ISingleton (mov (mov_reg64_mem64 rdi  (addressing_offset ( ^~(natToWord 32 8)) rbp ))))
       (ISeq     (ISingleton (mov (mov_reg64_mem64 rax (addressing_base rdi))))
          (ISeq     (ISingleton (Instructions.and (arith_reg64_imm32 rax   consta)))
             (ISeq     (ISingleton (Instructions.or  (arith_reg64_imm32 rax (natToWord 32 2))))
                (ISeq     (ISingleton (mov (mov_mem64_reg64 (addressing_base rdi) rax)))
                   (* entry->user_acc = 1;*)
                          
                   (ISeq    (ISingleton  (mov (mov_reg64_mem64 rax (addressing_offset ( ^~(natToWord 32 8)) rbp))))
                      (ISeq    (ISingleton  (mov (mov_reg64_mem64 rdi (addressing_base rax))))
                         (*$0xfffffffffffffffb,%rdi*)
                         (ISeq     (ISingleton  (Instructions.and (arith_reg64_imm32   rdi  constb )))
                            (ISeq    (ISingleton  (Instructions.or (arith_reg64_imm32 rdi (natToWord 32 4))))
                               (ISeq     (ISingleton  (mov (mov_mem64_reg64  (addressing_base rax) rdi)))
                                         
                                  (*    entry->present *)
                                  (ISeq     (ISingleton  (mov (mov_reg64_mem64 rax (addressing_offset (^~(natToWord 32 8)) rbp ))))
                                     (ISeq     (ISingleton  (mov (mov_reg64_mem64 rdi (addressing_base rax))))
                                        (ISeq     (ISingleton   (Instructions.and (arith_reg64_imm32 rdi conste)))
                                           (ISeq     (ISingleton   (Instructions.or (arith_reg64_reg64 rdi r11)))
                                              (ISeq     (ISingleton   (mov (mov_mem64_reg64 (addressing_base rax) rdi)))
                                                        
                                                 (ISeq    (ISingleton   (mov (mov_reg64_mem64 rax (addressing_offset ( ^~(natToWord 32 8)) rbp ))))
                                                    (*(ISingleton   (mov (mov_reg64_mem64 rax (addressing_base rax))));;*)
                                                    (ISeq    (ISingleton   (mov (mov_reg64_mem64 r8 (addressing_base rax))))
                                                       (ISeq    (ISingleton   (mov (mov_reg64_reg64 rax r8)))
                                                                
                                                          (ISeq    (ISingleton  (shr (shift_reg64_imm8 rax (WordImpl.from_nat 8 12))))
                                                             (ISeq    (ISingleton   (mov (mov_reg64_imm64  rcx constf)))
                                                                (ISeq    (ISingleton   (Instructions.and (arith_reg64_reg64 rax rcx)))
                                                                   (ISeq    (ISingleton   (shl (shift_reg64_imm8 rax (natToWord 8 12))))
                                                                      (ISeq    (ISingleton   (mov (mov_mem64_reg64  (addressing_offset ( ^~(natToWord 32 24)) rbp ) rax)))
                                                                         (*    uintptr_t next_virt_addr = (uintptr_t) P2V(next_phys_addr);*)
                                                                         (ISeq   (ISingleton   (mov (mov_reg64_mem64 rax (addressing_offset (^~ (natToWord 32 24)) rbp )))) 
                                                                            (ISeq    (ISingleton   (mov (mov_reg64_imm64 rcx (natToWord 64 KERNBASE))))
                                                                               (ISeq    (ISingleton   (add (arith_reg64_reg64 rax rcx)))
                                                                                  (ISeq    (ISingleton   (mov (mov_mem64_reg64 (addressing_offset (^~(natToWord 32 32 )) rbp ) rax )))
                                                                                     (*   next = (pte_t* ) next_virt_addr;*)
                                                                                     (ISeq    (ISingleton   (mov (mov_reg64_mem64 rax (addressing_offset (^~(natToWord 32 32)) rbp )))) 
                                                                                        (ISeq    (ISingleton   (mov (mov_mem64_reg64 (addressing_offset (^~(natToWord 32 16)) rbp ) rax)))
                                                                                                 
                                                                                           (*    return next;*)
                                                                                           (ISeq   (ISingleton   (mov (mov_reg64_mem64 rax (addressing_offset (^~(natToWord 32 16)) rbp ) )))
                                                                                              (ISeq   (ISingleton   (add (arith_reg64_imm32 rsp (natToWord 32 32))))
                                                                                                 (ISeq   (ISingleton (pop (pop_reg64 rbp ))) 
                                                                                                    (ISeq   (ISingleton ret) es ))))))))))))))))))))))))))))))))).
  
  
  Definition call_pte_at_iv iv :=
    (WordImpl.wplus
       (WordImpl.wplus
          (WordImpl.wplus
             (WordImpl.wplus
                (WordImpl.wplus
                   (WordImpl.wplus
                      (WordImpl.wplus
                         (WordImpl.wplus
                            (WordImpl.wplus
                               (WordImpl.wplus iv
                                  (WordImpl.from_nat 64 3))
                               WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1)
                            (WordImpl.from_nat 64 7))
                         (WordImpl.from_nat 64 7))
                      (WordImpl.from_nat 64 7))
                   WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1)
                (WordImpl.from_nat 64 3)) (WordImpl.from_nat 64 3))
          WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1)
       (WordImpl.from_nat 64 3)) .
  
  Definition pte_init_addr iv :=  (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus (call_pte_at_iv iv) (WordImpl.from_nat 64 5)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 11)).
  Definition jmp_for_entry_present_offset iv :=(WordImpl.wplus
                    (WordImpl.wplus
                       (WordImpl.wplus
                          (WordImpl.wplus
                             (WordImpl.wplus
                                (WordImpl.wplus
                                   (WordImpl.wplus
                                      (WordImpl.wplus
                                         (WordImpl.wplus
                                            (WordImpl.wplus iv
                                               (WordImpl.from_nat 64 3))
                                            WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1)
                                         (WordImpl.from_nat 64 7))
                                      (WordImpl.from_nat 64 7))
                                   (WordImpl.from_nat 64 7))
                                WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1)
                             (WordImpl.from_nat 64 3)) (WordImpl.from_nat 64 3))
                       WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1)
                    (WordImpl.from_nat 64 3)) .
  Definition PostKnowledge s E es P : vProp Σ := PTrue -∗ PTrue -∗ wpd_def es s E P.

  Definition children γa level mvalid va : vProp Σ  :=λ cr3val, (⌜(wordToN (mvalid ^& wone 64) + wordToN (^~ (wone 64)))%N = 0%N ∧ level > 1⌝ -∗ ⌜level > 2 ⌝ -∗
                   [∗ list] i ∈ seq 0 511, 
                                             directtable_ptsto γa (natToWord 64 (wordToNat (table_root mvalid) + i * 8))
                                               (level - 1) 1%Qp ∗
                                                           ⌜ (level = 4 -> i =  wordToNat (offset_of_vaddr_l4 va )) ∧
                                                                   (level = 3 -> i =  wordToNat (offset_of_vaddr_l3 va ))
                                                                     ⌝)%I.
  Definition children_bottom γa level mvalid (e:word 64) : vProp Σ  :=λ cr3val, (⌜(wordToN (mvalid ^& wone 64) + wordToN (^~ (wone 64)))%N = 0%N ∧ level > 1⌝ -∗ ⌜level = 2 ⌝ -∗
                                              [∗ list] i ∈ seq 0 511,
                                                                                 directtable_ptsto γa (natToWord 64  (wordToNat (table_root mvalid) + i * 8)) (level - 1) 1 ∗
                                                                                   ⌜∀ va0 l0 l4eval0 l3eval l2eval : word (56 + 8),
                                                                                     i = wordToNat (offset_of_vaddr_l2 (natToWord 64 (wordToNat (table_root l3eval) +
                                                                                                                                        wordToNat
                                                                                                                                          (offset_of_vaddr_l3
                                                                                                                                             (natToWord 64
                                                                                                                                                (wordToNat (table_root l4eval0) +
                                                                                                                                                   wordToNat
                                                                                                                                                     (offset_of_vaddr_l4
                                                                                                                                                        (l0 ^+ offset_of_vaddr_l4 va0
                                                                                                                                                           ^+ natToWord 64 KERNBASE)) * 8)
                                                                                                                                                ^+ natToWord 64 KERNBASE)) * 8) ^+ 
                                                                                                                          natToWord 64 KERNBASE))
                                                                                     ∧ (table_root l2eval  ^+ wshiftll
                                                                                          (wshiftll va0 (WordImpl.concat (WordImpl.zero 56)
                                                                                                           (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^&
                                                                                             WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                                                                                          (WordImpl.concat (WordImpl.zero 56)
                                                                                             (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))) =
                                                                                         (natToWord 64
                                                                                            (wordToNat (table_root l2eval) +
                                                                                               wordToNat
                                                                                                 (offset_of_vaddr_l2
                                                                                                    (natToWord 64
                                                                                                       (wordToNat (table_root l3eval) +
                                                                                                          wordToNat
                                                                                                            (offset_of_vaddr_l3
                                                                                                               (natToWord 64 (wordToNat (table_root l4eval0) +
                                                                                                                                wordToNat
                                                                                                                                  (offset_of_vaddr_l4
                                                                                                                                     (l0 ^+ offset_of_vaddr_l4 va0 ^+ natToWord 64 KERNBASE)) * 8)
                                                                                                                  ^+ natToWord 64 KERNBASE)) * 8)
                                                                                                       ^+ natToWord 64 KERNBASE)) * 8) ^+ offset)  ⌝)%I.
  Definition ivcallbefore iv := WordImpl.wplus
                                 (WordImpl.wplus
                                    (WordImpl.wplus
                                       (WordImpl.wplus
                                          (WordImpl.wplus
                                             (WordImpl.wplus
                                                (WordImpl.wplus
                                                   (WordImpl.wplus
                                                      (WordImpl.wplus
                                                         (WordImpl.wplus
                                                            (WordImpl.wplus
                                                               (WordImpl.wplus (WordImpl.wplus iv (WordImpl.from_nat 64 3))
                                                                  WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1)
                                                               (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
                                                      WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1)
                                                   (WordImpl.from_nat 64 3)) (WordImpl.from_nat 64 3))
                                             WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1)
                                          (WordImpl.from_nat 64 3)) (WordImpl.from_nat 64 5)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 11) .
  Definition P_pte_get_next_table γ s E γa  es  maddr    m flagsmap lsmap paddrs flagslist  iv rav r8v r9v  rbv allocv entrypointer (entry:word 64)  rcv rdv rbpv rbpv8 rbpv16 rbpv24 rbpv32   rbpv40  rbpv48 rbpv56 base frombase  v qs qm qp q P_frame :vProp Σ :=
    
      (** *PCodeAtcallind for call pte_init *)
(
    (∀ P_frame ,
        (PHoldsAtTarget γ (alloc_return es) s E
           ( pte_initialize_verbose.P'_data γ γa  flagsmap   m lsmap (delete entrypointer paddrs)   (WordImpl.wminus maddr w8_64)
                               (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32) ))
                                             base  (entrypointer ^+ (natToWord 64 KERNBASE)) entrypointer entry v qm qs qp q P_frame  
           )
            L_pte_init_func (ivcallbefore iv) qm qp rbx m lsmap (delete entrypointer paddrs)
           ((WordImpl.wminus maddr w8_64) ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)))   ) ) ∗ 

     (   
        (directtable_ptsto_v γa entrypointer  v 1%Qp) ∗
        pte_pointsto_qm_qs_qp γ (entrypointer ^+ (natToWord 64 KERNBASE)) entrypointer entry qp qs qm       ∗
        ((⌜ v > 2 ⌝ -∗  (children γa v entry (entrypointer ^+ (natToWord 64 KERNBASE)) )) ∗
           (⌜ v = 2⌝ -∗ (children_bottom γa v entry (entrypointer ^+ (natToWord 64 KERNBASE))  ))) ∗
        (⌜ qp = 1%Qp ↔ (∃ p : positive, (wordToN (entry ^& wone 64) + wordToN (^~ (wone 64)))%N = N.pos p)⌝)
      )∗                                                                                                                                                     

      (** *Address space lookup tokens  *)                 
      Mstable_ptsto_v γ  γa qm ∗

      (** *standart state *)
      (fl rflags)  ↦ᵣ (flg flagslist) ∗
      gen_flag_interp_v  flagsmap ∗
      Pflags_random  (DfracOwn 1) ∗ 
      (ir rip) ↦ᵣ (num iv) ∗
      (ir rax) ↦ᵣ (num rav) ∗
      (ir r8) ↦ᵣ (num r8v) ∗
      (ir r9) ↦ᵣ (num r9v) ∗
      (ir r10) ↦ᵣ (num (wzero 64)) ∗
      (ir r11) ↦ᵣ (num (wone 64)) ∗
      (ir rbx) ↦ᵣ (num rbv) ∗ 
      (ir rcx)  ↦ᵣ (num rcv) ∗
      (ir rdx)  ↦ᵣ (num rdv) ∗

      (ir rdi)  ↦ᵣ (num (entrypointer ^+ (natToWord 64 KERNBASE))) ∗
      (ir rsi)  ↦ᵣ (num allocv) ∗
      
      (ir rbp) ↦ᵣ (num rbpv) ∗
      (ir rsp) ↦ᵣ (num maddr) ∗

      (** *logical resources for the existence of the code *)
      (** *code at return exists *)

       (** *code skipping allocation to p2v path exists  *)
       (∃ (bytes:gmap nat (word 8)) (vp2v:word 8),
           PBytesAt γ (WordImpl.wplus (jmp_for_entry_present_offset iv) (sign_extend_to L_entry_present_off 64 le_32_64 le_1_32)) bytes ∗ ⌜bytes !! 0 = Some vp2v⌝ ∗  PInstr (map_to_list bytes).*2 (p2v es) )∗

       (** *Achtung! Userless code on the allocation path exists *)
        (*(∃ (bytes:gmap nat (word 8)) (vp2v:word 8),
             PBytesAt γ (WordImpl.wplus (jmp_for_entry_present_offset iv)  (WordImpl.from_nat 64 5))  bytes ∗ ⌜bytes !! 0 = Some vp2v⌝ ∗  PInstr (map_to_list bytes).*2  (alloc_path es (*iv*) )) ∗ *)

        (∃ (es0 : iexpr) (bytes : gmap nat (word 8)) (v0 : word 8), ⌜bytes !! 0 = Some v0⌝ ∗ PBytesAt γ base bytes ∗ PInstr (map_to_list bytes).*2 es0) ∗ 
        (** *stack *)
        virtual_pointsto  γ maddr base qm qp  ∗
        virtual_pointsto  γ  (wminus maddr  w8_64) frombase qm qp  ∗

        (** *stack for the caller *)
        virtual_pointsto γ ((WordImpl.wminus maddr w8_64) ^+ (^~ (WordImpl.concat (WordImpl.zero 32) ( (natToWord 32 8) ) )) ) rbpv8 qm qp  ∗
        virtual_pointsto γ ((WordImpl.wminus maddr w8_64) ^+ (^~ (WordImpl.concat (WordImpl.zero 32) ( (natToWord 32 16) ) ))) rbpv16 qm qp  ∗
        virtual_pointsto γ ((WordImpl.wminus maddr w8_64) ^+  (^~ (WordImpl.concat (WordImpl.zero 32) ( (natToWord 32 24) ) ))) rbpv24 qm qp  ∗ 
        virtual_pointsto γ ((WordImpl.wminus maddr w8_64) ^+  (^~ (WordImpl.concat (WordImpl.zero 32) ( (natToWord 32 32) ) ))) rbpv32 qm qp  ∗
        
        (** *stack for the callee : pte_initialize *)
        virtual_pointsto γ ((WordImpl.wminus maddr w8_64) ^+  (^~ (WordImpl.concat (WordImpl.zero 32) ( (natToWord 32 40) ) ))) rbpv40 qm qp  ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ (^~ (WordImpl.concat (WordImpl.zero 32) ( (natToWord 32 48) )))) rbpv48 qm qp ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ (^~ (WordImpl.concat (WordImpl.zero 32) ( (natToWord 32 56) )))) rbpv56 qm qp ∗
        (** *addrspace invariant *)
        P_gasi_id_flags  γ m  lsmap  (delete entrypointer  paddrs) (*(DfracOwn qp) (wnot (natToWord 32 8) ) *) ∗
        P_frame  
         
     )%I.  

  (*
(natToWord 64
                                             (wordToNat (table_root  E) +
                                              i * 8)) 
   *)
   Definition P_pte_get_next_table'  γ γa   maddr  m  lsmap (paddrs:gmap (word 64) nat)   entrypointer    rbpv  base v  (qs qm  qp q:Qp) P_frame: vProp Σ :=
(∃ E flagsmap flaglist rcv rdv rdiv rbp24v  r9v rbp8v rbp16v rbp32v rbp40v rbp48v rbp56v rsiv r8v  rbv ,
  directtable_ptsto_v γa entrypointer v q ∗ 
  pte_pointsto_qm_qs_qp γ
                (entrypointer ^+ natToWord 64 KERNBASE) entrypointer
                E qp qs qm ∗ 

    gen_flag_interp_v flagsmap ∗ 
    Pflags_random (DfracOwn 1)  ∗
  (fl rflags ↦ᵣ flg flaglist) ∗
  (ir rbp ↦ᵣ num rbpv) ∗

  virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ WordImpl.concat (WordImpl.zero 32) (^~ (natToWord 32 32))) w8_64 ^+ WordImpl.concat (WordImpl.zero 32) (^~ (WordImpl.from_nat 32 8))) rbp48v qm qp ∗
  
  virtual_pointsto γ
               ( (WordImpl.wminus
                  ((WordImpl.wminus maddr w8_64)
                   ^+ (^~ (WordImpl.concat (WordImpl.zero 32)
                        ((natToWord 32 32))))) w8_64)
                ^+ (^~ (WordImpl.concat (WordImpl.zero 32)
                     ( (natToWord 32 16))  )))  rbp56v qm qp ∗
 (ir rax  ↦ᵣ num (table_root E)) ∗
  (ir rcx ↦ᵣ num rcv) ∗
  (ir rdx ↦ᵣ num rdv) ∗
  (ir rdi  ↦ᵣ num rdiv) ∗
  virtual_pointsto γ
               (WordImpl.wminus maddr w8_64
                ^+ (^~ (WordImpl.concat (WordImpl.zero 32)
                ( (natToWord 32 32)))))  rbp32v qm qp ∗
               
 Mstable_ptsto_v γ γa qm ∗ 
 (ir r9 ↦ᵣ num r9v) ∗
 (ir r10 ↦ᵣ num (wzero 64)) ∗ 
 virtual_pointsto γ
                 (WordImpl.wminus maddr w8_64)
                 rbpv qm qp ∗
  virtual_pointsto γ
              ((WordImpl.wminus maddr w8_64)
               ^+(^~( WordImpl.concat (WordImpl.zero 32) ( (natToWord 32 8)))))
              rbp8v qm qp ∗
 virtual_pointsto γ
               ((WordImpl.wminus maddr w8_64)
                ^+ (^~ (WordImpl.concat (WordImpl.zero 32)
                     ( (natToWord 32 16)))))
                rbp16v qm qp ∗
 virtual_pointsto γ
               ((WordImpl.wminus maddr w8_64)
                ^+ (^~ (WordImpl.concat (WordImpl.zero 32)
                     ( (natToWord 32 24))))) rbp24v
               qm qp ∗ 
  (ir rsi ↦ᵣ num rsiv)  ∗ 
 (ir r8  ↦ᵣ num r8v ) ∗ 
 (ir r11 ↦ᵣ num (wone 64)) ∗
 
 (ir rbx ↦ᵣ num rbv) ∗
 virtual_pointsto γ
               (WordImpl.wminus
                  ((WordImpl.wminus maddr w8_64)
                   ^+ (^~ (WordImpl.concat (WordImpl.zero 32)
                           (natToWord 32 32)))) w8_64)
               rbp40v qm qp ∗
(*  (∃ (es0 : iexpr) (bytes : gmap nat (word 8)) (v0 : word 8),
               ⌜bytes !! 0 = Some v0⌝ ∗ PBytesAt γ base bytes ∗
               PInstr (map_to_list bytes).*2 es0) ∗ 
  (∃ (bytes : gmap nat (word 8)) (vp2v : word 8),
                  PBytesAt γ L_pte_init_func bytes ∗
                  ⌜bytes !! 0 = Some vp2v⌝ ∗
                  PInstr (map_to_list bytes).*2 (alloc_return es))*)
  (ir rip ↦ᵣ num base) ∗  
  (ir rsp ↦ᵣ num  (WordImpl.wplus  maddr w8_64)) ∗
  virtual_pointsto γ maddr base qm qp  ∗
  P_gasi_id γ m lsmap (delete entrypointer paddrs) ∗
               
  P_frame ∗ ((⌜ v > 2⌝ -∗ children_v γa E v  (entrypointer ^+ natToWord 64 KERNBASE) )  ∗ (⌜v = 2 ⌝ -∗ children_v_bottom γa E v  (entrypointer ^+ natToWord 64 KERNBASE) ) ))%I. 

   Definition P_pte_get_next_table'_data  γ γa   maddr  m  lsmap (paddrs:gmap (word 64) nat)   entrypointer    rbpv  base v  (qs qm  qp q:Qp) P_frame: vProp Σ :=
(∃ E flagsmap flaglist rcv rdv rdiv rbp24v  r9v rbp8v rbp16v rbp32v (*rbp40v*) rbp48v rbp56v rsiv r8v   ,
  directtable_ptsto_v γa entrypointer v 1%Qp ∗ 
  pte_pointsto_qm_qs_qp γ
                (entrypointer ^+ natToWord 64 KERNBASE) entrypointer
                E qp qs qm ∗ 

    gen_flag_interp_v flagsmap ∗ 
    Pflags_random (DfracOwn 1)  ∗
  (fl rflags ↦ᵣ flg flaglist) ∗
  (ir rbp ↦ᵣ num rbpv) ∗

  virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32))) w8_64
                ^+ sign_extend_to64 (^~ (natToWord 32 8))) rbp48v qm qp ∗
  
  virtual_pointsto γ
               ((WordImpl.wminus
                  ((WordImpl.wminus maddr w8_64)
                   ^+ (^~ (WordImpl.concat (WordImpl.zero 32)
                        ( (natToWord 32 32))))) w8_64)
                ^+ (^~ ((WordImpl.concat (WordImpl.zero 32)
                     ( (natToWord 32 16))))))  rbp56v qm qp ∗
 (ir rax  ↦ᵣ num (table_root E)) ∗
  (ir rcx ↦ᵣ num rcv) ∗
  (ir rdx ↦ᵣ num rdv) ∗
  (ir rdi  ↦ᵣ num rdiv) ∗
  virtual_pointsto γ
               (WordImpl.wminus maddr w8_64 ^+ sign_extend_to (^~ (natToWord 32 32)) 64 le_32_64 le_1_32)  rbp32v qm qp ∗
               
 Mstable_ptsto_v γ γa qm ∗ 
 (ir r9 ↦ᵣ num r9v) ∗
 (ir r10 ↦ᵣ num (wzero 64)) ∗

 
 virtual_pointsto γ
                 (WordImpl.wminus maddr w8_64)
                 rbpv qm qp ∗
  virtual_pointsto γ
              ((WordImpl.wminus maddr w8_64)
               ^+ (^~ (WordImpl.concat (WordImpl.zero 32) ((natToWord 32 8)))))
              rbp8v qm qp ∗
 virtual_pointsto γ
               ((WordImpl.wminus maddr w8_64)
                ^+ (^~ (WordImpl.concat (WordImpl.zero 32)
                     ( (natToWord 32 16)))))
                rbp16v qm qp ∗
 virtual_pointsto γ
               ((WordImpl.wminus maddr w8_64)
                ^+ (^~ (WordImpl.concat (WordImpl.zero 32)
                     ( (natToWord 32 24))))) rbp24v
               qm qp ∗ 
  (ir rsi ↦ᵣ num rsiv)  ∗ 
 (ir r8  ↦ᵣ num r8v ) ∗ 
 (ir r11 ↦ᵣ num (wone 64)) ∗
 
(* (ir rbx ↦ᵣ num rbv) ∗ *)
(* virtual_pointsto γ
               (WordImpl.wminus
                  (WordImpl.wminus maddr w8_64
                   ^+ ^~
                        (WordImpl.concat (WordImpl.zero 32)
                           (natToWord 32 32))) w8_64)
               rbp40v qm qp ∗ *)
(*  (∃ (es0 : iexpr) (bytes : gmap nat (word 8)) (v0 : word 8),
               ⌜bytes !! 0 = Some v0⌝ ∗ PBytesAt γ base bytes ∗
               PInstr (map_to_list bytes).*2 es0) ∗ 
  (∃ (bytes : gmap nat (word 8)) (vp2v : word 8),
                  PBytesAt γ L_pte_init_func bytes ∗
                  ⌜bytes !! 0 = Some vp2v⌝ ∗
                  PInstr (map_to_list bytes).*2 (alloc_return es))*)
 (* (ir rip ↦ᵣ num base) ∗  
  (ir rsp ↦ᵣ num  (WordImpl.wplus  maddr w8_64)) ∗*)
  virtual_pointsto γ maddr base qm qp  ∗
 P_gasi_id γ m lsmap (delete entrypointer paddrs) ∗ 
               
  P_frame ∗ 
((⌜ v > 2⌝ -∗ children_v γa E v  (entrypointer ^+ natToWord 64 KERNBASE) )  ∗ (⌜v = 2 ⌝ -∗ children_v_bottom γa E v  (entrypointer ^+ natToWord 64 KERNBASE) ) ) )%I. 

   Check P_pte_get_next_table'_data.
  
   Lemma wpd_pte_get_next_table γ γa es s E  maddr m flagsmap lsmap paddrs flagslist   iv rav r8v r9v rbv allocv  entrypointer entry  rcv rdv rbpv rbpv8 rbpv16 rbpv24 rbpv32  rbpv40 rbpv48 rbpv56  base frombase   P_frame v qs qm  qp  q cr3val:
     wpd_def es s E (
         P_pte_get_next_table'_data γ γa   maddr  m  lsmap paddrs  entrypointer    rbpv  base v  qs qm  qp q  P_frame  ) cr3val -∗
       wpd_def (
        (ISingleton (push( push_reg64   rbp)));;
        (ISingleton (mov (mov_reg64_reg64   rbp rsp)));;
        (ISingleton (sub (arith_reg64_imm32 rsp (WordImpl.from_nat 32 32))));;
        (ISingleton (mov (mov_mem64_reg64 (addressing_offset (^~(natToWord 32 8)) rbp ) rdi)));;
        (*pte_t *next;
          // If not already present, try to allocate
          if (!entry->present) {
         *)
        (ISingleton  (mov (mov_reg64_mem64 rdi (addressing_offset (^~(natToWord 32 8)) rbp ))));;


        (*(ISingleton (mov (mov_reg64_mem64 rdi (addressing_base rdi))));;*)
        (ISingleton (mov (mov_reg64_reg64 r8 rdi )));;
        (ISingleton (mov (mov_reg64_mem64 rdi (addressing_base r8))));;
        
        (ISingleton  (Instructions.and  (arith_reg64_reg64 rdi r11)));;
        (ISingleton  (mov (mov_reg64_reg64   rax rdi)));;
        
        (ISingleton  (cmp (arith_reg64_reg64 rax r11)));; 
        (ISingleton (je (jccrel32  L_entry_present_off)));;
        (*
          // If      it shouldn't be or cannot be allocated, indicate failure
          pte_init(& next);
         *)
        (ISingleton  (mov (mov_reg64_mem64 rdi (addressing_offset ( ^~(natToWord 32 8)) rbp ))));;
        (* callq  0 <pte_init> *)
        (ISingleton (mov (mov_reg64_imm64 rbx  L_pte_init_func )));;
        (ISingleton (call (callind rbx )));;        
        (*
          // Update the entry to indicate that a new table has now been allocated.
          // Make it writable and user-accesible - if necessary, the lowest level
          // o  f page table can fix these access rights. Indicate the *physical*
          // add  ress of the newly allocated structure in pfn.
          entry->w     ritable = 1;
         *)
         
        (ISingleton (mov (mov_reg64_mem64 rdi  (addressing_offset (^~ (natToWord 32 8)) rbp ))));; 
        (ISingleton (mov (mov_reg64_mem64 rax (addressing_base rdi))));;
        (ISingleton (Instructions.and (arith_reg64_imm32 rax   consta)));;
        (ISingleton (Instructions.or  (arith_reg64_imm32 rax (natToWord 32 2))));; 
        (ISingleton (mov (mov_mem64_reg64 (addressing_base rdi) rax)));;
        (* entry->user_acc = 1;*)
        
        (ISingleton  (mov (mov_reg64_mem64 rax (addressing_offset (^~ (natToWord 32 8)) rbp ))));;  
        (ISingleton  (mov (mov_reg64_mem64 rdi (addressing_base rax))));;
        (*$0xfffffffffffffffb,%rdi*)
        (ISingleton  (Instructions.and (arith_reg64_imm32   rdi  constb )));; 
        (ISingleton  (Instructions.or (arith_reg64_imm32 rdi (natToWord 32 4))));;
        (ISingleton  (mov (mov_mem64_reg64  (addressing_base rax) rdi)));;

        (*    entry->present *)
        (ISingleton  (mov (mov_reg64_mem64 rax (addressing_offset ( ^~(natToWord 32 8)) rbp ))));;
        (ISingleton  (mov (mov_reg64_mem64 rdi (addressing_base rax))));;
        (ISingleton   (Instructions.and (arith_reg64_imm32 rdi conste)));;
        (ISingleton   (Instructions.or (arith_reg64_reg64 rdi r11)));;
        (ISingleton   (mov (mov_mem64_reg64 (addressing_base rax) rdi)));;

        

        (*    }
              uintptr_t next_phys_addr = PTE_PFN_TO_ADDR(entry->pfn);
         *)
        (ISingleton   (mov (mov_reg64_mem64 rax (addressing_offset (^~(natToWord 32 8)) rbp ))));;
        (*(ISingleton   (mov (mov_reg64_mem64 rax (addressing_base rax))));;*)
        (ISingleton   (mov (mov_reg64_mem64 r8 (addressing_base rax))));;
        (ISingleton   (mov (mov_reg64_reg64 rax r8)));;
    
        (ISingleton  (shr (shift_reg64_imm8 rax (WordImpl.from_nat 8 12))));;
        (ISingleton   (mov (mov_reg64_imm64  rcx constf)));;
        (ISingleton   (Instructions.and (arith_reg64_reg64 rax rcx)));;
        (ISingleton   (shl (shift_reg64_imm8 rax (natToWord 8 12))));; 
        (ISingleton   (mov (mov_mem64_reg64  (addressing_offset (^~ (natToWord 32 24)) rbp ) rax)));;
        (*    uintptr_t next_virt_addr = (uintptr_t) P2V(next_phys_addr);*)
        (ISingleton   (mov (mov_reg64_mem64 rax (addressing_offset (^~(natToWord 32 24)) rbp ))));; 
        (ISingleton   (mov (mov_reg64_imm64 rcx (natToWord 64 KERNBASE))));;
        (ISingleton   (add (arith_reg64_reg64 rax rcx)));;
        (ISingleton   (mov (mov_mem64_reg64 (addressing_offset (^~(natToWord 32 32 )) rbp ) rax )));;  
        (*   next = (pte_t* ) next_virt_addr;*)
        (ISingleton   (mov (mov_reg64_mem64 rax (addressing_offset (^~(natToWord 32 32)) rbp ))));; 
        (ISingleton   (mov (mov_mem64_reg64 (addressing_offset (^~ (natToWord 32 16)) rbp ) rax)));;
        
        (*    return next;*)
        (ISingleton   (mov (mov_reg64_mem64 rax (addressing_offset (^~ (natToWord 32 16)) rbp ) )));;
        (ISingleton   (add (arith_reg64_imm32 rsp (natToWord 32 32))));;
        (ISingleton (pop (pop_reg64 rbp ))) ;;
        (ISingleton ret);;es )
     
     s E ( P_pte_get_next_table  γ s E  γa es maddr    m flagsmap lsmap paddrs flagslist  iv rav r8v r9v rbv allocv  entrypointer entry  rcv rdv  rbpv rbpv8 rbpv16 rbpv24 rbpv32  rbpv40 rbpv48 rbpv56 base frombase (*nextpointer mv entry *) v qs qm qp q  P_frame   ) cr3val.
   Proof.
     
  iIntros "HPost".
     iIntros "%".

     iIntros "HP".

      iDestruct "HP" as "[Hcr3 HPgetptenexttable]".
     unfold P_pte_get_next_table.

     (*  Hallocreturn Hp2v Hallocpath  Hret *)
     
     
     (* Hrflags Hflagsauth Hflags Hrip Hrax Hr8 Hr9 Hzero Hone  Hrbx Hrcx Hrdx  Hrbp Hrsp  Hmentrypointer Hmnextpointer HPgasi HPframe HPost*)
     iDestruct "HPgetptenexttable" as "[HQ [Hventry [HMpointstonext [Hrflags [Hflagsauth [ Hflags [Hrip [Hrax [Hr8 [Hr9 [Hzero [Hone [Hrbx [Hrcx [Hrdx [Hrdi [Hrsi  [Hrbp [Hrsp  [Hp2v  [Hret [Hmaddr [Hfromaddr [Hrbp8 [Hrbp16 [Hrbp24 [Hrbp32  [Hrbp40 [Hrbp48 [Hrbp56  [HPgasi HPframe ]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]".
     unfold P_gasi_id.  iDestruct "HPgasi" as "[HMstableauth [Hflaginv Haspace_extended]]".
     iDestruct "Hflaginv" as "%".
     rename H0 into Hflagsinv.
     (*rename H0 into Hentryin.
     rename H1 into Hentrynextin.
     rename H2 into Hentrynextinvalid.*)
      unfold VirtMemImpl.address_minus in *.
           
      unfold WordImpl.wminus in *.
     iAssert (( Mstablemap_auth_v γ m ∗
                  is_addrspace_extended_id   m lsmap  (delete entrypointer  paddrs) (*(DfracOwn qp)*))cr3val)%I with "[HMstableauth Haspace_extended]"as "HPgasi".
     {
       iFrame.

     }
     

     
     
     iApply (wpd_push_reg64 γ _ _ _    m lsmap (delete entrypointer  paddrs) rbp iv _ _ _  P_frame  cr3val qm qp with "[HQ Hventry  HMpointstonext Hrflags  Hflagsauth Hflags Hrsi Hrdi Hrax Hr8 Hr9 Hzero Hone Hrbx Hrcx Hrdx  Hrbp8 Hrbp16 Hrbp24 Hrbp32   Hrbp40  Hrbp48  Hrbp56 Hmaddr     Hp2v   Hret  HPost ]").
     3:{
       iFrame.
       
     }
     2:{
       done.
     }
     iIntros "%".
     iIntros "[Hcr3 Hpost]".
     iDestruct "Hpost" as "[Hrip [Hrbp[ Hrsp[ Hfromaddr [HPgasi HPframe]]]]]".

     
                                    
    iApply (wpd_mov_reg64_reg64 _ _ _ rsp rbp  _ _  _ _  P_frame  cr3val with "[HQ Hventry  HMpointstonext Hrflags  Hflagsauth Hflags Hrsi Hrdi Hrax Hr8 Hr9  Hzero Hone  Hrbx Hrcx Hrdx  Hrbp8 Hrbp16 Hrbp24 Hrbp32  Hrbp40  Hrbp48   Hrbp56 Hfromaddr  Hmaddr   Hp2v   Hret  HPgasi HPost ]").
   3:{
     unfold P.
     iFrame.
   }
   2:{
     done.
   }
   iIntros "%".
   iIntros "[Hcr3 Hpost]".
   unfold P'.
   
   iDestruct "Hpost" as "[Hrip [Hrsp [Hrbp HPframe]]]".

   (*

 "HMpointsto Hrflags Hflagsauth Hflags Hrax Hr8 Hr9 Hzero Hone Hrbx Hrcx Hrdx Hfromaddr Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp36  Hireturn Hip2v Hip2vnext HPgasi HPost Hcr3 Hrip Hrsp Hrbp HPframe Hrsi Hrdi"

    *)

   
   iEval (unfold VirtMemImpl.address_minus; unfold WordImpl.wminus ;simpl) in "Hrsp".
   iEval (unfold VirtMemImpl.address_minus; unfold WordImpl.wminus ;simpl) in "Hrbp".
   
   iApply (wpd_sub_reg64_imm32 _ _ _ rsp flagslist   _ _  (natToWord 32 32)  cr3val   P_frame with "[HQ Hventry  HMpointstonext Hflagsauth Hflags Hrsi Hrdi Hrax Hr8 Hr9 Hzero Hone Hrbx Hrcx Hrdx Hrbp8 Hrbp16 Hrbp24 Hrbp32   Hrbp40  Hrbp48  Hrbp56 Hmaddr Hfromaddr     Hp2v   Hret  HPgasi HPost    Hrbp ]").
    3:{
      iFrame.
    }
    2:{
      done.
    }
    
    unfold wpd_def.
    iIntros "%".
    iIntros "HPostsub".

    iDestruct "HPostsub" as "[Hcr3 HPostsub]".
    iDestruct "HPostsub" as (flaglist') "[Hrip [Hrflags [Hzerocheck HPframe ]]]".
    
    iDestruct "Hzerocheck" as (wz bz) "[% Hrsp]".
    
    rename H3 into Hroverflowrsp.

     unfold  wpd_push_reg64.P_gasi_id.
     iDestruct "HPgasi" as "[HMstableauth Hiaddrspace_extended_id]".
     unfold is_addrspace_extended_id_flags.
     unfold  is_addrspace_extended_id.
     unfold addr_space_pickup_id_changed.
     iDestruct "Hiaddrspace_extended_id" as "[Hiaddrspace_flags HL4L1s]".
(*     iDestruct "Hiaddrspace_extended_id" as "[Hiaddrspace_flags [Haddrspace_pickup HL4L1s]]".*)

     iDestruct "Hiaddrspace_flags" as (γa') "[% [Hstableauth [Hdauth [% [#Hoverflow  Hrest]]]]]".
     iDestruct "Hoverflow" as "[#Hoverflow1 #Hoverflow2]".
     
     iAssert( ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝ ∗
              ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝)%I as "%";first by auto.

     rename H3 into Hmspacelookup.
     rename H4 into Hrng.
     rename H5 into Hovrflw.
     destruct Hovrflw as (Hovrflw1&Hovrflw2).
     specialize (Hovrflw1 (WordImpl.wminus maddr w8_64)  (^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32))) wz bz).
     specialize (Hovrflw1 Hroverflowrsp).
     rewrite Hovrflw1.
     
     iAssert (P_gasi_id γ m lsmap (delete entrypointer  paddrs) cr3val)%I with "[Hoverflow1 Hoverflow2 Hrest Hstableauth Hdauth HL4L1s   HMstableauth]" as "HPgasi".
     {
       iFrame.
       unfold addr_space_pickup_id_changed.
       iExists γa'.
       iFrame.
       
       iSplitR.
       {
         
       iPureIntro.
       done.
       }
       iSplitR.
       {
         
       iPureIntro.
       done.
       }
       iSplitR.
       {
         
       iPureIntro.
       done.
       }
       iFrame "Hoverflow1".
     }
     
   
     
    
    iApply (wpd_mov_vmem64_reg64_off _ _ _ _ rbp _ _ _  (^~ (natToWord 32 8) ) rdi _ _ (WordImpl.wminus maddr w8_64) _ cr3val _  _ P_frame with "[HQ Hventry HMpointstonext Hrflags Hflagsauth Hflags Hrax Hr8 Hr9 Hzero Hone Hrbx Hrcx Hrdx  Hfromaddr  Hrbp16 Hrbp24 Hrbp32  Hrbp40  Hrbp48  Hrbp56    Hp2v  Hmaddr Hret   HPost  Hrsp Hrsi ]").
    3:{
      unfold wpd_mov_vmem64_reg64_off.P.
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrdi".
      iFrame "Hrbp".
      
      iFrame "HPframe".
      unfold wnot.
      iFrame.
    }
    2:{
      done.
    }
    iIntros "%".
    iIntros "HPostrbpmov".
    iDestruct "HPostrbpmov" as "[Hcr3 HPostrbpmov]".
    unfold  wpd_mov_vmem64_reg64_off.P'.
    iDestruct "HPostrbpmov" as "[Hrip [Hrdi [Hrbp [Hrbp8 [HPgasi HPframe]]]]]".

    iApply (wpd_mov_reg64_vmem64_off_rx  _ _ _ _ rbp _ _ _ ( ^~(natToWord 32 8) ) rdi _ _ (WordImpl.wminus maddr w8_64) _ cr3val P_frame _ _  with
        "[HQ Hventry  HMpointstonext Hrflags Hflagsauth Hflags Hrax Hr8 Hr9 Hzero Hone Hrbx Hrcx Hrdx Hfromaddr Hrbp32 Hrbp16 Hrbp24   Hrbp40  Hrbp48  Hrbp56    Hp2v   Hret Hmaddr HPost  Hrsp   Hrsi ]").
    3:{
      unfold wpd_mov_reg64_vmem64_off.P.
      iFrame "Hrbp".
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrdi".
      iFrame "Hrbp8".
      iFrame "HPframe".
      iFrame "HPgasi".
    }
    2:{
      done.
    }
    iIntros "%".
    iIntros "HPostrbpmov".
    iDestruct "HPostrbpmov" as "[Hcr3 HPostrbpmov]".
    unfold   wpd_mov_reg64_vmem64_off.P'.
    iDestruct "HPostrbpmov" as "[Hrip [Hrdi [Hrbp [Hrbp8 [HPgasi HPframe]]]]]".

    Check wpd_mov_reg64_reg64.
    iApply (wpd_mov_reg64_reg64  _ _ _  _ _  _ _ _  _ P_frame cr3val
             with "[HQ Hventry  HMpointstonext  Hrflags Hflagsauth Hflags Hrax  Hr9 Hzero Hone Hrbx Hrcx Hrdx Hfromaddr Hrbp8 Hrbp16 Hrbp24 Hrbp32  Hrbp40 Hrbp48   Hrbp56    Hp2v   Hret Hmaddr HPgasi HPost   Hrsp Hrbp  Hrsi  ]").
    3:{
      unfold  wpd_mov_reg64_reg64.P.
      iFrame.
      
    }
    2:{

      done.
    }
    iIntros "%".
    iIntros "Hposttemp".
    iDestruct "Hposttemp" as "[Hcr3 Hposttemp]".
    unfold wpd_mov_reg64_reg64.P'.
    iDestruct "Hposttemp" as "[Hrip [Hrdi [Hr8 HPframe]]]".

    unfold wpd_mov_reg64_vmem64_off.P_gasi_id.

    iDestruct "Hventry" as "[  Hidmapsto [Hventry [Hexistsid  %]]]".
    rename H6 into Hventryvalid.
    
    iApply (wpd_mov_reg64_ptemem64_base_id  _ _  _ _  r8   _ _ _  rdi _ _ _ _ _ P_frame cr3val qm  qs qp with "[HQ Hidmapsto Hexistsid HMpointstonext Hrflags Hflagsauth Hflags Hrax  Hr9 Hzero Hone Hrbx Hrcx Hrdx Hfromaddr Hrbp8 Hrbp16 Hrbp24 Hrbp32  Hrbp40 Hrbp48  Hrbp56 Hmaddr   Hp2v   Hret   HPost   Hrsp Hrbp  Hrsi ]").
    3:{

      unfold Pid.
      iFrame "Hrip".
      iFrame "Hcr3".
      iFrame "Hrdi".
      iFrame "HPgasi".
      iFrame "Hr8".
      iFrame "HPframe".

     
(*      iEval (rewrite  (lovely_simpl entrypointer)) in "Hventry".*)
      
      iFrame "Hventry".

      
      }
      2:{
        done.
      }
    iIntros "%".
    iIntros "[Hcr3 Hpostentry]".
    unfold P'id.
    iDestruct "Hpostentry" as "[Hrip [Hrid [Hr8 [Hventry [HPgasi HPframe]]]]]".
    iDestruct "Hrip" as "[Hrip1 | Hrip2]".
    {
      iDestruct "Hrip1" as "[% Hrip]".
      destruct H7 as (Hrip1&Hrip2&Hrip3&Hrip4&Hrip5&Hrip6&Hrip7&Hrip8&Hrip9&Hrip10&Hrip11&Hrip12).
      destruct  Hrip7.
      done.
    }
    iDestruct "Hrip2" as "[% Hrip]".
    
    rename H7 into Hr8not.

(*      "Hrflags Hflagsauth Hflags Hrax Hr9 Hzero Hone Hrbx Hrcx Hrdx Hfromaddr Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp36  Hireturn Hip2v Hip2vnext HPost Hrsp Hrbp Hrsi Hcr3 Hrip Hrid Hr8 Hventry HPgasi"*)

                                                               
    iApply ( wpd_and_reg64_reg64 _ _ _ _ _ _ _ _ _  cr3val   P_frame with "[HQ Hidmapsto Hexistsid HMpointstonext Hflagsauth Hflags Hrax Hr9 Hzero  Hrbx Hrcx Hrdx Hfromaddr Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48  Hrbp56    Hp2v   Hret Hmaddr  HPost Hrsp Hrbp Hrsi    Hr8 Hventry HPgasi]").
   3:{
     iFrame.
   }
   2:{
     done.
   }
   iIntros "%".
   iIntros "[Hcr3 Hpost]".

   iDestruct "Hpost" as (flaglistentrypresentcheckandr8) "[Hrip [Hone [Hrflags [Hrdi HPframe]]]]".
  
 
   
   iApply (wpd_mov_reg64_reg64 _ _ _ rdi rax  _ _ _ _  P_frame  cr3val with "[HQ Hidmapsto Hexistsid HMpointstonext Hrflags Hflagsauth Hflags  Hr9 Hzero Hone Hrbx Hrcx Hrdx Hfromaddr Hrbp8 Hrbp16 Hrbp24 Hrbp32  Hrbp40 Hrbp48  Hrbp56    Hp2v   Hret Hmaddr  HPost Hrsp Hrbp Hrsi  Hr8 Hventry HPgasi]").
   3:{
     unfold P.
     iFrame.
   }
   2:{
     done.
   }
   iIntros "%".
   iIntros "[Hcr3 Hpost]".
   unfold P'.
   
   iDestruct "Hpost" as "[Hrip [Hrdi [Hrax HPframe]]]".

   
   unfold Pflags_random.
   iDestruct "Hflags" as  (bzf bof  bpf  bsf)  "[Hzf [Hof [Hpf Hsf]]]".
   iApply (wpd_cmp_reg64_reg64 _ _ _ _   _  _  _ _ _ _   _ P_frame

            with "[HQ Hidmapsto Hexistsid HMpointstonext  Hsf Hof Hpf   Hr9 Hzero  Hrbx Hrcx Hrdx Hfromaddr Hrbp8 Hrbp16 Hrbp24 Hrbp32  Hrbp40 Hrbp48  Hrbp56    Hp2v   Hret  HPost Hrsp Hrbp Hrsi Hmaddr   Hrdi Hr8 Hventry HPgasi ]").
   3:{
     iFrame.
     iExists bzf.
     iFrame.
   }
   2:{
     done.
   }


   
   iIntros "%".
   iIntros "[Hcr3 Hpost]".
   iDestruct "Hpost" as (flagslistmcp) "Hpost".
   
   iDestruct "Hpost" as "[Hrip [Hr11 [Hrflags  [Hrax [Hrflag HPframe]]]]]".
   
   iDestruct "Hrflag" as "[Hzfnotset | Hzfset]".

   
   {
     iDestruct "Hzfnotset" as "[% [ %[Hflagsauth Hzf]]]".
     rename H10 into Hcmpcond.
     rename H11 into Hzflookup.
     iDestruct (exploit_flag_mapsto_non_drop_v (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflagsauth") as "Hzflookup".
     iSpecialize ("Hzflookup" with "Hzf").
     iDestruct "Hzflookup" as "[% [Hflagsauth Hzf]]".
     rename H10 into Hzflookup'.
     
     (** *zero flag is set *)
   set halfqp := (qm/2)%Qp.
     set dfrachalf := (DfracOwn halfqp).
   set P :=
       (

         (∀ P_frame  ,
        (PHoldsAtTarget γ (alloc_return es) s E
           ( pte_initialize_verbose.P'_data γ γa  flagsmap   m lsmap (delete entrypointer paddrs)  (WordImpl.wminus maddr w8_64)
                               (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32) ))
                               base  (entrypointer ^+ (natToWord 64 KERNBASE)) entrypointer entry v qm qs qp q P_frame  
           )
                  L_pte_init_func  (pte_init_addr iv)  qm qp rbx m lsmap (delete entrypointer paddrs)
                        (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)) )) ) ∗ 
         Mstable_ptsto_v γ γa qm ∗
           (SF ↦f bsf) ∗
           (OF ↦f bof) ∗
           (PF ↦f bpf) ∗
           (ir r9 ↦ᵣ num r9v) ∗
           (ir r10 ↦ᵣ num (wzero 64)) ∗
           (ir rbx ↦ᵣ num rbv) ∗
           (ir rcx ↦ᵣ num rcv) ∗
           (ir rdx ↦ᵣ num rdv) ∗
           virtual_pointsto γ (WordImpl.wminus maddr w8_64) rbpv qm qp ∗
           virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 8) )) (entrypointer ^+ natToWord 64 KERNBASE) qm qp ∗
           virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16) )) rbpv16 qm qp ∗
           virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 24) )) rbpv24 qm qp ∗
           virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32) )) rbpv32 qm qp ∗
           virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 40) )) rbpv40 qm qp ∗
           virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 48) )) rbpv48 qm qp ∗
           virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 56) )) rbpv56 qm qp ∗
           virtual_pointsto γ maddr base qm qp ∗
           (∃ (es0 : iexpr) (bytes : gmap nat (word 8)) (v0 : word 8), ⌜bytes !! 0 = Some v0⌝ ∗ PBytesAt γ base bytes ∗ PInstr (map_to_list bytes).*2 es0) ∗
          (* (∃ (bytes : gmap nat (word 8)) (vp2v : word 8),
               PBytesAt γ L_pte_init_func  bytes ∗ ⌜bytes !! 0 = Some vp2v⌝ ∗ PInstr (map_to_list bytes).*2 (alloc_return es)) ∗*)
           
           
           
         (*  (∃ (es0 : iexpr) (bytes : gmap nat (word 8)) (v0 : word 8), ⌜bytes !! 0 = Some v0⌝ ∗ PBytesAt γ base bytes ∗ PInstr (map_to_list bytes).*2 es0) ∗*)
           ( PTrue -∗
            wpd_def es s E
             (  P_pte_get_next_table'_data  γ γa   maddr  m  lsmap paddrs  entrypointer    rbpv  base v  qs qm  qp q P_frame ))∗ 
           
           (ir rsp ↦ᵣ num (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)))) ∗ 
           (ir rbp ↦ᵣ num (WordImpl.wminus maddr w8_64)) ∗
           (ir rsi ↦ᵣ num allocv) ∗
           (ir rdi ↦ᵣ num (entry ^& wone 64)) ∗
           (ir r8 ↦ᵣ num (entrypointer ^+ (natToWord 64 KERNBASE))) ∗
           (directtable_ptsto_v γa entrypointer v 1%Qp  ∗ pte_pointsto_qm_qs_qp γ (entrypointer ^+ (natToWord 64 KERNBASE)) entrypointer  entry qp qs qm ∗
              ((⌜ v >2⌝ -∗ children γa v entry  (entrypointer ^+ (natToWord 64 KERNBASE)))  ∗
                 (⌜v =2  ⌝ -∗ children_bottom γa v entry  (entrypointer ^+ (natToWord 64 KERNBASE)) ))) ∗
           
           (ir r11 ↦ᵣ num (wone 64)) ∗
           (ir rax ↦ᵣ num ( entry ^& wone 64)) ∗
           P_frame 
           
       )%I.
                                          
     
   
     set currentiv :=(WordImpl.wplus
                    (WordImpl.wplus
                       (WordImpl.wplus
                          (WordImpl.wplus
                             (WordImpl.wplus
                                (WordImpl.wplus
                                   (WordImpl.wplus
                                      (WordImpl.wplus
                                         (WordImpl.wplus
                                            (WordImpl.wplus iv
                                               (WordImpl.from_nat 64 3))
                                            WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1)
                                         (WordImpl.from_nat 64 7))
                                      (WordImpl.from_nat 64 7))
                                   (WordImpl.from_nat 64 7))
                                WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1)
                             (WordImpl.from_nat 64 3)) (WordImpl.from_nat 64 3))
                       WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1)
                    (WordImpl.from_nat 64 3)) .
     
   iApply  ( wpd_je_rel32
                γ E (alloc_path es (*iv*))     s
                L_entry_present_off 
                currentiv
                        
                cr3val P m flagslistmcp  flagsmap 0 lsmap (delete entrypointer paddrs)
                 
 with
              "[]").    
      3:{

        unfold Pjmp.
        unfold Pirp.

        iFrame "Hcr3".
        unfold P.
      
        iSplitR "Hrip Hrflags Hflagsauth Hzf Hp2v HPgasi". 
        {
          iFrame "HQ".
          iSplitL "HMpointstonext".
          {
            iFrame "HMpointstonext".
          }
          iSplitL "Hsf".
          {
            iFrame "Hsf".
          }
          iSplitL "Hof".
          {
            iFrame "Hof".
          }
          iSplitL "Hpf".
          {
            iFrame "Hpf".
          }
          iSplitL "Hr9".
          {
            iFrame "Hr9".
          }
          iSplitL "Hzero".
          {
            iFrame "Hzero".
          }
          iSplitL "Hrbx".
          {
            iFrame "Hrbx".
          }
          iSplitL "Hrcx".
          {
            iFrame "Hrcx".
          }
          iSplitL "Hrdx".
          {
            iFrame "Hrdx".
          }
          
          
          (*
            iFrame "Hrax".
        iFrame "Hr9".
        iFrame "Hzero".
        iFrame "Hrbx".
        iFrame "Hrcx".
        iFrame "Hrdx".
        iFrame "Hrbp".
        iFrame "Hrsp".
        iFrame "Hr8".
        *)
          iSplitL "Hfromaddr".
          {
            iFrame "Hfromaddr".
          }
          iSplitL "Hrbp8".
          {
            iFrame "Hrbp8".
          }
          iSplitL "Hrbp16".
          {
            iFrame "Hrbp16".
          }

          iSplitL "Hrbp24".
          {
            iFrame "Hrbp24".
          }

          iSplitL "Hrbp32".
          {
            iFrame "Hrbp32".
          }

          iSplitL "Hrbp40".
          {
            iFrame "Hrbp40".
          }
          iSplitL "Hrbp48".
          {
            iFrame "Hrbp48".
          }
          
          iSplitL "Hrbp56".
          {
            iFrame "Hrbp56".
          }
          iSplitL "Hmaddr".
          {
            iFrame "Hmaddr".
          }
          iSplitL "Hret".
          {
            iFrame "Hret".
          }
          iSplitL "HPost ".
          {
            iFrame "HPost".
            done.
          }
          iSplitL "Hrsp".
          {
            iFrame "Hrsp".
          }
          iSplitL "Hrbp".
          {
            iFrame "Hrbp".
            }
              
                         
          iSplitL "Hrsi".
          {
            iFrame "Hrsi".
          }
          iSplitL "Hrdi".
          {
            iFrame "Hrdi".
          }

          iSplitL "Hr8".
          {
            iFrame "Hr8".
          }
          
              
            
          iSplitL "Hidmapsto Hventry Hexistsid".
          {
            iFrame "Hidmapsto".
            
            iFrame "Hexistsid".
            iFrame "Hventry".
          }
          iSplitL "Hr11".
          {
            iFrame "Hr11".
          }
          iFrame "HPframe".
          iFrame "Hrax".
          
          
        }
        iSplitL "Hrip".
        {
          iFrame "Hrip".
        }
        iSplitL "Hrflags".
        {
          iFrame "Hrflags".
        }

        iSplitL "Hflagsauth".
        {
          iFrame "Hflagsauth".
        }
        iSplitL "Hzf".
        {
          iFrame "Hzf".
        }
        
        

        
        iSplitL "HPgasi".
        {
          unfold  wpd_mov_reg64_vmem64_base.P_gasi_id.
          unfold  wpd_jmp_je32.P_gasi_id.

          iDestruct "HPgasi" as "[Hgasiauthsmap Haspace]".
          iFrame "Hgasiauthsmap".
          unfold  is_addrspace_extended_id_flags.
          iSplitR.
          {
            iPureIntro.
            done.
          }
          unfold is_addrspace_extended_id.
          iFrame.
        }

          iDestruct  "Hp2v" as (bytesp2v vp2v) "Hp2v".
          iExists (p2v es).
          iExists bytesp2v.
          iExists vp2v.
          iDestruct "Hp2v" as "[HPbytesatP2V [% HPinstrP2V]]".
          
          iSplitR.
          {
            iPureIntro.
            done.
          }
          iFrame "HPinstrP2V".
          
          iSplitR.
          2:{
            iFrame "HPbytesatP2V".
          }
          
          iIntros "%".
          unfold wpd_def.
          
          iIntros "%".
          iIntros "[Hcr3 Hp2vpost]".
          iDestruct "Hp2vpost" as "[HP [Hrip [Hrflags [Hflagsauth [Hzf HPgasi]]]]]".          
          iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=1]> flagsmap) ZF (DfracOwn 1) 1 with "Hflagsauth") as "Hzflookup".
          iSpecialize ("Hzflookup" with "Hzf").
          iDestruct "Hzflookup" as "[% [Hflagsmapauth Hflagzf]]".
          specialize (Hflagsinv (<[ZF:=1]>flagsmap)).
          specialize (Hflagsinv (<[ZF:=0]>flagsmap)).
          specialize (Hflagsinv flagslistmcp).
          specialize (Hflagsinv ZF).
        
        destruct Hflagsinv as (Hflagsinvtrue & Hflagsinvfalse).
        
        assert( flags_set_contains flagslistmcp ZF = false) as Hcontainsfalse.
        {
          apply Hflagsinvfalse.
          done.
        }

        assert( flags_set_contains flagslistmcp ZF = true) as Hcontainstrue.
        {
          apply Hflagsinvtrue.
          done.
        }
        
        rewrite Hcontainsfalse in Hcontainstrue.
        inversion Hcontainstrue.
      }
      2:{
        done.
      }
   
     unfold alloc_path.
     unfold P.
     
      unfold P.
      iIntros "%".
      unfold wpd_def.
      

      
      iIntros "[Hcr3 Hpostjmp]".
      unfold Pjmpf.
      iDestruct "Hpostjmp" as "[HP [Hflags [Hrip [Hrflags HPgasi]]]]".

      iDestruct "HP" as " [HQ [HMspacepointstonext [Hsf [Hof [Hpf [Hr9 [Hr10 [Hrbx [Hrcx [Hrdx
                       [frombase [Hrbp8 [Hrbp16 [Hrbp24 [Hrbp32 [ Hrbp40 [Hrbp48 [Hrbp56 [Hmaddr
               [ Hret  [Hpost  [Hrsp [Hrbp [Hrsi [Hrdi   [Hr8 [Hventry [Hone[ Hrax HPframe]]]]]]]]]]]]]]]]]]]]]]]]]]]]]".

      (*
  Hcr3  HMspacepointstonext Hzf Hsf Hof Hpf Hr9 Hr10 Hrbx Hrcx Hrdx frombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56   Hireturn Hret Hpost Hrsp Hrbp Hrsi Hrdi Hr8 Hventry Hone Hrax HPframe Hflags Hrip Hrflags HPgasi

       *)
      

      iApply (wpd_mov_reg64_vmem64_off_rx _ _ _ _ rbp _ _ _ (^~ (natToWord 32 8) ) rdi _ _ (WordImpl.wminus maddr w8_64) _ cr3val P_frame _ _  with
     "[   HQ  HMspacepointstonext  Hsf Hof Hpf Hr9 Hr10 Hrbx Hrcx Hrdx frombase  Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hmaddr    Hret Hpost Hrsp  Hrsi  Hr8 Hventry Hone Hrax  Hflags  Hrflags ]"
               ).
    3:{
      unfold wpd_mov_reg64_vmem64_off.P.
      iFrame "Hrbp".
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrdi".
      iFrame "Hrbp8".
      iFrame "HPframe".
      unfold wpd_mov_reg64_vmem64_off.P_gasi_id.
      unfold  wpd_jmp_je32.P_gasi_id.
       iDestruct "HPgasi" as "[HMstable [Hflags Hrest]]".
       iFrame "HMstable".
       unfold is_addrspace_extended_id.
          iFrame "Hrest".
    }
    2:{
      done.
    }
    iIntros "%".
    iIntros "HPostrbpmov".
    iDestruct "HPostrbpmov" as "[Hcr3 HPostrbpmov]".
    unfold   wpd_mov_reg64_vmem64_off.P'.
    iDestruct "HPostrbpmov" as "[Hrip [Hrdi [Hrbp [Hrbp8 [HPgasi HPframe]]]]]".
    

    (*     Hcr3 Hsf Hof Hpf Hr9 Hr10 Hrbx Hrcx Hrdx frombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp36  HPytesAt  Hpost Hrsp Hrbp Hrsi Hrdi Hr8 Hventry Hone Hrax HPframe Hflags Hrip Hrflags HPgasi*)

  iApply (wpd_mov_reg64_imm64 _ _ _ _ _ _    _ P_frame  with
            "[HQ HMspacepointstonext  Hsf Hof Hpf Hr9 Hr10  Hrcx Hrdx frombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56    Hret Hpost Hrsp Hrbp Hrsi Hrdi Hr8 Hventry Hone Hrax  Hmaddr Hflags  Hrflags HPgasi ]").
   3:{
     iFrame.
   }
   2:{
     done.
   }
   iIntros "%". 
   iIntros "[Hcr3 Hpostrbx]".

   iDestruct "Hpostrbx" as "[Hrip [Hrbx HPframe]]".
   

     (** *now we have to open the invariant to get the proper word values out of NOverflows *)
     (*
     iAssert( ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝ ∗
              ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝)%I as "%";first by auto.
     
     destruct H13 as (H201&H202).
     specialize (H201 (WordImpl.wminus maddr w8_64) (^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 16))) wz' bz').
     specialize (H201 Hoverflowrdi).
     rewrite H201.
*)

     
     

     (*
 HMspacepointstonext    Hr9 Hr10 Hrcx Hrdx frombase Hrbp8 Hrbp16 Hrbp24   HPytesAt  Hpost   Hrsi  Hr8 Hventry Hone   Hret      
     *)


     set Pf:=

       (
      (*   (∀ (P_frame0 : vProp Σ) (flagslistcmp : flags_set) (bsf0 bof0 bpf0 : nat),
            PHoldsAtTarget (alloc_return es) s E (post maddr base qm qp rbpv32 rbpv56 nextpaddr flagsmap flagslistcmp bsf0 bof0 bpf0 P_frame0)
              L_pte_init_func (call_pte_at_iv iv) qm qp rbx m lsmap (delete root paddrs)
              (maddr ^- w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)))) ∗ *)
         Mstable_ptsto_v γ  γa qm ∗
           (ir r9 ↦ᵣ num r9v) ∗
           (ir r10 ↦ᵣ num (wzero 64)) ∗
           virtual_pointsto γ (WordImpl.wminus maddr w8_64) rbpv qm qp ∗
           virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 8))) (entrypointer ^+ (natToWord 64 KERNBASE)) qm qp ∗
           virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16)) ) rbpv16  qm qp ∗
           virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 24))) rbpv24 qm qp ∗
           virtual_pointsto γ maddr base qm qp ∗
           
           
          ( PTrue -∗
            wpd_def es s E
            (  P_pte_get_next_table'_data  γ γa   maddr  m  lsmap paddrs   entrypointer    rbpv  base v qs qm  qp q P_frame ))∗
          
           (ir rsi ↦ᵣ num allocv) ∗
           (ir r8 ↦ᵣ num (entrypointer ^+ (natToWord 64 KERNBASE))) ∗

           (ir r11 ↦ᵣ num (wone 64))  ∗
          ( (⌜ v > 2⌝ -∗ (children γa v entry (entrypointer ^+ (natToWord 64 KERNBASE)))) ∗ (⌜ v = 2⌝ -∗ (children_bottom γa v entry (entrypointer ^+ (natToWord 64 KERNBASE)))))
                      )%I.
     
     set pre := (
                 
                 Pf ∗ 
                   ((SF ↦f bsf) ∗ 
                      (OF ↦f bof) ∗
                      (PF ↦f bpf) ∗
                      
                      virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32) )) rbpv32 qm qp ∗
                      (*  virtual_pointsto (WordImpl.wminus maddr w8_64 ^+ WordImpl.concat (WordImpl.zero 32) (wnot (natToWord 32 40) )) rbpv40 qp ∗*)
                      virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48) )) rbpv48 qm qp ∗
                      virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 56) )) rbpv56 qm qp ∗
                      
                      (ir rbp ↦ᵣ num (WordImpl.wminus maddr w8_64)) ∗ (* (ir rsp ↦ᵣ num (maddr ^- w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)))) ∗ *)
                      
                      (ir rdi ↦ᵣ num (entrypointer ^+ natToWord 64 KERNBASE)) ∗

                      
                      (ir rax ↦ᵣ num (entry ^& wone 64)) ∗
                      (ir rcx ↦ᵣ num rcv) ∗
                      (ir rdx ↦ᵣ num rdv) ∗

                      (gen_flag_interp_v (<[ZF:=0]> flagsmap) ∗ ZF ↦f 0 ∗ ⌜flags_set_contains flagslistmcp ZF = false⌝) ∗
                      (fl rflags ↦ᵣ flg flagslistmcp) ∗
                      (directtable_ptsto_v γa entrypointer v 1%Qp ∗
                        pte_pointsto_qm_qs_qp γ (entrypointer ^+ (natToWord 64 KERNBASE)) entrypointer  entry qp qs qm 
                          
                      ) ∗
                      P_frame 
               ))%I.
     
   set ivbeforecall := (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus currentiv (WordImpl.from_nat 64 5)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 11)).
   (** *returned resources *)
  (*

       rip -> (WordImpl.wplus
                    (WordImpl.wplus
                       (WordImpl.wplus (WordImpl.wplus currentiv (WordImpl.from_nat 64 5))
                          WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1)
                       (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 11))

      (keep rsp restored by ret on the callee)
      rbx -> target_label                                               
      
      (ir rsp ↦ᵣ num (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32))))
      

   *)
   set frame_to_call := (Pf ∗ P_frame)%I.


   set post :=  
     (
       pte_initialize_verbose.P'_data γ γa  flagsmap   m lsmap (delete entrypointer paddrs) (WordImpl.wminus maddr w8_64)
         (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32) ))
         base  (entrypointer ^+ (natToWord 64 KERNBASE))  entrypointer entry v qm qs qp q frame_to_call
     )%I.
   
   (*iSpecialize ("HPCodeAtPteInit" $! post).*)
   (** * frame:  Hr9 Hr10 Hrcx Hrdx frombase  Hrbp16 Hrbp24    Hrbp8 Hpost Hrsi Hr8 Hone *)
   

   (*
       pte_get_next_table.post_initialize γ γa m lsmap (delete entrypointer paddrs)maddr base v qs qm qp rbpv32 rbpv56 entrypointer flagsmap flagslistmcp bsf bof bpf frame_to_call
(maddr ^- w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)))
    *)
   (*
    HMspacepointstonext Hzf Hsf Hof Hpf Hr9 Hr10 Hrcx Hrdx frombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56   Hret Hpost Hrsp Hrbp Hrsi Hrdi Hr8 Hventry Hone Hrax Hmaddr Hflags Hrflags HPgasi Hcr3 Hrip Hrbx HPframe

    *)




   
   iDestruct "Hventry" as "[Hventry Hptes4]".
   iApply (wpd_call_ind  _ _ _   _ m lsmap (delete entrypointer paddrs) rbx _ _ _ _ pre post  cr3val qm qp
                         
            with "[ Hret  ]").

     
   3:{
     
      unfold wpd_def.
      unfold Pcallind.
      unfold pre.
      
      unfold P'callind.
      unfold P'callind.
      iSpecialize ("HQ" $! frame_to_call ).
      iSplitL "Hcr3".
      {
        iFrame "Hcr3".
      }
      unfold Pf.
      iSplitR "HQ HPgasi Hrbx Hrip Hrsp Hrbp40  ".

      2:{
        iSplitL "Hrbx".
        {
          iFrame "Hrbx".
        }
        iSplitL "Hrip".
        {
          iFrame "Hrip".
        }
        iSplitL "Hrsp".
        {
          iFrame "Hrsp".
        }
        iSplitL "Hrbp40".
        {
          iEval (rewrite <-(minus_40 maddr)) in "Hrbp40".

           iFrame "Hrbp40".
        }
               iSplitL " HPgasi ".
      {

        
           unfold wpd_jmp_je32.P_gasi_id.
          unfold  wpd_call_ind.P_gasi_id.
          unfold is_addrspace_extended_id_flags.
          iDestruct "HPgasi" as "[HMstable [Hflags Hrest]]".
          
          unfold P'callind.
          iFrame "Hflags".
          iFrame "Hrest".
          iFrame "HMstable".
      }
      unfold alloc_return.
      unfold ivbeforecall.
      unfold pte_init_addr.
      unfold call_pte_at_iv.
      unfold currentiv.
      unfold frame_to_call.
      unfold Pf.
      unfold post.
      iFrame "HQ".
      }
      
     
      iFrame "HMspacepointstonext".
      iDestruct "Hflags" as "[Hflags [Hzf %]]".
      rename H13 into Hcontainszffalse.
      iDestruct "Hptes4" as "[Hpte4 Hchildren]".
      
      iSplitL "Hchildren Hr10 Hr9 Hr8 frombase Hmaddr Hrbp8 Hrbp16 Hrbp24 Hpost Hrsi Hone".
      {
        iSplitL "Hr9".
        {
          iFrame "Hr9".
        }
        iSplitL "Hr10".
        {
          iFrame "Hr10".
        }
        
        iSplitL "frombase".
        {
          iFrame "frombase".
        }
        iSplitL "Hrbp8".
        {
          iFrame "Hrbp8".
        }
        iSplitL "Hrbp16".
        {
          iFrame "Hrbp16".
        }
        iSplitL "Hrbp24".
        {
          iFrame "Hrbp24".
        }
        iSplitL "Hmaddr".
        {
          iFrame "Hmaddr".
        }
        iSplitL "Hpost".
        {
          iFrame "Hpost".
        }
        iSplitL "Hrsi".
        {
          iFrame "Hrsi".
        }
         iSplitL "Hr8".
        {
          iFrame "Hr8".
        }
         iSplitL "Hone".
        {
          iFrame "Hone".
        }
        iFrame "Hchildren".
      }
      iSplitL "Hsf".
      {
        
        iFrame "Hsf".
      }
      iSplitL "Hof".
      {
        iFrame "Hof".
      }
      iSplitL "Hpf".
      {
        iFrame "Hpf".
      }
      iSplitL "Hrbp32".
      {
        iFrame "Hrbp32".
      }
      iSplitL "Hrbp48".
      {
        iFrame "Hrbp48".
      }
      iSplitL "Hrbp56".
      {
        iFrame "Hrbp56".
      }
      iSplitL "Hrbp".
      {
        iFrame "Hrbp".
      }
      iSplitL "Hrdi".
      {
        iFrame "Hrdi".
      }
      iSplitL "Hrax".
      {
        iFrame "Hrax".
      }
      iSplitL "Hrcx".
      {
        iFrame "Hrcx".
      }
      iSplitL "Hrdx".
      {
        iFrame "Hrdx".
      }
      iSplitL "Hflags Hzf".
      {
        iFrame "Hflags".
        iFrame "Hzf".
        iPureIntro.
        done.
      }
      iSplitL "Hrflags".
      {
        iFrame "Hrflags".
      }
      iSplitL "Hventry Hpte4".
      {
        iFrame "Hventry".
        iFrame "Hpte4".
      }
      iFrame "HPframe". 
   }
          
      2:{
        done.
      }
      
      
      
      iIntros "%".
      
      unfold wpd_def.
        
        
       iIntros "[Hcr3 HPost]".
       unfold P'callindPost.

       
       iDestruct "HPost" as "[HPf [ Hrbx [Hrip Hrsp]]]".
       unfold pre.

       unfold post.
       unfold P'.
       iDestruct "HPf" as (nextpaddr flaglistpostcall rcvpostcall rdvpostcall) "[Hidmapsto HPost]".
       unfold Pf.
       unfold frame_to_call.
       unfold Pf.

       
       iDestruct "HPost" as "[Hpte4  [Hrbp40  [Hptes [Hflagsauth [Hflags [Hrflags [Hrbp [Hrbp48 [Hrbp56 [Hrax [Hrcx [Hrdx [Hrdi [Hrbp32 [HPgasi  HPframe]]]]]]]]]]]]]]]".


       
             
       (*rename H17 into Hnextpaddrlookup.*)
       unfold frame_to_call.
       iDestruct "HPframe" as "[HPf HPframe]".
       
       iDestruct "HPf" as "[HMspacepointstonext [Hr9 [Hr10 [frombase [Hrbp8 [Hrbp16 [Hrbp24 [Hmaddr  [Hpost [ Hrsi [Hr8  [Hone Hptes4 ]]]]]]]]]]]]".
         
(*
        Hcr3 Hidmapsto Hpte4 Hptes Hflagsauth Hflags Hrflags Hrbp Hrbp56 Hrax Hrcx Hrdx Hrdi Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4 HPframe Hrbx Hrip Hrsp Hrbp40 HPgasi
 *)
       
        iApply (wpd_mov_reg64_vmem64_off_rx  _ _ _ _ rbp m lsmap _ (^~ (WordImpl.from_nat 32 8) )  rdi _ _  _ _  cr3val  P_frame
                 with "[   Hidmapsto Hpte4 Hptes Hflagsauth Hflags Hrflags   Hrbp56 Hrax Hrcx Hrdx Hrbp48  Hrbp32 HMspacepointstonext Hr9 Hr10 frombase  Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx  Hrsp Hrbp40 Hret  
     ]").
        3:{
          unfold  wpd_mov_reg64_vmem64_off.P.
          
          iFrame "Hrbp8".
          iFrame "Hcr3".
          iFrame "Hrip".
          iFrame "Hrdi".
          iFrame "Hrbp".
          iFrame "HPframe".

          unfold is_addrspace_extended_id_flags.
          iDestruct "HPgasi" as "[HMstable [Hflags Hrest]]".
          
          unfold P'callind.
          iFrame "HMstable".
          iFrame "Hrest".
          iFrame "Hflags".
      }
      2:{
        done.
      }
      
      iIntros "%". 
      iIntros "[Hcr3 Hpost']".
      unfold wpd_mov_reg64_vmem64_off.P'.
      iDestruct "Hpost'" as "[Hrip [Hrdi [Hrbp [Hrbp8 [HPgasi HPframe]]]]]".
      

      iApply (wpd_mov_reg64_ptemem64_base_id
               _ _ _ _  _ _ _  _ _ _ _ _ _ _ P_frame cr3val   qm  qs 1
               with "[    Hidmapsto  Hptes Hflagsauth Hflags Hrflags Hrbp Hrbp48 Hrbp56 Hrcx Hrdx  Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx  Hrsp Hrbp40 Hret  

          ]").
      3:{
        
        unfold wpd_mov_reg64_ptemem64.Pid.
        iFrame "Hpte4".
        
        iFrame "HPgasi".
        iFrame "HPframe".
        iFrame "Hrax".
        iFrame "Hrdi".
        iFrame.

       }
       2:{
         done.
       }
       iIntros "%".
       iIntros "[Hcr3 Hpostmovreg]".
       
       unfold wpd_mov_reg64_vmem64_base.P'.
       iDestruct "Hpostmovreg" as "[Hrip [Hrax [Hrdi [Hventry [HPgasi HPframe]]]]]".
       
       destruct Hventryvalid  eqn:Hcmpcondeq.
       destruct Hcmpcond as (p&Hcmpcond).
       assert (qp = 1%Qp →(wordToN (entry ^& wone 64) + wordToN (^~ (wone 64)))%N = N.pos p).
       {
         intro Hqpp.
         done.

       }
       assert  ( (wordToN (entry ^& wone 64) + wordToN (^~ (wone 64)))%N = N.pos p → qp = 1%Qp).
       {
         intro HH.
         eapply e0.
         exists p.
         done.
       }
       specialize (H17 Hcmpcond).
       
       rewrite H17.

       (*
        Hcr3 Hidmapsto Hventry  Hptes Hflagsauth Hflags Hrflags Hrbp Hrbp56 Hrax Hrcx Hrdx Hrdi Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4 HPframe Hrbx Hrip Hrsp Hrbp40 HPgasi
        *)
       
       iApply (wpd_and_reg64_imm32  _ _ _ _ _ _ _  _  cr3val  P_frame with
              "[   Hidmapsto Hventry Hptes Hflagsauth Hflags  Hrbp Hrbp48 Hrbp56  Hrcx Hrdx Hrdi Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx  Hrsp Hrbp40 HPgasi Hret  
        ]").
     3:{
       unfold wpd_and_reg64_imm32.P .
       iFrame "Hrax".
       iDestruct "Hrip" as "[Hrip1 | Hrip2]".
       {
         iDestruct "Hrip1" as "[% Hrip]".
         destruct H18 as (Hrr&Hr2&Hr3&Hr4&Hr5&Hr6&Hr7&Hr8&Hr9&Hr10&Hr11&Hr12&Hr13). 
         destruct Hr5.
         done.
       }
       iDestruct "Hrip2" as "[% Hrip]".
       rename H18 into Handrip.
       iFrame.
     }

     
     2:{
       done.
     }
     iIntros "%". 
     iIntros "[Hcr3 Hpost']".
     iDestruct "Hpost'" as (flaglistfieldrcx) "[Hrip [Hrflags  [Hrax HPframe]]]".

     iApply (wpd_or_reg64_imm32  _ _ _ _ _ _ _  _  cr3val  P_frame with
              "[  Hidmapsto Hventry  Hptes Hflagsauth Hflags  Hrbp Hrbp48 Hrbp56  Hrcx Hrdx Hrdi Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx  Hrsp Hrbp40 HPgasi Hret    ]").
     3:{
       unfold wpd_or_reg64_imm32.P .
       iFrame "Hcr3".
       iFrame "Hrip".
       iFrame "Hrflags".
       iFrame "Hrax".
       iFrame "HPframe".
       
     }
     
     2:{
       done.
     }
     iIntros "%". 
     iIntros "[Hcr3 Hpost']".
     iDestruct "Hpost'" as (flaglistfieldorrcx) "[Hrip [Hrflags  [Hrax HPframe]]]".
     Check wpd_mov_vmem64_reg64_base.

     
     iApply (wpd_mov_ptemem64_reg64_base_q_qs  γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P_frame with
              "[  Hidmapsto   Hptes Hflagsauth Hflags Hrflags Hrbp Hrbp48 Hrbp56  Hrcx Hrdx  Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx  Hrsp Hrbp40 Hret   ]").
     3:{
       unfold  wpd_mov_vmem64_reg64_base.P.
       
       iFrame "Hcr3".
       iFrame "Hrip".
       iFrame "Hrax".
       
       iFrame "Hrdi".
       unfold pte_pointsto.
       iFrame "Hventry".
       
       iFrame "HPgasi".
       iFrame "HPframe".
      
     }
     2:{
       done.
     }

     iIntros "%".
     iIntros "[Hcr3 Hpostvmem64]".
     unfold wpd_mov_vmem64_reg64_base.P'.
     
     iDestruct "Hpostvmem64" as "[Hrip [Hrax [Hrdi [Hventry [HPgasi HPframe ]]]]]".

     
     iApply (wpd_mov_reg64_vmem64_off_rx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P_frame _
              with "[  Hidmapsto Hventry  Hptes Hflagsauth Hflags Hrflags Hrbp48 Hrbp56 Hrcx Hrdx Hrdi Hrbp32 HMspacepointstonext Hr9 Hr10 frombase  Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx  Hrsp Hrbp40 Hret   ]").
     3:{
       unfold wpd_mov_reg64_vmem64_off.P.
       iFrame "Hcr3".
       iDestruct "Hrip" as "[Hrip1 | Hrip2]".
       {
         iDestruct "Hrip1" as "[% Hrip]".
         iFrame "Hrip".
         iFrame "HPgasi".
         iFrame "Hrax".
         iFrame "HPframe".
         iFrame "Hrbp".
         iFrame "Hrbp8".
       }
       iDestruct "Hrip2" as "[% Hrip]".
       destruct H21 as (Hrr&Hr2&Hr3&Hr4&Hr5&Hr6&Hr7&Hr8&Hr9&Hr10&Hr11&Hr12&Hr13). 
       destruct Hr5.
       done.
     }
     2:{
       done.
     }
     iIntros "%". 
     iIntros "[Hcr3 Hpost']".
     unfold wpd_mov_reg64_vmem64_off.P'.
     iDestruct "Hpost'" as "[Hrip [Hrax [Hrbp [Hrbp8 [HPgasi HPframe]]]]]".


     
       iApply (wpd_mov_reg64_ptemem64_base_id
                _  _  _ _ _  _ _ _ _ _ _ _ _ _ P_frame cr3val  _ _
               with "[  Hidmapsto   Hptes Hflagsauth Hflags Hrflags Hrbp Hrbp48 Hrbp56  Hrcx Hrdx  Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx  Hrsp Hrbp40 Hret  
          ]").
       3:{
         unfold wpd_mov_reg64_vmem64_base.P.
         iFrame "Hcr3".
         iFrame "Hrip".
         iFrame "Hrdi".
         iFrame "Hrax".
         iFrame "HPgasi".
         iFrame "HPframe".
         unfold pte_pointsto_qm_qp.
         iFrame "Hventry".
         
       }
       2:{
         done.
       }
       iIntros "%".
       iIntros "[Hcr3 Hpostmovreg]".
       
       unfold wpd_mov_reg64_vmem64_base.P'.
       iDestruct "Hpostmovreg" as "[Hrip [Hrdi [Hrax [Hventry [HPgasi HPframe]]]]]".


           iApply (wpd_and_reg64_imm32  _ _ _ _ _ _ _  _  cr3val  P_frame with
              "[  Hidmapsto Hventry  Hptes Hflagsauth Hflags  Hrbp Hrbp48 Hrbp56 Hrax Hrcx Hrdx  Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx  Hrsp Hrbp40 HPgasi Hret   ]").
     3:{
       unfold wpd_and_reg64_imm32.P .
       
       iFrame "Hcr3".
       iFrame "Hrflags".
       iFrame "Hrdi".
       iDestruct "Hrip" as "[Hrip1 | Hrip2]".
       {
         iDestruct "Hrip1" as "[% Hrip]".
         destruct H23 as (Hrr&Hr2&Hr3&Hr4&Hr5&Hr6&Hr7&Hr8&Hr9&Hr10&Hr11&Hr12&Hr13). 
         destruct Hr5.
         done.
       }
       iDestruct "Hrip2" as "[% Hrip]".
       rename H23 into Handrip.
       iFrame.
     }
     
     2:{
       done.
     }
     iIntros "%". 
     iIntros "[Hcr3 Hpost']".
     iDestruct "Hpost'" as (flaglistfieldrcx') "[Hrip [Hrflags  [Hrdi HPframe]]]".

     iApply (wpd_or_reg64_imm32  _ _ _ _ _ _ _  _  cr3val  P_frame with
              "[  Hidmapsto Hventry  Hptes Hflagsauth Hflags  Hrbp Hrbp48 Hrbp56 Hrax Hrcx Hrdx  Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4 Hrbx  Hrsp Hrbp40 HPgasi Hret   ]").
     3:{
       unfold wpd_or_reg64_imm32.P .
       iFrame "Hcr3".
       iFrame "Hrip".
       iFrame "Hrflags".
       iFrame "Hrdi".
       iFrame "HPframe".
       
     }
     
     2:{
       done.
     }
     iIntros "%". 
     iIntros "[Hcr3 Hpost']".
     iDestruct "Hpost'" as (flaglistfieldorrcx') "[Hrip [Hrflags  [Hrdi HPframe]]]".
     
     iApply (wpd_mov_ptemem64_reg64_base_q_qs  _ _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ P_frame with
              "[   Hidmapsto   Hptes Hflagsauth Hflags Hrflags Hrbp Hrbp48 Hrbp56  Hrcx Hrdx  Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx Hrsp Hrbp40 Hret   ]").
     3:{
       unfold  wpd_mov_vmem64_reg64_base.P.
       
       iFrame "Hcr3".
       iFrame "Hrip".
       iFrame "Hrax".
       
       iFrame "Hrdi".
       unfold pte_pointsto_qm_qs_qp.
       iDestruct "Hventry" as (γna) "Hventry".
       iFrame "HPgasi".
       iFrame "HPframe".
       unfold pte_pointsto.
       iExists γna.
       iFrame "Hventry".
      
     }
     2:{
       done.
     }

     iIntros "%".
     iIntros "[Hcr3 Hpostvmem64]".
     unfold wpd_mov_vmem64_reg64_base.P'.
     
     iDestruct "Hpostvmem64" as "[Hrip [Hrdi [Hrax [Hventry [HPgasi HPframe ]]]]]".

      iApply (wpd_mov_reg64_vmem64_off_rx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P_frame _
              with "[ Hidmapsto Hventry  Hptes Hflagsauth Hflags Hrflags  Hrbp48 Hrbp56  Hrcx Hrdx Hrdi Hrbp32 HMspacepointstonext Hr9 Hr10 frombase  Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx  Hrsp Hrbp40  Hret   ]").
     3:{
       unfold wpd_mov_reg64_vmem64_off.P.
       iFrame "Hcr3".
       iDestruct "Hrip" as "[Hrip1 | Hrip2]".
       {
         iDestruct "Hrip1" as "[% Hrip]".
         iFrame "Hrip".
         iFrame "HPgasi".
         iFrame "Hrax".
         iFrame "HPframe".
         iFrame "Hrbp".
         iFrame "Hrbp8".
       }
       iDestruct "Hrip2" as "[% Hrip]".
       destruct H26 as (Hrr&Hr2&Hr3&Hr4&Hr5&Hr6&Hr7&Hr8&Hr9&Hr10&Hr11&Hr12&Hr13). 
       destruct Hr5.
       done.
     }
     2:{
       done.
     }
     iIntros "%". 
     iIntros "[Hcr3 Hpost']".
     unfold wpd_mov_reg64_vmem64_off.P'.
     iDestruct "Hpost'" as "[Hrip [Hrax [Hrbp [Hrbp8 [HPgasi HPframe]]]]]".

     
     iApply (wpd_mov_reg64_ptemem64_base_id _ _ _ _ _ _ _ _ _ _ _  _ _ _ P_frame _ _ _ with
              "[  Hidmapsto   Hptes Hflagsauth Hflags Hrflags Hrbp Hrbp48 Hrbp56  Hrcx Hrdx  Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx  Hrsp Hrbp40 Hret   ]").
     3:{
       unfold  wpd_mov_vmem64_reg64_base.P.
       
       iFrame "Hcr3".
       iFrame "Hrip".
       iFrame "Hrdi".
       
       iFrame "Hrax".
       iFrame "Hventry".
       iFrame "HPgasi".
       iFrame "HPframe".
      
     }
     2:{
       done.
     }

     iIntros "%".
     iIntros "[Hcr3 Hpostvmem64]".
     unfold wpd_mov_vmem64_reg64_base.P'.
     
     iDestruct "Hpostvmem64" as "[Hrip [Hrdi [Hrax [Hventry [HPgasi HPframe ]]]]]".

     iApply (wpd_and_reg64_imm32  _ _ _ _ _ _ _  _  cr3val  P_frame with
              "[  Hidmapsto Hventry  Hptes Hflagsauth Hflags  Hrbp Hrbp48 Hrbp56 Hrax Hrcx Hrdx Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx  Hrsp Hrbp40 HPgasi Hret   ]").
     3:{
       unfold wpd_and_reg64_imm32.P .
       
       iFrame "Hcr3".
       iFrame "Hrflags".
       iFrame "Hrdi".
       iDestruct "Hrip" as "[Hrip1 | Hrip2]".
       {
         iDestruct "Hrip1" as "[% Hrip]".
         destruct H28 as (Hrr&Hr2&Hr3&Hr4&Hr5&Hr6&Hr7&Hr8&Hr9&Hr10&Hr11&Hr12&Hr13). 
         destruct Hr5.
         done.
       }
       iDestruct "Hrip2" as "[% Hrip]".
       rename H19 into Handrip.
       iFrame.
     }
     
     2:{
       done.
     }
     iIntros "%". 
     iIntros "[Hcr3 Hpost']".
     iDestruct "Hpost'" as (flaglistfieldrcx'') "[Hrip [Hrflags  [Hrdi HPframe]]]".

     
    iApply (wpd_or_reg64_reg64  _ _ _ _ _ _ _ _ _  cr3val  P_frame with
              "[ Hidmapsto Hventry  Hptes Hflagsauth Hflags Hrbp Hrbp48 Hrbp56 Hrax Hrcx Hrdx  Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8  Hptes4  Hrbx  Hrsp Hrbp40 HPgasi Hret  
           
     ]").
     3:{
       unfold wpd_or_reg64_imm32.P .
       iFrame "Hcr3".
       iFrame "Hrip".
       iFrame "Hrflags".
       iFrame "Hone".
       iFrame "Hrdi".
       iFrame "HPframe".
       
     }
     
     2:{
       done.
     }
     iIntros "%". 
     iIntros "[Hcr3 Hpost']".
     iDestruct "Hpost'" as (flaglistfieldorrcxrax''') "[Hrip   [Hone [Hrflags [Hrdi HPframe]]]]".
    
       iApply (wpd_mov_ptemem64_reg64_base_q_qs   _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _  P_frame with
              "[  Hidmapsto   Hptes Hflagsauth Hflags Hrflags Hrbp Hrbp48 Hrbp56  Hrcx Hrdx  Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx  Hrsp Hrbp40  Hret  ]").
     3:{
       unfold  wpd_mov_vmem64_reg64_base.P.
       
       iFrame "Hcr3".
       iFrame "Hrip".
       iFrame "Hrdi".
       
       iFrame "Hrax".
       iFrame "Hventry".
       iFrame "HPgasi".
       iFrame "HPframe".
      
     }
     2:{
       done.
     }

     iIntros "%".
     iIntros "[Hcr3 Hpostvmem64]".
     unfold wpd_mov_vmem64_reg64_base.P'.
     
     iDestruct "Hpostvmem64" as "[Hrip [Hrdi [Hrax [Hventry [HPgasi HPframe ]]]]]".
     
   
   iApply (wpd_mov_reg64_vmem64_off_rx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P_frame _
              with "[  Hidmapsto Hventry  Hptes Hflagsauth Hflags Hrflags Hrbp48 Hrbp56 Hrcx Hrdx Hrdi Hrbp32 HMspacepointstonext Hr9 Hr10 frombase  Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx  Hrsp Hrbp40 Hret    ]").
     3:{
       unfold wpd_mov_reg64_vmem64_off.P.
       iFrame "Hcr3".
          iDestruct "Hrip" as "[Hrip1 | Hrip1]".
      2: {
         iDestruct "Hrip1" as "[% Hrip]".
         destruct H31 as (Hrr&Hr2&Hr3&Hr4&Hr5&Hr6&Hr7&Hr8&Hr9&Hr10&Hr11&Hr12&Hr13). 
         destruct Hr5.
         done.
       }
       iDestruct "Hrip1" as "[% Hrip]".
         iFrame "Hrip".
         iFrame "HPgasi".
         iFrame "Hrax".
         iFrame "HPframe".
         iFrame "Hrbp".
         iFrame "Hrbp8".
     }
     2:{
       done.
     }
     iIntros "%". 
     iIntros "[Hcr3 Hpost']".
     unfold wpd_mov_reg64_vmem64_off.P'.
     iDestruct "Hpost'" as "[Hrip [Hrax [Hrbp [Hrbp8 [HPgasi HPframe]]]]]".

    Check wpd_mov_reg64_vmem64_base.
     iApply (wpd_mov_reg64_ptemem64_base_id _ _ _ _ _ _ _ _ _ _ _  _ _ _ P_frame _ _ _ with
              "[  Hidmapsto  Hptes Hflagsauth Hflags Hrflags Hrbp Hrbp48 Hrbp56  Hrcx Hrdx Hrdi Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16 Hrbp24 Hmaddr Hpost Hrsi  Hone Hptes4  Hrbx  Hrsp Hrbp40  Hret  ]").
     3:{
       unfold  wpd_mov_vmem64_reg64_base.P.
       
       iFrame "Hcr3".
       iFrame "Hrip".
       iFrame "Hrax".
       
       iFrame "Hr8".
       iFrame "Hventry".
       iFrame "HPgasi".
       iFrame "HPframe".
      
     }
     2:{
       done.
     }

     iIntros "%".
     iIntros "[Hcr3 Hpostvmem64]".
     unfold wpd_mov_vmem64_reg64_base.P'.
     
     iDestruct "Hpostvmem64" as "[Hrip  [Hr8 [Hrax [Hventry [HPgasi HPframe ]]]]]".

     iApply(wpd_mov_reg64_reg64 _ _ _ _ _ _ _ _ _ P_frame cr3val
             with "[  Hidmapsto Hventry  Hptes Hflagsauth Hflags Hrflags Hrbp Hrbp48 Hrbp56  Hrcx Hrdx Hrdi Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hone Hptes4  Hrbx  Hrsp Hrbp40 HPgasi Hret  
      
   ]").
   3:{
     unfold wpd_mov_reg64_reg64.P.
     iFrame "Hcr3".
      iDestruct "Hrip" as "[Hrip1 | Hrip2]".
       {
         iDestruct "Hrip1" as "[% Hrip]".
         destruct H33 as (Hrr&Hr2&Hr3&Hr4&Hr5&Hr6&Hr7&Hr8&Hr9&Hr10&Hr11&Hr12&Hr13). 
         destruct Hr5.
         done.
       }
       iDestruct "Hrip2" as "[% Hrip]".
       rename H23 into Handrip.
       
     iFrame "Hrip".
     iFrame "Hrax".
     iFrame "Hr8".
     iFrame "HPframe".
   }
   2:{
     done.
   }
   iIntros "%".
   iIntros "[Hcr3 Hpostrdircxsubrdi]".
   unfold wpd_mov_reg64_reg64.P'.
   iDestruct "Hpostrdircxsubrdi" as "[Hrip [Hr8 [Hrax HPframe]]]".

   iApply (wpd_shr_reg64_imm8 _ _ _  (WordImpl.from_nat 8 12) _ _ _   _ P_frame  cr3val  with
              "[  Hidmapsto Hventry  Hptes Hflagsauth Hflags  Hrbp Hrbp48 Hrbp56 Hrcx Hrdx Hrdi Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx  Hrsp Hrbp40 HPgasi Hret  
     ]").
   3:{
     unfold wpd_shr_reg64_imm8.P.
     
     iFrame "Hcr3".
     iFrame "Hrax".
     iFrame "Hrflags".
     iFrame "HPframe".
     iFrame "Hrip".
     }
     2:{
       done.
     }
     iIntros "%".
     iIntros "[Hcr3 Hpost']".
     iDestruct "Hpost'" as (flagslistr8resetcomplete'') "[Hrip  [Hrflags [Hrax HPframe]]]".

     iApply (wpd_mov_reg64_imm64 _ _ _ _ _ _    _ P_frame  with
            "[   Hidmapsto Hventry  Hptes Hflagsauth Hflags Hrflags Hrbp Hrbp48 Hrbp56 Hrax  Hrdx Hrdi Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx  Hrsp Hrbp40 HPgasi Hret  
           
      ]").
     3:{
       
             iFrame "Hrip".
             iFrame "HPframe".
             iFrame "Hrcx".
             iFrame "Hcr3".
           
           
   }
   2:{
     done.
   }
   iIntros "%". 
   iIntros "[Hcr3 Hpostrbx]".

   iDestruct "Hpostrbx" as "[Hrip [Hrcx HPframe]]".


    iApply (wpd_and_reg64_reg64 _ _ _ _ _ _ _ _ _ _ P_frame  with "[  Hidmapsto Hventry  Hptes Hflagsauth Hflags  Hrbp Hrbp48 Hrbp56  Hrdx Hrdi Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx  Hrsp Hrbp40 HPgasi Hret   ]").
   3:{
     unfold P.
     unfold wpd_and_reg64_reg64.P.
     iFrame "Hcr3".
     iFrame "HPframe".
     iFrame "Hrip".
     iFrame "Hrax".
     iFrame "Hrcx".
     iFrame "Hrflags".
   }
   2:{
     done.
   }
   iIntros "%".
   iIntros "[Hcr3 Hpost']".
   unfold wpd_and_reg64_reg64.P'.
   
   iDestruct "Hpost'" as (flagslistrcxrsiand'')"[Hrip [Hrcx [Hrflags [Hrax HPframe ]]]]".

   iApply (wpd_shl_reg64_imm8  _ _ _ _ _ _ _ _  P_frame  cr3val  with
              "[  Hidmapsto Hventry  Hptes Hflagsauth Hflags  Hrbp Hrbp48 Hrbp56  Hrcx Hrdx Hrdi Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx  Hrsp Hrbp40 HPgasi Hret  
       ]").
   3:{
     unfold wpd_shl_reg64_imm8.P.
     iFrame "Hrflags".
     iFrame "Hcr3".
     iFrame "HPframe".
     iFrame "Hrip".
     iFrame "Hrax".
     }
     2:{
       done.
     }
     iIntros "%".
     iIntros "[Hcr3 Hpost']".
     
     iDestruct "Hpost'" as (flaglistr8reset'''') "[Hrip [Hrflags [Hrax  HPframe]]]".

     iApply (wpd_mov_vmem64_reg64_off _ _ _ _ rbp _ _ _  (^~ (natToWord 32 24) ) rax _ _ (WordImpl.wminus maddr w8_64) _ cr3val _  _ P_frame
                                      
              with "[   Hidmapsto Hventry  Hptes Hflagsauth Hflags Hrflags Hrbp48 Hrbp56  Hrcx Hrdx Hrdi Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16  Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx  Hrsp Hrbp40 Hret  
      ]").
    3:{
      unfold wpd_mov_vmem64_reg64_off.P.
      iFrame "Hcr3".
      iFrame "HPframe".
      iFrame "Hrax".
      iFrame "Hrip".
      iFrame "Hrbp24".
      iFrame "Hrbp".
      iFrame "HPgasi".
      
             
    }
    2:{
      done.
    }
    iIntros "%".
    iIntros "HPostrbpmov".
    iDestruct "HPostrbpmov" as "[Hcr3 HPostrbpmov]".
    unfold  wpd_mov_vmem64_reg64_off.P'.
    iDestruct "HPostrbpmov" as "[Hrip [Hrax [Hrbp [Hrbp24 [HPgasi HPframe]]]]]".
    

    
    iApply (wpd_mov_reg64_vmem64_off_rx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P_frame _
              with "[    Hidmapsto Hventry  Hptes Hflagsauth Hflags Hrflags Hrbp48 Hrbp56  Hrcx Hrdx Hrdi Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16  Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx   Hrbp40   Hrsp Hret  ]").
     3:{
       unfold wpd_mov_reg64_vmem64_off.P.
       iFrame "Hcr3".
             iFrame "Hrip".
             iFrame "HPframe".
             iFrame "Hrax".
         iFrame "Hrbp".
         iFrame "Hrbp24".
         
         iFrame "HPgasi".
           }
     
     2:{
       done.
     }
     iIntros "%". 
     iIntros "[Hcr3 Hpost']".
     unfold wpd_mov_reg64_vmem64_off.P'.
     iDestruct "Hpost'" as "[Hrip [Hrax [Hrbp [Hrbp24 [HPgasi HPframe]]]]]".

     iApply (wpd_mov_reg64_imm64 _ _ _ _ _ _    _ P_frame  with
              "[  Hidmapsto Hventry  Hptes Hflagsauth Hflags Hrflags Hrbp Hrbp48 Hrbp56 Hrax  Hrdx Hrdi Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx  Hrsp Hrbp40 HPgasi Hret  
           
      ]"). 
     3:{
       
             iFrame "Hrip".
             iFrame "HPframe".
             iFrame "Hrcx".
             iFrame "Hcr3".
           
           
   }
   2:{
     done.
   }
   iIntros "%". 
   iIntros "[Hcr3 Hpostrbx]".

   iDestruct "Hpostrbx" as "[Hrip [Hrcx HPframe]]".

   
       
        iApply (wpd_P2V _ _ _ _ _  _ _ _ _ _ _ _ _ qm P_frame cr3val with
              "[    Hidmapsto Hventry  Hptes Hflagsauth Hflags  Hrbp Hrbp48 Hrbp56  Hrdx Hrdi Hrbp32  Hr9 Hr10 frombase Hrbp8 Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx  Hrsp Hrbp40 Hret  ]").
     3:{
       unfold P2V.
       
       iFrame "Hcr3".
       iFrame "HPframe".
       iFrame "Hrip".
       iFrame "Hrflags".
       iFrame "Hrcx".
       iFrame "Hrax".
       iFrame "HPgasi".

       iFrame "HMspacepointstonext".
       
       
     }
     2:{
       done.
     }
     iIntros "%".
     iIntros "[Hcr3 Hpostrdircxaddrax]".
     unfold P2V'.

     iDestruct "Hpostrdircxaddrax" as (flaglistsubrcxrdi') "[Hrip [Hrflags [Hcheck   [Hrcx [HMspacepointstonext  [HPgasi HPframe]]]]]]".

         
     iDestruct "Hcheck" as (wrax brax) "[% Hrax]".
         

     
     iAssert( ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝ ∗
               ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝)%I as "%".
     {
       iFrame "Hoverflow1".
     }
     
     destruct H43 as (H451&H452).
     
    
            
     specialize (H452
                   (wshiftll
                (wshiftll
                   (((pfn_set entry nextpaddr ^& sign_extend_to consta 64 le_32_64 le_1_32 ^| sign_extend_to (natToWord 32 2) 64 le_32_64 le_1_32)
                     ^& sign_extend_to constb 64 le_32_64 le_1_32 ^| sign_extend_to (natToWord 32 4) 64 le_32_64 le_1_32) ^& sign_extend_to conste 64 le_32_64 le_1_32 ^| 
                    wone 64) (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)))
                  
                (natToWord 64 KERNBASE) wrax brax).
     specialize (H452 H42).

     
     iEval (rewrite H452) in "Hrax".
     
         

     (* Hr9 Hr10 Hrdx frombase Hrbp8 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hventry Hone Hsf Hof Hpf Hrbp32 Hrbp48 Hrbp56 Hrbp Hrdi Hrbp16 Hflags Hrbx Hrsp HPCodeAtPteInit Hrbp40 Hchildren Hcr3 Hrip Hrflags Hrax Hrcx Hidframe HMspacepointstonext Hstablemapstonext Hpmapstonext Hvaliditycond ptes HPgasi HPframe *)
  iApply (wpd_mov_vmem64_reg64_off _ _ _ _ rbp _ _ _  (^~ (natToWord 32 32) ) rax _ _ (WordImpl.wminus maddr w8_64) _ cr3val _  _ P_frame
                                      
              with "[ 
         Hidmapsto Hventry  Hptes Hflagsauth Hflags Hrflags  Hrbp48 Hrbp56  Hrcx Hrdx Hrdi  HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx  Hrsp Hrbp40    Hret  
      ]").
    3:{
      unfold wpd_mov_vmem64_reg64_off.P.
      iFrame "Hcr3".
      iFrame "HPframe".
      iFrame "Hrax".
      iFrame "Hrip".
      iFrame "Hrbp32".
      iFrame "Hrbp".
      iFrame "HPgasi".
      
             
    }
    2:{
      done.
    }
    iIntros "%".
    iIntros "HPostrbpmov".
    iDestruct "HPostrbpmov" as "[Hcr3 HPostrbpmov]".
    unfold  wpd_mov_vmem64_reg64_off.P'.
    iDestruct "HPostrbpmov" as "[Hrip [Hrax [Hrbp [Hrbp32 [HPgasi HPframe]]]]]".   
   
       
   iApply (wpd_mov_reg64_vmem64_off_rx _ _ _ _ _ _ _ _ _ _ _ _ _ _  _ P_frame _
              with "[ 
         Hidmapsto Hventry  Hptes Hflagsauth Hflags Hrflags Hrbp48 Hrbp56 Hrcx Hrdx Hrdi  HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx  Hrsp Hrbp40 Hret     ]").
     3:{
       unfold wpd_mov_reg64_vmem64_off.P.
       iFrame "Hcr3".
             iFrame "Hrip".
             iFrame "HPframe".
             iFrame "Hrax".
         iFrame "Hrbp".
         iFrame "Hrbp32".
         
         iFrame "HPgasi".
           }
     
     2:{
       done.
     }
     iIntros "%". 
     iIntros "[Hcr3 Hpost']".
     unfold wpd_mov_reg64_vmem64_off.P'.
     iDestruct "Hpost'" as "[Hrip [Hrax [Hrbp [Hrbp32 [HPgasi HPframe]]]]]".
   
      iApply (wpd_mov_vmem64_reg64_off _ _ _ _ rbp _ _ _  (^~ (natToWord 32 16) ) rax _ _ (WordImpl.wminus maddr w8_64) _ cr3val _  _ P_frame
                                      
              with "[    
         Hidmapsto Hventry  Hptes Hflagsauth Hflags Hrflags Hrbp48 Hrbp56  Hrcx Hrdx Hrdi Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8  Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx  Hrsp Hrbp40 Hret   ]").
    3:{
      unfold wpd_mov_vmem64_reg64_off.P.
      iFrame "Hcr3".
      iFrame "HPframe".
      iFrame "Hrax".
      iFrame "Hrip".
      iFrame "Hrbp16".
      iFrame "Hrbp".
      iFrame "HPgasi".
      
             
    }
    2:{
      done.
    }
    iIntros "%".
    iIntros "HPostrbpmov".
    iDestruct "HPostrbpmov" as "[Hcr3 HPostrbpmov]".
    unfold  wpd_mov_vmem64_reg64_off.P'.
    iDestruct "HPostrbpmov" as "[Hrip [Hrax [Hrbp [Hrbp16 [HPgasi HPframe]]]]]".   


     iApply (wpd_mov_reg64_vmem64_off_rx _ _ _ _ _ _ _ _ _ _ _ _ _ _  _ P_frame _
              with "[ 
   Hidmapsto Hventry  Hptes Hflagsauth Hflags Hrflags Hrbp48 Hrbp56  Hrcx Hrdx Hrdi Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8  Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx  Hrsp Hrbp40 Hret    ]").
     3:{
       unfold wpd_mov_reg64_vmem64_off.P.
       iFrame "Hcr3".
             iFrame "Hrip".
             iFrame "HPframe".
             iFrame "Hrax".
         iFrame "Hrbp".
         iFrame "Hrbp16".
         
         iFrame "HPgasi".
           }
     
     2:{
       done.
     }
     iIntros "%". 
     iIntros "[Hcr3 Hpost']".
     unfold wpd_mov_reg64_vmem64_off.P'.
     iDestruct "Hpost'" as "[Hrip [Hrax [Hrbp [Hrbp16 [HPgasi HPframe]]]]]".

     iApply (wpd_add_reg64_imm32 _ _ _ rsp _   _ _  (natToWord 32 32)  cr3val   P_frame
              with "[   Hidmapsto Hventry  Hptes Hflagsauth Hflags  Hrbp Hrbp48 Hrbp56 Hrax Hrcx Hrdx Hrdi Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx  Hrbp40 HPgasi Hret    ]").
     3:{
       unfold wpd_add_reg64_imm32.P.
      iFrame "Hrflags".
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrsp".
      iFrame "HPframe".
    }
    2:{
      done.
    }
    
    unfold wpd_def.
    iIntros "%".
    iIntros "HPostsub".

    iDestruct "HPostsub" as "[Hcr3 HPostsub]".
    iDestruct "HPostsub" as (flaglistpop) "[Hrip [Hrflags [Hzerocheck HPframe ]]]".
    
    iDestruct "Hzerocheck" as (wpoprsp  bpoprsp) "[% Hrsp]".

    unfold VirtMemImpl.address_minus in H48.

    
    rename H48 into Hroverflowpoprsp.
    
    
       iAssert( ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝ ∗
              ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝)%I as "%";first by auto.

       destruct H48 as (H951&H952).
     
    
            
     specialize (H952
                   (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)))
                (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)) wpoprsp bpoprsp).
     specialize (H952 Hroverflowpoprsp).

     
     iEval (rewrite H952) in "Hrsp".


Print wpd_pop_reg64.P.

Print wpd_pop_reg64.P'.

              iApply (wpd_pop_reg64 _ _ _ _ _ _ _ _  _ _ _  _ P_frame  _ _ with
                  "[ Hidmapsto Hventry  Hptes Hflagsauth Hflags Hrflags  Hrbp48 Hrbp56 Hrax Hrcx Hrdx Hrdi Hrbp32 HMspacepointstonext Hr9 Hr10  Hrbp8 Hrbp16 Hrbp24 Hmaddr Hpost Hrsi Hr8 Hone Hptes4  Hrbx   Hrbp40 Hret   ]").
              3:{
                unfold wpd_pop_reg64.P.
                iFrame "Hcr3".
                iFrame "Hrsp".
                iFrame "Hrip".
                iFrame "Hrbp".
                iFrame "HPgasi".
                iFrame "HPframe".

                
                iEval (rewrite  (dummy_8 maddr)) in "frombase".
                iFrame "frombase".
         }
         2:{
           done.
         }
         iIntros "%".
         iIntros "[Hcr3 Hpopped]".
         unfold P'.
         iDestruct  "Hpopped" as "[Hrip [Hrbp [Hrsp [frombase [HPgasi HPframe]]]]]".
         

         
         iApply (wpd_ret _ _ _ _ PTrue  _ _  _ _ _ _ P_frame cr3val _ with
                  "[   Hidmapsto Hventry  Hptes Hflagsauth Hflags Hrflags Hrbp Hrbp48 Hrbp56 Hrax Hrcx Hrdx Hrdi Hrbp32 HMspacepointstonext Hr9 Hr10 frombase Hrbp8 Hrbp16 Hrbp24  Hpost Hrsi Hr8 Hone Hptes4  Hrbx   Hrbp40     ]").
         3:{
           unfold wpd_ret.P.
           iFrame "HPgasi".
           iFrame "Hcr3".
           iFrame "HPframe".
           iFrame "Hrip".
           iFrame "Hrsp".
           
           rewrite <- dummy_eq.
           iFrame "Hmaddr".
           unfold VirtMemImpl.address_plus.
           unfold w8_64_aligned.
           iDestruct "Hret" as (esret byteret vret) "Hret".
           iExists esret , byteret, vret.
           iFrame "Hret".
         }
         2:{
          done.
         }
         iIntros "%".
         iIntros "[Hcr3 Hpost']".
         unfold wpd_ret.P'.
         iDestruct "Hpost'" as "[% [Hrip [Hrsp [Hmaddr [HPgasi HPframe]]]]]".
         
         iApply "Hpost".
   {
            done.
          }
          {
            done.
          }
          
          iFrame "Hcr3".

   unfold P_pte_get_next_table'_data.

   (* E flagsmap flaglist rcv rdv rdiv rbp24v  r9v rbp8v rbp16v rbp32v (*rbp40v*) rbp48v rbp56v rsiv r8v *)
   iExists
   (((pfn_set entry nextpaddr ^& sign_extend_to consta 64 le_32_64 le_1_32 ^| sign_extend_to (natToWord 32 2) 64 le_32_64 le_1_32)
                  ^& sign_extend_to constb 64 le_32_64 le_1_32 ^| sign_extend_to (natToWord 32 4) 64 le_32_64 le_1_32) ^& sign_extend_to conste 64 le_32_64 le_1_32
                 ^| wone 64) .


   (*(pte_initialized (entry ^& constd ^| wshiftll (wshiftll nextpaddr (WordImpl.concat (WordImpl.zero 56)
                              (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                             (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat
                                                      (WordImpl.zero 2) WO~1~1~1~1~1~1))) ).*)
   iExists flagsmap.
   iExists flaglistpop.
   iExists (natToWord 64 KERNBASE).
   iExists rdvpostcall.
 
   iExists   (((pfn_set entry nextpaddr
                    ^& sign_extend_to consta 64 le_32_64 le_1_32
                    ^| sign_extend_to (natToWord 32 2) 64 le_32_64 le_1_32)
                   ^& sign_extend_to constb 64 le_32_64 le_1_32
                   ^| sign_extend_to (natToWord 32 4) 64 le_32_64 le_1_32)
                  ^& sign_extend_to conste 64 le_32_64 le_1_32 ^| 
                  wone 64).
   iExists (wshiftll
                  (wshiftll
                     (((pfn_set entry nextpaddr ^& sign_extend_to consta 64 le_32_64 le_1_32 ^| sign_extend_to (natToWord 32 2) 64 le_32_64 le_1_32) ^& sign_extend_to constb 64 le_32_64 le_1_32 ^| sign_extend_to (natToWord 32 4) 64 le_32_64 le_1_32)
                      ^& sign_extend_to conste 64 le_32_64 le_1_32 ^| wone 64) (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                  (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))).
   iExists r9v.
   iExists (entrypointer ^+ natToWord 64 KERNBASE).
   
   iExists (wshiftll
                  (wshiftll
                     (((pfn_set entry nextpaddr ^& sign_extend_to consta 64 le_32_64 le_1_32 ^| sign_extend_to (natToWord 32 2) 64 le_32_64 le_1_32) ^& sign_extend_to constb 64 le_32_64 le_1_32 ^| sign_extend_to (natToWord 32 4) 64 le_32_64 le_1_32)
                      ^& sign_extend_to conste 64 le_32_64 le_1_32 ^| wone 64) (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                  (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE).

   iExists (wshiftll
                  (wshiftll
                     (((pfn_set entry nextpaddr ^& sign_extend_to consta 64 le_32_64 le_1_32 ^| sign_extend_to (natToWord 32 2) 64 le_32_64 le_1_32) ^& sign_extend_to constb 64 le_32_64 le_1_32
                       ^| sign_extend_to (natToWord 32 4) 64 le_32_64 le_1_32) ^& sign_extend_to conste 64 le_32_64 le_1_32 ^| wone 64)
                     (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                  (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE).
   
 (*  iExists (ivbeforecall ^+ WordImpl.from_nat 64 2).*)
   iExists (entrypointer ^+ natToWord 64 KERNBASE).
   iExists nextpaddr.
   iExists allocv.
   iExists (((pfn_set entry nextpaddr ^& sign_extend_to consta 64 le_32_64 le_1_32 ^| sign_extend_to (natToWord 32 2) 64 le_32_64 le_1_32) ^& sign_extend_to constb 64 le_32_64 le_1_32 ^| sign_extend_to (natToWord 32 4) 64 le_32_64 le_1_32)
                 ^& sign_extend_to conste 64 le_32_64 le_1_32 ^| wone 64).
  
(*   iFrame "Hrbp48".*)
   

   
   

   iFrame "Hrdi".

   
          iFrame "Hr9".
          iFrame "Hr10".
          iFrame "Hrsi".
          iFrame "Hrdx". 
(*          iSplitL "".
          {
            done.
          }
          
 *)
          iSplitL "Hidmapsto".
          {
            iFrame "Hidmapsto".
          }

          
          iSplitL "Hventry".
          {
            unfold pte_initialized.
            iFrame "Hventry".
          }

          
          iSplitL " Hflagsauth".
          {
            iFrame "Hflagsauth".
            
          }


          iSplitL "Hflags".
          {
            done.
          }
          iSplitL "Hrflags".
          {
            iFrame "Hrflags".
          }
          
          iSplitL "Hrbp".
          {
             iFrame "Hrbp".

          }
          iSplitL "Hrbp48".
          {
            iFrame "Hrbp48".
          }
          
          iSplitL "Hrbp56".
          {
            iFrame "Hrbp56".
          }
          iSplitL "Hrax".
          {
            unfold table_root.
            iFrame "Hrax".
          }
          iSplitL "Hrcx".
          {
            iFrame "Hrcx".
          }
          iSplitL "Hrbp32".
          {
            iFrame "Hrbp32".
          }
          iFrame "HMspacepointstonext".
          
         iSplitL "frombase".
          {
            rewrite (minus_32_8 maddr).
            
            iFrame "frombase".
          }
          iSplitL "Hrbp8".
          {
            
            iFrame "Hrbp8".
          }
          
          iSplitL "Hrbp16".
          {
            
            iFrame "Hrbp16".
          }
          iSplitL "Hrbp24".
          {
            
            iFrame "Hrbp24".
          }

          iSplitL "Hr8".
          {
            iFrame "Hr8".
          }
          iSplitL "Hone".
          {
            iFrame "Hone".
          }
          (*
          iSplitL "Hrbx".
          {
            
          
            iFrame "Hrbx".
          }
          *)
          (*
          iSplitL "Hrbp40".
          {
           iFrame "Hrbp40".
            iFrame "Hrbp40".
          }

          iSplitL "Hrip".
          {
            iFrame "Hrip".
          }
          iSplitL "Hrsp".
          {
            rewrite <- dummy_eq.
            iFrame "Hrsp".
          }
*)
          iSplitL "Hmaddr".
          {
            rewrite <- dummy_eq.
            iFrame "Hmaddr".
          }
          
          iSplitL "HPgasi".
          {
             
             iFrame "HPgasi".
          }
          
          iFrame "HPframe".

          (** *The axiom to check validity of the fresh entry *)
          unfold children_v.

          unfold children.
          unfold pte_initialized.
          iApply "Hptes".
   }
   
          
          
          
     
 
   (** *true *)
  
   iDestruct "Hzfset" as "[% [% [Hflagsauth Hzf ]]]".
     rename H10 into Hcmpcond.
     rename H11 into Hzflookup.
     iDestruct (exploit_flag_mapsto_non_drop_v (<[ZF:=1]> flagsmap) ZF (DfracOwn 1) 1 with "Hflagsauth") as "Hzflookup".
     iSpecialize ("Hzflookup" with "Hzf").
     iDestruct "Hzflookup" as "[% [Hflagsauth Hzf]]".
     rename H10 into Hzflookup'.
     
     (** *zero flag is set *)
   set halfqp := (qm/2)%Qp.
     set dfrachalf := (DfracOwn halfqp).

                set P :=
       (

         (∀ P_frame0 : vProp Σ,
            PHoldsAtTarget γ (alloc_return es) s E
              (P'_data γ γa flagsmap m lsmap (delete entrypointer paddrs) (maddr ^- w8_64)
                 (maddr ^- w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32) )) base (entrypointer ^+ natToWord 64 KERNBASE)
                 entrypointer entry v qm qs qp q P_frame0) L_pte_init_func (ivcallbefore iv) qm qp rbx m lsmap (delete entrypointer paddrs)
              (maddr ^- w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)))) ∗ 
         Mstable_ptsto_v γ γa qm ∗
           (SF ↦f bsf) ∗
           (OF ↦f bof) ∗
           (PF ↦f bpf) ∗
           (ir r9 ↦ᵣ num r9v) ∗
           (ir r10 ↦ᵣ num (wzero 64)) ∗
           (ir rbx ↦ᵣ num rbv) ∗
           (ir rcx ↦ᵣ num rcv) ∗
           (ir rdx ↦ᵣ num rdv) ∗
           virtual_pointsto γ (WordImpl.wminus maddr w8_64) rbpv qm qp ∗
           virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 8) )) (entrypointer ^+ natToWord 64 KERNBASE) qm qp ∗
           virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16) )) rbpv16 qm qp ∗
           virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 24) )) rbpv24 qm qp ∗
           virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32) )) rbpv32 qm qp ∗
           virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 40) )) rbpv40 qm qp ∗
           virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 48) )) rbpv48 qm qp ∗
           virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 56) )) rbpv56 qm qp ∗
           virtual_pointsto γ maddr base qm qp ∗
           (∃ (es0 : iexpr) (bytes : gmap nat (word 8)) (v0 : word 8), ⌜bytes !! 0 = Some v0⌝ ∗ PBytesAt γ base bytes ∗ PInstr (map_to_list bytes).*2 es0) ∗
          (* (∃ (bytes : gmap nat (word 8)) (vp2v : word 8),
               PBytesAt γ L_pte_init_func  bytes ∗ ⌜bytes !! 0 = Some vp2v⌝ ∗ PInstr (map_to_list bytes).*2 (alloc_return es)) ∗*)
           
           
           
          (* (∃ (es0 : iexpr) (bytes : gmap nat (word 8)) (v0 : word 8), ⌜bytes !! 0 = Some v0⌝ ∗ PBytesAt γ base bytes ∗ PInstr (map_to_list bytes).*2 es0) ∗*)
           ( PTrue -∗
            wpd_def es s E
             (  P_pte_get_next_table'_data  γ γa   maddr  m  lsmap paddrs  entrypointer    rbpv  base v  qs qm  qp q P_frame ))∗ 
           
           (ir rsp ↦ᵣ num (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)))) ∗ 
           (ir rbp ↦ᵣ num (WordImpl.wminus maddr w8_64)) ∗
           (ir rsi ↦ᵣ num allocv) ∗
           (ir rdi ↦ᵣ num (entry ^& wone 64)) ∗
           (ir r8 ↦ᵣ num (entrypointer ^+ (natToWord 64 KERNBASE))) ∗
           (directtable_ptsto_v γa entrypointer v 1%Qp  ∗
              pte_pointsto_qm_qs_qp γ (entrypointer ^+ (natToWord 64 KERNBASE)) entrypointer  entry qp qs qm ∗
              ( (⌜ v > 2⌝ -∗ children γa v entry (entrypointer ^+ (natToWord 64 KERNBASE))) ∗
                  (⌜ v = 2⌝  -∗ children_bottom γa v entry (entrypointer ^+ (natToWord 64 KERNBASE))) ) ) ∗
           
           (ir r11 ↦ᵣ num (wone 64)) ∗
           (ir rax ↦ᵣ num ( entry ^& wone 64)) ∗
           P_frame 
           
       )%I.
  
    set currentiv' :=(WordImpl.wplus
                    (WordImpl.wplus
                       (WordImpl.wplus
                          (WordImpl.wplus
                             (WordImpl.wplus
                                (WordImpl.wplus
                                   (WordImpl.wplus
                                      (WordImpl.wplus
                                         (WordImpl.wplus
                                            (WordImpl.wplus iv
                                               (WordImpl.from_nat 64 3))
                                            WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1)
                                         (WordImpl.from_nat 64 7))
                                      (WordImpl.from_nat 64 7))
                                   (WordImpl.from_nat 64 7))
                                WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1)
                             (WordImpl.from_nat 64 3)) (WordImpl.from_nat 64 3))
                       WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1)
                    (WordImpl.from_nat 64 3)) .
     
   iApply  ( wpd_je_rel32
                γ E (alloc_path es (*iv*))     s
                L_entry_present_off 
                currentiv'
                        
                cr3val P m flagslistmcp  flagsmap 1 lsmap (delete entrypointer paddrs)
                 
 with
              "[]").    
      3:{

        unfold Pjmp.
        unfold Pirp.

        iFrame "Hcr3".
        unfold P.
        
        iSplitL "HQ HMpointstonext Hrsi Hrsp Hsf Hof Hpf Hr9 Hrax HPframe   Hr11 Hr8 Hzero Hrbx Hrcx Hrdx Hrdi  Hfromaddr Hrbp Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hmaddr Hret Hexistsid Hidmapsto Hventry HPost".
        {
          
          iSplitL "HQ".
          {
            iFrame "HQ".
          }
          iSplitL "HMpointstonext".
          {
            iFrame "HMpointstonext".
          }
          iSplitL "Hsf".
          {
            iFrame "Hsf".
          }
          iSplitL "Hof".
          {
            iFrame "Hof".
          }

          iSplitL "Hpf".
          {
            iFrame "Hpf".
          }
          iSplitL "Hr9".
          {
            iFrame "Hr9".
          }
          iSplitL "Hzero".
          {
            iFrame "Hzero".
          }
          iSplitL "Hrbx".
          {
            iFrame "Hrbx".
          }
          iSplitL "Hrcx".
          {
            iFrame "Hrcx".
          }
          iSplitL "Hrdx".
          {
            iFrame "Hrdx".
          }
          iSplitL "Hfromaddr".
          {
            iFrame "Hfromaddr".
          }
          iSplitL "Hrbp8".
          {
            iFrame "Hrbp8".
          }
          iSplitL "Hrbp16".
          {
            iFrame "Hrbp16".
          }
          iSplitL "Hrbp24".
          {
            iFrame "Hrbp24".
          }
           iSplitL "Hrbp32".
          {
            iFrame "Hrbp32".
          }
           iSplitL "Hrbp40".
          {
            iFrame "Hrbp40".
          }
           iSplitL "Hrbp48".
          {
            iFrame "Hrbp48".
          }
           iSplitL "Hrbp56".
          {
            iFrame "Hrbp56".
          }
           iSplitL "Hmaddr".
          {
            iFrame "Hmaddr".
          }
          iSplitL "Hret".
          {
            iFrame "Hret".
          }
            
          iSplitL "HPost".
          {
            iFrame "HPost".
            done.
          }

          iSplitL "Hrsp".
          {
            iFrame "Hrsp".
          }
          iSplitL "Hrbp".
          {
            iFrame "Hrbp".
          }
          iSplitL "Hrsi".
          {
            iFrame "Hrsi".
          }
          iSplitL "Hrdi".
          {
            iFrame "Hrdi".
          }
          iSplitL "Hr8".
          {
            iFrame "Hr8".
          }

          iSplitL "Hexistsid Hidmapsto Hventry".
          {
            iFrame "Hventry".
            iFrame "Hidmapsto".
            
            iFrame "Hexistsid".
          }
        iSplitL "Hr11".
          {
            iFrame "Hr11".
          }
          iSplitL "Hrax".
          {
            iFrame "Hrax".
          }
          iFrame "HPframe".
        }
        

        iSplitL "Hrip".
        {
          iFrame "Hrip".
        }
        iSplitL "Hrflags".
        {
          iFrame "Hrflags".
        }
        iSplitL "Hflagsauth".
        {
          iFrame "Hflagsauth".
        }
        iSplitL "Hzf".
        {
          iFrame "Hzf".
        }

             
        iSplitL "HPgasi".
        {
          unfold  wpd_mov_reg64_vmem64_base.P_gasi_id.
          unfold  wpd_jmp_je32.P_gasi_id.

          iDestruct "HPgasi" as "[Hgasiauthsmap Haspace]".
          iFrame "Hgasiauthsmap".
          unfold  is_addrspace_extended_id_flags.
          iSplitR.
          {
            iPureIntro.
            done.
          }
          unfold is_addrspace_extended_id.
          iFrame.
        }
        
     

          iDestruct  "Hp2v" as (bytesp2v vp2v) "Hp2v".
          iExists (p2v es).
          iExists bytesp2v.
          iExists vp2v.
          iDestruct "Hp2v" as "[HPbytesatP2V [% HPinstrP2V]]".
          
          iSplitR.
          {
            iPureIntro.
            done.
          }
          iFrame "HPinstrP2V".
          
          iSplitR.
          2:{
            iFrame "HPbytesatP2V".
          }
          
          iIntros "%".
          unfold wpd_def.
          
          iIntros "%".
          iIntros "[Hcr3 Hp2vpost]".
          iDestruct "Hp2vpost" as "[HP [Hrip [Hrflags [Hflagsauth [Hzf HPgasi]]]]]".          
          iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=1]> flagsmap) ZF (DfracOwn 1) 1 with "Hflagsauth") as "Hzflookup".
          iSpecialize ("Hzflookup" with "Hzf").
          iDestruct "Hzflookup" as "[% [Hflagsmapauth Hflagzf]]".
          specialize (Hflagsinv (<[ZF:=1]>flagsmap)).
          specialize (Hflagsinv (<[ZF:=0]>flagsmap)).
          specialize (Hflagsinv flagslistmcp).
          specialize (Hflagsinv ZF).

            destruct Hflagsinv as (Hflagsinvtrue & Hflagsinvfalse).
        
          
        assert( flags_set_contains flagslistmcp ZF = true) as Hcontainstrue.
        {
          apply Hflagsinvtrue.
          done.
        }
      
    (*
        unfold PCodeAt.
        iDestruct "" as (bytesallocpath vallocpath) "Hip2vallocpath".
        
        iExists (alloc_path es (*iv*)).
        iExists bytesallocpath.
        iExists vallocpath.
        
        iDestruct "Hip2vallocpath" as "[Hip2vallocpath [% Hinstr]]".
        
        iSplitR.
        {
          done.

        }
        iSplitR "Hip2vallocpath Hinstr".
        2:{
          iFrame "Hip2vallocpath".
          iFrame "Hinstr".
        }
        
     
  
        
        iIntros "%".
        unfold wpd_def.
        iIntros "%".
       
      
      iIntros "[Hcr3 Hpostjmp]".
      iDestruct "Hpostjmp" as "[HP [Hrip [Hrflags [Hflags HPgasi]]]]".
      iDestruct "HPgasi" as "[Hzf HPgasi]".
      (** * real proof fot the case sf = 0  starts here *)
      {
      iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflags") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hzf").
                   iDestruct "Hzflookup" as "[% [Hflags Hzf]]".
                   specialize (Hflagsinv (<[ZF:=1]>flagsmap)).
                   specialize (Hflagsinv (<[ZF:=0]>flagsmap)).
                   specialize (Hflagsinv flagslistmcp).
        specialize (Hflagsinv ZF).
        
        destruct Hflagsinv as (Hflagsinvtrue & Hflagsinvfalse).
        
        assert( flags_set_contains flagslistmcp ZF = false) as Hcontainsfalse.
        {
          apply Hflagsinvfalse.
          done.
        }

        *)
          
   

      unfold p2v.
        
      unfold P.
      unfold wpd_def.

      unfold Pjmpf.
      iDestruct "HPgasi" as "[Hzf HPgasi]".
      iDestruct "HP" as " [HQ [HMspacepointstonext [Hsf [Hof [Hpf [Hr9 [Hr10 [Hrbx [Hrcx [Hrdx
                       [frombase [Hrbp8 [Hrbp16 [Hrbp24 [Hrbp32 [ Hrbp40 [Hrbp48 [Hrbp56 [Hmaddr
              [ Hret  [Hpost  [Hrsp [Hrbp [Hrsi [Hrdi   [Hr8  [Hventry [Hone[ Hrax HPframe]]]]]]]]]]]]]]]]]]]]]]]]]]]]]".


      


     

      (*
 Hcr3 HQ HMspacepointstonext Hsf Hof Hpf Hr9 Hr10 Hrbx Hrcx Hrdx frombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hmaddr   Hret Hpost Hrsp Hrbp Hrsi Hrdi Hr8 Hventry Hone Hrax HPframe Hrip Hrflags HPgasi Hflagsmapauth Hflagzf

       *)
      

      
 iApply (wpd_mov_reg64_vmem64_off_rx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P_frame _
              with "[  HQ  HMspacepointstonext Hsf Hof Hpf Hr9 Hr10 Hrbx Hrcx Hrdx frombase  Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hmaddr   Hret Hpost Hrsp  Hrsi Hrdi Hr8 Hventry Hone    Hrflags  Hflagsmapauth Hflagzf]").
     3:{
       unfold wpd_mov_reg64_vmem64_off.P.
       iFrame "Hcr3".
       iFrame "Hrip".

      
         iFrame "Hrax".
         iFrame "HPframe".
         iFrame "Hrbp".
         iFrame "Hrbp8".
         unfold wpd_jmp_je32.P_gasi_id.
         unfold wpd_mov_reg64_vmem64_off.P_gasi_id.
         iDestruct "HPgasi" as "[HMstable [Hflags Hrest]]".
         iSplitL "Hzf".
         {
           
           iFrame "Hzf".
         }
         unfold addr_space_pickup_id_changed.
         unfold is_addrspace_extended_id.
         iFrame "Hrest".
         unfold addr_space_pickup_id_changed.
         iDestruct "Hflags" as (γa0) "Haspace".
         iExists γa0.
         iFrame "Haspace".

     }
     2:{
       done.
     }
     iIntros "%". 
     iIntros "[Hcr3 Hpost']".
     unfold wpd_mov_reg64_vmem64_off.P'.
     iDestruct "Hpost'" as "[Hrip [Hrax [Hrbp [Hrbp8 [HPgasi HPframe]]]]]".

     iDestruct "Hventry" as "[Hidmapsto [Hventry Hnext]]".
     unfold children.
      iApply (wpd_mov_reg64_ptemem64_base_id _ _ _ _ _ _ _ _ _ _ _  _ _ _ P_frame _ _ _ with
              "[  HQ  HMspacepointstonext Hsf Hof Hpf Hr9 Hr10 Hrbx Hrcx Hrdx frombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hmaddr   Hret Hpost Hrsp Hrbp Hrsi Hrdi   Hone    Hrflags Hidmapsto Hnext  Hflagsmapauth Hflagzf
]").
     3:{
       unfold  wpd_mov_vmem64_reg64_base.P.
       
       iFrame "Hcr3".
       iFrame "Hrip".
       iFrame "Hrax".
       
       iFrame "Hr8".
       iFrame "Hventry".
       iFrame "HPgasi".
       iFrame "HPframe".
      
     }
     2:{
       done.
     }

     iIntros "%".
     iIntros "[Hcr3 Hpostvmem64]".
     unfold wpd_mov_vmem64_reg64_base.P'.
     
     iDestruct "Hpostvmem64" as "[Hrip  [Hr8 [Hrax [Hventry [HPgasi HPframe ]]]]]".


     iApply(wpd_mov_reg64_reg64 _ _ _ _ _ _ _ _ _ P_frame cr3val
             with "[   HQ  HMspacepointstonext Hsf Hof Hpf Hr9 Hr10 Hrbx Hrcx Hrdx frombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hmaddr   Hret Hpost Hrsp Hrbp Hrsi Hrdi  Hventry Hone  Hidmapsto Hnext Hrflags HPgasi Hflagsmapauth Hflagzf

      
   ]").
   3:{
     unfold wpd_mov_reg64_reg64.P.
     iFrame "Hcr3".
      iDestruct "Hrip" as "[Hrip1 | Hrip2]".
       {
         iDestruct "Hrip1" as "[% Hrip]".
         destruct H16 as (Hrr&Hr2&Hr3&Hr4&Hr5&Hr6&Hr7&Hr8&Hr9&Hr10&Hr11&Hr12&Hr13). 
         destruct Hr5.
         done.
       }
       iDestruct "Hrip2" as "[% Hrip]".
       rename H16 into Handrip.
       
     iFrame "Hrip".
     iFrame "Hrax".
     iFrame "Hr8".
     iFrame "HPframe".
   }
   2:{
     done.
   }
   iIntros "%".
   iIntros "[Hcr3 Hpostrdircxsubrdi]".
   unfold wpd_mov_reg64_reg64.P'.
   iDestruct "Hpostrdircxsubrdi" as "[Hrip [Hr8 [Hrax HPframe]]]".

   iApply (wpd_shr_reg64_imm8 _ _ _  (WordImpl.from_nat 8 12) _ _ _   _ P_frame  cr3val  with
              "[  HQ  HMspacepointstonext Hsf Hof Hpf Hr9 Hr10 Hrbx Hrcx Hrdx frombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hmaddr   Hret Hpost Hrsp Hrbp Hrsi Hrdi Hr8 Hventry Hone  Hidmapsto Hnext HPgasi Hflagsmapauth Hflagzf

     ]").
   3:{
     unfold wpd_shr_reg64_imm8.P.
     
     iFrame "Hcr3".
     iFrame "Hrax".
     iFrame "Hrflags".
     iFrame "HPframe".
     iFrame "Hrip".
     }
     2:{
       done.
     }
     iIntros "%".
     iIntros "[Hcr3 Hpost']".
     iDestruct "Hpost'" as (flagslistr8resetcomplete'') "[Hrip  [Hrflags [Hrax HPframe]]]".

     iApply (wpd_mov_reg64_imm64 _ _ _ _ _ _    _ P_frame  with
            "[   HQ  HMspacepointstonext Hsf Hof Hpf Hr9 Hr10 Hrbx  Hrdx frombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hmaddr   Hret Hpost Hrsp Hrbp Hrsi Hrdi Hr8 Hventry Hone Hrax Hidmapsto Hnext  Hrflags HPgasi Hflagsmapauth Hflagzf           
      ]").
     3:{
       
             iFrame "Hrip".
             iFrame "HPframe".
             iFrame "Hrcx".
             iFrame "Hcr3".
           
           
   }
   2:{
     done.
   }
   iIntros "%". 
   iIntros "[Hcr3 Hpostrbx]".

   iDestruct "Hpostrbx" as "[Hrip [Hrcx HPframe]]".


    iApply (wpd_and_reg64_reg64 _ _ _ _ _ _ _ _ _ _ P_frame  with "[  HQ  HMspacepointstonext Hsf Hof Hpf Hr9 Hr10 Hrbx  Hrdx frombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hmaddr   Hret Hidmapsto Hnext Hpost Hrsp Hrbp Hrsi Hrdi Hr8 Hventry Hone  HPgasi Hflagsmapauth Hflagzf
  ]").
   3:{
     unfold P.
     unfold wpd_and_reg64_reg64.P.
     iFrame "Hcr3".
     iFrame "HPframe".
     iFrame "Hrip".
     iFrame "Hrax".
     iFrame "Hrcx".
     iFrame "Hrflags".
   }
   2:{
     done.
   }
   iIntros "%".
   iIntros "[Hcr3 Hpost']".
   unfold wpd_and_reg64_reg64.P'.
   
   iDestruct "Hpost'" as (flagslistrcxrsiand'')"[Hrip [Hrcx [Hrflags [Hrax HPframe ]]]]".

   iApply (wpd_shl_reg64_imm8  _ _ _ _ _ _ _ _  P_frame  cr3val  with
              "[  HQ  HMspacepointstonext Hsf Hof Hpf Hr9 Hr10 Hrbx Hrcx Hrdx frombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hmaddr   Hret Hpost Hrsp Hrbp Hrsi Hrdi Hr8 Hventry Hone Hidmapsto Hnext HPgasi Hflagsmapauth Hflagzf ]").
   3:{
     unfold wpd_shl_reg64_imm8.P.
     iFrame "Hrflags".
     iFrame "Hcr3".
     iFrame "HPframe".
     iFrame "Hrip".
     iFrame "Hrax".
     }
     2:{
       done.
     }
     iIntros "%".
     iIntros "[Hcr3 Hpost']".
     
     iDestruct "Hpost'" as (flaglistr8reset'''') "[Hrip [Hrflags [Hrax  HPframe]]]".

     iApply (wpd_mov_vmem64_reg64_off _ _ _ _ rbp _ _ _  (^~ (natToWord 32 24) ) rax _ _ (WordImpl.wminus maddr w8_64) _ cr3val _  _ P_frame
                                      
              with "[ HQ  HMspacepointstonext Hsf Hof Hpf Hr9 Hr10 Hrbx Hrcx Hrdx frombase Hrbp8 Hrbp16  Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hmaddr   Hret Hpost Hrsp  Hrsi Hrdi Hr8 Hventry Hone Hidmapsto Hnext  Hrflags  Hflagsmapauth Hflagzf
      ]").
    3:{
      unfold wpd_mov_vmem64_reg64_off.P.
      iFrame "Hcr3".
      iFrame "HPframe".
      iFrame "Hrax".
      iFrame "Hrip".
      iFrame "Hrbp24".
      iFrame "Hrbp".
      iFrame "HPgasi".
      
             
    }
    2:{
      done.
    }
    iIntros "%".
    iIntros "HPostrbpmov".
    iDestruct "HPostrbpmov" as "[Hcr3 HPostrbpmov]".
    unfold  wpd_mov_vmem64_reg64_off.P'.
    iDestruct "HPostrbpmov" as "[Hrip [Hrax [Hrbp [Hrbp24 [HPgasi HPframe]]]]]".
    

    
    iApply (wpd_mov_reg64_vmem64_off_rx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P_frame _
              with "[  HQ  HMspacepointstonext Hsf Hof Hpf Hr9 Hr10 Hrbx Hrcx Hrdx frombase Hrbp8 Hrbp16  Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hmaddr   Hret Hpost Hrsp  Hrsi Hrdi Hr8 Hventry Hone Hidmapsto  Hnext  Hrflags  Hflagsmapauth Hflagzf ]").
     3:{
       unfold wpd_mov_reg64_vmem64_off.P.
       iFrame "Hcr3".
             iFrame "Hrip".
             iFrame "HPframe".
             iFrame "Hrax".
         iFrame "Hrbp".
         iFrame "Hrbp24".
         
         iFrame "HPgasi".
           }
     
     2:{
       done.
     }
     iIntros "%". 
     iIntros "[Hcr3 Hpost']".
     unfold wpd_mov_reg64_vmem64_off.P'.
     iDestruct "Hpost'" as "[Hrip [Hrax [Hrbp [Hrbp24 [HPgasi HPframe]]]]]".

     iApply (wpd_mov_reg64_imm64 _ _ _ _ _ _    _ P_frame  with
              "[  HQ  HMspacepointstonext Hsf Hof Hpf Hr9 Hr10 Hrbx  Hrdx frombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hmaddr   Hret Hpost Hrsp Hrbp Hrsi Hrdi Hr8 Hventry Hone Hrax Hidmapsto  Hnext  Hrflags HPgasi Hflagsmapauth Hflagzf  ]"). 
     3:{
       
             iFrame "Hrip".
             iFrame "HPframe".
             iFrame "Hrcx".
             iFrame "Hcr3".
           
           
   }
   2:{
     done.
   }
   iIntros "%". 
   iIntros "[Hcr3 Hpostrbx]".

   iDestruct "Hpostrbx" as "[Hrip [Hrcx HPframe]]".

   Print virtual_pointsto.
   

   (*Hr9 Hr10 Hrsi Hrdx frombase Hrbp8 Hrbp16 Hrbp24  Hpost Hrdi Hr8 Hone Hrbp32 Hrbp48 Hrbp56 Hventry Hnextpaddr Hflags Hsf Hof Hpf Hrflags Hrbp Hrax Hret HPgasi Hrbx Hrsp next HBytesatpost Hcr3 Hrip Hrcx HPframe*)

   
   set entrypfn :=  (wshiftll (wshiftll  entry (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                    (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))).
   
(*
   unfold   pte_pointsto_qm_qs_qp .
   iDestruct "Hventry" as (γpte) "[HMptepointsto [Hstabeptepointsto Hpmapsopte]]".
 *)
 

   

   iAssert ((entry_present entry)cr3val) %I as "Hentryexists".
   {
     iPureIntro.
     done.
   }
   
   

   
   iApply (wpd_P2V _ _   _ _  _ _ _ _ _ _  _ _ _ qm P_frame cr3val with
            "[   HQ  Hventry  Hsf Hof Hpf Hr9 Hr10 Hrbx Hrdx frombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hmaddr   Hret Hpost Hrsp Hrbp Hrsi Hrdi Hr8  Hone  Hidmapsto Hnext  Hflagsmapauth Hflagzf]").
   3:{
     unfold P2V.
     
     iFrame "Hcr3".
     iFrame "HPframe".
     iFrame "Hrip".
     iFrame "Hrflags".
     iFrame "Hrcx".
     iFrame "Hrax".
        iFrame "HPgasi".
       iFrame "HMspacepointstonext".
       
       
     }
     2:{
       done.
     }
     iIntros "%".
     iIntros "[Hcr3 Hpostrdircxaddrax]".
     unfold P2V'.

     
     
     iDestruct "Hpostrdircxaddrax" as (flaglistsubrcxrdi' )  "[Hrip [Hrflags [Hcheck   [Hrcx [HMspacepointstonext  [HPgasi HPframe]]]]]]".

         
     iDestruct "Hcheck" as (wrax brax) "[% Hrax]".
         

     iAssert( ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝ ∗
               ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝)%I as "%".
     {
       iFrame "Hoverflow1".
     }
     
     destruct H26 as (H451&H452).
     
    
            
     specialize (H452
                  entrypfn
                  
                (natToWord 64 KERNBASE) wrax brax).
     specialize (H452 H25).

     
     iEval (rewrite H452) in "Hrax".
     
         

     (*
 HQ Hventry Hsf Hof Hpf Hr9 Hr10 Hrbx Hrdx frombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hmaddr   Hret Hpost Hrsp Hrbp Hrsi Hrdi Hr8 Hone Hflagsmapauth Hflagzf Hcr3 Hrip Hrflags Hrax Hrcx Hidframe HMspacepointstonext Hstablemapstonext Hpmapstonext Hvaliditycond Hptes HPgasi HPframe

      *)
  iApply (wpd_mov_vmem64_reg64_off _ _ _ _ rbp _ _ _  (^~ (natToWord 32 32) ) rax _ _ (WordImpl.wminus maddr w8_64) _ cr3val _  _ P_frame
                                      
              with "[ HQ Hventry Hsf Hof Hpf Hr9 Hr10 Hrbx Hrdx frombase Hrbp8 Hrbp16 Hrbp24 Hrbp40 Hrbp48 Hrbp56 Hmaddr   Hret Hpost Hrsp  Hrsi Hrdi Hr8 Hone Hflagsmapauth Hflagzf Hrflags Hidmapsto Hnext Hrcx  HMspacepointstonext       
      ]").
    3:{
      unfold wpd_mov_vmem64_reg64_off.P.
      iFrame "Hcr3".
      iFrame "HPframe".
      iFrame "Hrax".
      iFrame "Hrip".
      iFrame "Hrbp32".
      iFrame "Hrbp".
      iFrame "HPgasi".
      
             
    }
    2:{
      done.
    }
    iIntros "%".
    iIntros "HPostrbpmov".
    iDestruct "HPostrbpmov" as "[Hcr3 HPostrbpmov]".
    unfold  wpd_mov_vmem64_reg64_off.P'.
    iDestruct "HPostrbpmov" as "[Hrip [Hrax [Hrbp [Hrbp32 [HPgasi HPframe]]]]]".   
   
       
   iApply (wpd_mov_reg64_vmem64_off_rx _ _ _ _ _ _ _ _ _ _ _ _ _ _  _ P_frame _
              with "[ HQ Hventry Hsf Hof Hpf Hr9 Hr10 Hrbx Hrdx frombase Hrbp8 Hrbp16 Hrbp24  Hrbp40 Hrbp48 Hrbp56 Hmaddr   Hret Hpost Hrsp  Hrsi Hrdi Hr8 Hone Hflagsmapauth Hflagzf Hidmapsto Hnext  Hrflags  Hrcx  HMspacepointstonext    ]").
     3:{
       unfold wpd_mov_reg64_vmem64_off.P.
       iFrame "Hcr3".
             iFrame "Hrip".
             iFrame "HPframe".
             iFrame "Hrax".
         iFrame "Hrbp".
         iFrame "Hrbp32".
         
         iFrame "HPgasi".
           }
     
     2:{
       done.
     }
     iIntros "%". 
     iIntros "[Hcr3 Hpost']".
     unfold wpd_mov_reg64_vmem64_off.P'.
     iDestruct "Hpost'" as "[Hrip [Hrax [Hrbp [Hrbp32 [HPgasi HPframe]]]]]".
   
      iApply (wpd_mov_vmem64_reg64_off _ _ _ _ rbp _ _ _  (^~ (natToWord 32 16) ) rax _ _ (WordImpl.wminus maddr w8_64) _ cr3val _  _ P_frame
                                      
              with "[HQ Hventry Hsf Hof Hpf Hr9 Hr10 Hrbx Hrdx frombase Hrbp8  Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hmaddr   Hret Hpost Hrsp  Hrsi Hrdi Hr8 Hone Hflagsmapauth Hflagzf  Hidmapsto Hnext  Hrflags  Hrcx  HMspacepointstonext ]").
    3:{
      unfold wpd_mov_vmem64_reg64_off.P.
      iFrame "Hcr3".
      iFrame "HPframe".
      iFrame "Hrax".
      iFrame "Hrip".
      iFrame "Hrbp16".
      iFrame "Hrbp".
      iFrame "HPgasi".
      
             
    }
    2:{
      done.
    }
    iIntros "%".
    iIntros "HPostrbpmov".
    iDestruct "HPostrbpmov" as "[Hcr3 HPostrbpmov]".
    unfold  wpd_mov_vmem64_reg64_off.P'.
    iDestruct "HPostrbpmov" as "[Hrip [Hrax [Hrbp [Hrbp16 [HPgasi HPframe]]]]]".   


     iApply (wpd_mov_reg64_vmem64_off_rx _ _ _ _ _ _ _ _ _ _ _ _ _ _  _ P_frame _
              with "[ HQ Hventry Hsf Hof Hpf Hr9 Hr10 Hrbx Hrdx frombase Hrbp8 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hmaddr   Hret Hpost Hrsp  Hrsi Hrdi Hr8 Hone Hflagsmapauth Hflagzf Hrflags Hidmapsto Hnext Hrcx  HMspacepointstonext  ]").
     3:{
       unfold wpd_mov_reg64_vmem64_off.P.
       iFrame "Hcr3".
             iFrame "Hrip".
             iFrame "HPframe".
             iFrame "Hrax".
         iFrame "Hrbp".
         iFrame "Hrbp16".
         
         iFrame "HPgasi".
           }
     
     2:{
       done.
     }
     iIntros "%". 
     iIntros "[Hcr3 Hpost']".
     unfold wpd_mov_reg64_vmem64_off.P'.
     iDestruct "Hpost'" as "[Hrip [Hrax [Hrbp [Hrbp16 [HPgasi HPframe]]]]]".

     iApply (wpd_add_reg64_imm32 _ _ _ rsp _   _ _  (natToWord 32 32)  cr3val   P_frame
              with "[ HQ Hventry Hsf Hof Hpf Hr9 Hr10 Hrbx Hrdx frombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hmaddr   Hret Hpost  Hrbp Hrsi Hrdi Hr8 Hone Hflagsmapauth Hflagzf Hrax Hrcx  Hidmapsto Hnext  HMspacepointstonext  HPgasi ]").
     3:{
       unfold wpd_add_reg64_imm32.P.
      iFrame "Hrflags".
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrsp".
      iFrame "HPframe".
    }
    2:{
      done.
    }
    
    unfold wpd_def.
    iIntros "%".
    iIntros "HPostsub".

    iDestruct "HPostsub" as "[Hcr3 HPostsub]".
    iDestruct "HPostsub" as (flaglistpop) "[Hrip [Hrflags [Hzerocheck HPframe ]]]".
    
    iDestruct "Hzerocheck" as (wpoprsp  bpoprsp) "[% Hrsp]".

    unfold VirtMemImpl.address_minus in H31.

    
    rename H30 into Hroverflowpoprsp.
    
    
       iAssert( ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝ ∗
              ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝)%I as "%";first by auto.

       destruct H30 as (H951&H952).
     
    
            
     specialize (H952
                   (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)))
                (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)) wpoprsp bpoprsp).
     specialize (H952 H31).

     
     iEval (rewrite H952) in "Hrsp".


Print wpd_pop_reg64.P.

Print wpd_pop_reg64.P'.

              iApply (wpd_pop_reg64 _ _ _ _ _ _ _ _  _ _ _  _ P_frame  _ _ with
                  "[ HQ Hventry Hsf Hof Hpf Hr9 Hr10 Hrbx Hrdx  Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hmaddr   Hret Hpost   Hrsi Hrdi Hr8 Hone Hflagsmapauth Hflagzf Hidmapsto Hnext  Hrflags Hrax Hrcx  HMspacepointstonext   ]").
              3:{
                unfold wpd_pop_reg64.P.
                iFrame "Hcr3".
                iFrame "Hrsp".
                iFrame "Hrip".
                iFrame "Hrbp".
                iFrame "HPgasi".
                iFrame "HPframe".

                
                iEval (rewrite  (dummy_8 maddr)) in "frombase".
                iFrame "frombase".
         }
         2:{
           done.
         }
         iIntros "%".
         iIntros "[Hcr3 Hpopped]".
         unfold P'.
         iDestruct  "Hpopped" as "[Hrip [Hrbp [Hrsp [frombase [HPgasi HPframe]]]]]".

         

         
         
         iApply (wpd_ret _ _ _ _ PTrue  _ _  _ _ _ _ P_frame cr3val _ with
                  "[  HQ Hventry Hsf Hof Hpf Hr9 Hr10 Hrbx Hrdx frombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56     Hpost  Hrbp Hrsi Hrdi Hr8 Hone Hflagsmapauth Hflagzf Hidmapsto  Hnext Hrflags Hrax Hrcx  HMspacepointstonext    ]").
         3:{
           unfold wpd_ret.P.
           iFrame "HPgasi".
           iFrame "Hcr3".
           iFrame "HPframe".
           iFrame "Hrip".
           iFrame "Hrsp".
           
           rewrite <- dummy_eq.
           iFrame "Hmaddr".
           unfold VirtMemImpl.address_plus.
           unfold w8_64_aligned.
          
           iFrame "Hret".
         }
         2:{
          done.
         }
         iIntros "%".
         iIntros "[Hcr3 Hpost']".
         unfold wpd_ret.P'.
         iDestruct "Hpost'" as "[% [Hrip [Hrsp [Hmaddr [HPgasi HPframe]]]]]".
         iApply "Hpost".
   {
            done.
          }
          {
            done.
          }
          
          iFrame "Hcr3".

   
   unfold P_pte_get_next_table'_data.

   iExists entry.
   
   iExists (<[ZF:=1]> flagsmap).
   iExists flaglistpop.
   iExists (natToWord 64 KERNBASE).
   iExists rdv.
   
   iExists  (entry ^& wone 64).
   iExists entrypfn.
   iExists r9v.
   
   iExists  (entrypointer ^+ natToWord 64 KERNBASE).
   iExists (entrypfn ^+ natToWord 64 KERNBASE) .
   iExists (entrypfn ^+ natToWord 64 KERNBASE) .
   (*iExists rbpv40.*)
   iExists rbpv48.
   iExists rbpv56.
   iExists allocv.
   
   iExists entry.

   
   
       
          
          iAssert ((Pflags_random (DfracOwn 1)) cr3val)%I with "[Hsf Hof Hpf Hflagzf]" as "Hflags".
          {
            unfold Pflags_random.
            iExists 1, bof, bpf, bsf.
            iFrame.
          }
          iFrame "Hflags".
          

           iFrame "Hrdi".

   
          iFrame "Hr9".
          iFrame "Hr10".
          iFrame "Hrsi".
          iFrame "Hrdx". 
(*          iSplitL "".
          {
            done.
          }
          
 *)
          iSplitL "Hidmapsto".
          {
            iFrame "Hidmapsto".
          }
          
          iSplitL "Hventry".
          {
            unfold pte_initialized.
            iFrame "Hventry".
          }

          
          iSplitL " Hflagsmapauth".
          {
            iFrame "Hflagsmapauth".
            
          }


          iSplitL "Hrflags".
          {
            iFrame "Hrflags".
          }
          
          iSplitL "Hrbp".
          {
             iFrame "Hrbp".

          }

            assert (Hmin48inner :
                       ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 40))
                         ^+ sign_extend_to64 (^~ (natToWord 32 8))  = ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))).
              {
                reflexivity.
              }
            assert(Hmin48 : (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 40))
                               ^+ sign_extend_to64 (^~ (natToWord 32 8))) =
                              (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48)))
                  ).
            {
             
              rewrite <-Hmin48inner.
              rewrite <- (@Radd_assoc _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
              
              rewrite Radd_comm; try apply wring.
              
              reflexivity.
            }

          iSplitL "Hrbp48".
          {
            rewrite    (minus_40 maddr).
            
              rewrite <-Hmin48inner.
             (* rewrite <- (@Radd_assoc _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
              
              rewrite Radd_comm; try apply wring.
              
              reflexivity.
            }*)
            rewrite Hmin48.
            iFrame "Hrbp48".
          }

           assert (Hmin56inner :
                      ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 40))
     ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 16))  = ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 56))).
              {
                reflexivity.
              }
              
          iSplitL "Hrbp56".
          {

            rewrite minus_40.
            rewrite <-Hmin56inner.
            rewrite <- (@Radd_assoc _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
              
         
           
            iFrame "Hrbp56".
          }
          iSplitL "Hrax".
          {
            unfold table_root.
            iFrame "Hrax".
          }
          iSplitL "Hrcx".
          {
            iFrame "Hrcx".
          }
          iSplitL "Hrbp32".
          {
            iFrame "Hrbp32".
          }

          iSplitL "HMspacepointstonext".
          {
            iFrame "HMspacepointstonext".
          }
          
          iSplitL "frombase".
          {

            rewrite dummy_8.
            iEval(  rewrite   <- (dummy_8 maddr)) in "frombase".
            iFrame "frombase".
          }
          iSplitL "Hrbp8".
          {
            
            iFrame "Hrbp8".
          }
          
          iSplitL "Hrbp16".
          {
            
            iFrame "Hrbp16".
          }
          iSplitL "Hrbp24".
          {
            
            iFrame "Hrbp24".
          }

          iSplitL "Hr8".
          {
            iFrame "Hr8".
          }
          iSplitL "Hone".
          {
            iFrame "Hone".
          }
         (* iSplitL "Hrbx".
          {
            
          
            iFrame "Hrbx".
          }
          

          iSplitL "Hrbp40".
          {
            rewrite <- (minus_40 maddr).
            iFrame "Hrbp40".
          }

          iSplitL "Hrip".
          {
            iFrame "Hrip".
          }
          iSplitL "Hrsp".
          {
            rewrite <- dummy_eq.
            iFrame "Hrsp".
          }*)
          iSplitL "Hmaddr".
          {
            rewrite <- dummy_eq.
            iFrame "Hmaddr".
          }
          
          iSplitL "HPgasi".
          {
             
             iFrame "HPgasi".
          }
          
          iFrame "HPframe".
          unfold children_v.
          unfold children.
          iDestruct "Hnext" as "[Hnext Hnextbottom]".
          iSplitL "Hnext".
          {
            auto.
            iIntros "%".
            iIntros "Hv2".
            iSpecialize ("Hnext" with "Hv2").
            
            assert (v >1 ); first by lia.
   
         iAssert (⌜ (wordToN (entry ^& wone 64) + wordToN (^~ (wone 64)))%N = 0%N ∧ v > 1 ⌝)%I as "Hguard"; first by done.
          iAssert (⌜ v > 2⌝)%I as "Hguard'"; first by done.
          iSpecialize ("Hnext" with "Hguard").
          iSpecialize ("Hnext" with "Hguard'").
          
          iFrame "Hnext".
          }
           auto.
            iIntros "%".
            iIntros "Hv2".
            iSpecialize ("Hnextbottom" with "Hv2").
            
            assert (v >1 ); first by lia.
   
         iAssert (⌜ (wordToN (entry ^& wone 64) + wordToN (^~ (wone 64)))%N = 0%N ∧ v > 1 ⌝)%I as "Hguard"; first by done.
          iAssert (⌜ v = 2⌝)%I as "Hguard'"; first by done.
          iSpecialize ("Hnextbottom" with "Hguard").
          iSpecialize ("Hnextbottom" with "Hguard'").
          
          iFrame "Hnextbottom".
      }
      2:{
        done.
      }
      
      unfold wpd_def.
      iIntros "%".
      iIntros "[Hcr3 Hjmpf]".
      unfold Pjmpf.
      iDestruct "Hjmpf" as "[HP [Hflags  Hrest]]".
      iDestruct "Hflags" as "[Hflags [Hzf %]]".

      iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap) ZF (DfracOwn 1) 0 with "Hflags") as "Hzflookup".
                   iSpecialize ("Hzflookup" with "Hzf").
                   iDestruct "Hzflookup" as "[% [Hflagsmapauth Hflagzf]]".
                   specialize (Hflagsinv (<[ZF:=1]>flagsmap)).
                   specialize (Hflagsinv (<[ZF:=0]>flagsmap)).
                   specialize (Hflagsinv flagslistmcp).
        specialize (Hflagsinv ZF).
        
        destruct Hflagsinv as (Hflagsinvtrue & Hflagsinvfalse).
        
          
        assert( flags_set_contains flagslistmcp ZF = true) as Hcontainstrue.
        {
          apply Hflagsinvtrue.
          done.
        }
        rewrite Hcontainstrue in H11.
        inversion H11.
        Unshelve.
        - done.
        - done.
        - done.

Qed.

End pte_get_next_table.
