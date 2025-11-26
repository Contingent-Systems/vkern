(*
---------------------------------------------------------------------------------
| Title: pte_walk_verbose.v                                                      |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |
|                                                                                |
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| C-Signature: pte_t *walkpgdir_succ(pte_t *pml4, const void *va)                |
| Desc: This file proves the .s dump of the function walking the page-table      |
| starting from the root table address (pml4) for virtual address (va) to locate |
| the L1 entry address in return                                                 |
|                                                                                |
|                                                                                |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
| pte_walk_page_verbose.v implements Figure 12                                   |
|                                                                                |
-------------------------------------------------------------------------------
 *)
(*
00000000000003e0 <walkpgdir_succ>:
pte_t *walkpgdir_succ(pte_t *pml4, const void *va) {
 3e0:	55                   	push   %rbp
 3e1:	48 89 e5             	mov    %rsp,%rbp
 3e4:	48 83 ec 40          	sub    $0x40,%rsp
 3e8:	48 89 7d f8          	mov    %rdi,-0x8(%rbp)
 3ec:	48 89 75 f0          	mov    %rsi,-0x10(%rbp)
    pte_t *pml4_entry = &pml4[PML4EX(va)];
 3f0:	48 8b 75 f8          	mov    -0x8(%rbp),%rsi
 3f4:	48 8b 7d f0          	mov    -0x10(%rbp),%rdi
 3f8:	48 c1 ef 27          	shr    $0x27,%rdi
 3fc:	48 81 e7 ff 01 00 00 	and    $0x1ff,%rdi
 403:	48 c1 e7 03          	shl    $0x3,%rdi
 407:	48 01 fe             	add    %rdi,%rsi
 40a:	48 89 75 e8          	mov    %rsi,-0x18(%rbp)

    pte_t *pdp = pte_get_next_table_succ(pml4_entry);
 40e:	48 8b 7d e8          	mov    -0x18(%rbp),%rdi
 412:	e8 a9 fc ff ff       	callq  c0 <pte_get_next_table_succ>
 417:	48 89 45 e0          	mov    %rax,-0x20(%rbp)

    pte_t *pdp_entry = &pdp[PDPEX(va)];
 41b:	48 8b 45 e0          	mov    -0x20(%rbp),%rax
 41f:	48 8b 75 f0          	mov    -0x10(%rbp),%rsi
 423:	48 c1 ee 1e          	shr    $0x1e,%rsi
 427:	48 81 e6 ff 01 00 00 	and    $0x1ff,%rsi
 42e:	48 c1 e6 03          	shl    $0x3,%rsi
 432:	48 01 f0             	add    %rsi,%rax
 435:	48 89 45 d8          	mov    %rax,-0x28(%rbp)

    pte_t *pd = pte_get_next_table_succ(pdp_entry);
 439:	48 8b 7d d8          	mov    -0x28(%rbp),%rdi
 43d:	e8 7e fc ff ff       	callq  c0 <pte_get_next_table_succ>
 442:	48 89 45 d0          	mov    %rax,-0x30(%rbp)

    pte_t *pd_entry = &pd[PDEX(va)];
 446:	48 8b 45 d0          	mov    -0x30(%rbp),%rax
 44a:	48 8b 75 f0          	mov    -0x10(%rbp),%rsi
 44e:	48 c1 ee 15          	shr    $0x15,%rsi
 452:	48 81 e6 ff 01 00 00 	and    $0x1ff,%rsi
 459:	48 c1 e6 03          	shl    $0x3,%rsi
 45d:	48 01 f0             	add    %rsi,%rax
 460:	48 89 45 c8          	mov    %rax,-0x38(%rbp)

    pte_t *pt = pte_get_next_table_succ(pd_entry);
 464:	48 8b 7d c8          	mov    -0x38(%rbp),%rdi
 468:	e8 53 fc ff ff       	callq  c0 <pte_get_next_table_succ>
 46d:	48 89 45 c0          	mov    %rax,-0x40(%rbp)

    return &pt[PTEX(va)];
 471:	48 8b 45 c0          	mov    -0x40(%rbp),%rax
 475:	48 8b 75 f0          	mov    -0x10(%rbp),%rsi
 479:	48 c1 ee 0c          	shr    $0xc,%rsi
 47d:	48 81 e6 ff 01 00 00 	and    $0x1ff,%rsi
 484:	48 c1 e6 03          	shl    $0x3,%rsi
 488:	48 01 f0             	add    %rsi,%rax
 48b:	48 83 c4 40          	add    $0x40,%rsp
 48f:	5d                   	pop    %rbp
 490:	c3                   	retq   
 491:	66 2e 0f 1f 84 00 00 00 00 00 	nopw   %cs:0x0(%rax,%rax,1)
 49b:	0f 1f 44 00 00       	nopl   0x0(%rax,%rax,1)  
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
  addrspace
  mem_rules
  pte_defs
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
pte_get_next_table_verbose.

From AMD64 Require Import   Word Instructions .


Require Import List.
Require Import AMD64.PhysMem.


  Section pte_walk.
    Context `{!heapG Σ} `{!addrspaceG Σ} `{!MaddrspaceG Σ}  `{!gen_memG (word 64) (nat) (word 8) Σ}  `{!gen_flagGS flags nat Σ} `{!directmappingG  Σ}.

     (** *Code Block Labels *)
     Parameter L_get_next_func : word 64.
     Parameter L_get_next_table_func : word 64.
     
     (** *Control-Flow Blocks *)
     Definition return_1 es :=
      (ISeq  (ISingleton (mov (mov_mem64_reg64 (addressing_offset (^~ (natToWord 32 32)) rbp)   rax)))
      (ISeq (ISingleton (mov (mov_reg64_mem64 rax (addressing_offset (^~ (natToWord 32 32)) rbp)  )))
      (ISeq (ISingleton  (mov (mov_reg64_mem64 rsi (addressing_offset (^~ (natToWord 32 16)) rbp))))
      (ISeq (ISingleton  (shr (shift_reg64_imm8 rsi (WordImpl.from_nat 8 30))))
      (ISeq (ISingleton   (Instructions.and (arith_reg64_imm32 rsi (natToWord 32 511))))
      (ISeq (ISingleton  (shl (shift_reg64_imm8 rsi (WordImpl.from_nat 8 3))))
      (ISeq (ISingleton   (add (arith_reg64_reg64 rax rsi)))
      (ISeq (ISingleton (mov (mov_mem64_reg64 (addressing_offset (^~ (natToWord 32 40)) rbp)   rax)))
      (ISeq (ISingleton  (mov (mov_reg64_mem64 rdi (addressing_offset (^~ (natToWord 32 40)) rbp))))
      (ISeq (ISingleton (mov (mov_reg64_imm64 rbx L_get_next_func)))
      (ISeq (ISingleton (call (callind rbx)))
      (ISeq (ISingleton (mov (mov_mem64_reg64 (addressing_offset (^~ (natToWord 32 48)) rbp)   rax)))
      (ISeq (ISingleton (mov (mov_reg64_mem64 rax (addressing_offset (^~ (natToWord 32 48)) rbp)  )))
      (ISeq (ISingleton  (mov (mov_reg64_mem64 rsi (addressing_offset (^~ (natToWord 32 16)) rbp))))
      (ISeq (ISingleton  (shr (shift_reg64_imm8 rsi (WordImpl.from_nat 8 15))))
      (ISeq (ISingleton   (Instructions.and (arith_reg64_imm32 rsi (natToWord 32 511))))
      (ISeq (ISingleton  (shl (shift_reg64_imm8 rsi (WordImpl.from_nat 8 3))))
      (ISeq (ISingleton   (add (arith_reg64_reg64 rax rsi)))
      (ISeq (ISingleton (mov (mov_mem64_reg64 (addressing_offset (^~ (natToWord 32 56)) rbp)   rax)))
      (ISeq (ISingleton  (mov (mov_reg64_mem64 rdi (addressing_offset (^~ (natToWord 32 56)) rbp))))
      (ISeq (ISingleton (mov (mov_reg64_imm64 rbx L_get_next_func)))
      (ISeq (ISingleton (call (callind rbx)))
      (ISeq (ISingleton (mov (mov_mem64_reg64 (addressing_offset (^~ (natToWord 32 64)) rbp)   rax)))
      (ISeq (ISingleton (mov (mov_reg64_mem64 rax (addressing_offset (^~ (natToWord 32 64)) rbp)  )))
      (ISeq (ISingleton (mov (mov_reg64_mem64 rsi (addressing_offset (^~ (natToWord 32 16)) rbp) )))
      (ISeq (ISingleton  (shr (shift_reg64_imm8 rsi (WordImpl.from_nat 8 12))))
      (ISeq (ISingleton   (Instructions.and (arith_reg64_imm32 rsi (natToWord 32 511))))
      (ISeq (ISingleton  (shl (shift_reg64_imm8 rsi (WordImpl.from_nat 8 3))))
      (ISeq (ISingleton   (add (arith_reg64_reg64 rax rsi)))
      (ISeq (ISingleton (add (arith_reg64_imm32 rsp (WordImpl.from_nat 32 64))))
      (ISeq (ISingleton (pop (pop_reg64 rbp )))
      (ISeq (ISingleton ret) es)))))))))))))))))))))))))))))))).
  

     Definition  return_2 es :=
     (ISeq (ISingleton (mov (mov_mem64_reg64 (addressing_offset (^~ (natToWord 32 48)) rbp)   rax)))
      (ISeq (ISingleton (mov (mov_reg64_mem64 rax (addressing_offset (^~ (natToWord 32 48)) rbp)  )))
      (ISeq (ISingleton  (mov (mov_reg64_mem64 rsi (addressing_offset (^~ (natToWord 32 16)) rbp))))
      (ISeq (ISingleton  (shr (shift_reg64_imm8 rsi (WordImpl.from_nat 8 15))))
      (ISeq (ISingleton   (Instructions.and (arith_reg64_imm32 rsi (natToWord 32 511))))
      (ISeq (ISingleton  (shl (shift_reg64_imm8 rsi (WordImpl.from_nat 8 3))))
      (ISeq (ISingleton   (add (arith_reg64_reg64 rax rsi)))
      (ISeq (ISingleton (mov (mov_mem64_reg64 (addressing_offset (^~ (natToWord 32 56)) rbp)   rax)))
      (ISeq (ISingleton  (mov (mov_reg64_mem64 rdi (addressing_offset (^~ (natToWord 32 56)) rbp))))
      (ISeq (ISingleton (mov (mov_reg64_imm64 rbx L_get_next_func)))
      (ISeq (ISingleton (call (callind rbx)))
      (ISeq (ISingleton (mov (mov_mem64_reg64 (addressing_offset (^~ (natToWord 32 64)) rbp)   rax)))
      (ISeq (ISingleton (mov (mov_reg64_mem64 rax (addressing_offset (^~ (natToWord 32 64)) rbp)  )))
      (ISeq (ISingleton (mov (mov_reg64_mem64 rsi (addressing_offset (^~ (natToWord 32 16)) rbp) )))
      (ISeq (ISingleton  (shr (shift_reg64_imm8 rsi (WordImpl.from_nat 8 12))))
      (ISeq (ISingleton   (Instructions.and (arith_reg64_imm32 rsi (natToWord 32 511))))
      (ISeq (ISingleton  (shl (shift_reg64_imm8 rsi (WordImpl.from_nat 8 3))))
      (ISeq (ISingleton   (add (arith_reg64_reg64 rax rsi)))
      (ISeq (ISingleton (add (arith_reg64_imm32 rsp (WordImpl.from_nat 32 64))))
      (ISeq (ISingleton (pop (pop_reg64 rbp )))
         (ISeq (ISingleton ret) es))))))))))))))))))))).

     Definition  return_3 es :=
         (ISeq (ISingleton (mov (mov_mem64_reg64 (addressing_offset (^~ (natToWord 32 64)) rbp)   rax)))
      (ISeq (ISingleton (mov (mov_reg64_mem64 rax (addressing_offset (^~ (natToWord 32 64)) rbp)  )))
      (ISeq (ISingleton (mov (mov_reg64_mem64 rsi (addressing_offset (^~ (natToWord 32 16)) rbp) )))
      (ISeq (ISingleton  (shr (shift_reg64_imm8 rsi (WordImpl.from_nat 8 12))))
      (ISeq (ISingleton   (Instructions.and (arith_reg64_imm32 rsi (natToWord 32 511))))
      (ISeq (ISingleton  (shl (shift_reg64_imm8 rsi (WordImpl.from_nat 8 3))))
      (ISeq (ISingleton   (add (arith_reg64_reg64 rax rsi)))
      (ISeq (ISingleton (add (arith_reg64_imm32 rsp (WordImpl.from_nat 32 64))))
      (ISeq (ISingleton (pop (pop_reg64 rbp )))
         (ISeq (ISingleton ret) es)))))))))).
     
  
     Definition alloc_addr iv :=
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
                           (WordImpl.from_nat 64 3)) (WordImpl.from_nat 64 5))
                     WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1)
                  (WordImpl.from_nat 64 7))
             (WordImpl.from_nat 64 11)
             ^+ WordImpl.from_nat 64 2).

     
     Definition get_next_table_call_1 iv :=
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
                                  (WordImpl.wplus
                                     (WordImpl.wplus
                                        (WordImpl.wplus (WordImpl.wplus iv (WordImpl.from_nat 64 3))
                                           WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1)
                                        (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
                         (WordImpl.from_nat 64 4)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 4)) (WordImpl.from_nat 64 3)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
       (WordImpl.from_nat 64 11)) .
  

     Definition ret1_addr iv := (WordImpl.wplus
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
                                                  (WordImpl.wplus
                                                     (WordImpl.wplus (WordImpl.wplus iv (WordImpl.from_nat 64 3))
                                                        WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1)
                                                     (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
                                      (WordImpl.from_nat 64 4)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 4)) (WordImpl.from_nat 64 3)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
                    (WordImpl.from_nat 64 11)).
     Definition ret2_addr iv := (WordImpl.wplus
       (WordImpl.wplus
          (WordImpl.wplus
             (WordImpl.wplus
                (WordImpl.wplus
                   (WordImpl.wplus
                      (WordImpl.wplus
                         (WordImpl.wplus (WordImpl.wplus (WordImpl.wplus( (ret1_addr iv) ^+ WordImpl.from_nat 64 2) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
                         (WordImpl.from_nat 64 4)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 4)) (WordImpl.from_nat 64 3)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
       (WordImpl.from_nat 64 11)).

    Definition ret3_addr iv :=

   (WordImpl.wplus
                    (WordImpl.wplus
                       (WordImpl.wplus
                          (WordImpl.wplus
                             (WordImpl.wplus
                                (WordImpl.wplus
                                   (WordImpl.wplus
                                      (WordImpl.wplus
                                         (WordImpl.wplus (WordImpl.wplus
                                                            (WordImpl.wplus
                    (WordImpl.wplus
                       (WordImpl.wplus
                          (WordImpl.wplus
                             (WordImpl.wplus
                                (WordImpl.wplus
                                   (WordImpl.wplus
                                      (WordImpl.wplus
                                         (WordImpl.wplus
                                            (WordImpl.wplus ((WordImpl.wplus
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
                                                  (WordImpl.wplus
                                                     (WordImpl.wplus (WordImpl.wplus iv (WordImpl.from_nat 64 3))
                                                        WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1)
                                                     (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
                                      (WordImpl.from_nat 64 4)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 4)) (WordImpl.from_nat 64 3)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
                    (WordImpl.from_nat 64 11)) ^+ WordImpl.from_nat 64 2)
                                               (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
                                         (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 4))
                                   (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 4)) 
                             (WordImpl.from_nat 64 3)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
                    (WordImpl.from_nat 64 11) ^+ WordImpl.from_nat 64 2)
                                                            (WordImpl.from_nat 64 7))
                                            (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
                                      (WordImpl.from_nat 64 4)) (WordImpl.from_nat 64 7)) 
                                (WordImpl.from_nat 64 4)) (WordImpl.from_nat 64 3)) (WordImpl.from_nat 64 7))
                       (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 11)).

    (** *TODO: remove already exists in pte_defs *)
    Definition children_2 γa (va:word 64) vai l2eval : vProp Σ := λ cr3val, ([∗ list] k↦y ∈ seq 0 511,(* if decide (k = wordToNat (offset_of_vaddr_l2 va)) then emp else *) directtable_ptsto γa (natToWord 64 (wordToNat (table_root l2eval) + y * 8)) (4 - 1 - 1 - 1) 1%Qp ∗
                                                                ⌜(2 = 4
                                                    → k =
                                                      wordToNat
                                                        (offset_of_vaddr_l4
                                                           vai))
                                                   ∧ (2 = 3
                                                      → k =
                                                        wordToNat
                                                          (offset_of_vaddr_l3
                                                             vai))
                                                     ∧ (2 = 2
                                                        → k =
                                                          wordToNat
                                                            (offset_of_vaddr_l2
                                                               vai))⌝
                                                              )%I.

    Definition children_3 γa (va:word 64) vai l3eval : vProp Σ :=  λ cr3val ,
        (    [∗ list] k↦y ∈ seq 0 511, (*if decide (k = wordToNat (offset_of_vaddr_l3 va)) then emp else *) directtable_ptsto γa (natToWord 64 (wordToNat (table_root l3eval) + y * 8)) (3 - 1) 1%Qp ∗
                                                                                                        ⌜(3 = 4
                                                    → k =
                                                      wordToNat
                                                        (offset_of_vaddr_l4
                                                           vai))
                                                   ∧ (3 = 3
                                                      → k =
                                                        wordToNat
                                                          (offset_of_vaddr_l3
                                                             vai))
                                                     ∧ (3 = 2
                                                        → k =
                                                          wordToNat
                                                            (offset_of_vaddr_l2
                                                               vai))⌝
        )%I.
     Definition children_3_v γa (va:word 64) vai l3eval : vProp Σ :=  λ cr3val ,
        (    [∗ list] k↦y ∈ seq 0 511, if decide (k = wordToNat (offset_of_vaddr_l3 va)) then emp else  directtable_ptsto γa (natToWord 64 (wordToNat (table_root l3eval) + y * 8)) (3 - 1) 1%Qp ∗
                                                                                                        ⌜(3 = 4
                                                    → k =
                                                      wordToNat
                                                        (offset_of_vaddr_l4
                                                           vai))
                                                   ∧ (3 = 3
                                                      → k =
                                                        wordToNat
                                                          (offset_of_vaddr_l3
                                                             vai))
                                                   (*  ∧ (3 = 2
                                                        → k =
                                                          wordToNat
                                                            (offset_of_vaddr_l2
                                                               vai))*)⌝
        )%I.
     
    Definition children γa level mvalid va : vProp Σ  :=λ cr3val, (⌜(wordToN (mvalid ^& wone 64) + wordToN (^~ (wone 64)))%N = 0%N ∧ level > 1⌝ -∗
          ⌜ level >2 ⌝ -∗         [∗ list] i ∈ seq 0 511, 
                                                                 directtable_ptsto γa (natToWord 64 (wordToNat (table_root mvalid) + i * 8))   (level - 1) 1%Qp ∗
                                                                   ⌜ (level = 4 -> i =  wordToNat (offset_of_vaddr_l4 va )) ∧
                                                                   (level = 3 -> i =  wordToNat (offset_of_vaddr_l3 va )) (*∧
                                                                   (level = 2 -> i =  wordToNat (offset_of_vaddr_l2 va ))*)
                                                                    ⌝
                                                               )%I.
    Definition dmapsto γa paddr  level : vProp Σ :=  λ cr3val,    ( directtable_ptsto γa paddr level 1%Qp)%I.                                                                               
    Definition children_4 γa va vai l4eval: vProp Σ := λ cr3val,
        ([∗ list] k↦y ∈ seq 0 511,
        if decide (k = wordToNat (offset_of_vaddr_l4 va)) then
          emp
        else
          ( directtable_ptsto γa (natToWord 64 (wordToNat (table_root l4eval) + y * 8)) (4 - 1) 1%Qp ∗
               ⌜(4 = 4
                                                    → k =
                                                      wordToNat
                                                        (offset_of_vaddr_l4
                                                           vai))
                                                   ∧ (4 = 3
                                                      → k =
                                                        wordToNat
                                                          (offset_of_vaddr_l3
                                                             vai))
                                                  (*   ∧ (4 = 2
                                                        → k =
                                                          wordToNat
                                                            (offset_of_vaddr_l2
                                                               vai))*)⌝    
        ))%I.


    Definition children_1 γa va l2eval mvalid1 : vProp Σ := λ cr3val ,
        (
          ( [∗ list] k↦y ∈ seq 0 511, if decide (k = wordToNat (offset_of_vaddr_l2 va)) then emp else   directtable_ptsto γa (natToWord 64 (wordToNat (table_root l2eval) + y * 8)) (4 - 1 - 1 - 1) 1%Qp 
                                                                                                                          
          ) ∗ 
       ( ⌜(wordToN (mvalid1 ^& wone 64) + wordToN (^~ (wone 64)))%N = 0%N ∧ 1 > 1⌝ -∗ [∗ list] i ∈ seq 0 511,   directtable_ptsto γa (natToWord 64 (wordToNat (table_root mvalid1) + i * 8)) (1 - 1) 1%Qp))%I.
     (******************************************************************)                                                                                                                            

    (** *PreCondition of Walking Page Table Tree*)
    Definition P_walkpgdir s E es γ γa   maddr  m flagsmap lsmap paddrs flagslist  iv rav r8v r9v  rbv va  l4 (l4exists:nat) rcv rdv
                                                                          rbpv rbpv8 rbpv16 rbpv24 rbpv32   rbpv40  rbpv48 rbpv56 rbpv64
                                                                          rbpv72 rbpv80 rbpv88 rbpv96 rbpv104 rbpv112 rbpv120 rbpv128 
                                                                          base frombase  qs qm  qp q P_frame: vProp Σ :=

      
      (
        (** *Code Pointers for the Blocks of Control Flow *)
        (∀ P_frame l4entrypointer ,
            (PHoldsAtTarget γ (return_1 es) s E
                ( P_pte_get_next_table'_data
                             γ γa  (WordImpl.wminus
                                      maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64)))
                             m lsmap (delete l4entrypointer  paddrs)
                             l4entrypointer
                             (WordImpl.wminus maddr w8_64)
                             base  4  qs qm  qp q P_frame  
               )
               L_get_next_func (get_next_table_call_1 iv) qm qp rbx m lsmap (delete l4entrypointer  paddrs)  (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) ))∗ 

          (∀ P_frame l4entrypointer l3entrypointer,
              (PHoldsAtTarget γ (return_2 es)
                s E (P_pte_get_next_table'_data
                       γ γa
                       
                       (WordImpl.wminus
                          maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64)))
                       m lsmap (delete l3entrypointer (delete (l4 ^+ offset_of_vaddr_l4 va) (delete l4entrypointer paddrs)))
                       l3entrypointer
                       (WordImpl.wminus maddr w8_64)
                       base  3  qs qm  qp q P_frame)
                L_get_next_func
                (ret2_addr iv) qm qp rbx m lsmap  (delete l3entrypointer (delete (l4 ^+ offset_of_vaddr_l4 va) (delete l4entrypointer paddrs)))  (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))))) ∗


          (∀ P_frame l4entrypointer l3entrypointer l2entrypointer,
              (PHoldsAtTarget γ (return_3 es)
                s E (P_pte_get_next_table'_data
                       γ γa  (WordImpl.wminus
                                maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64)))
                       m lsmap (delete l2entrypointer (delete l3entrypointer (delete l3entrypointer (delete (l4 ^+ offset_of_vaddr_l4 va) (delete l4entrypointer paddrs)))))
                       l2entrypointer
                   
                       (WordImpl.wminus maddr w8_64)
                       base  2  qs qm  qp q P_frame)
                L_get_next_func
                (ret3_addr iv) qm qp rbx m lsmap
                (delete l2entrypointer (delete l3entrypointer (delete l3entrypointer (delete (l4 ^+ offset_of_vaddr_l4 va) (delete l4entrypointer paddrs)))))
                (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))))) ∗ 
          
        
        (directtable_ptsto_v γa (l4 ^+  (offset_of_vaddr_l4 va))  4 qp) ∗


        
                                                                        
                                                                        
        (** *return from the current func *)
        (∃ (es0 : iexpr) (bytes : gmap nat (word 8)) (v0 : word 8), ⌜bytes !! 0 = Some v0⌝ ∗ PBytesAt γ base bytes ∗ PInstr (map_to_list bytes).*2 es0)  ∗ 


                                                                                                                          
       (** *A pair of address space lookup tokens: one for - call1    *)                                                                                                                      
      (Mstable_ptsto_v γ  γa qm ∗
      Mstable_ptsto_v γ  γa qm) ∗

      (** *Address space lookup tokens - call2  *)                                                                                                                      
      (Mstable_ptsto_v γ  γa qm ∗
      Mstable_ptsto_v γ  γa qm) ∗

       (** *Address space lookup tokens - call3  *)                                                                                                                      
      (Mstable_ptsto_v γ  γa qm ∗
      Mstable_ptsto_v γ  γa qm) ∗
      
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
      
      (ir rdi)  ↦ᵣ (num l4) ∗
      (ir rsi)  ↦ᵣ (num va) ∗
      
      (ir rbp) ↦ᵣ (num rbpv) ∗
      (ir rsp) ↦ᵣ (num maddr) ∗

      (** *current stack *)
      virtual_pointsto  γ maddr base qm qp  ∗
      virtual_pointsto  γ (wminus maddr  w8_64) frombase qm qp  ∗
      
      virtual_pointsto γ ((WordImpl.wminus maddr w8_64) ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 8) ) ) rbpv8 qm qp  ∗
      virtual_pointsto γ ((WordImpl.wminus maddr w8_64) ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16) ) ) rbpv16 qm qp  ∗
      virtual_pointsto γ ((WordImpl.wminus maddr w8_64) ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 24) ) ) rbpv24 qm qp  ∗ 
      virtual_pointsto γ ((WordImpl.wminus maddr w8_64) ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32) ) ) rbpv32 qm qp  ∗
      
      virtual_pointsto γ ((WordImpl.wminus maddr w8_64) ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 40) ) ) rbpv40 qm qp  ∗
      virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 48) )) rbpv48 qm qp ∗
      virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 56) )) rbpv56 qm qp ∗
      (** *base for pte_get_next *)
      virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 64) )) rbpv64 qm qp ∗

      (** *stack for the pte_get_next *)
      virtual_pointsto γ ((WordImpl.wminus maddr w8_64) ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 72) ) ) rbpv72 qm qp  ∗
      virtual_pointsto γ ((WordImpl.wminus maddr w8_64) ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 80) ) ) rbpv80 qm qp  ∗
      virtual_pointsto γ ((WordImpl.wminus maddr w8_64) ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 88) ) ) rbpv88 qm qp  ∗ 
      virtual_pointsto γ ((WordImpl.wminus maddr w8_64) ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 96) ) ) rbpv96 qm qp  ∗    
      virtual_pointsto γ ((WordImpl.wminus maddr w8_64) ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 104) ) ) rbpv104 qm qp  ∗
      virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 112) )) rbpv112 qm qp ∗
      virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 120) )) rbpv120 qm qp ∗
      virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 128) )) rbpv128 qm qp ∗
        
      Pgasi_with_entry_indices γ   m  lsmap paddrs  ∗
      P_frame  )%I.

    Definition childrenindexlist := seq 0 511.

    
    Definition P'_walkpgdir γ (*γa*) m lsmap paddrs (*base*) rbpv l4 maddr va qs qm  (*qp*) (q:Qp) P_frame : vProp Σ:=
      
      (∃ pteaddr pte l4eval l3eval l2eval flaglistpop2 flaglistmappost2 qpp1 mvalid1 qss1 l4entrypointer x x3  rbp48vpost2 rbp56vpost2 rcvpost2 rdvpost2 rdivpost2 r9vpost2 rbp16vpost2 rbp32vpost2 rbp8vpost2 r8vpost2 rbp24vpost2,
          gen_flag_interp_v flaglistmappost2 ∗
                    
            Pflags_random (DfracOwn 1) ∗
            (ir rbp ↦ᵣ num rbpv) ∗
            virtual_pointsto γ
            (WordImpl.wminus (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32))) w8_64
                ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (WordImpl.from_nat 32 8))) rbp48vpost2 qm 1 ∗
            virtual_pointsto γ
            (WordImpl.wminus (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32))) w8_64
               ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16))) rbp56vpost2 qm 1 ∗
           (ir rax ↦ᵣ num pteaddr ) ∗ 
           (** *Hrcx *)
           (ir rcx ↦ᵣ num rcvpost2) ∗
           (ir rdx ↦ᵣ num rdvpost2) ∗ 
           (ir rdi ↦ᵣ num rdivpost2) ∗
           virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64 ^+
                                  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32))) rbp32vpost2 qm 1  ∗ 
           (ir r9 ↦ᵣ num r9vpost2) ∗ 
           (ir r10 ↦ᵣ num (wzero 64)) ∗ 
           virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64 ^+
                                  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 8))) rbp8vpost2 qm 1 ∗
            
           virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64 ^+
                                 ^~ ( WordImpl.concat (WordImpl.zero 32) (natToWord 32 16))) rbp16vpost2 qm 1 ∗
           virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64 ^+
                                 ^~ ( WordImpl.concat (WordImpl.zero 32) (natToWord 32 24))) rbp24vpost2 qm 1 ∗
          (ir r8 ↦ᵣ num r8vpost2) ∗
          (ir r11 ↦ᵣ num (wone 64)) ∗
          virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+
                                  ^~ ( WordImpl.concat (WordImpl.zero 32) (natToWord 32 64)))
               (wshiftll (wshiftll l2eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^&
                                                                              WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
               (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^&
                                                      WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) qm 1 ∗
            
            
         virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64)) ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 64)) rbpv qm 1 ∗ 

        (** *Hrbp8 *)                                                          
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 8))) l4 qm 1 ∗

        (** *Hrbp16 *)
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 16))) va qm 1 ∗

        (** *Hrbp24 *)
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 24)))
               (l4
                ^+ wshiftll (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 39 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))) qm 1 ∗
       (** *Hrbp32 *)
       virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32)))
               (wshiftll (wshiftll l4eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                  (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) qm 1 ∗
      (** *Hrbp40 *)
      virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 40)))
               (wshiftll (wshiftll l4eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                  (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE
                ^+ wshiftll (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 30 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))) qm 1 ∗
     (** *Hrbp48 *)             
     virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 48)))
               (wshiftll (wshiftll l3eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                  (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) qm 1 ∗
               
    virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 56)))
               (wshiftll (wshiftll l3eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                  (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE
                ^+ wshiftll (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 15 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))) qm 1 ∗
               
   (** * Hrflags *)
   (fl rflags ↦ᵣ flg flaglistpop2) ∗
   (** *Hrsi *)                                           
   (ir rsi ↦ᵣ num (wshiftll (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                    (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)))) ∗

   (** *Frame *)
   P_frame ∗

  (** *pteaddr is the address of the L1 entry  *)
  (** *qpp1 is dispatched to be resolve by the caller *) 
  (** *Hqinvalid1*)
  ⌜qpp1 = 1%Qp ↔ (∃ p : positive, (wordToN (mvalid1 ^& wone 64) + wordToN (^~ (wone 64)))%N = N.pos p)⌝ ∗
  (** * Hvplm1e *)
  pte_pointsto_qm_qs_qp γ
                pteaddr
                pte mvalid1 qpp1 qss1 qm ∗
  (** *Address-Space invariant with L4 L3 L2 direct mappings removed *)
  P_gasi_id_changed γ m lsmap
               (delete
                  (natToWord 64
                     (wordToNat
                        (wshiftll (wshiftll l2eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                           (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) +
                      wordToNat
                        (offset_of_vaddr_l2
                           (natToWord 64
                              (wordToNat
                                 (wshiftll (wshiftll l3eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                                    (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) +
                               wordToNat
                                 (offset_of_vaddr_l3
                                    (natToWord 64
                                       (wordToNat
                                          (wshiftll (wshiftll l4eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                                             (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) +
                                        wordToNat (offset_of_vaddr_l4 (l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE)) * 8) ^+ natToWord 64 KERNBASE)) * 8) ^+ natToWord 64 KERNBASE)) * 8))
                  (delete
                     (natToWord 64
                        (wordToNat
                           (wshiftll (wshiftll l3eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                              (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) + x3 * 8))
                     (delete
                        (natToWord 64
                           (wordToNat
                              (wshiftll (wshiftll l3eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                                 (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) + x3 * 8))
                        (delete
                           (natToWord 64
                              (wordToNat
                                 (wshiftll (wshiftll l4eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                                    (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) + x * 8))
                           (delete
                              (natToWord 64
                                 (wordToNat
                                    (wshiftll (wshiftll l4eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                                       (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) + x * 8))
                              (delete (l4 ^+ offset_of_vaddr_l4 va) (delete l4entrypointer paddrs))))))) ∗


               

    (** *Direct Mappings *)
  (pte_pointsto_qm_qs_qp γ (l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE)
              (l4 ^+ offset_of_vaddr_l4 va) l4eval 1 qs qm ) ∗
  (pte_pointsto_qm_qs_qp γ
              (natToWord 64
                 (wordToNat
                    (wshiftll
                       (wshiftll l4eval
                          (WordImpl.concat (WordImpl.zero 56)
                             (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))
                        ^& constf)
                       (WordImpl.concat (WordImpl.zero 56)
                          (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))
                     ^+ natToWord 64 KERNBASE) + x * 8) ^+ natToWord 64 KERNBASE)
              (natToWord 64
                 (wordToNat
                    (wshiftll
                       (wshiftll l4eval
                          (WordImpl.concat (WordImpl.zero 56)
                             (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))
                        ^& constf)
                       (WordImpl.concat (WordImpl.zero 56)
                          (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))
                     ^+ natToWord 64 KERNBASE) + x * 8)) l3eval 1 qs qm ) ∗

  pte_pointsto_qm_qs_qp γ
                (natToWord 64
                   (wordToNat
                      (wshiftll
                         (wshiftll l3eval
                            (WordImpl.concat (WordImpl.zero 56)
                               (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))
                          ^& constf)
                         (WordImpl.concat (WordImpl.zero 56)
                            (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))
                       ^+ natToWord 64 KERNBASE) + x3 * 8) ^+ natToWord 64 KERNBASE)
                (natToWord 64
                   (wordToNat
                      (wshiftll
                         (wshiftll l3eval
                            (WordImpl.concat (WordImpl.zero 56)
                               (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))
                          ^& constf)
                         (WordImpl.concat (WordImpl.zero 56)
                            (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))
                       ^+ natToWord 64 KERNBASE) + x3 * 8)) l2eval 1 qs qm ∗
    (** *L1 Entry and Entry address *)
    ⌜ pte = (natToWord 64
                   (wordToNat
                      (wshiftll (wshiftll l2eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                         (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) +
                    wordToNat
                      (offset_of_vaddr_l2
                         (natToWord 64
                            (wordToNat
                               (wshiftll (wshiftll l3eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                                  (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) +
                             wordToNat
                               (offset_of_vaddr_l3
                                  (natToWord 64
                                     (wordToNat
                                        (wshiftll (wshiftll l4eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                                           (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) +
                                        wordToNat (offset_of_vaddr_l4 (l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE)) * 8) ^+ natToWord 64 KERNBASE)) * 8) ^+ natToWord 64 KERNBASE)) * 8)) ⌝ ∗

   ⌜ pteaddr = (natToWord 64
                   (wordToNat
                      (wshiftll (wshiftll l2eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                         (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) +
                    wordToNat
                      (offset_of_vaddr_l2
                         (natToWord 64
                            (wordToNat
                               (wshiftll (wshiftll l3eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                                  (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) +
                             wordToNat
                               (offset_of_vaddr_l3
                                  (natToWord 64
                                     (wordToNat
                                        (wshiftll (wshiftll l4eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                                           (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) +
                                        wordToNat (offset_of_vaddr_l4 (l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE)) * 8) ^+ natToWord 64 KERNBASE)) * 8) ^+ natToWord 64 KERNBASE)) * 8)) ^+ natToWord 64 KERNBASE ⌝ ∗
  ⌜ x = wordToNat (offset_of_vaddr_l4 (l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE))⌝ ∗
  ⌜ x3 =  wordToNat  (offset_of_vaddr_l3 (natToWord 64 (wordToNat (table_root l4eval) + x * 8) ^+ natToWord 64 KERNBASE)) ⌝                 
               
)%I.


  
                
 

    
   Lemma wpd_walkpgdir es E s γ γa   maddr  m flagsmap lsmap paddrs flagslist  iv rav r8v r9v  rbv va  l4  (l4exists:nat) rcv rdv
                                                                          rbpv rbpv8 rbpv16 rbpv24 rbpv32   rbpv40  rbpv48 rbpv56 rbpv64
                                                                          rbpv72 rbpv80 rbpv88 rbpv96 rbpv104 rbpv112 rbpv120 rbpv128 
                                                                          base frombase  qs qm  q P_frame cr3val :
      
  wpd_def es s E (P'_walkpgdir γ (*γa*) m lsmap paddrs (*base*)  rbpv l4 maddr va qs qm  (*1%Qp*) q P_frame) cr3val -∗
    wpd_def (

      (ISingleton (push( push_reg64   rbp)));;
      (ISingleton (mov (mov_reg64_reg64   rbp rsp)));;
      (ISingleton (sub (arith_reg64_imm32 rsp (WordImpl.from_nat 32 64))));;
      (ISingleton (mov (mov_mem64_reg64 (addressing_offset (^~ (natToWord 32 8)) rbp) rdi)));;
      (ISingleton (mov (mov_mem64_reg64 (addressing_offset (^~ (natToWord 32 16)) rbp) rsi)));;
      (ISingleton  (mov (mov_reg64_mem64 rsi (addressing_offset (^~ (natToWord 32 8)) rbp))));;
      (ISingleton  (mov (mov_reg64_mem64 rdi (addressing_offset (^~ (natToWord 32 16)) rbp))));;
      (ISingleton  (shr (shift_reg64_imm8 rdi (WordImpl.from_nat 8 39))));;
      (ISingleton   (Instructions.and (arith_reg64_imm32 rdi (natToWord 32 511))));;
      (ISingleton  (shl (shift_reg64_imm8 rdi (WordImpl.from_nat 8 3))));;
      (ISingleton   (add (arith_reg64_reg64 rsi rdi)));;
      (ISingleton (mov (mov_mem64_reg64 (addressing_offset (^~ (natToWord 32 24)) rbp) rsi)));;
      (ISingleton  (mov (mov_reg64_mem64 rdi (addressing_offset (^~ (natToWord 32 24)) rbp))));;
      (ISingleton (mov (mov_reg64_imm64 rbx L_get_next_func ))) ;;
      (ISingleton (call (callind rbx)));;
      (ISingleton (mov (mov_mem64_reg64 (addressing_offset (^~ (natToWord 32 32)) rbp)   rax)));;
      (ISingleton (mov (mov_reg64_mem64 rax (addressing_offset (^~ (natToWord 32 32)) rbp)  )));;
      (ISingleton  (mov (mov_reg64_mem64 rsi (addressing_offset (^~ (natToWord 32 16)) rbp))));;
      (ISingleton  (shr (shift_reg64_imm8 rsi (WordImpl.from_nat 8 30))));;
      (ISingleton   (Instructions.and (arith_reg64_imm32 rsi (natToWord 32 511))));;
      (ISingleton  (shl (shift_reg64_imm8 rsi (WordImpl.from_nat 8 3))));;
      (ISingleton   (add (arith_reg64_reg64 rax rsi)));;
     (ISingleton (mov (mov_mem64_reg64 (addressing_offset (^~ (natToWord 32 40)) rbp)   rax)));;
      (ISingleton  (mov (mov_reg64_mem64 rdi (addressing_offset (^~ (natToWord 32 40)) rbp))));;

      (ISingleton (mov (mov_reg64_imm64 rbx L_get_next_func)));;
      (ISingleton (call (callind rbx)));;
      (ISingleton (mov (mov_mem64_reg64 (addressing_offset (^~ (natToWord 32 48)) rbp)   rax)));;
      (ISingleton (mov (mov_reg64_mem64 rax (addressing_offset (^~ (natToWord 32 48)) rbp)  )));;
      (ISingleton  (mov (mov_reg64_mem64 rsi (addressing_offset (^~ (natToWord 32 16)) rbp))));;
      (ISingleton  (shr (shift_reg64_imm8 rsi (WordImpl.from_nat 8 15))));;
      (ISingleton   (Instructions.and (arith_reg64_imm32 rsi (natToWord 32 511))));;
      (ISingleton  (shl (shift_reg64_imm8 rsi (WordImpl.from_nat 8 3))));;
      (ISingleton   (add (arith_reg64_reg64 rax rsi)));;
      (ISingleton (mov (mov_mem64_reg64 (addressing_offset (^~ (natToWord 32 56)) rbp)   rax)));;
      (ISingleton  (mov (mov_reg64_mem64 rdi (addressing_offset (^~ (natToWord 32 56)) rbp))));;
      (ISingleton (mov (mov_reg64_imm64 rbx L_get_next_func)));;
      (ISingleton (call (callind rbx)));;
      (ISingleton (mov (mov_mem64_reg64 (addressing_offset (^~ (natToWord 32 64)) rbp)   rax)));;
      (ISingleton (mov (mov_reg64_mem64 rax (addressing_offset (^~ (natToWord 32 64)) rbp)  )));;
      (ISingleton (mov (mov_reg64_mem64 rsi (addressing_offset (^~ (natToWord 32 16)) rbp) )));;
      (ISingleton  (shr (shift_reg64_imm8 rsi (WordImpl.from_nat 8 12))));;
      (ISingleton   (Instructions.and (arith_reg64_imm32 rsi (natToWord 32 511))));;
      (ISingleton  (shl (shift_reg64_imm8 rsi (WordImpl.from_nat 8 3))));;
      (ISingleton   (add (arith_reg64_reg64 rax rsi)));;
      (ISingleton (add (arith_reg64_imm32 rsp (WordImpl.from_nat 32 64))));;
      (ISingleton (pop (pop_reg64 rbp )));;
      (ISingleton ret;; es ))
       
  s E (P_walkpgdir s E es γ γa   maddr  m flagsmap lsmap paddrs flagslist  iv rav r8v r9v  rbv va  l4 l4exists rcv rdv
                                                                          rbpv rbpv8 rbpv16 rbpv24 rbpv32   rbpv40  rbpv48 rbpv56 rbpv64
                                                                          rbpv72 rbpv80 rbpv88 rbpv96 rbpv104 rbpv112 rbpv120 rbpv128 
                                                                          base frombase  qs qm 1%Qp q P_frame) cr3val.
     Proof.
       iIntros "HPost".
       iIntros "%".
       iIntros "[Hcr3 HP]".
       
       unfold P_walkpgdir.
       iDestruct "HP" as "HPgetptenexttable".
       iDestruct "HPgetptenexttable" as "[HPCall1 [HPCall2  [HPCall3 [Hl4exists  [Hreturncurrent [HMstablemapstocall1 [HMstablemapstocall2 [HMstablemapstocall3 [Hrflags [Hflagsauth [Hflags [Hrip [Hrax [Hr8 [Hr9  [Hr10 [Hr11  [Hrbx [Hrcx [Hrdx [Hrdi [Hrsi [Hrbp [Hrsp [Hmaddr [Hmaddrfrombase [ Hrbp8  [Hrbp16 [Hrbp24 [Hrbp32 [Hrbp40 [Hrbp48 [Hrbp56 [Hrbp64 [Hrbp72 [Hrbp80 [Hrbp88 [Hrbp96 [Hrbp104 [Hrbp112 [Hrbp120 [Hrbp128  [HPgasi HPframe ]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]".

   
     unfold  wpd_push_reg64.P_gasi_id.
     iDestruct "HPgasi" as "[% [HMstableauth Hiaddrspace_extended_id]]".
     rename H0 into Hl4indexinv.
     
     destruct Hl4indexinv as (Hl4indexinv& Hl3indexinv & Hl2indexinv).
     unfold is_addrspace_extended_id_flags.
     unfold  is_addrspace_extended_id.
     unfold addr_space_pickup_id_changed.
     iDestruct "Hiaddrspace_extended_id" as "[% HL4L1s]".

     rename H0 into Hflagsinv.
     iDestruct "HL4L1s" as "[Haddrspace_pickup HL4L1s]". 

     iDestruct "Haddrspace_pickup" as (γa') "[% [Hstableauth [Hdauth [% [#Hoverflow  Hrest]]]]]".
     iDestruct "Hoverflow" as "[#Hoverflow1 #Hoverflow2]".
     
     iAssert( ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝ ∗
              ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝)%I as "%";first by auto.

     rename H0 into Hmspacelookup.
     rename H1 into Hrng.
     rename H2 into Hovrflw.
     destruct Hovrflw as (Hovrflw1&Hovrflw2).
       iAssert (P_gasi_id γ m lsmap paddrs cr3val)%I with "[Hoverflow1 Hoverflow2 Hrest Hdauth Hstableauth HL4L1s   HMstableauth]" as "HPgasi".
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
     

     
         iApply (wpd_push_reg64 _ _ _    _ m lsmap paddrs rbp iv _ _ _  P_frame  cr3val qm _ with "[HPCall1 HPCall2 HPCall3 HPost Hreturncurrent  HMstablemapstocall1 HMstablemapstocall2 HMstablemapstocall3 Hrflags Hflagsauth Hflags Hl4exists Hrax Hr8 Hr9 Hr10 Hr11 Hrbx Hrcx Hrdx Hrdi Hrsi  Hmaddr Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hrbp64 Hrbp72 Hrbp80 Hrbp88 Hrbp96 Hrbp104 Hrbp112 Hrbp120 Hrbp128 ]").
     3:{
       iFrame.
       
     }
     2:{
       done.
     }
     iIntros "%".
     iIntros "[Hcr3 Hpost]".
     iDestruct "Hpost" as "[Hrip [Hrbp[ Hrsp[ Hmaddrfrombase [HPgasi HPframe]]]]]".
     
                                    
    iApply (wpd_mov_reg64_reg64 _ _ _ rsp rbp  _ _  _ _  P_frame  cr3val with "[HPCall1 HPCall2 HPCall3 HPost Hl4exists Hreturncurrent HMstablemapstocall1 HMstablemapstocall2 HMstablemapstocall3 Hrflags Hflagsauth Hflags  Hrax Hr8 Hr9 Hr10 Hr11 Hrbx Hrcx Hrdx Hrdi Hrsi Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hrbp64 Hrbp72 Hrbp80 Hrbp88 Hrbp96 Hrbp104 Hrbp112 Hrbp120 Hrbp128 HPgasi  ]").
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

   
   iEval (unfold VirtMemImpl.address_minus; unfold WordImpl.wminus ;simpl) in "Hrsp".
   iEval (unfold VirtMemImpl.address_minus; unfold WordImpl.wminus ;simpl) in "Hrbp".
   
   iApply (wpd_sub_reg64_imm32 _ _ _ rsp flagslist   _ _  (natToWord 32 64)  cr3val   P_frame with "[HPCall1 HPCall2 HPCall3 HPost Hl4exists  Hreturncurrent  HMstablemapstocall1 HMstablemapstocall2 HMstablemapstocall3  Hflagsauth Hflags Hrax Hr8 Hr9 Hr10 Hr11 Hrbx Hrcx Hrdx Hrdi Hrsi Hrbp  Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hrbp64 Hrbp72 Hrbp80 Hrbp88 Hrbp96 Hrbp104 Hrbp112 Hrbp120 Hrbp128 HPgasi ]").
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

      iAssert( ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝ ∗
              ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝)%I as "%";first by auto.

     destruct H3 as (H201&H202).
     specialize (H201 (WordImpl.wminus maddr w8_64) (^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) wz bz).
     specialize (H201 Hroverflowrsp).
     rewrite H201.

     iApply (wpd_mov_vmem64_reg64_off _ _ _ _ rbp _ _ _  ( ^~ (natToWord 32 8) ) rdi _ _ (WordImpl.wminus maddr w8_64) _ cr3val _  _ P_frame with "[HPCall1 HPCall2 HPCall3 HPost Hl4exists Hreturncurrent  HMstablemapstocall1 HMstablemapstocall2 HMstablemapstocall3 Hrflags Hflagsauth Hflags Hrax Hr8 Hr9 Hr10 Hr11 Hrbx Hrcx Hrdx  Hrsi Hrsp Hmaddr Hmaddrfrombase  Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hrbp64 Hrbp72 Hrbp80 Hrbp88 Hrbp96 Hrbp104 Hrbp112 Hrbp120 Hrbp128 ]").
    3:{
      unfold wpd_mov_vmem64_reg64_off.P.
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrdi".
      iFrame "Hrbp".
      
      iFrame "HPframe".
      iFrame "Hrbp8".
      iFrame "HPgasi".
    }
    2:{
      done.
    }
    iIntros "%".
    iIntros "HPostrbpmov".
    iDestruct "HPostrbpmov" as "[Hcr3 HPostrbpmov]".
    unfold  wpd_mov_vmem64_reg64_off.P'.
    iDestruct "HPostrbpmov" as "[Hrip [Hrdi [Hrbp [Hrbp8 [HPgasi HPframe]]]]]".
    

     iApply (wpd_mov_vmem64_reg64_off _ _ _ _ rbp _ _ _  ( ^~ (natToWord 32 16) ) rsi _ _ (WordImpl.wminus maddr w8_64) _ cr3val _  _ P_frame with "[HPCall1 HPCall2 HPCall3 HPost Hl4exists Hreturncurrent  HMstablemapstocall1 HMstablemapstocall2 HMstablemapstocall3 Hrflags Hflagsauth Hflags Hrax Hr8 Hr9 Hr10 Hr11 Hrbx Hrcx Hrdx  Hrdi Hrsp Hmaddr Hmaddrfrombase  Hrbp8 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hrbp64 Hrbp72 Hrbp80 Hrbp88 Hrbp96 Hrbp104 Hrbp112 Hrbp120 Hrbp128 ]").
    3:{
      unfold wpd_mov_vmem64_reg64_off.P.
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrsi".
      iFrame "Hrbp".
      
      iFrame "HPframe".
      iFrame "Hrbp16".
      iFrame "HPgasi".
    }
    2:{
      done.
    }
    iIntros "%".
    iIntros "HPostrbpmov".
    iDestruct "HPostrbpmov" as "[Hcr3 HPostrbpmov]".
    unfold  wpd_mov_vmem64_reg64_off.P'.
    iDestruct "HPostrbpmov" as "[Hrip [Hrsi [Hrbp [Hrbp16 [HPgasi HPframe]]]]]".

    
     iApply (wpd_mov_reg64_vmem64_off_rx _ _ _ _ rbp _ _ _ (^~ (natToWord 32 8) ) rsi _ _ (WordImpl.wminus maddr w8_64) _ cr3val P_frame _ _  with
        "[HPCall1 HPCall2 HPCall3 HPost Hreturncurrent Hl4exists  HMstablemapstocall1 HMstablemapstocall2 HMstablemapstocall3 Hrflags Hflagsauth Hflags  Hrax Hr8 Hr9 Hr10 Hr11 Hrbx Hrcx Hrdx  Hrdi Hrsp Hmaddr Hmaddrfrombase  Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hrbp64 Hrbp72 Hrbp80 Hrbp88 Hrbp96 Hrbp104 Hrbp112 Hrbp120 Hrbp128]").
    3:{
      unfold wpd_mov_reg64_vmem64_off.P.
      iFrame "Hrbp".
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrsi".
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
    iDestruct "HPostrbpmov" as "[Hrip [Hrsi [Hrbp [Hrbp8 [HPgasi HPframe]]]]]".

    iApply (wpd_mov_reg64_vmem64_off_rx _ _ _ _ rbp _ _ _ (^~ (natToWord 32 16) ) rdi _ _ (WordImpl.wminus maddr w8_64) _ cr3val P_frame _ _  with
        "[HPCall1 HPCall2 HPCall3 HPost Hl4exists Hreturncurrent   HMstablemapstocall1 HMstablemapstocall2 HMstablemapstocall3 Hrflags Hflagsauth Hflags Hrax Hr8 Hr9 Hr10 Hr11 Hrbx Hrcx Hrdx  Hrsi Hrsp Hmaddr Hmaddrfrombase Hrbp8  Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hrbp64 Hrbp72 Hrbp80 Hrbp88 Hrbp96 Hrbp104 Hrbp112 Hrbp120 Hrbp128 ]").
    3:{
      unfold wpd_mov_reg64_vmem64_off.P.
      iFrame "Hrbp".
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrdi".
      iFrame "Hrbp16".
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
    iDestruct "HPostrbpmov" as "[Hrip [Hrdi [Hrbp [Hrbp16 [HPgasi HPframe]]]]]".

    
     iApply (wpd_shr_reg64_imm8 _ _ _  (WordImpl.from_nat 8 39) _ _ _   _ P_frame  cr3val  with
            "[HPCall1 HPCall2 HPCall3 HPost Hl4exists Hreturncurrent HMstablemapstocall1 HMstablemapstocall2 HMstablemapstocall3 Hflagsauth Hflags Hrax  Hr8 Hr9 Hr10 Hr11 Hrbx Hrcx Hrdx  Hrsi Hrbp Hrsp Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hrbp64 Hrbp72 Hrbp80 Hrbp88 Hrbp96 Hrbp104 Hrbp112 Hrbp120 Hrbp128 HPgasi ]").
   3:{
     iFrame "Hcr3".
     unfold  wpd_shr_reg64_imm8.P.
     iFrame.
   }
   2:{
     done.
   }
   iIntros "%".
   iIntros "[Hcr3 Hpost']".
   iDestruct "Hpost'" as (flagslistpfn) "[Hrip  [Hrflags [Hrdi HPframe]]]".

    iApply (wpd_and_reg64_imm32  _ _ _ _ _ _ _  _ cr3val  P_frame with
              "[HPCall1 HPCall2 HPCall3 HPost Hl4exists Hreturncurrent  HMstablemapstocall1 HMstablemapstocall2 HMstablemapstocall3  Hflagsauth Hflags  Hrax Hr8 Hr9 Hr10 Hr11 Hrbx Hrcx Hrdx  Hrsi Hrbp Hrsp Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hrbp64 Hrbp72 Hrbp80 Hrbp88 Hrbp96 Hrbp104 Hrbp112 Hrbp120 Hrbp128 HPgasi  ]").
     3:{
       unfold wpd_and_reg64_imm32.P .
       iFrame.
     }
     
     2:{
       done.
     }
     iIntros "%". 
     iIntros "[Hcr3 Hpost']".
     iDestruct "Hpost'" as (flaglistfieldrcx) "[Hrip [Hrflags  [Hrdi HPframe]]]".

     iApply (wpd_shl_reg64_imm8  _ _ _ _ _ _ _ _  P_frame  cr3val  with
              "[HPCall1 HPCall2 HPCall3 HPost Hl4exists Hreturncurrent   HMstablemapstocall1 HMstablemapstocall2 HMstablemapstocall3 Hflagsauth Hflags Hrax Hr8 Hr9 Hr10 Hr11 Hrbx Hrcx Hrdx  Hrsi Hrbp Hrsp Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hrbp64 Hrbp72 Hrbp80 Hrbp88 Hrbp96 Hrbp104 Hrbp112 Hrbp120 Hrbp128 HPgasi ]").
   3:{
     unfold wpd_shl_reg64_imm8.P.
     iFrame "Hrflags".
     iFrame "Hcr3".
     iFrame "HPframe".
     iFrame "Hrip".
     iFrame "Hrdi".
     }
     2:{
       done.
     }
     iIntros "%".
     iIntros "[Hcr3 Hpost']".
     
     iDestruct "Hpost'" as (flaglistr8reset''') "[Hrip [Hrflags [Hrdi  HPframe]]]".

      iApply(wpd_add_reg64_reg64 _ _ _ _ _ _ _ _ _ _ P_frame with "[HPCall1 HPCall2 HPCall3 HPost Hl4exists Hreturncurrent  HMstablemapstocall1 HMstablemapstocall2 HMstablemapstocall3  Hflagsauth Hflags  Hrax Hr8 Hr9 Hr10 Hr11 Hrbx Hrcx Hrdx  Hrbp Hrsp Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hrbp64 Hrbp72 Hrbp80 Hrbp88 Hrbp96 Hrbp104 Hrbp112 Hrbp120 Hrbp128 HPgasi]").
   3:{
     unfold wpd_sub_reg64_reg64.P.
     iFrame. 
   }
   2:{
     done.
   }
   iIntros "%".
   iIntros "[Hcr3 Hpostrdircxaddrdi]".
   iDestruct "Hpostrdircxaddrdi" as (flaglistaddrsirdi) "[Hrip [Hrflags [Hrdi [Hrsi HPframe]]]]".

   iDestruct "Hrsi" as (wrsi brsi)"[% Hrsi]".

     iAssert( ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝ ∗
              ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝)%I as "%";first by auto.
     destruct H12 as (H351&H352).

    
            
     specialize (H352 l4
                  (wshiftll (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 39 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)))  wrsi brsi).
     specialize (H352 H11).

     rewrite H352.
     
      iApply (wpd_mov_vmem64_reg64_off _ _ _ _ rbp _ _ _  ( ^~ (natToWord 32 24) ) rsi _ _ (WordImpl.wminus maddr w8_64) _ cr3val _  _ P_frame with "[HPCall1 HPCall2 HPCall3 HPost Hl4exists Hreturncurrent   HMstablemapstocall1 HMstablemapstocall2 HMstablemapstocall3 Hrflags Hflagsauth Hflags Hrax Hr8 Hr9 Hr10 Hr11 Hrbx Hrcx Hrdx  Hrdi Hrsp Hmaddr Hmaddrfrombase  Hrbp8 Hrbp16 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hrbp64 Hrbp72 Hrbp80 Hrbp88 Hrbp96 Hrbp104 Hrbp112 Hrbp120 Hrbp128 ]").
    3:{
      unfold wpd_mov_vmem64_reg64_off.P.
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrsi".
      iFrame "Hrbp".
      
      iFrame "HPframe".
      iFrame "Hrbp24".
      iFrame "HPgasi".
    }
    2:{
      done.
    }
    iIntros "%".
    iIntros "HPostrbpmov".
    iDestruct "HPostrbpmov" as "[Hcr3 HPostrbpmov]".
    unfold  wpd_mov_vmem64_reg64_off.P'.
    iDestruct "HPostrbpmov" as "[Hrip [Hrsi [Hrbp [Hrbp24 [HPgasi HPframe]]]]]".

     iApply (wpd_mov_reg64_vmem64_off_rx _ _ _ _ rbp _ _ _ (^~ (natToWord 32 24) ) rdi _ _ (WordImpl.wminus maddr w8_64) _ cr3val P_frame _ _  with
        "[HPCall1 HPCall2 HPCall3 HPost Hl4exists Hreturncurrent   HMstablemapstocall1 HMstablemapstocall2 HMstablemapstocall3 Hrflags Hflagsauth Hflags Hrax Hr8 Hr9 Hr10 Hr11 Hrbx Hrcx Hrdx  Hrsi Hrsp Hmaddr Hmaddrfrombase Hrbp8  Hrbp16 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hrbp64 Hrbp72 Hrbp80 Hrbp88 Hrbp96 Hrbp104 Hrbp112 Hrbp120 Hrbp128 ]").
    3:{
      unfold wpd_mov_reg64_vmem64_off.P.
      iFrame "Hrbp".
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrdi".
      iFrame "Hrbp24".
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
    iDestruct "HPostrbpmov" as "[Hrip [Hrdi [Hrbp [Hrbp24 [HPgasi HPframe]]]]]".

       iApply (wpd_mov_reg64_imm64 _ _ _ _ _ _    _ P_frame  with
            "[HPCall1 HPCall2 HPCall3 HPost Hl4exists Hreturncurrent   HMstablemapstocall1 HMstablemapstocall2 HMstablemapstocall3 Hrflags Hflagsauth Hflags  Hrax Hr8 Hr9 Hr10 Hr11  Hrcx Hrdx Hrdi Hrsi Hrbp Hrsp Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hrbp64 Hrbp72 Hrbp80 Hrbp88 Hrbp96 Hrbp104 Hrbp112 Hrbp120 Hrbp128  HPgasi ]").
   3:{
     iFrame.
       }
       2:{
         done.
       }
       iIntros "%". 
     iIntros "[Hcr3 Hpost]".
     iDestruct "Hpost" as "[Hrip [Hrbx HPframe]]".

     
     
     set off :=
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
                                      (WordImpl.from_nat 64 3))
                                   (WordImpl.from_nat 64 3))
                                WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1)
                             WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1)
                          (WordImpl.from_nat 64 4))
                       (WordImpl.from_nat 64 7))
                    (WordImpl.from_nat 64 7)).


     set root := l4.

     set index := wshiftll (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 39 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                    (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)).

     set l4entrypointer := (l4 ^+  index).

     unfold wpd_mov_reg64_vmem64_off.P_gasi_id.
     iDestruct "HPgasi" as "[HMstableauth Hiaspace]".

     iDestruct (Msmap_lookup_non_drop with "HMstableauth") as "HH".
     unfold Mstable_ptsto_v.
     iDestruct "HMstablemapstocall1" as "[HMstablemapstocall1_1  HMstablemapstocall1_2]".
     iSpecialize ("HH" with  "HMstablemapstocall1_1").
     iDestruct "HH" as "[% [HMstableauth HMstablemapstocall1_1]]".
     iDestruct (unfold_access_shrink cr3val γ γa  m lsmap paddrs l4entrypointer  ) as  "HPGasishrunk".

         unfold P_gasi_id_changed.
    iAssert (⌜ True ⌝)%I as "PTrue".
    {
      done.
    }
    
    iAssert (⌜m !! cr3val = Some γa⌝)%I as "Haspacelookup".
    {
      iPureIntro.
      done.
    }
    
    iSpecialize ("HPGasishrunk" with "Haspacelookup").
    
    unfold is_addrspace_extended_id.
    iDestruct "Hiaspace" as "[Hiaspace HL4L1s]".
    unfold addr_space_pickup_id_changed.
    iDestruct "Hiaspace" as (γa'') "[% [Hvpointsto [Hdauth Hrest]]]".
    assert(γa'' = γa).
    {
      rewrite H15 in H16.
      inversion H16.

      done.
    }
    rename H17 into Hgammaeq.
    rewrite Hgammaeq.

     iDestruct (dmap_lookup_non_drop_v γa paddrs l4entrypointer 4 1 with "Hdauth") as "Hidenlookup".
    
    iSpecialize ("Hidenlookup" with "Hl4exists").
    iDestruct "Hidenlookup" as "[#Hl4in [Hdauth Hl4exists]]".
    
       Print directtable_ptsto_v. (* ... ghost_map.ghost_map_elem γ.(addrspace_tablesummary) k (DfracOwn q) v *)
       Print directtable_ptsto.   (* ... ghost_map.ghost_map_elem γ.(addrspace_tablesummary) k (DfracOwn q) v *)
       unfold directtable_ptsto_v.
       unfold directtable_ptsto.

    
    iSpecialize ("HPGasishrunk" with "Hl4exists").

    iDestruct "Hrest" as "[Hrange[ Hoverflow Hpaddrs ]]".
    unfold directtablemap_auth_v.
    iDestruct "Hoverflow" as "#Hoverflow".
    iDestruct "Hrange" as "#Hrange".
    
    iSpecialize ("HPGasishrunk" with "[HMstableauth Hoverflow  HL4L1s Hdauth  Hpaddrs Hoverflow Hrange  Hvpointsto]").
    {
      iFrame.
      iExists γa.
      iFrame.
      rewrite <-Hgammaeq.
      iFrame "Hrange".
      iFrame "Hoverflow".
      
      iPureIntro.
      done.
    }

     iMod "HPGasishrunk".
    iDestruct "HPGasishrunk" as "[HPGasishrunk Hvl4epointsto]".
    
    iDestruct "HPGasishrunk" as "[HPgasishrunk [HL4L1s Hfrags]]".
    
    

    

    iDestruct "Hvl4epointsto" as (qss qpp mvalid) "[Hvl4epointsto [Hl4epaddmapsto [Hl4echildrenbot Hl4echildren]]]" .
    iDestruct "Hl4echildren" as  " [Hl4echildren [ % [Hqinvalid %]]]".
    
    iAssert ((pte_pointsto_qm_qs_qp γ (l4entrypointer ^+ offset) l4entrypointer mvalid qpp qss qm) cr3val)%I with "[Hl4epaddmapsto Hvl4epointsto HMstablemapstocall1_1]" as "Hvplm4e".
    {

      unfold pte_pointsto_qm_qs_qp.
      iExists γa.
      iFrame.
    }
    iAssert(P_gasi_id_changed γ m lsmap (delete l4entrypointer paddrs) cr3val)%I with "[HL4L1s HPgasishrunk Hfrags]" as "HPgasi".
    {
      iFrame.
      
    }

    
    iAssert (⌜ l4entrypointer = l4  ^+ (offset_of_vaddr_l4 va)⌝)%I as "Hl4offseteq".
    {
      iPureIntro.
      unfold l4entrypointer.
      unfold offset_of_vaddr_l4.
      
      done.
    }

     set Pf := 
       (


         
       (Mstable_ptsto_v γ γa qm  ∗ Mstable_ptsto_v γ γa qm ∗
        Mstable_ptsto_v γ γa qm ∗ Mstable_ptsto_v γ γa qm) ∗
        virtual_pointsto γ maddr base qm 1 ∗
        virtual_pointsto γ (wminus maddr w8_64)  rbpv qm 1 ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 8))) l4 qm 1∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16))) va qm 1 ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 24))) 
               (l4
                ^+ wshiftll (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 39 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                     (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))) qm 1 ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32))) rbpv32 qm 1 ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 40))) rbpv40 qm 1 ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 48))) rbpv48 qm 1 ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 56))) rbpv56 qm 1 ∗
        (PTrue -∗  wpd_def es s E (P'_walkpgdir γ (*γa*) m lsmap paddrs (*base*)  rbpv l4 maddr va qs qm  (*1*) q P_frame)))%I.
                                                                                                                          
     set pre :=
     
       (Pf ∗

         (ir r9 ↦ᵣ num r9v) ∗
        (ir r10 ↦ᵣ num (wzero 64)) ∗
        (ir r11 ↦ᵣ num (wone 64)) ∗
        (ir rsi ↦ᵣ num l4entrypointer) ∗

          Mstable_ptsto_v γ γa qm  ∗

      (
      (*  (directtable_ptsto_v γa l4entrypointer  4 1) ∗*)
        pte_pointsto_qm_qs_qp γ (l4entrypointer ^+ (natToWord 64 KERNBASE)) l4entrypointer mvalid qpp qss qm       ∗
        children γa 4 mvalid (l4entrypointer ^+ (natToWord 64 KERNBASE)) ∗
        (⌜ qpp = 1%Qp ↔ (∃ p : positive, (wordToN (mvalid ^& wone 64) + wordToN (^~ (wone 64)))%N = N.pos p)⌝)
      ) ∗
      
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 64))) rbpv64 qm 1 ∗

        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 80))) rbpv80 qm 1 ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 88))) rbpv88 qm 1 ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 96))) rbpv96 qm 1 ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 104))) rbpv104 qm 1 ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 112))) rbpv112 qm 1 ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 120))) rbpv120 qm 1 ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 128))) rbpv128 qm 1 ∗                            
        (fl rflags ↦ᵣ flg flaglistaddrsirdi) ∗
        gen_flag_interp_v flagsmap ∗
        Pflags_random (DfracOwn 1) ∗
        (ir rax ↦ᵣ num rav) ∗
        (ir r8 ↦ᵣ num r8v) ∗
        
        (ir rcx ↦ᵣ num rcv) ∗
        (ir rdx ↦ᵣ num rdv) ∗
        (ir rdi ↦ᵣ num (l4entrypointer)) ∗
        (ir rbp ↦ᵣ num (WordImpl.wminus maddr w8_64)) ∗
        
        P_frame)%I.
     
  
     set maddr' := (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))).
     set ret_addr := (WordImpl.wplus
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
                                                  (WordImpl.wplus
                                                     (WordImpl.wplus (WordImpl.wplus iv (WordImpl.from_nat 64 3))
                                                        WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1)
                                                     (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
                                      (WordImpl.from_nat 64 4)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 4)) (WordImpl.from_nat 64 3)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
                    (WordImpl.from_nat 64 11)).

     set frame_to_call := (Pf ∗ P_frame)%I.
     set post_L4 :=  (
                     ( P_pte_get_next_table'_data
                         γ γa


                         (WordImpl.wminus
                            maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64)))
                         m lsmap (delete l4entrypointer paddrs)
                         
                         (l4 ^+ (offset_of_vaddr_l4 va))
                         (WordImpl.wminus maddr w8_64)
                         base  4  qs qm  1 q frame_to_call  
                     )
                   )%I.
             

     
         
    iApply (wpd_call_ind  _ _ _   _ m lsmap  (delete l4entrypointer paddrs)  rbx _ _ _ _ pre   post_L4 cr3val qm 1
              with
               "[ Hreturncurrent HPCall2 HPCall3]").
    3:{
      

      
       iFrame "Hcr3".
       unfold Pcallind.

       iSplitR "Hrbx Hrsp HPgasi HPCall1 Hrbp72 Hrip".
       2:{
         
         iFrame "Hrsp".
         iFrame "Hrip".
         iFrame "Hrbx".
         assert(Hmin72:(WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 72) )) = 
                         (WordImpl.wminus (maddr ^- w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64)).
         {
           unfold wminus.
           unfold WordImpl.wminus.
           assert(Hmin72inner: ^~ w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64)) =  ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 72))).
           {
             reflexivity.
           }
           rewrite <- Hmin72inner.
           assert(Hmin72innerneq : ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 72)) ^- w8_64 = ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 80))).
           {
             reflexivity.
           }
           rewrite  <-(@Radd_assoc _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
           rewrite Hmin72inner.
           
           rewrite (@Radd_comm _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64) (maddr) (^~(WordImpl.concat (WordImpl.zero 32) (natToWord 32 72))) ).
           rewrite Radd_comm; try apply wring.
                    
         }
         iEval (rewrite Hmin72) in "Hrbp72".
         iFrame "Hrbp72".
         
         iSplitR "HPCall1".
         2:{
           iSpecialize ("HPCall1" $! frame_to_call).
           iSpecialize ("HPCall1" $! l4entrypointer).

           unfold frame_to_call.
           unfold Pf.
           unfold post_L4.
           unfold frame_to_call.
           unfold Pf.
           unfold P'_walkpgdir.
           iFrame "HPCall1".
          }           
           unfold wpd_jmp_je32.P_gasi_id.
           unfold  wpd_call_ind.P_gasi_id.
           unfold is_addrspace_extended_id_flags.
           iDestruct "HPgasi" as "[HMstable [Hflags Hrest]]".
           
           iSplitL "HMstable".
           {
               iFrame.
           }
           unfold is_addrspace_extended_id.
           iSplitL "Hflags".
           {
             
           iFrame "Hflags".
           }
           iFrame.
       }
       
         
       unfold pre.
       iFrame "Hr9".
       iFrame "Hr10".
       iFrame "Hr11".
       iFrame "Hrsi".

         iFrame "HMstablemapstocall1_2".
       iFrame "HMstablemapstocall2".
       
       iDestruct  "HMstablemapstocall3" as "[HMmapsto3_1 HMmapsto3_2]".
         iFrame "HMmapsto3_1".
         iFrame "HMmapsto3_2".
         iAssert (⌜ True ⌝)%I as "HPTrue";first by auto.
       iSpecialize ("HPost" with "HPTrue").
       iFrame "HPost".
      (* iFrame "Hl4exists".*)
       iFrame "Hvplm4e".
         iFrame "Hmaddr".
       
       iFrame "Hmaddrfrombase".
       iFrame "Hrbp8".
       iFrame "Hrbp16".
       iFrame "Hrbp24".
       iFrame "Hrbp32".
       iFrame "Hrbp40" .
       iFrame  "Hrbp48".
       iFrame "Hrbp56".
       iSplitR.
       {
         done.
       }
       unfold children.
       iFrame "Hl4echildren".
       iFrame "HPframe" .   

       iFrame "Hqinvalid".
       
       iFrame  "Hrbp64".
       iFrame  "Hrbp80".
       iFrame  "Hrbp88".
       iFrame  "Hrbp96".
       iFrame  "Hrbp104" .
       iFrame  "Hrbp112".
       iFrame  "Hrbp120".
       iFrame  "Hrbp128" .
       
       iFrame  "Hrflags".
       iFrame "Hflagsauth".
       iFrame  "Hflags".
       iFrame "Hrax".
       iFrame "Hr8".
       iFrame "Hrcx".
       iFrame "Hrdx".
       iFrame  "Hrdi".
       iFrame "Hrbp".
    }
    
    
    2:{
      done.
    }

    iIntros "%".
    iIntros "[Hcr3 Hpost]".
    
    unfold P'callindPost.
    (* [Hrbp72 HPgasi *)
    iDestruct "Hpost" as "[Hpost [Hrbx [Hrip Hrsp ] ]]".
    unfold post_L4.
    unfold P_pte_get_next_table'_data.
    
    
    iDestruct "Hpost" as
      (l4eval flaglistmappost4 flaglistpost4 rcvpost4 rdvpost4 rdivpost4  rbp24vpost4  r9vpost4  rbp8vpost4 rbp16vpost4) "Hpost4".
    iDestruct "Hpost4" as (rbp32vpost4  rbp48vpost4 rbp56vpost4  rsivpost4 r8vpost4 )  "Hpostcall4".
    unfold Pf.
    
    iDestruct "Hpostcall4" as "[Hidmapsto [Hventry [ Hflagsauth [ Hflags [Hrflags [Hrbp [Hrbp8' [Hrbp16' [Hrax [Hrcx [Hrdx [Hrdi [Hrbp3240 [HMstablemapsto1_1 [Hr9 [H10  [Hrbp72 [Hrbp328 [Hrbp3216 [Hrbp3224 [Hrsi  [Hr8 [Hone [Hmaddr' [HPgasi  [HPframe Hchildren ]]]]]]]]]]]]]]]]]]]]]]]]]]".
    unfold pte_initialize_verbose.children_v.
    unfold frame_to_call.
    unfold Pf.
    iDestruct "HPframe" as "[HPf HPframe]".
    
    
    iDestruct "HPf" as " [HMstablemapsto2 [Hmaddr [Hmaddrfrombase [Hrbp8 [Hrbp16 [Hrbp24[ Hrbp32[ Hrbp40[ Hrbp48 [Hrbp56 Hpost]]]]]]]]]]".
      
    
      iApply (wpd_mov_vmem64_reg64_off  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P_frame with
               "[HPCall2 HPCall3 Hreturncurrent Hidmapsto Hventry Hflagsauth Hflags Hrflags  Hrbp8' Hrbp16' Hrcx Hrdx Hrdi  HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224 Hrsi  Hr8 Hone Hrbp3240 Hmaddr' HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24  Hrbp40 Hrbp48 Hrbp56 Hpost Hchildren Hrbx  Hrsp Hrbp72 
 ]").
    3:{
      unfold wpd_mov_vmem64_reg64_off.P.
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrax".
      iFrame "Hrbp".
      
      iFrame "HPframe".
      
     iFrame "Hrbp32".
      iFrame "HPgasi".
    }
    2:{
      done.
    }
    iIntros "%".
    iIntros "HPostrbpmov".
    iDestruct "HPostrbpmov" as "[Hcr3 HPostrbpmov]".
    unfold  wpd_mov_vmem64_reg64_off.P'.
    iDestruct "HPostrbpmov" as "[Hrip [Hrax [Hrbp [Hrbp32 [HPgasi  HPframe]]]]]".

    
    iApply (wpd_mov_reg64_vmem64_off_rx _ _ _ _ rbp _ _ _ (^~ (natToWord 32 32) ) rax _ _ _ _ cr3val P_frame _ _  with
             "[HPCall2 HPCall3 Hreturncurrent  Hidmapsto Hventry Hflagsauth Hflags Hrflags  Hrbp8' Hrbp16' Hrcx Hrdx Hrdi  HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224  Hrsi Hr8 Hone Hrbp3240 Hmaddr' HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24  Hrbp40 Hrbp48 Hrbp56 Hpost  Hchildren Hrbx  Hrsp Hrbp72   ]").
    3:{
      unfold wpd_mov_reg64_vmem64_off.P.
      iFrame "Hrbp".
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrax".
      iFrame "Hrbp32".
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
    iDestruct "HPostrbpmov" as "[Hrip [Hrax [Hrbp [Hrbp32 [HPgasi HPframe]]]]]".

      
    iApply (wpd_mov_reg64_vmem64_off_rx _ _ _ _ rbp _ _ _ (^~ (natToWord 32 16) ) rsi _ _ _ _ cr3val P_frame _ _  with
             "[HPCall2 HPCall3 Hreturncurrent  Hidmapsto Hventry Hflagsauth Hflags Hrflags  Hrbp8' Hrbp16' Hrax Hrcx Hrdx Hrdi HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224  Hr8 Hone Hrbp3240 Hmaddr' HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8  Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hpost  Hchildren Hrbx  Hrsp Hrbp72   ]").
    3:{
      unfold wpd_mov_reg64_vmem64_off.P.
      iFrame "Hrbp".
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrsi".
      iFrame "Hrbp16".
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
    iDestruct "HPostrbpmov" as "[Hrip [Hrsi [Hrbp [Hrbp16 [HPgasi HPframe]]]]]".

     iApply (wpd_shr_reg64_imm8 _ _ _  (WordImpl.from_nat 8 30) _ _ _   _ P_frame  cr3val  with
            "[HPCall2 HPCall3 Hreturncurrent  Hidmapsto Hventry Hflagsauth Hflags  Hrbp Hrbp8' Hrbp16' Hrax Hrcx Hrdx Hrdi  HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224  Hr8 Hone Hrbp3240 Hmaddr' HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hpost  Hchildren Hrbx  Hrsp Hrbp72 HPgasi
 ]").
   3:{
     iFrame.
   }
   2:{
     done.
   }
   iIntros "%".
   iIntros "[Hcr3 Hpost']".
   iDestruct "Hpost'" as (flagslistshr) "[Hrip  [Hrflags [Hrsi HPframe]]]".

    iApply (wpd_and_reg64_imm32  _ _ _ _ _ _ _  _  cr3val  P_frame with
              "[ HPCall2 HPCall3 Hreturncurrent  Hidmapsto Hventry Hflagsauth Hflags  Hrbp Hrbp8' Hrbp16' Hrax Hrcx Hrdx Hrdi  HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224  Hr8 Hone Hrbp3240 Hmaddr' HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hpost  Hchildren Hrbx Hrsp Hrbp72 HPgasi ]").
     3:{
       unfold wpd_and_reg64_imm32.P .
       
       iFrame "Hcr3".
       iFrame "Hrflags".
       iFrame "Hrsi".
       iFrame  "Hrip".
       iFrame.
     }
     
     2:{
       done.
     }
     iIntros "%". 
     iIntros "[Hcr3 Hpost']".
     iDestruct "Hpost'" as (flaglistfieldrcx'') "[Hrip [Hrflags  [Hrsi HPframe]]]".

     iApply (wpd_shl_reg64_imm8  _ _ _ _ _ _ _ _  P_frame  cr3val  with
              "[HPCall2 HPCall3 Hreturncurrent  Hidmapsto Hventry Hflagsauth Hflags  Hrbp Hrbp8' Hrbp16' Hrax Hrcx Hrdx Hrdi  HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224  Hr8 Hone Hrbp3240 Hmaddr' HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hpost  Hchildren Hrbx  Hrsp Hrbp72 HPgasi ]").
   3:{
     unfold wpd_shl_reg64_imm8.P.
     iFrame "Hrflags".
     iFrame "Hcr3".
     iFrame "HPframe".
     iFrame "Hrip".
     iFrame "Hrsi".
     }
     2:{
       done.
     }
     iIntros "%".
     iIntros "[Hcr3 Hpost']".
     
     iDestruct "Hpost'" as (flaglistr8reset'''') "[Hrip [Hrflags [Hrsi  HPframe]]]".

     iApply(wpd_add_reg64_reg64 _ _ _ _ _ _ _ _ _ _ P_frame with "[HPCall2 HPCall3 Hreturncurrent  Hidmapsto Hventry Hflagsauth Hflags  Hrbp Hrbp8' Hrbp16' Hrcx Hrdx Hrdi  HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224  Hr8 Hone Hrbp3240 Hmaddr' HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hpost  Hchildren Hrbx Hrsp Hrbp72 HPgasi]").
   3:{
     unfold wpd_sub_reg64_reg64.P.
     
     iFrame "HPframe".
     iFrame "Hrsi".
     iFrame "Hrip".
     iFrame "Hrax".
     iFrame "Hrflags".
     iFrame "Hcr3".
   }
   2:{
     done.
   }
   iIntros "%".
   iIntros "[Hcr3 Hpostrdircxaddrdi]".
   iDestruct "Hpostrdircxaddrdi" as (flaglistaddrsirsi) "[Hrip [Hrflags [Hrsi [Hrax HPframe]]]]".

   iDestruct "Hrax" as (wrax brax)"[% Hrax]".

    iAssert( ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝ ∗
              ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝)%I as "%";first by auto.
     destruct H28 as (H451&H452).

    
            
     specialize (H452 (table_root l4eval)
                      (wshiftll (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 30 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)))
                      
                  wrax brax).
     specialize (H452 H27).

     rewrite H452.

     
     iApply (wpd_mov_vmem64_reg64_off _ _ _ _ rbp _ _ _  ( ^~ (natToWord 32 40) ) rax _ _  _  _ cr3val _  _ P_frame with
              "[HPCall2 HPCall3 Hreturncurrent Hidmapsto Hventry Hflagsauth Hflags Hrflags  Hrbp8' Hrbp16' Hrcx Hrdx Hrdi  HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224 Hrsi Hr8 Hone Hrbp3240 Hmaddr' HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32  Hrbp48 Hrbp56 Hpost  Hchildren Hrbx Hrsp Hrbp72  ]").
    3:{
      unfold wpd_mov_vmem64_reg64_off.P.
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrax".
      iFrame "Hrbp".
      
      iFrame "HPframe".
      iFrame "Hrbp40".
      iFrame "HPgasi".
    }
    2:{
      done.
    }
    iIntros "%".
    iIntros "HPostrbpmov".
    iDestruct "HPostrbpmov" as "[Hcr3 HPostrbpmov]".
    unfold  wpd_mov_vmem64_reg64_off.P'.
    iDestruct "HPostrbpmov" as "[Hrip [Hrax [Hrbp [Hrbp40 [HPgasi  HPframe]]]]]".

     iApply (wpd_mov_reg64_vmem64_off_rx _ _ _ _  rbp _ _ _ (^~ (natToWord 32 40) ) rdi _ _ _ _ cr3val P_frame _ _  with
             "[HPCall2 HPCall3 Hreturncurrent  Hidmapsto Hventry Hflagsauth Hflags Hrflags  Hrbp8' Hrbp16' Hrax Hrcx Hrdx  HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224 Hrsi Hr8 Hone Hrbp3240 Hmaddr' HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32  Hrbp48 Hrbp56 Hpost  Hchildren Hrbx  Hrsp Hrbp72 
  ]").
    3:{
      unfold wpd_mov_reg64_vmem64_off.P.
      iFrame "Hrbp".
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrdi".
      iFrame "Hrbp40".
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
    iDestruct "HPostrbpmov" as "[Hrip [Hrdi [Hrbp [Hrbp40 [HPgasi HPframe]]]]]".

      iApply (wpd_mov_reg64_imm64 _ _ _ _ _ _    _ P_frame  with
            "[ HPCall2 HPCall3 Hreturncurrent  Hidmapsto Hventry Hflagsauth Hflags Hrflags Hrbp Hrbp8' Hrbp16' Hrax Hrcx Hrdx Hrdi HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224 Hrsi Hr8 Hone Hrbp3240 Hmaddr' HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hpost  Hchildren   Hrsp Hrbp72 HPgasi
 ]").
   3:{
     iFrame.
   }
   2:{
     done.
   }
   
   
   iIntros "%". 
   iIntros "[Hcr3 Hpostrbx]".
   iDestruct "Hpostrbx" as "[Hrip [Hrbx HPframe]]".


   iDestruct "Hchildren" as "[Hchildren _]".
   Print pte_initialize_verbose.children_v.
   set Φ := λ (i:nat) v,
       ((*[∗ list] i ∈ seq 0 511,*)  directtable_ptsto γa (natToWord 64 (wordToNat (table_root l4eval) + v * 8)) (4 - 1) 1 ∗
                                    ⌜(4 = 4 → v = wordToNat (offset_of_vaddr_l4 (l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE)))
                                     ∧ (4 = 3 → v = wordToNat (offset_of_vaddr_l3 (l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE)))
                                      (* ∧ (4 = 2 → v = wordToNat (offset_of_vaddr_l2 (l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE)))*)⌝)%I.               

    
    set childrenindexlist := seq 0 511.
    set childrenindexlistlen := length childrenindexlist.
    
    specialize ( Hl4indexinv va).
    iAssert ( ⌜ 4 >2 ⌝ )%I as "H42".
    {
      iPureIntro.
      lia.
    }
    iSpecialize ("Hchildren" with "H42").
    iSpecialize ("Hchildren" with "H42").
    
    destruct (lookup_lt_is_Some childrenindexlist (wordToNat (offset_of_vaddr_l4 va))) eqn:Hl4index.
    unfold childrenindexlist in i.
    rename i into Hlookupl4.
    assert (is_Some (seq 0 511 !! wordToNat (offset_of_vaddr_l4 va)))as Hissomel3.
    {
      apply Hlookupl4.
      done.
    }

    
    unfold offset_of_vaddr_l4 in Hissomel3.
    destruct Hissomel3 as [x Hissomel3].

    
    iDestruct (big_sepL_delete  Φ childrenindexlist (wordToNat (offset_of_vaddr_l4 va))  with "Hchildren") as "[ Hl3exits Hchildren]".
    {
      
      unfold childrenindexlist.
      unfold is_Some in Hissomel3.

      eauto.
    }

    unfold Φ.
    iDestruct "Hl3exits" as "[Hl3exists %]".
    rename H31 into Hl3exists.
    unfold wpd_mov_reg64_vmem64_off.P_gasi_id.
    iDestruct "HPgasi" as "[HMstableauth Hiaspace]".

     iDestruct (Msmap_lookup_non_drop with "HMstableauth") as "HH".
     unfold Mstable_ptsto_v.

     iSpecialize ("HH" with  "HMstablemapsto1_1").
     iDestruct "HH" as "[% [HMstableauth HMstablemapstocall1_1]]".
     set l3entrypointer := (natToWord 64 (wordToNat (table_root l4eval) + x * 8)).

     iDestruct (unfold_access_shrink cr3val γ γa  m lsmap (delete (l4 ^+ offset_of_vaddr_l4 va) (delete l4entrypointer paddrs)) l3entrypointer  ) as  "HPGasishrunk".

         unfold P_gasi_id_changed.
  
    
    iAssert (⌜m !! cr3val = Some γa⌝)%I as "Haspacelookup2".
    {
      iPureIntro.
      done.
    }
    
    iSpecialize ("HPGasishrunk" with "Haspacelookup").

    
    unfold is_addrspace_extended_id.
    iDestruct "Hiaspace" as "[Hiaspace HL4L1s]".
    unfold addr_space_pickup_id_changed.
    iDestruct "Hiaspace" as (γa2) "[% [Hvpointsto [Hdauth Hrest]]]".
    assert(γa2 = γa).
    {
      rewrite H31 in H32.
      inversion H32.

      done.
    }
    rename H33 into Hgammaeq2.
    rewrite Hgammaeq2.


    iDestruct (dmap_lookup_non_drop_v γa  (delete (l4 ^+ offset_of_vaddr_l4 va) (delete l4entrypointer paddrs)) l3entrypointer (4-1)  with "Hdauth") as "Hidenlookup".
    
    (*iDestruct "Hl3exists" as  "[Hl3exists %]".*)
    iSpecialize ("Hidenlookup" with "Hl3exists").
    iDestruct "Hidenlookup" as "[#Hl3in [Hdauth Hl3exists]]".

    
    iSpecialize ("HPGasishrunk" with "Hl3exists").
    
    iDestruct "Hrest" as "[Hrange3 [ Hoverflow3  Hpaddrs3 ]]".
    unfold directtablemap_auth_v.
    iDestruct "Hoverflow" as "#Hoverflow".
    iDestruct "Hrange" as "#Hrange".
    
    iSpecialize ("HPGasishrunk" with "[HMstableauth Hoverflow  HL4L1s Hdauth  Hpaddrs3 Hoverflow Hrange  Hvpointsto]").
    {
      
      iSplitL "HMstableauth".
      {
        iFrame "HMstableauth".
      }
      intros.
      iSplitR "HL4L1s" .
      2:{
        iFrame "HL4L1s".
      }
      
      iExists γa.
      iSplitR.
      {
        done.
      }

      iFrame "Hvpointsto".
      iFrame "Hdauth".
      rewrite <-Hgammaeq.
      
      iFrame "Hrange".
      iFrame "Hoverflow".
      iFrame "Hpaddrs3".
      
    }
    iMod "HPGasishrunk".
    iDestruct "HPGasishrunk" as "[HPGasishrunk Hvl3epointsto]".
    
    iDestruct "HPGasishrunk" as "[HPgasishrunk [HL4L1s Hfrags]]".
    


    
    iDestruct "Hvl3epointsto" as (qss3 qpp3 mvalid3) "[Hl3esmapsto [Hl3epaddmapsto [Hl3echildrenbot Hl3echildren]]]".
    iDestruct "Hl3echildren" as "[Hl3echildren [ % [Hqinvalid3 %]]]".

    iDestruct "Hqinvalid3" as "%".
    rename H35 into Hqinvalid3.
    
    iAssert ((pte_pointsto_qm_qs_qp γ (l3entrypointer ^+ offset) l3entrypointer mvalid3 qpp3 qss3 qm) cr3val)%I with "[Hl3epaddmapsto Hl3esmapsto HMstablemapstocall1_1]" as "Hvplm3e".
    {

      unfold pte_pointsto_qm_qs_qp.
      iExists γa.
      iSplitL "HMstablemapstocall1_1".
      {
        
        iFrame "HMstablemapstocall1_1".
      }
      iSplitL "Hl3esmapsto".
      {
        iFrame "Hl3esmapsto".
      }
      iFrame "Hl3epaddmapsto".
    }
    
    iAssert(P_gasi_id_changed γ m lsmap  (delete l3entrypointer (delete (l4 ^+ offset_of_vaddr_l4 va) (delete l4entrypointer paddrs))  ) cr3val)%I with "[HL4L1s HPgasishrunk Hfrags]" as "HPgasi".
    {
      unfold P_gasi_id_changed.

      iFrame "HPgasishrunk".
      unfold is_addrspace_extended_id.
      iSplitL "HL4L1s".
      {

        iDestruct "HL4L1s" as (γa2') "HL4L1s".
        unfold addr_space_pickup_id_changed.
        iExists γa2'.
        iFrame "HL4L1s".
      }
      iFrame "Hfrags".
      
    }
Print  pte_initialize_verbose.children_v.
     set Pf3 := 
       (

          (
           directtable_ptsto_v γa (l4 ^+ offset_of_vaddr_l4 va) 4 1%Qp ∗
           pte_pointsto_qm_qs_qp γ (l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE) (l4 ^+ offset_of_vaddr_l4 va) l4eval 1 qs qm ∗
           children_4 γa va (l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE) l4eval   ) ∗
                                                                                                                     
         ( Mstable_ptsto_v γ γa qm ∗
        Mstable_ptsto_v γ γa qm ∗ Mstable_ptsto_v γ γa qm) ∗
        virtual_pointsto γ maddr base qm 1 ∗
        virtual_pointsto γ (wminus maddr w8_64)  rbpv qm 1 ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 8))) l4 qm 1 ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16))) va qm 1 ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 24))) 
               (l4
                ^+ wshiftll (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 39 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                     (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))) qm 1 ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32))) (table_root l4eval) qm 1 ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 40)))
        (table_root l4eval
                ^+ wshiftll
                     (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 30 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))
                      ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                     (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)))qm 1 ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 48))) rbpv48 qm 1 ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 56))) rbpv56 qm 1 ∗
        (PTrue -∗  wpd_def es s E (P'_walkpgdir γ (*γa*) m lsmap paddrs (*base*) rbpv l4 maddr va qs qm  (*1*) q P_frame)))%I.
                    Check dmapsto.                                                                                                      
     set pre3 :=
     
       (Pf3 ∗

         (ir r9 ↦ᵣ num r9vpost4) ∗
        (ir r10 ↦ᵣ num (wzero 64)) ∗
        (ir r11 ↦ᵣ num (wone 64)) ∗
        (ir rsi ↦ᵣ num (wshiftll
                    (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 30 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))
                     ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                    (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)))) ∗

          Mstable_ptsto_v γ γa qm  ∗       
      
     (*    dmapsto γa l3entrypointer  3  ∗*)
         pte_pointsto_qm_qs_qp γ (l3entrypointer ^+ offset) l3entrypointer mvalid3 qpp3 qss3 qm        ∗
         children γa 3 mvalid3 (l3entrypointer ^+ offset)  ∗ 
         (⌜qpp3 = 1%Qp ↔ (∃ p : positive, (wordToN (mvalid3 ^& wone 64) + wordToN (^~ (wone 64)))%N = N.pos p)⌝ ) ∗
      
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ (^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 64)))) base qm 1 ∗

     (*   virtual_pointsto γ
                 (WordImpl.wminus
                    (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
                       ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32))) w8_64) rbp40vpost4 qm 1 ∗ *)
                 
      virtual_pointsto γ
                (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
                 ^+  ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 8))) rbp8vpost4 qm 1 ∗
     virtual_pointsto γ
                 (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
                  ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16))) rbp16vpost4 qm 1 ∗
      virtual_pointsto γ
                 (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
                    ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 24))) rbp24vpost4 qm 1 ∗
                 
     virtual_pointsto γ
                (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
                   ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32))) rbp32vpost4 qm 1 ∗                
     virtual_pointsto γ
               (WordImpl.wminus
                  (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
                   ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32))) w8_64 ^+ (^~ (WordImpl.concat (WordImpl.zero 32)  (WordImpl.from_nat 32 8))))
               rbp48vpost4 qm 1 ∗
    virtual_pointsto γ
                (WordImpl.wminus
                   (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
                    ^+  ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32))) w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 16))) rbp56vpost4
                qm 1 ∗
                
        fl rflags ↦ᵣ flg   flaglistaddrsirsi ∗
        gen_flag_interp_v flaglistmappost4 ∗
        Pflags_random (DfracOwn 1) ∗
        (ir rax ↦ᵣ num (table_root l4eval
                  ^+ wshiftll
                       (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 30 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))
                        ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                       (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)))) ∗
        (ir r8 ↦ᵣ num r8vpost4) ∗
        
        (ir rcx ↦ᵣ num rcvpost4) ∗
        (ir rdx ↦ᵣ num rdvpost4) ∗
        (ir rdi ↦ᵣ num (table_root l4eval
                  ^+ wshiftll (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 30 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                       (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)))) ∗
        (ir rbp ↦ᵣ num (WordImpl.wminus maddr w8_64)) ∗
        
        P_frame)%I.
     
  
  

     set frame_to_call3 := (Pf3 ∗ P_frame)%I.
     set post_L3 :=  (
                     ( P_pte_get_next_table'_data
                         γ γa  (WordImpl.wminus
                                  maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64)))
                         m lsmap  (delete l3entrypointer (delete (l4 ^+ offset_of_vaddr_l4 va) (delete l4entrypointer paddrs)))
                         l3entrypointer
                         (WordImpl.wminus maddr w8_64)
                         base  3  qs qm  1 q frame_to_call3 
                     )
                   )%I.
             


     
         
    iApply (wpd_call_ind  _ _ _   _ m lsmap  (delete l3entrypointer (delete (l4 ^+ offset_of_vaddr_l4 va) (delete l4entrypointer paddrs)))  rbx _ _ _ _ pre3   post_L3 cr3val qm 1
              with
               "[ Hreturncurrent HPCall3]").
    3:{
      

       iSpecialize ("HPCall2" $! frame_to_call3).
       iSpecialize ("HPCall2" $! l4entrypointer).
       
       iSpecialize ("HPCall2" $! l3entrypointer).
       
      
       iFrame "Hcr3".
       unfold Pcallind.

       iSplitR "Hrbx Hrsp HPgasi HPCall2 Hrbp72 Hrip".
       2:{
         
         iFrame "Hrsp".
         iFrame "Hrip".
         iFrame "Hrbx".
         iFrame "Hrbp72".
         iFrame  "HPCall2".
         unfold wpd_jmp_je32.P_gasi_id.
         unfold  wpd_call_ind.P_gasi_id.
         unfold is_addrspace_extended_id_flags.
         iDestruct "HPgasi" as "[HMstable [Hflags Hrest]]".
         
         unfold P'callind.
         iFrame "Hflags".
         iFrame "Hrest".
         iFrame "HMstable".
           

       }
       
         
       unfold pre3.
       unfold Pf3.
         iDestruct "HMstablemapsto2" as "[HMstablemapsto2_1  [HMstablemapsto2_2 [HMstablemapsto3_1 HMstablemapsto3_2]]]".
       iSplitL "Hidmapsto Hventry HMstablemapsto2_2 HMstablemapsto3_1 HMstablemapsto3_2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hpost Hrange3 Hoverflow3  Hchildren ".
       2:{
         
       iFrame "Hr9".
       iFrame "H10".
       iFrame "Hone".
       iFrame "Hrsi".

     

       
       iFrame "HMstablemapsto2_1".
       (*iSplitL "Hl3exists".
       {
         assert (4-1 = 3) as Hsubeq.
         {
           done.
         }
         rewrite Hsubeq.
         iFrame "Hl3exists".
       }*)
       iSplitL "Hvplm3e".
       {
         iFrame "Hvplm3e".
       }
       iSplitL "Hl3echildren".
       {
         
         iFrame "Hl3echildren".
       }
       iSplitR.
       {
         iPureIntro.
         done.
         }
       iSplitL "Hmaddr'".
       {
         
         iFrame "Hmaddr'".
       }

       (*
       iSplitL "Hrbp3240".
       {
         iFrame "Hrbp3240".
       }*)

       iSplitL "Hrbp328".
       {
         
         iFrame "Hrbp328".
       }
       iSplitL "Hrbp3216".
       {
         iFrame "Hrbp3216".
       }
       iSplitL "Hrbp3224".
       {
         iFrame "Hrbp3224".
       }
        iSplitL "Hrbp3240".
       {
         iFrame "Hrbp3240".
       }
       (*
       iSplitL "Hrbp32'".
       {
         iFrame "Hrbp32'".
       }
*)
       iSplitL "Hrbp8'".
       {
         iFrame "Hrbp8'".
       }
       iSplitL "Hrbp16'".
       {
         iFrame "Hrbp16'".
       }
       iSplitL  "Hrflags".
       {
         iFrame "Hrflags".
       }
       
       iSplitL  "Hflagsauth".
       {
         iFrame "Hflagsauth".
       }
       iSplitL "Hflags".
       {
         iFrame "Hflags".
       }
       iSplitL "Hrax".
       {
         iFrame "Hrax".
       }
       iSplitL  "Hr8".
       {
         iFrame "Hr8".
       }
       iSplitL  "Hrcx".
       {
         iFrame "Hrcx".
       }
       iSplitL "Hrdx".
       {
         iFrame "Hrdx".
       }
       iSplitL "Hrdi".
       {
         iFrame  "Hrdi".
       }
       iSplitL "Hrbp".
       {
         iFrame "Hrbp".
       }

                                                       
       iFrame "HPframe".
       }
       iSplitL "Hidmapsto Hchildren Hventry".
       {
         iFrame "Hidmapsto".
         iFrame "Hventry".
         unfold pte_initialize_verbose.children_v.
         unfold children.
         unfold children_4.
         unfold childrenindexlist.
         auto.
       }
       
       iSplitL "HMstablemapsto2_2 HMstablemapsto3_1 HMstablemapsto3_2".
       {
         iFrame "HMstablemapsto2_2".
         iFrame "HMstablemapsto3_2".
         iFrame "HMstablemapsto3_1".
       }
       iSplitL "Hmaddr".
       {
         iFrame "Hmaddr".
       }
       iSplitL "Hmaddrfrombase".
       {
         
         iFrame "Hmaddrfrombase".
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
       iFrame "Hpost".
              
    }   
       
    2:{
      done.
    }

    iIntros "%".
    iIntros "[Hcr3 Hpost]".
    
    unfold P'callindPost.
    (* [Hrbp72 HPgasi] *)
    iDestruct "Hpost" as "[Hpost [Hrbx [Hrip Hrsp  ]]]".
    unfold post_L4.
    unfold P_pte_get_next_table'_data.
    unfold post_L3.
    unfold P_pte_get_next_table'_data.
    
    
    iDestruct "Hpost" as
      (l3eval flaglistmappost3 flaglistpost3 rcvpost3 rdvpost3 rdivpost3  rbp24vpost3  r9vpost3  rbp8vpost3 rbp16vpost3) "Hpost3".
    iDestruct "Hpost3" as (rbp32vpost3  rbp48vpost3 rbp56vpost3  rsivpost3 r8vpost3 )  "Hpostcall3".
    unfold Pf3.



    
    iDestruct "Hpostcall3" as "[Hidmapsto [Hventry [ Hflagsauth [ Hflags [Hrflags [Hrbp [Hrbp8' [Hrbp16' [Hrax [Hrcx [Hrdx [Hrdi [Hrbp32' [HMstablemapsto1_1 [Hr9 [H10  [Hrbp72 [Hrbp328 [Hrbp3216 [Hrbp3224 [Hrsi [Hr8 [Hone  [Hmaddr'  [HPgasi [HPframe Hchildren ]]]]]]]]]]]]]]]]]]]]]]]]]]".
    unfold frame_to_call.
    unfold Pf.

    unfold pte_initialize_verbose.children_v.
    unfold frame_to_call3 .
    iDestruct "HPframe" as "[HPf HPframe]".
    iDestruct "HPf" as " [Hl4e [HMstablemapsto2 [Hmaddr [Hmaddrfrombase [Hrbp8 [Hrbp16 [Hrbp24[ Hrbp32[ Hrbp40[ Hrbp48 [Hrbp56 Hpost]]]]]]]]]]]".

    unfold pte_initialize_verbose.children_v.
    set ret2 := (WordImpl.wplus
                    (WordImpl.wplus
                       (WordImpl.wplus
                          (WordImpl.wplus
                             (WordImpl.wplus
                                (WordImpl.wplus
                                   (WordImpl.wplus
                                      (WordImpl.wplus
                                         (WordImpl.wplus
                                            (WordImpl.wplus (ret_addr ^+ WordImpl.from_nat 64 2)
                                               (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
                                         (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 4))
                                   (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 4)) 
                             (WordImpl.from_nat 64 3)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7))
                    (WordImpl.from_nat 64 11) ^+ WordImpl.from_nat 64 2).
    
      iApply (wpd_mov_vmem64_reg64_off  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P_frame with
               "[HPCall3 Hl4e Hreturncurrent Hidmapsto Hventry Hflagsauth Hflags Hrflags  Hrbp8' Hrbp16' Hrcx Hrdx Hrdi Hrbp32' HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224 Hrsi  Hr8 Hone  Hmaddr' HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24  Hrbp40 Hrbp32 Hrbp56 Hpost Hchildren Hrbx  Hrsp Hrbp72 
 ]").
    3:{
      unfold wpd_mov_vmem64_reg64_off.P.
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrax".
      iFrame "Hrbp".
      
      iFrame "HPframe".
      
     iFrame "Hrbp48".
      iFrame "HPgasi".
    }
    2:{
      done.
    }
    iIntros "%".
    iIntros "HPostrbpmov".
    iDestruct "HPostrbpmov" as "[Hcr3 HPostrbpmov]".
    unfold  wpd_mov_vmem64_reg64_off.P'.
    iDestruct "HPostrbpmov" as "[Hrip [Hrax [Hrbp [Hrbp48 [HPgasi  HPframe]]]]]".

    
    iApply (wpd_mov_reg64_vmem64_off_rx _ _ _ _ rbp _ _ _ (^~ (natToWord 32 48) ) rax _ _ _ _ cr3val P_frame _ _  with
             "[HPCall3 Hl4e Hreturncurrent  Hidmapsto Hventry Hflagsauth Hflags Hrflags  Hrbp8' Hrbp16' Hrcx Hrdx Hrdi Hrbp32' HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224 Hrsi Hr8 Hone  Hmaddr' HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24  Hrbp40 Hrbp32 Hrbp56 Hpost  Hchildren Hrbx  Hrsp Hrbp72   ]").
    3:{
      unfold wpd_mov_reg64_vmem64_off.P.
      iFrame "Hrbp".
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrax".
      iFrame "Hrbp48".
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
    iDestruct "HPostrbpmov" as "[Hrip [Hrax [Hrbp [Hrbp48 [HPgasi HPframe]]]]]".

      
    iApply (wpd_mov_reg64_vmem64_off_rx _ _ _ _ rbp _ _ _ (^~ (natToWord 32 16) ) rsi _ _ _ _ cr3val P_frame _ _  with
             "[HPCall3 Hl4e Hreturncurrent  Hidmapsto Hventry Hflagsauth Hflags Hrflags  Hrbp8' Hrbp16' Hrax Hrcx Hrdx Hrdi Hrbp32' HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224  Hr8 Hone  Hmaddr' HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8  Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hpost  Hchildren Hrbx  Hrsp Hrbp72   ]").
    3:{
      unfold wpd_mov_reg64_vmem64_off.P.
      iFrame "Hrbp".
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrsi".
      iFrame "Hrbp16".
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
    iDestruct "HPostrbpmov" as "[Hrip [Hrsi [Hrbp [Hrbp16 [HPgasi HPframe]]]]]".

     iApply (wpd_shr_reg64_imm8 _ _ _  (WordImpl.from_nat 8 15) _ _ _   _ P_frame  cr3val  with
            "[ 
  HPCall3 Hl4e Hreturncurrent  Hidmapsto Hventry Hflagsauth Hflags  Hrbp Hrbp8' Hrbp16' Hrax Hrcx Hrdx Hrdi Hrbp32' HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224 Hr8 Hone  Hmaddr' HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hpost  Hchildren Hrbx  Hrsp Hrbp72 HPgasi
  ]").
   3:{
     iFrame "Hcr3".
     iFrame "Hrip".
     iFrame "HPframe".
     iFrame "Hrflags".
     iFrame "Hrsi".
     
   }
   2:{
     done.
   }
   iIntros "%".
   iIntros "[Hcr3 Hpost']".
   iDestruct "Hpost'" as (flagslistshr3) "[Hrip  [Hrflags [Hrsi HPframe]]]".

    iApply (wpd_and_reg64_imm32  _ _ _ _ _ _ _  _  cr3val  P_frame with
              "[ 
 HPCall3 Hl4e Hreturncurrent  Hidmapsto Hventry Hflagsauth Hflags  Hrbp Hrbp8' Hrbp16' Hrax Hrcx Hrdx Hrdi Hrbp32' HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224  Hr8 Hone  Hmaddr' HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hpost  Hchildren Hrbx  Hrsp Hrbp72 HPgasi  ]").
     3:{
       unfold wpd_and_reg64_imm32.P .
       
       iFrame "Hcr3".
       iFrame "Hrflags".
       iFrame "Hrsi".
       iFrame  "Hrip".
       iFrame "HPframe".
     }
     
     2:{
       done.
     }
     iIntros "%". 
     iIntros "[Hcr3 Hpost']".
     iDestruct "Hpost'" as (flaglistfieldrcx3'') "[Hrip [Hrflags  [Hrsi HPframe]]]".

     iApply (wpd_shl_reg64_imm8  _ _ _ _ _ _ _ _  P_frame  cr3val  with
              "[ 
 HPCall3 Hl4e Hreturncurrent  Hidmapsto Hventry Hflagsauth Hflags  Hrbp Hrbp8' Hrbp16' Hrax Hrcx Hrdx Hrdi Hrbp32' HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224  Hr8 Hone  Hmaddr' HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hpost  Hchildren Hrbx  Hrsp Hrbp72 HPgasi ]").
   3:{
     unfold wpd_shl_reg64_imm8.P.
     iFrame "Hrflags".
     iFrame "Hcr3".
     iFrame "HPframe".
     iFrame "Hrip".
     iFrame "Hrsi".
     }
     2:{
       done.
     }
     iIntros "%".
     iIntros "[Hcr3 Hpost']".
     
     iDestruct "Hpost'" as (flaglistr8reset3'''') "[Hrip [Hrflags [Hrsi  HPframe]]]".

           iApply(wpd_add_reg64_reg64 _ _ _ _ _ _ _ _ _ _ P_frame with "[  
HPCall3  Hl4e Hreturncurrent  Hidmapsto Hventry Hflagsauth Hflags  Hrbp Hrbp8' Hrbp16'  Hrcx Hrdx Hrdi Hrbp32' HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224  Hr8 Hone  Hmaddr' HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hpost  Hchildren Hrbx  Hrsp Hrbp72 HPgasi ]").
   3:{
     unfold wpd_sub_reg64_reg64.P.
     
     iFrame "HPframe".
     iFrame "Hrsi".
     iFrame "Hrip".
     iFrame "Hrax".
     iFrame "Hrflags".
     iFrame "Hcr3".
   }
   2:{
     done.
   }
   iIntros "%".
   iIntros "[Hcr3 Hpostrdircxaddrdi]".
   iDestruct "Hpostrdircxaddrdi" as (flaglistaddrsirsi3) "[Hrip [Hrflags [Hrsi [Hrax HPframe]]]]".

   iDestruct "Hrax" as (wrax3 brax3)"[% Hrax]".

   
    iAssert( ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝ ∗
              ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝)%I as "%";first by auto.
     destruct H44 as (H4513&H4523).

    
            
     specialize (H4523 (table_root l3eval)
                  (wshiftll
                (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 15 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))
                 ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511)) (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)))
                  wrax3 brax3).
     specialize (H4523 H43).

     rewrite H4523.

     iApply (wpd_mov_vmem64_reg64_off _ _ _  _ rbp _ _ _  ( ^~ (natToWord 32 56) ) rax _ _  _  _ cr3val _  _ P_frame with
              "[HPCall3 Hl4e Hreturncurrent  Hidmapsto Hventry Hflagsauth Hflags Hrflags  Hrbp8' Hrbp16'  Hrcx Hrdx Hrdi Hrbp32' HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224 Hrsi Hr8 Hone  Hmaddr' HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48  Hpost  Hchildren Hrbx  Hrsp Hrbp72     ]").
    3:{
      unfold wpd_mov_vmem64_reg64_off.P.
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrax".
      iFrame "Hrbp".
      
      iFrame "HPframe".
      iFrame "Hrbp56".
      iFrame "HPgasi".
    }
    2:{
      done.
    }
    iIntros "%".
    iIntros "HPostrbpmov".
    iDestruct "HPostrbpmov" as "[Hcr3 HPostrbpmov]".
    unfold  wpd_mov_vmem64_reg64_off.P'.
    iDestruct "HPostrbpmov" as "[Hrip [Hrax [Hrbp [Hrbp56 [HPgasi  HPframe]]]]]".

  iApply (wpd_mov_reg64_vmem64_off_rx _ _ _ _ rbp _ _ _ (^~ (natToWord 32 56) ) rdi _ _ _ _ cr3val P_frame _ _  with
             "[HPCall3 Hl4e Hreturncurrent  Hidmapsto Hventry Hflagsauth Hflags Hrflags  Hrbp8' Hrbp16' Hrax Hrcx Hrdx  Hrbp32' HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224 Hrsi Hr8 Hone  Hmaddr' HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48  Hpost  Hchildren Hrbx  Hrsp Hrbp72 
  ]").
    3:{
      unfold wpd_mov_reg64_vmem64_off.P.
      iFrame "Hrbp".
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrdi".
      iFrame "Hrbp56".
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
    iDestruct "HPostrbpmov" as "[Hrip [Hrdi [Hrbp [Hrbp56 [HPgasi HPframe]]]]]".

    iApply (wpd_mov_reg64_imm64 _ _ _ _ _ _    _ P_frame  with
            "[HPCall3 Hl4e Hreturncurrent  Hidmapsto Hventry Hflagsauth Hflags Hrflags Hrbp Hrbp8' Hrbp16' Hrax Hrcx Hrdx Hrdi Hrbp32' HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224 Hrsi Hr8 Hone  Hmaddr' HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hpost  Hchildren   Hrsp Hrbp72 HPgasi
 ]").
           3:{
             unfold  wpd_mov_reg64_imm64.P .
             
             iFrame "Hrip".
             iFrame "Hrbx".
             iFrame "HPframe".
             iFrame "Hcr3".
       }
       2:{
         done.
       }
       iIntros "%". 
     iIntros "[Hcr3 Hpostrbx3]".
     iDestruct "Hpostrbx3" as "[Hrip [Hrbx HPframe]]".


     set Φ' := λ (i:nat) v, (

     directtable_ptsto γa (natToWord 64 (wordToNat (table_root l3eval) + v * 8)) (3 - 1) 1 ∗
                                    ⌜(3 = 4 → v = wordToNat (offset_of_vaddr_l4 (l3entrypointer ^+ natToWord 64 KERNBASE)))
                                     ∧ (3 = 3 → v = wordToNat (offset_of_vaddr_l3 (l3entrypointer ^+ natToWord 64 KERNBASE)))
                                      (* ∧ (3 = 2 → v = wordToNat (offset_of_vaddr_l2 (l3entrypointer ^+ natToWord 64 KERNBASE)))*)⌝)%I.               

    
    destruct (lookup_lt_is_Some childrenindexlist (wordToNat (offset_of_vaddr_l3 va))) eqn:Hlindex.
    unfold childrenindexlist in i.
    rename i into Hlookupl3.
    
    assert (is_Some (seq 0 511 !! wordToNat (offset_of_vaddr_l3 va)))as Hissomel2.
    {
      apply Hlookupl3.
      specialize (Hl3indexinv va).
      done.
    }

    
    unfold offset_of_vaddr_l3 in Hissomel2.
    
    destruct Hissomel2 as [x3 Hissomel2].
    iDestruct "Hchildren" as "[Hchildren _]".
     
    iAssert ( ⌜ 3 >2 ⌝ )%I as "H32".
    {
      iPureIntro.
      lia.
    }
    iSpecialize ("Hchildren" with "H32").
    iSpecialize ("Hchildren" with "H32").



    
    iDestruct (big_sepL_delete  Φ' childrenindexlist (wordToNat (offset_of_vaddr_l3 va)) x3 with "Hchildren") as "[Hl2exists Hchildren2]".
    {
      unfold childrenindexlist.
      unfold is_Some in Hissomel2.

      eauto.
    }
    unfold Φ'.

    iDestruct "Hl2exists" as "Hl2exists".


     unfold wpd_mov_reg64_vmem64_off.P_gasi_id.
     iDestruct "HPgasi" as "[HMstableauth Hiaspace]".

     iDestruct (Msmap_lookup_non_drop with "HMstableauth") as "HH".
     unfold Mstable_ptsto_v.

     iSpecialize ("HH" with  "HMstablemapsto1_1").
     iDestruct "HH" as "[% [HMstableauth HMstablemapstocall1_1]]".
     set l2entrypointer := (natToWord 64 (wordToNat (table_root l3eval) + x3 * 8)).

     iDestruct (unfold_access_shrink cr3val γ γa  m lsmap   (delete l3entrypointer (delete l3entrypointer (delete (l4 ^+ offset_of_vaddr_l4 va) (delete l4entrypointer paddrs))))  ) as  "HPGasishrunk".

         unfold P_gasi_id_changed.
  
    
    iAssert (⌜m !! cr3val = Some γa⌝)%I as "Haspacelookup3".
    {
      iPureIntro.
      done.
    }
    
    iSpecialize ("HPGasishrunk" with "Haspacelookup").

    
    unfold is_addrspace_extended_id.
    iDestruct "Hiaspace" as "[Hiaspace HL4L1s]".
    unfold addr_space_pickup_id_changed.
             
    iDestruct "Hiaspace" as (γa3) "[% [Hvpointsto [Hdauth Hrest]]]".
    assert(γa3 = γa).
    {
      rewrite H47 in H48.
      inversion H48.

      done.
    }
    rename H49 into Hgammaeq3.
    rewrite Hgammaeq3.

    iDestruct (dmap_lookup_non_drop_v γa  (delete l3entrypointer (delete l3entrypointer (delete (l4 ^+ offset_of_vaddr_l4 va) (delete l4entrypointer paddrs)))) l2entrypointer (4-1-1)  with "Hdauth") as "Hidenlookup".

    iDestruct "Hl2exists" as "[Hl2exists %]".
    rename H49 into Hl2exists.
    iSpecialize ("Hidenlookup" with "Hl2exists").
    iDestruct "Hidenlookup" as "[#Hl2in [Hdauth Hl2exists]]".
    
    iSpecialize ("HPGasishrunk" with "Hl2exists").
    
    iDestruct "Hrest" as "[Hrange3 [ Hoverflow3  Hpaddrs' ]]".
    unfold directtablemap_auth_v.
    iDestruct "Hoverflow" as "#Hoverflow".
    iDestruct "Hrange" as "#Hrange".
    
    iSpecialize ("HPGasishrunk" with "[HMstableauth Hoverflow  HL4L1s Hdauth  Hpaddrs' Hoverflow Hrange  Hvpointsto]").
    {
      
      iSplitL "HMstableauth".
      {
        iFrame "HMstableauth".
      }
      intros.
      iSplitR "HL4L1s" .
      2:{
        iFrame "HL4L1s".
      }
      
      iExists γa.
      iSplitR.
      {
        done.
      }

      iFrame "Hvpointsto".
      iFrame "Hdauth".
      rewrite <-Hgammaeq.
      
      iFrame "Hrange".
      iFrame "Hoverflow".
      iFrame "Hpaddrs'".
      
    }
    iMod "HPGasishrunk".
    iDestruct "HPGasishrunk" as "[HPGasishrunk Hvl2epointsto]".
    
    iDestruct "HPGasishrunk" as "[HPgasishrunk [HL4L1s Hfrags]]".
    

    iDestruct "Hvl2epointsto" as (qss2 qpp2 mvalid2)  "[Hl2esmapsto [Hl2epaddmapsto [Hl2echildrenbot Hl2echildren]]]".
    
    iDestruct "Hl2echildren" as  " [Hl2echildren [ % [Hqinvalid2 %]]]".
    
    iAssert ((pte_pointsto_qm_qs_qp γ (l2entrypointer ^+ offset) l2entrypointer mvalid2 qpp2 qss2 qm) cr3val)%I with "[Hl2epaddmapsto Hl2esmapsto HMstablemapstocall1_1]" as "Hvplm2e".
    {

      unfold pte_pointsto_qm_qs_qp.
      iExists γa.
      iSplitL "HMstablemapstocall1_1".
      {
        
        iFrame "HMstablemapstocall1_1".
      }
      iSplitL "Hl2esmapsto".
      {
        iFrame "Hl2esmapsto".
      }
      iFrame "Hl2epaddmapsto".
    }
    
    iAssert(P_gasi_id_changed γ m lsmap  (delete l2entrypointer  (delete l3entrypointer (delete l3entrypointer (delete (l4 ^+ offset_of_vaddr_l4 va) (delete l4entrypointer paddrs))))) cr3val)%I with "[HL4L1s HPgasishrunk Hfrags]" as "HPgasi".
    {
      unfold P_gasi_id_changed.

      iFrame "HPgasishrunk".
      unfold is_addrspace_extended_id.
      iSplitL "HL4L1s".
      {

        iDestruct "HL4L1s" as (γa2') "HL4L1s".
        unfold addr_space_pickup_id_changed.
        iExists γa2'.
        iFrame "HL4L1s".
      }
      iFrame "Hfrags".
      
    }


    iDestruct "Hqinvalid2" as "%".
    rename H51 into Hqinvalid2.

    
     set Pf2 := 
       (

          ( 
           directtable_ptsto_v γa (l4 ^+ offset_of_vaddr_l4 va) 4 1%Qp ∗
           pte_pointsto_qm_qs_qp γ (l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE) (l4 ^+ offset_of_vaddr_l4 va) l4eval 1 qs qm ∗
           children_4 γa va (l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE) l4eval 
           ) ∗
                                                                                                           
       (
       (* directtable_ptsto_v γa l3entrypointer  3 q ∗*)
         pte_pointsto_qm_qs_qp γ (l3entrypointer ^+ offset) l3entrypointer l3eval 1 qs qm        ∗
         children_3_v γa va (l3entrypointer ^+ offset) l3eval  

      )∗                                                   
                                                                                                                     
         (Mstable_ptsto_v γ γa qm ∗ Mstable_ptsto_v γ γa qm) ∗
        virtual_pointsto γ maddr base qm 1 ∗
        virtual_pointsto γ (wminus maddr w8_64)  rbpv qm 1 ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 8))) l4 qm 1 ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16))) va qm 1 ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 24))) 
               (l4
                ^+ wshiftll (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 39 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                     (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))) qm 1 ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~( WordImpl.concat (WordImpl.zero 32) (natToWord 32 32))) (table_root l4eval) qm 1 ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~(WordImpl.concat (WordImpl.zero 32)  (natToWord 32 40)))
        (table_root l4eval
                ^+ wshiftll
                     (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 30 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))
                      ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                     (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)))qm 1 ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~(WordImpl.concat (WordImpl.zero 32)  (natToWord 32 48))) (table_root l3eval)  qm 1 ∗
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~(WordImpl.concat (WordImpl.zero 32)  (natToWord 32 56))) (table_root l3eval
                ^+ wshiftll (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 15 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                     (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)))  qm 1 ∗
        (PTrue -∗  wpd_def es s E (P'_walkpgdir γ (*γa*) m lsmap paddrs (*base*)  rbpv l4 maddr va qs qm  (*1*) q P_frame)))%I.
                                                                                                                          
     set pre2 :=
     
       (Pf2 ∗

         (ir r9 ↦ᵣ num r9vpost3) ∗
        (ir r10 ↦ᵣ num (wzero 64)) ∗
        (ir r11 ↦ᵣ num (wone 64)) ∗
        (ir rsi ↦ᵣ num (wshiftll (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 15 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                    (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)))) ∗

          Mstable_ptsto_v γ γa qm  ∗

       

          (
            children γa 2 mvalid2  (l2entrypointer ^+ offset) ∗ 
              ⌜qpp2 = 1%Qp
                  ↔ (∃ p : positive, (wordToN (mvalid2 ^& wone 64) + wordToN (^~ (wone 64)))%N = N.pos p)⌝ ∗
         pte_pointsto_qm_qs_qp γ (l2entrypointer ^+ offset) l2entrypointer mvalid2 qpp2 qss2 qm
      )∗
      
        virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 64))) base qm 1 ∗

(*        virtual_pointsto γ
                 (WordImpl.wminus
                    (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
                       ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32))) w8_64) rbp40vpost3 qm 1 ∗ 
                 *)
      virtual_pointsto γ
                (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
                 ^+ ^~(WordImpl.concat (WordImpl.zero 32) (natToWord 32 8))) rbp8vpost3 qm 1 ∗
     virtual_pointsto γ
                 (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
                  ^+ ^~(WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16))) rbp16vpost3 qm 1 ∗
      virtual_pointsto γ
                 (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
                    ^+ ^~(WordImpl.concat (WordImpl.zero 32)  (natToWord 32 24))) rbp24vpost3 qm 1 ∗
                 
     virtual_pointsto γ
                (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
                   ^+ ^~(WordImpl.concat (WordImpl.zero 32) (natToWord 32 32))) rbp32vpost3 qm 1 ∗                
     virtual_pointsto γ
               (WordImpl.wminus
                  (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
                   ^+ ^~(WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32))) w8_64 ^+ ^~(WordImpl.concat (WordImpl.zero 32)  (WordImpl.from_nat 32 8)))
               rbp48vpost3 qm 1 ∗
    virtual_pointsto γ
                (WordImpl.wminus
                   (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
                    ^+ ^~(WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32))) w8_64 ^+ ^~(WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16))) rbp56vpost3
                qm 1 ∗
                
        fl rflags ↦ᵣ flg   flaglistaddrsirsi3 ∗
        gen_flag_interp_v flaglistmappost3 ∗
        Pflags_random (DfracOwn 1) ∗
        (ir rax ↦ᵣ num (table_root l3eval
                  ^+ wshiftll (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 15 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                       (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)))) ∗
        (ir r8 ↦ᵣ num r8vpost3) ∗
        
        (ir rcx ↦ᵣ num rcvpost3) ∗
        (ir rdx ↦ᵣ num rdvpost3) ∗
        (ir rdi ↦ᵣ num (table_root l3eval
                  ^+ wshiftll (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 15 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                       (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)))) ∗
        (ir rbp ↦ᵣ num (WordImpl.wminus maddr w8_64)) ∗
        
        P_frame)%I.
     
  
     set frame_to_call2 := (Pf2 ∗ P_frame)%I.
     set post_L2 :=  (
                     ( P_pte_get_next_table'_data
                         
                         γ γa  (WordImpl.wminus
                                  maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64)))
                         m lsmap
          (delete l2entrypointer
               (delete l3entrypointer (delete l3entrypointer (delete (l4 ^+ offset_of_vaddr_l4 va) (delete l4entrypointer paddrs))))) 
                         (l2entrypointer)
                         (WordImpl.wminus maddr w8_64)
                         base  2  qs qm  1 q frame_to_call2 
                     )
                   )%I.

     iApply (wpd_call_ind  _ _ _   _ m lsmap
               (delete l2entrypointer (delete l3entrypointer (delete l3entrypointer (delete (l4 ^+ offset_of_vaddr_l4 va) (delete l4entrypointer paddrs)))))   rbx _ _ _ _ pre2   post_L2 cr3val qm 1
              with
               "[ Hreturncurrent ]").
    3:{


        iSpecialize ("HPCall3" $! frame_to_call2).
       iSpecialize ("HPCall3" $! l4entrypointer).
       
       iSpecialize ("HPCall3" $! l3entrypointer).
       
       iSpecialize ("HPCall3" $! l2entrypointer).
      
       iFrame "Hcr3".
       unfold Pcallind.

       iSplitR "Hrbx Hrsp HPgasi HPCall3 Hrbp72 Hrip".
       2:{
         
         iFrame "Hrsp".
         iFrame "Hrip".
         iFrame "Hrbx".
         iFrame "Hrbp72".

         unfold wpd_jmp_je32.P_gasi_id.
         unfold  wpd_call_ind.P_gasi_id.
         unfold is_addrspace_extended_id_flags.
         iDestruct "HPgasi" as "[HMstable [Hflags Hrest]]".
         
         unfold P'callind.
         iFrame "Hflags".
         iFrame "Hrest".
         iFrame "HMstable".
         unfold return_3.
         unfold post_L2.
         iFrame "HPCall3".
       }
       
         
       unfold pre2.
       unfold Pf2.
       iDestruct "HMstablemapsto2" as "[HMstablemapsto2_2 [HMstablemapsto3_1  HMstablemapsto3_2]]".
       
       iSplitL " Hl4e Hventry  HMstablemapsto3_1 HMstablemapsto3_2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hpost  Hchildren2  ".
       2:{
         
       iFrame "Hr9".
       iFrame "H10".
       iFrame "Hone".
       iSplitL "Hrsi".
       {
         
       iFrame "Hrsi".
       }
       iSplitL "HMstablemapsto2_2".
       {
         iFrame "HMstablemapsto2_2".
       }

       iSplitL "Hl2echildren  Hvplm2e".
       {
         unfold children.
         iFrame "Hl2echildren".
         iSplitR.
         {
           iPureIntro.
           done.
         }
         
         iFrame "Hvplm2e".
       }
       

       
       iSplitL "Hmaddr'".
       {
        
         
         iFrame "Hmaddr'".
       }
       
       (*
 iSplitL "Hrbp3240".
       {
         iFrame "Hrbp3240".
       }
*)
       iSplitL "Hrbp328".
       {
         iFrame "Hrbp328".
       }
       iSplitL "Hrbp3216".
       {
         iFrame "Hrbp3216".
       }
       iSplitL "Hrbp3224".
       {
         iFrame "Hrbp3224".
       }
       iSplitL "Hrbp32'".
       {
         iFrame "Hrbp32'".
       }
       iSplitL "Hrbp8'".
       {
         iFrame "Hrbp8'".
       }
       iSplitL "Hrbp16'".
       {
         iFrame "Hrbp16'".
       }
       iSplitL  "Hrflags".
       {
         iFrame "Hrflags".
       }
       
       iSplitL  "Hflagsauth".
       {
         iFrame "Hflagsauth".
       }
       iSplitL "Hflags".
       {
         iFrame "Hflags".
       }
       iSplitL "Hrax".
       {
         iFrame "Hrax".
       }
       iSplitL  "Hr8".
       {
         iFrame "Hr8".
       }
       iSplitL  "Hrcx".
       {
         iFrame "Hrcx".
       }
       iSplitL "Hrdx".
       {
         iFrame "Hrdx".
       }
       iSplitL "Hrdi".
       {
         iFrame  "Hrdi".
       }
       iSplitL "Hrbp".
       {
         iFrame "Hrbp".
       }

                                                                                   
       iFrame "HPframe".
       }
       
       iSplitL "Hl4e".
       {
         iFrame "Hl4e".
       }
       
       
       iSplitL " Hventry Hchildren2".
       {
        
         iFrame "Hventry".
         unfold Φ'.
         
         unfold children_3_v.
         auto.

       }
       iSplitL "HMstablemapsto3_1 HMstablemapsto3_2".
       {
          iFrame "HMstablemapsto3_1".
          iFrame "HMstablemapsto3_2".
        }
        
       iSplitL "Hmaddr".
       {
         iFrame "Hmaddr".
       }
       iSplitL "Hmaddrfrombase".
       {
         
         iFrame "Hmaddrfrombase".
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
       iFrame "Hpost".

       
      }
      2:{
        done.
      }
      

         iIntros "%".
    iIntros "[Hcr3 Hpost]".
    
    unfold P'callindPost.
    (*[Hrbp72 HPgasi]*)
    iDestruct "Hpost" as "[Hpost [Hrbx [Hrip Hrsp  ]]]".
    unfold post_L4.
    unfold P_pte_get_next_table'_data.
    
    
    iDestruct "Hpost" as
      (l2eval flaglistmappost2 flaglistpost2 rcvpost2 rdvpost2 rdivpost2  rbp24vpost2  r9vpost2  rbp8vpost2 rbp16vpost2) "Hpost2".
    iDestruct "Hpost2" as (rbp32vpost2  rbp48vpost2 rbp56vpost2  rsivpost2 r8vpost2)  "Hpostcall2".
    unfold Pf2.
    
    iDestruct "Hpostcall2" as "[Hidmapsto [Hventry [ Hflagsauth [ Hflags [Hrflags [Hrbp [Hrbp8' [Hrbp16' [Hrax [Hrcx [Hrdx [Hrdi [Hrbp32' [HMstablemapsto1_1 [Hr9 [H10 [Hrbp72 [Hrbp328 [Hrbp3216 [Hrbp3224 [Hrsi [Hr8 [Hone  [Hmaddr' [HPgasi [HPframe Hchildren ]]]]]]]]]]]]]]]]]]]]]]]]]]".
    unfold frame_to_call.
    unfold Pf.
    iDestruct "HPframe" as "[HPf HPframe]".
    
    iDestruct "HPf" as " [Hl4e [Hl3e [HMstablemapsto2 [Hmaddr [Hmaddrfrombase [Hrbp8 [Hrbp16 [Hrbp24[ Hrbp32[ Hrbp40[ Hrbp48 [Hrbp56 Hpost]]]]]]]]]]]]".
    

        iApply (wpd_mov_vmem64_reg64_off  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P_frame with
               "[Hl3e Hl4e Hreturncurrent Hidmapsto Hventry Hflagsauth Hflags Hrflags  Hrbp8' Hrbp16' Hrcx Hrdx Hrdi Hrbp32' HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224 Hrsi  Hr8 Hone  Hrbp48 HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24  Hrbp40 Hrbp32 Hrbp56 Hpost Hchildren Hrbx  Hrsp Hrbp72 
 ]").
    3:{
      unfold wpd_mov_vmem64_reg64_off.P.
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrax".
      iFrame "Hrbp".
      
      iFrame "HPframe".
     
      
     iFrame "Hmaddr'".
      iFrame "HPgasi".
    }
    2:{
      done.
    }
    iIntros "%".
    iIntros "HPostrbpmov".
    iDestruct "HPostrbpmov" as "[Hcr3 HPostrbpmov]".
    unfold  wpd_mov_vmem64_reg64_off.P'.
    iDestruct "HPostrbpmov" as "[Hrip [Hrax [Hrbp [Hmaddr' [HPgasi  HPframe]]]]]".

    
    iApply (wpd_mov_reg64_vmem64_off_rx _ _ _ _ rbp _ _ _ (^~ (natToWord 32 64) ) rax _ _ _ _ cr3val P_frame _ _  with
             "[Hl3e Hl4e Hreturncurrent  Hidmapsto Hventry Hflagsauth Hflags Hrflags  Hrbp8' Hrbp16' Hrcx Hrdx Hrdi Hrbp32' HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224 Hrsi Hr8 Hone   HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp48 Hrbp40 Hrbp32 Hrbp56 Hpost  Hchildren Hrbx  Hrsp Hrbp72   ]").
    3:{
      unfold wpd_mov_reg64_vmem64_off.P.
      iFrame "Hrbp".
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrax".
      iFrame "Hmaddr'".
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
    iDestruct "HPostrbpmov" as "[Hrip [Hrax [Hrbp [Hmaddr'  [HPgasi HPframe]]]]]".

      
    iApply (wpd_mov_reg64_vmem64_off_rx _ _ _ _ rbp _ _ _ (^~ (natToWord 32 16) ) rsi _ _ _ _ cr3val P_frame _ _  with
             "[Hl3e Hl4e Hreturncurrent  Hidmapsto Hventry Hflagsauth Hflags Hrflags  Hrbp8' Hrbp16' Hrax Hrcx Hrdx Hrdi Hrbp32' HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224  Hr8 Hone  Hmaddr' HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8  Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hpost  Hchildren Hrbx  Hrsp Hrbp72   ]").
    3:{
      unfold wpd_mov_reg64_vmem64_off.P.
      iFrame "Hrbp".
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrsi".
      iFrame "Hrbp16".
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
    iDestruct "HPostrbpmov" as "[Hrip [Hrsi [Hrbp [Hrbp16 [HPgasi HPframe]]]]]".

     iApply (wpd_shr_reg64_imm8 _ _ _  (WordImpl.from_nat 8 12) _ _ _   _ P_frame  cr3val  with
            "[Hl3e Hl4e Hreturncurrent  Hidmapsto Hventry Hflagsauth Hflags  Hrbp Hrbp8' Hrbp16' Hrax Hrcx Hrdx Hrdi Hrbp32' HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224  Hr8 Hone  Hmaddr' HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hpost  Hchildren Hrbx  Hrsp Hrbp72 HPgasi
 ]").
     3:{
       unfold wpd_shr_reg64_imm8.P.
       iFrame "Hrflags".
       iFrame "Hcr3".
       iFrame "Hrip".
       iFrame "Hrsi".
       iFrame "HPframe".
   }
   2:{
     done.
   }
   iIntros "%".
   iIntros "[Hcr3 Hpost']".
   iDestruct "Hpost'" as (flagslistshr2) "[Hrip  [Hrflags [Hrsi HPframe]]]".

    iApply (wpd_and_reg64_imm32  _ _ _ _ _ _ _  _  cr3val  P_frame with
              "[ Hl4e Hl3e Hreturncurrent  Hidmapsto Hventry Hflagsauth Hflags  Hrbp Hrbp8' Hrbp16' Hrax Hrcx Hrdx Hrdi Hrbp32' HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224  Hr8 Hone  Hmaddr' HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hpost  Hchildren Hrbx Hrsp Hrbp72 HPgasi ]").
     3:{
       unfold wpd_and_reg64_imm32.P .
       
       iFrame "Hcr3".
       iFrame "Hrflags".
       iFrame "Hrsi".
       iFrame  "Hrip".
       iFrame "HPframe".
     }
     
     2:{
       done.
     }
     iIntros "%". 
     iIntros "[Hcr3 Hpost']".
     iDestruct "Hpost'" as (flaglistfieldrcx''2) "[Hrip [Hrflags  [Hrsi HPframe]]]".

     iApply (wpd_shl_reg64_imm8  _ _ _ _ _ _ _ _  P_frame  cr3val  with
              "[Hl4e Hl3e Hreturncurrent  Hidmapsto Hventry Hflagsauth Hflags  Hrbp Hrbp8' Hrbp16' Hrax Hrcx Hrdx Hrdi Hrbp32' HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224  Hr8 Hone  Hmaddr' HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hpost  Hchildren Hrbx  Hrsp Hrbp72 HPgasi ]").
   3:{
     unfold wpd_shl_reg64_imm8.P.
     iFrame "Hrflags".
     iFrame "Hcr3".
     iFrame "HPframe".
     iFrame "Hrip".
     iFrame "Hrsi".
     }
     2:{
       done.
     }
     iIntros "%".
     iIntros "[Hcr3 Hpost']".
     
     iDestruct "Hpost'" as (flaglistr8reset2'''') "[Hrip [Hrflags [Hrsi  HPframe]]]".
     
     iApply(wpd_add_reg64_reg64 _ _ _ _ _ _ _ _ _ _ P_frame with "[Hl4e Hl3e Hreturncurrent Hidmapsto Hventry Hflagsauth Hflags Hrbp Hrbp8' Hrbp16'  Hrcx Hrdx Hrdi Hrbp32' HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224 Hr8 Hone  Hmaddr' HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hpost Hchildren Hrbx Hrsp Hrbp72 HPgasi  ]").
   3:{
     unfold wpd_sub_reg64_reg64.P.
     
     iFrame "HPframe".
     iFrame "Hrsi".
     iFrame "Hrip".
     iFrame "Hrax".
     iFrame "Hrflags".
     iFrame "Hcr3".
   }
   2:{
     done.
   }
   iIntros "%".
   iIntros "[Hcr3 Hpostrdircxaddrdi]".
   iDestruct "Hpostrdircxaddrdi" as (flaglistaddrsirsi2) "[Hrip [Hrflags [Hrsi [Hrax HPframe]]]]".

   iDestruct "Hrax" as (wrax2 brax2)"[% Hrax]".

    iAssert( ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝ ∗
              ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝)%I as "%";first by auto.
     destruct H60 as (H4515&H4525).

    
            
     specialize (H4525 (table_root l2eval)
                      (wshiftll
                (wshiftll va
                   (WordImpl.concat (WordImpl.zero 56)
                      (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))
                 ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                (WordImpl.concat (WordImpl.zero 56)
                   (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)))
                      
                  wrax2 brax2).
     specialize (H4525 H59).

     rewrite H4525.



     



    
     iApply (wpd_add_reg64_imm32 _ _ _ rsp _   _ _  (natToWord 32 64)  cr3val   P_frame
              with "[  
   Hl4e Hl3e Hreturncurrent Hidmapsto Hventry Hflagsauth Hflags Hrbp Hrbp8' Hrbp16' Hrax Hrcx Hrdx Hrdi Hrbp32' HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224 Hr8 Hone  Hmaddr' HMstablemapsto2 Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hpost Hchildren Hrbx  Hrbp72 HPgasi    Hrsi  ]").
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
    iDestruct "HPostsub" as (flaglistpop2) "[Hrip [Hrflags [Hzerocheck HPframe ]]]".
    
    iDestruct "Hzerocheck" as (wpoprsp2  bpoprsp2) "[% Hrsp]".

    unfold VirtMemImpl.address_minus in H61.


    
    
    rename H61 into Hroverflowpoprsp.

    
    
       iAssert( ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝ ∗
              ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝)%I as "%";first by auto.

       destruct H61 as (H951&H952).


     
    
            
     specialize (H952
        (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64)))
                (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))  wpoprsp2 bpoprsp2).
     specialize (H952 Hroverflowpoprsp).

     
     iEval (rewrite H952) in "Hrsp".


     

     iApply (wpd_pop_reg64 _ _ _ _ _ _ _ _  _ _ _  _ P_frame  _ _ with
              "[
   Hl4e Hl3e Hreturncurrent Hidmapsto Hventry Hflagsauth Hflags  Hrbp8' Hrbp16' Hrax Hrcx Hrdx Hrdi Hrbp32' HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224 Hr8 Hone  Hmaddr' HMstablemapsto2 Hmaddr  Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hpost Hchildren Hrbx  Hrbp72    Hrflags Hrsi 
  ]").
              3:{
                unfold wpd_pop_reg64.P.
                iFrame "Hcr3".
                iFrame "Hrsp".
                iFrame "Hrip".
                iFrame "Hrbp".
                iFrame "HPgasi".
                iFrame "HPframe".
                assert ( WordImpl.wminus maddr w8_64 =  (maddr ^- w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64)) ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) as H64eq.
                {
                  intros.
                  rewrite cancellation64'. reflexivity.
                }

                unfold WordImpl.wminus in H64eq.
                
                iEval (rewrite H64eq) in "Hmaddrfrombase".
                iFrame "Hmaddrfrombase".
         }
         2:{
           done.
         }
         iIntros "%".
         iIntros "[Hcr3 Hpopped]".
         unfold P'.
         iDestruct  "Hpopped" as "[Hrip [Hrbp [Hrsp [Hmaddrfrombase [HPgasi HPframe]]]]]".
         
         iApply (wpd_ret _ _ _ _ PTrue  _ _  _ _ _ _ P_frame cr3val _ with
                  "[  
   Hl4e Hl3e  Hidmapsto Hventry Hflagsauth Hflags Hrbp Hrbp8' Hrbp16' Hrax Hrcx Hrdx Hrdi Hrbp32' HMstablemapsto1_1 Hr9 H10 Hrbp328 Hrbp3216 Hrbp3224 Hr8 Hone  Hmaddr' HMstablemapsto2  Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hrbp48 Hrbp56 Hpost Hchildren Hrbx  Hrbp72    Hrflags Hrsi    ]").
         3:{
           unfold wpd_ret.P.
           iFrame "HPgasi".
           iFrame "Hcr3".
           iFrame "HPframe".
           iFrame "Hrip".
           iFrame "Hrsp".
           unfold WordImpl.wminus.
           assert(maddr = (maddr ^- w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64)) ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 64) ^+ w8_64)) as Hmeq.
           {
             intros.
             rewrite cancellation64'.
             rewrite cancellation64'.
             reflexivity.
           }
           rewrite <- Hmeq.
           iFrame "Hmaddr".
           iFrame "Hreturncurrent".
         }
         2:{
          done.
         }
         iIntros "%".
         iIntros "[Hcr3 Hpost']".
         unfold wpd_ret.P'.
         iDestruct "Hpost'" as "[% [Hrip [Hrsp [Hmaddr [HPgasi HPframe]]]]]".

        iEval ( unfold pte_initialize_verbose.children_v) in "Hchildren".
        set Φ'' := λ (i:nat) v,
            (



        directtable_ptsto γa (natToWord 64 (wordToNat (table_root l2eval) + v * 8)) (4 - 1 - 1 - 1) 1 ∗
                   ⌜∀ va0 l2 l4eval0 l3eval0 l2eval0 ,
                      v =
                      wordToNat
                        (offset_of_vaddr_l2
                           (natToWord 64
                              (wordToNat (table_root l3eval0) +
                               wordToNat
                                 (offset_of_vaddr_l3
                                    (natToWord 64 (wordToNat (table_root l4eval0) + wordToNat (offset_of_vaddr_l4 (l2 ^+ offset_of_vaddr_l4 va0 ^+ natToWord 64 KERNBASE)) * 8) ^+ natToWord 64 KERNBASE)) * 8)
                            ^+ natToWord 64 KERNBASE))
                      ∧
                         (table_root l2eval0  ^+ wshiftll
                         (wshiftll va0 (WordImpl.concat (WordImpl.zero 56)
                                         (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^&
                            WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                         (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))) =
                        (natToWord 64
                           (wordToNat (table_root l2eval0) +
                              wordToNat
                                (offset_of_vaddr_l2
                                   (natToWord 64
                                      (wordToNat (table_root l3eval0) +
                                         wordToNat
                                           (offset_of_vaddr_l3
                                              (natToWord 64 (wordToNat (table_root l4eval0) +
                                                               wordToNat (offset_of_vaddr_l4 (l2 ^+ offset_of_vaddr_l4 va0 ^+ natToWord 64 KERNBASE)) * 8) ^+ natToWord 64 KERNBASE)) * 8)
                                      ^+ natToWord 64 KERNBASE)) * 8) ^+ offset)
               
              ⌝)%I.
                             

    
    
    specialize ( Hl2indexinv va).

    
    destruct (lookup_lt_is_Some childrenindexlist (wordToNat (offset_of_vaddr_l2 va))) eqn:Hl2index.
    unfold childrenindexlist in i.
    rename i into Hlookupl2.
    assert (is_Some (seq 0 511 !! wordToNat (offset_of_vaddr_l2 va)))as Hissomel1.
    {
      apply Hlookupl2.
      done.
    }

    
    unfold offset_of_vaddr_l2 in Hissomel1.
    destruct Hissomel1 as [x1 Hissomel1].

    iDestruct "Hchildren" as "[_ Hchildren]".
    unfold  pte_initialize_verbose.children_v_bottom.

    iAssert (⌜ 2 = 2⌝)%I as "H22".
    {
      iPureIntro.
      done.
    }
    
    iSpecialize ("Hchildren" with "H22").
    iSpecialize ("Hchildren" with "H22").
    
    iDestruct (big_sepL_delete  Φ'' childrenindexlist (wordToNat (offset_of_vaddr_l2 va)) x1 with "Hchildren") as "[Hl1exists Hchildren]".
    {
      unfold childrenindexlist.
      unfold is_Some in Hissomel1.

      eauto.
    }
    iEval (unfold Φ) in "Hl1exists".

    iDestruct "Hl1exists" as "Hl1exists".

    unfold wpd_mov_reg64_vmem64_off.P_gasi_id.
    iDestruct "Hl1exists" as "[Hl1exists %]".
    rename H64 into Hl1exists.
             
     iDestruct "HPgasi" as "[HMstableauth Hiaspace]".

     iDestruct (Msmap_lookup_non_drop with "HMstableauth") as "HH".
     unfold Mstable_ptsto_v.

     iSpecialize ("HH" with  "HMstablemapsto1_1").
     iDestruct "HH" as "[% [HMstableauth HMstablemapstocall1_1]]".
     set l1entrypointer := (natToWord 64 (wordToNat (table_root l2eval) + x1 * 8)).

     iDestruct (unfold_access_shrink cr3val γ γa  m lsmap
                                     (delete l2entrypointer
                                        (delete l2entrypointer
                                           (delete l3entrypointer (delete l3entrypointer (delete (l4 ^+ offset_of_vaddr_l4 va) (delete l4entrypointer paddrs))))))
                  l1entrypointer 1 ) as  "HPGasishrunk".

         unfold P_gasi_id_changed.
         Unshelve.
         2:{
           done.
         }
         2:{
           done.
         }
         
         
    iAssert (⌜m !! cr3val = Some γa⌝)%I as "Haspacelookup1".
    {
      iPureIntro.
      done.
    }
    
    iSpecialize ("HPGasishrunk" with "Haspacelookup").
    
      

    
    unfold is_addrspace_extended_id.
    iDestruct "Hiaspace" as "[Hiaspace HL4L1s]".
    unfold addr_space_pickup_id_changed.
    iDestruct "Hiaspace" as (γa1) "[% [Hvpointsto [Hdauth Hrest]]]".
    assert(γa1 = γa).
    {
      rewrite H64 in H65.
      inversion H65.

      done.
    }
    rename H66 into Hgammaeq1.
    rewrite Hgammaeq1.

    iDestruct (dmap_lookup_non_drop_v γa
              (delete l2entrypointer
                  (delete l2entrypointer
                     (delete l3entrypointer (delete l3entrypointer (delete (l4 ^+ offset_of_vaddr_l4 va) (delete l4entrypointer paddrs))))))
                 l1entrypointer (4-1-1-1)  with "Hdauth") as "Hidenlookup".
    
    iSpecialize ("Hidenlookup" with "Hl1exists").
    iDestruct "Hidenlookup" as "[#Hl1in [Hdauth Hl1exists]]".


    iSpecialize ("HPGasishrunk" with "Hl1exists").
    
      
    
    iDestruct "Hrest" as "[Hrange1' [ Hoverflow1'  Hpaddrs1' ]]".
    unfold directtablemap_auth_v.
    iDestruct "Hoverflow" as "#Hoverflow".
    iDestruct "Hrange" as "#Hrange".
    
    iSpecialize ("HPGasishrunk" with "[HMstableauth Hoverflow  HL4L1s Hdauth  Hpaddrs1' Hoverflow Hrange  Hvpointsto]").
    {
      
      iSplitL "HMstableauth".
      {
        iFrame "HMstableauth".
      }
      intros.
      iSplitR "HL4L1s" .
      2:{
        iFrame "HL4L1s".
      }
      
      iExists γa.
      iSplitR.
      {
        done.
      }

      iFrame "Hvpointsto".
      iFrame "Hdauth".
      rewrite <-Hgammaeq.
      
      iFrame "Hrange".
      iFrame "Hoverflow".
      iFrame "Hpaddrs1'".
      
    }
    iMod "HPGasishrunk".
    iDestruct "HPGasishrunk" as "[HPGasishrunk Hvl1epointsto]".
    
    iDestruct "HPGasishrunk" as "[HPgasishrunk [HL4L1s Hfrags]]".
    
    iDestruct "Hvl1epointsto" as (qss1 qpp1 mvalid1) "[Hl1esmapsto [Hl1epaddmapsto [_ [_ [ % [Hqinvalid1 %]]]]]]".
    
    iAssert ((pte_pointsto_qm_qs_qp γ (l1entrypointer ^+ offset) l1entrypointer mvalid1 qpp1 qss1 qm) cr3val)%I with "[Hl1epaddmapsto Hl1esmapsto HMstablemapstocall1_1]" as "Hvplm1e".
    {

      unfold pte_pointsto_qm_qs_qp.
      iExists γa.
      iSplitL "HMstablemapstocall1_1".
      {
        
        iFrame "HMstablemapstocall1_1".
      }
      iSplitL "Hl1esmapsto".
      {
        iFrame "Hl1esmapsto".
      }
      iFrame "Hl1epaddmapsto".
    }
    
    iAssert(P_gasi_id_changed γ m lsmap  (delete l1entrypointer
                                            (delete l2entrypointer
                                               (delete l2entrypointer
                                                  (delete l3entrypointer (delete l3entrypointer (delete (l4 ^+ offset_of_vaddr_l4 va) (delete l4entrypointer paddrs))))))) cr3val)%I with "[HL4L1s HPgasishrunk Hfrags]" as "HPgasi".
    {
      unfold P_gasi_id_changed.

      iFrame "HPgasishrunk".
      unfold is_addrspace_extended_id.
      iSplitL "HL4L1s".
      {

        iDestruct "HL4L1s" as (γa2') "HL4L1s".
        unfold addr_space_pickup_id_changed.
        iExists γa2'.
        iFrame "HL4L1s".
      }
      iFrame "Hfrags".
      
    }
    
    specialize (Hl1exists va l4 l4eval l3eval l2eval).
    destruct Hl1exists as [Hl1exists_offset Hl1rax].
    destruct Hl2exists as [Hl2exists_0 Hl2exists_1].
    destruct Hl3exists as [Hl3exists_0 Hl3exists_1 ].

    
    unfold l1entrypointer.

    subst x1.
                        
    unfold offset.
    unfold l1entrypointer.
    subst l2entrypointer.
    subst l3entrypointer.

    iEval (rewrite   Hl1rax) in "Hrax".
   
    unfold  table_root. 
    iApply "Hpost".
    {
      done.
    }
    {
      done.
    }
    iFrame "Hcr3".
    unfold P'_walkpgdir.
    iExists (natToWord 64
                    (wordToNat
                       (wshiftll (wshiftll l2eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                          (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) +
                     wordToNat
                       (offset_of_vaddr_l2
                          (natToWord 64
                             (wordToNat
                                (wshiftll (wshiftll l3eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                                   (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) +
                              wordToNat
                                (offset_of_vaddr_l3
                                   (natToWord 64
                                      (wordToNat
                                         (wshiftll (wshiftll l4eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                                            (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) +
                                         wordToNat (offset_of_vaddr_l4 (l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE)) * 8) ^+ natToWord 64 KERNBASE)) * 8) ^+ natToWord 64 KERNBASE)) * 8) ^+ offset).
    iExists (natToWord 64
                   (wordToNat
                      (wshiftll (wshiftll l2eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                         (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) +
                    wordToNat
                      (offset_of_vaddr_l2
                         (natToWord 64
                            (wordToNat
                               (wshiftll (wshiftll l3eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                                  (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) +
                             wordToNat
                               (offset_of_vaddr_l3
                                  (natToWord 64
                                     (wordToNat
                                        (wshiftll (wshiftll l4eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                                           (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) +
                                        wordToNat (offset_of_vaddr_l4 (l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE)) * 8) ^+ natToWord 64 KERNBASE)) * 8) ^+ natToWord 64 KERNBASE)) * 8)) .
    iExists l4eval , l3eval , l2eval.
    
    iExists flaglistpop2.
    iExists  flaglistmappost2.

    iExists qpp1 , mvalid1 ,qss1.
    iExists l4entrypointer.

        unfold offset_of_vaddr_l4.
    unfold offset_of_vaddr_l3.
    unfold offset_of_vaddr_l2.

    
    assert (2=2) ; first by done.
    assert (3=3) ;first by done.
    assert (4=4) ; first by done.

    specialize (Hl3exists_0 H70).

    specialize (Hl2exists_1 H69).

   
    

    
    unfold offset_of_vaddr_l4.
    unfold offset_of_vaddr_l3.
    unfold offset_of_vaddr_l2.

    
    iExists x ,x3, rbp48vpost2, rbp56vpost2, rcvpost2, rdvpost2, rdivpost2.
      iExists  r9vpost2 ,rbp16vpost2, rbp32vpost2, rbp8vpost2, r8vpost2 ,rbp24vpost2.


    iDestruct "Hl4e" as "[Hl4ed Hl4e]".
    iDestruct "Hl3e" as "[Hl3ed Hl3e]".
        
      

      iFrame "Hflagsauth".
      iFrame "Hrflags".
      iFrame "Hflags".
      iFrame "Hrax".
    
     
      iFrame "Hrcx".
      iFrame "Hrdx".
      iFrame "Hrdi".
     (* iFrame "Hrbx".*)
      iFrame "Hrsi".
      iFrame "Hrbp".
      iFrame "Hr8".
      iFrame "Hr9".
      iFrame "H10".
      iFrame "Hone".

    
        iFrame "Hrbp328".
        iFrame "Hrbp3216".
        iFrame "Hrbp3224".
        iFrame "Hrbp32'".
        
        iFrame "Hrbp8'".
      
      iFrame "Hrbp16'".
    
        iFrame "Hmaddrfrombase".
       
       iFrame "Hrbp8".
        iFrame "Hrbp16".
        iFrame "Hrbp24".
        iFrame "Hrbp32".
        iFrame "Hrbp40".
        iFrame "Hrbp48".
        iFrame "Hrbp56".
        iFrame "Hmaddr'".



        (*iFrame "Hrbx".
        iFrame "Hrbp72".
        iFrame "Hrip".
        iFrame "Hrsp".*)

        
  
  iSplitL "HPframe".
  {
    iFrame "HPframe".
  }
  

                                     
      iFrame "HPgasi".
      
      iFrame "Hvplm1e".
      iFrame "Hqinvalid1".

      iSplitL "Hl4e".
      {
        iDestruct "Hl4e" as "[Hl4e Hl4echild]".
        iFrame "Hl4e".
      }
      iFrame "Hl3ed".
      
      iFrame "Hventry".
      iSplitL.
      {
        
        iPureIntro.
        done.
      }
      iPureIntro.
      split.
      {
        split.
      }
      split.
      {
        done.
      }
      
      done.
      Unshelve.
      done.
       
       
     Qed.
     
End pte_walk.
