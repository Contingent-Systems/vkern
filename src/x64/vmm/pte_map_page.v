(*
---------------------------------------------------------------------------------
| Title: pte_map_page.v                                                          |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |                                                                       
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| C-Signature: void vaspace_mapapage(pte_t *pml4,void *va,uintptr_t fpaddr)      |
| Desc: This file proves the .s dump of the function adding a new page (fpaddr)  |
|        backing virtual address (va) via linking it to its L1 entry in-case of  |
|        non-existence                                                           |
|                                                                                |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
| pte_map_page.v implements Figure 14                                            |
|                                                                                |
-------------------------------------------------------------------------------
 *)

(*
00000000000003f0 <vaspace_mapapage>:

void vaspace_mapapage(
    pte_t *pml4,
    void *va,
    uintptr_t fpaddr
) {
     3f0:	55                   	push   %rbp
     3f1:	48 89 e5             	mov    %rsp,%rbp
     3f4:	48 83 ec 30          	sub    $0x30,%rsp
     3f8:	48 89 7d f8          	mov    %rdi,-0x8(%rbp)
     3fc:	48 89 75 f0          	mov    %rsi,-0x10(%rbp)
     400:	48 89 55 e8          	mov    %rdx,-0x18(%rbp)
    char *a;
    pte_t *pte;

    a = (char * ) PGROUNDUP((uintptr_t)va);
     404:	48 8b 55 f0          	mov    -0x10(%rbp),%rdx
     408:	48 81 c2 00 10 00 00 	add    $0x1000,%rdx
     40f:	48 83 ea 01          	sub    $0x1,%rdx
     413:	48 81 e2 00 f0 ff ff 	and    $0xfffffffffffff000,%rdx
     41a:	48 89 55 e0          	mov    %rdx,-0x20(%rbp)

if (!pte->present){
     298:	48 8b 4d d0          	mov    -0x30(%rbp),%rcx
     29c:	48 8b 09             	mov    (%rcx),%rcx
     29f:	48 83 e1 01          	and    $0x1,%rcx
     2a3:	41 88 c8             	mov    %cl,%r8b
     2a6:	41 80 f8 00          	cmp    $0x0,%r8b
     2aa:	0f 85 30 01 00 00    	jne    3e0 <vaspace_mappage+0x190>

    pte = walkpgdir_succ(pml4, a);
     41e:	48 8b 7d f8          	mov    -0x8(%rbp),%rdi
     422:	48 8b 75 e0          	mov    -0x20(%rbp),%rsi
     426:	b0 00                	mov    $0x0,%al
     428:	e8 00 00 00 00       	callq  42d <vaspace_mapapage+0x3d>	429: R_X86_64_PLT32	walkpgdir_succ-0x4
     42d:	48 63 d0             	movslq %eax,%rdx
     430:	48 89 55 d8          	mov    %rdx,-0x28(%rbp)
    pte->pfn          = PTE_ADDR_TO_PFN(pa);
     434:	48 8b 55 e8          	mov    -0x18(%rbp),%rdx
     438:	48 c1 ea 0c          	shr    $0xc,%rdx
     43c:	48 8b 75 d8          	mov    -0x28(%rbp),%rsi
     440:	48 8b 3e             	mov    (%rsi),%rdi
     443:	48 b9 ff ff ff ff ff 00 00 00 	movabs $0xffffffffff,%rcx
     44d:	48 21 ca             	and    %rcx,%rdx
     450:	48 c1 e2 0c          	shl    $0xc,%rdx
     454:	48 b9 ff 0f 00 00 00 00 f0 ff 	movabs $0xfff0000000000fff,%rcx
     45e:	48 21 cf             	and    %rcx,%rdi
     461:	48 09 d7             	or     %rdx,%rdi
     464:	48 89 3e             	mov    %rdi,(%rsi)
 
    return;
     467:	48 83 c4 30          	add    $0x30,%rsp
     46b:	5d                   	pop    %rbp
     46c:	c3                   	retq   
     46d:	0f 1f 00             	nopl   (%rax)

00000000000004a0 <kvm_init>:

success:
    return error;
}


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
pte_get_next_table_verbose   pte_walk_verbose.

From AMD64 Require Import   Word Instructions .


Require Import List.
Require Import AMD64.PhysMem.


  Section pte_map_page.
    Context `{!heapG Σ} `{!addrspaceG Σ} `{!MaddrspaceG Σ}  `{!gen_memG (word 64) (nat) (word 8) Σ}  `{!gen_flagGS flags nat Σ} `{!directmappingG  Σ}.
    Check L_entry_present_off.

    (** *Labels for Jumps *)
    Parameter L_map_page:word 32.
    Parameter L_walk_page_table : word 64.

    (** *Current Jump Address *)
    Definition current_jmp iv := (WordImpl.wplus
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
                                                     (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 11))
                                      (WordImpl.from_nat 64 11) ^+ WordImpl.from_nat 64 2)
                                   WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1) (WordImpl.from_nat 64 7))
                             (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 3)) (WordImpl.from_nat 64 3)) (WordImpl.from_nat 64 3)).
                    
       
    Definition call_iv iv :=
       (WordImpl.wplus
       (WordImpl.wplus
          (WordImpl.wplus
             (WordImpl.wplus
                (WordImpl.wplus
                   (WordImpl.wplus
                      (WordImpl.wplus (WordImpl.wplus iv (WordImpl.from_nat 64 3))
                         WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1) (WordImpl.from_nat 64 7))
                   (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 11)) (WordImpl.from_nat 64 11)).

    (** *Code Block after Walk call *)
    Definition return_walk es  :=
      
     (ISeq  (ISingleton (mov (mov_reg64_reg64 rdx rax))) 
     (ISeq  (ISingleton (mov (mov_mem64_reg64 (addressing_offset (^~ (natToWord 32 40)) rbp) rdx)))
     (ISeq  (ISingleton (mov (mov_reg64_mem64 rdx (addressing_offset (^~ (natToWord 32 40)) rbp))))
     (ISeq  (ISingleton (mov (mov_reg64_mem64 rcx (addressing_base rdx))))
     (ISeq  (ISingleton (and (arith_reg64_reg64 rcx r11)))
     (ISeq  (ISingleton (cmp (arith_reg64_reg64 rcx r11))) 
     (ISeq  (ISingleton (je (jccrel32 L_map_page)))
     (ISeq (ISingleton (mov (mov_reg64_mem64 rdx  (addressing_offset (^~ (natToWord 32 24)) rbp))))
         
     (ISeq   (ISingleton  (shr (shift_reg64_imm8 rdx (WordImpl.from_nat 8 12))))
     (ISeq   (ISingleton  (mov (mov_reg64_mem64 rsi (addressing_offset (^~ (natToWord 32 40)) rbp) )))
     (ISeq   (ISingleton  (mov (mov_reg64_mem64 rdi (addressing_base rsi))))
    
     (ISeq   (ISingleton  (Instructions.and (arith_reg64_imm32  rdx (natToWord 32 1099511627775))))     
     (ISeq   (ISingleton  (shl (shift_reg64_imm8 rdx (WordImpl.from_nat 8 12))))
     (ISeq   (ISingleton  (Instructions.and (arith_reg64_imm32   rdi conste)))
     (ISeq   (ISingleton  (Instructions.or (arith_reg64_reg64   rdi rdx)))     
     (ISeq   (ISingleton  (mov (mov_mem64_reg64 (addressing_base rsi) rdi)))
  
     (ISeq   (ISingleton  (add (arith_reg64_imm32 rsp (WordImpl.from_nat 32 48))))
     (ISeq   (ISingleton  (pop (pop_reg64 rbp )))
     (ISeq   (ISingleton  ret) es )))))))))))))))))))%E.

    (** *Cleaning-up the stack *)
    Definition return_just es  :=
     (ISeq   (ISingleton (add (arith_reg64_imm32 rsp (WordImpl.from_nat 32 48))))
     (ISeq   (ISingleton (pop (pop_reg64 rbp )))
     (ISeq   (ISingleton ret) es )))%E.

    (** *Code Block for the Body of the Pte Exists Check *)
    Definition pte_exists es := 
     (ISeq (ISingleton (mov (mov_reg64_mem64 rdx  (addressing_offset (^~ (natToWord 32 24)) rbp))))
     (ISeq   (ISingleton  (shr (shift_reg64_imm8 rdx (WordImpl.from_nat 8 12))))
     (ISeq   (ISingleton  (mov (mov_reg64_mem64 rsi (addressing_offset (^~ (natToWord 32 40)) rbp) )))
     (ISeq   (ISingleton  (mov (mov_reg64_mem64 rdi (addressing_base rsi))))
    
     (ISeq   (ISingleton  (Instructions.and (arith_reg64_imm32  rdx (natToWord 32 1099511627775))))     
     (ISeq   (ISingleton  (shl (shift_reg64_imm8 rdx (WordImpl.from_nat 8 12))))
     (ISeq   (ISingleton  (Instructions.and (arith_reg64_imm32   rdi conste)))
     (ISeq   (ISingleton  (Instructions.or (arith_reg64_reg64   rdi rdx)))     
     (ISeq   (ISingleton  (mov (mov_mem64_reg64 (addressing_base rsi) rdi)))
     (ISeq   (ISingleton  (add (arith_reg64_imm32 rsp (WordImpl.from_nat 32 48))))
     (ISeq   (ISingleton  (pop (pop_reg64 rbp )))
     (ISeq   (ISingleton  ret) es ))))))))))))%E .                                                                                                                                                                                  

    (** *TODO: Already exists in pte_defs -- should be removed *)
    Definition children_2 γa va l2eval : vProp Σ :=
      λ cr3val, ([∗ list] k↦y ∈ seq 0 511,
                  if decide (k = wordToNat (offset_of_vaddr_l2 va)) then emp else ∃ qc : Qp, directtable_ptsto γa (natToWord 64 (wordToNat (table_root l2eval) + y * 8)) (4 - 1 - 1 - 1) qc)%I.
    Definition children_3 γa va l3eval : vProp Σ :=  λ cr3val ,
    (    [∗ list] k↦y ∈ seq 0 511, if decide (k = wordToNat (offset_of_vaddr_l3 va)) then emp else ∃ qc : Qp, directtable_ptsto γa (natToWord 64 (wordToNat (table_root l3eval) + y * 8)) (3 - 1) qc)%I.
    Definition children γa level mvalid : vProp Σ  :=λ cr3val, (⌜(wordToN (mvalid ^& wone 64) + wordToN (^~ (wone 64)))%N = 0%N ∧ level > 1⌝ -∗
                   [∗ list] i ∈ seq 0 511, ∃ q0 : Qp,
                                             directtable_ptsto γa (natToWord 64 (wordToNat (table_root mvalid) + i * 8))
                                               (level - 1) q0)%I.
    Definition dmapsto γa paddr  level qc: vProp Σ :=  λ cr3val,    ( directtable_ptsto γa paddr level qc)%I.                                                                               
    Definition children_4 γa va l4eval: vProp Σ := λ cr3val,
        ([∗ list] k↦y ∈ seq 0 511,
        if decide (k = wordToNat (offset_of_vaddr_l4 va)) then
          emp
        else
          (∃ qc : Qp, directtable_ptsto γa (natToWord 64 (wordToNat (table_root l4eval) + y * 8)) (4 - 1) qc))%I.
   Definition index va := wshiftll (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 39 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                    (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)).

   Definition pointer l4 va :=  (l4 ^+  (index va)).
   (** ******* *)

   (** *PreCondition of Mapping a Page *)
   Definition P_walkpgdir s E es γ γa   maddr   m flagsmap lsmap paddrs flagslist  iv rav r8v r9v  rbv va  l4 (l4exists:nat) rcv fpaddr
      rbpv rbpv8 rbpv16 rbpv24 rbpv32   rbpv40
      base' frombase'    rbpv8' rbpv16' rbpv24' rbpv32'  rbpv40' rbpv48' rbpv56'   rbpv64' rbpv72' rbpv80' rbpv88' rbpv96' rbpv104' rbpv112' rbpv120' rbpv128'
                                                                          base frombase  qs qm  qp q P_frame: vProp Σ :=

      (** *Code Pointers for the Blocks of Control-Flow *)
      ((∀ P_frame ,
            PHoldsAtTarget γ
              (return_walk es) s E
             (pte_walk_verbose.P'_walkpgdir γ (*γa*) m lsmap paddrs (*base*) (WordImpl.wminus maddr w8_64) l4 (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) va qs qm (*qp*) q P_frame)
              L_walk_page_table 
              ( call_iv iv)qm qp  rbx m lsmap paddrs (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48)))
       ) ∗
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
          
        (** *We hold the token for the L4 page-table mapping *)
        (directtable_ptsto_v γa (l4 ^+  (offset_of_vaddr_l4 va))  4 qp) ∗       
                                                                        

        (** *Byte Sequences for the Instructions*)
        (** *Seq-1 return from the current func *)
        (∃ (es0 : iexpr) (bytes : gmap nat (word 8)) (v0 : word 8), ⌜bytes !! 0 = Some v0⌝ ∗ PBytesAt γ base bytes ∗ PInstr (map_to_list bytes).*2 es0)  ∗ 
        (** *Seq-2 for the jmp *)
        
        (∃ (es0 : iexpr) (bytes : gmap nat (word 8)) (v0 : word 8), ⌜bytes !! 0 = Some v0⌝ ∗ PBytesAt γ base bytes ∗ PInstr (map_to_list bytes).*2 es0 ∗ 
            virtual_pointsto.PBytesAt γ (WordImpl.wplus (current_jmp iv) (sign_extend_to L_map_page 64 le_32_64 le_1_32)) bytes ∗ PInstr (map_to_list bytes).*2 es0) ∗
        (** *Seq-3 final return *)
        ( ∃ (es0 : iexpr) (bytes : gmap nat (word 8)) (v0 : word 8), ⌜bytes !! 0 = Some v0⌝ ∗ PBytesAt γ base bytes ∗ PInstr (map_to_list bytes).*2 es0) ∗
        
         (** *Seq-4 final return path  *)
        ( ∃ (bytes : gmap nat (word 8)) (v0 : word 8), ⌜bytes !! 0 = Some v0⌝ ∗ PBytesAt γ base bytes ∗ PInstr (map_to_list bytes).*2 (return_just es) ∗
         virtual_pointsto.PBytesAt γ (WordImpl.wplus (current_jmp iv) (sign_extend_to L_map_page 64 le_32_64 le_1_32)) bytes) ∗
                                                                                                                          
        (** *A pair of address space lookup tokens: one for - Level1 Call    *)                                                                                                                      
        (Mstable_ptsto_v γ  γa qm ∗
           Mstable_ptsto_v γ  γa qm) ∗

        (** *Address space lookup tokens - Level2 Call  *)                                                                                                                      
        (Mstable_ptsto_v γ  γa qm ∗
           Mstable_ptsto_v γ  γa qm) ∗

       (** *Address space lookup tokens - Level3 Call  *)                                                                                            
        (Mstable_ptsto_v γ  γa qm ∗
           Mstable_ptsto_v γ  γa qm) ∗

       (** *flags *)
      (fl rflags)  ↦ᵣ (flg flagslist) ∗
      gen_flag_interp_v  flagsmap ∗
      Pflags_random  (DfracOwn 1) ∗

      (** *register set *)
      (ir rip) ↦ᵣ (num iv) ∗
      (ir rax) ↦ᵣ (num rav) ∗
      (ir r8) ↦ᵣ (num r8v) ∗
      (ir r9) ↦ᵣ (num r9v) ∗
      (ir r10) ↦ᵣ (num (wzero 64)) ∗
      (ir r11) ↦ᵣ (num (wone 64)) ∗
      (ir rbx) ↦ᵣ (num rbv) ∗ 
      (ir rcx)  ↦ᵣ (num rcv) ∗
      (ir rdx)  ↦ᵣ (num fpaddr) ∗
      
      (ir rdi)  ↦ᵣ (num l4) ∗
      (ir rsi)  ↦ᵣ (num va) ∗
      
      (ir rbp) ↦ᵣ (num rbpv) ∗
      (ir rsp) ↦ᵣ (num maddr) ∗

      (** *current stack *)
      virtual_pointsto  γ maddr base qm qp  ∗
      virtual_pointsto  γ (wminus maddr  w8_64) frombase qm qp  ∗
      
      virtual_pointsto γ ((WordImpl.wminus maddr w8_64) ^+ ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 8) ) ) rbpv8 qm qp  ∗
      virtual_pointsto γ ((WordImpl.wminus maddr w8_64) ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 16) ) ) rbpv16 qm qp  ∗
      virtual_pointsto γ ((WordImpl.wminus maddr w8_64) ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 24) ) ) rbpv24 qm qp  ∗ 
      virtual_pointsto γ ((WordImpl.wminus maddr w8_64) ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32) ) ) rbpv32 qm qp  ∗
      
      virtual_pointsto γ ((WordImpl.wminus maddr w8_64) ^+  ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 40) ) ) rbpv40 qm qp  ∗



      virtual_pointsto  γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) base' qm qp  ∗
      virtual_pointsto  γ (wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48)))  w8_64) frombase' qm qp  ∗
      
      virtual_pointsto γ ((WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48)))  w8_64) ^+
                            ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 8) ) ) rbpv8' qm qp  ∗
      virtual_pointsto γ ((WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64) ^+
                           ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16) ) ) rbpv16' qm qp  ∗
      virtual_pointsto γ ((WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64) ^+
                           ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 24) ) ) rbpv24' qm qp  ∗ 
      virtual_pointsto γ ((WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64) ^+
                            ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32) ) ) rbpv32' qm qp  ∗
      
      virtual_pointsto γ ((WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64) ^+
                           ^~ ( WordImpl.concat (WordImpl.zero 32) (natToWord 32 40) ) ) rbpv40' qm qp  ∗
      virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
                           ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 48) )) rbpv48' qm qp ∗
      virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
                            ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 56) )) rbpv56' qm qp ∗
      
      virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
                            ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 64) )) rbpv64' qm qp ∗

     
      virtual_pointsto γ ((WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64) ^+
                            ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 72) ) ) rbpv72' qm qp  ∗
      virtual_pointsto γ ((WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64) ^+
                            ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 80) ) ) rbpv80' qm qp  ∗
      virtual_pointsto γ ((WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64) ^+
                           ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 88) ) ) rbpv88' qm qp  ∗ 
      virtual_pointsto γ ((WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64) ^+
                            ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 96) ) ) rbpv96' qm qp  ∗    
      virtual_pointsto γ ((WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64) ^+
                            ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 104) ) ) rbpv104' qm qp  ∗
      virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
                            ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 112) )) rbpv112' qm qp ∗
      virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
                            ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 120) )) rbpv120' qm qp ∗
      virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
                            ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 128) )) rbpv128' qm qp ∗
      (** *Invariant *)
      Pgasi_with_entry_indices γ   m  lsmap paddrs  ∗
      (** *Frame *)
      P_frame  )%I.

    Definition childrenindexlist := seq 0 511.

    (*** Paper Reference: Figure 14 Line 37*)
    (*** The first disjunct in the post condition*)
    Definition P'_walkpgfir_none γ m lsmap paddrs base rbpv l4 maddr va rdv  qm  qp  P_frame :=
      (∃ pteaddr l4eval l3eval l2eval
           mvalid1 qpp1 qss1 l4entrypointer'
           x x3 rbp48vpost2 rbp56vpost2   rdivpost2 r9vpost2
           rbp16vpost2 rbp32vpost2 rbpv32 rbp8vpost2 r8vpost2
           rbp24vpost2 rbpv40 flagsmap'   flagslistpost,

      (ir rbx ↦ᵣ num L_walk_page_table) ∗
      (ir r11 ↦ᵣ num (wone 64)) ∗
      (ir rcx ↦ᵣ num (mvalid1 ^& wone 64)) ∗
      (** *TODO: remove the following, NIL CASE -- it is already specialized for the disjunc. in the post condition *)
      ⌜qpp1 = 1%Qp ↔ (∃ p : positive, (wordToN (mvalid1 ^& wone 64) + wordToN (^~ (wone 64)))%N = N.pos p)⌝ ∗

      virtual_pointsto γ
            (WordImpl.wminus
               (WordImpl.wminus
                  (WordImpl.wminus
                     (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
                     ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
                  ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32))) w8_64 ^+
               ^~ (WordImpl.concat (WordImpl.zero 32)  (WordImpl.from_nat 32 8))) rbp48vpost2 qm 1 ∗

     virtual_pointsto γ
            (WordImpl.wminus
               (WordImpl.wminus
                  (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
                     ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
                  ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32))) w8_64 ^+
              ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16))) rbp56vpost2 qm 1 ∗
     (ir rax ↦ᵣ num pteaddr) ∗
     (ir rdx ↦ᵣ num pteaddr) ∗
     (ir rdi ↦ᵣ num rdivpost2) ∗
     virtual_pointsto γ
     (WordImpl.wminus (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
                         ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64)))
               w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32))) rbp32vpost2 qm 1 ∗
   (ir r9 ↦ᵣ num r9vpost2) ∗
   (ir r10 ↦ᵣ num (wzero 64)) ∗

   virtual_pointsto γ
   (WordImpl.wminus (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
                       ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64)))
               w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 8))) rbp8vpost2 qm 1 ∗


   virtual_pointsto γ
   (WordImpl.wminus (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
                       ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64)))
               w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16))) rbp16vpost2 qm 1 ∗

   virtual_pointsto γ
   (WordImpl.wminus (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
                       ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64)))
               w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 24))) rbp24vpost2 qm 1 ∗
   (ir r8 ↦ᵣ num r8vpost2) ∗

   virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
                        ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 64)))
   (wshiftll (wshiftll l2eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2)
                                                                     WO~1~1~1~1~1~1)) ^& constf)
      (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) qm 1 ∗
   
   virtual_pointsto γ
   (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
      ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))
              ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 64)) (WordImpl.wminus maddr w8_64) qm 1 ∗
   virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
                         ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 8)))  l4 qm 1 ∗

   virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
                                  ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16)))  va qm 1 ∗
   virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
                         ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 24)))
             (l4
              ^+ wshiftll
              (wshiftll va (WordImpl.concat (WordImpl.zero 56)
                              (WordImpl.from_nat 8 39 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^&
                 WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                   (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))) qm 1 ∗

   virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+
                                          ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
                         ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32)))
     (wshiftll (wshiftll l4eval (WordImpl.concat (WordImpl.zero 56)
                                 (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
        (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE)
     qm 1 ∗

  virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
                           ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 40)))
    (wshiftll (wshiftll l4eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat
                                                                    (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
               (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE
             ^+ wshiftll
             (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 30 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^&
                WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                  (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))) qm 1 ∗

  virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
                          ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 56)))
    (wshiftll (wshiftll l3eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^&
                                                                    WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE
              ^+ wshiftll
              (wshiftll va (WordImpl.concat
                              (WordImpl.zero 56) (WordImpl.from_nat 8 15 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^&
                 WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                   (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))) qm 1 ∗
  (ir rsi ↦ᵣ num (wshiftll
                     (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))
                        ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                    (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)))) ∗

  virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
                        ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 48)))
   (wshiftll (wshiftll l3eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2)
                                                                    WO~1~1~1~1~1~1)) ^& constf)
      (WordImpl.concat (WordImpl.zero 56)
         (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) qm 1 ∗
   
  virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 8))) l4 qm qp ∗
  virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16))) va qm qp ∗
  virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 24))) rdv qm qp ∗
  virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32))) rbpv32 qm qp ∗
  virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~(WordImpl.concat (WordImpl.zero 32)
                        ( WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~0~1~0~0~0))) rbpv40 qm qp ∗

  (*** Paper Reference: Figure 14 Line 37 *)
  (*** qpp1 is not 1 *)
  (*** entry exists -- no allocation occures case *)
  pte_pointsto_qm_qs_qp γ pteaddr
             (natToWord 64
                (wordToNat
                   (wshiftll (wshiftll l2eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2)
                                                                                     WO~1~1~1~1~1~1)) ^& constf)
                      (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+
                      natToWord 64 KERNBASE) +
                 wordToNat
                   (offset_of_vaddr_l2
                      (natToWord 64
                         (wordToNat
                            (wshiftll (wshiftll l3eval (WordImpl.concat (WordImpl.zero 56)
                                                          (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                               (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+
                               natToWord 64 KERNBASE) +
                          wordToNat
                            (offset_of_vaddr_l3
                               (natToWord 64
                                  (wordToNat
                                     (wshiftll (wshiftll l4eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat
                                                                                                       (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                                        (WordImpl.concat (WordImpl.zero 56)
                                           (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) +
                                     wordToNat (offset_of_vaddr_l4 (l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE)) * 8) ^+
                                  natToWord 64 KERNBASE)) * 8) ^+ natToWord 64 KERNBASE)) * 8)) mvalid1 qpp1
             qss1 qm ∗
  gen_flag_interp_v (<[ZF:=1]> flagsmap') ∗
  (ZF ↦f 1) ∗
   (fl rflags ↦ᵣ flg flagslistpost) ∗
   (ir rbp ↦ᵣ num rbpv) ∗
   virtual_pointsto γ (maddr ^- w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48)) ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 48)) rbpv qm qp ∗
   (ir rip ↦ᵣ num base) ∗
   (ir rsp ↦ᵣ num (WordImpl.wplus (maddr ^- w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48)) ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 48) ^+ w8_64) w8_64)) ∗
   virtual_pointsto γ (maddr ^- w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48)) ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 48) ^+ w8_64) base qm qp ∗
   wpd_ret.P_gasi_id γ m lsmap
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
                                 (delete (l4 ^+ offset_of_vaddr_l4 va) (delete l4entrypointer' paddrs))))))) ∗
                  P_frame)%I.

    (*** Paper Reference: Figure 14 Line 37*)
    (*** The second disjunct in the post condition*)
    Definition P'_walkpgdir γ (*γa*) m lsmap paddrs base rbpv l4 maddr va fpaddr  qs qm  qp  P_frame : vProp Σ:=
      ∃ pteaddr l4eval l3eval l2eval    mvalid1 qss1 l4entrypointer' x x3 rbp48vpost2 rbp56vpost2   r9vpost2 rbp16vpost2 rbpv32 rbp32vpost2 rbp8vpost2 r8vpost2 rbp24vpost2  flagsmap'  flagslistmcp flagslistpost,
 virtual_pointsto γ
            (WordImpl.wminus
               (WordImpl.wminus
                  (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
                ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (WordImpl.from_nat 32 8))) rbp48vpost2 qm 1 ∗
  virtual_pointsto γ
            (WordImpl.wminus
               (WordImpl.wminus
                  (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
                ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 16))) rbp56vpost2 qm 1 ∗
    (ir rax ↦ᵣ num pteaddr) ∗
     (ir rdx
            ↦ᵣ num
                 (wshiftll
                    (wshiftll fpaddr (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))
                     ^& sign_extend_to
                          (natToWord 32
                             (Init.Nat.of_num_uint
                                (Numeral.UIntDec (Decimal.D1 (Decimal.D0 (Decimal.D9 (Decimal.D9 (Decimal.D5 (Decimal.D1 (Decimal.D1 (Decimal.D6 (Decimal.D2 (Decimal.D7 (Decimal.D7 (Decimal.D7 (Decimal.D5 Decimal.Nil))))))))))))))))
                          64 le_32_64 le_1_32) (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)))) ∗
   (ir rdi
           ↦ᵣ num
                (mvalid1 ^& sign_extend_to conste 64 le_32_64 le_1_32
                 ^| wshiftll
                      (wshiftll fpaddr (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))
                       ^& sign_extend_to
                            (natToWord 32
                               (Init.Nat.of_num_uint
                                  (Numeral.UIntDec (Decimal.D1 (Decimal.D0 (Decimal.D9 (Decimal.D9 (Decimal.D5 (Decimal.D1 (Decimal.D1 (Decimal.D6 (Decimal.D2 (Decimal.D7 (Decimal.D7 (Decimal.D7 (Decimal.D5 Decimal.Nil))))))))))))))))
                            64 le_32_64 le_1_32) (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)))) ∗
  virtual_pointsto γ
            (WordImpl.wminus (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64)))
               w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32))) rbp32vpost2 qm 1 ∗
   (ir r9 ↦ᵣ num r9vpost2) ∗
   (ir r10 ↦ᵣ num (wzero 64)) ∗
   virtual_pointsto γ
            (WordImpl.wminus (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64)))
               w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 8))) rbp8vpost2 qm 1 ∗
   virtual_pointsto γ
            (WordImpl.wminus (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64)))
               w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16))) rbp16vpost2 qm 1 ∗
   virtual_pointsto γ
            (WordImpl.wminus (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64)))
               w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 24))) rbp24vpost2 qm 1 ∗
   (ir r8 ↦ᵣ num r8vpost2) ∗
  virtual_pointsto γ
             (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 64)))
             (wshiftll (wshiftll l2eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) qm 1 ∗
   virtual_pointsto γ
             (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))
              ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 64)) (WordImpl.wminus maddr w8_64) qm 1 ∗
   virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 8)))
             l4 qm 1 ∗
  virtual_pointsto γ
             (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16))) va qm 1 ∗
   virtual_pointsto γ
             (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 24)))
             (l4
              ^+ wshiftll
                   (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 39 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                   (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))) qm 1 ∗
   virtual_pointsto γ
             (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32)))
             (wshiftll (wshiftll l4eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) qm 1 ∗
   virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 40)))
            (wshiftll (wshiftll l4eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
               (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE
             ^+ wshiftll
                  (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 30 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                  (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))) qm 1 ∗
  virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 48)))
            (wshiftll (wshiftll l3eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
               (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) qm 1 ∗
   virtual_pointsto γ
             (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 56)))
             (wshiftll (wshiftll l3eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE
              ^+ wshiftll
                   (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 15 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                   (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))) qm 1 ∗
   (ir rsi ↦ᵣ num pteaddr) ∗
  virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 8))) l4 qm qp ∗
   virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16))) va qm qp ∗
  virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 24))) fpaddr qm qp ∗
   virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32))) rbpv32 qm qp ∗
   virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~0~1~0~0~0)) pteaddr qm qp ∗

   (*** Paper Reference: Figure 14 Line 37 *)
   (*** no entry exists -- allocation occures case qpp1 = 1 *)
   (*** pt_entry poinsto with the physicall address fpaddr*)
   (*** unfolded set_pfn as a value*)
   pte_pointsto_qm_qs_qp γ pteaddr
             (natToWord 64
                (wordToNat
                   (wshiftll (wshiftll l2eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^&
                                                                                     WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                      (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+
                      natToWord 64 KERNBASE) +
                 wordToNat
                   (offset_of_vaddr_l2
                      (natToWord 64
                         (wordToNat
                            (wshiftll (wshiftll l3eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^&
                                                                                    WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                               (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+
                               natToWord 64 KERNBASE) +
                          wordToNat
                            (offset_of_vaddr_l3
                               (natToWord 64
                                  (wordToNat
                                     (wshiftll (wshiftll l4eval (WordImpl.concat (WordImpl.zero 56)
                                                                   (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^&
                                                  constf)
                                        (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+
                                        natToWord 64 KERNBASE) +
                                     wordToNat (offset_of_vaddr_l4 (l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE)) * 8) ^+
                                  natToWord 64 KERNBASE)) * 8) ^+ natToWord 64 KERNBASE)) * 8))
             (mvalid1 ^& sign_extend_to conste 64 le_32_64 le_1_32
              ^| wshiftll
                   (wshiftll fpaddr (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))
                    ^& sign_extend_to
                         (natToWord 32
                            (Init.Nat.of_num_uint
                               (Numeral.UIntDec (Decimal.D1 (Decimal.D0 (Decimal.D9 (Decimal.D9 (Decimal.D5 (Decimal.D1 (Decimal.D1 (Decimal.D6 (Decimal.D2 (Decimal.D7 (Decimal.D7 (Decimal.D7 (Decimal.D5 Decimal.Nil)))))))))))))))) 64 le_32_64
                         le_1_32) (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))) 1 qss1 qm ∗
  (** *********************** *)
  (ir rbx ↦ᵣ num L_walk_page_table) ∗
  (ir r11 ↦ᵣ num (wone 64)) ∗
   (ir rcx ↦ᵣ num (mvalid1 ^& wone 64)) ∗

   (** *virtual pointers for each level to traverse page tables  *)
  pte_pointsto_qm_qs_qp γ (l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE) (l4 ^+ offset_of_vaddr_l4 va) l4eval 1 qs qm ∗
   
  pte_pointsto_qm_qs_qp γ
              (natToWord 64
                 (wordToNat
                    (wshiftll (wshiftll l4eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2)
                                                                                      WO~1~1~1~1~1~1)) ^& constf)
                       (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+
                       natToWord 64 KERNBASE) + x * 8) ^+ natToWord 64 KERNBASE)
              (natToWord 64
                 (wordToNat
                    (wshiftll (wshiftll l4eval (WordImpl.concat (WordImpl.zero 56)
                                                  (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                       (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+
                       natToWord 64 KERNBASE) + x * 8)) l3eval 1 qs qm ∗

  pte_pointsto_qm_qs_qp γ
              (natToWord 64
                 (wordToNat
                    (wshiftll (wshiftll l3eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2)
                                                                                      WO~1~1~1~1~1~1)) ^& constf)
                       (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+
                       natToWord 64 KERNBASE) + x3 * 8) ^+ natToWord 64 KERNBASE)
              (natToWord 64
                 (wordToNat
                    (wshiftll (wshiftll l3eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2)
                                                                                      WO~1~1~1~1~1~1)) ^& constf)
                       (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+
                       natToWord 64 KERNBASE) + x3 * 8)) l2eval 1 qs qm ∗

   (**  *Zero flags not set -- if pte.present  *)
  (gen_flag_interp_v (<[ZF:=0]> flagsmap') ∗ ZF ↦f 0 ∗ ⌜flags_set_contains flagslistmcp ZF = false⌝) ∗
  (fl rflags ↦ᵣ flg flagslistpost) ∗


  (** *The rest of the stack *)
  (ir rbp ↦ᵣ num rbpv) ∗
  
  virtual_pointsto γ (maddr ^- w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48)) ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 48)) rbpv qm qp ∗
   (ir rip ↦ᵣ num base) ∗
   (ir rsp ↦ᵣ num (WordImpl.wplus
                     (maddr ^- w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48)) ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 48) ^+ w8_64) w8_64)) ∗
   
   virtual_pointsto γ (maddr ^- w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48)) ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 48) ^+ w8_64) base qm qp ∗
   wpd_ret.P_gasi_id γ m lsmap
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
                                          (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) + 
                                     x * 8)) (delete (l4 ^+ offset_of_vaddr_l4 va) (delete l4entrypointer' paddrs))))))) ∗
  P_frame .

    
   Lemma wpd_walkpgdir es E s γ γa  maddr  m flagsmap lsmap paddrs flagslist  iv rav r8v r9v  rbv va  l4  (l4exists:nat) rcv fpaddr
                                                                          rbpv rbpv8 rbpv16 rbpv24 rbpv32   rbpv40  base' frombase'  rbpv8' rbpv16' rbpv24' rbpv32'  rbpv40' rbpv48' rbpv56' rbpv64'
                                                                          rbpv72' rbpv80' rbpv88' rbpv96' rbpv104' rbpv112' rbpv120' rbpv128'
                                                                          base frombase   qs  qm qp  q P_frame cr3val :
      
     wpd_def es s E (P'_walkpgdir
                      γ m lsmap paddrs base rbpv l4 maddr va fpaddr  qs qm  qp  P_frame ∨  P'_walkpgfir_none γ (*γa*) m lsmap paddrs base rbpv l4 maddr va fpaddr   qm  qp  P_frame 
                      ) cr3val -∗
    wpd_def 
      (ISeq   (ISingleton (push( push_reg64   rbp)))
      (ISeq   (ISingleton (mov (mov_reg64_reg64   rbp rsp)))
      (ISeq   (ISingleton (sub (arith_reg64_imm32 rsp (WordImpl.from_nat 32 48))))
      (ISeq   (ISingleton (mov (mov_mem64_reg64 (addressing_offset (^~ (natToWord 32 8)) rbp) rdi)))
      (ISeq   (ISingleton (mov (mov_mem64_reg64 (addressing_offset (^~ (natToWord 32 16)) rbp) rsi)))
      (ISeq   (ISingleton (mov (mov_mem64_reg64 (addressing_offset (^~ (natToWord 32 24)) rbp) rdx)))
     
              
      (ISeq   (ISingleton (mov (mov_reg64_imm64 rax (wzero 64))))
      (ISeq   (ISingleton (mov (mov_reg64_imm64 rbx L_walk_page_table)))
      (ISeq   (ISingleton (call (callind rbx )))
      (ISeq   (ISingleton (mov (mov_reg64_reg64 rdx rax)))
      (ISeq   (ISingleton (mov (mov_mem64_reg64 (addressing_offset (^~ (natToWord 32 40)) rbp) rdx)))
      (ISeq   (ISingleton (mov (mov_reg64_mem64 rdx (addressing_offset (^~ (natToWord 32 40)) rbp))))


      (ISeq   (ISingleton (mov (mov_reg64_mem64 rcx (addressing_base rdx))))
      (ISeq   (ISingleton  (Instructions.and  (arith_reg64_reg64 rcx r11)))
          
      (ISeq   (ISingleton  (cmp (arith_reg64_reg64 rcx r11)))
      (ISeq   (ISingleton (je (jccrel32  L_map_page)))


       (ISeq (ISingleton (mov (mov_reg64_mem64 rdx  (addressing_offset (^~ (natToWord 32 24)) rbp))))
         
      (ISeq   (ISingleton  (shr (shift_reg64_imm8 rdx (WordImpl.from_nat 8 12))))
      (ISeq   (ISingleton  (mov (mov_reg64_mem64 rsi (addressing_offset (^~ (natToWord 32 40)) rbp) )))
      (ISeq   (ISingleton  (mov (mov_reg64_mem64 rdi (addressing_base rsi))))
    
      (ISeq   (ISingleton  (Instructions.and (arith_reg64_imm32  rdx (natToWord 32 1099511627775))))     
      (ISeq   (ISingleton  (shl (shift_reg64_imm8 rdx (WordImpl.from_nat 8 12))))
      (ISeq   (ISingleton  (Instructions.and (arith_reg64_imm32   rdi conste)))
      (ISeq   (ISingleton  (Instructions.or (arith_reg64_reg64   rdi rdx)))     
      (ISeq   (ISingleton  (mov (mov_mem64_reg64 (addressing_base rsi) rdi)))
    
      (ISeq   (ISingleton  (add (arith_reg64_imm32 rsp (WordImpl.from_nat 32 48))))
      (ISeq   (ISingleton  (pop (pop_reg64 rbp )))
      (ISeq   (ISingleton  ret) es ))))))))))))))))))))))))))))



      
  s E (P_walkpgdir s E es γ γa   maddr   m flagsmap lsmap paddrs flagslist  iv rav r8v r9v  rbv va  l4 (l4exists:nat) rcv fpaddr
      rbpv rbpv8 rbpv16 rbpv24 rbpv32   rbpv40
      base' frombase'    rbpv8' rbpv16' rbpv24' rbpv32'  rbpv40' rbpv48' rbpv56'   rbpv64' rbpv72' rbpv80' rbpv88' rbpv96' rbpv104' rbpv112' rbpv120' rbpv128'
                                                                          base frombase  qs  qm  qp q P_frame)  cr3val.
     Proof.
       iIntros "HPost".
       iIntros "%".
       iIntros "[Hcr3 HP]".
       
       unfold P_walkpgdir.
       iDestruct "HP" as "HPgetptenexttable".
       iDestruct "HPgetptenexttable" as "[HCallWalk [HPCall1 [HPCall2  [HPCall3 [Hl4exists  [Hreturncurrent [Hreturn [Hret [ Hretpath [HMstablemapstocall1 [HMstablemapstocall2 [HMstablemapstocall3 [Hrflags [Hflagsauth [Hflags [Hrip [Hrax [Hr8 [Hr9  [Hr10 [Hr11  [Hrbx [Hrcx [Hrdx [Hrdi [Hrsi [Hrbp [Hrsp [Hmaddr [Hmaddrfrombase [ Hrbp8  [Hrbp16 [Hrbp24 [Hrbp32 [Hrbp40
 [Hbase' [Hfrombase' [Hrbp8' [Hrbp16' [Hrbp24' [Hrbp32' [Hrbp48' [Hrbp56' [Hrbp64 [Hrbp72 [Hrbp80 [Hrbp88 [Hrbp96 [Hrbp104 [Hrbp112 [Hrbp120 [Hrbp128 [Hrbpp136  [HPgasi HPframe ]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]".


   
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
       iFrame "Hoverflow1".
      
       
       iSplitR.
       {
         
       iPureIntro.
       done.
       }
       done.
     }

     (*Hbase' Hfrombase' Hrbp8' Hrbp16' Hrbp24' Hrbp32' Hrbp48' Hrbp56'*) 
     
         iApply (wpd_push_reg64 _ _ _    _ m lsmap paddrs rbp iv _ _ _  P_frame  cr3val qm qp with "[Hret Hretpath Hreturn HCallWalk HPCall1 HPCall2 HPCall3 HPost Hreturncurrent  HMstablemapstocall1 HMstablemapstocall2 HMstablemapstocall3 Hrflags Hflagsauth Hflags Hl4exists Hrax Hr8 Hr9 Hr10 Hr11 Hrbx Hrcx Hrdx Hrdi Hrsi  Hmaddr Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hbase' Hfrombase' Hrbp8' Hrbp16' Hrbp24' Hrbp32' Hrbp48' Hrbp56'  Hrbp64 Hrbp72 Hrbp80 Hrbp88 Hrbp96 Hrbp104 Hrbp112 Hrbp120 Hrbp128 Hrbpp136]").
     3:{
       iFrame.
       
     }
     2:{
       done.
     }
     iIntros "%".
     iIntros "[Hcr3 Hpost]".
     iDestruct "Hpost" as "[Hrip [Hrbp[ Hrsp[ Hmaddrfrombase [HPgasi HPframe]]]]]".
     
                                    
    iApply (wpd_mov_reg64_reg64 _ _ _ rsp rbp  _ _  _ _  P_frame  cr3val with "[Hret Hreturn  Hretpath HCallWalk HPCall1 HPCall2 HPCall3  HPost Hl4exists Hreturncurrent HMstablemapstocall1 HMstablemapstocall2 HMstablemapstocall3 Hrflags Hflagsauth Hflags  Hrax Hr8 Hr9 Hr10 Hr11 Hrbx Hrcx Hrdx Hrdi Hrsi Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hbase' Hfrombase' Hrbp8' Hrbp16' Hrbp24' Hrbp32' Hrbp48' Hrbp56' Hrbp64 Hrbp72 Hrbp80 Hrbp88 Hrbp96 Hrbp104 Hrbp112 Hrbp120 Hrbp128 HPgasi Hrbpp136 ]").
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
   
   iApply (wpd_sub_reg64_imm32 _ _ _ rsp flagslist   _ _  (natToWord 32 48)  cr3val   P_frame with "[Hret Hreturn Hretpath HCallWalk HPCall1 HPCall2 HPCall3  HPost Hl4exists  Hreturncurrent  HMstablemapstocall1 HMstablemapstocall2 HMstablemapstocall3  Hflagsauth Hflags Hrax Hr8 Hr9 Hr10 Hr11 Hrbx Hrcx Hrdx Hrdi Hrsi Hrbp  Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hbase' Hfrombase' Hrbp8' Hrbp16' Hrbp24' Hrbp32' Hrbp48' Hrbp56' Hrbp64 Hrbp72 Hrbp80 Hrbp88 Hrbp96 Hrbp104 Hrbp112 Hrbp120 Hrbp128 HPgasi Hrbpp136 ]").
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
     specialize (H201 (WordImpl.wminus maddr w8_64) (^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) wz bz).
     specialize (H201 Hroverflowrsp).
     rewrite H201.

     iApply (wpd_mov_vmem64_reg64_off _ _ _ _ rbp _ _ _  ( ^~ (natToWord 32 8) ) rdi _ _ (WordImpl.wminus maddr w8_64) _ cr3val _  _ P_frame with "[Hret Hreturn Hretpath HCallWalk HPCall1 HPCall2 HPCall3  HPost Hl4exists Hreturncurrent  HMstablemapstocall1 HMstablemapstocall2 HMstablemapstocall3 Hrflags Hflagsauth Hflags Hrax Hr8 Hr9 Hr10 Hr11 Hrbx Hrcx Hrdx  Hrsi Hrsp Hmaddr Hmaddrfrombase  Hrbp16 Hrbp24 Hrbp32 Hrbp40 Hbase' Hfrombase' Hrbp8' Hrbp16' Hrbp24' Hrbp32' Hrbp48' Hrbp56' Hrbp64 Hrbp72 Hrbp80 Hrbp88 Hrbp96 Hrbp104 Hrbp112 Hrbp120 Hrbp128 Hrbpp136]").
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
    

     iApply (wpd_mov_vmem64_reg64_off _ _ _ _ rbp _ _ _  ( ^~ (natToWord 32 16) ) rsi _ _ (WordImpl.wminus maddr w8_64) _ cr3val _  _ P_frame with "[Hret Hreturn Hretpath HCallWalk HPCall1 HPCall2 HPCall3   HPost Hl4exists Hreturncurrent  HMstablemapstocall1 HMstablemapstocall2 HMstablemapstocall3 Hrflags Hflagsauth Hflags Hrax Hr8 Hr9 Hr10 Hr11 Hrbx Hrcx Hrdx  Hrdi Hrsp Hmaddr Hmaddrfrombase  Hrbp8 Hrbp24 Hrbp32 Hrbp40 Hbase' Hfrombase' Hrbp8' Hrbp16' Hrbp24' Hrbp32' Hrbp48' Hrbp56' Hrbp64 Hrbp72 Hrbp80 Hrbp88 Hrbp96 Hrbp104 Hrbp112 Hrbp120 Hrbp128 Hrbpp136 ]").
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

      iApply (wpd_mov_vmem64_reg64_off _ _ _ _ rbp _ _ _  ( ^~ (natToWord 32 24) ) rdx _ _ (WordImpl.wminus maddr w8_64) _ cr3val _  _ P_frame with "[Hret Hreturn Hretpath HCallWalk HPCall1 HPCall2 HPCall3   HPost Hl4exists Hreturncurrent  HMstablemapstocall1 HMstablemapstocall2 HMstablemapstocall3 Hrflags Hflagsauth Hflags Hrax Hr8 Hr9 Hr10 Hr11 Hrbx Hrcx Hrsi   Hrdi Hrsp Hmaddr Hmaddrfrombase  Hrbp8  Hrbp16 Hrbp32 Hrbp40 Hbase' Hfrombase' Hrbp8' Hrbp16' Hrbp24' Hrbp32' Hrbp48' Hrbp56' Hrbp64 Hrbp72 Hrbp80 Hrbp88 Hrbp96 Hrbp104 Hrbp112 Hrbp120 Hrbp128 Hrbpp136]").
    3:{
      unfold wpd_mov_vmem64_reg64_off.P.
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrdx".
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
    iDestruct "HPostrbpmov" as "[Hrip [Hrdx [Hrbp [Hrbp24 [HPgasi HPframe]]]]]".

 
     
       iApply (wpd_mov_reg64_imm64 _ _ _ _ _ _    _ P_frame  with
            "[Hret Hreturn Hretpath HCallWalk HPCall1 HPCall2 HPCall3 HPost Hl4exists Hreturncurrent HMstablemapstocall1 HMstablemapstocall2 HMstablemapstocall3 Hrflags Hflagsauth Hflags  Hr8 Hr9 Hr10 Hr11 Hrbx Hrcx Hrsi Hrdi Hrsp Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp32 Hrbp40 Hbase' Hfrombase' Hrbp8' Hrbp16' Hrbp24' Hrbp32' Hrbp48' Hrbp56' Hrbp64 Hrbp72 Hrbp80 Hrbp88 Hrbp96 Hrbp104 Hrbp112 Hrbp120 Hrbp128 Hrbpp136   Hrdx Hrbp Hrbp24 HPgasi  ]").
   3:{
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
     iDestruct "Hpost'" as "[Hrip [Hrax HPframe]]".
     

      iApply (wpd_mov_reg64_imm64 _ _ _ _ _ _    _ P_frame  with
            "[Hret Hreturn Hretpath HCallWalk HPCall1 HPCall2 HPCall3 HPost Hl4exists Hreturncurrent HMstablemapstocall1 HMstablemapstocall2 HMstablemapstocall3 Hrflags Hflagsauth Hflags Hrax Hr8 Hr9 Hr10 Hr11  Hrcx Hrsi Hrdi Hrsp Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 Hrbp32 Hrbp40 Hbase' Hfrombase' Hrbp8' Hrbp16' Hrbp24' Hrbp32' Hrbp48' Hrbp56' Hrbp64 Hrbp72 Hrbp80 Hrbp88 Hrbp96 Hrbp104 Hrbp112 Hrbp120 Hrbp128 Hrbpp136 Hrdx Hrbp Hrbp24 HPgasi  ]").
   3:{
     iFrame.
       }
       2:{
         done.
       }
       iIntros "%". 
     iIntros "[Hcr3 Hpost]".
     iDestruct "Hpost" as "[Hrip [Hrbx HPframe]]".
   

  (* set maddr' := (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))).*)
   set frame :=
      (virtual_pointsto  γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) base' qm qp  ∗
    (*  virtual_pointsto  γ (wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48)))  w8_64) frombase' qm qp  ∗*)
      
      virtual_pointsto γ ((WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48)))  w8_64) ^+
                            ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 8) ) ) rbpv8' qm qp  ∗
      virtual_pointsto γ ((WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64) ^+
                           ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16) ) ) rbpv16' qm qp  ∗
      virtual_pointsto γ ((WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64) ^+
                           ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 24) ) ) rbpv24' qm qp  ∗ 
      virtual_pointsto γ ((WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64) ^+
                           ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32) ) ) rbpv32' qm qp  ∗
      
      virtual_pointsto γ ((WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64) ^+
                           ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 40) ) ) rbpv40' qm qp  ∗
      virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
                           ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 48) )) rbpv48' qm qp ∗
      virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
                            ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 56) )) rbpv56' qm qp ∗
      
      virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
                            ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 64) )) rbpv64' qm qp ∗

     
      virtual_pointsto γ ((WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64) ^+
                           ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 72) ) ) rbpv72' qm qp  ∗
      virtual_pointsto γ ((WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64) ^+
                           ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 80) ) ) rbpv80' qm qp  ∗
      virtual_pointsto γ ((WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64) ^+
                           ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 88) ) ) rbpv88' qm qp  ∗ 
      virtual_pointsto γ ((WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64) ^+
                            ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 96) ) ) rbpv96' qm qp  ∗    
      virtual_pointsto γ ((WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64) ^+
                           ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 104) ) ) rbpv104' qm qp  ∗
      virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
                            ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 112) )) rbpv112' qm qp ∗
      virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
                            ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 120) )) rbpv120' qm qp ∗
      virtual_pointsto γ (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+
                           ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 128) )) rbpv128' qm qp)%I.

   set Pf :=  (
               virtual_pointsto γ maddr base qm qp ∗ 
                 virtual_pointsto γ (WordImpl.wminus maddr w8_64) rbpv qm qp ∗
                 virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 8))) l4 qm qp ∗
                 virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16))) va  qm qp ∗ 

                 virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 24))) fpaddr qm qp ∗
                 virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32))) (*(l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE)*)rbpv32 qm qp ∗
                 virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 40))) rbpv40 qm qp ∗
               (*  (∃ (es0 : iexpr) (bytes : gmap nat (word 8)) (v0 : word 8), ⌜bytes !! 0 = Some v0⌝ ∗ PBytesAt γ base bytes ∗ PInstr (map_to_list bytes).*2 es0 ∗
                 virtual_pointsto.PBytesAt γ (WordImpl.wplus (current_jmp iv) (sign_extend_to L_map_page 64 le_32_64 le_1_32)) bytes ∗ PInstr (map_to_list bytes).*2 es0)∗*)


                 (** *Open it later post *)
                  (PTrue -∗ wpd_def  es s E (P'_walkpgdir
                      γ m lsmap paddrs base rbpv l4 maddr va fpaddr  qs qm  qp  P_frame ∨  P'_walkpgfir_none γ (*γa*) m lsmap paddrs base rbpv l4 maddr va fpaddr  qm  qp  P_frame 
                      ) ) ∗   P_frame  )%I.

   (*maddr = (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48)))*)
   (** maddr -8 will go into the spec *)
   set pre :=
   ( Pf ∗
   (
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
        (∃ (es0 : iexpr) (bytes : gmap nat (word 8)) (v0 : word 8), ⌜bytes !! 0 = Some v0⌝ ∗ PBytesAt γ base bytes ∗ PInstr (map_to_list bytes).*2 es0)∗
   (Mstable_ptsto_v γ γa qm ∗ Mstable_ptsto_v γ γa qm) ∗
  (Mstable_ptsto_v γ γa qm ∗ Mstable_ptsto_v γ γa qm) ∗
   (Mstable_ptsto_v γ γa qm ∗ Mstable_ptsto_v γ γa qm) ∗
  gen_flag_interp_v flagsmap ∗
  Pflags_random (DfracOwn 1) ∗
  (ir rax ↦ᵣ num (wzero 64)) ∗
  (ir r8 ↦ᵣ num r8v) ∗
  (ir r9 ↦ᵣ num r9v) ∗
  (ir r10 ↦ᵣ num (wzero 64)) ∗
  (ir r11 ↦ᵣ num (wone 64)) ∗
   (ir rcx ↦ᵣ num rcv) ∗
  (ir rsi ↦ᵣ num (*(l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE) *) va) ∗
  (ir rdi ↦ᵣ num l4) ∗
  (*
  virtual_pointsto γ maddr base qm qp cr3val
  virtual_pointsto γ (`(VirtMemImpl.address_minus (maddr ↾ I) w8_64_aligned)) rbpv qm qp cr3val
virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ WordImpl.concat (WordImpl.zero 32) (^~ (natToWord 32 16))) va qm qp cr3val
  virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ WordImpl.concat (WordImpl.zero 32) (^~ (natToWord 32 24))) fpaddr qm qp cr3val
  virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ WordImpl.concat (WordImpl.zero 32) (^~ (natToWord 32 32))) rbpv32 qm qp cr3val
  virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ WordImpl.concat (WordImpl.zero 32) (^~ (natToWord 32 40))) rbpv40 qm qp cr3val
*)
  
 frame ∗
 (ir rbp ↦ᵣ num (WordImpl.wminus maddr w8_64)) ∗
(*
 "Hrbp16" : virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ WordImpl.concat (WordImpl.zero 32) (^~ (natToWord 32 16))) va qm qp cr3val
 *)
  (fl rflags ↦ᵣ flg flaglist') ∗
  (ir rdx ↦ᵣ num (*(l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE) *) fpaddr)))%I. 
      


   set post := (pte_walk_verbose.P'_walkpgdir  γ (*γa*) m lsmap paddrs (*base*)  (WordImpl.wminus maddr w8_64) l4 (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) va qs qm  (*qp*) q Pf) .
    set root := l4.

     set index := wshiftll (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 39 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                    (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)).

     set l4entrypointer := (l4 ^+  index).

     (*HPost Hmaddr Hmaddrfrombase Hrbp24 Hrbp32 Hrbp40 Hrbp16*)
     
    iApply (wpd_call_ind  _ _ _   _ m lsmap  paddrs  rbx _ _ _ _ pre    post cr3val qm qp
              with
               "[ Hreturn Hret Hretpath]").
    3:{
      iFrame "Hcr3".
      unfold Pcallind.
      unfold pre.

      
       iSplitR "Hrbx Hrsp HPgasi HCallWalk Hfrombase' Hrip".
       2:{
         
         iFrame "Hrbx".
         iFrame "Hrip".
         iFrame "Hrsp".
         
         
         
         iFrame "Hfrombase'".
         iFrame "HPgasi".
        
         iSpecialize ("HCallWalk" $! ( Pf )%I ).


        unfold post.
           
         iFrame "HCallWalk".
       }
       unfold Pf.
       iFrame "HPCall1".
       iFrame "HPCall2".
       iFrame "HPCall3".
       iFrame "Hreturncurrent".
       iFrame "Hl4exists".
       iFrame "HMstablemapstocall1".
       iFrame "HMstablemapstocall2".
       iFrame "HMstablemapstocall3".
       iFrame "Hflagsauth".
       iFrame "Hflags".
       iFrame "Hrax".
       iFrame "Hr8".

       iFrame "Hr9".
       iFrame "Hr10".
       iFrame "Hr11".
       iFrame "Hrcx".
       iFrame "Hrsi".
       iFrame "Hrdi".
       iFrame "Hrbp".
       iFrame "Hrflags".
       iFrame "Hrdx".

       unfold Pf.
       unfold frame.
       iFrame "HPframe".
       iFrame "Hbase'".
       
       iFrame "Hrbp8'".
       
       iFrame "Hrbp16'".
       iFrame "Hrbp24'".
       iFrame "Hrbp32'".
       iFrame "Hrbp48'".
       iFrame "Hrbp56'".
       iFrame "Hrbp64".
       iFrame "Hrbp72".
       iFrame "Hrbp80".
       iFrame "Hrbp88".
       iFrame "Hrbp96".
       iFrame "Hrbp104".
       iFrame "Hrbp112".
       iFrame "Hrbp120".
       iFrame "Hrbp128".
       iFrame "Hrbpp136".       
       iFrame "Hrbp24".
       iFrame "Hrbp16".
       iFrame "Hrbp8".
       iFrame "Hrbp32".
       iFrame "Hrbp40".
       iFrame "Hmaddr".
       iFrame "Hmaddrfrombase".
       iFrame "HPost".
       (*iFrame "Hreturn".*)
       
         done.

    }
    2:{
      done.
    }

     iIntros "%".
    iIntros "[Hcr3 Hpost]".
    unfold P'callindPost.
    iDestruct "Hpost" as "[Hpost [Hrbx [Hrip Hrsp ]]]".
    
    unfold post.
    unfold  pte_walk_verbose.P'_walkpgdir.
    
      iDestruct "Hpost" as
        ( pteaddr pte l4eval  l3eval l2eval flagslist' flagsmap' qpp1  mvalid1 qss1 ) "Hpost". iDestruct "Hpost" as  (l4entrypointer'   ) "Hpost".
            iDestruct "Hpost" as
              (x x3  rbp48vpost2 rbp56vpost2  rcvpost2 fpaddrpost2 rdivpost2 r9vpost2 rbp16vpost2 rbp32vpost2) "Hpost".

      iDestruct "Hpost" as (rbp8vpost2 r8vpost2 
               rbp24vpost2 ) "Hpost".


      

      
      iDestruct "Hpost" as "[ Hflagsauth [Hflags [Hrbp [Hrbp6432 [Hrbp6440 [ Hrax [Hrcx  [Hrdx [Hrdi [Hrbp32 [Hr9 [Hr10 [Hrbp8 [Hrbp16 [Hrbp24 [Hr8  [Hr11 [Hcrbp64 [Hcrbp6464 [Hcrbp8 [Hcrbp16 [Hcrbp24
            [Hcrbp32 [Hcrbp40 [Hcrbp48 [Hcrbp56 [Hrflags  [Hrsi   [HPf  [Hcheckpresent [Hptepointsto4 [HPgasi [Hpte4 [Hpte3 [Hpte2 [Hpteeq1 [Hpteeq2 [Hpteeq3 Hpteeq4]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]".

(*Hflagsauth Hflags Hrbp Hrbp6432 Hrbp6440 Hrax Hrcx  Hrdx Hrdi Hrbp32 Hr9 Hr10 Hrbp8 Hrbp16 Hrbp24 Hr8 Hcr3 Hrbx Hrip Hrsp Hr11 Hcrbp64 Hcrbp6464 Hcrbp8 Hcrbp16 Hcrbp24
            Hcrbp32 Hcrbp40 Hcrbp48 Hcrbp56 Hrflags Hrsi HPf  Hcheckpresent Hptepointsto4 HPgasi Hpte4 Hpte3 Hpte2 Hpteeq1 Hpteeq2 Hpteeq3 Hpteeq4*)
      unfold Pf.

      iDestruct "HPf" as " [Hmaddr HPost]".
      iDestruct "HPost" as "[Hmaddrfrombase HPost]".
      iDestruct "HPost" as "[Hrbp8' HPost]".
      iDestruct "HPost" as "[Hrbp16' HPost]".
      iDestruct "HPost" as "[Hrbp24' HPost]".
      iDestruct "HPost" as "[ Hrbp32' HPost]".

      iDestruct "HPost" as "[ Hrbp40' HPost]".
      iDestruct "HPost" as " [Hpost  HPframe]".

       (*Hcr3 Hflagsauth Hflags Hrbp Hrbp6432 Hrbp6440 Hrax Hrcx Hrdx Hrdi Hrbp32 Hr9 Hr10 Hrbp8 Hrbp16 Hrbp24 Hr8 Hr11 Hcrbp64 Hcrbp6464 Hcrbp8 Hcrbp16 Hcrbp24 Hcrbp32 Hcrbp40 Hcrbp48 Hcrbp56 Hrflags Hrsi Hmaddr Hmaddrfrombase Hrbp8' Hrbp16' Hrbp24' Hrbp32' Hrbp40' Hpost HPframe Hcheckpresent Hptepointsto4 HPgasi Hrbx Hrip Hrsp *)

                                                                                                                                 
    
   iApply (wpd_mov_reg64_reg64 _ _ _  _ _  _ _ _   _  P_frame cr3val  with
            "[ Hret Hreturn Hretpath Hflagsauth Hflags Hrbp Hrbp6432 Hrbp6440  Hrcx  Hrdi Hrbp32 Hr9 Hr10 Hrbp8 Hrbp16 Hrbp24 Hr8 Hr11 Hcrbp64 Hcrbp6464 Hcrbp8 Hcrbp16 Hcrbp24 Hcrbp32 Hcrbp40 Hcrbp48 Hcrbp56 Hrflags Hrsi Hmaddr Hmaddrfrombase Hrbp8' Hrbp16' Hrbp24' Hrbp32' Hrbp40' Hpost  Hcheckpresent Hptepointsto4 HPgasi Hrbx  Hrsp  Hpte4 Hpte3 Hpte2 Hpteeq1 Hpteeq2 Hpteeq3 Hpteeq4]").
   3:{
     iFrame "Hcr3".
     iFrame "HPframe".
     iFrame "Hrip".
     iFrame "Hrax".
     iFrame "Hrdx".
       }
       2:{
         done.
       }
       iIntros "%". 
   iIntros "[Hcr3 Hpost']".
   unfold  wpd_mov_reg64_reg64.P'.
   
   iDestruct "Hpost'" as "[Hrip [Hrax [Hrdx HPframe]]]".


    iApply (wpd_mov_vmem64_reg64_off _ _ _ _ rbp _ _ _  ( ^~ (natToWord 32 40) ) rdx _ _ (WordImpl.wminus maddr w8_64) _ cr3val _  _ P_frame with "[Hret Hreturn Hretpath Hflagsauth Hflags  Hrbp6432 Hrbp6440 Hrax   Hrdi Hrbp32 Hr9 Hr10 Hrbp8 Hrbp16 Hrbp24 Hr8 Hr11 Hcrbp64 Hcrbp6464 Hcrbp8 Hcrbp16 Hcrbp24  Hcrbp40 Hcrbp48 Hcrbp32 Hcrbp56 Hrflags Hrsi Hmaddr Hmaddrfrombase Hrbp8' Hrbp16' Hrbp24' Hrbp32'  Hpost  Hcheckpresent  Hrbx  Hrsp  Hpte4 Hpte3 Hpte2 Hpteeq1 Hpteeq2 Hpteeq3 Hpteeq4 Hptepointsto4 Hrcx]").
    3:{
      unfold wpd_mov_vmem64_reg64_off.P.
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrdx".
      iFrame "Hrbp".
      
      iFrame "HPframe".
      iFrame "Hrbp40'".
      iFrame "HPgasi".
    }
    2:{
      done.
    }
    iIntros "%".
    iIntros "HPostrbpmov".
    iDestruct "HPostrbpmov" as "[Hcr3 HPostrbpmov]".
    unfold  wpd_mov_vmem64_reg64_off.P'.
    iDestruct "HPostrbpmov" as "[Hrip [Hrdx [Hrbp [Hrbp40' [HPgasi HPframe]]]]]".

    iApply (wpd_mov_reg64_vmem64_off_rx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P_frame _
              with "[Hret Hreturn Hretpath Hflagsauth Hflags  Hrbp6432 Hrbp6440 Hrax   Hrdi Hrbp32 Hr9 Hr10 Hrbp8 Hrbp16 Hrbp24 Hr8 Hr11 Hcrbp64 Hcrbp6464 Hcrbp8 Hcrbp16 Hcrbp24  Hcrbp40 Hcrbp48 Hcrbp56 Hrflags Hrsi Hmaddr Hmaddrfrombase Hrbp8' Hrbp16' Hrbp24' Hrbp32'  Hpost  Hcheckpresent Hcrbp32  Hrbx  Hrsp  Hpte4 Hpte3 Hpte2 Hpteeq1 Hpteeq2 Hpteeq3 Hpteeq4 Hptepointsto4 Hrcx  ]").
     3:{
       unfold wpd_mov_reg64_vmem64_off.P.
        iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrdx".
      iFrame "Hrbp".
      
      iFrame "HPframe".
      iFrame "Hrbp40'".
      iFrame "HPgasi".
     }
     2:{
       done.
     }
     iIntros "%". 
     iIntros "[Hcr3 Hpost']".
     unfold wpd_mov_reg64_vmem64_off.P'.
     iDestruct "Hpost'" as "[Hrip [Hrdx[Hrbp [Hrbp40' [HPgasi HPframe]]]]]".

     
      iApply (wpd_mov_reg64_ptemem64_base_id
               _ _ _ _  _ _ _  _ _ _ _ _ _ _ P_frame cr3val   qm  qss1 qpp1 
               with "[Hret Hreturn Hretpath Hflagsauth Hflags Hrbp Hrbp6432 Hrbp6440 Hrax   Hrdi Hrbp32 Hr9 Hr10 Hrbp8 Hrbp16 Hrbp24 Hr8 Hr11 Hcrbp64 Hcrbp6464 Hcrbp8 Hcrbp16 Hcrbp24 Hcrbp32 Hcrbp40 Hcrbp48 Hcrbp56 Hrflags Hrsi Hmaddr Hmaddrfrombase Hrbp8' Hrbp16' Hrbp24' Hrbp32' Hrbp40' Hpost  Hcheckpresent  Hrbx  Hrsp Hpte4 Hpte3 Hpte2 Hpteeq1 Hpteeq2 Hpteeq3 Hpteeq4]").
      3:{
        iFrame "Hcr3".
        iFrame "HPgasi".
        iFrame "Hrdx".
        iFrame "Hrcx".
        iFrame "Hrip".

        iFrame "HPframe".
        unfold wpd_mov_reg64_ptemem64.Pid.
        iFrame "Hptepointsto4".

       }
       2:{
         done.
       }
       iIntros "%".
       iIntros "[Hcr3 Hpostmovreg]".
       
       unfold wpd_mov_reg64_vmem64_base.P'.
       iDestruct "Hpostmovreg" as "[Hrip [Hrcx [Hrdx [Hptepointsto4 [HPgasi HPframe]]]]]".


           iApply ( wpd_and_reg64_reg64 _ _ _ _ _ _ _ _ _  cr3val   P_frame with "[ Hret Hreturn Hretpath Hflagsauth Hflags Hrbp Hrbp6432 Hrbp6440 Hrax  Hrdx Hrdi Hrbp32 Hr9 Hr10 Hrbp8 Hrbp16 Hrbp24 Hr8  Hcrbp64 Hcrbp6464 Hcrbp8 Hcrbp16 Hcrbp24 Hcrbp32 Hcrbp40 Hcrbp48 Hcrbp56  Hrsi Hmaddr Hmaddrfrombase Hrbp8' Hrbp16' Hrbp24' Hrbp32' Hrbp40' Hpost  Hcheckpresent Hptepointsto4 HPgasi Hrbx  Hrsp  Hpte4 Hpte3 Hpte2 Hpteeq1 Hpteeq2 Hpteeq3 Hpteeq4]").
   3:{
     iFrame.
        iDestruct "Hrip" as "[Hrip1 |  Hrip2]".
     {
       iDestruct "Hrip1" as "[Hreq Hrip1]".
       iDestruct "Hreq" as "[Hr1  [Hr2 [ Hr3 [%[ Hr5[ Hr6[ Hr7[ Hr8[ Hr9[ Hr10 [Hr11 [Hr12 Hr13  ]]]]]]]]]]]]".
       destruct H13.
       done.
       
     }
      iDestruct "Hrip2" as "[Hr2eq Hrip]".
     iFrame "Hrip".
   }
   2:{
     done.
   }
   iIntros "%".
   iIntros "[Hcr3 Hpostand]".

   iDestruct "Hpostand" as (flaglistentrypresentcheckandr8) "[Hrip [Hr11 [Hrflags [Hrcx HPframe]]]]".
  
   
                  unfold Pflags_random.
         iDestruct "Hflags" as  (bzf bof  bpf  bsf)  "[Hzf [Hof [Hpf Hsf]]]".

   iApply (wpd_cmp_reg64_reg64 _ _ _ _   _  _  _ _ _ _   _ P_frame

                               
            with "[Hret Hreturn Hretpath Hrbp Hrbp6432 Hrbp6440 Hrax  Hrdx Hrdi Hrbp32 Hr9 Hr10 Hrbp8 Hrbp16 Hrbp24 Hr8  Hcrbp64 Hcrbp6464 Hcrbp8 Hcrbp16 Hcrbp24 Hcrbp32 Hcrbp40 Hcrbp48 Hcrbp56  Hrsi Hmaddr Hmaddrfrombase Hrbp8' Hrbp16' Hrbp24' Hrbp32' Hrbp40' Hpost  Hcheckpresent Hptepointsto4 HPgasi Hrbx  Hrsp  Hpte4 Hpte3 Hpte2 Hpteeq1 Hpteeq2 Hpteeq3 Hpteeq4]").
   3:{
     iFrame.
     iExists bzf.
     iFrame "Hzf".
   }
   2:{
     done.
   }


   
   iIntros "%".
   iIntros "[Hcr3 Hpostcmp]".
   iDestruct "Hpostcmp" as (flagslistmcp) "Hpostcmp".

   
   iDestruct "Hpostcmp" as "[Hrip [Hr11 [Hrflags  [Hrcx [ Hrflag HPframe]]]]]".
   
   iDestruct "Hrflag" as "[Hzfnotset | Hzfset]".
   {
     iDestruct "Hzfnotset" as "[% [ %[Hflagsauth Hzf]]]".

     
     rename H15 into Hcmpcond.
     rename H16 into Hzflookup.
     iDestruct (exploit_flag_mapsto_non_drop_v (<[ZF:=0]> flagsmap') ZF (DfracOwn 1) 0 with "Hflagsauth") as "Hzflookup".
     iSpecialize ("Hzflookup" with "Hzf").
     iDestruct "Hzflookup" as "[% [Hflagsauth Hzf]]".
    
     (** *zero flag is set *)
     set halfqp := (qm/2)%Qp.
     set dfrachalf := (DfracOwn halfqp).

     iDestruct "Hcheckpresent" as "%".
     rename H16 into Hventryvalid.
     destruct Hventryvalid  eqn:Hcmpcondeq.
     
     destruct Hcmpcond as (p&Hcmpcond).
     
  assert (qpp1 = 1%Qp →(wordToN (mvalid1  ^& wone 64) + wordToN (^~ (wone 64)))%N = N.pos p).
       {
         intro Hqpp.
         done.

       }
       assert  ( (wordToN (mvalid1 ^& wone 64) + wordToN (^~ (wone 64)))%N = N.pos p → qpp1 = 1%Qp).
       {
         intro HH.
         eapply e0.
         exists p.
         done.
       }
       specialize (H17 Hcmpcond).  

       set paddrscurrent :=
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
                              (delete (l4 ^+ offset_of_vaddr_l4 va) (delete l4entrypointer' paddrs))))))).
           
       set currentiv := (WordImpl.wplus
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
                                                     (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 11))
                                      (WordImpl.from_nat 64 11) ^+ WordImpl.from_nat 64 2)
                                   WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1) (WordImpl.from_nat 64 7))
                             (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 3)) (WordImpl.from_nat 64 3)) (WordImpl.from_nat 64 3)).
   iDestruct "Hpteeq2" as "%".
          rename H18 into Hpteeq2.
          iDestruct "Hpteeq1" as "%".
          rename H18 into Hpteeq1.
          iDestruct "Hpteeq3" as "%".
          rename H18 into Hpteeq3.
          iDestruct "Hpteeq4" as "%".
          rename H18 into Hpteeq4.
       
       set P :=
  ( (ir rbp ↦ᵣ num (WordImpl.wminus maddr w8_64)) ∗
   virtual_pointsto γ
                 (WordImpl.wminus
                    (WordImpl.wminus
                       (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
                     ^+ ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (WordImpl.from_nat 32 8))) rbp48vpost2 qm 1 ∗
   virtual_pointsto γ
                 (WordImpl.wminus
                    (WordImpl.wminus
                       (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
                     ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16))) rbp56vpost2 qm 1 ∗
   (ir rax ↦ᵣ num pteaddr) ∗
   (ir rdx ↦ᵣ num pteaddr) ∗ 
   (ir rdi ↦ᵣ num rdivpost2) ∗
   virtual_pointsto γ
               (WordImpl.wminus
                  (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
                ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32))) rbp32vpost2 qm 1 ∗
   (ir r9 ↦ᵣ num r9vpost2) ∗
   (ir r10 ↦ᵣ num (wzero 64)) ∗
   virtual_pointsto γ
              (WordImpl.wminus
                 (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
               ^+ ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 8))) rbp8vpost2 qm 1 ∗
   virtual_pointsto γ
               (WordImpl.wminus
                  (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
                ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16))) rbp16vpost2 qm 1 ∗
   virtual_pointsto γ
               (WordImpl.wminus
                  (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
                ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 24))) rbp24vpost2 qm 1 ∗
   (ir r8 ↦ᵣ num r8vpost2) ∗
   virtual_pointsto γ
                (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 64)))
                (wshiftll (wshiftll l2eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                   (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) qm 1 ∗
   virtual_pointsto γ
                  (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))
                   ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 64)) (WordImpl.wminus maddr w8_64) qm 1 ∗
  virtual_pointsto γ
               (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 8))) l4 qm 1 ∗
   virtual_pointsto γ
                (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16))) va qm 1
                ∗
   virtual_pointsto γ
                (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 24)))
                (l4
                 ^+ wshiftll
                      (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 39 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                      (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))) qm 1 ∗
   virtual_pointsto γ
                (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32)))
                (wshiftll (wshiftll l4eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                   (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) qm 1 ∗
   virtual_pointsto γ
                (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 40)))
                (wshiftll (wshiftll l4eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                   (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE
                 ^+ wshiftll
                      (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 30 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                      (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))) qm 1 ∗
   virtual_pointsto γ
                (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 48)))
                (wshiftll (wshiftll l3eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                   (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) qm 1 ∗
   virtual_pointsto γ
                (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 56)))
                (wshiftll (wshiftll l3eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                   (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE
                 ^+ wshiftll
                      (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 15 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                      (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))) qm 1 ∗
   (ir rsi
            ↦ᵣ num
                 (wshiftll
                    (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                    (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)))) ∗
   virtual_pointsto γ maddr base qm qp ∗
   virtual_pointsto γ (WordImpl.wminus maddr w8_64) rbpv qm qp ∗
   virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 8))) l4 qm qp ∗
   virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 16))) va qm qp ∗
   virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 24))) fpaddr qm qp ∗
   virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32))) (*(l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE)*)rbpv32 qm qp ∗
   virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 40))) pteaddr qm qp ∗
   (PTrue -∗ wpd_def es s E (P'_walkpgdir
                      γ m lsmap paddrs base rbpv l4 maddr va fpaddr  qs qm  qp  P_frame ∨  P'_walkpgfir_none γ (*γa*) m lsmap paddrs base rbpv l4 maddr va fpaddr  qm  qp  P_frame 
                      ) ) ∗
   pte_pointsto_qm_qs_qp γ pteaddr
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
                      mvalid1 qpp1 qss1 qm ∗ 
  (* wpd_mov_reg64_ptemem64.P_gasi_id γ m lsmap paddrscurrent ∗*)
   (ir rbx ↦ᵣ num L_walk_page_table) ∗
   (ir rsp ↦ᵣ num (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48)))) ∗
 (*  (cr cr3 ↦ᵣ num cr3val) ∗*)
  (* (ir rip ↦ᵣ num currentiv) ∗*)
   (ir r11 ↦ᵣ num (wone 64)) ∗
   (*(fl rflags ↦ᵣ flg flagslistmcp) ∗ *)
   (ir rcx ↦ᵣ num (mvalid1 ^& wone 64)) ∗
   P_frame ∗
  (* gen_flag_interp_v (<[ZF:=0]> flagsmap') ∗
                   (ZF ↦f 0)*)
 pte_pointsto_qm_qs_qp γ (l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE) (l4 ^+ offset_of_vaddr_l4 va) l4eval 1 qs qm ∗
  pte_pointsto_qm_qs_qp γ
              (natToWord 64
                 (wordToNat
                    (wshiftll (wshiftll l4eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                       (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) + x * 8) ^+ natToWord 64 KERNBASE)
              (natToWord 64
                 (wordToNat
                    (wshiftll (wshiftll l4eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                       (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) + x * 8)) l3eval 1 qs qm ∗
  pte_pointsto_qm_qs_qp γ
              (natToWord 64
                 (wordToNat
                    (wshiftll (wshiftll l3eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                       (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) + x3 * 8) ^+ natToWord 64 KERNBASE)
              (natToWord 64
                 (wordToNat
                    (wshiftll (wshiftll l3eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                       (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) + x3 * 8)) l2eval 1 qs qm 
  )%I .

        iApply  ( wpd_je_rel32
                γ E (pte_exists es (*iv*))     s
                L_map_page 
                currentiv
                        
                cr3val P m flagslistmcp   ( flagsmap') 0 lsmap paddrscurrent
                 
 with
              "[Hret Hretpath]").    
        3:{
             unfold Pjmp.
        unfold Pirp.

        iFrame "Hcr3".
        unfold P.
          (*iFrame "Hflagsauth".*)
          iFrame "Hrbp".
          
          iFrame " Hrbp6432".
          iFrame "Hrbp6440 ".
          iFrame "Hrax".
          iFrame "Hrcx".
          iFrame "Hrdx".
          iFrame "Hrdi".
          iFrame "Hrbp32".
          iFrame "Hr9".
          iFrame "Hr10".
          iFrame "Hrbp8".
          iFrame "Hrbp16".
          iFrame "Hrbp24".
          iFrame "Hr8".
          iFrame "Hr11".
          iFrame "Hcrbp64".
          iFrame "Hcrbp6464".
          iFrame "Hcrbp8".
          iFrame "Hcrbp16".
          iFrame "Hcrbp24".
          iFrame "Hcrbp32".
          iFrame "Hcrbp40".
          iFrame "Hcrbp48".
          iFrame "Hcrbp56".
          (*iFrame "Hrflags".*)
          iFrame "Hrsi".
          iFrame "Hmaddr".
          iFrame "Hmaddrfrombase".
          iFrame "Hrbp8'".
          iFrame "Hrbp16'".
          iFrame "Hrbp24'".
          iFrame "Hrbp32'".
          iFrame "Hrbp40'".
          iFrame "Hpost".
          iFrame "HPframe".

      
          
          iFrame "Hrbx".
          iFrame "Hrsp".
          
          iSplitL "Hptepointsto4 Hpte4 Hpte2 Hpte3".
          {
            
            rewrite   Hpteeq2.
            rewrite Hpteeq1.
            
            iFrame  "Hptepointsto4".
            iFrame "Hpte3".
            iFrame "Hpte4".
            iFrame "Hpte2".
          }
          

          iFrame "Hrip".
          iFrame "Hrflags".
          iFrame "Hzf".
          
          iFrame "Hflagsauth".

          unfold  wpd_mov_reg64_ptemem64.P_gasi_id, wpd_jmp_je32.P_gasi_id.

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
          iDestruct "Haspace" as "[Haspace1 Haspace2]".
          iSplitL "Haspace1".
          {
            iFrame "Haspace1".
          }
          
          iFrame "Haspace2".
        }
        unfold PCodeAt.
        iDestruct  "Hreturn" as (es0 bytes0 v0) "[Hreturn Hvptsto]".
       
        iExists es0.
        iExists bytes0.
        iExists  v0.
        iFrame "Hreturn".
        iDestruct "Hvptsto" as "[HBytesAt [HPBytesAt [ Hvpointsto HPInstr]]]".
        iFrame "Hvpointsto".
        iFrame "HPInstr".
        iIntros "%".
        
          
        unfold wpd_def.
        iIntros "%".
        iIntros "[Hcr3 Hp2vpost]".
        iDestruct "Hp2vpost" as "[HP [Hrip [Hrflags [Hflagsauth [Hzf HPgasi]]]]]".
        
          iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=1]> flagsmap') ZF (DfracOwn 1)  with "Hflagsauth") as "Hzflookup".
          iSpecialize ("Hzflookup" with "Hzf").
          iDestruct "Hzflookup" as "[% [Hflagsmapauth Hflagzf]]".
          specialize (Hflagsinv (<[ZF:=1]>flagsmap')).
          specialize (Hflagsinv (<[ZF:=0]>flagsmap')).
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
      
{
      unfold wpd_def.
        iIntros "%".
        iIntros "[Hcr3 Hpost'']".
        unfold pte_exists.
        unfold Pjmpf.
        iDestruct "Hpost''" as "[HP [Hrflags [Hrip Hflags]]]".
        unfold P.
        
        iDestruct "HP" as "[Hrbp [Hv1 [Hv2 [Hrdx [Hrdi [Hv3 [Hv4 [Hv5 [Hv6 [Hv7 [Hv8[ Hv9 [Hv13[ Hv23 [ Hv33 [Hv43 [Hv35 [Hv52 [Hris [Hvv [Hee [Hee1 [Hee2 [Hee3 [Hee4 [Hee5 [HPOST [HPTE [Hrbx [Hrsp[ Hr11 [Hrcx HPframe ]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]".
        

        iDestruct "HPframe" as "[Hrbx' [Hrsp'[ Hr11' [Hrcx' [HPframe [Hpte1 [Hpte2 Hpte3]]]]]]]".

        
   
 (*Hcr3 Hrbp Hv1 Hv2 Hrdx Hrdi Hv3 Hv4 Hv5 Hv6 Hv7 Hv8 Hv9 Hv13 Hv23 Hv33 Hv43 Hv35 Hv52 Hris Hvv Hee Hee1 Hee2 Hee3 Hee4 Hee5 HPOST HPTE Hrbx Hrsp Hr11 Hrcx  Hrflags Hrip Hflags Hrbx' Hrsp' Hr11' Hrcx' HPframe *)
  

        iDestruct "Hflags" as "[Hflags HPgasi]".
        (*Hret Hretpath Hcr3 Hrbp Hv1 Hv2 Hrdx Hrdi Hv3 Hv4 Hv5 Hv6 Hv7 Hv8 Hv9 Hv13 Hv23 Hv33 Hv43 Hv35 Hv52 Hris Hvv Hee Hee1 Hee2 Hee3 Hee4 Hee5 HPOST HPTE Hrbx Hrsp Hr11 Hrcx Hrbx' Hrsp' Hr11' Hrcx' HPframe Hpte1 Hpte2 Hpte3 Hrflags Hrip Hflags HPgasi*)

        iApply (wpd_mov_reg64_vmem64_off_rx _ _ _ _ rbp _ _ _ (^~ (natToWord 32 24) ) rdx _ _ (WordImpl.wminus maddr w8_64) _ cr3val P_frame _ _  with
        "[Hret Hretpath Hrdx Hv1 Hv2   Hv3 Hv4 Hv5 Hv6 Hv7 Hv8 Hv9 Hv13 Hv23 Hv33 Hv43 Hv35 Hv52 Hris Hvv Hee Hee1 Hee2 Hee3 Hee4 Hee5 HPOST  Hrbx Hrsp Hr11 Hrcx Hrbx' Hrsp' Hr11' Hrcx'  Hpte1 Hpte2 Hpte3 Hrflags  Hflags  ]").
    3:{
      unfold wpd_mov_reg64_vmem64_off.P.
      iFrame "Hrbp".
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "HPTE".
      iFrame "HPframe".
      iFrame "Hrdi".
     unfold wpd_jmp_je32.P_gasi_id.
        unfold wpd_mov_reg64_ptemem64.P_gasi_id.
        iDestruct "HPgasi" as "[HPgasiM HPgasiA]".
        iFrame "HPgasiM".
        unfold is_addrspace_extended_id.
        
        unfold is_addrspace_extended_id_flags.
        iDestruct "HPgasiA" as "[HflagsA HPgasi]".
        iFrame "HPgasi".
    }
    2:{
      done.
    }
    iIntros "%".
    iIntros "HPostrbpmov".
    iDestruct "HPostrbpmov" as "[Hcr3 HPostrbpmov]".
    unfold   wpd_mov_reg64_vmem64_off.P'.
    iDestruct "HPostrbpmov" as "[Hrip [Hrdi [Hrbp [HPTE [HPgasi HPframe]]]]]".

    iApply (wpd_shr_reg64_imm8 _ _ _  (WordImpl.from_nat 8 12) _ _ _   _ P_frame  cr3val  with
              "[ Hret Hretpath  Hrbp Hv1 Hv2 Hrdx  Hv3 Hv4 Hv5 Hv6 Hv7 Hv8 Hv9 Hv13 Hv23 Hv33 Hv43 Hv35 Hv52 Hris Hvv Hee Hee1 Hee2 Hee3 Hee4 Hee5 HPOST HPTE Hrbx Hrsp Hr11 Hrcx Hrbx' Hrsp' Hr11' Hrcx'  Hpte1 Hpte2 Hpte3 Hrflags   HPgasi ]").
   3:{
     unfold wpd_shr_reg64_imm8.P.
     
     iFrame "Hcr3".
     iFrame "Hrdi".
     iFrame "Hflags".
     iFrame "HPframe".
     iFrame "Hrip".
     }
     2:{
       done.
     }
     iIntros "%".
     iIntros "[Hcr3 Hpost']".
     iDestruct "Hpost'" as (flagslistr8resetcomplete'') "[Hrip  [Hflags [Hrdi HPframe]]]".

       iApply (wpd_mov_reg64_vmem64_off_rx _ _ _ _ rbp _ _ _ (^~ (natToWord 32 40) ) rsi _ _ (WordImpl.wminus maddr w8_64) _ cr3val P_frame _ _  with
        "[Hret Hretpath   Hv1 Hv2 Hrdx Hrdi Hv3 Hv4 Hv5 Hv6 Hv7 Hv8 Hv9 Hv13 Hv23 Hv33 Hv43 Hv35 Hv52 Hris Hvv Hee Hee1  Hee3 Hee4 Hee5 HPOST HPTE Hrbx  Hr11 Hrcx Hrbx' Hrsp' Hr11' Hrcx'  Hpte1 Hpte2 Hpte3 Hrflags  Hflags  ]").
    3:{
      unfold wpd_mov_reg64_vmem64_off.P.
      iFrame "Hrbp".
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hrsp".
      iFrame "Hee2".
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
    iDestruct "HPostrbpmov" as "[Hrip [Hee2 [Hrbp [Hrsp [HPgasi HPframe]]]]]".




    
    iApply (wpd_mov_reg64_ptemem64_base_id
              
               _ _ _ _  _ _ _  _ _ _ _ _ _ _ P_frame cr3val   qm  qss1 qpp1 
               with "[Hret Hretpath Hrbp Hv1 Hv2 Hrdx Hrdi  Hv4 Hv5 Hv6 Hv7 Hv8 Hv9 Hv13 Hv23 Hv33 Hv43 Hv35 Hv52 Hris Hvv Hee Hee1  Hee3 Hee4 Hee5 HPOST HPTE Hrbx Hrsp Hr11  Hrbx' Hrsp' Hr11' Hrcx'  Hpte1 Hpte2 Hpte3 Hrflags  Hflags  ]").
            3:{
        unfold      wpd_mov_reg64_ptemem64.Pid.
                
        iFrame "Hcr3".
        
        iFrame "Hrip".
        iFrame "HPframe".
        iFrame "Hee2".

        iFrame "Hv3".
        iFrame "Hrcx".
        iFrame "HPgasi".


       }
       2:{
         done.
       }
       iIntros "%".
       iIntros "[Hcr3 Hpostmovreg]".
       unfold wpd_mov_reg64_ptemem64.P'id.
       iDestruct "Hpostmovreg" as "[Hrip [Hv3 [Hee2 [Hrcx [HPgasi HPframe]]]]]".

       iApply (wpd_and_reg64_imm32  _ _ _ _ _ _ _  _  cr3val  P_frame with
              "[ Hret Hretpath  Hrbp Hv1 Hv2 Hrdx  Hv3 Hv4 Hv5 Hv6 Hv7 Hv8 Hv9 Hv13 Hv23 Hv33 Hv43 Hv35 Hv52 Hris Hvv Hee Hee1 Hee2 Hee3 Hee4 Hee5 HPOST HPTE Hrbx Hrsp Hr11 Hrcx Hrbx' Hrsp' Hr11' Hrcx'  Hpte1 Hpte2 Hpte3 Hrflags   HPgasi 
        ]").
     3:{
       unfold wpd_and_reg64_imm32.P .
       iFrame "Hcr3".
       iDestruct "Hrip" as "[Hrip1 | Hrip2]".
       {
         iDestruct "Hrip1" as "[% Hrip]".
         destruct H23 as (Hrr&Hr2&Hr3&Hr4&Hr5&Hr6&Hr7&Hr8&Hr9&Hr10&Hr11&Hr12&Hr13). 
         destruct Hr6.
         done.
       }
       iDestruct "Hrip2" as "[% Hrip]".
       rename H23 into Handrip.
       iFrame "Hflags".
       iFrame "Hrip".
       iFrame "Hrdi".
       iFrame "HPframe".
     }

     
     2:{
       done.
     }
     iIntros "%". 
     iIntros "[Hcr3 Hpost']".
     unfold  wpd_and_reg64_imm32.P'.
     iDestruct "Hpost'" as (flaglistfieldrcx) "[Hrip [Hflags  [Hrdi HPframe]]]".

      iApply (wpd_shl_reg64_imm8  _ _ _ _ _ _ _ _  P_frame  cr3val  with
              "[Hret Hretpath  Hrbp Hv1 Hv2 Hrdx  Hv3 Hv4 Hv5 Hv6 Hv7 Hv8 Hv9 Hv13 Hv23 Hv33 Hv43 Hv35 Hv52 Hris Hvv Hee Hee1 Hee2 Hee3 Hee4 Hee5 HPOST HPTE Hrbx Hrsp Hr11 Hrcx Hrbx' Hrsp' Hr11' Hrcx'  Hpte1 Hpte2 Hpte3 Hrflags   HPgasi]").
   3:{
     unfold wpd_shl_reg64_imm8.P.
     iFrame "Hflags".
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
     
     iDestruct "Hpost'" as (flaglistr8reset''') "[Hrip [Hflags [Hrdi  HPframe]]]".

      iApply (wpd_and_reg64_imm32  _ _ _ _ _ _ _  _  cr3val  P_frame with
              "[Hret Hretpath  Hrbp Hv1 Hv2 Hrdx Hrdi  Hv4 Hv5 Hv6 Hv7 Hv8 Hv9 Hv13 Hv23 Hv33 Hv43 Hv35 Hv52 Hris Hvv Hee Hee1 Hee2 Hee3 Hee4 Hee5 HPOST HPTE Hrbx Hrsp Hr11 Hrcx Hrbx' Hrsp' Hr11' Hrcx'  Hpte1 Hpte2 Hpte3 Hrflags  HPgasi 
        ]").
     3:{
       unfold wpd_and_reg64_imm32.P .
       iFrame "Hcr3".
       iFrame "Hrip".
       iFrame "Hflags".
       iFrame "Hv3".
       iFrame "HPframe".

     }

     
     2:{
       done.
     }
     iIntros "%". 
     iIntros "[Hcr3 Hpost']".
     unfold  wpd_and_reg64_imm32.P'.
     iDestruct "Hpost'" as (flaglistfieldrcx') "[Hrip [Hflags  [Hv3 HPframe]]]".
     

       iApply (wpd_or_reg64_reg64  _ _ _ _ _ _ _  _ _  cr3val  P_frame with
              "[Hret Hretpath  Hrbp Hv1 Hv2 Hrdx   Hv4 Hv5 Hv6 Hv7 Hv8 Hv9 Hv13 Hv23 Hv33 Hv43 Hv35 Hv52 Hris Hvv Hee Hee1 Hee2 Hee3 Hee4 Hee5 HPOST HPTE Hrbx Hrsp Hr11 Hrcx Hrbx' Hrsp' Hr11' Hrcx'  Hpte1 Hpte2 Hpte3 Hrflags   HPgasi ]").
     3:{
       unfold wpd_or_reg64_imm32.P .
       iFrame "Hcr3".
       iFrame "Hrip".
       iFrame "Hflags".
       iFrame "Hv3".
       iFrame "Hrdi".
       iFrame "HPframe".
       
     }
     
     2:{
       done.
     }
     iIntros "%". 
     iIntros "[Hcr3 Hpost']".
     unfold wpd_or_reg64_reg64.P'.
     iDestruct "Hpost'" as (flaglistfieldorrcx'') "[Hrip [ Hrdi [Hflags [Hv3 HPframe]]]]".
     
        
       (*Hv1 Hv2 Hrdx Hv3 Hv4 Hv5 Hv6 Hv7 Hv8 Hv9 Hv13 Hv23 Hv33 Hv43 Hv35 Hv52 Hris Hvv Hee Hee1 Hee2 Hee3 Hee4 Hee5 HPOST Hrcx Hrbx Hrsp Hr11 Hrflags Hflags Hrbx' Hrsp' Hr11' Hrcx' Hcr3 Hrip Hrdi Hrbp HPTE HPgasi HPframe*)

     
     
  iApply (wpd_mov_ptemem64_reg64_base_q_qs _ _ _ _ _  _ _  _ _ _ _  _ _  _ cr3val _ _ _  P_frame with
        "[Hret Hretpath  Hrbp Hv1 Hv2 Hrdx Hrdi  Hv4 Hv5 Hv6 Hv7 Hv8 Hv9 Hv13 Hv23 Hv33 Hv43 Hv35 Hv52 Hris Hvv Hee Hee1  Hee3 Hee4 Hee5 HPOST HPTE Hrbx Hrsp Hr11  Hrbx' Hrsp' Hr11' Hrcx'  Hpte1 Hpte2 Hpte3 Hrflags  Hflags ]").
    3:{
      unfold wpd_mov_ptemem64_reg64_base.P.
      iFrame "Hcr3".
      iFrame "Hrip".
      iFrame "Hee2".
      
      iFrame "Hv3".
      
      iFrame "HPframe".
      iFrame "HPgasi".
      rewrite H17.
      iFrame "Hrcx".  
    }
    2:{
      done.
    }
    iIntros "%".
    iIntros "HPostrbpmov".
    iDestruct "HPostrbpmov" as "[Hcr3 HPostrbpmov]".
    unfold   wpd_mov_reg64_vmem64_off.P'.
    unfold P'_qs.
    
    iDestruct "HPostrbpmov" as "[Hrip [Hv3 Hee2]]".
    iDestruct "Hee2" as "[Hee2 [Hrcx  [HPgasi HPframe ]]]".

    (*Hv1 Hv2 Hv3 Hv4 Hv5 Hv6 Hv7 Hv8 Hv9 Hv13 Hv23 Hv33 Hv43 Hv35 Hv52 Hris Hvv Hee Hee1 Hee2 Hee3 Hee4 Hee5 HPOST Hrbx Hrsp Hr11 Hrflags Hflags Hrbx' Hrsp' Hr11' Hrcx' Hrbp HPTE Hcr3 Hrip Hrdx'' Hrax'' Hpteptsto'' HPGasi HPframe*)

    
     iApply (wpd_add_reg64_imm32 _ _ _ _ _ _ _ _  cr3val P_frame with "[Hret Hretpath  Hrbp Hv1 Hv2 Hrdx Hrdi Hv3 Hv4 Hv5 Hv6 Hv7 Hv8 Hv9 Hv13 Hv23 Hv33 Hv43 Hv35 Hv52 Hris Hvv Hee Hee1 Hee2 Hee3 Hee4 Hee5 HPOST HPTE Hrbx Hrsp Hr11 Hrcx Hrbx'  Hr11' Hrcx' Hpte1 Hpte2 Hpte3 Hrflags  HPgasi ]").
    3:{
      unfold wpd_add_reg64_imm32.P.
      iFrame "Hcr3".
      iFrame "Hflags".
      iFrame "Hrsp'".
      iFrame "HPframe".
      
      iDestruct "Hrip" as "[Hrip1 | Hrip2]".
      
      2:{
        iDestruct "Hrip2" as "[% Hrip]".
        
        destruct H28 as (Hrr&Hr2&Hr3&Hr4&Hr5&Hr6&Hr7&Hr8&Hr9&Hr10&Hr11&Hr12&Hr13).
        destruct Hr6.
        
        done.
      }
      iDestruct "Hrip1" as "[% Hrip]".
      
      
      iFrame "Hrip".
      
    }
    2:{
      done.
    }

    iIntros "%".
    
    iIntros "[Hcr3 Hpostaddrsp]".
    unfold wpd_add_reg64_imm32.P'.
    iDestruct "Hpostaddrsp" as (flagslistpost) "Hpostaddrsp".
    iDestruct "Hpostaddrsp" as "[Hrip'' Hrest'']".
    iDestruct "Hrest''" as "[Hrflags'' Hrest'']".
    iDestruct "Hrest''" as "[Hrest1' HPframe''']".
    
   iDestruct "Hrest1'" as (wbb bbb) "Hrrest".    
    
    iAssert (⌜∀ (paddr offset w : word 64) (b : bool),
                 NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w, b) → w = paddr ^+ offset⌝)%I as "%" ; first by auto.
     specialize (H29 (maddr ^- w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48)))
                   (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))
                   wbb bbb ).
     iDestruct "Hrrest" as "[% Hresst]".
    specialize (H29 H30).
    rewrite H29.

    (*
Hret Hretpath Hrbp Hv1 Hv2 Hrdx Hrdi Hv3 Hv4 Hv5 Hv6 Hv7 Hv8 Hv9 Hv13 Hv23 Hv33 Hv43 Hv35 Hv52 Hris Hvv Hee Hee1 Hee2 Hee3 Hee4 Hee5 HPOST HPTE Hrbx Hrsp Hr11 Hrcx Hrbx' Hr11' Hrcx' Hpte1 Hpte2 Hpte3 Hrflags HPgasi Hcr3 Hrip'' Hrflags'' Hresst HPframe'''


     *)
    
         iApply (wpd_pop_reg64 γ _ _ _ _ _ _  _ _ _ _ _  P_frame  _ _ with
                  "[Hret Hretpath  Hv1 Hv2 Hrdx Hrdi Hv3 Hv4 Hv5 Hv6 Hv7 Hv8 Hv9 Hv13 Hv23 Hv33 Hv43 Hv35 Hv52 Hris Hvv Hee Hee1 Hee2 Hee3  Hee5 HPOST HPTE Hrbx Hrsp Hr11 Hrcx Hrbx' Hr11' Hrcx' Hpte1 Hpte2 Hpte3 Hrflags  Hrflags'' ]").
         3:{
           unfold  wpd_pop_reg64.P.
           iFrame "Hrip''".
           iFrame "HPframe'''".
           iFrame "Hresst".
           iFrame "HPgasi".
           iFrame "Hcr3".
           iFrame "Hrbp".
           iEval (unfold VirtMemImpl.address_minus ; unfold WordImpl.wminus ;simpl ) in "Hee4".
           assert(  
               maddr ^- w8_64 = 
                 (maddr ^- w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))
                    ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))).
             {
                 rewrite <- Radd_assoc; try apply wring.
                 rewrite (@Radd_comm _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
                 rewrite (@Ropp_def _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
                 rewrite (@Radd_0_l _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
                 reflexivity.
             }
             
               rewrite  <-  H31.
           iFrame "Hee4".
           
         }
         2:{
           done.
         }
         iIntros "%".
         iIntros "[Hcr3 Hpopped]".
         unfold P'.
         iDestruct  "Hpopped" as "[Hrippopped [Hrbppopped [Hrsppopped [Hfromaddrpopped [HPgasi HPframe]]]]]".


         
        iEval (unfold VirtMemImpl.address_minus ;unfold VirtMemImpl.address_plus ; unfold WordImpl.wplus;simpl) in "Hrsp".

        (*
  Hret Hretpath Hv1 Hv2 Hrdx Hrdi Hv3 Hv4 Hv5 Hv6 Hv7 Hv8 Hv9 Hv13 Hv23 Hv33 Hv43 Hv35 Hv52 Hris Hvv Hee Hee1 Hee2 Hee3 Hee5 HPOST HPTE Hrbx Hrsp Hr11 Hrcx Hrbx' Hr11' Hrcx' Hpte1 Hpte2 Hpte3 Hrflags Hrflags'' Hcr3 Hrippopped Hrbppopped Hrsppopped Hfromaddrpopped HPgasi HPframe


         *)

        
        
         iApply (wpd_ret γ  _ _ _ PTrue _ _ _  _ _ _ P_frame cr3val _ with
                  "[ Hretpath Hv1 Hv2 Hrdx Hrdi Hv3 Hv4 Hv5 Hv6 Hv7 Hv8 Hv9 Hv13 Hv23 Hv33 Hv43 Hv35 Hv52 Hris Hvv Hee Hee1 Hee2  Hee5 HPOST HPTE Hrbx Hrsp Hr11 Hrcx Hrbx' Hr11' Hrcx' Hpte1 Hpte2 Hpte3 Hrflags Hrflags''  Hrbppopped  Hfromaddrpopped  
]").
         3:{
           
           unfold wpd_ret.P.

           iFrame "Hcr3".
           iFrame "HPgasi".
           iFrame "HPframe".
           iFrame "Hrippopped".
           iFrame " Hrsppopped".
           iFrame "Hret".

           assert ( maddr = (maddr ^- w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48)) ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 48) ^+ w8_64)).
           {
              intros.
              rewrite cancellation64'.
              rewrite cancellation64'.
              reflexivity.
           }
           rewrite <- H32.
           iFrame "Hee3".
         }
         2:{
          done.
         }
         iIntros "%".
         iIntros "[Hcr3 Hpostret]".
         unfold wpd_ret.P'.
         iDestruct "Hpostret" as "[% [Hripret [Hrspret [Hireturnret [HPgasiret HPframeret]]]]]".

         subst paddrscurrent.
         iApply "Hr11".
         {
           
           done.
         }
         {
           done.
         }
         iFrame "Hcr3".
         unfold P'_walkpgdir.
         iLeft.
         iExists  pteaddr ,l4eval, l3eval, l2eval,    mvalid1 ,qss1.
         iExists l4entrypointer', x ,x3 ,rbp48vpost2 ,rbp56vpost2  ,r9vpost2 ,rbp16vpost2, rbpv32.
           iExists rbp32vpost2, rbp8vpost2 ,r8vpost2 ,rbp24vpost2 ,flagsmap',  flagslistmcp, flagslistpost.



         iFrame "HPframeret".
         iFrame "HPgasiret".
         

         iFrame "Hrcx".

         iFrame "Hv1" .
         iFrame "Hv2" .
         iFrame "Hv3". 
         iFrame "Hv4" .
         
         
         iFrame "Hv6" .
         iFrame "Hv7" .
         iFrame "Hrdx".
         iFrame "Hrdi".
         iFrame "Hv5".
         iFrame "Hv8" .
         iFrame "Hv9" .
         iFrame "Hv13".
         iFrame "Hv23".
         iFrame "Hv33".
         iFrame "Hv43".
         iFrame "Hv35".
         iFrame "Hv52".
         iFrame "Hris".
         iFrame "Hvv".
         iFrame "Hee".
         iFrame "Hee1". 
         iFrame "Hee2" .
         iFrame  "Hee5" .
         iFrame  "HPOST".
         iFrame  "Hrbx" .
         iFrame  "Hrsp" .
         iFrame  "Hrflags".
         iFrame  "Hrbx'".
         iFrame "Hr11'".
         iFrame "Hrcx'".
         iFrame "HPTE" .
         iFrame "Hpte1". 
         iFrame "Hpte2" .
         iFrame "Hpte3".
         iFrame "Hrflags''". 
         iFrame "Hrbppopped". 
         iFrame "Hfromaddrpopped". 
         iFrame "Hripret".
         iFrame "Hrspret".
         iFrame "Hireturnret".
         
}
   }
   
   iDestruct "Hzfset" as "[% [% [Hflagsauth Hzf ]]]".
   rename H15 into Hcmpcond.
   rename H16 into Hzflookup.
   
   iDestruct (exploit_flag_mapsto_non_drop_v (<[ZF:=1]> flagsmap') ZF (DfracOwn 1) 1 with "Hflagsauth") as "Hzflookup".
   iSpecialize ("Hzflookup" with "Hzf").
   iDestruct "Hzflookup" as "[% [Hflagsauth Hzf]]".
   rename H15 into Hzflookup'.
   
   (** *zero flag is set *)
   set halfqp := (qm/2)%Qp.
   set dfrachalf := (DfracOwn halfqp).
   
   
   
   
   
   set paddrscurrent :=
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
                    (delete (l4 ^+ offset_of_vaddr_l4 va) (delete l4entrypointer' paddrs))))))).
   
   set currentiv := (WordImpl.wplus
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
                                                        (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 11))
                                         (WordImpl.from_nat 64 11) ^+ WordImpl.from_nat 64 2)
                                      WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1) (WordImpl.from_nat 64 7))
                                (WordImpl.from_nat 64 7)) (WordImpl.from_nat 64 3)) (WordImpl.from_nat 64 3)) (WordImpl.from_nat 64 3)).
   
   iDestruct "Hpteeq2" as "%".
   rename H15 into Hpteeq2.
   iDestruct "Hpteeq1" as "%".
   rename H15 into Hpteeq1.
   iDestruct "Hpteeq3" as "%".
   rename H15 into Hpteeq3.
   iDestruct "Hpteeq4" as "%".
   rename H15 into Hpteeq4.
   
   
   set P :=
     ( (ir rbp ↦ᵣ num (WordImpl.wminus maddr w8_64)) ∗
         virtual_pointsto γ
         (WordImpl.wminus
            (WordImpl.wminus
               (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
               ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (WordImpl.from_nat 32 8))) rbp48vpost2 qm 1 ∗
         virtual_pointsto γ
         (WordImpl.wminus
            (WordImpl.wminus
               (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
               ^+ ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16))) rbp56vpost2 qm 1 ∗
         (ir rax ↦ᵣ num pteaddr) ∗
         (ir rdx ↦ᵣ num pteaddr) ∗ 
         (ir rdi ↦ᵣ num rdivpost2) ∗
         virtual_pointsto γ
         (WordImpl.wminus
            (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
            ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32))) rbp32vpost2 qm 1 ∗
         (ir r9 ↦ᵣ num r9vpost2) ∗
         (ir r10 ↦ᵣ num (wzero 64)) ∗
         virtual_pointsto γ
         (WordImpl.wminus
            (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
            ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 8))) rbp8vpost2 qm 1 ∗
         virtual_pointsto γ
         (WordImpl.wminus
            (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
            ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 16))) rbp16vpost2 qm 1 ∗
         virtual_pointsto γ
         (WordImpl.wminus
            (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))) w8_64
            ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 24))) rbp24vpost2 qm 1 ∗
         (ir r8 ↦ᵣ num r8vpost2) ∗
         virtual_pointsto γ
         (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64)))
         (wshiftll (wshiftll l2eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
            (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) qm 1 ∗
         virtual_pointsto γ
         (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 64))
            ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 64)) (WordImpl.wminus maddr w8_64) qm 1 ∗
         virtual_pointsto γ
         (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 8))) l4 qm 1 ∗
         virtual_pointsto γ
         (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16))) va qm 1
         ∗
         virtual_pointsto γ
         (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 24)))
         (l4
            ^+ wshiftll
            (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 39 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
            (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))) qm 1 ∗
         virtual_pointsto γ
         (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32)))
         (wshiftll (wshiftll l4eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
            (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) qm 1 ∗
         virtual_pointsto γ
         (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 40)))
         (wshiftll (wshiftll l4eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
            (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE
            ^+ wshiftll
            (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 30 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
            (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))) qm 1 ∗
         virtual_pointsto γ
         (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ ( WordImpl.concat (WordImpl.zero 32)  (natToWord 32 48)))
         (wshiftll (wshiftll l3eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
            (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) qm 1 ∗
         virtual_pointsto γ
         (WordImpl.wminus (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))) w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 56)))
         (wshiftll (wshiftll l3eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
            (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE
            ^+ wshiftll
            (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 15 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
            (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))) qm 1 ∗
         (ir rsi
            ↦ᵣ num
            (wshiftll
               (wshiftll va (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
               (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)))) ∗
         virtual_pointsto γ maddr base qm qp ∗
         virtual_pointsto γ (WordImpl.wminus maddr w8_64) rbpv qm qp ∗
         virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 8))) l4 qm qp ∗
         virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 16))) va qm qp ∗
         virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 24))) fpaddr qm qp ∗
         virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 32))) rbpv32 qm qp ∗
         virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32)  (natToWord 32 40))) pteaddr qm qp ∗
         (PTrue -∗ wpd_def es s E (P'_walkpgdir
                                     γ m lsmap paddrs base rbpv l4 maddr va fpaddr  qs qm  qp  P_frame ∨  P'_walkpgfir_none γ (*γa*) m lsmap paddrs base rbpv l4 maddr va fpaddr  qm  qp  P_frame 
         )) ∗
         pte_pointsto_qm_qs_qp γ pteaddr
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
         mvalid1 qpp1 qss1 qm ∗
         (* wpd_mov_reg64_ptemem64.P_gasi_id γ m lsmap paddrscurrent ∗*)
         (ir rbx ↦ᵣ num L_walk_page_table) ∗
         (ir rsp ↦ᵣ num (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48)))) ∗
         (*  (cr cr3 ↦ᵣ num cr3val) ∗*)
         (* (ir rip ↦ᵣ num currentiv) ∗*)
         (ir r11 ↦ᵣ num (wone 64)) ∗
         (*(fl rflags ↦ᵣ flg flagslistmcp) ∗ *)
         (ir rcx ↦ᵣ num (mvalid1 ^& wone 64)) ∗
         P_frame ∗
         (* gen_flag_interp_v (<[ZF:=0]> flagsmap') ∗
                   (ZF ↦f      0)*)
         
         pte_pointsto_qm_qs_qp γ (l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE) (l4 ^+ offset_of_vaddr_l4 va) l4eval 1 qs qm ∗
         pte_pointsto_qm_qs_qp γ
         (natToWord 64
            (wordToNat
               (wshiftll (wshiftll l4eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                  (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) + x * 8) ^+ natToWord 64 KERNBASE)
         (natToWord 64
            (wordToNat
               (wshiftll (wshiftll l4eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                  (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) + x * 8)) l3eval 1 qs qm ∗
         pte_pointsto_qm_qs_qp γ
         (natToWord 64
            (wordToNat
               (wshiftll (wshiftll l3eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                  (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) + x3 * 8) ^+ natToWord 64 KERNBASE)
         (natToWord 64
            (wordToNat
               (wshiftll (wshiftll l3eval (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                  (WordImpl.concat (WordImpl.zero 56) (natToWord 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^+ natToWord 64 KERNBASE) + x3 * 8)) l2eval 1 qs qm 
     )%I .
   
   
   iApply  ( wpd_je_rel32
                γ E (pte_exists es) s
                L_map_page 
                currentiv                        
                cr3val P m flagslistmcp   ( flagsmap') 1 lsmap paddrscurrent
                 
 with
              "[Hret  ]").    
        3:{
             unfold Pjmp.
        unfold Pirp.

        iFrame "Hcr3".
        unfold P.
          (*iFrame "Hflagsauth".*)
          iFrame "Hrbp".
          
          iFrame " Hrbp6432".
          iFrame "Hrbp6440 ".
          iFrame "Hrax".
          iFrame "Hrcx".
          iFrame "Hrdx".
          iFrame "Hrdi".
          iFrame "Hrbp32".
          iFrame "Hr9".
          iFrame "Hr10".
          iFrame "Hrbp8".
          iFrame "Hrbp16".
          iFrame "Hrbp24".
          iFrame "Hr8".
          iFrame "Hr11".
          iFrame "Hcrbp64".
          iFrame "Hcrbp6464".
          iFrame "Hcrbp8".
          iFrame "Hcrbp16".
          iFrame "Hcrbp24".
          iFrame "Hcrbp32".
          iFrame "Hcrbp40".
          iFrame "Hcrbp48".
          iFrame "Hcrbp56".
          (*iFrame "Hrflags".*)
          iFrame "Hrsi".
          iFrame "Hmaddr".
          iFrame "Hmaddrfrombase".
          iFrame "Hrbp8'".
          iFrame "Hrbp16'".
          iFrame "Hrbp24'".
          iFrame "Hrbp32'".
          iFrame "Hrbp40'".
          iFrame "Hpost".
          iFrame "HPframe".

             iSplitL "Hptepointsto4 Hpte4 Hpte2 Hpte3 Hrbx Hrsp".
          {
            
            rewrite   Hpteeq2.
            rewrite Hpteeq1.
            
            iFrame  "Hptepointsto4".
            iFrame "Hpte3".
            iFrame "Hpte4".
            iFrame "Hpte2".
            iFrame "Hrbx".
              iFrame "Hrsp".
          }
          
     
          
          iFrame "Hrip".
          iFrame "Hrflags".
          iFrame "Hzf".
          
          iFrame "Hflagsauth".

          unfold  wpd_mov_reg64_ptemem64.P_gasi_id, wpd_jmp_je32.P_gasi_id.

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
          iDestruct "Haspace" as "[Haspace1 Haspace2]".
          iSplitL "Haspace1".
          {
            iFrame "Haspace1".
          }
          
          iFrame "Haspace2".
        }
        unfold PCodeAt.
        
        iDestruct  "Hretpath" as ( bytes0 v0) "[Hretpath  Hvptstoretpath]".
       
        iExists (return_just es ).
        iExists bytes0.
        iExists  v0.
        iFrame "Hretpath".
        

        iDestruct "Hvptstoretpath" as "[HPBytesAtPath [HPinstr HPvpt] ]".

        
        iFrame "HPinstr".
        iFrame "HPvpt".
        iIntros "%".
        
          
        unfold wpd_def.
            
          iIntros "%".
          iIntros "[Hcr3 Hp2vpost]".
          iDestruct "Hp2vpost" as "[HP [Hrip [Hrflags [Hflagsauth [Hzf HPgasi]]]]]".          

          iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=1]> flagsmap') ZF (DfracOwn 1) 1 with "Hflagsauth") as "Hzflookup".
          iSpecialize ("Hzflookup" with "Hzf").
          iDestruct "Hzflookup" as "[% [Hflagsmapauth Hflagzf]]".
          specialize (Hflagsinv (<[ZF:=1]>flagsmap')).
          specialize (Hflagsinv (<[ZF:=0]>flagsmap')).
          specialize (Hflagsinv flagslistmcp).
          specialize (Hflagsinv ZF).

            destruct Hflagsinv as (Hflagsinvtrue & Hflagsinvfalse).
        
          

        
        assert( flags_set_contains flagslistmcp ZF = true) as Hcontainstrue.
        {
          apply Hflagsinvtrue.
          done.
        }
       
        unfold return_just.
       (*Hreturn HPBytesAtPath Hcheckpresent Hcr3 HP: (ir rip ↦ᵣ num (WordImpl.wplus currentiv (sign_extend_to L_map_page 64 le_32_64 le_1_32))) cr3val
 Hrflags 
  HPgasi
  Hflagsmapauth"
                      "Hflagzf*)
  iDestruct "HP" as "[Hrbp [Hv1 [Hv2 [Hrdx [Hrdi [Hv3 [Hv4 [Hv5 [Hv6 [Hv7 [Hv8[ Hv9 [Hv13[ Hv23 [ Hv33 [Hv43 [Hv35 [Hv52 [Hris [Hvv [Hee [Hee1 [Hee2 [Hee3 [Hee4 [Hee5 [HPOST [HPTE [Hrbx [Hrsp[ Hr11[ Hrcx HPframe]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]".

    (* Hrbx' Hrsp' Hr11' Hrcx' Hreturn HPBytesAtPath Hcheckpresent Hcr3 Hrbp Hv1 Hv2 Hrdx Hrdi Hv3 Hv4 Hv5 Hv6 Hv7 Hv8 Hv9 Hv13 Hv23 Hv33 Hv43 Hv35 Hv52 Hris Hvv Hee Hee1 Hee2 Hee3 Hee4 Hee5 HPOST HPTE Hrbx Hrsp Hr11 Hrcx HPframe Hrip Hrflags HPgasi Hflagsmapauth Hflagzf*)

  iDestruct "HPframe" as "[Hrbx' [Hrsp'[ Hr11' [Hrcx' [HPframe [Hpte1 [Hpte2 Hpte3]]]]]]]".

        iApply (wpd_add_reg64_imm32 _ _ _ _ _ _ _ _  cr3val P_frame with
                 "[Hrbx'  Hr11' Hrcx' Hreturn HPBytesAtPath Hcheckpresent  Hrbp Hv1 Hv2 Hrdx Hrdi Hv3 Hv4 Hv5 Hv6 Hv7 Hv8 Hv9 Hv13 Hv23 Hv33 Hv43 Hv35 Hv52 Hris Hvv Hee Hee1 Hee2 Hee3 Hee4 Hee5 HPOST HPTE Hrbx Hrsp Hr11 Hrcx    HPgasi Hflagsmapauth Hflagzf Hpte1 Hpte2 Hpte3]").
    3:{
      unfold wpd_add_reg64_imm32.P.
      iFrame "Hcr3".
      iFrame "Hrflags".
      iFrame "Hrsp'".
      iFrame "Hrip".
      
      iFrame "HPframe".
      
      }
    2:{
      done.
    }

    iIntros "%".
    
    iIntros "[Hcr3 Hpostaddrsp]".
    unfold wpd_add_reg64_imm32.P'.
    iDestruct "Hpostaddrsp" as (flagslistpost) "Hpostaddrsp".
    iDestruct "Hpostaddrsp" as "[Hrip'' Hrest'']".
    iDestruct "Hrest''" as "[Hrflags'' Hrest'']".
    iDestruct "Hrest''" as "[Hrest1' HPframe''']".
    
   iDestruct "Hrest1'" as (wbb bbb) "Hrrest".    
    
    iAssert (⌜∀ (paddr offset w : word 64) (b : bool),
                 NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w, b) → w = paddr ^+ offset⌝)%I as "%" ; first by auto.
     specialize (H19 (maddr ^- w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48)))
                   (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))
                   wbb bbb ).
     iDestruct "Hrrest" as "[% Hresst]".
    specialize (H19 H20).
    rewrite H19.

    (*

 Hrbx' Hr11' Hrcx' Hreturn HPBytesAtPath Hcheckpresent Hrbp Hv1 Hv2 Hrdx Hrdi Hv3 Hv4 Hv5 Hv6 Hv7 Hv8 Hv9 Hv13 Hv23 Hv33 Hv43 Hv35 Hv52 Hris Hvv Hee Hee1 Hee2 Hee3 Hee4 Hee5 HPOST HPTE Hrbx Hrsp Hr11 Hrcx HPgasi Hflagsmapauth Hflagzf Hcr3 Hrip'' Hrflags'' Hresst HPframe'''

     *)

    
    iApply (wpd_pop_reg64 γ _ _ _ _ _ _  _ _ _ _ _  P_frame  _ _ with               
                  "[Hpte1 Hpte2 Hpte3 Hrbx' Hr11' Hrcx' Hreturn HPBytesAtPath Hcheckpresent  Hv1 Hv2 Hrdx Hrdi Hv3 Hv4 Hv5 Hv6 Hv7 Hv8 Hv9 Hv13 Hv23 Hv33 Hv43 Hv35 Hv52 Hris Hvv  Hee1 Hee2 Hee3 Hee Hee5 HPOST HPTE Hrbx Hrsp Hr11 Hrcx  Hflagsmapauth Hflagzf  Hrflags'' 
]").
         3:{
           unfold  wpd_pop_reg64.P.
           iFrame "Hrip''".
           iFrame "HPframe'''".
           iFrame "Hresst".
           iFrame "Hcr3".
           iFrame "Hrbp".
           iSplitL "Hee4".
           {
             
           iEval (unfold VirtMemImpl.address_minus ; unfold WordImpl.wminus ;simpl ) in "Hee4".
           assert(  
               maddr ^- w8_64 = 
                 (maddr ^- w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))
                    ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 48))).
             {
                 rewrite <- Radd_assoc; try apply wring.
                 rewrite (@Radd_comm _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
                 rewrite (@Ropp_def _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
                 rewrite (@Radd_0_l _ (wzero 64) (wone 64)(wplus (sz:=64)) (wmult (sz:=64)) (wminus (sz:=64)) (^~ (sz:=64)) eq (wring 64)).
                 reflexivity.
             }
             
               rewrite  <-  H21.
           iFrame "Hee4".
           
           }
           unfold  wpd_mov_reg64_ptemem64.P_gasi_id, wpd_jmp_je32.P_gasi_id.
           unfold P_gasi_id.


          iDestruct "HPgasi" as "[Hgasiauthsmap Haspace]".
          iFrame "Hgasiauthsmap".
          unfold  is_addrspace_extended_id_flags.
          unfold is_addrspace_extended_id.
          
          iDestruct "Haspace" as "[Haspace1 [Haspace2 Hapickup]]".
          iSplitL "Haspace2".
          {
            iFrame "Haspace2".
          }
          
          iFrame "Hapickup".
         }
         2:{
           done.
         }
         iIntros "%".
         iIntros "[Hcr3 Hpopped]".
         unfold P'.
         iDestruct  "Hpopped" as "[Hrippopped [Hrbppopped [Hrsppopped [Hfromaddrpopped [HPgasi HPframe]]]]]".


         
        iEval (unfold VirtMemImpl.address_minus ;unfold VirtMemImpl.address_plus ; unfold WordImpl.wplus;simpl) in "Hrsp".

        (*
          Hrbx' Hr11' Hrcx' Hreturn HPBytesAtPath Hcheckpresent Hv1 Hv2 Hrdx Hrdi Hv3 Hv4 Hv5 Hv6 Hv7 Hv8 Hv9 Hv13 Hv23 Hv33 Hv43 Hv35 Hv52 Hris Hvv Hee1 Hee2 Hee3 Hee Hee5 HPOST HPTE Hrbx Hrsp Hr11 Hrcx Hflagsmapauth Hflagzf Hrflags'' Hcr3 Hrippopped Hrbppopped Hrsppopped Hfromaddrpopped HPgasi HPframe


         *)

        
          
        
         iApply (wpd_ret γ  _ _ _ PTrue _ _ _  _ _ _ P_frame cr3val _ with
                  "[Hpte1 Hpte2 Hpte3 Hrbx' Hr11' Hrcx'   HPBytesAtPath Hcheckpresent Hv1 Hv2 Hrdx Hrdi Hv3 Hv4 Hv5 Hv6 Hv7 Hv8 Hv9 Hv13 Hv23 Hv33 Hv43 Hv35 Hv52 Hris Hvv Hee1 Hee2  Hee Hee5 HPOST HPTE Hrbx Hrsp Hr11 Hrcx Hflagsmapauth Hflagzf Hrflags''   Hrbppopped  Hfromaddrpopped    ]").
         3:{
           
           unfold wpd_ret.P.

           iFrame "Hcr3".
           iFrame "HPgasi".
           iFrame "HPframe".
           iFrame "Hrippopped".
           iFrame " Hrsppopped".

           assert ( maddr = (maddr ^- w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 48)) ^+ WordImpl.concat (WordImpl.zero 32) (natToWord 32 48) ^+ w8_64)).
           {
              intros.
              rewrite cancellation64'.
              rewrite cancellation64'.
              reflexivity.
           }
           rewrite <- H22.
           iFrame "Hee3".
           iDestruct  "Hreturn" as (esrr bsrr vsrr) "[Hreturn [Hbyteat [Hpinstrat Hvptr]]]".
           iExists esrr, bsrr, vsrr.
           iFrame "Hreturn".
           iFrame "Hpinstrat".
           iFrame "Hbyteat".
         }
         2:{
          done.
         }
         iIntros "%".
         iIntros "[Hcr3 Hpostret]".
         unfold wpd_ret.P'.
         iDestruct "Hpostret" as "[% [Hripret [Hrspret [Hireturnret [HPgasiret HPframeret]]]]]".

         subst paddrscurrent.

         iApply "Hr11"; try done.
         iFrame "Hcr3".
         iRight.
         unfold P'_walkpgfir_none.
         iExists pteaddr, l4eval, l3eval ,l2eval  ,  mvalid1, qpp1, qss1 ,l4entrypointer' .
         iExists x, x3, rbp48vpost2, rbp56vpost2 ,  rdivpost2 ,r9vpost2.
         iExists rbp16vpost2, rbp32vpost2, rbpv32.
         iExists rbp8vpost2, r8vpost2 ,rbp24vpost2, pteaddr ,flagsmap', flagslistpost.
         
   iFrame        "Hrbx'" .
   iFrame "Hr11'" .
   iFrame "Hrcx'".

   iFrame "Hcheckpresent" .
   iFrame "Hv1".
   iFrame "Hv2" .
   iFrame "Hrdx" .
   iFrame "Hrdi".
   iFrame "Hv3" .
   iFrame "Hv4" .
   iFrame "Hv5" .
   iFrame "Hv6" .
   iFrame "Hv7" .
   iFrame "Hv8" .
   iFrame "Hv9".
   iFrame "Hv23" .
   iFrame "Hv33" .
   iFrame "Hv43".
   iFrame "Hv35" .
   iFrame "Hv52" .
   iFrame "Hris" .
   iFrame "Hvv" .
   iFrame "Hee1" .
   iFrame "Hee2" .
   iFrame "Hee".
   iFrame "Hee5" .
   iFrame "HPOST" .
   iFrame "HPTE" .
   iFrame "Hrbx" .
   iFrame "Hrsp" .
   iFrame "Hrcx" .
   iFrame "Hflagsmapauth" .
   iFrame "Hflagzf" .
   iFrame "Hrflags''" .
   iFrame "Hrbppopped" .
   iFrame "Hfromaddrpopped".
   iFrame "Hripret".
   iFrame "Hrspret".
   iFrame "Hireturnret" .
   iFrame "HPgasiret".
   iFrame "HPframeret"      .
   iFrame "Hv13".
   }
   2:{
        done.
   }
   {

     

     unfold wpd_def.
     iIntros "%".
     iIntros "[Hcr3 Hjmpf]".
     unfold Pjmpf.
     iDestruct "Hjmpf" as "[HP [Hflags  Hrest]]".
     iDestruct "Hflags" as "[Hflags [Hzf %]]".
     
     iDestruct (exploit_flag_mapsto_non_drop_v  (<[ZF:=0]> flagsmap') ZF (DfracOwn 1) 0 with "Hflags") as "Hzflookup".
     iSpecialize ("Hzflookup" with "Hzf").
     iDestruct "Hzflookup" as "[% [Hflagsmapauth Hflagzf]]".
     specialize (Hflagsinv (<[ZF:=1]>flagsmap')).
     specialize (Hflagsinv (<[ZF:=0]>flagsmap')).
     specialize (Hflagsinv flagslistmcp).
     specialize (Hflagsinv ZF).
     
     destruct Hflagsinv as (Hflagsinvtrue & Hflagsinvfalse).
     
     
     assert( flags_set_contains flagslistmcp ZF = true) as Hcontainstrue.
     {
       apply Hflagsinvtrue.
       done.
     }
     rewrite Hcontainstrue in H16.
     inversion H16.
     Unshelve.
     - done.
   }
   
   
     Qed.
     
     
End pte_map_page.
