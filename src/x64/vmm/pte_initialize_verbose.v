(*
---------------------------------------------------------------------------------
| Title: pte_initialize_verbose.v                                                |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |                                                                       
| 2025 (C) _                                                    |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| C-Signature: pte_t *pte_initialize(pte_t *entry)                               |
| Desc: This file proves the .s dump of the function allocates 512 entries for   |
| the next level whose first element is referenced by the entry                  |
|                                                                                |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
| pte_initialize.v implements Figure 10                                          |
|                                                                                |
-------------------------------------------------------------------------------
 *)
(* old version
void pte_initialize(pte_t **table) {
  70:	55                   	push   %rbp
  71:	48 89 e5             	mov    %rsp,%rbp
  74:	48 83 ec 10          	sub    $0x10,%rsp
  78:	48 89 7d f8          	mov    %rdi,-0x8(%rbp)
   
    // Allocate a full page for 512 8-byte entries
    pte_t *local = kalloc();
  7c:	e8 00 00 00 00       	callq  81 <pte_initialize+0x11>	7d: R_X86_64_PLT32	kalloc-0x4
  81:	31 f6                	xor    %esi,%esi
  83:	b9 00 10 00 00       	mov    $0x1000,%ecx
  88:	89 ca                	mov    %ecx,%edx
  8a:	48 89 45 f0          	mov    %rax,-0x10(%rbp)
   
    // Clear the entire table. Ensures present (and reserved, etc.) bits are 0
    memset(local, 0, PAGE_SIZE);
  8e:	48 8b 45 f0          	mov    -0x10(%rbp),%rax
  92:	48 89 c7             	mov    %rax,%rdi
  95:	e8 00 00 00 00       	callq  9a <pte_initialize+0x2a>	96: R_X86_64_PLT32	memset-0x4

    *table = local;
  9a:	48 8b 45 f0          	mov    -0x10(%rbp),%rax
  9e:	48 8b 55 f8          	mov    -0x8(%rbp),%rdx
  a2:	48 89 02             	mov    %rax,(%rdx)
    return;
  a5:	48 83 c4 10          	add    $0x10,%rsp
  a9:	5d                   	pop    %rbp
  aa:	c3                   	retq   

 *)
(* new version
void pte_initialize(pte_t *entry) {
  70:	55                   	push   %rbp
  71:	48 89 e5             	mov    %rsp,%rbp
  74:	48 83 ec 10          	sub    $0x10,%rsp
  78:	48 89 7d f8          	mov    %rdi,-0x8(%rbp)
   
    // Allocate a full page for 512 8-byte entries
    pte_t *local = kalloc();
  7c:	e8 00 00 00 00       	callq  81 <pte_initialize+0x11>	7d: R_X86_64_PLT32	kalloc-0x4
  81:	48 89 45 f0          	mov    %rax,-0x10(%rbp)
   
    // Clear the entire table. Ensures present (and reserved, etc.) bits are 0
    //memset(local, 0, PAGE_SIZE);
    entry->pfn = PTE_ADDR_TO_PFN((uintptr_t) local);
  85:	48 8b 45 f0          	mov    -0x10(%rbp),%rax
  89:	48 c1 e8 0c          	shr    $0xc,%rax
  8d:	48 8b 7d f8          	mov    -0x8(%rbp),%rdi
  91:	48 8b 0f             	mov    (%rdi),%rcx
  94:	48 ba ff ff ff ff ff 00 00 00 	movabs $0xffffffffff,%rdx
  9e:	48 21 d0             	and    %rdx,%rax
  a1:	48 c1 e0 0c          	shl    $0xc,%rax
  a5:	48 ba ff 0f 00 00 00 00 f0 ff 	movabs $0xfff0000000000fff,%rdx
  af:	48 21 d1             	and    %rdx,%rcx
  b2:	48 09 c1             	or     %rax,%rcx
  b5:	48 89 0f             	mov    %rcx,(%rdi)

    return;
  b8:	48 83 c4 10          	add    $0x10,%rsp
  bc:	5d                   	pop    %rbp
  bd:	c3                   	retq   
  be:	66 90                	xchg   %ax,%ax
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

From AMD64 Require Import   Word Instructions .


Require Import List.
Require Import AMD64.PhysMem.

 Definition consta := (natToWord 32 18446744073709551613).
  Definition constb := (natToWord 32 18446744073709551611).
  Definition constc := (natToWord 64 1099511627775).
  Definition constd := (natToWord 64 18442240474082185215).
  Definition conste := (natToWord 32 18446744073709551614).
  Definition constf := (natToWord 64 1099511627775).


Section pte_initialize.
Context `{!heapG Σ} `{!addrspaceG  Σ} `{!MaddrspaceG  Σ} 
  `{!gen_memG (word 64) (nat) (word 8) Σ}  `{!gen_flagGS flags nat Σ} `{!directmappingG Σ} .

 Definition children_v γa E  v va : vProp Σ := λ cr3val,
     (⌜ v > 2⌝ -∗
        [∗ list] i ∈ seq 0 511,  
          directtable_ptsto γa
                            (natToWord 64 (wordToNat (table_root  E) +  i * 8))  (v - 1) 1%Qp ∗
      
                            ⌜ (v = 4 -> i =  wordToNat (offset_of_vaddr_l4 va )) ∧
                              (v = 3 -> i =  wordToNat (offset_of_vaddr_l3 va )) (*∧
                              (v = 2 -> i =  wordToNat (offset_of_vaddr_l2 va ))*)
                                                                    ⌝)%I.

 Definition children_v_bottom γa mvalid  level (e:word 64) : vProp Σ := λ cr3val,
     (⌜ level = 2⌝ -∗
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
                                              natToWord 64 KERNBASE) ) ∧
                    
                      (table_root l2eval  ^+ wshiftll
                         (wshiftll va0 (WordImpl.concat (WordImpl.zero 56)
                                         (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^&
                            WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
                         (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))) =
                        (natToWord 64
                           (wordToNat (table_root l2eval) +
                              wordToNat
                                (offset_of_vaddr_l2
                                   (natToWord 64
                                      (wordToNat (table_root l3eval) +
                                         wordToNat
                                           (offset_of_vaddr_l3
                                              (natToWord 64 (wordToNat (table_root l4eval0) +
                                                               wordToNat (offset_of_vaddr_l4 (l0 ^+ offset_of_vaddr_l4 va0 ^+ natToWord 64 KERNBASE)) * 8) ^+ natToWord 64 KERNBASE)) * 8)
                                      ^+ natToWord 64 KERNBASE)) * 8) ^+ offset)
               
               ⌝)%I.
                       
 




Definition sign_extend_to64 (w : word 32) : word 64 := sign_extend_to w 64 le_32_64 le_1_32.

Definition P γ γa flagslist flagsmap  m lsmap paddrs  iv rav rcv rdv rbpv maddr base frombase addr_of_table_addr tablepage tablev v qm qs qp (q:Qp)  rbpv8 rbpv16 P_frame: vProp Σ :=

 ( (∃ (es0 : iexpr) (bytes : gmap nat (word 8)) (v0 : word 8), ⌜bytes !! 0 = Some v0⌝ ∗ PBytesAt γ base bytes ∗
                                                                            PInstr (map_to_list bytes).*2 es0) ∗ 
    
  (ir rip) ↦ᵣ (num iv) ∗
  (ir rax) ↦ᵣ (num rav) ∗
  (ir rcx) ↦ᵣ (num rcv) ∗
  (ir rdx) ↦ᵣ (num rdv) ∗
  
  (ir rdi)  ↦ᵣ (num addr_of_table_addr) ∗

  directtable_ptsto_v γa tablepage v 1%Qp ∗
   pte_pointsto_qm_qs_qp γ addr_of_table_addr tablepage tablev 1 qs qm ∗ 
                
  
  (ir rbp) ↦ᵣ (num rbpv) ∗  (*(ir rbp ↦ᵣ num (WordImpl.wminus maddr w8_64))*)
  (ir rsp) ↦ᵣ (num maddr) ∗ (*(ir rsp ↦ᵣ num (WordImpl.wminus maddr w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 32))))*)
  
  virtual_pointsto  γ maddr base qm qp  ∗ (* virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ WordImpl.concat (WordImpl.zero 32) (^~ (natToWord 32 32))) rbpv32 qm qp cr3val*)
  virtual_pointsto γ (wminus maddr w8_64) frombase qm qp  ∗ (* virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ WordImpl.concat (WordImpl.zero 32) (^~ (natToWord 32 40))) rbpv40 qm qp cr3val*)
(*  "Hrbp48" : virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ WordImpl.concat (WordImpl.zero 32) (^~ (natToWord 32 48))) rbpv48 qm qp cr3val *)
  virtual_pointsto γ ((WordImpl.wminus maddr w8_64) ^+ sign_extend_to (^~ (natToWord 32 8)) 64 le_32_64 le_1_32) rbpv8 qm qp  ∗
  (*  "Hrbp48" : virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ WordImpl.concat (WordImpl.zero 32) (^~ (natToWord 32 48))) rbpv48 qm qp cr3val *)
  virtual_pointsto γ ((WordImpl.wminus maddr w8_64) ^+ sign_extend_to (^~ (natToWord 32 16)) 64 le_32_64 le_1_32) rbpv16 qm qp ∗ 
  (fl rflags)  ↦ᵣ (flg flagslist) ∗
  gen_flag_interp_v  flagsmap ∗
  Pflags_random  (DfracOwn 1) ∗
  
  P_gasi_id_flags  γ m  lsmap paddrs ∗ 
  P_frame)%I .
Print virtual_pointsto.

Definition set_pfn nextpaddr :=
      (wshiftll nextpaddr
         (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))
         ^& constf).

Definition set_pfn_acc nextpaddr :=
   (wshiftll
      (wshiftll nextpaddr
         (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))
         ^& constf)
      (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))).

Definition pfn_set tablev nextpaddr := (tablev ^& constd
                 ^| wshiftll (wshiftll nextpaddr (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                     (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))). 
Definition P' γ γa flagsmap  m lsmap paddrs  rbpv maddr base  addr_of_table_addr tablepage tablev v qm qs qp q P_frame : vProp Σ := 
  (∃   nextpaddr flagslistpost  rcv rdv,

   directtable_ptsto_v γa tablepage v q ∗
     pte_pointsto_qm_qs_qp γ addr_of_table_addr tablepage (pfn_set tablev nextpaddr)
              1 qs qm ∗ 

                     
   virtual_pointsto γ (maddr ^- w8_64 ^+ ^~ (sign_extend_to64 (natToWord 32 16)) ^+ sign_extend_to64 (natToWord 32 16)) rbpv qm qp ∗
   (*virtual_pointsto nextpaddr (wzero 64) qm qp ∗*)
   (
     (
       ⌜ v >2⌝ -∗  (
             children_v γa (pte_initialized
                              (((pfn_set tablev nextpaddr
                                   ^& sign_extend_to consta 64 le_32_64 le_1_32 ^| sign_extend_to (natToWord 32 2) 64 le_32_64 le_1_32)
                                  ^& sign_extend_to constb 64 le_32_64 le_1_32
                                  ^| sign_extend_to (natToWord 32 4) 64 le_32_64 le_1_32) ^& sign_extend_to conste 64 le_32_64 le_1_32 ))
               v addr_of_table_addr
                        
           )
            
     ) ∗
       
       (
         ⌜ v =2⌝ -∗ (
                      ( children_v_bottom γa (pte_initialized
                                                (((pfn_set tablev nextpaddr ^& sign_extend_to consta 64 le_32_64 le_1_32
                                                     ^| sign_extend_to (natToWord 32 2) 64 le_32_64 le_1_32) ^& sign_extend_to constb 64 le_32_64 le_1_32
                                           ^| sign_extend_to (natToWord 32 4) 64 le_32_64 le_1_32) ^& sign_extend_to conste 64 le_32_64 le_1_32 ))  v addr_of_table_addr
                                          
                                          
                      )
                        
                    )
                    
       )

   )  ∗
   gen_flag_interp_v flagsmap ∗
   Pflags_random (DfracOwn 1) ∗
   (fl rflags ↦ᵣ flg flagslistpost) ∗
   (ir rbp ↦ᵣ num rbpv) ∗
    virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ sign_extend_to64 (^~ (natToWord 32 16) )) nextpaddr qm qp ∗
    (ir rax ↦ᵣ num (set_pfn_acc nextpaddr)) ∗
    (ir rcx ↦ᵣ num rcv) ∗
    (ir rdx ↦ᵣ num rdv) ∗
    (ir rdi ↦ᵣ num addr_of_table_addr) ∗
    virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ sign_extend_to64 (^~ (WordImpl.from_nat 32 8) )) addr_of_table_addr qm qp ∗
  
   (ir rip ↦ᵣ num base) ∗
   (ir rsp ↦ᵣ num (WordImpl.wplus maddr w8_64)) ∗
   virtual_pointsto γ maddr base qm qp ∗
  P_gasi_id_changed γ m  lsmap  paddrs ∗ 
  P_frame)%I.



Definition P'_data γ γa flagsmap m lsmap paddrs   rbpv maddr base  addr_of_table_addr tablepage tablev v qm qs qp (q:Qp) P_frame : vProp Σ := 
  (∃   nextpaddr flagslistpost  rcv rdv,

   directtable_ptsto_v γa tablepage v 1%Qp ∗
     pte_pointsto_qm_qs_qp γ addr_of_table_addr tablepage (pfn_set  tablev nextpaddr) 1  qs qm ∗ 

              
  (** *The following comes from the instruction *)
    virtual_pointsto γ (maddr ^- w8_64 ^+ ^~ (sign_extend_to64 (natToWord 32 16)) ^+ sign_extend_to64 (natToWord 32 16)) rbpv qm qp ∗
    (
     (
       ⌜ v >2⌝ -∗  (
             children_v γa (pte_initialized
                              (((pfn_set tablev nextpaddr
                                   ^& sign_extend_to consta 64 le_32_64 le_1_32 ^| sign_extend_to (natToWord 32 2) 64 le_32_64 le_1_32)
                                  ^& sign_extend_to constb 64 le_32_64 le_1_32
                                  ^| sign_extend_to (natToWord 32 4) 64 le_32_64 le_1_32) ^& sign_extend_to conste 64 le_32_64 le_1_32))
               v addr_of_table_addr
                        
           )
            
     ) ∗
       
       (
         ⌜ v =2⌝ -∗ (
                      ( children_v_bottom γa (pte_initialized
                                                (((pfn_set tablev nextpaddr ^& sign_extend_to consta 64 le_32_64 le_1_32
                                                     ^| sign_extend_to (natToWord 32 2) 64 le_32_64 le_1_32) ^& sign_extend_to constb 64 le_32_64 le_1_32
                                           ^| sign_extend_to (natToWord 32 4) 64 le_32_64 le_1_32) ^& sign_extend_to conste 64 le_32_64 le_1_32))  v addr_of_table_addr
                                          
                                          
                      )
                        
                    )
                    
       )

   )  ∗
   gen_flag_interp_v flagsmap ∗
   Pflags_random (DfracOwn 1) ∗
   (fl rflags ↦ᵣ flg flagslistpost) ∗
   (ir rbp ↦ᵣ num rbpv) ∗
    virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ sign_extend_to64 (^~ (natToWord 32 8) )) addr_of_table_addr qm qp ∗
    virtual_pointsto γ (WordImpl.wminus maddr w8_64 ^+ sign_extend_to64 (^~ (natToWord 32 16) )) nextpaddr qm qp ∗
    (ir rax ↦ᵣ num (set_pfn_acc nextpaddr)) ∗
    (ir rcx ↦ᵣ num rcv) ∗
    (ir rdx ↦ᵣ num rdv) ∗
    (ir rdi ↦ᵣ num addr_of_table_addr) ∗
  
    virtual_pointsto γ maddr base qm qp ∗
     P_gasi_id_changed γ m  lsmap  paddrs ∗ 
  P_frame)%I.



Axiom wpd_kalloc : ∀ γ γa s E es (*maddr*) m lsmap paddrs cr3val nextpointeraddr ip addr_of_table_addr tablepage tablev v qs qm (Pframe : vProp Σ) ,
    wpd_def es s E
      (∃ (fpaddr:word 64) ,
          pte_pointsto_qm_qs_qp γ addr_of_table_addr tablepage tablev 1 qs qm ∗ 
             P_gasi_id_changed γ m  lsmap paddrs  ∗
            ⌜ aligned fpaddr ⌝ ∗
              (ir rip )  ↦ᵣ (num  (WordImpl.wplus ip L_pte_init_off)) ∗
              (ir rax)  ↦ᵣ (num fpaddr) ∗
                (
     (
       ⌜ v >2⌝ -∗  (
             children_v γa (pte_initialized
                              (((pfn_set tablev fpaddr
                                   ^& sign_extend_to consta 64 le_32_64 le_1_32 ^| sign_extend_to (natToWord 32 2) 64 le_32_64 le_1_32)
                                  ^& sign_extend_to constb 64 le_32_64 le_1_32
                                  ^| sign_extend_to (natToWord 32 4) 64 le_32_64 le_1_32) ^& sign_extend_to conste 64 le_32_64 le_1_32))
               v addr_of_table_addr
                        
           )
            
     ) ∗
       
       (
         ⌜ v =2⌝ -∗ (
                      ( children_v_bottom γa (pte_initialized
                                                (((pfn_set tablev fpaddr ^& sign_extend_to consta 64 le_32_64 le_1_32
                                                     ^| sign_extend_to (natToWord 32 2) 64 le_32_64 le_1_32) ^& sign_extend_to constb 64 le_32_64 le_1_32
                                           ^| sign_extend_to (natToWord 32 4) 64 le_32_64 le_1_32) ^& sign_extend_to conste 64 le_32_64 le_1_32 ))  v addr_of_table_addr
                                          
                                          
                      )
                        
                    )
                    
       )

   )   ∗
      Pframe) cr3val  -∗
                         wpd_def (ISeq (ISingleton (CALL "kalloc")) es) s E (
                           pte_pointsto_qm_qs_qp γ addr_of_table_addr tablepage tablev 1 qs qm ∗ 
      (ir rip)  ↦ᵣ (num ip) ∗ 
        (ir rax)  ↦ᵣ (num nextpointeraddr) ∗
        P_gasi_id_changed γ m  lsmap paddrs  ∗
      Pframe
      ) cr3val.

 Lemma wpd_pte_inititialize γ γa s E es flagslist flagsmap  m lsmap paddrs iv rav rcv rdv rbpv  maddr base frombase addr_of_table_addr tablepage tablev v qm  qs qp q rbpv8 rbpv16  cr3val  (Pframe : vProp Σ):
     (
        (wpd_def es s E (P'_data γ γa flagsmap  m lsmap paddrs  rbpv maddr base  addr_of_table_addr tablepage tablev v qm qs qp q  Pframe ) cr3val)  -∗
        (wpd_def (          
          (ISingleton (push( push_reg64   rbp)));;
          (ISingleton (mov (mov_reg64_reg64   rbp rsp)));;
          (ISingleton (sub (arith_reg64_imm32  rsp (natToWord 32 16))));;
          (ISingleton  (mov (mov_mem64_reg64 (addressing_offset (^~(natToWord 32 8)) rbp) rdi)));;
          (* Allocate a full page for 512 8-byte entries
             Clear the entire table. Ensures     present (and reserved, etc.) bits are 0
           *)
          (*
            // both allocs and memsets
            pte_t *local = kalloc();
           *)
          (ISingleton (CALL "kalloc"));;
          (ISingleton (mov (mov_mem64_reg64  (addressing_offset (^~(natToWord 32 16)) rbp) rax)));;
          
          
          
          
          (ISingleton  (shr (shift_reg64_imm8 rax (WordImpl.from_nat 8 12))));;
          (ISingleton  (mov (mov_reg64_mem64 rdi (addressing_offset (^~ (natToWord 32 8)) rbp))));;
          (ISingleton  (mov (mov_reg64_mem64 rcx (addressing_base rdi) )));;
          
          (ISingleton (mov (mov_reg64_imm64 rdx constf )));;
          (ISingleton  (Instructions.and (arith_reg64_reg64 rax rdx)));;
          (ISingleton (shl (shift_reg64_imm8 rax (WordImpl.from_nat 8 12))));;
          (ISingleton (mov(mov_reg64_imm64 rdx constd)));;
          (ISingleton (Instructions.and (arith_reg64_reg64 rcx rdx)));;
          (ISingleton (Instructions.or (arith_reg64_reg64 rcx rax)));;
          (ISingleton  (mov (mov_mem64_reg64 (addressing_base rdi) rcx)));;
          
          (* return;*)
          (ISingleton (add  (arith_reg64_imm32 rsp (natToWord 32 16))));; 
          (ISingleton (pop (pop_reg64   rbp)));;
          (ISingleton ret ;;  es)) s E  (P γ γa flagslist flagsmap  m lsmap paddrs  iv rav rcv rdv rbpv maddr base frombase addr_of_table_addr tablepage tablev v qm qs qp q  rbpv8 rbpv16 Pframe) 
        cr3val)).
 Proof.
   unfold wpd_def.
   iIntros "Hpost".   
   iIntros "%".
   iIntros "HP".
   iDestruct "HP" as "[Hcr3 HPpte_initialize]".

      unfold P.

      iDestruct "HPpte_initialize" as "[Hireturn [Hrip [Hrax  [Hrcx [Hrdx [Hrdi  [Hexists [Htablev [Hrbp [Hrsp  [Hmaddr [Hmaddrfrombase [Hrbp8 [Hrbp16[Hrflags [Hflagsauth [Hflags [HPgasi Hpframe ]]]]]]]]]]]]]]]]]]".
      
      
      unfold P_gasi_id_flags.
      unfold is_addrspace_extended_id_flags.
      iDestruct "HPgasi" as "[HGasiauth[ % [Haspacepickup HL4L1s]]]".
      unfold addr_space_pickup_id_changed.
      iDestruct "Haspacepickup" as (γa') "[% [Hstableauth [Hdauth [% [#Hoverflow  Hrest]]]]]".
     iDestruct "Hoverflow" as "[#Hoverflow1 #Hoverflow2]".
     
     iAssert( ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝ ∗
              ⌜∀ (paddr offset w0 : word 64) (b0 : bool), NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w0, b0) → w0 = paddr ^+ offset⌝)%I as "%";first by auto.

      iAssert( (P_gasi_id γ m lsmap paddrs) cr3val)%I with "[Hoverflow1 Hoverflow2 Hrest Hstableauth Hdauth HL4L1s   HGasiauth]"as "HPgasi".
      {
        unfold P_gasi_id_flags.
        iFrame "HGasiauth".
        iFrame "HL4L1s".
        unfold addr_space_pickup_id_changed.
        
          iExists γa'.
          iFrame.
          iSplitL.
          {
                        
            iPureIntro.
            done.
          }
          iPureIntro.
          done.
      }
        
      (* Hrip Hrcx Hrdx Hrdi Hrsi Hrbp Hrsp Hmaddr Hmaddrfrombase Hrbp8 Hrbp16 HPgasi Hpframe *)
     iApply (wpd_push_reg64 γ _ _ _    m lsmap paddrs rbp iv _ _ _  Pframe  cr3val  _ qp with "[Hrax  Hrdi Htablev Hexists Hmaddr Hrdx  Hrbp8 Hrbp16 Hrcx Hrflags Hflagsauth Hflags Hireturn Hpost]").
     3:{
       iFrame.
       
     }
     2:{
       done.
     }
     iIntros "%".
     iIntros "[Hcr3 Hpostpush]".
     iDestruct "Hpostpush" as "[Hrip [Hrbp[ Hrsp[ Hfromaddr [HPgasi HPframe]]]]]".
     
     (* Hrcx Hrdx Hrdi Hrsi Hmaddr Hrbp8 Hrbp16 Hcr3 Hrip Hrbp Hrsp Hfromaddr HPgasi HPframe
      *)              
    iApply (wpd_mov_reg64_reg64  _ _ _ rsp rbp  _ _ _ _  Pframe  cr3val with "[Hrax   Hrdi Htablev Hrdx Hexists Hmaddr Hrbp8 Hrbp16 Hrcx  Hfromaddr HPgasi Hrflags Hflagsauth Hflags  Hireturn Hpost]").
   3:{
     unfold  wpd_mov_reg64_reg64.P.
     iFrame.
   }
   2:{
     done.
   }
   iIntros "%".
   iIntros "[Hcr3 Hpostmov]".
   unfold P'.
   
   iDestruct "Hpostmov" as "[Hrip [Hrsp [Hrbp HPframe]]]".

   (*

 HMpointsto Hrflags Hflagsauth Hflags Hrax Hr8 Hr9 Hzero Hone Hrbx Hrcx Hrdx Hfromaddr Hrbp8 Hrbp16 Hrbp24 Hrbp32 Hrbp36 Hmaddr Hireturn Hip2v Hip2vnext HPgasi HPost Hcr3 Hrip Hrsp Hrbp HPframe Hrsi Hrdi

    *)

   iEval (unfold VirtMemImpl.address_minus ; unfold WordImpl.wminus ;simpl ) in "Hrsp".
   iEval (unfold VirtMemImpl.address_minus ; unfold WordImpl.wminus ;simpl ) in "Hrbp".
   
   iApply (wpd_sub_reg64_imm32 _ _ _ rsp flagslist   _ _  (natToWord 32 16)  cr3val   Pframe with "[Hrax Hrdx Hexists Hrdi Htablev Hmaddr Hrbp8 Hrbp16 Hrcx Hrbp   Hfromaddr HPgasi   Hflagsauth Hflags Hireturn Hpost]").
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
    iDestruct "Hzerocheck" as (wz bz)"[% Hrsp]".
    rename H3 into Hroverflowrsp.
    iEval (simpl) in "Hrbp".

      iAssert (⌜∀ (paddr offset w : word 64) (b : bool),
                 NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w, b) → w = paddr ^+ offset⌝)%I as "%" ; first by auto.
     specialize (H3 (maddr ^- w8_64)
                   (^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 16)))
                   wz  bz).
    specialize (H3 H7).
    rewrite H3.
    
    (*
 Hrcx Hrdx Hrdi Hrsi Hmaddr Hrbp8 Hrbp16 Hrbp Hfromaddr HPgasi Hflagsauth Hflags Hcr3 Hrip Hrflags Hrsp HPframe

     *)
    Check wpd_mov_vmem64_reg64_off.
    iApply (wpd_mov_vmem64_reg64_off γ _ _ _ rbp _ _ _  (^~ (natToWord 32 8) ) rdi _ _ (WordImpl.wminus maddr w8_64)  _ cr3val _  _ Pframe with
             "[Hrax  Hmaddr  Htablev Hrbp16 Hrcx Hfromaddr  Hflagsauth Hflags Hireturn Hrdx Hrflags Hrsp Hpost  Hexists]").
    3:{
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

   
    iApply ( wpd_kalloc γ γa _ _ _  m lsmap paddrs cr3val _ 
               (WordImpl.wplus
                    (WordImpl.wplus
                       (WordImpl.wplus (WordImpl.wplus iv (WordImpl.from_nat 64 3))
                          WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~1~1) (WordImpl.from_nat 64 7))
                    (WordImpl.from_nat 64 7))
              addr_of_table_addr tablepage tablev v qs qm Pframe  with "[Hrcx  Hrdi  Hmaddr Hrbp8 Hrbp16 Hrbp Hfromaddr Hexists  Hireturn  Hflagsauth Hflags  Hrdx Hrflags Hrsp  Hpost]").
    3:{
      iFrame.
      
    }
    2:{
      done.
    }
    iIntros "%".
    iIntros "[Hcr3 HPostalloc]".
    iDestruct "HPostalloc" as (nextpaddr) "[Htablev [HPgasi [% [Hrip [Hrax [Hnextpaddr HPframe]]]]]]".
    rename H6 into Hnone.

    Print wpd_kalloc.

    iApply (wpd_mov_vmem64_reg64_off γ  _ _ _ rbp _ _ _  (^~ (natToWord 32 16) ) rax _ _ (WordImpl.wminus maddr w8_64) _ cr3val _  _ Pframe with
             "[Hrdi Htablev Hmaddr Hrcx  Hrbp8  Hfromaddr  Hnextpaddr Hireturn Hexists Hflagsauth Hflags Hrflags Hrsp Hrdx Hpost]").
    3:{
      unfold wpd_mov_vmem64_reg64_off.P.
      iFrame "Hrip".
      iFrame "Hrax".
      iFrame "Hcr3".
      iFrame "HPframe".
      iFrame "HPgasi".
      iFrame "Hrbp".
      
      iFrame "Hrbp16".
    }
    2:{
      done.
    }
    iIntros "%".
    iIntros "HPostrbpmov".
    iDestruct "HPostrbpmov" as "[Hcr3 HPostrbpmov]".
    unfold  wpd_mov_vmem64_reg64_off.P'.
    iDestruct "HPostrbpmov" as "[Hrip [Hrax [Hrbp [Hrbp16 [HPgasi HPframe]]]]]".
    (*

Hrdi Htablev Hmaddr Hrbp8 Hfromaddr Hnextpaddr Hireturn Hflagsauth Hflags Hrflags Hrsp Hpost Hcr3 Hrip Hrax Hrbp Hrbp16 HPgasi HPframe

     *)

         iApply (wpd_shr_reg64_imm8 _ _ _  (WordImpl.from_nat 8 12) _ _ _   _ Pframe  cr3val  with
            "[  
Hrdi Htablev Hmaddr Hrbp8 Hfromaddr Hrcx Hnextpaddr Hireturn Hflagsauth Hflags Hexists Hrsp Hpost Hrdx  Hrbp Hrbp16 HPgasi   ]").
   3:{
     iFrame.
   }
   2:{
     done.
   }
   iIntros "%".
   iIntros "[Hcr3 Hpost']".
   iDestruct "Hpost'" as (flagslistpfn) "[Hrip  [Hrflags [Hrax HPframe]]]".

   
   
      iApply (wpd_mov_reg64_vmem64_off_rx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pframe _
              with "[  Htablev Hmaddr Hrcx Hfromaddr Hnextpaddr Hireturn Hflagsauth Hflags Hrflags Hrsp Hpost Hexists Hrax  Hrbp16  Hrdx  ]").
     3:{
       unfold wpd_mov_reg64_vmem64_off.P.
       iFrame "Hcr3".
         iFrame "Hrip".
         iFrame "HPgasi".
         iFrame "Hrdi".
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
     iDestruct "Hpost'" as "[Hrip [Hrdi [Hrbp [Hrbp8 [HPgasi HPframe]]]]]".

     iApply (wpd_mov_reg64_ptemem64_base_id _ _ _ _ _ _ _ _ _ _ _  _ _ _ Pframe _ _ with
              "[ 
  Hmaddr Hrbp8 Hfromaddr Hnextpaddr Hireturn Hflagsauth Hflags Hrflags Hrsp Hpost  Hrax Hrbp Hrbp16 Hrdx Hexists ]").
     3:{
       unfold  wpd_mov_vmem64_reg64_base.P.
       
       iFrame "Hcr3".
       iFrame "Hrip".
       
       iFrame "Hrdi".
       iFrame "Htablev".
       iFrame "HPgasi".
       iFrame "HPframe".
       iFrame .
      
     }
     2:{
       done.
     }

     iIntros "%".
     iIntros "[Hcr3 Hpostvmem64]".
     unfold wpd_mov_vmem64_reg64_base.P'.
     
     iDestruct "Hpostvmem64" as "[Hrip [Hrcx [Hrdi [Htablev [HPgasi HPframe ]]]]]".

     
       iApply (wpd_mov_reg64_imm64 _ _ _ _ _ _    _ Pframe  with
            "[    Hrdi Htablev Hmaddr Hrbp8 Hfromaddr Hnextpaddr Hireturn Hflagsauth Hflags Hrflags Hrsp Hpost  Hrcx  Hrax Hrbp Hrbp16 HPgasi Hexists
           
      ]").
         3:{
           unfold wpd_mov_reg64_imm64.P.
           iFrame "Hcr3".
           iFrame "Hrdx".

           iDestruct "Hrip" as "[Hrip1 | Hrip2]".
           
           {
             iDestruct "Hrip1" as "[% Hrip]".
                                                                                                                                            
             destruct H14 as (Hrr&Hr2&Hr3&Hr4&Hr5&Hr6&Hr7&Hr8&Hr9&Hr10&Hr11&Hr12&Hr13).
             destruct Hr5.

             done.
           }
           iDestruct "Hrip2" as "[% Hrip]".

                                                                                                                                            
           iFrame "Hrip".
           
           iFrame "HPframe".
           
   }
   2:{
     done.
   }
   iIntros "%". 
   iIntros "[Hcr3 Hpostrbx]".

   iDestruct "Hpostrbx" as "[Hrip [Hrdx HPframe]]".

      iApply (wpd_and_reg64_reg64 _ _ _ _ _ _ _ _ _ _ Pframe  with "[Hrcx   Hrdi Htablev Hmaddr Hrbp8 Hfromaddr Hnextpaddr Hireturn Hflagsauth Hflags  Hrsp Hpost  Hrbp Hrbp16 HPgasi Hexists  ]").
   3:{
     unfold P.
     unfold wpd_and_reg64_reg64.P.
     iFrame "Hcr3".
     iFrame "HPframe".
     iFrame "Hrip".
     iFrame "Hrdx".
     iFrame "Hrax".
     iFrame "Hrflags".
   }
   2:{
     done.
   }
   iIntros "%".
   iIntros "[Hcr3 Hpost']".
   unfold wpd_and_reg64_reg64.P'.
   
   iDestruct "Hpost'" as (flagslistrcxrsiand)"[Hrip [Hrdx [Hrflags [Hrax HPframe ]]]]".

      iApply (wpd_shl_reg64_imm8  _ _ _ _ _ _ _ _  Pframe  cr3val  with
              "[ Hrdi Htablev Hmaddr Hrbp8 Hfromaddr Hnextpaddr Hireturn Hflagsauth Hflags  Hrsp Hpost Hrbp Hrbp16 HPgasi  Hrdx Hrcx Hexists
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
     
     iDestruct "Hpost'" as (flaglistr8reset''') "[Hrip [Hrflags [Hrax  HPframe]]]".

         iApply (wpd_mov_reg64_imm64 _ _ _ _ _ _    _ Pframe  with
            "[  Hrdi Htablev Hmaddr Hrbp8 Hfromaddr Hnextpaddr Hireturn Hflagsauth Hflags Hrflags Hrsp Hpost  Hrcx  Hrax Hrbp Hrbp16 HPgasi Hexists
           
      ]").
         3:{
           unfold wpd_mov_reg64_imm64.P.
           iFrame "Hcr3".
           iFrame "Hrdx".
           iFrame "Hrip".
           iFrame "HPframe".
           
   }
   2:{
     done.
   }
   iIntros "%". 
   iIntros "[Hcr3 Hpostrbx]".

   iDestruct "Hpostrbx" as "[Hrip [Hrdx HPframe]]".


   iApply (wpd_and_reg64_reg64 _ _ _ _ _ _ _ _ _ _ Pframe  with "[Hrdi Htablev Hmaddr Hrbp8 Hfromaddr Hnextpaddr Hireturn Hflagsauth Hflags  Hrsp Hpost   Hrax Hrbp Hrbp16 HPgasi  Hexists  ]").
   3:{
     unfold P.
     unfold wpd_and_reg64_reg64.P.
     iFrame "Hcr3".
     iFrame "HPframe".
     iFrame "Hrip".
     iFrame "Hrdx".
     iFrame "Hrcx".
     iFrame "Hrflags".
   }
   2:{
     done.
   }
   iIntros "%".
   iIntros "[Hcr3 Hpost']".
   unfold wpd_and_reg64_reg64.P'.

   
   iDestruct "Hpost'" as (flagslistrcxraxand)"[Hrip [Hrdx [Hrflags [Hrcx HPframe ]]]]".

      Check wpd_or_reg64_reg64.
    iApply (wpd_or_reg64_reg64  _ _ _ _ _ _ _ _ _  cr3val  Pframe with
              "[ Hrdi Htablev Hmaddr Hrbp8 Hfromaddr Hnextpaddr Hireturn Hflagsauth Hflags  Hrsp Hpost   Hrbp Hrbp16 HPgasi  Hrdx Hexists ]").
     3:{
       unfold wpd_or_reg64_imm32.P .
       iFrame "Hcr3".
       iFrame "Hrip".
       iFrame "Hrflags".
       iFrame "Hrax".
       iFrame "Hrcx".
       iFrame "HPframe".
       
     }
     
     2:{
       done.
     }
     iIntros "%". 
     iIntros "[Hcr3 Hpost']".
     iDestruct "Hpost'" as (flaglistfieldorrcx''') "[Hrip   [Hrax [Hrflags [Hrcx HPframe]]]]".

     
       iApply (wpd_mov_ptemem64_reg64_base_q_qs  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _  (DfracOwn 1)  _ qs Pframe with
              "[   Hmaddr Hrbp8 Hfromaddr Hnextpaddr Hireturn Hflagsauth Hflags Hrflags Hrsp Hpost Hrax Hrbp Hrbp16  Hexists Hrdx ]").
     3:{
       unfold  wpd_mov_vmem64_reg64_base.P.
       
       iFrame "Hcr3".
       iFrame "Hrip".
       iFrame "Hrcx".
       
       iFrame "Hrdi".
       iFrame "HPgasi".
       iFrame "HPframe".
       unfold pte_pointsto_qm_qs_qp.
       unfold pte_pointsto.
       iDestruct "Htablev" as (γa0) "[Hm [Hs Hp]]".
       iExists γa0.
       iFrame.
     }
     2:{
       done.
     }

     iIntros "%".
     iIntros "[Hcr3 Hpostvmem64]".
     unfold wpd_mov_vmem64_reg64_base.P'.
     
     iDestruct "Hpostvmem64" as "[Hrip [Hrcx [Hrdi [Htablev [HPgasi HPframe ]]]]]".

     
            
    Check wpd_add_reg64_imm32.
    

    
    iApply (wpd_add_reg64_imm32 _ _ _ _ _ _ _ _  cr3val Pframe with "[Hrcx Hrdx Hrdi Htablev Hmaddr Hrbp8 Hfromaddr Hnextpaddr Hireturn Hflagsauth Hflags  Hexists Hpost Hrax Hrbp Hrbp16 HPgasi  ]").
    3:{
      unfold wpd_add_reg64_imm32.P.
      iDestruct "Hrip" as "[Hrip1 | Hrip2]".
      
      2:{
        iDestruct "Hrip2" as "[% Hrip]".
        
        destruct H21 as (Hrr&Hr2&Hr3&Hr4&Hr5&Hr6&Hr7&Hr8&Hr9&Hr10&Hr11&Hr12&Hr13).
        destruct Hr5.
        
        done.
      }
      iDestruct "Hrip1" as "[% Hrip]".
      
      
      iFrame "Hrip".
      iFrame.
      
    }
    2:{
      done.
    }

    iIntros "%".
    
    iIntros "[Hcr3 Hpostaddrsp]".
    unfold wpd_add_reg64_imm32.P'.
    iDestruct "Hpostaddrsp" as (flagslistpost) "Hpostaddrsp".
    iDestruct "Hpostaddrsp" as "[Hrip Hrest]".
    iDestruct "Hrest" as "[Hrflags Hrest]".
    iDestruct "Hrest" as "[Hrest1 HPframe]".
    iDestruct "Hrest1" as (wrsppost brsppost) "[% Hrsp]".
     iAssert (⌜∀ (paddr offset w : word 64) (b : bool),
                 NToWord_overflow 64 (wordToN paddr + wordToN offset) = (w, b) → w = paddr ^+ offset⌝)%I as "%" ; first by auto.
     specialize (H23 (maddr ^- w8_64 ^+ ^~ (WordImpl.concat (WordImpl.zero 32) (natToWord 32 16)))
                   (WordImpl.concat (WordImpl.zero 32) (natToWord 32 16))
                   wrsppost brsppost ).
    specialize (H23 H22).
    rewrite H23.

    
         iApply (wpd_pop_reg64 γ _ _ _ _ _ _  _ _ _ _ _  Pframe  _ _ with
                  
                  "[Htablev Hrcx Hrdx  Hmaddr Hnextpaddr Hflagsauth Hflags Hrflags Hpost   Hrbp16  Hireturn  Hrax Hrdi Hrbp8   Hexists
]").
         3:{
           unfold  wpd_pop_reg64.P.
           iFrame "Hrip".
           iFrame "Hrbp".
           iFrame "Hrsp".
           iFrame "HPgasi".
           iFrame "Hcr3".
           iFrame "HPframe".
           iEval (unfold VirtMemImpl.address_minus ; unfold WordImpl.wminus ;simpl ) in "Hfromaddr".
           
           rewrite  <-  (minus_plus_cancel  maddr ).
           iFrame "Hfromaddr".
           
         }
         2:{
           done.
         }
         iIntros "%".
         iIntros "[Hcr3 Hpopped]".
         unfold P'.
         iDestruct  "Hpopped" as "[Hrip [Hrbp [Hrsp [Hfromaddr [HPgasi HPframe]]]]]".


         
        iEval (unfold VirtMemImpl.address_minus ;unfold VirtMemImpl.address_plus ; unfold WordImpl.wplus;simpl) in "Hrsp".

        (* iEval (unfold VirtMemImpl.address_plus; unfold WordImpl.wplus; simpl; rewrite<- (minus_eq  maddr )) in Hrsp.*)
          
         iApply (wpd_ret γ  _ _ _ PTrue _ _ _  _ _ _ Pframe cr3val _ with
                  "[ Htablev  Hfromaddr Hrcx Hrdx Hnextpaddr Hflagsauth Hflags Hrflags Hpost  Hrbp Hrbp16   Hrax Hrdi Hrbp8 Hexists  ]").
         3:{
           
           unfold wpd_ret.P.

           iFrame "Hmaddr".
           iFrame "Hrip".
           iFrame "Hcr3".
           iFrame "HPgasi".
           iFrame "HPframe".
           rewrite  (simpl_minus_plus maddr).             
           iEval (rewrite <- (simpl_minus_plus maddr)) in "Hrsp".
           iFrame "Hrsp".
           iDestruct "Hireturn" as (es0 bytes v0) "Hireturn".
           iExists es0, bytes, v0.
           iDestruct "Hireturn" as "[Hbyteslookup [Hbytesat Hireturn]]".
           iFrame "Hireturn".
           iFrame "Hbyteslookup".
           iFrame "Hbytesat".
         }
         2:{
          done.
         }
         iIntros "%".
         iIntros "[Hcr3 Hpostret]".
         unfold wpd_ret.P'.
         iDestruct "Hpostret" as "[% [Hrip [Hrsp [Hireturn [HPgasi HPframe]]]]]".

         iApply "Hpost".
         {
           done.
         }
         iFrame "Hcr3".
         
         unfold set_pfn.
         
         iExists nextpaddr.
         iExists  flagslistpost.
         
         iExists (tablev ^& constd
                 ^| wshiftll (wshiftll nextpaddr (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1)) ^& constf)
                 (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 12 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))) .
         
         iExists constd .

         iFrame "Htablev".
         iFrame "Hfromaddr".
         iFrame "Hexists".
         
         iSplitL "Hnextpaddr".
         {
           iFrame "Hnextpaddr".
         }
         
         iFrame "Hflagsauth".
         iFrame "Hflags".
         iFrame "Hrflags".
         iFrame "Hrbp".
         iFrame "Hrbp16".
         iFrame "Hrax".
         iFrame "Hrdi".
         iFrame "Hrbp8".
         (*
         iFrame "Hrip".
         iFrame "Hrsp".
*)
         iFrame "Hireturn".
         iFrame "HPgasi".
         iFrame "HPframe".
         iFrame "Hrcx".
         
         iFrame "Hrdx".
         
Qed.
 
End pte_initialize.
