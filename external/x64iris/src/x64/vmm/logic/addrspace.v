(*
---------------------------------------------------------------------------------
| Title: addrspace.v                                                          |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |                                                                       
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| Desc: This file includes the definition of address space invariant             |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
| addrspace.v implements Figure 5 and 9                                          |
|                                                                                |
-------------------------------------------------------------------------------
 *)
From RecordUpdate Require Import RecordSet.
Import RecordSetNotations.
From stdpp Require Import finite.
From iris.algebra Require Import gmap agree dfrac gset.
From iris.proofmode Require Import base tactics classes.
From iris.base_logic Require Export lib.own.
From iris.bi.lib Require Import fractional.
From x64iris Require Import  machine_base (*rules_base*) mem_rules.
From x64iris Require Import Map ghost_map gmap_own .
From x64iris Require Import pointwise machine_defs machine_lemmas
  wp_state_interp
  addr_reg lang
  iris_extra
  machine_base
  gen_flagset
  gen_stack
  gen_mem
  gen_reg
  gen_addrspace
  gen_direct_paddrs
  reg_rules
  pte_defs
  wp_hoare_d phys_mem_pointsto  gen_addrspace gen_global_addrspaces vprop.

From AMD64 Require Import Word PhysMem VirtMem.

Section per_addrspace.
  Context `{!heapG Σ} `{!addrspaceG Σ} `{!MaddrspaceG Σ}  . 
  Context  `{!gen_memG (word 64) (nat) (word 8) Σ}  `{!gen_flagGS flags nat Σ} `{!directmappingG Σ}  .

  Definition PTrue : vProp Σ := ⌜ True ⌝.
  Definition PValidEntry : iProp Σ := ⌜ True ⌝ .
  
   Definition L4_L1_ttable_pointstos_v (cr3val maddr entry entry0 entry1 pte :word 64) : vProp Σ :=
  (*  ⌜ WordImpl.getbit entry (0 ↾ VirtMemImpl.zero_lt64)  ∧
      WordImpl.getbit entry0 (0 ↾ VirtMemImpl.zero_lt64) ∧
      WordImpl.getbit entry1 (0 ↾ VirtMemImpl.zero_lt64)  ∧
      WordImpl.getbit pte (0 ↾ VirtMemImpl.zero_lt64)⌝ ∗ *)
  
      ((l4M52 maddr cr3val) \~\ (l4off maddr cr3val) ↦ₐ{fiveonetwo} entry  ∗
      (l3M52 maddr entry) \~\ (l3off maddr entry)  ↦ₐ{fiveonetwo} entry0 ∗ 
      (l2M52 maddr entry0) \~\ (l2off maddr entry0) ↦ₐ{fiveonetwo} entry1 ∗
      (l1M52 maddr entry1) \~\ (l1off maddr entry1) ↦ₐ{fiveonetwo} pte ).

  
  Definition L4_L1_ttable_pointstos ( maddr entry entry0 entry1 pte paddr :word 64) : vProp Σ :=
    (λ cr3val,
    ⌜ WordImpl.getbit entry (0 ↾ VirtMemImpl.zero_lt64) = true  ∧
      WordImpl.getbit entry0 (0 ↾ VirtMemImpl.zero_lt64) = true ∧
      WordImpl.getbit entry1 (0 ↾ VirtMemImpl.zero_lt64)  = true ∧
      WordImpl.getbit pte (0 ↾ VirtMemImpl.zero_lt64) = true ⌝ ∗ 
  
      pmapsto_def (l4M52 maddr cr3val)  (l4off maddr cr3val) fiveonetwo entry  ∗
      pmapsto_def (l3M52 maddr entry)  (l3off maddr entry) fiveonetwo entry0 ∗ 
      pmapsto_def (l2M52 maddr entry0) (l2off maddr entry0) fiveonetwo entry1 ∗
      pmapsto_def (l1M52 maddr entry1) (l1off maddr entry1)  fiveonetwo pte ∗
      ⌜ (pte_paddr_def pte maddr) = paddr⌝)%I .

   
  Definition addr_space_pickup (γ:Maddrspace_names)  (m:gmap (word 64) addrspace_names)  lsmap : vProp Σ :=
     (λ (cr3val:word 64), 
       ∃ γa, ⌜ m !! cr3val = Some γa ⌝ ∗  stablemap_auth γa lsmap)%I.
  Definition is_addrspace_extended γ m lsmap : vProp Σ := 
    (
      addr_space_pickup γ m lsmap ∗   
      [∗ map] vaddr ↦ paddr ∈ lsmap,
           (∃ (entry entry0 entry1 entry2  :word 64), L4_L1_ttable_pointstos vaddr entry entry0 entry1 entry2 paddr ∗ ⌜ (pte_paddr_def entry2 vaddr)= paddr⌝)

                                                                                                         
    )%I.

  
   Definition addr_space_pickup_id  (m:gmap (word 64) addrspace_names)  lsmap (paddrs:gmap (word 64) nat) (*qp*) : vProp Σ :=
     (λ (cr3val:word 64), 
       ∃ γa γd, ⌜ m !! cr3val = Some γa ⌝ ∗  stablemap_auth γa lsmap ∗ directtablemap_auth γd paddrs  ∗

      (** *Extended piece for p2V *)
      ([∗ map] w ↦ paddr ∈ lsmap,
                                  
      ((*∀ paddr ,*)⌜ wordToNat paddr >= wordToNat min_alloc ∧ wordToNat paddr <= wordToNat  max_alloc ⌝ -∗ 
          (∀ (*(w : word 64)*) (b : bool),
               ⌜ 

                 NToWord_overflow 64 (wordToN paddr + wordToN (natToWord 64 KERNBASE)) = ( w , b) ⌝  -∗                                                
                    ⌜paddrs !! paddr = Some 1⌝ -∗
                                                                                                                                                                                            
                    (* (Mstable_ptsto (*γ*) cr3val (DfracOwn 1) γa ∗
                        stable_ptsto γa  w  qp paddr  ∗*)
                        (** *index only valid stuff *)
                        ( PValidEntry -∗ ((*⌜qp = (DfracOwn 1)⌝ ∗*) (∃ qvalid mvalid,  pmapsto_def
                                               (PhysMemWordImpl.pfn paddr) (PhysMemWordImpl.page_off paddr)  qvalid mvalid  )) ) ) ))
     )%I.

   Print ZF.
    Definition is_addrspace_extended_id_deprecated (*γ*) (m:gmap (word 64) addrspace_names) lsmap paddrs (*qp*) : vProp Σ := 
    (
      
      addr_space_pickup_id (*γ*) m lsmap paddrs (*qp*) ∗

      (** *previous invariant  *)
      ([∗ map] vaddr ↦ paddr ∈ lsmap,
       ∃ (entry entry0 entry1 entry2  :word 64), L4_L1_ttable_pointstos vaddr entry entry0 entry1 entry2 paddr ∗ ⌜ (pte_paddr_def entry2 vaddr)= paddr⌝ )

 
     
                                                                                                         
    ).

    (*
    Definition offset_of_va va id :=
      match id with
      | 4 => offset_of_vaddr_l4 va 
      | 3 => offset_of_vaddr_l3 va 
      | 2 => offset_of_vaddr_l2 va end.
  *)

    
    Definition addr_space_pickup_id_changed  (m:gmap (word 64) addrspace_names)  lsmap  (paddrs:gmap (word 64) nat) : vProp Σ :=
     (λ (cr3val:word 64), 
       ∃ γa , ⌜ m !! cr3val = Some γa ⌝ ∗  stablemap_auth γa lsmap ∗    directtablemap_auth γa paddrs ∗ 
                                  
      (*([∗ map] paddr ↦ v ∈ paddrs , ⌜ v = 1%nat ∧ paddrs !! paddr = Some v⌝) ∗ *)
      (** *min_alloc base allocation point *)
      (** *max_alloc allocation cardinality *)                                                      
      (*(⌜ (1 ≤  (wordToNat  max_alloc) < 2^64)⌝ )∗*)
      (⌜ wordToNat offset  < wordToNat max_alloc ⌝) ∗
   
      (⌜ ∀  (paddr:word 64) offset w b ,(NToWord_overflow 64 ((wordToN paddr) + wordToN offset) = (w, b)) -> w =  wplus paddr offset⌝ ∗   
       ⌜ ∀  (paddr:word 64) offset w b, (NToWord_overflow 64 (wordToN paddr +  wordToN offset ) = (w, b)) -> w = wplus paddr offset⌝) ∗
    
      (** *p2V mappings of the invariant *)
      ([∗ map] paddr ↦ mv ∈ paddrs ,
       ((∃  qps (*qpp*) , ( stable_ptsto γa (wplus  paddr  offset) (DfracOwn qps)  paddr) ) ∗ 
          (∃  qvalid mvalid id,
               
              (
                (⌜(wordToN (mvalid ^& wone 64) + wordToN (^~ (wone 64)))%N = 0%N  ∧ id > 1 ⌝) -∗
                 
                 ( ⌜id = 2⌝ -∗ [∗ list]i ∈ seq 0 511,
                 ((*∃  q  ,*)
                     directtable_ptsto γa (natToWord 64 ((wordToNat (table_root mvalid)) + i * 8 ))  (id-1) 1%Qp ∗ 
                       ⌜ forall va l4 l4eval l3eval l2eval ,
                       (i =  wordToNat
                                      (offset_of_vaddr_l2
                                         (natToWord 64
                                            (wordToNat (table_root l3eval) +
                                               wordToNat
                                                 (offset_of_vaddr_l3
                                                    (natToWord 64
                                                       (wordToNat (table_root l4eval) +
                                                          wordToNat (offset_of_vaddr_l4 (l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE)) * 8)
                                                       ^+ natToWord 64 KERNBASE)) * 8) ^+ natToWord 64 KERNBASE)) ) ∧
                    
                      (table_root l2eval  ^+ wshiftll
                         (wshiftll va (WordImpl.concat (WordImpl.zero 56)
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
                                              (natToWord 64 (wordToNat (table_root l4eval) +
                                                               wordToNat (offset_of_vaddr_l4 (l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE)) * 8) ^+ natToWord 64 KERNBASE)) * 8)
                                      ^+ natToWord 64 KERNBASE)) * 8) ^+ offset)⌝
                 ) 
                 )
              ) ∗
                 
              (⌜(wordToN (mvalid ^& wone 64) + wordToN (^~ (wone 64)))%N = 0%N  ∧ id > 1 ⌝ -∗
               (⌜id > 2⌝ -∗ [∗ list]i ∈ seq 0 511,
                 ((*∃  q  ,*)
                     directtable_ptsto γa (natToWord 64 ((wordToNat (table_root mvalid)) + i * 8))  (id-1) 1%Qp ∗ 
                     ⌜ (id = 4 -> i =  wordToNat (offset_of_vaddr_l4 (wplus  paddr  offset))) ∧
                       (id = 3 -> i =  wordToNat (offset_of_vaddr_l3 (wplus  paddr  offset)))(* ∧
                       (id = 2 -> i =  wordToNat (offset_of_vaddr_l2 (wplus  paddr  offset)))*)
                     ⌝
                 )  
               
                   
               )
               )
               
             ∗
              ⌜ (wordToNat (wplus paddr offsetmin))  >= (wordToNat min_alloc) ∧ (wordToNat (wplus paddr offset)) <  (wordToNat max_alloc)  ⌝ ∗
              ⌜ ∃ w b, NToWord_overflow 64 (wordToN paddr + wordToN (natToWord 64 KERNBASE)) = ( w , b) ⌝ ∗
              directtable_ptsto γa paddr  id qvalid  ∗                                                                                                                                                                                                  
              (⌜ (qvalid = 1%Qp ↔ (∃ p : positive, (wordToN (mvalid ^& wone 64) + wordToN (^~ (wone 64)))%N = N.pos p))
                         (* ∧ (mvalid = Zero <-> (natToWord 64 mvalid) = w0_64)(* ∧ (Stale ≠ Zero) *)*) ⌝)  ∗ 
              pmapsto_def (PhysMemWordImpl.pfn paddr) (PhysMemWordImpl.page_off paddr)  qvalid  mvalid ))
     ))%I.
    
    (** * deprecated we can do the splitting outside *) 
  Definition is_addrspace_extended_id_flags   (m:gmap (word 64) addrspace_names)  lsmap (paddrs:gmap (word 64) nat) (*qp*) : vProp Σ := 
    (
      (** *flaglist mappings *)
      (
       
        ∀ (flagsmaptrue flagsmapfalse:gmap flags nat) flagslist  fg ,  ⌜ (flagsmaptrue !! fg = Some 1  -> flags_set_contains flagslist fg = true) ∧
                                                     (flagsmapfalse !! fg = Some 0  -> flags_set_contains flagslist fg = false) ⌝

      )∗ 
      addr_space_pickup_id_changed m lsmap  paddrs (*qp*) ∗

      (** *previous invariant  *)
      ([∗ map] vaddr ↦ paddr ∈ lsmap,
       ∃ (entry entry0 entry1 entry2  :word 64), L4_L1_ttable_pointstos vaddr entry entry0 entry1 entry2 paddr ∗ ⌜ (pte_paddr_def entry2 vaddr)= paddr⌝ )
    ).

   
       Definition is_addrspace_extended_id (*γ*) m lsmap (*paddr*)  paddrs  : vProp Σ := 
    (
      
      addr_space_pickup_id_changed (*γ*) m lsmap (*paddrs*)  paddrs  ∗

      (** *Page-Table-Walk piece of the invariant  *)
      ([∗ map] vaddr ↦ paddr ∈ lsmap,
       ∃ (entry entry0 entry1 entry2  :word 64), L4_L1_ttable_pointstos vaddr entry entry0 entry1 entry2 paddr ∗ ⌜ (pte_paddr_def entry2 vaddr)= paddr⌝ )
                                                                                            
    ).
       

  Definition P_gasi_id_flags γ (m:gmap (word 64) addrspace_names) lsmap  paddrs (*qp*): vProp Σ :=
    Mstablemap_auth_v  γ m ∗
      is_addrspace_extended_id_flags  m lsmap  paddrs (*qp*).
 
  Definition P_gasi_id_changed  γ m lsmap  paddrs  : vProp Σ :=
    Mstablemap_auth_v γ  m ∗
      is_addrspace_extended_id  m lsmap   paddrs  .
  



     Definition childindex va := 
       ( wshiftll
           (wshiftll va
              (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 30 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))
              ^& WordImpl.concat (WordImpl.zero 32) (natToWord 32 511))
           (WordImpl.concat (WordImpl.zero 56) (WordImpl.from_nat 8 3 ^& WordImpl.concat (WordImpl.zero 2) WO~1~1~1~1~1~1))). 

  Require Import Program.
  Lemma max_word_val : forall n (w : word n), wordToNat w < pow2 n.
  Proof.
    intros n.
    induction n.
    - intros. dependent destruction w. auto with arith.
    - intros. dependent destruction w. simpl.
      destruct b.
      + assert (forall x, x * 2 = x + x) by lia. rewrite H. clear H.
        assert ((forall x y, x < y -> S (x + x) < y + (y + 0))) by lia.
        apply H. apply IHn.
      + assert (forall x, x * 2 = x + x) by lia. rewrite H. clear H.
        assert ((forall x y, x < y -> (x + x) < y + (y + 0))) by lia.
        apply H. apply IHn.
  Qed.
  Lemma Handzero : forall sz (w: word sz), w ^& wzero sz = wzero sz.
  Proof.
    intro sz. induction sz.
    - intros. dependent destruction w. reflexivity.
    - intros. dependent destruction w. unfold wand. simpl.
      fold wand. rewrite IHsz.
      destruct b; reflexivity.
  Qed.

  
  Lemma nine_bit_mask : forall (va:word 64), wordToNat (va ^& (WordImpl.from_nat 64 511)) < 512.
  Proof.
    intros.
    clear dependent Σ.
    assert (Hexp : natToWord 64 511 = WordImpl.concat (wzero 55) WO~1~1~1~1~1~1~1~1~1) by reflexivity.
    assert (H' : wordToNat (va ^& WordImpl.from_nat 64 511) = wordToNat (split1 9 55 va)). {
      unfold WordImpl.from_nat. rewrite Hexp.
      (* This magic incantation simplifies the concat to a concrete word. *)
      compute [WordImpl.concat wzero Word.combine natToWord PeanoNat.Nat.div2 mod2 add_comm n_plus_0 eq_ind_r eq_rec_r eq_sym nat_ind eq_ind eq_rec eq_rect m_plus_S_n].
      repeat dependent destruction va.
      unfold wand. unfold bitwp.
      assert (Handfalse: forall x, x && false = false) by (destruct x; reflexivity).
      repeat rewrite Handfalse.
      unfold split1.
      compute [whd wtl].
      assert (Handtrue: forall x, x && true = x) by (destruct x; reflexivity).
      repeat rewrite Handtrue.
      Print wordToNat.
      assert (Hfold : WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0 = wzero 55) by reflexivity.
      rewrite Hfold.
      Print wordToNat.
      assert (Hunfold : forall x sz (y : word (S sz)), wordToNat (WS x y) =  if x then S (wordToNat y * 2) else wordToNat y * 2) by reflexivity.
      assert (Hzero : wordToNat (wzero 55) = 0) by reflexivity.
      repeat rewrite (Hunfold b).
      repeat rewrite (Hunfold b0).
      repeat rewrite (Hunfold b1).
      repeat rewrite (Hunfold b2).
      repeat rewrite (Hunfold b3).
      repeat rewrite (Hunfold b4).
      repeat rewrite (Hunfold b5).
      repeat rewrite (Hunfold b6).
      repeat rewrite (Hunfold b7).
      repeat rewrite Hzero.
      reflexivity.
    }
    rewrite H'.
    apply max_word_val.
  Qed.
    
  Locate offset_of_vaddr_l4.
  
  Definition Pgasi_with_entry_indices γ   m  lsmap paddrs:=
       (( ⌜ (forall (va:word 64), 
              wordToNat ( offset_of_vaddr_l4 va) < length (seq 0 511)) ∧
              (  forall (va:word 64), 
                  wordToNat ( offset_of_vaddr_l3 va) < length (seq 0 511) ) ∧
            (  forall (va:word 64), 
              wordToNat ( offset_of_vaddr_l2 va) < length (seq 0 511) ) ⌝ ) ∗                                                                           
          P_gasi_id_flags γ   m  lsmap paddrs )%I.
       
     
  (** *Shrinking the address-space invariant by accessing direct mappings for page tables *)  
  Lemma unfold_access_shrink  (*b*) cr3val γ γa  m lsmap  (paddrs: gmap (word 64) nat )(paddr:word 64)  v :
    ⌜m !! cr3val = Some γa⌝ -∗
    (*⌜ paddrs !! paddr = Some v⌝ -∗ *)
    directtable_ptsto γa paddr v 1 -∗
       (P_gasi_id_changed  γ m  lsmap  paddrs   cr3val) ==∗ 
             ( (P_gasi_id_changed  γ m lsmap  (delete paddr paddrs)  cr3val) ∗
                  (∃ qps qpp ( mvalid:word 64) , stable_ptsto γa (paddr ^+ offset) (DfracOwn qps) paddr ∗
                    pmapsto_def (PhysMemWordImpl.pfn paddr) (PhysMemWordImpl.page_off paddr) qpp  mvalid ∗ 
                    
                      

                        (
                          ((⌜(wordToN ( mvalid ^& wone 64) + wordToN (^~ (wone 64)))%N = 0%N ∧ v > 1 ⌝) -∗
                          (⌜v = 2⌝ -∗ [∗ list]i ∈ seq 0 511,
                        ((*∃  q  ,*)
                          directtable_ptsto γa (natToWord 64 ((wordToNat (table_root mvalid)) + i * 8))  (v-1) 1%Qp ∗ 
                            ⌜ 
                            forall va l4 l4eval l3eval l2eval ,
                              (i =  wordToNat
                                      (offset_of_vaddr_l2
                                         (natToWord 64
                                            (wordToNat (table_root l3eval) +
                                               wordToNat
                                                 (offset_of_vaddr_l3
                                                    (natToWord 64
                                                       (wordToNat (table_root l4eval) +
                                                          wordToNat (offset_of_vaddr_l4 (l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE)) * 8)
                                                       ^+ natToWord 64 KERNBASE)) * 8) ^+ natToWord 64 KERNBASE)) ) ∧
                                (table_root l2eval  ^+ wshiftll
                         (wshiftll va (WordImpl.concat (WordImpl.zero 56)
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
                                              (natToWord 64 (wordToNat (table_root l4eval) +
                                                               wordToNat (offset_of_vaddr_l4 (l4 ^+ offset_of_vaddr_l4 va ^+ natToWord 64 KERNBASE)) * 8) ^+ natToWord 64 KERNBASE)) * 8)
                                      ^+ natToWord 64 KERNBASE)) * 8) ^+ offset)
                                    ⌝
                        ) )
                      ))∗
                          (

                           ( ⌜(wordToN ( mvalid ^& wone 64) + wordToN (^~ (wone 64)))%N = 0%N ∧ v > 1 ⌝) -∗
                            (⌜ v > 2 ⌝ -∗ [∗ list]i ∈ seq 0 511,
                        directtable_ptsto γa (natToWord 64 ((wordToNat (table_root mvalid)) + i * 8)) (v-1) 1%Qp ∗
                      ⌜ (v = 4 -> i =  wordToNat (offset_of_vaddr_l4 (wplus  paddr  offset))) ∧
                       (v = 3 -> i =  wordToNat (offset_of_vaddr_l3 (wplus  paddr  offset))) ⌝ )
                     ) ∗
                    (⌜wordToNat (paddr ^+ offsetmin) ≥ wordToNat min_alloc ∧ wordToNat (paddr ^+ offset) < wordToNat max_alloc⌝) ∗
                    (⌜qpp = 1%Qp ↔ (∃ p : positive, (wordToN ( mvalid ^& wone 64) + wordToN (^~ (wone 64)))%N = N.pos p)⌝) ∗
                    ( ⌜∃ (w : word 64) (b : bool), NToWord_overflow 64 (wordToN paddr + wordToN (natToWord 64 KERNBASE)) = (w, b)⌝)
             )) %I .
  Proof.
    Check big_sepM_delete.
    iIntros "%".
    rename H into Haspacelookup1.
    iIntros "Htoken".
    iIntros "Hctx".
    
    iDestruct "Hctx" as "[HMstableauth Hisaddrspaceextended]".
    
    iEval (unfold is_addrspace_extended_id) in "Hisaddrspaceextended".
    iDestruct "Hisaddrspaceextended" as "[Hisaddrspace_pickup HL4L1s ]".
    unfold addr_space_pickup_id_changed.
    iDestruct "Hisaddrspace_pickup" as ( γa') "Hisaddrspace_pickup".
    
    iDestruct "Hisaddrspace_pickup" as "[% [Hstableauth [Hdtableauth [% [%  Hpaddrs]]]]]".
    


    Check big_sepM_delete.
    unfold directtable_ptsto.
    rename H into Haspacelookup2.
    unfold is_addrspace_extended_id.
    assert (γa = γa').
    {
      rewrite Haspacelookup1 in Haspacelookup2.
      inversion Haspacelookup2.
      done.
    }
    subst γa'. 
    iDestruct (ghost_map_lookup with "Hdtableauth Htoken") as "%".
    
    iDestruct (big_sepM_delete with "Hpaddrs") as "[Hreserve Hrest]"; first by eauto.

    
    iDestruct "Hreserve" as  " [Hstablemapsto Hpaddrmapsto]".
        
    iDestruct "Hstablemapsto" as (qps ) "Hstablemapsto".

    iFrame "HMstableauth".

    iDestruct "Hpaddrmapsto" as (qvalid mvalid id) "  [Hchildrenbot [Hchildren [% Hpaddrmapsto]]]".

    iDestruct "Hpaddrmapsto" as "[%Hoff [Htok [%Hfrac Hpmap]]]".
    iDestruct (ghost_map_lookup with "Hdtableauth Htok") as "%".
    assert (v = id). {
      rewrite H in H3. inversion H3. reflexivity.
    }
    subst id.


    iAssert (|==> (addr_space_pickup_id_changed m lsmap  (delete paddr  paddrs) cr3val))%I with "[Hstableauth Hrest Htoken Hdtableauth]" as "Hisaspace".    
    {
      unfold addr_space_pickup_id_changed.
      iExists γa.
      iSplitR.
      done.
      iSplitL "Hstableauth".
      done.
      iSplitR "Hrest".
      {
        unfold directtablemap_auth.
        iMod (ghost_map_delete with "Hdtableauth Htoken").
        done.
      }
      iSplitR.
      {
        done.
      }
      
      
      (* iFrame. *)
      
      
      iFrame "Hrest".
      done.
    }
    iMod "Hisaspace". iModIntro.
    iFrame "Hisaspace".
    iFrame "HL4L1s".
    iExists qps. iExists qvalid. iExists mvalid.
    iFrame "Hstablemapsto".

    iFrame "Hpmap".


    iSplitL "Hchildrenbot".
    {
      
      iFrame "Hchildrenbot".
    }
    iFrame "Hchildren".

    iSplitL. done.
    iSplitL. done.
    done.
  Qed.
End per_addrspace.
