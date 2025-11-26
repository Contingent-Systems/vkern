(*
---------------------------------------------------------------------------------
| Title: machine_lemmas.v                                                        |
+--------------------------------------------------------------------------------+
| Repository:                                                                    |                                                                       
| 2025 (C) _ Systems                                                             |
+--------------------------------------------------------------------------------+
| This module was programmed by _                                                |
+--------------------------------------------------------------------------------|
| Version 0.1.0                                                                  |
+--------------------------------------------------------------------------------+
| CODE DESCRIPTION                                                               |
| Desc: This file includes physical page table offset and entry definitions      |
| State against code probing and updating is also proven as a separate lemma     |
+--------------------------------------------------------------------------------+
| NOTES                                                                          |
|                                                                                |
-------------------------------------------------------------------------------
 *)
From iris.algebra Require Import excl_auth .
From x64iris Require Import  notation x64semantics wp_state_interp gen_reg  reg_rules  machine_defs current_axioms.
From AMD64 Require Import Word Instructions.
           
Lemma ireg_lookup_eq  : forall σ1 rsrc maddr, σ1 !! ir rsrc = Some (num maddr) ->
                                    maddr = (regset_get_num (regToregset σ1) (ir rsrc)).
Proof.
  eauto using reg_lookup_eq.
Qed.

Lemma creg_lookup_eq  : forall σ1 rsrc maddr, σ1 !! cr rsrc = Some (num maddr) ->
                                    maddr = (regset_get_num (regToregset σ1) (cr rsrc)).
Proof.
  eauto using reg_lookup_eq.
Qed.

  Lemma flaglist_lookup_eq  :forall (σ1:Reg) flist, ( σ1 !! (fl rflags)  = Some ( flg flist))   ->   (flg flist = regset_get σ1 (fl rflags)) .
  Proof.

    (**)
    intros.
    unfold regToregset. unfold regset_get_num. unfold regset_get.
    rewrite H.
    done.

Qed.


(** *Lookup Definitions *)
Definition l4e maddr cr3val  := (VirtMemImpl.create_entry_addr
                             cr3val
                             maddr 39 47 VirtMemImpl.thirty9_le47
                             VirtMemImpl.thirty9_lt64 VirtMemImpl.forty7_minus39plus1lt64minus39 VirtMemImpl.pml4_entry_addr_is_64 ).
Definition l4M52 maddr cr3val  := (PhysMemWordImpl.pfn
                         (VirtMemImpl.create_entry_addr
                            cr3val
                             maddr 39 47 VirtMemImpl.thirty9_le47
                            VirtMemImpl.thirty9_lt64 VirtMemImpl.forty7_minus39plus1lt64minus39 VirtMemImpl.pml4_entry_addr_is_64 )).
                        
Definition l4off maddr cr3val := (PhysMemWordImpl.page_off (VirtMemImpl.create_entry_addr
                                        cr3val
                                        maddr 39 47 VirtMemImpl.thirty9_le47
                                        VirtMemImpl.thirty9_lt64 VirtMemImpl.forty7_minus39plus1lt64minus39 VirtMemImpl.pml4_entry_addr_is_64 ) ).

Definition l3e maddr entry :=  (VirtMemImpl.create_entry_addr entry maddr 30 38 VirtMemImpl.thirty_le38 VirtMemImpl.thirty_lt64
                              VirtMemImpl.thirty8_minus30plus1lt64minus30 VirtMemImpl.pdpt_entry_addr_is_64 ).
Definition l3M52 maddr entry := (PhysMemWordImpl.pfn
                               (VirtMemImpl.create_entry_addr entry
                                  maddr 30 38
                                  VirtMemImpl.thirty_le38 VirtMemImpl.thirty_lt64
                                  VirtMemImpl.thirty8_minus30plus1lt64minus30 VirtMemImpl.pdpt_entry_addr_is_64 )  ).
Definition l3off maddr entry := (PhysMemWordImpl.page_off
                               (VirtMemImpl.create_entry_addr entry
                                  maddr  30 38
                                  VirtMemImpl.thirty_le38 VirtMemImpl.thirty_lt64 VirtMemImpl.thirty8_minus30plus1lt64minus30
                                  VirtMemImpl.pdpt_entry_addr_is_64 )
                            ).

Definition l2e maddr entry := (VirtMemImpl.create_entry_addr entry
                                 maddr 21 29
                                 VirtMemImpl.twenty1_le29 VirtMemImpl.twenty1_lt64
                                 VirtMemImpl.twenty9_minus21plus1lt64minus21
                                 VirtMemImpl.pde_entry_addr_is_64).

Definition l2off maddr entry := (PhysMemWordImpl.page_off
                               (VirtMemImpl.create_entry_addr entry
                                  maddr  21 29
                                  VirtMemImpl.twenty1_le29
                                  VirtMemImpl.twenty1_lt64
                                  VirtMemImpl.twenty9_minus21plus1lt64minus21
                                  VirtMemImpl.pde_entry_addr_is_64 )).

Definition l2M52 maddr entry := (PhysMemWordImpl.pfn
                               (VirtMemImpl.create_entry_addr entry
                                  maddr 21 29
                                  VirtMemImpl.twenty1_le29 VirtMemImpl.twenty1_lt64
                                  VirtMemImpl.twenty9_minus21plus1lt64minus21
                                  VirtMemImpl.pde_entry_addr_is_64)).
Definition l1e maddr entry := (VirtMemImpl.create_entry_addr entry
                                 maddr 12 20
                                 VirtMemImpl.twelve_le20
                                 VirtMemImpl.twelve_lt64
                                 VirtMemImpl.twenty_minus12plus1lt64minus12
                                 VirtMemImpl.pde_entry_addr_is_64).
Definition l1M52 maddr entry := (PhysMemWordImpl.pfn
                               (VirtMemImpl.create_entry_addr entry
                                  maddr 12 20
                                  VirtMemImpl.twelve_le20
                                  VirtMemImpl.twelve_lt64
                                  VirtMemImpl.twenty_minus12plus1lt64minus12
                                  VirtMemImpl.pde_entry_addr_is_64)).
Definition l1off maddr entry := (PhysMemWordImpl.page_off
                               (VirtMemImpl.create_entry_addr entry
                                  maddr 12 20
                                  VirtMemImpl.twelve_le20
                                  VirtMemImpl.twelve_lt64
                                  VirtMemImpl.twenty_minus12plus1lt64minus12
                                  VirtMemImpl.pde_entry_addr_is_64)).

Definition paddrM52 paddr maddr:=
  (PhysMemWordImpl.pfn
     (WordImpl.concat
        (WordImpl.shift_dropn
           (WordImpl.concat VirtMemImpl.zero12
              (WordImpl.concat
                 (WordImpl.concat
                    (WordImpl.bitrange
                       paddr 12 51
                       VirtMemImpl.twelve_le51 VirtMemImpl.twelve_lt64 VirtMemImpl.fifty1_minus12plus1lt64minus12)
                    (WordImpl.bitrange maddr 3 11
                       VirtMemImpl.three_le11
                       VirtMemImpl.three_lt64
                       VirtMemImpl.eleven_minus3plus1lt64minus3))
                 VirtMemImpl.zero3)) 3 VirtMemImpl.three_lt64)
        (WordImpl.bitrange maddr 0 2 VirtMemImpl.zero_le2 VirtMemImpl.zero_lt64 VirtMemImpl.two_minus0plus1lt64minus0))).

Definition paddroff paddr maddr :=
  (PhysMemWordImpl.page_off
     (WordImpl.concat
        (WordImpl.shift_dropn
           (WordImpl.concat VirtMemImpl.zero12
              (WordImpl.concat
                 (WordImpl.concat
                    (WordImpl.bitrange
                       paddr 12 51 VirtMemImpl.twelve_le51
                       VirtMemImpl.twelve_lt64 VirtMemImpl.fifty1_minus12plus1lt64minus12)
                    (WordImpl.bitrange maddr 3 11 VirtMemImpl.three_le11 VirtMemImpl.three_lt64 VirtMemImpl.eleven_minus3plus1lt64minus3)) VirtMemImpl.zero3)) 3 VirtMemImpl.three_lt64)
        (WordImpl.bitrange maddr 0 2 VirtMemImpl.zero_le2 VirtMemImpl.zero_lt64 VirtMemImpl.two_minus0plus1lt64minus0))).

Definition wpageM52 maddr paddr := 
             (PhysMemWordImpl.pfn ( WordImpl.concat
                    (WordImpl.shift_dropn
                       (VirtMemImpl.create_entry_addr paddr maddr 3 11 VirtMemImpl.three_le11 VirtMemImpl.three_lt64 VirtMemImpl.eleven_minus3plus1lt64minus3
                          VirtMemImpl.phys_addr_is_64) 3 VirtMemImpl.three_lt64)
                    (WordImpl.bitrange maddr 0 2 VirtMemImpl.zero_le2 VirtMemImpl.zero_lt64 VirtMemImpl.two_minus0plus1lt64minus0))).

Definition wpageoff maddr paddr := 
             (PhysMemWordImpl.page_off
                              (WordImpl.concat
                                 (WordImpl.shift_dropn
                                    (VirtMemImpl.create_entry_addr paddr maddr 3 11 VirtMemImpl.three_le11 VirtMemImpl.three_lt64
                                       VirtMemImpl.eleven_minus3plus1lt64minus3 VirtMemImpl.phys_addr_is_64) 3 VirtMemImpl.three_lt64)
                                 (WordImpl.bitrange maddr 0 2 VirtMemImpl.zero_le2 VirtMemImpl.zero_lt64 VirtMemImpl.two_minus0plus1lt64minus0))).


Definition paddr maddr entry :=   (VirtMemImpl.fix_for_pte
                               (VirtMemImpl.create_entry_addr entry
                                  maddr 3 11
                                  VirtMemImpl.three_le11 VirtMemImpl.three_lt64
                                  VirtMemImpl.eleven_minus3plus1lt64minus3
                                  VirtMemImpl.phys_addr_is_64)
                               maddr).
Definition wpaddr paddr r σ1 := ( PhysMemWordImpl.pfn (WordImpl.concat
                                                         (WordImpl.shift_dropn
                                                            (VirtMemImpl.create_entry_addr paddr (regset_get_num (regToregset σ1.(reg)) (ir r)) 3 11
                                                               VirtMemImpl.three_le11
                                                               VirtMemImpl.three_lt64
                                                               VirtMemImpl.eleven_minus3plus1lt64minus3
                                                               VirtMemImpl.phys_addr_is_64) 3
                                                            VirtMemImpl.three_lt64)
                                                         (WordImpl.bitrange (regset_get_num (regToregset σ1.(reg)) (ir r)) 0 2
                                                            VirtMemImpl.zero_le2
                                                            VirtMemImpl.zero_lt64
                                                            VirtMemImpl.two_minus0plus1lt64minus0))).
Definition addr_l1 entry maddr := (VirtMemImpl.create_entry_addr entry
                                                                 maddr 12 20
                                                                 VirtMemImpl.twelve_le20
                                                                 VirtMemImpl.twelve_lt64
                                                                 VirtMemImpl.twenty_minus12plus1lt64minus12
                                                                 VirtMemImpl.pde_entry_addr_is_64) .

Definition pte_paddr_def entry vaddr :=  (WordImpl.concat (WordImpl.shift_dropn
                                                             (VirtMemImpl.create_entry_addr
                                                                entry          
                                                                vaddr 3 11 VirtMemImpl.three_le11 VirtMemImpl.three_lt64 VirtMemImpl.eleven_minus3plus1lt64minus3 VirtMemImpl.phys_addr_is_64) 3 VirtMemImpl.three_lt64)
                                                          (WordImpl.bitrange vaddr  0 2 VirtMemImpl.zero_le2 VirtMemImpl.zero_lt64 VirtMemImpl.two_minus0plus1lt64minus0)) .


Definition pfn_entry σ1 (r:ireg) :=
   (PhysMemWordImpl.pfn
          (VirtMemImpl.create_entry_addr
             (regset_get_num (regToregset σ1.(reg)) (cr cr3) )
             (regset_get_num (regToregset σ1.(reg)) (ir r)) 39 47 VirtMemImpl.thirty9_le47
             VirtMemImpl.thirty9_lt64
             VirtMemImpl.forty7_minus39plus1lt64minus39
             VirtMemImpl.pml4_entry_addr_is_64 )
   ).

Definition pfn_entry_abs σ1 maddr :=
   (PhysMemWordImpl.pfn
          (VirtMemImpl.create_entry_addr
             (regset_get_num (regToregset σ1.(reg)) (cr cr3) )
             (proj1_sig (VirtMemImpl.address_minus (exist _ maddr I)  w8_64_aligned)) 39 47 VirtMemImpl.thirty9_le47
             VirtMemImpl.thirty9_lt64
             VirtMemImpl.forty7_minus39plus1lt64minus39
             VirtMemImpl.pml4_entry_addr_is_64 )
   ).

Definition pfn_entry_min σ1 maddr :=
   (PhysMemWordImpl.pfn
          (VirtMemImpl.create_entry_addr
             (regset_get_num (regToregset σ1.(reg)) (cr cr3) )
             (proj1_sig (VirtMemImpl.address_minus (exist _ maddr I)  w8_64_aligned)) 39 47 VirtMemImpl.thirty9_le47
             VirtMemImpl.thirty9_lt64
             VirtMemImpl.forty7_minus39plus1lt64minus39
             VirtMemImpl.pml4_entry_addr_is_64 )).
          
Definition pfn_entry_o σ1 (r :ireg) off :=
    (PhysMemWordImpl.pfn
          (VirtMemImpl.create_entry_addr
             (regset_get_num (regToregset σ1.(reg)) (cr cr3) )
             (regset_get_num (regToregset σ1.(reg)) (ir r)^+ WordImpl.concat (WordImpl.zero 32) off) 39 47 VirtMemImpl.thirty9_le47
             VirtMemImpl.thirty9_lt64
             VirtMemImpl.forty7_minus39plus1lt64minus39
             VirtMemImpl.pml4_entry_addr_is_64 )
    ).
Definition pfn_entry_rel8 σ1 (r :ireg) off :=
    (PhysMemWordImpl.pfn
          (VirtMemImpl.create_entry_addr
             (regset_get_num (regToregset σ1.(reg)) (cr cr3) )
             (WordImpl.wplus (regset_get_num (regToregset σ1.(reg)) (ir r)) (sign_extend_to (natToWord 8 off) 64 le_8_64 le_1_8)) 39 47 VirtMemImpl.thirty9_le47
             VirtMemImpl.thirty9_lt64
             VirtMemImpl.forty7_minus39plus1lt64minus39
             VirtMemImpl.pml4_entry_addr_is_64 )
    ).

Definition pfn_entry_rel32 σ1 (r :ireg) (off:word 32) :=
    (PhysMemWordImpl.pfn
          (VirtMemImpl.create_entry_addr
             (regset_get_num (regToregset σ1.(reg)) (cr cr3) )
             (WordImpl.wplus (regset_get_num (regToregset σ1.(reg)) (ir r)) (sign_extend_to (natToWord 8 (wordToNat off)) 64 le_8_64 le_1_8)) 39 47 VirtMemImpl.thirty9_le47
             VirtMemImpl.thirty9_lt64
             VirtMemImpl.forty7_minus39plus1lt64minus39
             VirtMemImpl.pml4_entry_addr_is_64 )
    ).

Definition pfn4_entry σ1 (r:ireg) :=
   (PhysMemWordImpl.pfn
          (VirtMemImpl.create_entry_addr
             (regset_get_num (regToregset σ1.(reg)) (cr cr3) )
             (regset_get_num (regToregset σ1.(reg)) (ir r)) 39 47 VirtMemImpl.thirty9_le47
             VirtMemImpl.thirty9_lt64
             VirtMemImpl.forty7_minus39plus1lt64minus39
             VirtMemImpl.pml4_entry_addr_is_64 )
       ).
Definition pfn4_entry_o σ1 (r :ireg) off :=
    (PhysMemWordImpl.pfn
          (VirtMemImpl.create_entry_addr
             (regset_get_num (regToregset σ1.(reg)) (cr cr3) )
             (regset_get_num (regToregset σ1.(reg)) (ir r)^+ WordImpl.concat (WordImpl.zero 32) off) 39 47 VirtMemImpl.thirty9_le47
             VirtMemImpl.thirty9_lt64
             VirtMemImpl.forty7_minus39plus1lt64minus39
             VirtMemImpl.pml4_entry_addr_is_64 )
    ).
Definition pfn4_entry_rel8 σ1 (r :ireg) off :=
    (PhysMemWordImpl.pfn
          (VirtMemImpl.create_entry_addr
             (regset_get_num (regToregset σ1.(reg)) (cr cr3) )
             (WordImpl.wplus (regset_get_num (regToregset σ1.(reg)) (ir r)) (sign_extend_to (natToWord 8 off) 64 le_8_64 le_1_8))39 47 VirtMemImpl.thirty9_le47
             VirtMemImpl.thirty9_lt64
             VirtMemImpl.forty7_minus39plus1lt64minus39
             VirtMemImpl.pml4_entry_addr_is_64 )
    ).

Definition pfn4_entry_rel32 σ1 (r :ireg) off :=
    (PhysMemWordImpl.pfn
          (VirtMemImpl.create_entry_addr
             (regset_get_num (regToregset σ1.(reg)) (cr cr3) )
             (WordImpl.wplus (regset_get_num (regToregset σ1.(reg)) (ir r)) (sign_extend_to (natToWord 32 off) 64 le_32_64 le_1_32))39 47 VirtMemImpl.thirty9_le47
             VirtMemImpl.thirty9_lt64
             VirtMemImpl.forty7_minus39plus1lt64minus39
             VirtMemImpl.pml4_entry_addr_is_64 )
    ).

Definition page4_off_entry  σ1 (r:ireg) :=  (PhysMemWordImpl.page_off
                        (VirtMemImpl.create_entry_addr
                             (regset_get_num (regToregset σ1.(reg)) (cr cr3) )
                             (regset_get_num (regToregset σ1.(reg)) (ir r)) 39 47
                             VirtMemImpl.thirty9_le47 VirtMemImpl.thirty9_lt64
                             VirtMemImpl.forty7_minus39plus1lt64minus39
                             VirtMemImpl.pml4_entry_addr_is_64 )).

Definition page4_off_entry_o  σ1 (r:ireg) off := 
             (PhysMemWordImpl.page_off
                        (VirtMemImpl.create_entry_addr
                             (regset_get_num (regToregset σ1.(reg)) (cr cr3) )
                             (regset_get_num (regToregset σ1.(reg)) (ir r)^+ WordImpl.concat (WordImpl.zero 32) off) 39 47
                             VirtMemImpl.thirty9_le47 VirtMemImpl.thirty9_lt64
                             VirtMemImpl.forty7_minus39plus1lt64minus39
                             VirtMemImpl.pml4_entry_addr_is_64 )).

Definition page4_off_entry_rel8  σ1 (r:ireg) off := 
             (PhysMemWordImpl.page_off
                        (VirtMemImpl.create_entry_addr
                             (regset_get_num (regToregset σ1.(reg)) (cr cr3) )
                             (WordImpl.wplus (regset_get_num (regToregset σ1.(reg)) (ir r)) (sign_extend_to (natToWord 8 off) 64 le_8_64 le_1_8)) 39 47
                             VirtMemImpl.thirty9_le47 VirtMemImpl.thirty9_lt64
                             VirtMemImpl.forty7_minus39plus1lt64minus39
                             VirtMemImpl.pml4_entry_addr_is_64 )).

Definition page4_off_entry_rel32  σ1 (r:ireg) off := 
             (PhysMemWordImpl.page_off
                        (VirtMemImpl.create_entry_addr
                             (regset_get_num (regToregset σ1.(reg)) (cr cr3) )
                             (WordImpl.wplus (regset_get_num (regToregset σ1.(reg)) (ir r)) (sign_extend_to (natToWord 32 off) 64 le_32_64 le_1_32)) 39 47
                             VirtMemImpl.thirty9_le47 VirtMemImpl.thirty9_lt64
                             VirtMemImpl.forty7_minus39plus1lt64minus39
                             VirtMemImpl.pml4_entry_addr_is_64 )).

Definition level_4_addr_o  σ1 r off  := (l4M52 (regset_get_num (regToregset σ1.(reg)) (ir r) ^+ WordImpl.concat (WordImpl.zero 32) off)
                                           (regset_get_num (regToregset σ1.(reg)) (cr cr3) )).
Definition level_4_addr_rel8  σ1 r off  := (l4M52 (WordImpl.wplus (regset_get_num (regToregset σ1.(reg)) (ir r)) (sign_extend_to (natToWord 8 off) 64 le_8_64 le_1_8))
                                           (regset_get_num (regToregset σ1.(reg)) (cr cr3) )).

Definition level_4_addr_rel32  σ1 r off  := (l4M52 (WordImpl.wplus (regset_get_num (regToregset σ1.(reg)) (ir r)) (sign_extend_to (natToWord 32 off) 64 le_32_64 le_1_32))
                                              (regset_get_num (regToregset σ1.(reg)) (cr cr3) )).

Definition level_4_addr σ1 r := (l4M52 (regset_get_num (regToregset σ1.(reg)) (ir r))
                              (regset_get_num (regToregset σ1.(reg)) (cr cr3) )).
Definition level_4_off_index σ1 r := l4off (regset_get_num (regToregset σ1.(reg)) (ir r))
                            (regset_get_num (regToregset σ1.(reg)) (cr cr3) ).

Definition level_4_page_off σ1 r :=
    (PhysMemWordImpl.page_off
                        (VirtMemImpl.create_entry_addr
                             (regset_get_num (regToregset σ1.(reg)) (cr cr3) )
                             (regset_get_num (regToregset σ1.(reg)) (ir r)) 39 47
                             VirtMemImpl.thirty9_le47 VirtMemImpl.thirty9_lt64
                             VirtMemImpl.forty7_minus39plus1lt64minus39
                             VirtMemImpl.pml4_entry_addr_is_64 )).


Lemma core_page_walk_probe : forall
    (σ1 : machine_base.state) cr3val paddr (maddr:word 64) entry entry0 entry1 entry2 mv
    (σd2 σd1 σd0 σd5 σd6 : gmap (word 12) (word 64))
    (H : σ1.(mem) !! l4M52 maddr cr3val = Some σd2)
    (H0 : σd2 !! l4off maddr cr3val = Some entry)
    (H1 : σ1.(mem) !! l3M52 maddr entry = Some σd1)
    (H2 : σd1 !! l3off maddr entry = Some entry0)
    (H3 : σ1.(mem) !! l2M52 maddr entry0 = Some σd0)
    (H4 : σd0 !! l2off maddr entry0 = Some entry1)
    (H5 : σ1.(mem) !! l1M52 maddr entry1 = Some σd5)
    (H6 : σd5 !! l1off maddr entry1 = Some entry2)
    (H7 : σ1.(mem) !! PhysMemWordImpl.pfn paddr = Some σd6)
    (H8 : σd6 !! PhysMemWordImpl.page_off paddr = Some mv)
    (Hpaddr_eq : pte_paddr_def entry2 maddr = paddr)
    (Hbit4 : WordImpl.getbit entry (0 ↾ VirtMemImpl.zero_lt64) = true)
    (Hbit3 : WordImpl.getbit entry0 (0 ↾ VirtMemImpl.zero_lt64) = true)
    (Hbit2 : WordImpl.getbit entry1 (0 ↾ VirtMemImpl.zero_lt64) = true)
    (Hbit1 : WordImpl.getbit entry2 (0 ↾ VirtMemImpl.zero_lt64) = true),
    memory_probe (VirtMemImpl.virtmem (memToPhysMem σ1.(mem)) (cr3val ↾ I)) maddr 
    = inl tt.
Proof.
  intros.
  unfold memory_probe .
  
  unfold VirtMemImpl.code_probe .
  unfold VirtMemImpl.translate_top_level.
  unfold VirtMemImpl.translate_using_linear_addr_range.
  
  (* Find the page for the L4. *)
  unfold PhysMemWordImpl.load. unfold memToPhysMem.
  rewrite H.
  (* Get the entry from the L4 *)
  unfold l4off in H0.
  unfold proj1_sig.
  rewrite H0.
  unfold VirtMemImpl.translate_from_pml4e .
  unfold  VirtMemImpl.check_fault_and_continue .
  rewrite Hbit4.
  (* Get the L3 page *)
  unfold VirtMemImpl.translate_using_linear_addr_range.
  unfold PhysMemWordImpl.load. unfold memToPhysMem.
  rewrite H1.
  rewrite H2.
  unfold VirtMemImpl.translate_from_pdpte .
  unfold VirtMemImpl.check_fault_and_continue.
  rewrite Hbit3.
  (* Get the L2 page *)
  unfold VirtMemImpl.translate_using_linear_addr_range.
  unfold PhysMemWordImpl.load. unfold memToPhysMem.
  rewrite H3.
  rewrite H4.
  unfold VirtMemImpl.translate_from_pde .
  unfold  VirtMemImpl.check_fault_and_continue.
  rewrite Hbit2.
  (* Get the L1 page *)
  unfold VirtMemImpl.translate_using_linear_addr_range.
  unfold PhysMemWordImpl.load. unfold memToPhysMem.
  rewrite H5.
  rewrite H6.
  unfold VirtMemImpl.translate_from_pte .
  unfold  VirtMemImpl.check_fault_and_continue .
  rewrite Hbit1.
  (* Data page *)
  unfold VirtMemImpl.fix_for_pte.
  
  unfold proj1_sig.
  unfold pte_paddr_def in Hpaddr_eq.
  rewrite Hpaddr_eq.

  unfold PhysMemWordImpl.probe .
  
  rewrite H7.
  rewrite H8.
  reflexivity.
Qed.

Lemma core_page_walk : forall
    (σ1 : machine_base.state) cr3val paddr maddr entry entry0 entry1 entry2 mv
    (σd2 σd1 σd0 σd5 σd6 : gmap (word 12) (word 64))
    (H : σ1.(mem) !! l4M52 maddr cr3val = Some σd2)
    (H0 : σd2 !! l4off maddr cr3val = Some entry)
    (H1 : σ1.(mem) !! l3M52 maddr entry = Some σd1)
    (H2 : σd1 !! l3off maddr entry = Some entry0)
    (H3 : σ1.(mem) !! l2M52 maddr entry0 = Some σd0)
    (H4 : σd0 !! l2off maddr entry0 = Some entry1)
    (H5 : σ1.(mem) !! l1M52 maddr entry1 = Some σd5)
    (H6 : σd5 !! l1off maddr entry1 = Some entry2)
    (H7 : σ1.(mem) !! PhysMemWordImpl.pfn paddr = Some σd6)
    (H8 : σd6 !! PhysMemWordImpl.page_off paddr = Some mv)
    (Hpaddr_eq : pte_paddr_def entry2 maddr = paddr)
    (Hbit4 : WordImpl.getbit entry (0 ↾ VirtMemImpl.zero_lt64) = true)
    (Hbit3 : WordImpl.getbit entry0 (0 ↾ VirtMemImpl.zero_lt64) = true)
    (Hbit2 : WordImpl.getbit entry1 (0 ↾ VirtMemImpl.zero_lt64) = true)
    (Hbit1 : WordImpl.getbit entry2 (0 ↾ VirtMemImpl.zero_lt64) = true),
    memory_get (VirtMemImpl.virtmem (memToPhysMem σ1.(mem)) (cr3val ↾ I)) (maddr ↾ I)
    = inl mv.
Proof.
  intros.
  unfold memory_get .
  
  unfold VirtMemImpl.load .
  unfold VirtMemImpl.translate .
  unfold VirtMemImpl.translate_top_level.
  unfold VirtMemImpl.translate_using_linear_addr_range.
  
  (* Find the page for the L4. *)
  unfold PhysMemWordImpl.load. unfold memToPhysMem.
  rewrite H.
  (* Get the entry from the L4 *)
  unfold l4off in H0.
  unfold proj1_sig.
  rewrite H0.
  unfold VirtMemImpl.translate_from_pml4e .
  unfold  VirtMemImpl.check_fault_and_continue .
  rewrite Hbit4.
  (* Get the L3 page *)
  unfold VirtMemImpl.translate_using_linear_addr_range.
  unfold PhysMemWordImpl.load. unfold memToPhysMem.
  rewrite H1.
  rewrite H2.
  unfold VirtMemImpl.translate_from_pdpte .
  unfold VirtMemImpl.check_fault_and_continue.
  rewrite Hbit3.
  (* Get the L2 page *)
  unfold VirtMemImpl.translate_using_linear_addr_range.
  unfold PhysMemWordImpl.load. unfold memToPhysMem.
  rewrite H3.
  rewrite H4.
  unfold VirtMemImpl.translate_from_pde .
  unfold  VirtMemImpl.check_fault_and_continue.
  rewrite Hbit2.
  (* Get the L1 page *)
  unfold VirtMemImpl.translate_using_linear_addr_range.
  unfold PhysMemWordImpl.load. unfold memToPhysMem.
  rewrite H5.
  rewrite H6.
  unfold VirtMemImpl.translate_from_pte .
  unfold  VirtMemImpl.check_fault_and_continue .
  rewrite Hbit1.
  (* Data page *)
  unfold VirtMemImpl.fix_for_pte.
  
  unfold proj1_sig.
  unfold pte_paddr_def in Hpaddr_eq.
  rewrite Hpaddr_eq.
  
  rewrite H7.
  rewrite H8.
  reflexivity.
Qed.

Print VirtMemImpl.virtmem64.
 Lemma core_page_walk_replace : forall
    (σ1 : machine_base.state) cr3val paddr (maddr:word 64) entry entry0 entry1 entry2 mv 
    (σd2 σd1 σd0 σd5 σd6 : gmap (word 12) (word 64))
    (H : σ1.(mem) !! l4M52 maddr cr3val = Some σd2)
    (H0 : σd2 !! l4off maddr cr3val = Some entry)
    (H1 : σ1.(mem) !! l3M52 maddr entry = Some σd1)
    (H2 : σd1 !! l3off maddr entry = Some entry0)
    (H3 : σ1.(mem) !! l2M52 maddr entry0 = Some σd0)
    (H4 : σd0 !! l2off maddr entry0 = Some entry1)
    (H5 : σ1.(mem) !! l1M52 maddr entry1 = Some σd5)
    (H6 : σd5 !! l1off maddr entry1 = Some entry2)
    (H7 : σ1.(mem) !! PhysMemWordImpl.pfn paddr = Some σd6)
    (H8 : σd6 !! PhysMemWordImpl.page_off paddr = Some mv)
    (Hpaddr_eq : pte_paddr_def entry2 maddr = paddr)
    (Hbit4 : WordImpl.getbit entry (0 ↾ VirtMemImpl.zero_lt64) = true)
    (Hbit3 : WordImpl.getbit entry0 (0 ↾ VirtMemImpl.zero_lt64) = true)
    (Hbit2 : WordImpl.getbit entry1 (0 ↾ VirtMemImpl.zero_lt64) = true)
    (Hbit1 : WordImpl.getbit entry2 (0 ↾ VirtMemImpl.zero_lt64) = true),
    memory_replace (VirtMemImpl.virtmem (memToPhysMem σ1.(mem)) (cr3val ↾ I)) ( maddr ↾ I)  
    =  (λ new : WordImpl.word 64, inl (VirtMemImpl.virtmem (<[PhysMemWordImpl.pfn paddr:=<[PhysMemWordImpl.page_off paddr:=new]> σd6]> σ1.(mem)) (cr3val ↾ I))) .
Proof.
  intros.
  unfold memory_replace .
  
  unfold VirtMemImpl.store.
  unfold VirtMemImpl.translate.
  unfold VirtMemImpl.translate_top_level.
  unfold VirtMemImpl.translate_using_linear_addr_range.
  unfold  PhysMemWordImpl.load.
  
  (* Find the page for the L4. *)
  unfold  VirtMemImpl.store. unfold memToPhysMem.
  unfold PhysMemWordImpl.store.
  rewrite H.
  (* Get the entry from the L4 *)
  unfold l4off in H0.
  unfold proj1_sig.
  rewrite H0.
  unfold VirtMemImpl.translate_from_pml4e .
  unfold  VirtMemImpl.check_fault_and_continue .
  rewrite Hbit4.
  (* Get the L3 page *)
  unfold VirtMemImpl.translate_using_linear_addr_range.
  unfold PhysMemWordImpl.load. unfold memToPhysMem.
  rewrite H1.
  rewrite H2.
  unfold VirtMemImpl.translate_from_pdpte .
  unfold VirtMemImpl.check_fault_and_continue.
  rewrite Hbit3.
  (* Get the L2 page *)
  unfold VirtMemImpl.translate_using_linear_addr_range.
  unfold PhysMemWordImpl.load. unfold memToPhysMem.
  rewrite H3.
  rewrite H4.
  unfold VirtMemImpl.translate_from_pde .
  unfold  VirtMemImpl.check_fault_and_continue.
  rewrite Hbit2.
  (* Get the L1 page *)
  unfold VirtMemImpl.translate_using_linear_addr_range.
  unfold PhysMemWordImpl.load. unfold memToPhysMem.
  rewrite H5.
  rewrite H6.
  unfold VirtMemImpl.translate_from_pte .
  unfold  VirtMemImpl.check_fault_and_continue .
  rewrite Hbit1.
  (* Data page *)
  unfold VirtMemImpl.fix_for_pte.
  
  unfold proj1_sig.
  unfold pte_paddr_def in Hpaddr_eq.
  rewrite Hpaddr_eq.
  unfold sret.


  
  rewrite H7.
(*  rewrite H8.*)
  reflexivity.
Qed.


Lemma core_page_walk_update : forall
    (σ1 : machine_base.state) cr3val paddr maddr entry entry0 entry1 entry2 mv rv
    (σd2 σd1 σd0 σd5 σd6 : gmap (word 12) (word 64))
    (H : σ1.(mem) !! l4M52 maddr cr3val = Some σd2)
    (H0 : σd2 !! l4off maddr cr3val = Some entry)
    (H1 : σ1.(mem) !! l3M52 maddr entry = Some σd1)
    (H2 : σd1 !! l3off maddr entry = Some entry0)
    (H3 : σ1.(mem) !! l2M52 maddr entry0 = Some σd0)
    (H4 : σd0 !! l2off maddr entry0 = Some entry1)
    (H5 : σ1.(mem) !! l1M52 maddr entry1 = Some σd5)
    (H6 : σd5 !! l1off maddr entry1 = Some entry2)
    (H7 : σ1.(mem) !! PhysMemWordImpl.pfn paddr = Some σd6)
    (H8 : σd6 !! PhysMemWordImpl.page_off paddr = Some mv)
    (Hpaddr_eq : pte_paddr_def entry2 maddr = paddr)
    (Hbit4 : WordImpl.getbit entry (0 ↾ VirtMemImpl.zero_lt64) = true)
    (Hbit3 : WordImpl.getbit entry0 (0 ↾ VirtMemImpl.zero_lt64) = true)
    (Hbit2 : WordImpl.getbit entry1 (0 ↾ VirtMemImpl.zero_lt64) = true)
    (Hbit1 : WordImpl.getbit entry2 (0 ↾ VirtMemImpl.zero_lt64) = true),
    memory_replace (VirtMemImpl.virtmem (memToPhysMem σ1.(mem)) (cr3val ↾ I)) (maddr ↾ I) rv
    = inl (VirtMemImpl.virtmem (<[PhysMemWordImpl.pfn paddr:=<[PhysMemWordImpl.page_off paddr:=rv]>
                                             σd6]> σ1.(mem)) (cr3val ↾ I)).
Proof.
  intros.
      unfold memory_replace.
      unfold VirtMemImpl.store.
      unfold VirtMemImpl.translate.
      unfold VirtMemImpl.translate_top_level.
      unfold VirtMemImpl.translate_using_linear_addr_range.

     (* Find the page for the L4. *)
      unfold PhysMemWordImpl.load. unfold memToPhysMem.
      rewrite H.
      (* Get the entry from the L4 *)
      rewrite H0.
      unfold VirtMemImpl.translate_from_pml4e .
      unfold  VirtMemImpl.check_fault_and_continue .
      rewrite Hbit4.
      (* Get the L3 page *)
      unfold VirtMemImpl.translate_using_linear_addr_range.
      unfold PhysMemWordImpl.load. unfold memToPhysMem.
      rewrite H1.
      rewrite H2.
      unfold VirtMemImpl.translate_from_pdpte .
      unfold VirtMemImpl.check_fault_and_continue.
      rewrite Hbit3.
      (* Get the L2 page *)
      unfold VirtMemImpl.translate_using_linear_addr_range.
      unfold PhysMemWordImpl.load. unfold memToPhysMem.
      rewrite H3.
      rewrite H4.
      unfold VirtMemImpl.translate_from_pde .
      unfold  VirtMemImpl.check_fault_and_continue.
      rewrite Hbit2.
      (* Get the L1 page *)
      unfold VirtMemImpl.translate_using_linear_addr_range.
      unfold PhysMemWordImpl.load. unfold memToPhysMem.
      rewrite H5.
      rewrite H6.
      unfold VirtMemImpl.translate_from_pte .
      unfold  VirtMemImpl.check_fault_and_continue .
      rewrite Hbit1.
      (* Data page *)
      unfold PhysMemWordImpl.store.
      unfold VirtMemImpl.fix_for_pte.
      unfold pte_paddr_def in Hpaddr_eq. rewrite Hpaddr_eq.
      unfold proj1_sig.
      rewrite H7.
      unfold proj1_sig.
  reflexivity.
Qed.

(********************************************)
(********************************************)
Lemma core_page_walk_probe_min : forall
    (σ1 : machine_base.state) cr3val paddr (maddr:word 64) (off:word 32) entry entry0 entry1 entry2 mv
    (σd2 σd1 σd0 σd5 σd6 : gmap (word 12) (word 64))
    (H : σ1.(mem) !! l4M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) cr3val = Some σd2)
    (H0 : σd2 !! l4off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) cr3val = Some entry)
    (H1 : σ1.(mem) !! l3M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry = Some σd1)
    (H2 : σd1 !! l3off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry = Some entry0)
    (H3 : σ1.(mem) !! l2M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry0 = Some σd0)
    (H4 : σd0 !! l2off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry0 = Some entry1)
    (H5 : σ1.(mem) !! l1M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry1 = Some σd5)
    (H6 : σd5 !! l1off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry1 = Some entry2)
    (H7 : σ1.(mem) !! PhysMemWordImpl.pfn paddr = Some σd6)
    (H8 : σd6 !! PhysMemWordImpl.page_off paddr = Some mv)
    (Hpaddr_eq : pte_paddr_def entry2 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) = paddr)
    (Hbit4 : WordImpl.getbit entry (0 ↾ VirtMemImpl.zero_lt64) = true)
    (Hbit3 : WordImpl.getbit entry0 (0 ↾ VirtMemImpl.zero_lt64) = true)
    (Hbit2 : WordImpl.getbit entry1 (0 ↾ VirtMemImpl.zero_lt64) = true)
    (Hbit1 : WordImpl.getbit entry2 (0 ↾ VirtMemImpl.zero_lt64) = true),
    memory_probe (VirtMemImpl.virtmem (memToPhysMem σ1.(mem)) (cr3val ↾ I)) (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) 
    = inl tt.
Proof.
  intros.
  unfold memory_probe .
  
  unfold VirtMemImpl.code_probe .
  unfold VirtMemImpl.translate_top_level.
  unfold VirtMemImpl.translate_using_linear_addr_range.
  
  (* Find the page for the L4. *)
  unfold PhysMemWordImpl.load. unfold memToPhysMem.
  rewrite H.
  (* Get the entry from the L4 *)
  unfold l4off in H0.
  unfold proj1_sig.
  rewrite H0.
  unfold VirtMemImpl.translate_from_pml4e .
  unfold  VirtMemImpl.check_fault_and_continue .
  rewrite Hbit4.
  (* Get the L3 page *)
  unfold VirtMemImpl.translate_using_linear_addr_range.
  unfold PhysMemWordImpl.load. unfold memToPhysMem.
  rewrite H1.
  rewrite H2.
  unfold VirtMemImpl.translate_from_pdpte .
  unfold VirtMemImpl.check_fault_and_continue.
  rewrite Hbit3.
  (* Get the L2 page *)
  unfold VirtMemImpl.translate_using_linear_addr_range.
  unfold PhysMemWordImpl.load. unfold memToPhysMem.
  rewrite H3.
  rewrite H4.
  unfold VirtMemImpl.translate_from_pde .
  unfold  VirtMemImpl.check_fault_and_continue.
  rewrite Hbit2.
  (* Get the L1 page *)
  unfold VirtMemImpl.translate_using_linear_addr_range.
  unfold PhysMemWordImpl.load. unfold memToPhysMem.
  rewrite H5.
  rewrite H6.
  unfold VirtMemImpl.translate_from_pte .
  unfold  VirtMemImpl.check_fault_and_continue .
  rewrite Hbit1.
  (* Data page *)
  unfold VirtMemImpl.fix_for_pte.
  
  unfold proj1_sig.
  unfold pte_paddr_def in Hpaddr_eq.
  rewrite Hpaddr_eq.

  unfold PhysMemWordImpl.probe .
  
  rewrite H7.
  rewrite H8.
  reflexivity.
Qed.

Lemma core_page_walk_min : forall
    (σ1 : machine_base.state) cr3val paddr maddr off entry entry0 entry1 entry2 mv
    (σd2 σd1 σd0 σd5 σd6 : gmap (word 12) (word 64))
    (H : σ1.(mem) !! l4M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) cr3val = Some σd2)
    (H0 : σd2 !! l4off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) cr3val = Some entry)
    (H1 : σ1.(mem) !! l3M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry = Some σd1)
    (H2 : σd1 !! l3off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry = Some entry0)
    (H3 : σ1.(mem) !! l2M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry0 = Some σd0)
    (H4 : σd0 !! l2off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry0 = Some entry1)
    (H5 : σ1.(mem) !! l1M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry1 = Some σd5)
    (H6 : σd5 !! l1off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry1 = Some entry2)
    (H7 : σ1.(mem) !! PhysMemWordImpl.pfn paddr = Some σd6)
    (H8 : σd6 !! PhysMemWordImpl.page_off paddr = Some mv)
    (Hpaddr_eq : pte_paddr_def entry2 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) = paddr)
    (Hbit4 : WordImpl.getbit entry (0 ↾ VirtMemImpl.zero_lt64) = true)
    (Hbit3 : WordImpl.getbit entry0 (0 ↾ VirtMemImpl.zero_lt64) = true)
    (Hbit2 : WordImpl.getbit entry1 (0 ↾ VirtMemImpl.zero_lt64) = true)
    (Hbit1 : WordImpl.getbit entry2 (0 ↾ VirtMemImpl.zero_lt64) = true),
    memory_get (VirtMemImpl.virtmem (memToPhysMem σ1.(mem)) (cr3val ↾ I)) ((maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) ↾ I)
    = inl mv.
Proof.
  intros.
  unfold memory_get .
  
  unfold VirtMemImpl.load .
  unfold VirtMemImpl.translate .
  unfold VirtMemImpl.translate_top_level.
  unfold VirtMemImpl.translate_using_linear_addr_range.
  
  (* Find the page for the L4. *)
  unfold PhysMemWordImpl.load. unfold memToPhysMem.
  rewrite H.
  (* Get the entry from the L4 *)
  unfold l4off in H0.
  unfold proj1_sig.
  rewrite H0.
  unfold VirtMemImpl.translate_from_pml4e .
  unfold  VirtMemImpl.check_fault_and_continue .
  rewrite Hbit4.
  (* Get the L3 page *)
  unfold VirtMemImpl.translate_using_linear_addr_range.
  unfold PhysMemWordImpl.load. unfold memToPhysMem.
  rewrite H1.
  rewrite H2.
  unfold VirtMemImpl.translate_from_pdpte .
  unfold VirtMemImpl.check_fault_and_continue.
  rewrite Hbit3.
  (* Get the L2 page *)
  unfold VirtMemImpl.translate_using_linear_addr_range.
  unfold PhysMemWordImpl.load. unfold memToPhysMem.
  rewrite H3.
  rewrite H4.
  unfold VirtMemImpl.translate_from_pde .
  unfold  VirtMemImpl.check_fault_and_continue.
  rewrite Hbit2.
  (* Get the L1 page *)
  unfold VirtMemImpl.translate_using_linear_addr_range.
  unfold PhysMemWordImpl.load. unfold memToPhysMem.
  rewrite H5.
  rewrite H6.
  unfold VirtMemImpl.translate_from_pte .
  unfold  VirtMemImpl.check_fault_and_continue .
  rewrite Hbit1.
  (* Data page *)
  unfold VirtMemImpl.fix_for_pte.
  
  unfold proj1_sig.
  unfold pte_paddr_def in Hpaddr_eq.
  rewrite Hpaddr_eq.
  
  rewrite H7.
  rewrite H8.
  reflexivity.
Qed.

Print VirtMemImpl.virtmem64.
 Lemma core_page_walk_replace_min : forall
    (σ1 : machine_base.state) cr3val paddr (maddr:word 64) off entry entry0 entry1 entry2 mv 
    (σd2 σd1 σd0 σd5 σd6 : gmap (word 12) (word 64))
    (H : σ1.(mem) !! l4M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) cr3val = Some σd2)
    (H0 : σd2 !! l4off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) cr3val = Some entry)
    (H1 : σ1.(mem) !! l3M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry = Some σd1)
    (H2 : σd1 !! l3off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry = Some entry0)
    (H3 : σ1.(mem) !! l2M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry0 = Some σd0)
    (H4 : σd0 !! l2off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry0 = Some entry1)
    (H5 : σ1.(mem) !! l1M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry1 = Some σd5)
    (H6 : σd5 !! l1off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry1 = Some entry2)
    (H7 : σ1.(mem) !! PhysMemWordImpl.pfn paddr = Some σd6)
    (H8 : σd6 !! PhysMemWordImpl.page_off paddr = Some mv)
    (Hpaddr_eq : pte_paddr_def entry2 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) = paddr)
    (Hbit4 : WordImpl.getbit entry (0 ↾ VirtMemImpl.zero_lt64) = true)
    (Hbit3 : WordImpl.getbit entry0 (0 ↾ VirtMemImpl.zero_lt64) = true)
    (Hbit2 : WordImpl.getbit entry1 (0 ↾ VirtMemImpl.zero_lt64) = true)
    (Hbit1 : WordImpl.getbit entry2 (0 ↾ VirtMemImpl.zero_lt64) = true),
    memory_replace (VirtMemImpl.virtmem (memToPhysMem σ1.(mem)) (cr3val ↾ I)) ( (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) ↾ I)  
    =  (λ new : WordImpl.word 64, inl (VirtMemImpl.virtmem (<[PhysMemWordImpl.pfn paddr:=<[PhysMemWordImpl.page_off paddr:=new]> σd6]> σ1.(mem)) (cr3val ↾ I))) .
Proof.
  intros.
  unfold memory_replace .
  
  unfold VirtMemImpl.store.
  unfold VirtMemImpl.translate.
  unfold VirtMemImpl.translate_top_level.
  unfold VirtMemImpl.translate_using_linear_addr_range.
  unfold  PhysMemWordImpl.load.
  
  (* Find the page for the L4. *)
  unfold  VirtMemImpl.store. unfold memToPhysMem.
  unfold PhysMemWordImpl.store.
  rewrite H.
  (* Get the entry from the L4 *)
  unfold l4off in H0.
  unfold proj1_sig.
  rewrite H0.
  unfold VirtMemImpl.translate_from_pml4e .
  unfold  VirtMemImpl.check_fault_and_continue .
  rewrite Hbit4.
  (* Get the L3 page *)
  unfold VirtMemImpl.translate_using_linear_addr_range.
  unfold PhysMemWordImpl.load. unfold memToPhysMem.
  rewrite H1.
  rewrite H2.
  unfold VirtMemImpl.translate_from_pdpte .
  unfold VirtMemImpl.check_fault_and_continue.
  rewrite Hbit3.
  (* Get the L2 page *)
  unfold VirtMemImpl.translate_using_linear_addr_range.
  unfold PhysMemWordImpl.load. unfold memToPhysMem.
  rewrite H3.
  rewrite H4.
  unfold VirtMemImpl.translate_from_pde .
  unfold  VirtMemImpl.check_fault_and_continue.
  rewrite Hbit2.
  (* Get the L1 page *)
  unfold VirtMemImpl.translate_using_linear_addr_range.
  unfold PhysMemWordImpl.load. unfold memToPhysMem.
  rewrite H5.
  rewrite H6.
  unfold VirtMemImpl.translate_from_pte .
  unfold  VirtMemImpl.check_fault_and_continue .
  rewrite Hbit1.
  (* Data page *)
  unfold VirtMemImpl.fix_for_pte.
  
  unfold proj1_sig.
  unfold pte_paddr_def in Hpaddr_eq.
  rewrite Hpaddr_eq.
  unfold sret.


  
  rewrite H7.
(*  rewrite H8.*)
  reflexivity.
Qed.


Lemma core_page_walk_update_min : forall
    (σ1 : machine_base.state) cr3val paddr maddr off entry entry0 entry1 entry2 mv rv
    (σd2 σd1 σd0 σd5 σd6 : gmap (word 12) (word 64))
    (H : σ1.(mem) !! l4M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) cr3val = Some σd2)
    (H0 : σd2 !! l4off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) cr3val = Some entry)
    (H1 : σ1.(mem) !! l3M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry = Some σd1)
    (H2 : σd1 !! l3off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry = Some entry0)
    (H3 : σ1.(mem) !! l2M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry0 = Some σd0)
    (H4 : σd0 !! l2off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry0 = Some entry1)
    (H5 : σ1.(mem) !! l1M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry1 = Some σd5)
    (H6 : σd5 !! l1off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry1 = Some entry2)
    (H7 : σ1.(mem) !! PhysMemWordImpl.pfn paddr = Some σd6)
    (H8 : σd6 !! PhysMemWordImpl.page_off paddr = Some mv)
    (Hpaddr_eq : pte_paddr_def entry2 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) = paddr)
    (Hbit4 : WordImpl.getbit entry (0 ↾ VirtMemImpl.zero_lt64) = true)
    (Hbit3 : WordImpl.getbit entry0 (0 ↾ VirtMemImpl.zero_lt64) = true)
    (Hbit2 : WordImpl.getbit entry1 (0 ↾ VirtMemImpl.zero_lt64) = true)
    (Hbit1 : WordImpl.getbit entry2 (0 ↾ VirtMemImpl.zero_lt64) = true),
    memory_replace (VirtMemImpl.virtmem (memToPhysMem σ1.(mem)) (cr3val ↾ I)) ((maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) ↾ I) rv
    = inl (VirtMemImpl.virtmem (<[PhysMemWordImpl.pfn paddr:=<[PhysMemWordImpl.page_off paddr:=rv]>
                                             σd6]> σ1.(mem)) (cr3val ↾ I)).
Proof.
  intros.
      unfold memory_replace.
      unfold VirtMemImpl.store.
      unfold VirtMemImpl.translate.
      unfold VirtMemImpl.translate_top_level.
      unfold VirtMemImpl.translate_using_linear_addr_range.

     (* Find the page for the L4. *)
      unfold PhysMemWordImpl.load. unfold memToPhysMem.
      rewrite H.
      (* Get the entry from the L4 *)
      rewrite H0.
      unfold VirtMemImpl.translate_from_pml4e .
      unfold  VirtMemImpl.check_fault_and_continue .
      rewrite Hbit4.
      (* Get the L3 page *)
      unfold VirtMemImpl.translate_using_linear_addr_range.
      unfold PhysMemWordImpl.load. unfold memToPhysMem.
      rewrite H1.
      rewrite H2.
      unfold VirtMemImpl.translate_from_pdpte .
      unfold VirtMemImpl.check_fault_and_continue.
      rewrite Hbit3.
      (* Get the L2 page *)
      unfold VirtMemImpl.translate_using_linear_addr_range.
      unfold PhysMemWordImpl.load. unfold memToPhysMem.
      rewrite H3.
      rewrite H4.
      unfold VirtMemImpl.translate_from_pde .
      unfold  VirtMemImpl.check_fault_and_continue.
      rewrite Hbit2.
      (* Get the L1 page *)
      unfold VirtMemImpl.translate_using_linear_addr_range.
      unfold PhysMemWordImpl.load. unfold memToPhysMem.
      rewrite H5.
      rewrite H6.
      unfold VirtMemImpl.translate_from_pte .
      unfold  VirtMemImpl.check_fault_and_continue .
      rewrite Hbit1.
      (* Data page *)
      unfold PhysMemWordImpl.store.
      unfold VirtMemImpl.fix_for_pte.
      unfold pte_paddr_def in Hpaddr_eq. rewrite Hpaddr_eq.
      unfold proj1_sig.
      rewrite H7.
      unfold proj1_sig.
  reflexivity.
Qed.
