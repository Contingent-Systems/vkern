
From iris.algebra Require Import auth gmap agree.
From iris.base_logic.lib Require Export own.
From iris.bi.lib Require Import fractional.
From iris.proofmode Require Import tactics.
From x64iris Require Import pointwise machine_defs machine_lemmas current_axioms
  wp_state_interp
  vprop addr_reg lang iris_extra machine_base  gen_mem gen_reg mem_rules gen_direct_paddrs gen_addrspace reg_rules wp_hoare_d.

Section phys_mem_pointsto.
  Context `{!heapG Σ} (* `{!directmappingG Σ}*) .

  Definition flgset (flgmap : gmap flags bool): flags_set := (gmap_to_list flgmap).*1.
  Definition flagmap_is_set flg flgmap :=  flags_set_contains (flgset flgmap) flg.
  Definition pmapsto  (w:word 64) (q:Qp) (v:word 64)  : vProp Σ :=  
      pmapsto_def_v (PhysMemWordImpl.pfn w) (PhysMemWordImpl.page_off w) q v.
  Definition pmapsto_table (w: word (64-12)) (m:word 12) q (v:word 64)  : vProp Σ:=
          pmapsto_def_v w m q v.

  Notation "w ↦p{ q } v" := (pmapsto w  q v)
  (at level 20, q at level 50, format "w ↦p{ q } v") : bi_scope.
  Notation "w  ↦p v" := (pmapsto w  1 v) (at level 20) : bi_scope.

  Notation "w ↦p{ q } -" := (∃ v, w ↦p{ q } v)%I
  (at level 20, q at level 50, format "w ↦p{ q }  -") : bi_scope.
  Notation "w  ↦p -" := (w  ↦p{1} -)%I (at level 20) : bi_scope.

   
  Definition fiveonetwo : Qp := ((1/2)*(1/2)*(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2) *(1/2))%Qp.
  Definition fiveonetwo2 : Qp := (fiveonetwo * fiveonetwo)%Qp.
  Definition fiveonetwo3 : Qp := (fiveonetwo * fiveonetwo * fiveonetwo)%Qp.
  Definition fiveonetwo4 : Qp := (fiveonetwo * fiveonetwo * fiveonetwo * fiveonetwo)%Qp.
  Definition fiveonetwo5 : Qp := (fiveonetwo * fiveonetwo * fiveonetwo * fiveonetwo * fiveonetwo)%Qp.

 
  Definition align paddr maddr := 
  (WordImpl.concat
       (WordImpl.shift_dropn
          (WordImpl.concat VirtMemImpl.zero12
             (WordImpl.concat
                (WordImpl.concat
                   (WordImpl.bitrange paddr 12 51 VirtMemImpl.twelve_le51
                      VirtMemImpl.twelve_lt64
                      VirtMemImpl.fifty1_minus12plus1lt64minus12)
                   (WordImpl.bitrange maddr 3 11 VirtMemImpl.three_le11
                      VirtMemImpl.three_lt64
                      VirtMemImpl.eleven_minus3plus1lt64minus3))
                VirtMemImpl.zero3)) 3 VirtMemImpl.three_lt64)
       (WordImpl.bitrange maddr 0 2 VirtMemImpl.zero_le2 VirtMemImpl.zero_lt64
          VirtMemImpl.two_minus0plus1lt64minus0)).
 
  Definition wtraversal_mapsto_flg (maddr :word 64) (entry entry0 entry1 entry2 paddr :word 64)  (v':word 64)    
      :  vProp  Σ :=
      (λ cr3val, 
        ⌜  WordImpl.getbit entry (0 ↾ VirtMemImpl.zero_lt64) = true  ∧
          WordImpl.getbit entry0 (0 ↾ VirtMemImpl.zero_lt64) = true ∧
          WordImpl.getbit entry1 (0 ↾ VirtMemImpl.zero_lt64) = true ∧
          WordImpl.getbit entry2 (0 ↾ VirtMemImpl.zero_lt64) = true ⌝ ∗
          
          pmapsto_def (l4M52 maddr cr3val) (l4off maddr cr3val) fiveonetwo entry ∗
          pmapsto_def (l3M52 maddr entry) (l3off maddr entry)  fiveonetwo entry0 ∗
          pmapsto_def (l2M52 maddr entry0) (l2off maddr entry0) fiveonetwo entry1 ∗
          pmapsto_def (l1M52 maddr entry1) (l1off maddr entry1)  fiveonetwo entry2 ∗
          pmapsto_def (PhysMemWordImpl.pfn  paddr) (PhysMemWordImpl.page_off  paddr) 1 v' ∗
          ⌜ paddr = (pte_paddr_def entry2 maddr)⌝)%I .

  Definition wtraversal_mapsto (maddr :word 64) (entry entry0 entry1 entry2 paddr :word 64)  (v':word 64)    
      :  vProp  Σ :=
      (λ cr3val, 
        ⌜  WordImpl.getbit entry (0 ↾ VirtMemImpl.zero_lt64) = true  ∧
          WordImpl.getbit entry0 (0 ↾ VirtMemImpl.zero_lt64) = true ∧
          WordImpl.getbit entry1 (0 ↾ VirtMemImpl.zero_lt64) = true ∧
          WordImpl.getbit entry2 (0 ↾ VirtMemImpl.zero_lt64) = true ⌝ ∗
          
          pmapsto_def (l4M52 maddr cr3val) (l4off maddr cr3val) fiveonetwo entry ∗
          pmapsto_def (l3M52 maddr entry) (l3off maddr entry)  fiveonetwo entry0 ∗
          pmapsto_def (l2M52 maddr entry0) (l2off maddr entry0) fiveonetwo entry1 ∗
          pmapsto_def (l1M52 maddr entry1) (l1off maddr entry1)  fiveonetwo entry2 ∗
          pmapsto_def (PhysMemWordImpl.pfn  paddr) (PhysMemWordImpl.page_off  paddr) 1 v' ∗
          ⌜ paddr = (pte_paddr_def entry2 maddr)⌝)%I .

  Definition wtraversal_mapsto_qp (maddr :word 64) (entry entry0 entry1 entry2 paddr :word 64)  (v':word 64)  qp  
      :  vProp  Σ :=
      (λ cr3val, 
        ⌜  WordImpl.getbit entry (0 ↾ VirtMemImpl.zero_lt64) = true  ∧
          WordImpl.getbit entry0 (0 ↾ VirtMemImpl.zero_lt64) = true ∧
          WordImpl.getbit entry1 (0 ↾ VirtMemImpl.zero_lt64) = true ∧
          WordImpl.getbit entry2 (0 ↾ VirtMemImpl.zero_lt64) = true ⌝ ∗
          
          pmapsto_def (l4M52 maddr cr3val) (l4off maddr cr3val) fiveonetwo entry ∗
          pmapsto_def (l3M52 maddr entry) (l3off maddr entry)  fiveonetwo entry0 ∗
          pmapsto_def (l2M52 maddr entry0) (l2off maddr entry0) fiveonetwo entry1 ∗
          pmapsto_def (l1M52 maddr entry1) (l1off maddr entry1)  fiveonetwo entry2 ∗
          pmapsto_def (PhysMemWordImpl.pfn  paddr) (PhysMemWordImpl.page_off  paddr) qp  v' ∗
          ⌜ paddr = (pte_paddr_def entry2 maddr)⌝)%I .
    
  Definition wtraversal_mapsto_o off (maddr :word 64) (entry entry0 entry1 entry2 paddr :word 64) (v':word 64)    
      :  vProp  Σ :=
      λ cr3val,        
         (
 ⌜  WordImpl.getbit entry (0 ↾ VirtMemImpl.zero_lt64) = true  ∧
          WordImpl.getbit entry0 (0 ↾ VirtMemImpl.zero_lt64) = true ∧
          WordImpl.getbit entry1 (0 ↾ VirtMemImpl.zero_lt64) = true ∧
          WordImpl.getbit entry2 (0 ↾ VirtMemImpl.zero_lt64) = true ⌝ ∗
          pmapsto_def (l4M52(maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) cr3val)
                       (l4off (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) cr3val)
                       fiveonetwo entry ∗
          pmapsto_def (l3M52 (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) entry)
                      (l3off (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) entry)
                      fiveonetwo entry0 ∗
          pmapsto_def (l2M52 (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) entry0)
                      (l2off (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) entry0)
                      fiveonetwo entry1 ∗
          pmapsto_def (l1M52 (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) entry1)
                      (l1off (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) entry1)
                      fiveonetwo entry2 ∗
          pmapsto_def (PhysMemWordImpl.pfn paddr)
          (PhysMemWordImpl.page_off paddr) 1 v' ∗  ⌜ paddr = (pte_paddr_def entry2 ((maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32))))⌝)%I .

     Definition wtraversal_mapsto_o_min off (maddr :word 64) (entry entry0 entry1 entry2 paddr :word 64) (v':word 64)    
      :  vProp  Σ :=
      λ cr3val, 
(*        ⌜  WordImpl.getbit entry (0 ↾ VirtMemImpl.zero_lt64)  ∧
          WordImpl.getbit entry0 (0 ↾ VirtMemImpl.zero_lt64) ∧
          WordImpl.getbit entry1 (0 ↾ VirtMemImpl.zero_lt64)  ∧
          WordImpl.getbit paddr (0 ↾ VirtMemImpl.zero_lt64)⌝ ∗
  *)        
         (
 ⌜  WordImpl.getbit entry (0 ↾ VirtMemImpl.zero_lt64) = true  ∧
          WordImpl.getbit entry0 (0 ↾ VirtMemImpl.zero_lt64) = true ∧
          WordImpl.getbit entry1 (0 ↾ VirtMemImpl.zero_lt64) = true ∧
          WordImpl.getbit entry2 (0 ↾ VirtMemImpl.zero_lt64) = true ⌝ ∗
           pmapsto_def (l4M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) cr3val)
                       (l4off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) cr3val)
                       fiveonetwo entry ∗
          pmapsto_def (l3M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry)
                      (l3off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry)
                      fiveonetwo entry0 ∗
          pmapsto_def (l2M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry0)
                      (l2off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry0)
                      fiveonetwo entry1 ∗
          pmapsto_def (l1M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry1)
                      (l1off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry1)
                      fiveonetwo entry2 ∗
          pmapsto_def (PhysMemWordImpl.pfn paddr)
          (PhysMemWordImpl.page_off paddr) 1 v' ∗  ⌜ paddr = (pte_paddr_def entry2 ((maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off)))))⌝)%I .
     

      Definition wtraversal_mapsto_o_qp off (maddr :word 64) (entry entry0 entry1 entry2 paddr :word 64) (v':word 64) qp
      :  vProp  Σ :=
      λ cr3val, 
(*        ⌜  WordImpl.getbit entry (0 ↾ VirtMemImpl.zero_lt64)  ∧
          WordImpl.getbit entry0 (0 ↾ VirtMemImpl.zero_lt64) ∧
          WordImpl.getbit entry1 (0 ↾ VirtMemImpl.zero_lt64)  ∧
          WordImpl.getbit paddr (0 ↾ VirtMemImpl.zero_lt64)⌝ ∗
  *)        
         (
 ⌜  WordImpl.getbit entry (0 ↾ VirtMemImpl.zero_lt64) = true  ∧
          WordImpl.getbit entry0 (0 ↾ VirtMemImpl.zero_lt64) = true ∧
          WordImpl.getbit entry1 (0 ↾ VirtMemImpl.zero_lt64) = true ∧
          WordImpl.getbit entry2 (0 ↾ VirtMemImpl.zero_lt64) = true ⌝ ∗
           pmapsto_def (l4M52(maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) cr3val)
                       (l4off (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) cr3val)
                       fiveonetwo entry ∗
          pmapsto_def (l3M52 (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) entry)
                      (l3off (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) entry)
                      fiveonetwo entry0 ∗
          pmapsto_def (l2M52 (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) entry0)
                      (l2off (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) entry0)
                      fiveonetwo entry1 ∗
          pmapsto_def (l1M52 (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) entry1)
                      (l1off (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) entry1)
                      fiveonetwo entry2 ∗
          pmapsto_def (PhysMemWordImpl.pfn paddr)
          (PhysMemWordImpl.page_off paddr) qp v' ∗  ⌜ paddr = (pte_paddr_def entry2 ((maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32))))⌝)%I .
       Definition wtraversal_mapsto_o_qp_min off (maddr :word 64) (entry entry0 entry1 entry2 paddr :word 64) (v':word 64) qp
      :  vProp  Σ :=
      λ cr3val, 
(*        ⌜  WordImpl.getbit entry (0 ↾ VirtMemImpl.zero_lt64)  ∧
          WordImpl.getbit entry0 (0 ↾ VirtMemImpl.zero_lt64) ∧
          WordImpl.getbit entry1 (0 ↾ VirtMemImpl.zero_lt64)  ∧
          WordImpl.getbit paddr (0 ↾ VirtMemImpl.zero_lt64)⌝ ∗
  *)        
         (
 ⌜  WordImpl.getbit entry (0 ↾ VirtMemImpl.zero_lt64) = true  ∧
          WordImpl.getbit entry0 (0 ↾ VirtMemImpl.zero_lt64) = true ∧
          WordImpl.getbit entry1 (0 ↾ VirtMemImpl.zero_lt64) = true ∧
          WordImpl.getbit entry2 (0 ↾ VirtMemImpl.zero_lt64) = true ⌝ ∗
           pmapsto_def (l4M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) cr3val)
                       (l4off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) cr3val)
                       fiveonetwo entry ∗
          pmapsto_def (l3M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry)
                      (l3off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry)
                      fiveonetwo entry0 ∗
          pmapsto_def (l2M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry0)
                      (l2off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry0)
                      fiveonetwo entry1 ∗
          pmapsto_def (l1M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry1)
                      (l1off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry1)
                      fiveonetwo entry2 ∗
          pmapsto_def (PhysMemWordImpl.pfn paddr)
          (PhysMemWordImpl.page_off paddr) qp v' ∗  ⌜ paddr = (pte_paddr_def entry2 ((maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off)))))⌝)%I .

  Definition wtable_mapsto (maddr paddr:word 64)(v :word 64) (q:dfrac) cr3val : iProp Σ :=
  (∃ (entry entry0 entry1 entry2  :word 64),  (wtraversal_mapsto maddr entry entry0 entry1 entry2 paddr v) cr3val) .

 

  Definition wtable_lookups (σ:machine_base.state) r (cr3val:word 64) (entry entry0 entry1 entry2 paddr :word 64)  maddr (v :word 64)  :=
    σ.(reg) !! r = Some (num maddr) ∧  σ.(reg) !! (cr cr3) = Some (num cr3val) ∧
     ∃ (σd4 σd3 σd2 σd1 σd0 : gmap (word 12) ( word 64)),
             σ.(mem) !! (l4M52 maddr cr3val) = Some σd4 ∧
             σd4 !! (l4off maddr cr3val) = Some entry ∧
             σ.(mem) !! (l3M52 maddr entry) = Some σd3 ∧
             σd3 !! (l3off maddr entry) = Some entry0 ∧
             σ.(mem) !! (l2M52 maddr entry0) = Some σd2 ∧
             σd2 !! (l2off maddr entry0) =   Some entry1  ∧
             σ.(mem) !! (l1M52 maddr entry1) = Some σd1 ∧
             σd1 !! (l1off maddr entry1) = Some entry2  ∧
             σ.(mem) !! ( PhysMemWordImpl.pfn paddr)  = Some σd0 ∧
               σd0 !!( PhysMemWordImpl.page_off paddr)  = Some v ∧ ( pte_paddr_def entry2 maddr) =paddr .
Print machine_base.state.
   Definition wtable_lookups_sep (σreg:Reg) (σmem:Mem) r (cr3val:word 64) (entry entry0 entry1 entry2 paddr :word 64)  maddr (v :word 64)  :=
    σreg !! r = Some (num maddr) ∧  σreg !! (cr cr3) = Some (num cr3val) ∧
     ∃ (σd4 σd3 σd2 σd1 σd0 : gmap (word 12) ( word 64)),
             σmem !! (l4M52 maddr cr3val) = Some σd4 ∧
             σd4 !! (l4off maddr cr3val) = Some entry ∧
             σmem !! (l3M52 maddr entry) = Some σd3 ∧
             σd3 !! (l3off maddr entry) = Some entry0 ∧
             σmem !! (l2M52 maddr entry0) = Some σd2 ∧
             σd2 !! (l2off maddr entry0) =   Some entry1  ∧
             σmem !! (l1M52 maddr entry1) = Some σd1 ∧
             σd1 !! (l1off maddr entry1) = Some entry2  ∧
             σmem !! ( PhysMemWordImpl.pfn paddr)  = Some σd0 ∧
             σd0 !!( PhysMemWordImpl.page_off paddr)  = Some v ∧ ( pte_paddr_def entry2 maddr) =paddr .
  
   Definition wtable_lookups_off (σ:machine_base.state) (off:word 32) r  (cr3val:word 64) (entry entry0 entry1 entry2 paddr :word 64)  maddr (v :word 64)  :=
    σ.(reg) !! r = Some (num maddr) ∧  σ.(reg) !! (cr cr3) = Some (num cr3val) ∧
     ∃ (σd4 σd3 σd2 σd1 σd0 : gmap (word 12) ( word 64)),
             σ.(mem) !! (l4M52 (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) cr3val) = Some σd4 ∧
             σd4 !! (l4off (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) cr3val) = Some entry ∧
             σ.(mem) !! (l3M52 (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) entry) = Some σd3 ∧
             σd3 !! (l3off (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) entry) = Some entry0 ∧
             σ.(mem) !! (l2M52 (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) entry0) = Some σd2 ∧
             σd2 !! (l2off (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) entry0) =   Some entry1  ∧
             σ.(mem) !! (l1M52 (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) entry1) = Some σd1 ∧
             σd1 !! (l1off (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) entry1) = Some entry2  ∧
             σ.(mem) !! ( PhysMemWordImpl.pfn paddr)  = Some σd0 ∧
             σd0 !!( PhysMemWordImpl.page_off paddr)  = Some v ∧ (pte_paddr_def entry2 (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)))= paddr.
   
    Definition wtable_lookups_off_min (σ:machine_base.state) (off:word 32) r  (cr3val:word 64) (entry entry0 entry1 entry2 paddr :word 64)  maddr (v :word 64)  :=
      σ.(reg) !! r = Some (num maddr ) ∧
        σ.(reg) !! (cr cr3) = Some (num cr3val) ∧
     ∃ (σd4 σd3 σd2 σd1 σd0 : gmap (word 12) ( word 64)),
             σ.(mem) !! (l4M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) cr3val) = Some σd4 ∧
             σd4 !! (l4off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) cr3val) = Some entry ∧
             σ.(mem) !! (l3M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry) = Some σd3 ∧
             σd3 !! (l3off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry) = Some entry0 ∧
             σ.(mem) !! (l2M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry0) = Some σd2 ∧
             σd2 !! (l2off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry0) =   Some entry1  ∧
             σ.(mem) !! (l1M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry1) = Some σd1 ∧
             σd1 !! (l1off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry1) = Some entry2  ∧
             σ.(mem) !! ( PhysMemWordImpl.pfn paddr)  = Some σd0 ∧
             σd0 !!( PhysMemWordImpl.page_off paddr)  = Some v ∧ (pte_paddr_def entry2 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))))= paddr.

    Definition wtable_lookups_off_o_sep (σreg:Reg) (σmem:Mem) (off:word 32) r  (cr3val:word 64) (entry entry0 entry1 entry2 paddr :word 64)  maddr (v :word 64)  :=
    σreg !! r = Some (num maddr) ∧  σreg !! (cr cr3) = Some (num cr3val) ∧
     ∃ (σd4 σd3 σd2 σd1 σd0 : gmap (word 12) ( word 64)),
               σmem !! (l4M52 (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) cr3val) = Some σd4 ∧
             σd4 !! (l4off (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) cr3val) = Some entry ∧
             σmem !! (l3M52 (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) entry) = Some σd3 ∧
             σd3 !! (l3off (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) entry) = Some entry0 ∧
             σmem !! (l2M52 (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) entry0) = Some σd2 ∧
             σd2 !! (l2off (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) entry0) =   Some entry1  ∧
             σmem !! (l1M52 (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) entry1) = Some σd1 ∧
             σd1 !! (l1off (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)) entry1) = Some entry2  ∧
             σmem !! ( PhysMemWordImpl.pfn paddr)  = Some σd0 ∧
               σd0 !!( PhysMemWordImpl.page_off paddr)  = Some v ∧ (pte_paddr_def entry2 (maddr ^+ (sign_extend_to off 64 le_32_64 le_1_32)))= paddr.
    
   Definition wtable_lookups_off_o_sep_min (σreg:Reg) (σmem:Mem) (off:word 32) r  (cr3val:word 64) (entry entry0 entry1 entry2 paddr :word 64)  maddr (v :word 64)  :=
     σreg !! r = Some (num (maddr )) ∧
       σreg !! (cr cr3) = Some (num cr3val) ∧
     ∃ (σd4 σd3 σd2 σd1 σd0 : gmap (word 12) ( word 64)),
             σmem !! (l4M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) cr3val) = Some σd4 ∧
             σd4 !! (l4off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) cr3val) = Some entry ∧
             σmem !! (l3M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry) = Some σd3 ∧
             σd3 !! (l3off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry) = Some entry0 ∧
             σmem !! (l2M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry0) = Some σd2 ∧
             σd2 !! (l2off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry0) =   Some entry1  ∧
             σmem !! (l1M52 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry1) = Some σd1 ∧
             σd1 !! (l1off (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))) entry1) = Some entry2  ∧
             σmem !! ( PhysMemWordImpl.pfn paddr)  = Some σd0 ∧
               σd0 !!( PhysMemWordImpl.page_off paddr)  = Some v ∧ (pte_paddr_def entry2 (maddr ^+ (^~ (WordImpl.concat (WordImpl.zero 32) off))))= paddr.
    Lemma wexploit_table_traversal_o_sep_min off (r:greg) maddr entry entry0 entry1 entry2 paddr cr3val  (v:word 64) σreg σmem:
  x64h_interp  σmem  σreg -∗
       ((cr cr3) ↦ᵣ (num cr3val)) cr3val -∗
       (r ↦ᵣ (num maddr )) cr3val -∗
       (wtraversal_mapsto_o_min off maddr entry entry0 entry1  entry2 paddr v) cr3val   -∗

       ( x64h_interp  σmem  σreg ∗
        (⌜ wtable_lookups_off_o_sep_min σreg σmem off r cr3val entry entry0 entry1 entry2 paddr maddr v⌝ )∗
        ((cr cr3 )↦ᵣ num cr3val ∗
           r ↦ᵣ num (maddr ) ∗
           wtraversal_mapsto_o_min off maddr entry entry0 entry1 entry2 paddr v)cr3val ).
    Proof.
         
      iIntros "Hx64h_context".
      iIntros "Hcr3val".

      iIntros "Hrmemaddr".
      iIntros  "Htravelmapsto".
      
      rewrite /wtraversal_mapsto.
      unfold wtable_lookups.
      
      iDestruct "Htravelmapsto"  as  "[Hgetbit [Hlm4ptsto [Hlm3ptsto [Hlm2ptsto [Hlm1ptsto [Hpaddr %]]]]]]".
      
      (*  destruct H as (Hentry&Hentry0&Hentry1&Hpaddr).*)
      
      rewrite /reg_mapsto_def_v.
      iDestruct "Hcr3val" as "[Hcr3val %]".
      
      iDestruct (exploit_register_regval_non_drop σreg σmem (cr cr3) _ (num cr3val) with "[Hx64h_context Hcr3val ]") as "[% [Hx64h_context Hcr3val]]".
      {
        iFrame.
        
        
      }
      
      iDestruct "Hrmemaddr" as "[Hrmemaddr %]".
      
      iDestruct (exploit_register_regval_non_drop σreg σmem r _ (num (maddr )) with "[Hx64h_context Hrmemaddr ]") as "[% [Hx64h_context Hrmemaddr]]".
      {
        iFrame.
      }
      
      iDestruct "Hx64h_context" as "[Hx64h_context_mem Hx64h_context_reg]".
      
      Check gen_mem_valid_non_drop.
      iDestruct (gen_mem_valid_non_drop  with "[Hx64h_context_mem ]") as "H".
      {
        iFrame "Hx64h_context_mem".
      }
      
      iSpecialize ("H" with "Hlm4ptsto").
      
      iDestruct "H" as  "[% [Hx64h_context_mem Hlm4ptsto]]".
      
      
      iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
      {
        iFrame.
      }
      
      iSpecialize ("H" with "Hlm3ptsto").
      
      iDestruct "H" as  "[% [Hx64h_context_mem Hlm3ptsto]]".
      
      iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
      {
        iFrame.
      }
      
      iSpecialize ("H" with "Hlm2ptsto").
      
      iDestruct "H" as  "[% [Hx64h_context_mem Hlm2ptsto]]".
      
      iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
      {
        iFrame.
      }
      
      iSpecialize ("H" with "Hlm1ptsto").
      
      iDestruct "H" as  "[% [Hx64h_context_mem Hlm1ptsto]]".
      
      iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem]") as "H".
      {
        iFrame.
      }
      
      rewrite /pmapsto.
      
      iSpecialize ("H" with "Hpaddr").
      
      iDestruct "H" as  "[% [Hx64h_context_mem Hpaddr]]".
      
      
      iFrame.
      
      
      iSplitR.
      {
        iPureIntro.
        
        split
          + done.
        
        
        
        + done.
        +
          
          
          split.
        -  done.
        -  destruct H4 as (σd4 & H10 & H11).
           destruct H5 as (σd3 & H20 & H21).
           destruct H6 as (σd2 & H30 & H31).
           destruct H7 as (σd1 & H40 & H41).
           destruct H8 as (σdp & H50 & H51).
           exists σd4, σd3, σd2, σd1, σdp.
           split.
           * done.
           * split. done.
             split. done.
             split. done.
             split. done.
             split. done.
             split. done.
             split. done.
             split. done.
             split. done.
             done.
      }
      
      iPureIntro.
      done.
       Qed.

     Lemma wexploit_table_traversal_o_sep off (r:greg) maddr entry entry0 entry1 entry2 paddr cr3val  (v:word 64) σreg σmem:
      x64h_interp  σmem  σreg -∗
       ((cr cr3) ↦ᵣ (num cr3val)) cr3val -∗
       (r ↦ᵣ (num maddr )) cr3val -∗
       (wtraversal_mapsto_o off maddr entry entry0 entry1  entry2 paddr v) cr3val   -∗

       ( x64h_interp  σmem  σreg ∗
        (⌜ wtable_lookups_off_o_sep σreg σmem off r cr3val entry entry0 entry1 entry2 paddr maddr v⌝ )∗
        ((cr cr3 )↦ᵣ num cr3val ∗
           r ↦ᵣ num maddr ∗
           wtraversal_mapsto_o off maddr entry entry0 entry1 entry2 paddr v)cr3val ).
       Proof.

             
      iIntros "Hx64h_context".
      iIntros "Hcr3val".

      iIntros "Hrmemaddr".
      iIntros  "Htravelmapsto".
      
      rewrite /wtraversal_mapsto.
      unfold wtable_lookups.
      
      iDestruct "Htravelmapsto"  as  "[Hgetbit [Hlm4ptsto [Hlm3ptsto [Hlm2ptsto [Hlm1ptsto [Hpaddr %]]]]]]".
      
      (*  destruct H as (Hentry&Hentry0&Hentry1&Hpaddr).*)
      
      rewrite /reg_mapsto_def_v.
      iDestruct "Hcr3val" as "[Hcr3val %]".
      
      iDestruct (exploit_register_regval_non_drop σreg σmem (cr cr3) _ (num cr3val) with "[Hx64h_context Hcr3val ]") as "[% [Hx64h_context Hcr3val]]".
      {
        iFrame.
        
        
      }
      
      iDestruct "Hrmemaddr" as "[Hrmemaddr %]".
      
      iDestruct (exploit_register_regval_non_drop σreg σmem r _ (num maddr) with "[Hx64h_context Hrmemaddr ]") as "[% [Hx64h_context Hrmemaddr]]".
      {
        iFrame.
      }
      
      iDestruct "Hx64h_context" as "[Hx64h_context_mem Hx64h_context_reg]".
      
      Check gen_mem_valid_non_drop.
      iDestruct (gen_mem_valid_non_drop  with "[Hx64h_context_mem ]") as "H".
      {
        iFrame "Hx64h_context_mem".
      }
      
      iSpecialize ("H" with "Hlm4ptsto").
      
      iDestruct "H" as  "[% [Hx64h_context_mem Hlm4ptsto]]".
      
      
      iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
      {
        iFrame.
      }
      
      iSpecialize ("H" with "Hlm3ptsto").
      
      iDestruct "H" as  "[% [Hx64h_context_mem Hlm3ptsto]]".
      
      iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
      {
        iFrame.
      }
      
      iSpecialize ("H" with "Hlm2ptsto").
      
      iDestruct "H" as  "[% [Hx64h_context_mem Hlm2ptsto]]".
      
      iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
      {
        iFrame.
      }
      
      iSpecialize ("H" with "Hlm1ptsto").
      
      iDestruct "H" as  "[% [Hx64h_context_mem Hlm1ptsto]]".
      
      iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem]") as "H".
      {
        iFrame.
      }
      
      rewrite /pmapsto.
      
      iSpecialize ("H" with "Hpaddr").
      
      iDestruct "H" as  "[% [Hx64h_context_mem Hpaddr]]".
      
      
      iFrame.
      
      
      iSplitR.
      {
        iPureIntro.
        
        split
          + done.
        
        
        
        + done.
        +
          
          
          split.
        -  done.
        -  destruct H4 as (σd4 & H10 & H11).
           destruct H5 as (σd3 & H20 & H21).
           destruct H6 as (σd2 & H30 & H31).
           destruct H7 as (σd1 & H40 & H41).
           destruct H8 as (σdp & H50 & H51).
           exists σd4, σd3, σd2, σd1, σdp.
           split.
           * done.
           * split. done.
             split. done.
             split. done.
             split. done.
             split. done.
             split. done.
             split. done.
             split. done.
             split. done.
             done.
      }
      
      iPureIntro.
      done.
       Qed.
          
       
   Lemma wexploit_table_traversal_o off (r:greg) maddr entry entry0 entry1 entry2 paddr cr3val  (v:word 64) σ :
  x64h_interp  σ.(mem)  σ.(reg) -∗
       ((cr cr3) ↦ᵣ (num cr3val)) cr3val -∗
       (r ↦ᵣ (num maddr )) cr3val -∗
       (wtraversal_mapsto_o off maddr entry entry0 entry1  entry2 paddr v) cr3val   -∗

       ( x64h_interp  σ.(mem)  σ.(reg) ∗
        (⌜ wtable_lookups_off σ off r cr3val entry entry0 entry1 entry2 paddr maddr v⌝ )∗
        ((cr cr3 )↦ᵣ num cr3val ∗
           r ↦ᵣ num maddr ∗
           wtraversal_mapsto_o off maddr entry entry0 entry1 entry2 paddr v)cr3val ).
   Proof.
      iIntros "Hx64h_context".
  iIntros "Hcr3val".

  iIntros "Hrmemaddr".
  iIntros  "Htravelmapsto".
  
  rewrite /wtraversal_mapsto.
  unfold wtable_lookups.
  
  iDestruct "Htravelmapsto"  as  "[Hgetbit [Hlm4ptsto [Hlm3ptsto [Hlm2ptsto [Hlm1ptsto [Hpaddr %]]]]]]".
  
(*  destruct H as (Hentry&Hentry0&Hentry1&Hpaddr).*)

  rewrite /reg_mapsto_def_v.
  iDestruct "Hcr3val" as "[Hcr3val %]".

  iDestruct (exploit_register_regval_non_drop σ.(reg) σ.(mem) (cr cr3) _ (num cr3val) with "[Hx64h_context Hcr3val ]") as "[% [Hx64h_context Hcr3val]]".
  {
    iFrame.
    

  }

  iDestruct "Hrmemaddr" as "[Hrmemaddr %]".
  iDestruct (exploit_register_regval_non_drop σ.(reg) σ.(mem) r _ (num maddr) with "[Hx64h_context Hrmemaddr ]") as "[% [Hx64h_context Hrmemaddr]]".
  {
    iFrame.
  }

  iDestruct "Hx64h_context" as "[Hx64h_context_mem Hx64h_context_reg]".

  
  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
  {
    iFrame.
  }

  iSpecialize ("H" with "Hlm4ptsto").

  iDestruct "H" as  "[% [Hx64h_context_mem Hlm4ptsto]]".

  
  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
  {
    iFrame.
  }

  iSpecialize ("H" with "Hlm3ptsto").

  iDestruct "H" as  "[% [Hx64h_context_mem Hlm3ptsto]]".

  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
  {
    iFrame.
  }

  iSpecialize ("H" with "Hlm2ptsto").

  iDestruct "H" as  "[% [Hx64h_context_mem Hlm2ptsto]]".

  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
  {
    iFrame.
  }

  iSpecialize ("H" with "Hlm1ptsto").

  iDestruct "H" as  "[% [Hx64h_context_mem Hlm1ptsto]]".

  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem]") as "H".
  {
    iFrame.
  }

  rewrite /pmapsto.

  iSpecialize ("H" with "Hpaddr").

  iDestruct "H" as  "[% [Hx64h_context_mem Hpaddr]]".

  
  iFrame.
  

  iSplitR.
  {
    iPureIntro.
    
  split
    + done.
  
  
  
  + done.
  +
    
    
    split.
    -  done.
    -  destruct H4 as (σd4 & H10 & H11).
       destruct H5 as (σd3 & H20 & H21).
       destruct H6 as (σd2 & H30 & H31).
       destruct H7 as (σd1 & H40 & H41).
       destruct H8 as (σdp & H50 & H51).
       exists σd4, σd3, σd2, σd1, σdp.
       split.
       * done.
       * split. done.
         split. done.
         split. done.
         split. done.
         split. done.
         split. done.
         split. done.
         split. done.
         split. done.
         done.
  }
  
         iPureIntro.
         done.
Qed.
 Lemma wexploit_table_traversal_o_min off (r:greg) maddr entry entry0 entry1 entry2 paddr cr3val  (v:word 64) σ :
  x64h_interp  σ.(mem)  σ.(reg) -∗
       ((cr cr3) ↦ᵣ (num cr3val)) cr3val -∗
       (r ↦ᵣ (num maddr ) ) cr3val -∗
       (wtraversal_mapsto_o_min off maddr entry entry0 entry1  entry2 paddr v) cr3val   -∗

       ( x64h_interp  σ.(mem)  σ.(reg) ∗
        (⌜ wtable_lookups_off_min σ off r cr3val entry entry0 entry1 entry2 paddr maddr v⌝ )∗
        ((cr cr3 )↦ᵣ num cr3val ∗
           r ↦ᵣ num (maddr   ) ∗
           wtraversal_mapsto_o_min off maddr entry entry0 entry1 entry2 paddr v)cr3val ).
   Proof.
      iIntros "Hx64h_context".
  iIntros "Hcr3val".

  iIntros "Hrmemaddr".
  iIntros  "Htravelmapsto".
  
  rewrite /wtraversal_mapsto.
  unfold wtable_lookups.
  
  iDestruct "Htravelmapsto"  as  "[Hgetbit [Hlm4ptsto [Hlm3ptsto [Hlm2ptsto [Hlm1ptsto [Hpaddr %]]]]]]".
  
(*  destruct H as (Hentry&Hentry0&Hentry1&Hpaddr).*)

  rewrite /reg_mapsto_def_v.
  iDestruct "Hcr3val" as "[Hcr3val %]".

  iDestruct (exploit_register_regval_non_drop σ.(reg) σ.(mem) (cr cr3) _ (num cr3val) with "[Hx64h_context Hcr3val ]") as "[% [Hx64h_context Hcr3val]]".
  {
    iFrame.
    

  }

  iDestruct "Hrmemaddr" as "[Hrmemaddr %]".
  iDestruct (exploit_register_regval_non_drop σ.(reg) σ.(mem) r _ (num (maddr )) with "[Hx64h_context Hrmemaddr ]") as "[% [Hx64h_context Hrmemaddr]]".
  {
    iFrame.
  }

  iDestruct "Hx64h_context" as "[Hx64h_context_mem Hx64h_context_reg]".

  
  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
  {
    iFrame.
  }

  iSpecialize ("H" with "Hlm4ptsto").

  iDestruct "H" as  "[% [Hx64h_context_mem Hlm4ptsto]]".

  
  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
  {
    iFrame.
  }

  iSpecialize ("H" with "Hlm3ptsto").

  iDestruct "H" as  "[% [Hx64h_context_mem Hlm3ptsto]]".

  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
  {
    iFrame.
  }

  iSpecialize ("H" with "Hlm2ptsto").

  iDestruct "H" as  "[% [Hx64h_context_mem Hlm2ptsto]]".

  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
  {
    iFrame.
  }

  iSpecialize ("H" with "Hlm1ptsto").

  iDestruct "H" as  "[% [Hx64h_context_mem Hlm1ptsto]]".

  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem]") as "H".
  {
    iFrame.
  }

  rewrite /pmapsto.

  iSpecialize ("H" with "Hpaddr").

  iDestruct "H" as  "[% [Hx64h_context_mem Hpaddr]]".

  
  iFrame.
  

  iSplitR.
  {
    iPureIntro.
    
  split
    + done.
  
  
  
  + done.
  +
    
    
    split.
    -  done.
    -  destruct H4 as (σd4 & H10 & H11).
       destruct H5 as (σd3 & H20 & H21).
       destruct H6 as (σd2 & H30 & H31).
       destruct H7 as (σd1 & H40 & H41).
       destruct H8 as (σdp & H50 & H51).
       exists σd4, σd3, σd2, σd1, σdp.
       split.
       * done.
       * split. done.
         split. done.
         split. done.
         split. done.
         split. done.
         split. done.
         split. done.
         split. done.
         split. done.
         done.
  }
  
         iPureIntro.
         done.
Qed.
    
Lemma wexploit_table_traversal_id (r:greg) maddr entry entry0 entry1 entry2 paddr cr3val  (v:word 64) σ qp:
  x64h_interp  σ.(mem)  σ.(reg) -∗
       ((cr cr3) ↦ᵣ (num cr3val)) cr3val -∗
       (r ↦ᵣ (num maddr)) cr3val -∗
       (wtraversal_mapsto_qp maddr entry entry0 entry1 entry2 paddr v qp) cr3val   -∗

       ( x64h_interp  σ.(mem)  σ.(reg) ∗
        (⌜ wtable_lookups σ r cr3val entry entry0 entry1 entry2 paddr maddr v⌝ )∗
        ((cr cr3 )↦ᵣ num cr3val ∗
           r ↦ᵣ num maddr ∗
           wtraversal_mapsto_qp maddr entry entry0 entry1 entry2 paddr v qp)cr3val ).
Proof.
  iIntros "Hx64h_context".
  iIntros "Hcr3val".

  iIntros "Hrmemaddr".
  iIntros  "Htravelmapsto".
  
  rewrite /wtraversal_mapsto.
  unfold wtable_lookups.
  iDestruct "Htravelmapsto"  as  "[Hgetbits [Hlm4ptsto [Hlm3ptsto [Hlm2ptsto [Hlm1ptsto [Hpaddr %]]]]]]".
  
(*  destruct H as (Hentry&Hentry0&Hentry1&Hpaddr).*)

  rewrite /reg_mapsto_def_v.
  iDestruct "Hcr3val" as "[Hcr3val %]".

  iDestruct (exploit_register_regval_non_drop σ.(reg) σ.(mem) (cr cr3) _ (num cr3val) with "[Hx64h_context Hcr3val ]") as "[% [Hx64h_context Hcr3val]]".
  {
    iFrame.
    

  }

  iDestruct "Hrmemaddr" as "[Hrmemaddr %]".
  iDestruct (exploit_register_regval_non_drop σ.(reg) σ.(mem) r _ (num maddr) with "[Hx64h_context Hrmemaddr ]") as "[% [Hx64h_context Hrmemaddr]]".
  {
    iFrame.
  }

  iDestruct "Hx64h_context" as "[Hx64h_context_mem Hx64h_context_reg]".

  
  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
  {
    iFrame.
  }

  iSpecialize ("H" with "Hlm4ptsto").

  iDestruct "H" as  "[% [Hx64h_context_mem Hlm4ptsto]]".

  
  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
  {
    iFrame.
  }

  iSpecialize ("H" with "Hlm3ptsto").

  iDestruct "H" as  "[% [Hx64h_context_mem Hlm3ptsto]]".

  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
  {
    iFrame.
  }

  iSpecialize ("H" with "Hlm2ptsto").

  iDestruct "H" as  "[% [Hx64h_context_mem Hlm2ptsto]]".

  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
  {
    iFrame.
  }

  iSpecialize ("H" with "Hlm1ptsto").

  iDestruct "H" as  "[% [Hx64h_context_mem Hlm1ptsto]]".

  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem]") as "H".
  {
    iFrame.
  }

  rewrite /pmapsto.


  iSpecialize ("H" with "Hpaddr").

  iDestruct "H" as  "[% [Hx64h_context_mem Hpaddr]]".

  
  iFrame.
  

  iSplitR.
  {
    iPureIntro.
    
  split
    + done.
  
  
  
  + done.
  +
    
    split.
    -  done.
    -  destruct H4 as (σd4 & H10 & H11).
       destruct H5 as (σd3 & H20 & H21).
       destruct H6 as (σd2 & H30 & H31).
       destruct H7 as (σd1 & H40 & H41).
       destruct H8 as (σdp & H50 & H51).
       exists σd4, σd3, σd2, σd1, σdp.
       split.
       * done.
       * done.
  }

  iPureIntro.
  done.
Qed.

Lemma wexploit_table_traversal (r:greg) maddr entry entry0 entry1 entry2 paddr cr3val  (v:word 64) σ :
  x64h_interp  σ.(mem)  σ.(reg) -∗
       ((cr cr3) ↦ᵣ (num cr3val)) cr3val -∗
       (r ↦ᵣ (num maddr)) cr3val -∗
       (wtraversal_mapsto maddr entry entry0 entry1 entry2 paddr v) cr3val   -∗

       ( x64h_interp  σ.(mem)  σ.(reg) ∗
        (⌜ wtable_lookups σ r cr3val entry entry0 entry1 entry2 paddr maddr v⌝ )∗
        ((cr cr3 )↦ᵣ num cr3val ∗
           r ↦ᵣ num maddr ∗
           wtraversal_mapsto maddr entry entry0 entry1 entry2 paddr v)cr3val ).
Proof.
  iIntros "Hx64h_context".
  iIntros "Hcr3val".

  iIntros "Hrmemaddr".
  iIntros  "Htravelmapsto".
  
  rewrite /wtraversal_mapsto.
  unfold wtable_lookups.
  iDestruct "Htravelmapsto"  as  "[Hgetbits [Hlm4ptsto [Hlm3ptsto [Hlm2ptsto [Hlm1ptsto [Hpaddr %]]]]]]".
  
(*  destruct H as (Hentry&Hentry0&Hentry1&Hpaddr).*)

  rewrite /reg_mapsto_def_v.
  iDestruct "Hcr3val" as "[Hcr3val %]".

  iDestruct (exploit_register_regval_non_drop σ.(reg) σ.(mem) (cr cr3) _ (num cr3val) with "[Hx64h_context Hcr3val ]") as "[% [Hx64h_context Hcr3val]]".
  {
    iFrame.
    

  }

  iDestruct "Hrmemaddr" as "[Hrmemaddr %]".
  iDestruct (exploit_register_regval_non_drop σ.(reg) σ.(mem) r _ (num maddr) with "[Hx64h_context Hrmemaddr ]") as "[% [Hx64h_context Hrmemaddr]]".
  {
    iFrame.
  }

  iDestruct "Hx64h_context" as "[Hx64h_context_mem Hx64h_context_reg]".

  
  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
  {
    iFrame.
  }

  iSpecialize ("H" with "Hlm4ptsto").

  iDestruct "H" as  "[% [Hx64h_context_mem Hlm4ptsto]]".

  
  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
  {
    iFrame.
  }

  iSpecialize ("H" with "Hlm3ptsto").

  iDestruct "H" as  "[% [Hx64h_context_mem Hlm3ptsto]]".

  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
  {
    iFrame.
  }

  iSpecialize ("H" with "Hlm2ptsto").

  iDestruct "H" as  "[% [Hx64h_context_mem Hlm2ptsto]]".

  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
  {
    iFrame.
  }

  iSpecialize ("H" with "Hlm1ptsto").

  iDestruct "H" as  "[% [Hx64h_context_mem Hlm1ptsto]]".

  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem]") as "H".
  {
    iFrame.
  }

  rewrite /pmapsto.


  iSpecialize ("H" with "Hpaddr").

  iDestruct "H" as  "[% [Hx64h_context_mem Hpaddr]]".

  
  iFrame.
  

  iSplitR.
  {
    iPureIntro.
    
  split
    + done.
  
  
  
  + done.
  +
    
    split.
    -  done.
    -  destruct H4 as (σd4 & H10 & H11).
       destruct H5 as (σd3 & H20 & H21).
       destruct H6 as (σd2 & H30 & H31).
       destruct H7 as (σd1 & H40 & H41).
       destruct H8 as (σdp & H50 & H51).
       exists σd4, σd3, σd2, σd1, σdp.
       split.
       * done.
       * done.
  }

  iPureIntro.
  done.
Qed.

Lemma wexploit_table_traversal_sep (r:greg) maddr entry entry0 entry1 entry2 paddr cr3val  (v:word 64) (σreg:Reg) (σmem:Mem) :
  x64h_interp  σmem  σreg -∗
       ((cr cr3) ↦ᵣ (num cr3val)) cr3val -∗
       (r ↦ᵣ (num maddr)) cr3val -∗
       (wtraversal_mapsto maddr entry entry0 entry1 entry2 paddr v) cr3val   -∗

       ( x64h_interp  σmem  σreg ∗
        (⌜ wtable_lookups_sep σreg σmem r cr3val entry entry0 entry1 entry2 paddr maddr v⌝ )∗
        ((cr cr3 )↦ᵣ num cr3val ∗
           r ↦ᵣ num maddr ∗
           wtraversal_mapsto maddr entry entry0 entry1 entry2 paddr v)cr3val ).
Proof.
  iIntros "Hx64h_context".
  iIntros "Hcr3val".

  iIntros "Hrmemaddr".
  iIntros  "Htravelmapsto".
  
  rewrite /wtraversal_mapsto.
  unfold wtable_lookups.
  iDestruct "Htravelmapsto"  as  "[Hgetbits [Hlm4ptsto [Hlm3ptsto [Hlm2ptsto [Hlm1ptsto [Hpaddr %]]]]]]".
  
(*  destruct H as (Hentry&Hentry0&Hentry1&Hpaddr).*)

  rewrite /reg_mapsto_def_v.
  iDestruct "Hcr3val" as "[Hcr3val %]".

  iDestruct (exploit_register_regval_non_drop σreg σmem (cr cr3) _ (num cr3val) with "[Hx64h_context Hcr3val ]") as "[% [Hx64h_context Hcr3val]]".
  {
    iFrame.
    

  }

  iDestruct "Hrmemaddr" as "[Hrmemaddr %]".
  iDestruct (exploit_register_regval_non_drop σreg σmem r _ (num maddr) with "[Hx64h_context Hrmemaddr ]") as "[% [Hx64h_context Hrmemaddr]]".
  {
    iFrame.
  }

  iDestruct "Hx64h_context" as "[Hx64h_context_mem Hx64h_context_reg]".

  
  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
  {
    iFrame.
  }

  iSpecialize ("H" with "Hlm4ptsto").

  iDestruct "H" as  "[% [Hx64h_context_mem Hlm4ptsto]]".

  
  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
  {
    iFrame.
  }

  iSpecialize ("H" with "Hlm3ptsto").

  iDestruct "H" as  "[% [Hx64h_context_mem Hlm3ptsto]]".

  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
  {
    iFrame.
  }

  iSpecialize ("H" with "Hlm2ptsto").

  iDestruct "H" as  "[% [Hx64h_context_mem Hlm2ptsto]]".

  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem ]") as "H".
  {
    iFrame.
  }

  iSpecialize ("H" with "Hlm1ptsto").

  iDestruct "H" as  "[% [Hx64h_context_mem Hlm1ptsto]]".

  iDestruct (gen_mem_valid_non_drop with "[Hx64h_context_mem]") as "H".
  {
    iFrame.
  }

  rewrite /pmapsto.


  iSpecialize ("H" with "Hpaddr").

  iDestruct "H" as  "[% [Hx64h_context_mem Hpaddr]]".

  
  iFrame.
  

  iSplitR.
  {
    iPureIntro.
    
  split
    + done.
  
  
  
  + done.
  +
    
    split.
    -  done.
    -  destruct H4 as (σd4 & H10 & H11).
       destruct H5 as (σd3 & H20 & H21).
       destruct H6 as (σd2 & H30 & H31).
       destruct H7 as (σd1 & H40 & H41).
       destruct H8 as (σdp & H50 & H51).
       exists σd4, σd3, σd2, σd1, σdp.
       split.
       * done.
       * done.
  }

  iPureIntro.
  done.
Qed.
End phys_mem_pointsto.
