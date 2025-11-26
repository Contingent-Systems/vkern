This repository in publicized version of private on-going repository including reasoning principles for verifying general purpose OS kernels.


# Building and browsing the proofs

You need to have [opam](https://opam.ocaml.org/) installed. If this is
the first time you install opam, you additionally need to run `opam init`.

Then, let us create a fresh *local* opam switch with everything needed. This
will install coq and iris in a local `_opam` directory:

```
   opam switch create ./.x64iris-opam
   eval $(opam env --switch=./.x64iris-opam --set-switch)
   opam pin add coq 8.12.1
```
Then confirm (press y).

Then, build the development:

```
make -jN  # replace N with the number of CPU cores of your machine
```

# Module Index
Our reasoning principles ([x64iris](external/x64iris/src)) and machine model ([AMD64](external/x64iris/external/amd64coq)) reside as external libraries, and applied on our [examples](src/x64/vmm). Some important files whose content mentioned in the paper are listed as the following.

## Machine Semantics

- [addr_reg.v](external/x64iris/src/x64/machine/addr_reg.v): Defines register and memory types, and `EqDecision` and `Countable` for each of them.

- [machine_base.v](external/x64iris/src/x64/machine/machine_base.v): Defines machine state AMD64 `state` and `exec_step`.

- [machine_defs.v](external/x64iris/src/x64/machine/machine_defs.v): Rewrite some machine model terms in simpler form (e.g. memory-map insertion `fold_insert`)

- [machine_lemmas.v](external/x64iris/src/x64/machine/machine_lemmas.v): Includes a set of lemmas and definition binding machine-model to reasoning principles such as register lookup `ireg_lookup_eq` and page lookup `page_lookup`.

## Language of Instruction Sequencing

- [lang.v](external/x64iris/src/x64/lang/lang.v): Defines the reduction step relation `head_step`. Defines evaluation context `K`.

- [syntax.v](external/x64iris/src/x64/lang/syntax.v): Defines a simple imperative language in which an instruction does not return a value. Definition of `iexpr` -- (`ISkip`) and sequencing (`ISeq`) expressions.

- [notation.v](external/x64iris/src/x64/lang/notation.v): A tiny notation for (`ISkip`) and (`ISeq`)

## General x64 Logical Resource Definitions 

- [gen_mem.v](external/x64iris/src/x64/logic/gen_mem.v): Defines the general algebra `gen_memUR = Auth( W52 →fin (W12 →fin (Frac , +) × (Agree W𝑛, =))` and instantiates it for the logical representation of the physical memory (`gen_memG`). In addition there is an interpretation function `to_gen_mem` to relate it concrete `𝜎.M` . Definition of `w1 ∼ w2↦→a {q} v`.

- [mem_rules.v](external/x64iris/src/x64/logic/mem_rules.v): Lookup and update functions on the memory map

- [gen_reg.v](external/x64iris/src/x64/logic/gen_reg.v): Defines the algebra `Auth( greg →fin (Frac, +) × (regval, =) )` representing the logical register map `𝜎.R`. Definition of `r ↦→r {q} rv` 

- [reg_rules.v](external/x64iris/src/x64/logic/reg_rules.v): Lookup and update functions on the register map

- [rules_base.v](external/x64iris/src/x64/logic/rules_base.v): The essential resource `X64hG ` for assertions on the physical state.

- [vprop.v](external/x64iris/src/x64/logic/vprop.v): Definition of `vProp Σ` 

- [phys_mem_pointsto.v](external/x64iris/src/x64/logic/phys_mem_pointsto.v) Definition of `va ↦→t {q} v ` : `wtraversal_mapsto `

- [adequacy.v](external/x64iris/src/x64/logic/adequacy.v): Soundness proof 

- [wp_state_interp.v](external/x64iris/src/x64/logic/wp_state_interp.v): Definition of Central Invariant `x64_h 𝜎` -- interpretation of the state for `x64iris` logic.
## Program Logic for x64

### Structural Proof Rules

- [wp_hoare_d.v](external/x64iris/src/x64/rules/x64iris/wp_hoare_d.v): Definition of `wpd_def e s E1 Φ rtv` 

- [wp_seq.v](external/x64iris/src/x64/rules/x64iris/wp_seq.v): A structural proof rule  (`Seq`) rule sequencing two instructions 

- [wp_skip](external/x64iris/src/x64/rules/x64iris/wp_skip.v): A structural proof rule (`Skip`) for `WP ISkip @ s; E {{ Φ }}` 

### Proof Rules for Instructions

As mentioned we axiomatized ([[jmp](external/x64iris/src/x64/rules/ops/conditionals), [call, and return](external/x64iris/src/x64/rules/ops/func) ). All other instructions are proven to be sound with respect to our machine semantics. 

- [mov instructions](external/x64iris/src/x64/rules/ops/mov/): The proof rule for loading `cr3` register specified with address-space modality can be found at [wpd_mov_ctl_reg64.v](external/x64iris/src/x64/rules/ops/mov/wpd_mov_ctl_reg64_modal.v). Other mov instructions are also in the some folder.

- [page-traversal helpers](external/x64iris/src/x64/rules/ops/util/): We prove page-table traversal separately in the `util` folder to be applied in other instructions referring to the memory modularly.

- [stack instructions](external/x64iris/src/x64/rules/ops/stack): `push` and `pop` instructions

- [arith instructions](external/x64iris/src/x64/rules/ops/arith): Instructions for addition, subtraction and comparision

- [bitwise](external/x64iris/src/x64/rules/ops/bitwise): Insturctions for logical `and`, `or`, `shl` and `shr`.

## Program Logic for Virtualization of Memory Locations

- [modal_virt.v](external/x64iris/src/x64/vmm/logic/modal_virt.v): Modal definition and Logical rules (Figure 5).

- [virtual_pointsto.v](external/x64iris/src/x64/vmm/logic/virtual_pointsto.v): Definition of virtual pointsto in Figure 3. `va ↦→v {q}val `

- [pte_pointsto.v](external/x64iris/src/x64/vmm/logic/pte_pointsto.v): Definition of virtual-pte pointsto in Section 5.1

- [addrspace.v](external/x64iris/src/x64/vmm/logic/addrspace.v): Definition of `L4_L1_ttable_pointstos` in Figure 2. Definition of `IASpace(𝜃,𝑚)` in Figure 8 as `is_addrspace_extended`. Definition of `ASpace_Lookup(𝜃,𝑚)` in Figure 8 as `addr_space_pickup `.  

- [gen_addrspace.v](external/x64iris/src/x64/vmm/logic/gen_addrspace.v): Definition of `AbsPTableWalk = Auth( W64 →fin ((Frac , +) × (Agree W𝑛, =)))`, and ownership predicates `•AbsPTableWalk(𝜃)` and `◦ [va := (q, pa)]` in Section 4.3.

- [gen_global_addrspace.v](external/x64iris/src/x64/vmm/logic/gen_global_addrspace.v): Definition of `Aspaces = Auth( W64 →fin ((Frac , +) × (Agree W𝑛, =)))`, and assertion `◦ [rtv := 𝛿]` in Section 4.3. In this file, the authorative and the fragmental resources of this algebra is coded as `Mstablemap_auth` and `Mstablemap_ptsto` respectively. 

- [gen_direct_paddrs.v](external/x64iris/src/x64/vmm/logic/gen_direct_paddrs.v): Definition of direct mappings used for page-table traversal via physical-to-virtual mappings (id mappings in Figure 8).
## Experiments

- [pte_get_next_table](src/x64/vmm/pte_get_next_table_verbose.v): Mechanized proof for accessing the next page-table (Figure 7).

- [pte_initialize](src/x64/vmm/pte_get_initialize_verbose.v): Mechanized proof for initializing a page-table entry (relying on allocator `kalloc`) Figure 9

- [pte_walk_verbose](src/x64/vmm/pte_walk_verbose.v): Mechanized proof for page-table-traversal (Figure 11).

- [pte_p2v](src/x64/vmm/wpd_p2v.v): Mechanized proof for physical-to-virtual mappings (Figure 10).

- [pte_switch_aspace](src/x64/vmm/pte_switch_aspace.v): Mechanized proof for address space-switch (Figure 13).

## AMD64 Coq Model

- [Instructions.v](external/x64iris/external/amd64coq/src/Instructions.v): Instructions in our AMD64 model including the ones (`mov`) instructions mentioned in the paper.

- [PhysMem.v](external/x64iris/external/amd64coq/src/PhysMem.v): Physical memory implementation logically abstracted in the paper  `𝜎.M`

- [VirtMem.v](external/x64iris/external/amd64coq/src/VirtMem.v): Virtualization of Physical Memory, most importantly implementation of address-translations shown in Figure 2


## Additions to Existing Libraries

The folder named [iris_extra]((external/x64iris/src/x64/iris_extra) includes a set of `stdpp` and `Iris` libraries mostly inspired or taken by other open repositories.
