Require Import Logic.FunctionalExtensionality.
From stdpp Require Import gmap fin_maps list.
From iris.base_logic Require Export own.
From iris.algebra Require Export dfrac.
From iris.base_logic.lib Require Export invariants.
From iris.base_logic.lib Require Export gen_heap.
From iris.algebra Require Export  auth.
From iris Require Export proofmode.
From stdpp Require Export namespaces.
From iris Require Import proofmode.tactics.
From x64iris Require Import stdpp_extra addr_reg machine_base  gen_mem gen_reg vprop.
Open Scope Z.
Require Import BinNatDef.
Require Import Setoid RelationClasses.

From x64iris Require Import lang_base.
From x64iris Require Import language.
From x64iris Require Export prelude.
From x64iris Require Export CC_ectx_language CC_ectxi_language.
From stdpp Require Import gmap.
From Autosubst Require Import Autosubst_Classes Autosubst_Basics Autosubst_Lemmas Autosubst_Derive Autosubst_MMap Autosubst_MMapInstances Autosubst_Tactics.
Class x64hG Σ := X64hG {
                     (* The heap, a mapping of locations to blocks. *)
                    
  x64hG_heapm :> gen_memG (word (64-12)) (word 12) (word 64) Σ;
  x64hG_heapr :> gen_regGS greg regval Σ;
  (* The predecessor resource, described above. *)
  (*x64hG_cpu :> inG Σ (cpuR);
                     
  x64hG_cpu_name : gname;*)
}.

(* Make only the last argument explicit. *)
(*Arguments x64hG_cpu      {Σ } _ : assert.
Arguments x64hG_cpu_name {Σ} _ : assert.*)

(* ------------------------------------------------------------------------ *)

(* Assumptions and definitions. *)


Section x64_lang_rules.
  
Implicit Types σm : Mem.
Implicit Types σr :Reg.

Context `{ fG : !x64hG Σ }.


(* Our state interpretation predicate  *)
Print gen_heap_interp.
Print gen_reg_interp_ctx.
Definition x64h_interp (σm:gmap (word (64-12)) (gmap (word 12) (word 64))) (σr:Reg) :
  iProp Σ :=
  gen_mem_ctx σm ∗ gen_reg_interp_ctx σr.

Definition x64h_interp_v (σm:gmap (word (64-12)) (gmap (word 12) (word 64))) (σr:Reg) :
  vProp Σ :=
  gen_mem_ctx_v σm ∗ gen_reg_interp_ctx_v σr.
  
End x64_lang_rules.




(* The following definitions have to do with initializing the heap.
   They are used in the proof of adequacy. *)

Module Initialization.

  Definition x64hΣ : gFunctors := #[
    gen_memΣ (word (64-12)) (word 12) (word 64);
    gen_regΣ greg regval
                                      
    (*cGFunctor cpuR*)
  ].

  Class x64hPreG Σ := {
    x64hPreG_heapm :> gen_memPreG  (word (64-12)) (word 12) (word 64)  Σ;
    x64hPreG_heapr :> gen_regGpreS  greg regval  Σ;
    (*phPreG_pred :> inG Σ cpuR;*)
  }.

  Global Instance subG_x64hPreG {Σ} :
    subG x64hΣ Σ → x64hPreG Σ.
  Proof. solve_inG. Qed.

  Lemma x64h_init `{!x64hPreG Σ} :
    ⊢ |==> ∃ _ : x64hG Σ,
    x64h_interp ∅ ∅.
  Proof.
    iIntros. rewrite /x64h_interp.
    (* Allocate the ghost heap component for mem. *)
     set (ghm := ∅ : gmap (word (64-12)) (gmap (word 12) (word 64))).
    iMod (gen_mem_init ghm) as (ghmG) "Hhm".
    (* Allocate the ghost heap component for reg. *)
    set (ghr := ∅ : Reg).
    iMod (gen_reg_init ghr) as (ghrG) "Hhr".  
   
    (* Allocate the ghost cell that holds [π]. *)
    (*set (π := ∅ : cpu_gmap).
    iMod (own_alloc (● (fmap (λ ls, ls) π) : cpuR)) as (γ) "Hpred".
    { rewrite auth_auth_valid. done. } *)
    (* Conclude. *)
    iExists (X64hG Σ _ _ ).  (*(x64hG Σ _ _ ghmG ghrG _). *)
    iModIntro.
    iFrame .
    

  Qed.

End Initialization.


Module lang.

 Inductive expr :=
(* | ISingleton (e:expr)*)
 | ISkip
       
 (* A non-zero test and conditional construct. *)
 | IJzero (off: word 32)
          
 (* Procedure call. *)
 | ICall (callee : ireg) 
         
 (* Read access to a memory block. *)
 | ILoadRegMem64Base (dst : ireg) (src : ireg)
 | ILoadRegMem64Off  (dst : ireg) (src : ireg) (off: word 32)               
                     
 (* Write access to a memory block. *)
 | IStoreMemReg64Off (dst : ireg) (ofs : word 32) (src : ireg)                      
 | IStoreMemReg64Base (dst : ireg) (src : ireg)
                      
 (* Read access to a register block. *)
 | ILoadRegReg64 (dst : ireg) (src : ireg)
 | ILoadRegImm64 (dst : ireg) (v : word 64)
 | ILoadRegCtl (dst : ireg) 
 | ILoadCtlReg (src : ireg)
 | IPopReg64 (dst : ireg)
 | IPushReg64 (dst : ireg)
 (* Bitwise operations *)
 (* Shift Right *)
 |IShrReg64Imm8 (dst : ireg) (imm:word 8)
 (* Shift Left *)
 |IShlReg64Imm8 (dst : ireg) (imm:word 8)
 (* Or *)
 | IOrReg64Imm32 (dst : ireg) (imm: word 32)
 | IOrRegReg64 (dst : ireg) (src:ireg)
 (* Or *)
 | IAndReg64Imm32 (dst : ireg) (imm: word 32)
 | IAndRegReg64 (dst : ireg) (src:ireg)
 (* Arith operations *)
 (* Add *)
 | IAddReg64Imm32 (dst : ireg) (imm: word 32)
 | IAddRegReg64 (dst : ireg) (src:ireg)
 (* Sub *)
 | ISubReg64Imm32 (dst : ireg) (imm: word 32)
 | ISubRegReg64 (dst : ireg) (src:ireg)
 (* A location equality test. *)
 | ICmp (src1 src2 : ireg)
 | IRet

 | Seq (e1 e2 : expr)
 (* Base Types *)
 | Unit
 | Word64 (w:word 64)
 (* Continuations *)
 | Cont (K : list ectx_item)
(* | Callcc (e : {bind expr})*)
 | CtrlXfer (e1 : expr) (e2 : expr)
 with ectx_item := (** Evaluation contexts *)
 | SeqCtx (e2 : expr)
 | CtrlXferLCtx (e2 : expr)
 | CtrlXferRCtx (v1 : val)
 with val := (* Values *)
 | UnitV
(*
 | ISkipV
       
 (* A non-zero test and conditional construct. *)
 | IJzeroV (off: word 32)
          
 (* Procedure call. *)
 | ICallV (callee : ireg) 
         
 (* Read access to a memory block. *)
 | ILoadRegMem64BaseV (dst : ireg) (src : ireg)
 | ILoadRegMem64OffV  (dst : ireg) (src : ireg) (off: word 32)               
                     
 (* Write access to a memory block. *)
 | IStoreMemReg64OffV (dst : ireg) (ofs : word 32) (src : ireg)                      
 | IStoreMemReg64BaseV (dst : ireg) (src : ireg)
                      
 (* Read access to a register block. *)
 | ILoadRegReg64V (dst : ireg) (src : ireg)
 | ILoadRegImm64V (dst : ireg) (v : word 64)
 | ILoadRegCtlV (dst : ireg) 
 | ILoadCtlRegV (src : ireg)
 | IPopReg64V (dst : ireg)
 | IPushReg64V (dst : ireg)
 (* Bitwise operations *)
 (* Shift Right *)
 |IShrReg64Imm8V (dst : ireg) (imm:word 8)
 (* Shift Left *)
 |IShlReg64Imm8V (dst : ireg) (imm:word 8)
 (* Or *)
 | IOrReg64Imm32V (dst : ireg) (imm: word 32)
 | IOrRegReg64V (dst : ireg) (src:ireg)
 (* Or *)
 | IAndReg64Imm32V (dst : ireg) (imm: word 32)
 | IAndRegReg64V (dst : ireg) (src:ireg)
 (* Arith operations *)
 (* Add *)
 | IAddReg64Imm32V (dst : ireg) (imm: word 32)
 | IAddRegReg64V (dst : ireg) (src:ireg)
 (* Sub *)
 | ISubReg64Imm32V (dst : ireg) (imm: word 32)
 | ISubRegReg64V (dst : ireg) (src:ireg)
 (* A location equality test. *)
 | ICmpV (src1 src2 : ireg)
 | IRetV
     *)
 | VWord64 (w:word 64)
 | ContV (K : list ectx_item).

 Notation ectx := (list ectx_item).

 Fixpoint of_val (v : val) : expr :=
  match v with
  | UnitV => Unit

(*  | ISkipV => ISkip
       
 (* A non-zero test and conditional construct. *)
 | IJzeroV off => IJzero off
          
 (* Procedure call. *)
 | ICallV callee => ICall callee
         
 (* Read access to a memory block. *)
 | ILoadRegMem64BaseV dst src => ILoadRegMem64Base dst src
 | ILoadRegMem64OffV  dst src off => ILoadRegMem64Off dst src off            
                     
 (* Write access to a memory block. *)
 | IStoreMemReg64OffV dst ofs src =>  IStoreMemReg64Off dst ofs src                    
 | IStoreMemReg64BaseV dst src => IStoreMemReg64Base dst src
                      
 (* Read access to a register block. *)
 | ILoadRegReg64V dst src => ILoadRegReg64 dst src
 | ILoadRegImm64V dst v => ILoadRegImm64 dst v
 | ILoadRegCtlV dst => ILoadRegCtl dst
 | ILoadCtlRegV src => ILoadCtlReg src
 | IPopReg64V dst => IPopReg64 dst 
 | IPushReg64V dst  => IPushReg64 dst
 (* Bitwise operations *)
 (* Shift Right *)
 | IShrReg64Imm8V dst imm => IShrReg64Imm8 dst imm 
 (* Shift Left *)
 | IShlReg64Imm8V dst  imm => IShlReg64Imm8 dst imm
 (* Or *)
 | IOrReg64Imm32V dst imm => IOrReg64Imm32 dst imm
 | IOrRegReg64V dst src => IOrRegReg64 dst src
 (* Or *)
 | IAndReg64Imm32V dst imm => IAndReg64Imm32 dst imm
 | IAndRegReg64V dst src => IAndRegReg64 dst src
 (* Arith operations *)
 (* Add *)
 | IAddReg64Imm32V dst imm => IAddReg64Imm32 dst  imm
 | IAddRegReg64V dst src => IAddRegReg64 dst src
 (* Sub *)
 | ISubReg64Imm32V dst imm => ISubReg64Imm32 dst imm
 | ISubRegReg64V dst src => ISubRegReg64 dst  src
 (* A location equality test. *)
 | ICmpV src1 src2 => ICmp src1 src2 
 | IRetV => IRet
*)
  | VWord64 w =>  Word64 w
  | ContV K => Cont K
 
  end.

 Fixpoint to_val (e : expr) : option val :=
   match e with
   | Unit => Some UnitV
   | Cont K => Some (ContV K)
   | Word64 w => Some (VWord64 w) 
  (* | ISkip => Some (ISkipV)
       
   (* A non-zero test and conditional construct. *)
   | IJzero off => Some (IJzeroV off)
          
   (* Procedure call. *)
   | ICall callee => Some (ICallV callee)
                           
   (* Read access to a memory block. *)
   | ILoadRegMem64Base dst src => Some (ILoadRegMem64BaseV dst src)
   | ILoadRegMem64Off  dst src off => Some (ILoadRegMem64OffV dst src off )         
                                                       
   (* Write access to a memory block. *)
   | IStoreMemReg64Off dst ofs src =>  Some (IStoreMemReg64OffV dst ofs src)                    
   | IStoreMemReg64Base dst src => Some (IStoreMemReg64BaseV dst src)
                                                      
   (* Read access to a register block. *)
   | ILoadRegReg64 dst src => Some (ILoadRegReg64V dst src)
   | ILoadRegImm64 dst v => Some (ILoadRegImm64V dst v)
   | ILoadRegCtl dst => Some (ILoadRegCtlV dst)
   | ILoadCtlReg src => Some (ILoadCtlRegV src)
   | IPopReg64 dst => Some (IPopReg64V dst)
   | IPushReg64 dst  => Some (IPushReg64V dst)
   (* Bitwise operations *)
   (* Shift Right *)
   | IShrReg64Imm8 dst imm => Some (IShrReg64Imm8V dst imm)
   (* Shift Left *)
   | IShlReg64Imm8 dst  imm => Some (IShlReg64Imm8V dst imm)
   (* Or *)
   | IOrReg64Imm32 dst imm => Some (IOrReg64Imm32V dst imm)
   | IOrRegReg64 dst src => Some (IOrRegReg64V dst src)
   (* Or *)
   | IAndReg64Imm32 dst imm => Some (IAndReg64Imm32V dst imm)
   | IAndRegReg64 dst src => Some (IAndRegReg64V dst src)
   (* Arith operations *)
   (* Add *)
   | IAddReg64Imm32 dst imm => Some (IAddReg64Imm32V dst  imm)
   | IAddRegReg64 dst src => Some (IAddRegReg64V dst src)
   (* Sub *)
   | ISubReg64Imm32 dst imm => Some (ISubReg64Imm32V dst imm)
   | ISubRegReg64 dst src => Some (ISubRegReg64V dst  src)
   (* A location equality test. *)
   | ICmp src1 src2 => Some (ICmpV src1 src2) 
   | IRet => Some (IRetV)*)
   |_ => None              
   end.

 Definition fill_item (Ki : ectx_item) (e : expr) : expr :=
   match Ki with
   | SeqCtx e2 => Seq e e2
   | CtrlXferLCtx e2 => CtrlXfer e e2
   | CtrlXferRCtx v1 => CtrlXfer (of_val v1) e
   end.

 (* Notation for bool and nat *)
 (*
 Notation "#♭ b" := (Bool b) (at level 20).
 Notation "#n n" := (Nat n) (at level 20).
 (* Notation for bool and nat *)
 Notation "'#♭v' b" := (BoolV b) (at level 20).
 Notation "'#nv' n" := (NatV n) (at level 20).
*)
 Lemma expr_rect' (P : expr → Type) (Q : val → Type) :
   (∀ e1 : expr, P e1 → (∀ (e2 : expr), P e2 → P (Seq e1 e2)))
     
 (*-> (∀ e1 : expr, P (ISingleton e1 ))*)
 -> (P ISkip )
       
 (* A non-zero test and conditional construct. *)
 -> (forall  (off: word 32),  P (IJzero off))
          
 (* Procedure call. *)
 -> (forall (callee : ireg) , P (ICall callee) )
         
 (* Read access to a memory block. *)
 -> (forall (dst : ireg) (src : ireg), P (ILoadRegMem64Base dst src ))
 -> (forall (dst : ireg) (src : ireg) (off: word 32) , P (ILoadRegMem64Off  dst src  off) )              
                     
 (* Write access to a memory block. *)
 -> (forall (dst : ireg) (ofs : word 32) (src : ireg), P (IStoreMemReg64Off  dst ofs src)  )                    
 -> (forall (dst : ireg) (src : ireg), P (IStoreMemReg64Base dst src ))
                      
 (* Read access to a register block. *)
 -> (forall (dst : ireg) (src : ireg), P (ILoadRegReg64 dst src ))
 -> (forall (dst : ireg) (v : word 64), P (ILoadRegImm64 dst v ))
 -> (forall (dst : ireg), P (ILoadRegCtl dst ))
 -> (forall (src : ireg), P (ILoadCtlReg  src))
 -> (forall (dst : ireg), P (IPopReg64 dst))
 -> (forall (dst : ireg), P (IPushReg64 dst))
 (* Bitwise operations *)
 (* Shift Right *)
 -> (forall (dst : ireg) (imm:word 8), P (IShrReg64Imm8 dst imm))
 (* Shift Left *)
 -> (forall (dst : ireg) (imm:word 8), P (IShlReg64Imm8 dst imm))
 (* Or *)
 -> (forall (dst : ireg) (imm: word 32), P (IOrReg64Imm32 dst imm))
 -> (forall (dst : ireg) (src:ireg), P (IOrRegReg64 dst src))
 (* Or *)
 -> (forall (dst : ireg) (imm: word 32), P (IAndReg64Imm32 dst imm ))
 -> (forall (dst : ireg) (src:ireg), P (IAndRegReg64 dst src))
 (* Arith operations *)
 (* Add *)
 -> (forall (dst : ireg) (imm: word 32), P (IAddReg64Imm32 dst imm ))
 -> (forall (dst : ireg) (src:ireg), P (IAddRegReg64 dst src ))
 (* Sub *)
 -> (forall (dst : ireg) (imm: word 32), P (ISubReg64Imm32 dst imm))
 -> (forall (dst : ireg) (src:ireg), P (ISubRegReg64 dst src))
 (* A location equality test. *)
 -> (forall (src1 src2 : ireg), P (ICmp src1 src2))
 -> (P IRet)
 -> (P Unit)
 -> (forall w, (P (Word64 w)))
 → (P (Cont []))
 → (∀ K e2, P (Cont K) → P e2 → P (Cont (SeqCtx e2 :: K)))
 → (∀ K e2, P (Cont K) → P e2 → P (Cont (CtrlXferLCtx e2 :: K)))
 → (∀ K v1, P (Cont K) → Q v1 → P (Cont (CtrlXferRCtx v1 :: K)))

(*
 -> (Q ISkipV )
       
 (* A non-zero test and conditional construct. *)
 -> (forall  (off: word 32),  Q (IJzeroV off))
          
 (* Procedure call. *)
 -> (forall (callee : ireg) , Q (ICallV callee) )
         
 (* Read access to a memory block. *)
 -> (forall (dst : ireg) (src : ireg), Q (ILoadRegMem64BaseV dst src ))
 -> (forall (dst : ireg) (src : ireg) (off: word 32) , Q (ILoadRegMem64OffV  dst src  off) )              
                     
 (* Write access to a memory block. *)
 -> (forall (dst : ireg) (ofs : word 32) (src : ireg), Q (IStoreMemReg64OffV  dst ofs src)  )                    
 -> (forall (dst : ireg) (src : ireg), Q (IStoreMemReg64BaseV dst src ))
                      
 (* Read access to a register block. *)
 -> (forall (dst : ireg) (src : ireg), Q (ILoadRegReg64V dst src ))
 -> (forall (dst : ireg) (v : word 64), Q (ILoadRegImm64V dst v ))
 -> (forall (dst : ireg), Q (ILoadRegCtlV dst ))
 -> (forall (src : ireg), Q (ILoadCtlRegV  src))
 -> (forall (dst : ireg), Q (IPopReg64V dst))
 -> (forall (dst : ireg), Q (IPushReg64V dst))
 (* Bitwise operations *)
 (* Shift Right *)
 -> (forall (dst : ireg) (imm:word 8), Q (IShrReg64Imm8V dst imm))
 (* Shift Left *)
 -> (forall (dst : ireg) (imm:word 8), Q (IShlReg64Imm8V dst imm))
 (* Or *)
 -> (forall (dst : ireg) (imm: word 32), Q (IOrReg64Imm32V dst imm))
 -> (forall (dst : ireg) (src:ireg), Q (IOrRegReg64V dst src))
 (* Or *)
 -> (forall (dst : ireg) (imm: word 32), Q (IAndReg64Imm32V dst imm ))
 -> (forall (dst : ireg) (src:ireg), Q (IAndRegReg64V dst src))
 (* Arith operations *)
 (* Add *)
 -> (forall (dst : ireg) (imm: word 32), Q (IAddReg64Imm32V dst imm ))
 -> (forall (dst : ireg) (src:ireg), Q (IAddRegReg64V dst src ))
 (* Sub *)
 -> (forall (dst : ireg) (imm: word 32), Q (ISubReg64Imm32V dst imm))
 -> (forall (dst : ireg) (src:ireg), Q (ISubRegReg64V dst src))
 (* A location equality test. *)
 -> (forall (src1 src2 : ireg), Q (ICmpV src1 src2))
 -> (Q IRetV)
*)
 → (Q UnitV)
 -> (forall w, (Q (VWord64 w)))
 → (∀ K, P (Cont K) → Q (ContV K))
 → Q (ContV [])
 → (∀ K e2, Q (ContV K) → P e2 → Q (ContV (SeqCtx e2 :: K)))
 → (∀ K e2, Q (ContV K) → P e2 → Q (ContV (CtrlXferLCtx e2 :: K)))
 → (∀ K v1, Q (ContV K) → Q v1 → Q (ContV (CtrlXferRCtx v1 :: K)))
 (*  → (∀ e : {bind expr}, P e → P (Callcc e))*)
 → (∀ e1 : expr, P e1 → ∀ e2 : expr, P e2 → P (CtrlXfer e1 e2))
 → ∀ e : expr, P e.
 Proof.
   intros
     HSeq
(*       HISingleton*)
     HISkip
     HIJzero 
     HICall 
     HILoadRegMem64Base 
     HILoadRegMem64Off  
     HIStoreMemReg64Off
     HIStoreMemReg64Base  
     HILoadRegReg64 
     HILoadRegImm64
     HILoadRegCtl 
     HILoadCtlReg 
     HIPopReg64 
     HIPushReg64 
     HIShrReg64Imm8 
     HIShlReg64Imm8 
     HIOrReg64Imm32 
     HIOrRegReg64
     HIAndReg64Imm32 
     HIAndRegReg64 
     HIAddReg64Imm32 
     HIAddRegReg64 
     HISubReg64Imm32 
     HISubRegReg64 
     HICmp 
     HIRet
     Hunit
     Hword64
     HKnil  HSeqCtx 
     HCtrlXferLCtx HCtrlXferRCtx
(*
     HISkipV
     HIJzeroV 
     HICallV 
     HILoadRegMem64BaseV 
     HILoadRegMem64OffV  
     HIStoreMemReg64OffV
     HIStoreMemReg64BaseV  
     HILoadRegReg64V 
     HILoadRegImm64V
     HILoadRegCtlV 
     HILoadCtlRegV 
     HIPopReg64V 
     HIPushReg64V 
     HIShrReg64Imm8V 
     HIShlReg64Imm8V 
     HIOrReg64Imm32V 
     HIOrRegReg64V
     HIAndReg64Imm32V 
     HIAndRegReg64V 
     HIAddReg64Imm32V 
     HIAddRegReg64V 
     HISubReg64Imm32V 
     HISubRegReg64V 
     HICmpV
     HIRetV
*)
     HUnitV
     HWord64V
     HContV
     HKnilV HSeqCtxV
     HCtrlXferLCtxV HCtrlXferRCtxV
     (*         Hcallcc*) Hthrow e.
  refine (
      (fix fx (e : expr) {struct e} :=
         match e as u return (* F u → *) P u with
     | Seq e1 e2 => HSeq _ (fx e1) _ (fx e2)
    (* | ISingleton e1 => HISingleton  e1*)
     | ISkip => HISkip
     (* A non-zero test and conditional construct. *)
     | IJzero off => HIJzero  off
          
     (* Procedure call. *)
     | ICall callee => HICall callee
             
     (* Read access to a memory block. *)
     | ILoadRegMem64Base dst src => HILoadRegMem64Base  dst src
     | ILoadRegMem64Off  dst src off => HILoadRegMem64Off dst src off
                         
     (* Write access to a memory block. *)
     | IStoreMemReg64Off dst ofs src => HIStoreMemReg64Off dst ofs src
     | IStoreMemReg64Base dst src => HIStoreMemReg64Base dst src
                          
     (* Read access to a register block. *)
     | ILoadRegReg64 dst src => HILoadRegReg64 dst src
     | ILoadRegImm64 dst v => HILoadRegImm64  dst v
     | ILoadRegCtl dst => HILoadRegCtl dst 
     | ILoadCtlReg src => HILoadCtlReg src
     | IPopReg64 dst => HIPopReg64 dst
     | IPushReg64 dst => HIPushReg64 dst
     (* Bitwise operations *)
     (* Shift Right *)
     | IShrReg64Imm8 dst imm => HIShrReg64Imm8 dst imm
     (* Shift Left *)
     | IShlReg64Imm8 dst imm => HIShlReg64Imm8 dst imm
     (* Or *)
     | IOrReg64Imm32 dst imm => HIOrReg64Imm32 dst imm
     | IOrRegReg64 dst src => HIOrRegReg64 dst src
     (* Or *)
     | IAndReg64Imm32 dst imm => HIAndReg64Imm32 dst imm
     | IAndRegReg64 dst src => HIAndRegReg64 dst src
     (* Arith operations *)
     (* Add *)
     | IAddReg64Imm32 dst imm => HIAddReg64Imm32 dst imm
     | IAddRegReg64 dst src => HIAddRegReg64 dst src
     (* Sub *)
     | ISubReg64Imm32 dst imm => HISubReg64Imm32 dst imm
     | ISubRegReg64 dst src => HISubRegReg64 dst src
     (* A location equality test. *)
     | ICmp src1 src2 => HICmp  src1 src2
     | IRet => HIRet

     | Unit => Hunit
     | Word64 w => Hword64 _             
     | Cont K =>
        (fix gx (K : ectx) {struct K} :=
         let HX :=
          fix hx (v : val) {struct v} :=
           match v as u return Q u with
           | UnitV => HUnitV
        (*   | ISkipV => HISkipV
           (* A non-zero test and conditional construct. *)
           | IJzeroV off => HIJzeroV  off
          
           (* Procedure call. *)
           | ICallV callee => HICallV callee
             
           (* Read access to a memory block. *)
           | ILoadRegMem64BaseV dst src => HILoadRegMem64BaseV  dst src
           | ILoadRegMem64OffV  dst src off => HILoadRegMem64OffV dst src off
                                                               
           (* Write access to a memory block. *)
           | IStoreMemReg64OffV dst ofs src => HIStoreMemReg64OffV dst ofs src
           | IStoreMemReg64BaseV dst src => HIStoreMemReg64BaseV dst src
                                                              
           (* Read access to a register block. *)
           | ILoadRegReg64V dst src => HILoadRegReg64V dst src
           | ILoadRegImm64V dst v => HILoadRegImm64V  dst v
           | ILoadRegCtlV dst => HILoadRegCtlV dst 
           | ILoadCtlRegV src => HILoadCtlRegV src
           | IPopReg64V dst => HIPopReg64V dst
           | IPushReg64V dst => HIPushReg64V dst
           (* Bitwise operations *)
           (* Shift Right *)
           | IShrReg64Imm8V dst imm => HIShrReg64Imm8V dst imm
           (* Shift Left *)
           | IShlReg64Imm8V dst imm => HIShlReg64Imm8V dst imm
           (* Or *)
           | IOrReg64Imm32V dst imm => HIOrReg64Imm32V dst imm
           | IOrRegReg64V dst src => HIOrRegReg64V dst src
           (* Or *)
           | IAndReg64Imm32V dst imm => HIAndReg64Imm32V dst imm
           | IAndRegReg64V dst src => HIAndRegReg64V dst src
           (* Arith operations *)
           (* Add *)
           | IAddReg64Imm32V dst imm => HIAddReg64Imm32V dst imm
           | IAddRegReg64V dst src => HIAddRegReg64V dst src
           (* Sub *)
           | ISubReg64Imm32V dst imm => HISubReg64Imm32V dst imm
           | ISubRegReg64V dst src => HISubRegReg64V dst src
           (* A location equality test. *)
           | ICmpV src1 src2 => HICmpV  src1 src2
           | IRetV => HIRetV*)
           | VWord64 w => HWord64V w
           | ContV K'' =>
              (fix gx' (K : ectx) {struct K} :=
                match K as u return Q (ContV u) with
                | nil => HKnilV
                | (SeqCtx e2) :: K' => HSeqCtxV _ _ (gx' K') (fx e2)
                | (CtrlXferLCtx e2) :: K' => HCtrlXferLCtxV _ _ (gx' K') (fx e2)
                | (CtrlXferRCtx v1) :: K' => HCtrlXferRCtxV _ _ (gx' K') (hx v1)
                end) K''
           end
         in
         match K as u return P (Cont u) with
         | nil => HKnil
         | (SeqCtx e2) :: K' => HSeqCtx _ _ (gx K') (fx e2)
         | (CtrlXferLCtx e2) :: K' => HCtrlXferLCtx _ _ (gx K') (fx e2)
         | (CtrlXferRCtx v1) :: K' => HCtrlXferRCtx _ _ (gx K') (HX v1)
         end) K
(*      | Callcc e => Hcallcc _ (fx e)*)
      | CtrlXfer e1 e2 => Hthrow _ (fx e1) _ (fx e2)
     end) e).
 Qed.

 (** *Achtung! We do not touch to var or any subst lemmas *)
(* Instance Ids_expr : Ids expr. Proof. derive. Defined.*)

 Fixpoint expr_rename (sb : var → var) (e : expr) : expr :=
   let a := expr_rename : Rename expr in
   match e with
   | Seq e1 e2 => Seq (rename sb e1) (rename sb e2)
  (* | ISingleton e1 => Unit*)
   | ISkip => Unit
               
   | IJzero _ => Unit
                                        
   (* Procedure call. *)
   | ICall _ => Unit
                             
   (* Read access to a memory block. *)
   | ILoadRegMem64Base _ _ => Unit
   | ILoadRegMem64Off _ _ _ => Unit
                                                         
     (* Write access to a memory block. *)
   | IStoreMemReg64Off _ _ _ => Unit
   | IStoreMemReg64Base _ _ => Unit
                                                        
   (* Read access to a register block. *)
   | ILoadRegReg64 _ _ => Unit
   | ILoadRegImm64 _ _ => Unit
   | ILoadRegCtl _  => Unit
   | ILoadCtlReg _  => Unit
   | IPopReg64 _ => Unit
   | IPushReg64 _ => Unit
   (* Bitwise operations *)
   (* Shift Right *)
   | IShrReg64Imm8 _ _ => Unit
   (* Shift Left *)
   | IShlReg64Imm8 _ _ => Unit
   (* Or *)
   | IOrReg64Imm32 _ _ => Unit
   | IOrRegReg64 _ _ => Unit
   (* Or *)
   | IAndReg64Imm32 _ _ => Unit
   | IAndRegReg64 _ _ => Unit
   (* Arith operations *)
   (* Add *)
   | IAddReg64Imm32 _ _ => Unit
   | IAddRegReg64 _ _ => Unit
   (* Sub *)
   | ISubReg64Imm32 _ _ => Unit
   | ISubRegReg64 _ _ => Unit
   (* A location equality test. *)
   | ICmp _ _ => Unit
   | IRet => Unit
   | Unit => Unit
   | Word64 _ => Unit
   | Cont K => Cont (map (ectx_item_rename sb) K)
   (*| Callcc e => Callcc (rename (upren sb) e)*)
   | CtrlXfer e1 e2 => CtrlXfer (rename sb e1) (rename sb e2)
   end
 with val_rename (sb : var → var) (v : val) : val :=
   let a := expr_rename : Rename expr in
   match v with
   | UnitV => UnitV
   | VWord64 w => VWord64 w                  
   | ContV K => ContV (map (ectx_item_rename sb) K)
(*   | _ => UnitV    *)                         
   end
 with ectx_item_rename (sb : var → var) (K : ectx_item) : ectx_item :=
   let a := expr_rename : Rename expr in
   match K with
   | SeqCtx e2 => SeqCtx (rename sb e2)
   | CtrlXferLCtx e2 => CtrlXferLCtx (rename sb e2)
   | CtrlXferRCtx v1 => CtrlXferRCtx (val_rename sb v1)
   end.

 Instance Rename_expr : Rename expr := expr_rename.

 Fixpoint expr_subst (sb : var → expr) (e : expr) : expr :=
   let a := expr_subst : Subst expr in
   match e with
   | Seq e1 e2 => Seq (subst sb e1) (subst sb e2)
   | ISkip => Unit
   (*| ISingleton _ => Unit*)
   | IJzero _ => Unit
                                        
   (* Procedure call. *)
   | ICall _ => Unit
                             
   (* Read access to a memory block. *)
   | ILoadRegMem64Base _ _ => Unit
   | ILoadRegMem64Off _ _ _ => Unit
                                                         
     (* Write access to a memory block. *)
   | IStoreMemReg64Off _ _ _ => Unit
   | IStoreMemReg64Base _ _ => Unit
                                                        
   (* Read access to a register block. *)
   | ILoadRegReg64 _ _ => Unit
   | ILoadRegImm64 _ _ => Unit
   | ILoadRegCtl _  => Unit
   | ILoadCtlReg  _ => Unit
   | IPopReg64 _ => Unit
   | IPushReg64 _ => Unit
   (* Bitwise operations *)
   (* Shift Right *)
   | IShrReg64Imm8 _ _ => Unit
   (* Shift Left *)
   | IShlReg64Imm8 _ _ => Unit
   (* Or *)
   | IOrReg64Imm32 _ _ => Unit
   | IOrRegReg64 _ _ => Unit
   (* Or *)
   | IAndReg64Imm32 _ _ => Unit
   | IAndRegReg64 _ _ => Unit
   (* Arith operations *)
   (* Add *)
   | IAddReg64Imm32 _ _ => Unit
   | IAddRegReg64 _ _ => Unit
   (* Sub *)
   | ISubReg64Imm32 _ _ => Unit
   | ISubRegReg64 _ _ => Unit
   (* A location equality test. *)
   | ICmp _ _ => Unit
   | IRet => Unit     
   | Unit => Unit
   | Word64 w => Word64 w
   | Cont K => Cont (map (ectx_item_subst sb) K)
  (* | Callcc e => Callcc (subst (up sb) e)*)
   | CtrlXfer e1 e2 => CtrlXfer (subst sb e1) (subst sb e2)
   end
 with val_subst (sb : var → expr) (v : val) : val :=
   let a := expr_subst : Subst expr in
   match v with
   | UnitV => UnitV
   | VWord64 w => VWord64 w
   | ContV K => ContV (map (ectx_item_subst sb) K)
   (*| _ => UnitV*)
   end
 with ectx_item_subst (sb : var → expr) (K : ectx_item) : ectx_item :=
   let a := expr_subst : Subst expr in
   match K with
   | SeqCtx e2 => SeqCtx (subst sb e2)
   | CtrlXferLCtx e2 => CtrlXferLCtx (subst sb e2)
   | CtrlXferRCtx v1 => CtrlXferRCtx (val_subst sb v1)
   end.

 Instance Subst_expr : Subst expr := expr_subst.

 (*Lemma helper1 : ∀ xi : var → var, up (ren xi) = ren (upren xi).
 Proof. intros sb; extensionality z; induction z; simpl; auto. Qed.

 Lemma helper2 : up ids = ids.
 Proof. extensionality z; induction z; simpl; auto. Qed.

 Lemma helper3:
   ∀ (xi : var → var) (sigma : var → expr) (s : expr),
     (rename xi s).[sigma] = s.[xi >>> sigma].
 Proof.
   intros f g e; revert f g.
   apply (expr_rect'
               (λ e, ∀ (f : var → var) (g : var → expr),
                   (rename f e).[g] = e.[f >>> g])
               (λ v, ∀ (f : var → var) (g : var → expr),
                   val_subst g (val_rename f v) = val_subst (f >>> g) v));
     intros; simpl in *;
     repeat match goal with
            | f : var → var, g : var → expr,
                H : ∀ (f : var → var) (g : var → expr), Cont _ = Cont _ |- _ =>
              specialize (H f g); inversion H
            | f : var → var, g : var → expr,
                H : ∀ (f : var → var) (g : var → expr), ContV _ = ContV _ |- _ =>
              specialize (H f g); inversion H
              end;
   simpl in *; rewrite ?H ?H0 ?H1 -?up_comp_ren_subst; auto.

Qed.

 Lemma helper4 : ∀ (xi : var → var) (s : expr), rename xi s = s.[ren xi].
 Proof.
   intros f e; revert f.
   apply (expr_rect'
            (λ e, ∀ f : var → var, rename f e = e.[ren f])
            (λ v, ∀ f : var → var, val_rename f v = val_subst (ren f) v));
     intros; simpl in *;
       repeat match goal with
              | f : var → var, H : ∀ f : var → var, Cont _ = Cont _ |- _ =>
                specialize (H f); inversion H
              | f : var → var, H : ∀ f : var → var, ContV _ = ContV _ |- _ =>
                specialize (H f); inversion H
              end;
       simpl in *; rewrite ?H ?H0 ?H1 ?up_upren_n_internal ?up_upren_internal;
         auto using helper1.
 Qed.

 Lemma helper5 :
   ∀ (xi : var → var) (sigma : var → expr) (s : expr),
     (rename xi s).[sigma] = s.[xi >>> sigma].
 Proof.
   intros f g e; revert f g.
   apply (expr_rect'
               (λ e, ∀ (f : var → var) (g : var → expr),
                   (rename f e).[g] = e.[f >>> g])
               (λ v, ∀ (f : var → var) (g : var → expr),
                   val_subst g (val_rename f v) = val_subst (f >>> g) v));
     intros; simpl in *;
     repeat match goal with
            | f : var → var, g : var → expr,
                H : ∀ (f : var → var) (g : var → expr), Cont _ = Cont _ |- _ =>
              specialize (H f g); inversion H
            | f : var → var, g : var → expr,
                H : ∀ (f : var → var) (g : var → expr), ContV _ = ContV _ |- _ =>
              specialize (H f g); inversion H
              end;
     simpl in *; rewrite ?H ?H0 ?H1 -?up_comp_ren_subst; auto.
Qed.

 Lemma helper6 :
   ∀ (sigma : var → expr) (xi : var → var) (s : expr),
     rename xi s.[sigma] = s.[sigma >>> rename xi].
 Proof.
   intros f g e; revert f g.
   apply (expr_rect'
               (λ e, ∀ (f : var → expr) (g : var → var),
                   rename g e.[f] = e.[f >>> rename g])
               (λ v, ∀ (f : var → expr) (g : var → var),
                   val_rename g (val_subst f v) = val_subst (f >>> rename g) v));
     intros; simpl in *;
     repeat match goal with
            | f : var → var, g : var → expr,
                H : ∀ (g : var → expr) (f : var → var), Cont _ = Cont _ |- _ =>
              specialize (H g f); inversion H
            | f : var → var, g : var → expr,
                H : ∀ (g : var → expr) (f : var → var), ContV _ = ContV _ |- _ =>
              specialize (H g f); inversion H
              end;
     simpl in *; rewrite ?H ?H0 ?H1 ?up_comp_subst_ren_n_internal
                         ?up_comp_subst_ren_internal;
     try apply up_comp_subst_ren_internal; auto using helper4, helper5.
 Qed.

 Instance SubstLemmas_expr : SubstLemmas expr.
 Proof.
   econstructor; eauto using helper4.
   - apply (expr_rect'
               (λ e, e.[ids] = e)
               (λ v, val_subst ids v = v));
     intros; simpl in *;
       repeat match goal with
            | H : Cont _ = Cont _ |- _ => inversion H; clear H
            | H : ContV _ = ContV _ |- _ => inversion H; clear H
              end;
       rewrite ?up_id_internal ?up_id_n_internal ?H ?H0 ?H1 ?H2 ?H3;
       auto using helper2.
   - intros f g e; revert f g.
     apply (expr_rect'
               (λ e, ∀ f g : var → expr, e.[f].[g] = e.[f >> g])
               (λ v, ∀ f g : var → expr, val_subst g (val_subst f v)
                                         = val_subst (f >> g) v));
     intros; simpl in *;
       repeat match goal with
            | f : var → expr, g : var → expr,
              H : ∀ (f : var → expr) (g : var → expr), Cont _ = Cont _ |- _ =>
              let H' := fresh in let H'' := fresh in
                pose proof (H f g) as H'; inversion H';
                pose proof (H g f) as H''; inversion H''; clear H
            | f : var → expr, g : var → expr,
              H : ∀ (f : var → expr) (g : var → expr), ContV _ = ContV _ |- _ =>
              let H' := fresh in let H'' := fresh in
                pose proof (H f g) as H'; inversion H';
                pose proof (H g f) as H''; inversion H''; clear H
              end;
       rewrite ?H ?H0 ?H1 ?H2 ?H3 ?up_comp_internal
               ?up_comp_n_internal; try apply up_comp_internal;
         auto using helper5, helper6.
 Qed.
*)
 Instance expr_dec_eq : EqDecision expr.
 Proof.
   intros e.
   apply (expr_rect' (λ e, ∀ e' : expr, Decision (e = e'))
                    (λ w, ∀ v, Decision (w = v))); intros;
  match goal with
    |- Decision (?A = ?B) => destruct B
  end;
  try match goal with
    |- Decision (Cont ?A = Cont ?B) => destruct B as [|[]]
  end;
  try match goal with
    | |- Decision (ContV (_ :: _) = ContV ?B) => destruct B as [|[]]
    | |- Decision (ContV [] = ContV ?B) => destruct B as [|[]]
  end; try (right; inversion 1; fail).
  all: try match goal with
   | |- Decision (?A = ?A) => left; trivial
   | |- Decision (?A ?B = ?A ?C) => destruct (decide (B = C));
     [| right; inversion 1; tauto]; subst; left; eauto
   | |- Decision (?A ?B1 ?B2 = ?A ?C1 ?C2) =>
     destruct (decide (B1 = C1)); [| right; inversion 1; tauto];
      destruct (decide (B2 = C2)); [| right; inversion 1; tauto];
       subst; left; eauto
   | |- Decision (?A ?B1 ?B2 ?B3 = ?A ?C1 ?C2 ?C3) =>
     destruct (decide (B1 = C1)); [| right; inversion 1; tauto];
      destruct (decide (B2 = C2)); [| right; inversion 1; tauto];
      destruct (decide (B3 = C3)); [| right; inversion 1; tauto];
       subst; left; eauto
   | |- Decision (?A ?B1 ?B2 ?B3 = ?A ?C1 ?C2 ?C3) =>
     destruct (decide (B1 = C1)); [| right; inversion 1; tauto];
      destruct (decide (B2 = C2)); [| right; inversion 1; tauto];
      destruct (decide (B3 = C3)); [| right; inversion 1; tauto];
       subst; left; eauto
  end.
  all: try match goal with
   | |- Decision (Cont (?A :: ?K1) = Cont (?A :: ?K2)) =>
     let Hf := fresh "H" in
     destruct (decide (Cont K1 = Cont K2)) as [Hf|];
      [inversion Hf| right; inversion 1; subst; tauto]; subst; left; eauto
   | |- Decision (Cont (?A ?B :: ?K1) = Cont (?A ?C :: ?K2)) =>
     let Hf := fresh "H" in
     destruct (decide (Cont K1 = Cont K2)) as [Hf|];
      [inversion Hf| right; inversion 1; subst; tauto];
      destruct (decide (B = C)); [| right; inversion 1; tauto];
       subst; left; eauto
   | |- Decision (Cont (?A ?B1 ?B2 :: ?K1) = Cont (?A ?C1 ?C2 :: ?K2)) =>
     let Hf := fresh "H" in
     destruct (decide (Cont K1 = Cont K2)) as [Hf|];
      [inversion Hf| right; inversion 1; subst; tauto];
      destruct (decide (B1 = C1)); [| right; inversion 1; tauto];
      destruct (decide (B2 = C2)); [| right; inversion 1; tauto];
       subst; left; eauto
  end.
  all: try match goal with
   | |- Decision (ContV (?A :: ?K1) = ContV (?A :: ?K2)) =>
     let Hf := fresh "H" in
     destruct (decide (ContV K1 = ContV K2)) as [Hf|];
      [inversion Hf| right; inversion 1; subst; tauto]; subst; left; eauto
   | |- Decision (ContV (?A ?B :: ?K1) = ContV (?A ?C :: ?K2)) =>
     let Hf := fresh "H" in
     destruct (decide (ContV K1 = ContV K2)) as [Hf|];
      [inversion Hf| right; inversion 1; subst; tauto];
      destruct (decide (B = C)); [| right; inversion 1; tauto];
       subst; left; eauto
   | |- Decision (ContV (?A ?B1 ?B2 :: ?K1) = ContV (?A ?C1 ?C2 :: ?K2)) =>
     let Hf := fresh "H" in
     destruct (decide (ContV K1 = ContV K2)) as [Hf|];
      [inversion Hf| right; inversion 1; subst; tauto];
      destruct (decide (B1 = C1)); [| right; inversion 1; tauto];
      destruct (decide (B2 = C2)); [| right; inversion 1; tauto];
       subst; left; eauto
         end.
                                                                                  
    match goal with
    | |- Decision (ContV ?K1 = ContV ?K2) =>
        destruct (decide (Cont K1 = Cont K2)) as [Hf|];
        [inversion Hf| right; inversion 1; subst; tauto];
        subst; left; eauto
    end.
 Qed.

 (** Basic properties about the language *)
 Lemma to_of_val v : to_val (of_val v) = Some v.
 Proof.
   by induction v ; simplify_option_eq.

 Qed.

 Lemma of_to_val e v : to_val e = Some v → of_val v = e.
 Proof.
   revert v; induction e; intros; simplify_option_eq; auto with f_equal.
 Qed.

 Instance of_val_inj : Inj (=) (=) of_val.
 Proof. by intros ?? Hv; apply (inj Some); rewrite -!to_of_val Hv. Qed.

 Lemma of_val_dec_eq v1 v2 :
  Decision (of_val v1 = of_val v2) → Decision (v1 = v2).
 Proof.
  destruct 1 as [Hv%of_val_inj|Hv]; [left| right => Hw; rewrite Hw in Hv]; done.
 Qed.

 Instance val_dec_eq : EqDecision val.
 Proof. intros v v'; apply of_val_dec_eq, expr_dec_eq. Qed.

 Instance ectx_item_dec_eq : EqDecision ectx_item.
 Proof.
   intros K K'.
   rewrite /Decision; destruct (decide (Cont [K] = Cont [K'])) as [He|Hne].
   - inversion He; subst; auto.
   - by right; intros HnK; subst.
 Qed.
(*
 Fixpoint binop_eval (op : binop) (v v' : val) : option val :=
   match v with
   | (#nv a) =>
     match v' with
     | (#nv b) =>
       match op with
       | Add => Some (#nv (a + b))
       (*| Sub => Some 1 (*(#nv (a - b))*)
       | Eq => Some (#♭v (bool_decide (a = b)))
       | Le => Some (#♭v (bool_decide (a ≤ b)))
       | Lt => Some (#♭v (bool_decide (a < b)))*)
       end
     | _ => None
     end
   | _ => None
   end.
*)
 Instance val_inh : Inhabited val := populate UnitV.

 
(* Definition state : Type := gmap loc val.*)

 Inductive head_step :
   list ectx_item → expr → machine_base.state → expr → machine_base.state → list expr → RedMode → Prop :=
 
 (* Seq_β *)
 | SeqBetaS K e1 e2 v1 σ :
   to_val e1 = Some v1 →
   head_step K (Seq e1 e2) σ e2 σ [] NormalMode

  (* A non-zero test and conditional construct. *)
 | StepJmp K  σ σ' (off: word 32) :
   (*to_val (IJzero off)  = Some v → *)Some σ' = exec_step  (je (jccrel32 off)) σ -> 
   head_step K (IJzero off) σ Unit σ' [] NormalMode
          
 (* Procedure call. *)
 | StepCall K  σ σ' (callee : ireg) :
   (*to_val (ICall callee)  = Some v → *)Some σ' =  exec_step (call (callind callee )) σ -> 
   head_step K (ICall callee) σ Unit σ' [] NormalMode
             
 (* Read access to a memory block. *)
 | StepLoadRegMem64Base K  σ σ' (dst : ireg) (src : ireg):
   (*to_val (ILoadRegMem64Base dst src)  = Some v → *)Some σ' = exec_step (mov (mov_reg64_mem64 dst (addressing_base src))) σ -> 
   head_step K (ILoadRegMem64Base dst src) σ Unit σ' [] NormalMode 
   
 | StepLoadRegMem64Off K  σ σ' (dst : ireg) (src : ireg) (off: word 32):
   (*to_val (ILoadRegMem64Off dst src off)  = Some v → *)Some σ' = exec_step (mov (mov_reg64_mem64 dst (addressing_offset off src))) σ -> 
   head_step K (ILoadRegMem64Off dst src off) σ Unit σ' [] NormalMode 
                     
 (* Write access to a memory block. *)
 | StepStoreMemReg64Off K  σ σ' (dst : ireg) (ofs : word 32) (src : ireg) :
   (*to_val (IStoreMemReg64Off dst ofs src) = Some v -> *)Some σ' = exec_step (mov (mov_mem64_reg64 (addressing_offset ofs dst) src)) σ ->
   head_step K (IStoreMemReg64Off dst ofs src) σ Unit σ' [] NormalMode
 | StepStoreMemReg64Base K  σ σ' (dst : ireg) (src : ireg) :
   (*to_val (IStoreMemReg64Base dst src) = Some v -> *)Some σ' = exec_step (mov (mov_mem64_reg64 (addressing_base dst) src)) σ ->
   head_step K (IStoreMemReg64Base dst src) σ Unit σ' [] NormalMode
 (* Read access to a register block. *)
 | StepLoadRegReg64 K  σ σ' (dst : ireg) (src : ireg) :
   (* to_val (ILoadRegReg64 dst src )  = Some v → *)Some σ' = exec_step (mov (mov_reg64_reg64 dst src)) σ -> 
    head_step K (ILoadRegReg64 dst src ) σ Unit σ' [] NormalMode
             
 | StepLoadRegImm64 K  σ σ' (dst : ireg) (v' : word 64) :
    (*to_val (ILoadRegImm64 dst v' )  = Some v → *)Some σ' = exec_step (mov (mov_reg64_imm64 dst v')) σ -> 
    head_step K (ILoadRegImm64 dst v' ) σ Unit σ' [] NormalMode
              
 | StepLoadRegCtl K  σ σ' (dst : ireg) :
   (* to_val (ILoadRegCtl dst  )  = Some v → *)Some σ' = exec_step (movctl (movctl_reg64_ctl dst cr3 )) σ -> 
    head_step K (ILoadRegCtl dst  ) σ Unit σ' [] NormalMode
              
 | StepLoadCtlReg K  σ σ' (src : ireg) :
    (*to_val (ILoadCtlReg src)  = Some v → *)Some σ' = exec_step (movctl (movctl_ctl_reg64 cr3 src)) σ -> 
    head_step K (ILoadCtlReg  src) σ Unit σ' [] NormalMode
              
 | StepPopReg64 K  σ σ' (dst : ireg) :
    (*to_val (IPopReg64 dst )  = Some v → *)Some σ' =  exec_step (pop (pop_reg64 dst )) σ -> 
    head_step K (IPopReg64 dst) σ Unit σ' [] NormalMode
              
 |StepPushReg64 K  σ σ' (dst : ireg) :
   (*to_val (IPushReg64 dst )  = Some v → *)Some σ' =  exec_step (push (push_reg64 dst )) σ -> 
   head_step K (IPushReg64 dst) σ Unit σ' [] NormalMode
  
 (* Bitwise operations *)
 (* Shift Right *)
 |StepShrReg64Imm8 K  σ σ' (dst : ireg) (imm:word 8) :
  (* to_val (IShrReg64Imm8 dst imm)  = Some v → *)Some σ' = exec_step (shr (shift_reg64_imm8 dst imm))  σ -> 
   head_step K (IShrReg64Imm8 dst imm) σ Unit σ' [] NormalMode
  
 (* Shift Left *)
 |StepShlReg64Imm8 K  σ σ' (dst : ireg) (imm:word 8) :
   (*to_val (IShlReg64Imm8 dst imm)  = Some v → *)Some σ' =  exec_step (shl (shift_reg64_imm8 dst imm)) σ -> 
   head_step K (IShlReg64Imm8 dst imm) σ Unit σ' [] NormalMode

 (* Or *)
 |StepOrReg64Imm32 K  σ σ' (dst : ireg) (imm: word 32) :
   (*to_val (IOrReg64Imm32  dst imm)  = Some v → *)Some σ' =  exec_step (Instructions.or (arith_reg64_imm32 dst imm)) σ -> 
   head_step K (IOrReg64Imm32  dst imm) σ Unit σ' [] NormalMode
             
 |StepOrRegReg64 K  σ σ' (dst : ireg) (src:ireg) :
   (*to_val (IOrRegReg64  dst src)  = Some v → *)Some σ' =  exec_step (Instructions.or (arith_reg64_reg64 dst src)) σ -> 
   head_step K (IOrRegReg64  dst src) σ Unit σ' [] NormalMode

 (* Or *)
 |StepAndReg64Imm32 K  σ σ' (dst : ireg) (imm: word 32) :
  (* to_val (IAndReg64Imm32  dst imm)  = Some v → *)Some σ' = exec_step (Instructions.and (arith_reg64_imm32 dst imm)) σ -> 
   head_step K (IAndReg64Imm32  dst imm) σ Unit σ' [] NormalMode
     
 | StepAndRegReg64 K  σ σ' (dst : ireg) (src:ireg) :
  (* to_val (IAndRegReg64  dst src)  = Some v →*) Some σ' = exec_step (Instructions.and (arith_reg64_reg64 dst src)) σ -> 
   head_step K (IAndRegReg64  dst src) σ Unit σ' [] NormalMode
  
 (* Arith operations *)
 (* Add *)
 | StepAddReg64Imm32 K  σ σ' (dst : ireg) (imm: word 32) :
   (*to_val (IAddReg64Imm32 dst imm) = Some v ->*) Some σ' = exec_step (add (arith_reg64_imm32 dst imm)) σ ->
   head_step K (IAddReg64Imm32  dst imm) σ Unit σ' [] NormalMode
     
 | StepAddRegReg64 K  σ σ' (dst : ireg) (src:ireg) :
  (*  to_val (IAddRegReg64 dst src) = Some v -> *)Some σ' = exec_step (add (arith_reg64_reg64 src dst)) σ ->
    head_step K (IAddRegReg64  dst src) σ Unit σ' [] NormalMode
              
 (* Sub *)
 | StepSubReg64Imm32 K  σ σ' (dst : ireg) (imm: word 32) :
  (* to_val (ISubReg64Imm32 dst imm) = Some v -> *)Some σ' = exec_step (sub (arith_reg64_imm32 dst imm)) σ ->
   head_step K (ISubReg64Imm32  dst imm) σ Unit σ' [] NormalMode

 | StepSubRegReg64 K  σ σ' (dst : ireg) (src:ireg) :
  (* to_val (ISubRegReg64 dst src) = Some v ->*) Some σ' = exec_step (sub (arith_reg64_reg64 src dst)) σ ->
   head_step K (ISubRegReg64  dst src) σ Unit σ' [] NormalMode
     
 (* A location equality test. *)
 | StepCmp K  σ σ' (src1 src2 : ireg) :
   (*to_val (ICmp src1 src2) = Some v -> *)Some σ' = exec_step (cmp (arith_reg64_reg64 src1 src2)) σ ->
   head_step K (ICmp  src1 src2) σ Unit σ' [] NormalMode
 
 | StepRet K v σ σ' :
   (*to_val (IRet) = Some v ->*)  Some σ' = exec_step ret σ ->
   head_step K (IRet) σ (of_val v) σ' [] NormalMode
 
 (* Continuations *)
 | CtrlXferS K K' e v σ:
     to_val e = Some v →
     head_step K (CtrlXfer e (Cont K')) σ
               (foldl (flip fill_item) e K') σ [] CtrlXferMode.

 Lemma fill_item_val Ki e :
   is_Some (to_val (fill_item Ki e)) → is_Some (to_val e).
 Proof. intros [v ?]. destruct Ki; simplify_option_eq; eauto. Qed.

 Instance fill_item_inj Ki : Inj (=) (=) (fill_item Ki).
 Proof. destruct Ki; intros ???; simplify_eq; auto with f_equal. Qed.

 Lemma val_stuck K e1 σ1 e2 σ2 ef rm :
   head_step K e1 σ1 e2 σ2 ef rm → to_val e1 = None.
 Proof.
   destruct 1; naive_solver.
        
 Qed.

 Lemma head_ctx_step_val K Ki e σ1 e2 σ2 ef rm :
   head_step K (fill_item Ki e) σ1 e2 σ2 ef rm → is_Some (to_val e).
 Proof. destruct Ki; inversion_clear 1; simplify_option_eq; eauto. Qed.

 Lemma fill_item_no_val_inj Ki1 Ki2 e1 e2 :
   to_val e1 = None → to_val e2 = None →
   fill_item Ki1 e1 = fill_item Ki2 e2 → Ki1 = Ki2.
 Proof.
   destruct Ki1, Ki2; intros; try discriminate; simplify_eq;
     repeat match goal with
            | H : to_val (of_val _) = None |- _ => by rewrite to_of_val in H
            end; auto.
 Qed.

 Lemma red_mode_det K e1 σ1 e2 σ2 efs rm :
   head_step K e1 σ1 e2 σ2 efs rm →
   ∀ K' σ1' e2' σ2' efs' rm',
     head_step K' e1 σ1' e2' σ2' efs' rm' → rm' = rm.
 Proof. by destruct 1; intros ??????; inversion 1. Qed.
(*
 Definition capture K e :=
   match e with
   | Callcc e' => Some e'.[Cont K/]
   | _ => None
   end.
*)
(* Lemma ectxi_capture_captures K e1 σ1 e2 σ2 efs :
   head_step K e1 σ1 e2 σ2 efs CaptureMode →
   capture K e1 = Some e2.
 Proof. inversion 1; eauto. Qed.
*)
 Lemma ectxi_normal_reduciblity K K' e1 σ1 e2 σ2 efs :
   head_step K e1 σ1 e2 σ2 efs NormalMode →
   head_step K' e1 σ1 e2 σ2 efs NormalMode.
 Proof. inversion 1; econstructor; eauto. Qed.

 (*
 Lemma ectxi_capture_reduciblity K K' e1 σ1 e2 σ2 efs :
   head_step K e1 σ1 e2 σ2 efs CaptureMode →
   ∃ e2', capture K' e1 = Some e2' ∧
          head_step K' e1 σ1 e2' σ2 efs CaptureMode.
 Proof. inversion 1; subst; simpl; eauto using head_step. Qed.
*)
 Lemma ectxi_throw_reduciblity K K' e1 σ1 e2 σ2 efs :
   head_step K e1 σ1 e2 σ2 efs CtrlXferMode →
   head_step K' e1 σ1 e2 σ2 efs CtrlXferMode.
 Proof. inversion 1; econstructor; eauto. Qed.

 (*
 Lemma alloc_fresh K e v σ :
   let l := fresh (dom (gset _) σ) in
   to_val e = Some v →
   head_step K (Alloc e) σ (Loc l) (<[l:=v]>σ) [] NormalMode.
 Proof. by intros; apply AllocS, (not_elem_of_dom (D:=gset loc)), is_fresh. Qed.
*)
 Canonical Structure stateC := leibnizO machine_base.state.
 Canonical Structure valC := leibnizO val.
 Canonical Structure exprC := leibnizO expr.
End lang.

(** Language *)
Program Instance heap_ectxi_lang :
  CCEctxiLanguage
    (lang.expr) lang.val lang.ectx_item machine_base.state := {|
  of_val := lang.of_val; to_val := lang.to_val;
  fill_item := lang.fill_item; head_step := lang.head_step(*;
  capture := lang.capture*)
|}.
Solve Obligations with simpl; eauto using lang.to_of_val, lang.of_to_val,
  lang.val_stuck, lang.fill_item_val, lang.fill_item_no_val_inj,
  lang.head_ctx_step_val, lang.red_mode_det, (*lang.ectxi_capture_captures,*)
  lang.ectxi_normal_reduciblity, lang.ectxi_throw_reduciblity
  (*lang.ectxi_capture_reduciblity*).

Canonical Structure lang := CC_ectx_lang (lang.expr).

Export lang.

Definition is_atomic (e : expr) : Prop :=
  match e with

  | ISkip =>  is_Some (to_val e)
      
  (* A non-zero test and conditional construct. *)
  | IJzero _ =>  is_Some (to_val e)
           
  (* Procedure call. *)
  | ICall _ =>  is_Some (to_val e)
          
  (* Read access to a memory block. *)
  | ILoadRegMem64Base _ _ =>  is_Some (to_val e)
  | ILoadRegMem64Off  _ _ _ =>  is_Some (to_val e)            
                      
  (* Write access to a memory block. *)
  | IStoreMemReg64Off _ _ _ =>  is_Some (to_val e)                     
  | IStoreMemReg64Base _ _ =>  is_Some (to_val e)
                        
  (* Read access to a register block. *)
  | ILoadRegReg64 _ _ =>  is_Some (to_val e)
  | ILoadRegImm64 _ _ =>  is_Some (to_val e)
  | ILoadRegCtl  _ =>  is_Some (to_val e)
  | ILoadCtlReg _  =>  is_Some (to_val e)
  | IPopReg64 _  =>  is_Some (to_val e)
  | IPushReg64 _ =>  is_Some (to_val e)
  (* Bitwise operations *)
  (* Shift Right *)
  |IShrReg64Imm8 _ _ =>  is_Some (to_val e)
  (* Shift Left *)
  |IShlReg64Imm8 _ _ =>  is_Some (to_val e)
  (* Or *)
  | IOrReg64Imm32 _ _ =>  is_Some (to_val e)
  | IOrRegReg64 _ _  =>  is_Some (to_val e)
  (* Or *)
  | IAndReg64Imm32 _ _ =>  is_Some (to_val e)
  | IAndRegReg64 _ _ =>  is_Some (to_val e)
  (* Arith operations *)
  (* Add *)
  | IAddReg64Imm32 _ _ =>  is_Some (to_val e)
  | IAddRegReg64 _ _ =>  is_Some (to_val e)
  (* Sub *)
  | ISubReg64Imm32 _ _  =>  is_Some (to_val e)
  | ISubRegReg64 _ _ =>  is_Some (to_val e)
  (* A location equality test. *)  
  | ICmp _ _  =>  is_Some (to_val e)
  | IRet  =>  is_Some (to_val e)

  | _ => False
  end.
Lemma is_atomic_sub_values e : is_atomic e → sub_values e.
Proof.
  destruct e; inversion 1; simpl; apply ectxi_language_sub_values;
  intros [] ?; inversion 1; subst; simpl in *; tauto.
Qed.
Lemma is_atomic_correct e : is_atomic e → Atomic StronglyAtomic e.
Proof.
  intros ?; apply ectx_language_atomic; simpl.
  - destruct 1; simpl; try done; rewrite ?to_of_val; eauto.
  - apply ectxi_language_sub_values => Ki e' Heq; subst; simpl in *.
    destruct Ki; naive_solver.
Qed.
Lemma is_atomic_normal e : is_atomic e → is_normal e.
Proof. by destruct e; inversion 1; intros ????; inversion 1; simpl. Qed.

Ltac solve_atomic :=
  apply is_atomic_correct; simpl; repeat split;
    rewrite ?to_of_val; eapply mk_is_Some; fast_done.

Ltac solve_is_atomic :=
  simpl; repeat split; rewrite ?to_of_val; eapply mk_is_Some; fast_done.

Hint Extern 0 (language.atomic _) => solve_atomic.
Hint Extern 0 (language.atomic _) => solve_atomic : typeclass_instances.
Hint Extern 0 (is_atomic _) => solve_is_atomic.
Hint Extern 0 (is_atomic _) => solve_is_atomic : typeclass_instances.

(* helper lemmas for autosubst to treat manually defined substitution well. *)
Lemma ectx_item_subst_simpl f K :
  Cont (map (ectx_item_subst f) K) = (Cont K).[f].
Proof. trivial. Qed.
Hint Rewrite ectx_item_subst_simpl : autosubst.
Lemma ectx_item_subst_fold f K :
  map (ectx_item_subst f) K = map (ectx_item_subst f) K.
Proof. trivial. Qed.
Hint Rewrite ectx_item_subst_fold : autosubst.
Lemma ectx_item_subst_comp K f g :
  map (ectx_item_subst f) (map (ectx_item_subst g) K) =
  map (ectx_item_subst (g >> f)) K.
Proof.
  (*
  match goal with
    |- ?A = ?B => assert (Cont A = Cont B) as Hcnt by (by asimpl);
                  by inversion Hcnt
  end.
*)
Admitted.
Hint Rewrite ectx_item_subst_comp : autosubst.

(*Lemma ectx_item_subst_ids K :
  map (ectx_item_subst ids) K = K.
Proof.
  match goal with
    |- ?A = ?B => assert (Cont A = Cont B) as Hcnt by (by asimpl);
                  by inversion Hcnt as [[Hcnt']]; rewrite Hcnt'
  end.
Qed.

Hint Rewrite ectx_item_subst_ids : autosubst.
*)
Hint Extern 1 (IntoVal _ _) =>
  rewrite /IntoVal /=; repeat rewrite to_of_val /=.

Hint Extern 1 (IntoVal _ _) =>
  rewrite /IntoVal /=; repeat rewrite to_of_val /=: typeclass_instances.

Hint Extern 1 (AsVal _) =>
  rewrite /AsVal /=; repeat rewrite to_of_val /=.

Hint Extern 1 (AsVal _) =>
  rewrite /AsVal /=; repeat rewrite to_of_val /= : typeclass_instances.
