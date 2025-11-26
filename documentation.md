# **Project Description**

Hi! **vkern** is the x86-64 assembly conversion (written in Coq) of the Operating System in the **kern** repository (written in C). **vkern** uses Coq and the **amd64coq** repository (written in Coq), which is a formalization of system-level details of the x86-64 architecture.


# **Coq Installation**

Binary Installation - [https://coq.inria.fr/download](https://coq.inria.fr/download)

Installation using opam - [https://coq.inria.fr/opam-using.html](https://coq.inria.fr/opam-using.html)


## **Getting Started -**

Here are a few things to help you get started.

-   Most of your work will be making use of the Coq proof assistant. While for regular programming languages it often works well to learn on the fly, Coq’s programming language and paradigm are sufficiently different that spending some time on intro material is really the way to go.
    

-   Download and install Coq: [https://coq.inria.fr/](https://nam01.safelinks.protection.outlook.com/?url=https%3A%2F%2Fcoq.inria.fr%2F&data=02%7C01%7Caal93%40drexel.edu%7C3040daf4a30046971aca08d85e47822e%7C3664e6fa47bd45a696708c4f080f8ca6%7C0%7C0%7C637363008563672080&sdata=Em50Z5m4t41CZk73b1ssRI0FI3542TSvnxAE0eK5f3g%3D&reserved=0)
    
-   Decide what interface you’d like to use for Coq. The most full-featured interface is the Emacs plugin ProofGeneral, but there other ways to do it. There’s a built-in IDE called CoqIDE (which will be installed if you install Coq at all), and there’s apparently a Visual Studio Code interface as well. You can switch whenever without causing any issues for the actual things you’re working on.
    
-   Start working through the first few sections of Logical Foundations ([https://softwarefoundations.cis.upenn.edu/lf-current/index.html](https://nam01.safelinks.protection.outlook.com/?url=https%3A%2F%2Fsoftwarefoundations.cis.upenn.edu%2Flf-current%2Findex.html&data=02%7C01%7Caal93%40drexel.edu%7C3040daf4a30046971aca08d85e47822e%7C3664e6fa47bd45a696708c4f080f8ca6%7C0%7C0%7C637363008563682076&sdata=TxV%2Bq7E2ht4O9HF47GD4l7YIgyGu%2BKnG1lP%2BTrTfKGo%3D&reserved=0)). It’s an electronic textbook (volume 1 of 5) on doing logic, formally, in Coq. We’ll be in touch to know when you’ve gotten far enough to switch over to the main project; after that I’d expect to loop back to this text as a point of reference, or for guidance on picking up something new.
    

-   The general approach to OS verification we’ll be using is called separation logic.
    

-   To get a brief overview, read Chapters 1-4 of Program Logics for Certified Compilers ([https://www.cs.princeton.edu/~appel/papers/plcc.pdf](https://nam01.safelinks.protection.outlook.com/?url=https:%2F%2Fwww.cs.princeton.edu%2F~appel%2Fpapers%2Fplcc.pdf&data=02%7C01%7Caal93%40drexel.edu%7C3040daf4a30046971aca08d85e47822e%7C3664e6fa47bd45a696708c4f080f8ca6%7C0%7C0%7C637363008563682076&sdata=GGBFUqzJIoSjXyADhjjSE9sOdusQBgVQhR6npcpWfOM%3D&reserved=0)). The book describes a general framework similar to the one we’ll be using, but the intro material is the best I’m aware of.
    
-   Eventually we’ll be using the Iris project ([https://iris-project.org/](https://nam01.safelinks.protection.outlook.com/?url=https%3A%2F%2Firis-project.org%2F&data=02%7C01%7Caal93%40drexel.edu%7C3040daf4a30046971aca08d85e47822e%7C3664e6fa47bd45a696708c4f080f8ca6%7C0%7C0%7C637363008563692070&sdata=SDsKPOkSs4T5z07eNnsZ8QNVkKceoDfYGrrzUBu%2BLGk%3D&reserved=0)) for separation logic, but we’ll talk through a bunch of stuff before we get there.
    

-   Finally, you’ll need to brush up on some OS development concepts
    

As a point of reference, I’m partial to Operating Systems in Depth ([https://drexel.primo.exlibrisgroup.com/permalink/01DRXU_INST/1aqopv8/alma991014576167604721](https://nam01.safelinks.protection.outlook.com/?url=https%3A%2F%2Fdrexel.primo.exlibrisgroup.com%2Fpermalink%2F01DRXU_INST%2F1aqopv8%2Falma991014576167604721&data=02%7C01%7Caal93%40drexel.edu%7C3040daf4a30046971aca08d85e47822e%7C3664e6fa47bd45a696708c4f080f8ca6%7C0%7C0%7C637363008563692070&sdata=RWzdM3wk58uGjO%2FRxauOQxQBhWXVJpSR0D85OBiAw1Q%3D&reserved=0)). I learned from a draft version of this book, and I still think it’s the best general introduction. Chapters 1-4 cover most of what you’ll need for the OS we’re working on.

## **Repositories/Codebase -**

You should now have access to the Software Logic “Lab” organization on Github, which has a few repositories of interest:

-   [amd64coq](https://nam01.safelinks.protection.outlook.com/?url=https%3A%2F%2Fgithub.com%2Fswlogiclab%2Famd64coq&data=04%7C01%7Caal93%40drexel.edu%7C5d190e1a89614b75563e08d87692cdd1%7C3664e6fa47bd45a696708c4f080f8ca6%7C0%7C0%7C637389720197161337%7CUnknown%7CTWFpbGZsb3d8eyJWIjoiMC4wLjAwMDAiLCJQIjoiV2luMzIiLCJBTiI6Ik1haWwiLCJXVCI6Mn0%3D%7C1000&sdata=neeL3rwUpt289C51FaP4%2BXuyQ4uSY62SrK8AiTCtPus%3D&reserved=0) is work on a formalization of x86-64 assembly in Coq. Currently it’s fairly incomplete, but has enough there to write small snippets of code. The more relevant pieces to you are src/Instructions.v, which contains the definitions of the actual instruction syntax ([https://github.com/swlogiclab/amd64coq/blob/master/src/Instructions.v#L2686](https://nam01.safelinks.protection.outlook.com/?url=https%3A%2F%2Fgithub.com%2Fswlogiclab%2Famd64coq%2Fblob%2Fmaster%2Fsrc%2FInstructions.v%23L2686&data=04%7C01%7Caal93%40drexel.edu%7C5d190e1a89614b75563e08d87692cdd1%7C3664e6fa47bd45a696708c4f080f8ca6%7C0%7C0%7C637389720197171329%7CUnknown%7CTWFpbGZsb3d8eyJWIjoiMC4wLjAwMDAiLCJQIjoiV2luMzIiLCJBTiI6Ik1haWwiLCJXVCI6Mn0%3D%7C1000&sdata=5yEYOIoJNc%2BWj2e4jdtWqdePlYwNAISrWzSchfTsKeU%3D&reserved=0)), and src/Macros.v, which contains some macros for using the instructions more conveniently, including the ability to adapt C-style declarations of structs, unions, and enums. Most of the macro work was done by Satrajit Santra during his spring/summer co-op, and I have since tidied a few things up. Some of the instructions are placeholders until the real versions are added.
    
-   [kern](https://nam01.safelinks.protection.outlook.com/?url=https%3A%2F%2Fgithub.com%2Fswlogiclab%2Fkern&data=04%7C01%7Caal93%40drexel.edu%7C5d190e1a89614b75563e08d87692cdd1%7C3664e6fa47bd45a696708c4f080f8ca6%7C0%7C0%7C637389720197171329%7CUnknown%7CTWFpbGZsb3d8eyJWIjoiMC4wLjAwMDAiLCJQIjoiV2luMzIiLCJBTiI6Ik1haWwiLCJXVCI6Mn0%3D%7C1000&sdata=lPjI87BoWhZLHmC8TZ4q5blkOfAy5%2F62DWOjCN%2FJjgU%3D&reserved=0) is a C implementation of a small OS kernel. We’ll be porting most of it into Coq. The goal for the macros is to make it possible to write code that is very C-like, but still basically raw x86-64 assembly (this will side-step all kinds of issues linking assembly and C both extracted from Coq… instead we’ll only have to extract assembly).
    

[vkern](https://nam01.safelinks.protection.outlook.com/?url=https%3A%2F%2Fgithub.com%2Fswlogiclab%2Fvkern&data=04%7C01%7Caal93%40drexel.edu%7C5d190e1a89614b75563e08d87692cdd1%7C3664e6fa47bd45a696708c4f080f8ca6%7C0%7C0%7C637389720197181323%7CUnknown%7CTWFpbGZsb3d8eyJWIjoiMC4wLjAwMDAiLCJQIjoiV2luMzIiLCJBTiI6Ik1haWwiLCJXVCI6Mn0%3D%7C1000&sdata=xzworoZdet2MILvMeLkTSQquAJX1TAI6N%2Bw2JyLk4dQ%3D&reserved=0) is the *start* of translating kern into macros over x86-64 assembly. It depends on git submodules ([https://www.atlassian.com/git/tutorials/git-submodule](https://nam01.safelinks.protection.outlook.com/?url=https%3A%2F%2Fwww.atlassian.com%2Fgit%2Ftutorials%2Fgit-submodule&data=04%7C01%7Caal93%40drexel.edu%7C5d190e1a89614b75563e08d87692cdd1%7C3664e6fa47bd45a696708c4f080f8ca6%7C0%7C0%7C637389720197181323%7CUnknown%7CTWFpbGZsb3d8eyJWIjoiMC4wLjAwMDAiLCJQIjoiV2luMzIiLCJBTiI6Ik1haWwiLCJXVCI6Mn0%3D%7C1000&sdata=P83CRdts8bYnm7u6sHvfQKiuS8O2yDQvHc5fEyq58ig%3D&reserved=0)) to pull in the amd64coq library. It is currently just enough to be some basic plumbing to get the library pulled in. There is also a copy of the tail end of Satrajit’s co-op work, which was to start translating some of the C kernel into Coq+macros.

There’s another repository we’ll eventually use, which is x64iris. That’s the repository that will contain the code to connect the Iris separation logic framework to the x86-64 semantics, and will eventually be a dependency of vkern once I get it working.

For starters, I’d like you both to start by translating more small pieces of the kernel into C. Things are still a bit rough right now --- we still need to build machinery to link together different assembly routines so they can call each other. So for now, we should focus on small pieces of the kernel that are relatively self-contained. The best examples of this are probably:

-   Spinlocks (src/spinlock.c, include/spinlock.h)
    
-   LAPIC support (src/lapic.c)
    
-   Portions of src/vga.c

I’m planning to tackle support for actual function calls. I’m pointing you at simpler self-contained parts of the kernel first in part so you can get a bit familiar with writing simple code in our weird toolchain, and partly because we could probably use additional macros (e.g., I noticed a couple switch statements and global variables). Once I get those up and running, it will be easier to translate other parts of the kernel as well.

Right now, code is represented as lists of assembly instructions. Some code is generated by calling Coq definitions that compute such lists. Eventually we will need proper support for functions and call instructions, but for now some *short* functions could be defined using Coq functions that return the code (this is technically more like using a C macro than a C function, but for e.g. one-line functions it’s okay). We can also use this right now for places we have used for assembly macros (like converting src/trap.s).

**To see what coding in this setting looks like, you can see some examples at the end of Instructions.v in amd64coq (written by a previous student prior to any C-like macros), or some of the examples in Macros.v.**

## **FAQ -**

-   When you say, "translating more small pieces of the kernel into C", does that mean translating the C code from the kernel to macros in Coq which return C code?  
    **Almost. It means translating the C code from the kernel to macros in Coq which return assembly code.**
    
-   Should I clone the repository and work on this locally for now?  
    **Yes. Go ahead and clone the vkern repo (make sure you initialize the subrepository, per the tutorial I linked). Make a new file spinlock.v which contains translations for each function.**
    
-   And is there any way for me to test the code that I write?  
    **Currently no. In order to test the kernel, we need to have a certain amount of it translated, plus I need to add some stuff to spit out a real-life .s file from a package of assembly routines (which I also need to work on…). I should also mention, if you’re interested in working on some aspects of this (called code extraction) you’re welcome to get involved with that, too, but you should probably still start by getting used to the way we write assembly within Coq.**
    
-   Do you use Coq to prove the correctness of programs using the Hoare logic system ({P} c {Q})?
    

	**In general, there are many ways to prove correctness of programs using Hoare Logic, including automated verifiers. In our case, we will be using Coq, because we'll be using a fairly advanced Hoare/Separation Logic for which there is no effective automation**

-   Is the vkern Threads.v file supposed to be the Coq Macros representation of the kernel code from thread.c?
    

	**Roughly. It grew into an amalgamation of many more things, too (transitive header includes) because we hadn't yet worked out the strategy for separating different bits of code in Coq. From this point onwards, we should have a roughly 1-to-1 mapping between .v files and .c files, though we might need extra .v files for a couple special header files, and for one or two assembly files with no corresponding C file**

-   I’m having some problems with importing the modules base and decidable from stdpp. I downloaded and installed stdpp using opam. Is there a step I might be missing?
    

	**Are you using Coq installed separately, or Coq installed from opam? I’m using the CoqIDE. As soon as you asked I realized I'm using Coq from opam**

	**I used these instructions -**

	- opam repo add coq-released [https://coq.inria.fr/opam/released](https://coq.inria.fr/opam/released)

	- opam install coq-stdpp

	**so probably what's happening is the version of Coq you installed using the installer isn't finding the libraries installed via opam**

	**let me see if there's an easy fix for that, or if the "easier" thing is to reinstall coq using opam**

	**I'd recommend installing** **via opam. opam install coqide should do the right thing**

	**after that you'll probably need to run eval $(opam config env) to get the coqide binary in your path**

-   I am getting an error when compiling Threads.v in vkern which says - “The reference DATATYPES was not found in the current environment.” Do you know which module “DATATYPES” is imported from (line 374)?
    

	**Ah, that is because Threads.v is broken beyond that line. The previous co-op student worked out one approach to dealing with C structures, which I reworked some to make the definitions a little more C-like using Coq's Notation extensions, but not all of those definitions have been converted. (I also haven't finished integrating his support for function calls either)**

	**Makes sense, I commented out stuff beyond that point and it compiled. I can import spinlock_t so that's good**

-   For the registers, should I be using mcontext_t_struct_var or ireg?
    

	**When you mention a register in an instruction, you should be looking at ireg. mcontext_t_struct_var is the names of fields in the mcontext_t struct, which is the structure used to hold the registers of a thread that is not currently executing on the CPU**

-   Does it make sense to get the assembly for the c code using a compiler like [https://godbolt.org/](https://godbolt.org/) and then convert that assembly to coq?
    

	**Only in very limited cases, like for a single line of code. The reason for that is that we'd like to use macros for things like loops and conditionals, so we can reuse a little bit of proof work across all loops in the kernel. Real compilers have lots of clever ways to generate loops/conditionals, and we don't want to bed to do proofs for all of those styles. I mean, for checking stuff like how a certain number of parameters are passed, or how a field access is compiled, sure. Just don't copy paste the output from godbolt to Coq. Okay makes sense, so I could use the compiler for a single line of code or to check general things like arguments passed, ascii values etc**

-   Just confirming, "cfunc" contains a name and an AsmProg and this function "LinkAsmProg", takes a linker map and a cfunc and returns a prog? 

	Definition LinkAsmProg (n:nat) (lm:LinkerMap) (cf:Cfunc) : nat * option prog :=

	let p := body cf in

	let (_,res) := p (n, fun _ => Some []) in

	let (sz,f) := res in

	(sz, (f (extendLM lm (name cf) 0))).

	so when we do this, it returns a prog? -

	Eval compute -[natToWord wordToN wnegate] in LinkAsmProgs 0 EmptyLinkerMap [immediateret; callimm] (Some nil).

**It should. Though I added another function that provides some of the default arguments, you should just be able to call LinkClosedCode with a list of cfuncs** [https://github.com/swlogiclab/amd64coq/blob/master/src/Macros.v#L840](https://github.com/swlogiclab/amd64coq/blob/master/src/Macros.v#L840)

**The other arguments to LinkAsmProg are just noisy defaults**

-   What was causing performance issues with lapic?
    

	**The perf issues you were seeing were a combination of:**

	- **A definition of bind that lead to n! operations per n instructions**
    
	- **Definitions of put, get, Call, and other monad operations which could lead to computing the code twice under certain evaluation strategies (really nitty gritty Coq detail...)**
    
	- **Evaluation blowing up when it tried to compute bitwise operations with REALLY BIG hex values**
    

-   I read online that x86 mov instructions have the format "mov dest, src". I wanted to confirm that our mov_ops in Instructions.v follow the same pattern? Because some of the existing notations for the mov instructions in the Macros are like this -  
    Notation "'movq' src '[[' fld ']]' ',' dst" := (mov (mov_mem64_reg64 (addressing_offset (natToWord 32 (offset_of fld)) src) dst)) (at level 65).  
    Notation "'movq' src ',' dst" := (mov (mov_reg64_reg64 src dst)) (at level 55, only printing).  
    Notation "'movq:' src ',' dst" := (mov (mov_reg64_reg64 src dst)) (at level 55, only parsing).  
    Ideally, do all these mov notations need to be in the format "mov dest, src" or "mov src, dest"?
    

	**Good question! It turns out this is actually a mild controversy: [https://en.wikipedia.org/wiki/X86_assembly_language#Syntax](https://nam10.safelinks.protection.outlook.com/?url=https%3A%2F%2Fen.wikipedia.org%2Fwiki%2FX86_assembly_language%23Syntax&data=04%7C01%7Caal93%40drexel.edu%7Ce12bc0ebc42f4addd84a08d8a513fe4d%7C3664e6fa47bd45a696708c4f080f8ca6%7C0%7C0%7C637440852577223334%7CUnknown%7CTWFpbGZsb3d8eyJWIjoiMC4wLjAwMDAiLCJQIjoiV2luMzIiLCJBTiI6Ik1haWwiLCJXVCI6Mn0%3D%7C1000&sdata=vjc%2Bbrbb8qKdGo2yp1jk8yofcVtxg883s93ePW64H6s%3D&reserved=0) because basically early assembly manuals from AT&T (for other processors) gave the source first, but Intel decided to reverse the ordering. I lean slightly towards AT&T format (mov src, dest), as it’s slightly more consistent with the broader world, and is also the default for GAS (GNU Assembler) which is the one we need to use in order to translate explicitly indirect branches.**

-   When referring to a variable in memory (not an array), would the addressing_base in the mov instruction usually be "rbp"/"rsp"?
    

	**If you mean a local variable in a function, then typically rsp would be the base for local variables, while rbp might be used for stack-passed arguments (those that don’t fit in the 6 registers designated for argument passing).**

-   When variables are declared in C, do I need an assembly instruction for that, or do I only need an instruction when the variable is assigned a value?
    

	**For local variables, the equivalent is simply reserving stack space. For global variables, we do need a global declaration of sorts. For now you can assume there’s some way of loading the address of a given global variable (you could add a pseudo-instruction for this, like with CALL).**

-   In vga.c/vga.v I was having some difficulties changing these two statements from C to Assembly - "vga_color_t textcolor; textcolor = WHITE;". If I use the above definition of vga_color_t, how would I set textcolor = WHITE?
    

	**You should be able to write “enum_val WHITE” and the result should be a nat, as long as that vga_color enum is in scope.**

-   I was going to use the IfElse Macro for an If else statement in C -
1.  if (c != '\n')
2.  Would I use the ascii value for the new line character here ('0A')?

	 **Yes, that’s right.**
## **Coq TIPS -**

1.  it was pretty helpful for me to step through the sample exercises from Software Foundations using the CoqIDE (Solutions on GitHub - [https://github.com/SatyendraBanjare/software-foundations](https://github.com/SatyendraBanjare/software-foundations))
    
2.  I would recommend using the vscoq extension for Coq if you like using VSCode ([https://marketplace.visualstudio.com/items?itemName=siegebell.vscoq](https://marketplace.visualstudio.com/items?itemName=siegebell.vscoq)).
    
3.  For Mac, I used ctrl + command + arrow down to step forward through the proofs (if that does not work try ctrl + option + arrow down).
    
4.  It took me a while to get vscoq to work. My python path was wrong for a while so I could not get it to work.

## **Iris Getting Started -**

1.  If you want something a little different, you could try some of the getting-started material for the specific separation logic we'll be working with: [https://gitlab.mpi-sws.org/iris/tutorial-popl18](https://gitlab.mpi-sws.org/iris/tutorial-popl18)
    

2. There's an exercises folder there which can help with getting some familiarity with doing proofs with iris, and a couple slide-decks (which might not make 100% sense without further explanation, but will likely be useful enough to see what some features are). Practicing some basic coq proofs before doing the iris intro material is probably wise


# **Relevant Links -**


-   AMD64 Calling Conventions for Linux/Mac OSX - [https://courses.cs.washington.edu/courses/cse378/10au/sections/Section1_recap.pdf](https://courses.cs.washington.edu/courses/cse378/10au/sections/Section1_recap.pdf)
    
-   Universes in Gallina - [http://adam.chlipala.net/cpdt/html/Cpdt.Universes.html](http://adam.chlipala.net/cpdt/html/Cpdt.Universes.html)
    
-   Coq Polymorphic Universes - [https://coq.inria.fr/refman/addendum/universe-polymorphism.html](https://coq.inria.fr/refman/addendum/universe-polymorphism.html)
    
-   Comprehensive Formal Verification of an OS Microkernel - [https://ts.data61.csiro.au/publications/nicta_full_text/7371.pdf](https://ts.data61.csiro.au/publications/nicta_full_text/7371.pdf) (long, but because they actually say everything relevant, and discuss some related issues)
    
-   Building Certified Concurrent OS Kernels - here's an overview paper of CertiKOS, which might be slightly easier going than some of the other papers on it: [https://www.cs.yale.edu/flint/flint/publications/cacm19.pdf](https://www.cs.yale.edu/flint/flint/publications/cacm19.pdf)

- Assembly Linking - I think it would be good to read Section 3.4 of Operating Systems in Depth [https://learning.oreilly.com/library/view/operating-systems-in/9780471687238/ch03.html](https://learning.oreilly.com/library/view/operating-systems-in/9780471687238/ch03.html)
-   Monads for functional programming - [http://homepages.inf.ed.ac.uk/wadler/papers/marktoberdorf/baastad.pdf](http://homepages.inf.ed.ac.uk/wadler/papers/marktoberdorf/baastad.pdf)
    
-   Notes on x86-64 programming - [https://www.lri.fr/~filliatr/ens/compil/x86-64.pdf](https://www.lri.fr/~filliatr/ens/compil/x86-64.pdf)
    
-   x64 Architecture - [https://docs.microsoft.com/en-us/windows-hardware/drivers/debugger/x64-architecture](https://docs.microsoft.com/en-us/windows-hardware/drivers/debugger/x64-architecture)
