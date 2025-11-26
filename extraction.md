# Extracting amd64coq Code to Assembly

This document outlines how to extract code written via amd64coq to a ```.s``` file that can be compiled with Clang or GCC.

## Assumptions

1. You are running Linux, MacOS, or Windows Subsystem for Linux.
    - If you are new to WSL, try [our instructions](https://github.com/swlogiclab/wiki/wiki/Getting-up-and-Running-with-WSL)
2. Within WSL, you have kern and vkern checked out in ``adjacent`` directories (i.e., there is a directory that contains subdirectories for both vkern and kern).
    - Remember (per wiki instructions) that you probably do not want to do this in any subdirectory of ```/mnt```, since that make file accesses really slow.  When in doubt, ```cd ~``` to set up your directories.
3. You have all dependencies for kern, and can run ```make os.iso``` in its directory without errors.
4. You have all dependencies for vkern (including having checked out the nested copies of stdpp and amd64coq) and can build the code you wish to extract.

## General Outline

Code extraction works essentially fully simplifying the Coq term representing the assembly code, and abusing Coq's macro facilities to print it out in a format that is acceptable input the GAS --- the GNU Assembler (i.e., GNU ```as```) --- which is the assembler supported by GCC, which Clang aims to faithfully support.

To export some code, the main steps are:

1. Package the code you wish to export, with any local dependencies, into a ```CModule``` (defined in amd64coq)
2. Update ```src/Extraction.v``` in *this* repository (vkern) to import this.
3. Run ```extract.sh```, dumping the output into a ```.s``` file
4. Modify the build system of kern to omit the C definitions you're replacing, and refer to this ```.s``` file.

The next sections give more detail about each step

## Packaging Code For Export

At the end of the module you are going to export from, define a new ```CModule``` named ```exports```. The name is a convention; the tools don't care, but it makes it easier to find later.

```CModule```s have two pieces, a list of global variables, and a list of code bodies (```CFunc```s). Currently the global variables are ignored, so just pass a ```nil``` list.
Sort your functions in the list so that every function only calls functions given *earlier* in the list.  Currently we do not support functions that directly call each other.

## Updating Extraction.v

Here are the current (at the time of writing) contents of ```src/Extraction.v```:

```coq
Require Import NArith.
Require Import AMD64.Modules.
Import GASSyntax.

Require VKern.trap.

Set Printing Width 120.

Eval native_compute in
    CompileModuleCode 0%N EmptyLinkerMap ((code trap.exports)++nil).
```

To extend this to extract additional code:

1. ```Require``` (only require, not ```Require Import```) your module.
2. Make sure the corresponding .v file you're extracting from is listed in ```_CoqProject```
3. Modify the list (constructed currently from ```code trap.exports``` and ```nil``` via list append (i.e., ```++```)) to also include the exports from your module., e.g., updating the last line to
```coq
Eval native_compute in
    CompileModuleCode 0%N EmptyLinkerMap ((code trap.exports)++(code Vkern.mymodule.exports)++nil).
```
This global list of extracted functions is subject to the same constraint as the one within your module: anything the code you're adding calls must be before it in the list. Dually, if you're updating existing code, your code should be earlier in the list than anything that calls *it*.

There's one caveat: Currently there's still a ```CALL``` pseudo-instruction which you can use instead of ```Call```, which will be treated as a regular label-based call by the assembler.  This is how you'll need to call kernel functionality that is still implemented in C for the time being.


## Extraction script

Run ```extract.sh``` and dump the output to a file, like so:

```bash
./extract.sh > code.s
```

You don't have to name the output file ```code.s```, but it should end with ```.s```, and the basename shouldn't be the same as any actual file in kern.

Check the output to make sure all your code is there.  If not, you used a ```Call``` to refer to a function that was not linked earlier in the list of functions. Check any ```Call```s in the function you listed right after the last one that appears in the file.

## Hack the kern build

Now comes the most ad hoc part of this: modify the build system of kern to refer to the newly extracted assembly instead of the C functionality you're replacing.

The simplest case is if you've completely replaced all the code in a particular C file which has no global definitions. In that case you can just replace mention of that .c file's object (```.o``` file) from kern's ```Makefile``` (specifically, from the ```OBJECTS```), and replace it with ```../vkern/code.o```.  The generic rules will figure out to build the .o file from the .s file you generated above.

Then you can build and debug or run the kernel as normal (or at least, build as normal, then debug to see if some of your new Coq-extracted code is buggy).

Things get more annoying if you've only replaced *part* of some C file's functionality.  In that case:

- Still add ```../vkern/code.o``` to the list of ```OBJECTS```
- Go to the C file and comment out any function you've reimplemented in Coq
- If necessary, add a new forward declaration of the removed C function (should rarely be needed)