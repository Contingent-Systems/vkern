git clone https://gitlab.mpi-sws.org/iris/stdpp.git lib/stdpp
cd lib\stdpp
coqc -Q theories stdpp theories/options.v
coqc -Q theories stdpp theories/base.v
coqc -Q theories stdpp theories/proof_irrel.v
coqc -Q theories stdpp theories/decidable.v
coqc -Q theories stdpp theories/tactics.v
coqc -Q theories stdpp theories/option.v
coqc -Q theories stdpp theories/numbers.v
coqc -Q theories stdpp theories/list.v
coqc -Q theories stdpp theories/list_numbers.v
coqc -Q theories stdpp theories/fin.v
coqc -Q theories stdpp theories/countable.v
coqc -Q theories stdpp theories/vector.v
coqc -Q theories stdpp theories/finite.v
coqc -Q theories stdpp theories/sets.v
REM COQTEST tests/sets.v (ref: tests/sets.ref)
coqc -Q theories stdpp theories/telescopes.v
REM COQTEST tests/telescopes.v (ref: tests/telescopes.ref)
REM COQTEST tests/list.v (ref: tests/list.ref)
coqc -Q theories stdpp theories/relations.v
coqc -Q theories stdpp theories/fin_sets.v
coqc -Q theories stdpp theories/listset.v
coqc -Q theories stdpp theories/lexico.v
coqc -Q theories stdpp theories/prelude.v
coqc -Q theories stdpp theories/strings.v
REM COQTEST tests/length.v (ref: tests/length.ref)
coqc -Q theories stdpp theories/fin_maps.v
coqc -Q theories stdpp theories/pretty.v
coqc -Q theories stdpp theories/infinite.v
coqc -Q theories stdpp theories/fin_map_dom.v
coqc -Q theories stdpp theories/mapset.v
coqc -Q theories stdpp theories/pmap.v
coqc -Q theories stdpp theories/propset.v
coqc -Q theories stdpp theories/gmap.v
coqc -Q theories stdpp theories/gmultiset.v
REM COQTEST tests/notation.v (ref: tests/notation.ref)
coqc -Q theories stdpp theories/coPset.v
coqc -Q theories stdpp theories/namespaces.v
REM COQTEST tests/solve_ndisj.v (ref: tests/solve_ndisj.ref)
REM COQTEST tests/typeclasses.v (ref: tests/typeclasses.ref)
REM COQTEST tests/tactics.v (ref: tests/tactics.ref)
REM COQTEST tests/proper.v (ref: tests/proper.ref)
REM COQTEST tests/numbers.v (ref: tests/numbers.ref)
REM COQTEST tests/pretty.v (ref: tests/pretty.ref)
REM COQTEST tests/eunify.v (ref: tests/eunify.ref)
REM COQTEST tests/fin_maps.v (ref: tests/fin_maps.ref)
REM COQTEST tests/multiset_solver.v (ref: tests/multiset_solver.ref)
coqc -Q theories stdpp theories/boolset.v
coqc -Q theories stdpp theories/stringmap.v
coqc -Q theories stdpp theories/zmap.v
coqc -Q theories stdpp theories/hashset.v
coqc -Q theories stdpp theories/natmap.v
coqc -Q theories stdpp theories/streams.v
coqc -Q theories stdpp theories/listset_nodup.v
coqc -Q theories stdpp theories/nmap.v
coqc -Q theories stdpp theories/coGset.v
coqc -Q theories stdpp theories/functions.v
coqc -Q theories stdpp theories/hlist.v
coqc -Q theories stdpp theories/sorting.v
coqc -Q theories stdpp theories/nat_cancel.v
coqc -Q theories stdpp theories/binders.v

cd ..\amd64coq
coqc -Q ../stdpp/theories stdpp -R src AMD64 src\Word.v
coqc -Q ../stdpp/theories stdpp -R src AMD64 src\PhysMem.v
coqc -Q ../stdpp/theories stdpp -R src AMD64 src\VirtMem.v
coqc -Q ../stdpp/theories stdpp -R src AMD64 src\Bitvector.v
coqc -Q ../stdpp/theories stdpp -R src AMD64 src\Instructions.v
coqc -Q ../stdpp/theories stdpp -R src AMD64 src\Macros.v
cd ..\..
coqc -R src/ VKern -Q lib/stdpp/theories stdpp -R lib/amd64coq/src AMD64 src/Mmap.v
