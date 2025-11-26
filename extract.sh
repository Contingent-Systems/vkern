#!/bin/bash
CODE=`coqc -R src/ VKern -Q lib/amd64coq/src AMD64 -Q lib/stdpp/theories stdpp  src/Extraction.v`
CODE=`echo "${CODE}" | sed -e 's/.globl/.globl /'`
CODE=`echo "${CODE}" | sed -e 's/"\(.*\)"/\1/'`
CODE=`echo "${CODE}" | sed -e 's/\.+ (\(.*\))/.+ \1/'`
CODE=`echo "${CODE}" | sed -e 's/ \[/\[/'`
#CODE=`echo "${CODE}" | sed -e 's/(\(.*\))/\1/'`
CODE=`echo "${CODE}" | sed -e 's/\$ /\$/'`
CODE=`echo "${CODE}" | sed -e 's/CALL/call/'`
CODE=`echo "${CODE}" | sed -e 's/WO~/\0xWO~/'`
# Replace sequences of 4 bits with hex characters, 16 times (64/4)
for i in {1..16}
do
	CODE=`echo "${CODE}" | sed -e 's/WO~0~0~0~0/0WO/g'`
	CODE=`echo "${CODE}" | sed -e 's/WO~0~0~0~1/1WO/g'`
	CODE=`echo "${CODE}" | sed -e 's/WO~0~0~1~0/2WO/g'`
	CODE=`echo "${CODE}" | sed -e 's/WO~0~0~1~1/3WO/g'`
	CODE=`echo "${CODE}" | sed -e 's/WO~0~1~0~0/4WO/g'`
	CODE=`echo "${CODE}" | sed -e 's/WO~0~1~0~1/5WO/g'`
	CODE=`echo "${CODE}" | sed -e 's/WO~0~1~1~0/6WO/g'`
	CODE=`echo "${CODE}" | sed -e 's/WO~0~1~1~1/7WO/g'`
	CODE=`echo "${CODE}" | sed -e 's/WO~1~0~0~0/8WO/g'`
	CODE=`echo "${CODE}" | sed -e 's/WO~1~0~0~1/9WO/g'`
	CODE=`echo "${CODE}" | sed -e 's/WO~1~0~1~0/AWO/g'`
	CODE=`echo "${CODE}" | sed -e 's/WO~1~0~1~1/BWO/g'`
	CODE=`echo "${CODE}" | sed -e 's/WO~1~1~0~0/CWO/g'`
	CODE=`echo "${CODE}" | sed -e 's/WO~1~1~0~1/DWO/g'`
	CODE=`echo "${CODE}" | sed -e 's/WO~1~1~1~0/EWO/g'`
	CODE=`echo "${CODE}" | sed -e 's/WO~1~1~1~1/FWO/g'`
done
echo "${CODE}" |\
	sed -e 's/WO//' |\
	sed -e 's/^             //' |\
	grep -v 'Extraction.v' |\
	grep -v '^Warning' |\
	grep -v 'native-compute-disabled' |\
	grep -v 'list CompiledCFunc' |\
	grep -v '= #\[' 
