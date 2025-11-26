"""x = '(12, Some [movq_i_r_word WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0, %rdi; ret]): nat * option prog'
#x = "movq_i_r 0, %rdi ;; MFENCE ;; Ret"
my_len = "WO~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0~0"
#print(len(my_len))
x = x[x.find("[")+1:x.find("]")]
y = x.split()
#print(y)
instruction = ""
instruction2 = ""
'''for item in y:
    #if ";" not in item:
    #    instruction = instruction+item
    #else:
    #    end_index = y.index(item)'''

'''for i in range(len(y)):
    if ";" not in y[i]:
        instruction = instruction + " " + y[i]
    else:
        instruction_end_index = i
        instruction = instruction + " " + y[i]
print(instruction)
#if ";" in item:
        #print("hi")
    #else:
    #    print("bye")
    #    instruction = instruction+item"""

# TODO: add comments and clean up variable names 

import base64
instruction_list = "= (12, Some [movq_i_r_word natToWord 64 0, %rdi; ret]) : nat * option prog"
instruction_list = "= (16, Some [movq_i_r_word natToWord 64 1, %rcx; MFENCE; ret])"
#instruction_list = "= (15, Some [movq_i_r_word natToWord 64 0, %rax; lock (cmpxchg (arith_reg64_reg64 %rdi %rcx))])"
def list_to_assembly(instruction_list, function_name):
    string_to_return = ""
    # add function name to top of string to return
    string_to_return += function_name
    # get instruction string by getting string between []
    instruction_list = instruction_list[instruction_list.find("[")+1:instruction_list.find("]")]
    # split instruction string on ;
    instruction_list = instruction_list.split(";")
    # iterate through each instruction
    for instruction in instruction_list:
        # get instruction type
        y = instruction.split(' ')
        if "mov" in y[0]:
            # if instruction is of mov type, replace first word with "mov"
            new_instr = instruction.replace(y[0], "mov")
            if y[1] == "natToWord":
                hex_value = "null"
                if y[2] == '8':
                    # class int(x, base=8)
                    hexi = int(y[3][0])
                    # add leading 0s after 0x based on base
                    hexi = hex(hexi)
                    hex_value = '$' + hexi + ','
                elif y[2] == '16':
                    # class int(x, base=16)
                    hexi = int(y[3][0], 16)
                    hexi = hex(hexi)
                    hex_value = '$' + hexi + ','
                elif y[2] == '32':
                    # class int(x, base=32)
                    hexi = int(y[3][0], 32)
                    hexi = hex(hexi)
                    hex_value = '$' + str(hexi) + ','
                elif y[2] == '64':
                    #hexi = (base64.b64decode('0002')).hex()
                    hex_value = '$' + hexi + ','
                # replace natToWord x x with the hex value
                string_to_replace = y[1] + ' ' + y[2] + ' ' + y[3]
                newest_instr = new_instr.replace(string_to_replace, hex_value)
                #print("\t\t" + newest_instr)
                string_to_return += ("\n\t\t" + newest_instr)
        else:
            #print("\t\t" + x.strip(" "))
            string_to_return += ("\n\t\t" + instruction.strip(" "))
    return string_to_return

#print(list_to_assembly(instruction_list))
print(list_to_assembly(instruction_list, "spinlock_acquire"))