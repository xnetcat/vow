# An interpreter for a small register bytecode, running about 100 million instructions.
# The machine has 16 registers and stops when it runs off the end of the program.
LDI, ADD, SUB, ADDI, MODI, JLT, OUT = range(7)

#   for i in 0..1000 {
#     for j in 0..10000 {
#       x = x + 7919; if x >= 65521 { x = x - 65521 }
#       sum = sum + x; if x - j >= 10000 { count = count + 1 }; sum = sum + j
#     }
#     sum = sum mod 1000003
#   }
#   print sum, count, x


def program():
    return [
        (LDI, 0, 0, 0), (LDI, 1, 1000, 0), (LDI, 3, 10000, 0), (LDI, 4, 1, 0),
        (LDI, 5, 0, 0), (LDI, 7, 0, 0), (LDI, 6, 65521, 0), (LDI, 2, 0, 0),
        (ADDI, 4, 4, 7919), (JLT, 4, 6, 11), (SUB, 4, 4, 6), (ADD, 5, 5, 4),
        (SUB, 8, 4, 2), (JLT, 8, 3, 15), (ADDI, 7, 7, 1), (ADD, 5, 5, 2),
        (ADDI, 2, 2, 1), (JLT, 2, 3, 8), (MODI, 5, 5, 1000003), (ADDI, 0, 0, 1),
        (JLT, 0, 1, 7), (OUT, 5, 0, 0), (OUT, 7, 0, 0), (OUT, 4, 0, 0),
    ]


def run(code):
    r = [0] * 16
    pc = 0
    n = len(code)
    while pc < n:
        op, a, b, c = code[pc]
        pc += 1
        # Most frequent first.
        if op == ADD:
            r[a] = r[b] + r[c]
        elif op == JLT:
            if r[a] < r[b]:
                pc = c
        elif op == ADDI:
            r[a] = r[b] + c
        elif op == SUB:
            r[a] = r[b] - r[c]
        elif op == LDI:
            r[a] = b
        elif op == MODI:
            # Registers are never negative here, so % is the remainder.
            r[a] = r[b] % c
        elif op == OUT:
            print(r[a])


run(program())
