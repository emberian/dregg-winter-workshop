# A bare-metal guest: machine mode with traps, environment calls and the timer's interrupt.
#
# The main loop adds 1, 2, 3, ... into s0. The timer interrupts it every PERIOD ticks of the clock; the handler counts the
# interrupt, moves the compare register on and returns with mret. After TICKS interrupts the program makes an environment call
# (service 1: the handler puts the count of interrupts in a0 and returns past the ecall), checks it, masks the timer, leaves
# `ticks` and `sum` in memory and stays at `done`. A wrong count or an unexpected trap stays at `fail`.
#
# Every instruction is one that RvLift.Isa.MState.step covers (decodeM, machineTable): RV64IMC and Zicsr on the table's CSRs, 8-byte
# loads and stores at mtime and mtimecmp. There is no wfi and no fence.i.
#
#   clang --target=riscv64-unknown-elf -march=rv64imc_zicsr -mabi=lp64 -mno-relax -nostdlib -static -fuse-ld=lld \
#     -Wl,-T,bare/link.ld bare/timer.S -o elf/timer.elf

        .equ MTIMECMP, 0x02004000
        .equ MTIME,    0x0200bff8
        .equ PERIOD,   64
        .equ TICKS,    3
        .equ MTIE,     1 << 7
        .equ MSTATUS_MIE, 1 << 3

        .section .text.start, "ax"
        .globl _start
_start:
        la      sp, __stack_top
        csrw    mscratch, sp            # the handler's stack is the program's: machine mode only
        la      t0, trap
        csrw    mtvec, t0               # direct mode: `trap` is 4-aligned
        csrr    t0, mhartid
        bnez    t0, fail

        call    arm
        li      t0, MTIE
        csrs    mie, t0
        csrsi   mstatus, MSTATUS_MIE

        li      s0, 0                   # the sum
        li      s1, 0                   # the last term
        la      s2, ticks
        li      s3, TICKS
loop:
        addi    s1, s1, 1
        add     s0, s0, s1
        ld      t0, 0(s2)
        bltu    t0, s3, loop

        csrci   mstatus, MSTATUS_MIE
        li      t0, MTIE
        csrc    mie, t0
        li      a7, 1
        ecall                           # a0 := the interrupts counted
        ld      t0, 0(s2)
        bne     a0, t0, fail
        la      t1, sum
        sd      s0, 0(t1)
done:   j       done
fail:   j       fail

# The next interrupt is PERIOD ticks from now. Clobbers t0, t1.
arm:
        li      t0, MTIME
        ld      t1, 0(t0)
        addi    t1, t1, PERIOD
        li      t0, MTIMECMP
        sd      t1, 0(t0)
        ret

        .balign 4
trap:
        addi    sp, sp, -32
        sd      ra, 0(sp)
        sd      t0, 8(sp)
        sd      t1, 16(sp)
        csrr    t0, mcause
        bltz    t0, interrupt
        li      t1, 11                  # an environment call from machine mode
        bne     t0, t1, fail
        li      t1, 1
        bne     a7, t1, fail
        la      t0, ticks
        ld      a0, 0(t0)
        csrr    t0, mepc                # ecall has no compressed form
        addi    t0, t0, 4
        csrw    mepc, t0
        j       leave
interrupt:
        slli    t0, t0, 1
        srli    t0, t0, 1
        li      t1, 7                   # the timer
        bne     t0, t1, fail
        la      t0, ticks
        ld      t1, 0(t0)
        addi    t1, t1, 1
        sd      t1, 0(t0)
        call    arm
leave:
        ld      ra, 0(sp)
        ld      t0, 8(sp)
        ld      t1, 16(sp)
        addi    sp, sp, 32
        mret

        .data
        .balign 8
        .globl ticks, sum
ticks:  .dword  0
sum:    .dword  0
