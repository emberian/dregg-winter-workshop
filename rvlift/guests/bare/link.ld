/* A bare-metal image for the machine of RvLift.Isa.Priv: RAM at 0x80000000, entered there in machine mode. */
OUTPUT_ARCH(riscv)
ENTRY(_start)
MEMORY { RAM (rwx) : ORIGIN = 0x80000000, LENGTH = 1M }
SECTIONS {
  .text   : { KEEP(*(.text.start)) *(.text .text.*) } > RAM
  .rodata : { *(.rodata .rodata.*) } > RAM
  /* The writable sections start on their own page, as in link.x. */
  .data   : ALIGN(4096) { *(.data .data.*) } > RAM
  .bss (NOLOAD) : ALIGN(16) { *(.bss .bss.*) . = ALIGN(16); . += 0x1000; __stack_top = .; } > RAM
}
