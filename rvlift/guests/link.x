ENTRY(_start)
SECTIONS {
  . = 0x00200800;
  .text : { KEEP(*(.text._start)) *(.text .text.*) }
  .rodata : ALIGN(8) { *(.rodata .rodata.* .srodata .srodata.*) }
  .data : ALIGN(8) { *(.data .data.* .sdata .sdata.*) }
  .bss : ALIGN(8) { __bss_start = .; *(.bss .bss.* .sbss .sbss.*) __bss_end = .; }
  /DISCARD/ : { *(.eh_frame) *(.comment) }
}
