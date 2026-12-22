ENTRY(_start)
SECTIONS {
  . = 0x00200800;
  .text : { KEEP(*(.text._start)) *(.text .text.*) }
  .rodata : ALIGN(8) { *(.rodata .rodata.* .srodata .srodata.*) }
  /* The writable sections start on their own page: the lifter's memory port holds whole pages, none with a byte of a
     section that is not writable (RvLift.Arx.PageMap.ok). */
  . = ALIGN(4096);
  .data : ALIGN(8) { *(.data .data.* .sdata .sdata.*) }
  .bss : ALIGN(8) { __bss_start = .; *(.bss .bss.* .sbss .sbss.*) __bss_end = .; }
  /DISCARD/ : { *(.eh_frame) *(.comment) }
}
