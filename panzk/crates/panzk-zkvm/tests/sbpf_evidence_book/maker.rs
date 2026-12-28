// SPDX-License-Identifier: AGPL-3.0-or-later
//! Deployable program from `an_account_for_a_deployed_program`, shared by
//! the paid inbox and live node tests. No syscalls or CPI.

use panzk_zkvm::sbpf_zk_exec::{SbpfVersion, insn};

pub fn elf() -> Vec<u8> {
    v0_elf(&maker())
}

/// A program that makes its first account sixteen bytes long and writes the first byte of its instruction there. The payer comes after the account, whose room for growth begins at its data.
fn maker() -> Vec<u64> {
    let v = SbpfVersion::V0;
    vec![
        insn::mov64_imm(3, 16),
        insn::stxdw(v, 1, 3, 88),
        // The account has no data yet: eleven words, its room and a word; the payer the same; the length of the instruction's data.
        insn::mov64_reg(2, 1),
        insn::add64_imm(2, 8 + 2 * (88 + 10_240 + 8) + 8),
        insn::ldxb(v, 4, 2, 0),
        insn::stxb(v, 1, 4, 96),
        insn::mov64_imm(0, 0),
        insn::exit(),
    ]
}

/// A deployable sBPF v0 file of this code, with `.text` at `0x120`.
pub(super) fn v0_elf(slots: &[u64]) -> Vec<u8> {
    let text_off: u64 = 0x120;
    let text_len: u64 = (slots.len() * 8) as u64;
    let shstrtab: &[u8] = b"\0.text\0.shstrtab\0";
    let shstr_off = text_off + text_len;
    let shoff = (shstr_off + shstrtab.len() as u64).next_multiple_of(8);

    let mut elf = vec![0u8; 64];
    elf[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    elf[18..20].copy_from_slice(&247u16.to_le_bytes()); // EM_BPF
    elf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    elf[24..32].copy_from_slice(&text_off.to_le_bytes()); // e_entry = 0x120
    elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    elf[40..48].copy_from_slice(&shoff.to_le_bytes()); // e_shoff
    elf[48..52].copy_from_slice(&0u32.to_le_bytes()); // e_flags = SBPF v0
    elf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    elf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    elf[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum
    elf[58..60].copy_from_slice(&64u16.to_le_bytes()); // e_shentsize
    elf[60..62].copy_from_slice(&3u16.to_le_bytes()); // e_shnum
    elf[62..64].copy_from_slice(&2u16.to_le_bytes()); // e_shstrndx

    // Program header 0: PT_LOAD (PF_R | PF_X) at 0x120
    elf.extend_from_slice(&1u32.to_le_bytes()); // p_type = PT_LOAD
    elf.extend_from_slice(&5u32.to_le_bytes()); // p_flags = PF_R | PF_X
    elf.extend_from_slice(&text_off.to_le_bytes()); // p_offset
    elf.extend_from_slice(&text_off.to_le_bytes()); // p_vaddr
    elf.extend_from_slice(&text_off.to_le_bytes()); // p_paddr
    elf.extend_from_slice(&text_len.to_le_bytes()); // p_filesz
    elf.extend_from_slice(&text_len.to_le_bytes()); // p_memsz
    elf.extend_from_slice(&4096u64.to_le_bytes()); // p_align
    assert_eq!(elf.len(), 120);
    elf.resize(text_off as usize, 0);
    for w in slots {
        elf.extend_from_slice(&w.to_le_bytes());
    }
    elf.extend_from_slice(shstrtab);
    elf.resize(shoff as usize, 0);

    // Section 0: SHT_NULL
    elf.extend_from_slice(&[0u8; 64]);
    // Section 1: .text (sh_addr = sh_offset = 0x120)
    elf.extend_from_slice(&1u32.to_le_bytes()); // sh_name = ".text"
    elf.extend_from_slice(&1u32.to_le_bytes()); // sh_type = SHT_PROGBITS
    elf.extend_from_slice(&6u64.to_le_bytes()); // sh_flags = SHF_ALLOC | SHF_EXECINSTR
    elf.extend_from_slice(&text_off.to_le_bytes()); // sh_addr
    elf.extend_from_slice(&text_off.to_le_bytes()); // sh_offset
    elf.extend_from_slice(&text_len.to_le_bytes()); // sh_size
    elf.extend_from_slice(&0u32.to_le_bytes()); // sh_link
    elf.extend_from_slice(&0u32.to_le_bytes()); // sh_info
    elf.extend_from_slice(&8u64.to_le_bytes()); // sh_addralign
    elf.extend_from_slice(&0u64.to_le_bytes()); // sh_entsize
    // Section 2: .shstrtab
    elf.extend_from_slice(&7u32.to_le_bytes()); // sh_name = ".shstrtab"
    elf.extend_from_slice(&3u32.to_le_bytes()); // sh_type = SHT_STRTAB
    elf.extend_from_slice(&0u64.to_le_bytes()); // sh_flags
    elf.extend_from_slice(&0u64.to_le_bytes()); // sh_addr
    elf.extend_from_slice(&shstr_off.to_le_bytes()); // sh_offset
    elf.extend_from_slice(&(shstrtab.len() as u64).to_le_bytes()); // sh_size
    elf.extend_from_slice(&0u32.to_le_bytes()); // sh_link
    elf.extend_from_slice(&0u32.to_le_bytes()); // sh_info
    elf.extend_from_slice(&1u64.to_le_bytes()); // sh_addralign
    elf.extend_from_slice(&0u64.to_le_bytes()); // sh_entsize
    elf
}
