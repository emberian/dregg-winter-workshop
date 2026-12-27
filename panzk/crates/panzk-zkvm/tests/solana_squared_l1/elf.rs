// SPDX-License-Identifier: AGPL-3.0-or-later
// Deployed programs as the execution book has them. Included by tests of the library, too: the module above
// brings `sbpf_zk_exec`, for a library that names itself links its own dev-dependency beside itself, and what
// it exports to Lean is there twice.
use super::sbpf_zk_exec::{SbpfVersion, cpi::Program, sbpf_raw};
use solana_program_runtime::solana_sbpf::{elf::Executable, program::BuiltinProgram, vm::Config};

/// A deployed ELF as the runtime's loader leaves it. Calls name their target by a hash there; the
/// execution book has them relative.
pub fn load_elf(path: &std::path::Path) -> Program {
    let elf = std::fs::read(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let program = load_elf_bytes(&elf);
    println!(
        "{}: {} instructions, text at {:#x}, {} read-only bytes",
        path.display(),
        program.code().len(),
        program.text_vaddr(),
        program.rodata().len()
    );
    program
}

/// Load a v0 ELF directly from bytes with its relocated code, read-only region, and `.text` address.
#[allow(dead_code)]
pub fn load_elf_bytes(elf: &[u8]) -> Program {
    type Ctx = solana_program_runtime::invoke_context::InvokeContext<'static, 'static>;
    let loader = BuiltinProgram::<Ctx>::new_loader(Config { optimize_rodata: false, ..Config::default() });
    let exe = Executable::<Ctx>::load(elf, std::sync::Arc::new(loader)).expect("an ELF the loader takes");
    let (text_vaddr, text) = exe.get_text_bytes();
    let version = SbpfVersion::V0;
    assert_eq!(exe.get_sbpf_version() as u64, 0);
    let code = text
        .chunks_exact(8)
        .enumerate()
        .map(|(pc, w)| {
            let (w, imm) = (u64::from_le_bytes(w.try_into().unwrap()), u32::from_le_bytes(w[4..].try_into().unwrap()));
            match exe.get_function_registry().lookup_by_key(imm) {
                _ if w as u8 != 0x85 => w,
                Some((_, target)) => sbpf_raw(0x85, 0, 1, 0, target as i32 - pc as i32 - 1),
                None => sbpf_raw(0x85, 0, 0, 0, imm as i32),
            }
        })
        .collect();
    // From the first address of the read-only region on, the text included.
    let rodata = exe.get_ro_section().to_vec();
    assert!(rodata[(text_vaddr & 0xFFFF_FFFF) as usize..].starts_with(text));
    Program::new(version, code, exe.get_entrypoint_instruction_offset(), rodata)
        .with_text_vaddr(text_vaddr)
}
