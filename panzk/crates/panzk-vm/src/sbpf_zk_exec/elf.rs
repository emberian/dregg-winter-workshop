// SPDX-License-Identifier: AGPL-3.0-or-later
//! Solana runtime relocation for the execution book's deployed images.

use super::{SbpfVersion, cpi::Program, sbpf_raw};
use solana_program_runtime::{
    invoke_context::InvokeContext,
    solana_sbpf::{
        elf::Executable,
        program::{BuiltinProgram, SBPFVersion},
        verifier::RequisiteVerifier,
        vm::Config,
    },
};

/// Resolve legacy calls exactly once, after the runtime has relocated the ELF.
/// Static calls in v3 already distinguish a relative target from a syscall.
/// Keep the unmodified relocated text in the legacy read-only image.
pub fn load(elf: &[u8]) -> Result<Program, String> {
    load_image(elf).map(|x| x.0)
}

/// Return the execution image together with (version, entry PC, number of text slots).
pub fn load_image(elf: &[u8]) -> Result<(Program, (u64, u64, u64)), String> {
    type Context = InvokeContext<'static, 'static>;
    let config = Config {
        optimize_rodata: false,
        enabled_sbpf_versions: SBPFVersion::V0..=SBPFVersion::V3,
        ..Config::default()
    };
    let loader = BuiltinProgram::<Context>::new_loader(config);
    let exe = Executable::load(elf, std::sync::Arc::new(loader)).map_err(|e| format!("sBPF ELF: {e:?}"))?;
    exe.verify::<RequisiteVerifier>().map_err(|e| format!("sBPF text: {e:?}"))?;
    let version = match exe.get_sbpf_version() {
        SBPFVersion::V0 => SbpfVersion::V0,
        SBPFVersion::V1 => SbpfVersion::V1,
        SBPFVersion::V2 => SbpfVersion::V2,
        SBPFVersion::V3 => SbpfVersion::V3,
        _ => return Err("unsupported sBPF version".into()),
    };
    let (address, text) = exe.get_text_bytes();
    let (slots, tail) = text.as_chunks::<8>();
    let entry = exe.get_entrypoint_instruction_offset();
    if !tail.is_empty() || entry >= slots.len() {
        return Err("misaligned text or entry outside sBPF program".into());
    }
    let ro = exe.get_ro_section();
    let legacy = !exe.get_sbpf_version().static_syscalls();
    if legacy
        && !ro
            .get((address & 0xffff_ffff) as usize..)
            .is_some_and(|region| region.starts_with(text))
    {
        return Err("legacy text outside its read-only image".into());
    }
    let mut code = Vec::with_capacity(slots.len());
    for (pc, raw) in slots.iter().enumerate() {
        let mut word = u64::from_le_bytes(*raw);
        if legacy && raw[0] == 0x85 {
            let hash = (word >> 32) as u32;
            word = match exe.get_function_registry().lookup_by_key(hash) {
                Some((_, target)) => {
                    if target >= slots.len() {
                        return Err(format!("call at {pc} outside text"));
                    }
                    let rel = i32::try_from(target as i64 - pc as i64 - 1).map_err(|_| "call displacement")?;
                    sbpf_raw(0x85, 0, 1, 0, rel)
                }
                None => sbpf_raw(0x85, 0, 0, 0, hash as i32),
            };
        }
        code.push(word);
    }
    let info = (version.as_u64(), entry as u64, slots.len() as u64);
    Ok((Program::new(version, code, entry, ro.to_vec()).with_text_vaddr(address), info))
}
