// SPDX-License-Identifier: AGPL-3.0-or-later
//! SVMRUN02, in SolanaLift.Path.RunDump.parseRun order. The trace is
//! compared with the deployment and capture before independent proving.

use crate::config::ProgramEntry;

#[derive(Debug)]
pub struct Run<'a> {
    pub index: u64,
    pub parent: Option<(u64, u64)>,
    pub tx: u64,
    pub version: u64,
    pub entry: u64,
    pub mapped: bool,
    pub elf: &'a [u8],
    pub registers: [u64; 11],
    pub units: u64,
    pub steps: u64,
    pub callees: Vec<(u64, u64)>,
}

struct Reader<'a>(&'a [u8]);
impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let (v, tail) = self.0.split_at_checked(n).ok_or("truncated SVMRUN02")?;
        self.0 = tail;
        Ok(v)
    }
    fn word(&mut self) -> Result<u64, String> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().expect("eight bytes")))
    }
    fn blob(&mut self) -> Result<&'a [u8], String> {
        let n = usize::try_from(self.word()?).map_err(|_| "blob size")?;
        self.take(n)
    }
    fn bit(&mut self) -> Result<bool, String> {
        match self.word()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err("invalid trace flag".into()),
        }
    }
}

impl<'a> Run<'a> {
    pub fn read(data: &'a [u8], deployed: &ProgramEntry) -> Result<Self, String> {
        let mut b = Reader(data);
        if b.take(8)? != b"SVMRUN02" {
            return Err("wrong run format".into());
        }
        let index = b.word()?;
        let depth = b.word()?;
        let parent = match (b.word()?, b.word()?) {
            (u64::MAX, u64::MAX) if depth == 0 => None,
            (i, j) if depth > 0 && i < index && j != u64::MAX => Some((i, j)),
            _ => return Err("invalid caller coordinates".into()),
        };
        let tx = b.word()?;
        let version = b.word()?;
        let entry = b.word()?;
        let text_offset = b.word()?;
        let _text_hash = b.word()?;
        let text_words = b.word()?;
        let mapped = b.bit()?;
        let elf = b.blob()?;
        if elf != deployed.elf()?.as_slice() {
            return Err("different deployment in execution trace".into());
        }
        let (_, info) = super::load_image(elf)?;
        if (version, entry, text_words) != info
            || text_offset
                .checked_add(text_words.checked_mul(8).ok_or("text length")?)
                .is_none_or(|n| n > elf.len() as u64)
        {
            return Err("different program entry, version or text".into());
        }
        if b.word()? != 11 {
            return Err("invalid sBPF register count".into());
        }
        let mut registers = [0; 11];
        for x in &mut registers {
            *x = b.word()?;
        }
        let budget = b.word()?;
        b.take(16)?; // heap and stack lengths
        let mut regions = vec![];
        for _ in 0..b.word()? {
            let off = b.word()?;
            let capacity = b.word()?;
            let writable = b.bit()?;
            let _host = b.word()?;
            let bytes = b.blob()?;
            if bytes.len() as u64 > capacity || off.checked_add(capacity).is_none() {
                return Err("invalid input region".into());
            }
            regions.push((capacity, writable, bytes));
        }
        let mut callees = vec![];
        for j in 0..b.word()? {
            let key = b.word()?;
            let pc = b.word()?;
            b.take(40)?;
            let before = b.word()?;
            let after = b.word()?;
            let _result = b.word()?;
            let status = b.word()?;
            let callee = b.word()?;
            if pc >= text_words || key > u32::MAX.into() || before > budget || after > before || status != 0 {
                return Err("invalid or failed syscall".into());
            }
            if callee != u64::MAX {
                if callee <= index {
                    return Err("invalid callee index".into());
                }
                callees.push((j, callee));
            }
            for _ in 0..b.word()? {
                b.word()?;
                b.blob()?;
            }
            if b.word()? != regions.len() as u64 {
                return Err("missing updated region sizes".into());
            }
            for &(cap, _, _) in &regions {
                if b.word()? > cap {
                    return Err("region exceeds reservation".into());
                }
            }
        }
        let status = b.word()?;
        let steps = b.word()?;
        let r0 = b.word()?;
        let units = budget.checked_sub(b.word()?).ok_or("compute balance increased")?;
        if status != 0 || r0 != 0 || steps == 0 || b.word()? != regions.len() as u64 {
            return Err("unsuccessful or incomplete sBPF run".into());
        }
        for (i, (cap, writable, start)) in regions.into_iter().enumerate() {
            let number = b.word()?;
            let end = b.blob()?;
            if number != i as u64 || end.len() as u64 > cap || (!writable && end != start) {
                return Err("invalid final region".into());
            }
        }
        if !b.0.is_empty() {
            return Err("trailing execution bytes".into());
        }
        Ok(Self {
            index,
            parent,
            tx,
            version,
            entry,
            mapped,
            elf,
            registers,
            steps,
            units,
            callees,
        })
    }
}
