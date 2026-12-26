// SPDX-License-Identifier: AGPL-3.0-or-later
//! A call projects its public byte strings onto aligned cells in read/write
//! order. A partial store leaves both neighboring byte ranges unconstrained
//! in value, but requires equality before and after. The same SLBC ports
//! are linked to the chronological Twist tape.
use super::*;
use crate::cfg_slab::{Table, Tables};
use crate::{Layout, LinkHost, LinkPort, LinkTarget, Wiring};

const COPY: u64 = 0x717cc4a3;
const SET: u64 = 0x3770fb22;
const CMP: u64 = 0x5fdcde31;

fn slice(xs: &[(u64, Vec<u8>)], va: u64, n: u64) -> Result<&[u8]> {
    if n == 0 && xs.is_empty() {
        return Ok(&[]);
    }
    match xs {
        [(at, bytes)] if *at == va && bytes.len() as u64 == n => Ok(bytes),
        _ => Err(SbpfCfgError::Io),
    }
}
impl CallRecord {
    fn check_bytes(&self) -> Result<()> {
        let [a, b, n, out, _] = self.args;
        if !matches!(self.key, COPY | SET | CMP) {
            return Ok(());
        }
        if self.cost != 10.max(n / 250) || self.result != 0 {
            return Err(SbpfCfgError::Io);
        }
        let ok = match self.key {
            COPY => a.abs_diff(b) >= n && slice(&self.reads, b, n)? == slice(&self.writes, a, n)?,
            SET => {
                self.reads.is_empty() && slice(&self.writes, a, n)?.iter().all(|&x| x == b as u8)
            }
            _ => {
                if self.reads.len() != if n == 0 { 0 } else { 2 } {
                    return Err(SbpfCfgError::Io);
                }
                let (lhs, rhs) = self.reads.split_at(self.reads.len() / 2);
                let diff = slice(lhs, a, n)?
                    .iter()
                    .zip(slice(rhs, b, n)?)
                    .find(|(x, y)| x != y)
                    .map_or(0, |(&x, &y)| i32::from(x) - i32::from(y));
                slice(&self.writes, out, 4)? == diff.to_le_bytes()
            }
        };
        if !ok {
            return Err(SbpfCfgError::Io);
        }
        Ok(())
    }
}

struct Cell {
    va: u64,
    offset: usize,
    len: usize,
    value: u64,
    write: bool,
}
impl Cell {
    fn wire(&self, w: &mut Wiring, at: usize) {
        w.fix_word(at, self.va, 64);
        let rd = at + 64;
        let wr = at + 128;
        w.fix_word(wr + self.offset, self.value, self.len);
        if self.write {
            w.equal_run(rd, wr, self.offset);
            let hi = self.offset + self.len;
            w.equal_run(rd + hi, wr + hi, 64 - hi);
        } else {
            w.equal_run(rd, wr, 64);
        }
    }
}

pub(super) struct Spans {
    rows: Vec<Vec<Cell>>,
    tables: BTreeMap<usize, Table>,
}
impl Spans {
    pub fn new(s: &SbpfStatement, cap: usize) -> Result<Self> {
        let mut rows = vec![];
        let mut left = cap;
        for call in &s.calls {
            call.check_bytes()?;
            let mut row = vec![];
            for (write, chunks) in [(false, &call.reads), (true, &call.writes)] {
                for (va, b) in chunks {
                    if b.is_empty() || !s.allows(*va, b.len() as u64, write) {
                        return Err(SbpfCfgError::Memory);
                    }
                    let mut p = 0;
                    while p < b.len() {
                        left = left.checked_sub(1).ok_or(SbpfCfgError::Capacity)?;
                        let a = va + p as u64;
                        let off = (a % 8) as usize;
                        let take = (8 - off).min(b.len() - p);
                        let mut value = [0; 8];
                        value[..take].copy_from_slice(&b[p..p + take]);
                        row.push(Cell {
                            va: a & !7,
                            offset: off * 8,
                            len: take * 8,
                            value: u64::from_le_bytes(value),
                            write,
                        });
                        p += take;
                    }
                }
            }
            rows.push(row);
        }
        Ok(Self {
            rows,
            tables: BTreeMap::new(),
        })
    }
    pub fn links(
        &mut self,
        groups: &[super::plan::Group],
        vk: &SbpfCfgVerifyingKey,
        t: &mut Tables,
    ) -> Result<Vec<(LinkTarget, Vec<LinkHost>)>> {
        let mut hosts = BTreeMap::<usize, Vec<LinkHost>>::new();
        for g in groups {
            let r = &vk.regions[g.region];
            let ports = &r.ram[3];
            if !ports.is_empty()
                && (r.calls.len() != 1 || ports.iter().any(|p| p[0] != r.calls[0][0]))
            {
                return Err(SbpfCfgError::Key);
            }
            if r.calls.is_empty() {
                continue;
            }
            let ps = r
                .calls
                .iter()
                .map(|c| LinkPort {
                    en_word: c[0],
                    addr_word: Some(c[1]),
                    val_words: std::iter::once(c[0])
                        .chain(ports.iter().flat_map(|p| p[2..].iter().copied()))
                        .collect(),
                })
                .collect();
            hosts
                .entry(ports.len())
                .or_default()
                .push(g.table.host(t, ps));
        }
        let mut links = vec![];
        for (n, hs) in hosts {
            let width = 1 + 3 * n;
            let stride = width.next_power_of_two();
            if capacity(self.rows.len()) > MAX / stride {
                return Err(SbpfCfgError::Capacity);
            }
            let table = Table::new(t, capacity(self.rows.len()), stride);
            links.push((table.target(width, true), hs));
            self.tables.insert(n, table);
        }
        if self
            .rows
            .iter()
            .any(|r| !self.tables.contains_key(&r.len()))
        {
            return Err(SbpfCfgError::Io);
        }
        Ok(links)
    }
    pub fn wire(&self, layout: &Layout, w: &mut Wiring) {
        for (&n, t) in &self.tables {
            let base = layout.segment(t.id).offset;
            for i in 0..1 << t.lanes {
                let at = base + (i << t.stride);
                if let Some(row) = self.rows.get(i).filter(|r| r.len() == n) {
                    w.fix_word(at, 1, 64);
                    for (j, cell) in row.iter().enumerate() {
                        cell.wire(w, at + 64 * (1 + 3 * j))
                    }
                } else {
                    w.fix_word(at, 0, 64)
                }
            }
        }
    }
    pub fn fill(
        &self,
        layout: &Layout,
        data: &mut [u64],
        idx: usize,
        r: &Region,
        start: usize,
    ) -> Result<()> {
        let n = r.ram[3].len();
        let row = &self.rows[idx];
        if n != row.len() {
            return Err(SbpfCfgError::Io);
        }
        let t = self.tables[&n];
        let base = layout.word_range(t.id).start + (idx << (t.stride - 6)) + 1;
        for (i, (p, c)) in r.ram[3].iter().zip(row).enumerate() {
            let [_, _, addr, rd, wr] = p.map(|j| data[start + j]);
            let mask = (u64::MAX >> (64 - c.len)) << c.offset;
            if addr != c.va
                || wr & mask != c.value << c.offset
                || (rd ^ wr) & if c.write { !mask } else { u64::MAX } != 0
            {
                return Err(SbpfCfgError::Io);
            }
            data[base + 3 * i..][..3].copy_from_slice(&[addr, rd, wr]);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn sbpf_cfg_memory_calls() {
        let mut call = CallRecord {
            key: COPY,
            args: [HEAP + 15, INPUT + 7, 3, 0, 0],
            cost: 10,
            result: 0,
            reads: vec![(INPUT + 7, vec![3, 4, 5])],
            writes: vec![(HEAP + 15, vec![3, 4, 5])],
        };
        assert!(call.check_bytes().is_ok());
        call.writes[0].1[2] ^= 1;
        assert!(call.check_bytes().is_err());
        call.args = [INPUT + 8, INPUT + 7, 3, 0, 0];
        call.writes = vec![(INPUT + 8, vec![3, 4, 5])];
        assert!(call.check_bytes().is_err());
        call.key = SET;
        call.args = [HEAP + 5, 0x1ab, 4, 0, 0];
        call.reads.clear();
        call.writes = vec![(HEAP + 5, vec![0xab; 4])];
        assert!(call.check_bytes().is_ok());
        call.writes[0].1[1] = 0;
        assert!(call.check_bytes().is_err());
        call.key = CMP;
        call.args = [INPUT, HEAP, 3, STACK, 0];
        call.reads = vec![(INPUT, vec![1, 4, 0]), (HEAP, vec![1, 7, 255])];
        call.writes = vec![(STACK, (-3i32).to_le_bytes().to_vec())];
        assert!(call.check_bytes().is_ok());
        call.writes[0].1 = (-1i32).to_le_bytes().to_vec();
        assert!(call.check_bytes().is_err());
    }
}
