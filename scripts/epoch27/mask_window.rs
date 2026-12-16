// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Transfer only publicly scheduled positions from the two Everyday80 masks.
//! Both endpoints derive the same schedule before seeing any activation.
//! The private record and all other matrix bytes stay off this worker pipe.

use std::io::{self, Read, Write};
use std::ops::Range;

const COLUMNS: usize = 32;
const SLOTS: usize = u64::BITS as usize;
const RING: usize = COLUMNS * SLOTS;

#[derive(Clone, Copy)]
pub struct Window {
    slots: [u64; 2],
}

pub struct Masks {
    window: Window,
    cols: usize,
    // Key, then increasing slot, then output column. No padding on the wire.
    data: [Vec<u64>; 2],
}

fn invalid() -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, "invalid mask window or shape")
}

fn span(first: usize, count: usize) -> Option<u64> {
    if count == 0 || first.checked_add(count)? > SLOTS {
        return None;
    }
    Some((u64::MAX >> (SLOTS - count)) << first)
}

impl Window {
    pub fn new(primary: usize, live: Range<usize>, alternate: &[usize]) -> io::Result<Self> {
        if primary >= 2 {
            return Err(invalid());
        }
        let mut slots = [0; 2];
        slots[primary] = span(live.start, live.len()).ok_or_else(invalid)?;
        for &slot in alternate {
            slots[1 - primary] |= span(slot, 1).ok_or_else(invalid)?;
        }
        Ok(Self { slots })
    }

    /// The extra wrong-key response at the final projection uses slot
    /// `rows` of key zero. All matrices use the opposite key at slot 63.
    pub fn benchmark(matrix: usize, rows: usize) -> Self {
        assert!(matrix < 256 && rows < SLOTS);
        let controls = [SLOTS - 1, rows];
        Self::new(
            matrix / 128,
            0..rows,
            &controls[..1 + usize::from(matrix == 255)],
        )
        .expect("invalid public benchmark schedule")
    }

    /// Input is exactly the two public mask banks after the verifier record.
    /// The caller checks all coefficients for canonicality before sending.
    pub fn send(&self, cols: usize, data: &[u8], tx: &mut impl Write) -> io::Result<usize> {
        let stride = cols
            .div_ceil(COLUMNS)
            .checked_mul(RING * 8)
            .ok_or_else(invalid)?;
        if cols == 0 || stride.checked_mul(2) != Some(data.len()) {
            return Err(invalid());
        }
        let mut row = Vec::with_capacity(cols * 8);
        let mut sent = 0;
        for (key, mut bits) in self.slots.into_iter().enumerate() {
            let bank = &data[key * stride..(key + 1) * stride];
            while bits != 0 {
                let offset = bits.trailing_zeros() as usize * COLUMNS * 8;
                bits &= bits - 1;
                row.clear();
                for block in bank.chunks_exact(RING * 8) {
                    let take = (cols * 8 - row.len()).min(COLUMNS * 8);
                    row.extend_from_slice(&block[offset..offset + take]);
                }
                tx.write_all(&row)?;
                sent += row.len();
            }
        }
        Ok(sent)
    }

    pub fn receive(self, cols: usize, rx: &mut impl Read) -> io::Result<Masks> {
        if cols == 0 || cols > 1 << 24 {
            return Err(invalid());
        }
        let mut row = vec![0; cols * 8];
        let mut data = [Vec::new(), Vec::new()];
        for (dst, slots) in data.iter_mut().zip(self.slots) {
            let count = slots.count_ones() as usize;
            dst.reserve_exact(cols * count);
            for _ in 0..count {
                rx.read_exact(&mut row)?;
                dst.extend(
                    row.chunks_exact(8)
                        .map(|word| u64::from_le_bytes(word.try_into().unwrap())),
                );
            }
        }
        Ok(Masks {
            window: self,
            cols,
            data,
        })
    }
}

impl Masks {
    pub fn bytes(&self) -> usize {
        self.data.iter().map(|values| values.len() * 8).sum()
    }

    /// No fallback to a neighboring mask, including across a hole between
    /// selected control slots. Reject the entire request before scanning.
    pub fn rows(&self, key: usize, first: usize, count: usize) -> Option<&[u64]> {
        let slots = *self.window.slots.get(key)?;
        let requested = span(first, count)?;
        if slots & requested != requested {
            return None;
        }
        let rank = (slots & ((1u64 << first) - 1)).count_ones() as usize;
        self.data[key].get(rank * self.cols..(rank + count) * self.cols)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn transfer(w: Window, n: usize) -> Masks {
        let words = 2 * n.div_ceil(COLUMNS) * RING;
        let all: Vec<u8> = (0..words as u64).flat_map(u64::to_le_bytes).collect();
        let mut wire = Vec::new();
        assert!(w.send(n, &all[8..], &mut wire).is_err());
        let sent = w.send(n, &all, &mut wire).unwrap();
        assert_eq!(sent, wire.len());
        assert!(w.receive(n, &mut &wire[..sent - 1]).is_err());
        let mut rx = wire.as_slice();
        let masks = w.receive(n, &mut rx).unwrap();
        assert!(rx.is_empty());
        assert_eq!(sent, masks.bytes());
        for key in 0..2 {
            for slot in 0..SLOTS {
                let row = masks.rows(key, slot, 1);
                if w.slots[key] & (1 << slot) == 0 {
                    assert!(row.is_none());
                    continue;
                }
                let base = key * words / 2 + slot * COLUMNS;
                for (j, &v) in row.unwrap().iter().enumerate() {
                    assert_eq!(v, (base + j / COLUMNS * RING + j % COLUMNS) as u64);
                }
            }
        }
        masks
    }

    #[test]
    fn tails_sparse_controls_and_unavailable_slots() {
        let m = transfer(Window::new(1, 8..17, &[63, 0, 5, 5]).unwrap(), 47);
        assert_eq!(m.rows(1, 9, 5).unwrap().len(), 47 * 5);
        for (key, first, len) in [
            (0, 0, 2),
            (1, 8, 0),
            (1, 16, 2),
            (1, 7, 2),
            (2, 8, 1),
            (0, 63, 2),
            (1, usize::MAX, 1),
        ] {
            assert!(m.rows(key, first, len).is_none());
        }
        let full = transfer(Window::new(0, 0..64, &[]).unwrap(), 32);
        assert_eq!(full.rows(0, 0, 64).unwrap().len(), 2048);
        assert!(Window::new(2, 0..1, &[]).is_err());
        assert!(Window::new(1, 0..65, &[]).is_err());
        assert!(Window::new(1, 0..1, &[64]).is_err());
    }

    #[test]
    fn every_bonsai_projection_uses_its_assigned_key() {
        let mut total = 0;
        for i in 0..256 {
            let n = match i % 4 {
                0 if i / 4 % 4 == 3 => 14336,
                0 => 16384,
                2 => 34816,
                _ => 5120,
            };
            let w = Window::benchmark(i, 9);
            let key = i / 128;
            assert_eq!(w.slots[key], 0x1ff);
            assert_eq!(
                w.slots[1 - key],
                (1 << 63) | if i == 255 { 1 << 9 } else { 0 }
            );
            total += w
                .slots
                .iter()
                .map(|s| s.count_ones() as usize * n * 8)
                .sum::<usize>();
        }
        assert_eq!(total, 311_992_320);
        let last = transfer(Window::benchmark(255, 9), 5120);
        assert!(last.rows(0, 9, 1).is_some());
        assert!(last.rows(0, 63, 1).is_some());
        assert!(last.rows(0, 9, 2).is_none());
    }
}
