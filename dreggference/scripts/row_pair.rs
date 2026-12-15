// Public evaluations along a line in the existing binary field. Local
// research helper, compiled against the same warm dsig-binfield library.
use dsig_binfield::{BinExt as E, GF2_64};
use std::io::{self, Read, Write};

fn main() -> io::Result<()> {
    let mut bytes = Vec::new();
    io::stdin().read_to_end(&mut bytes)?;
    let mut data = bytes.as_slice();
    let mut read = |size| {
        let (head, tail) = data.split_at(size);
        data = tail;
        head
    };
    let mut word = || u32::from_le_bytes(read(4).try_into().unwrap()) as usize;
    let (degree, count, length, outputs) = (word(), word(), word(), word());
    let code: Vec<_> = (0..length).map(|_| (word(), word(), word())).collect();
    let indices: Vec<_> = (0..outputs).map(|_| word()).collect();
    let mut endpoint = || (0..count).map(|_| E::from_bytes(read(40).try_into().unwrap())).collect::<Vec<_>>();
    let left = endpoint();
    let right = endpoint();
    assert!(data.is_empty());
    let mut out = io::BufWriter::new(io::stdout().lock());
    let mut regs = Vec::with_capacity(count+length);
    for i in 0..=degree {
        let t = GF2_64(i as u64);
        regs.clear();
        regs.extend(left.iter().zip(&right).map(|(&x,&y)| x ^ (x ^ y).mul_gf64(t)));
        for &(op,a,b) in &code {
            regs.push(match op {
                0 => regs[a] ^ regs[b],
                1 => regs[a] * regs[b],
                _ => panic!("non-polynomial opcode"),
            });
        }
        for &j in &indices {
            out.write_all(&regs[j].to_bytes())?;
        }
    }
    out.flush()
}
