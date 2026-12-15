"""Emit a Rust test of the current SDK staging boundary with small instrumented stores.

python3 docs/notes/review-value.py | ssh hbox 'd=$(mktemp -d) && cd "$d" &&
  ~/.cargo/bin/rustc +1.99.1 --edition=2021 -Ccodegen-units=1 --test - -o check &&
  DSIG_THREADS=2 ./check --test-threads=1 --nocapture'

Only venue_staging and the outside settlement method are production source.
Deliberately substitute the inner settlement with six observable writes.
Exercises recoverable Err returns in one process, excluding panic, disk,
proof semantics, durable replay and external chain effects.
"""
from pathlib import Path
import hashlib

src = (Path(__file__).resolve().parents[2] /
       "dreggference/crates/dreggference-sdk/src/dreggfi_router.rs").read_text()


def block(signature, indent):
    if src.count(signature) != 1:
        raise ValueError("staging API changed, review the harness")
    start = src.index(signature)
    close = "\n" + " " * indent + "}\n"
    return src[start:src.index(close, start) + len(close)]


staging = block("mod venue_staging {", 0)
outer = block("    pub fn settle_interchain_cow_and_residual(", 4)
print("// reviewed blocks", hashlib.sha256((staging + outer).encode()).hexdigest())
print(staging)
print(r"""
use std::{cell::Cell, rc::Rc};
type ChainShieldedPool = u64;
type RelayedCoReceiptOrder = u64;
type DarkSettlementTerms = ();
type InterchainSettlementReport = ();
type DreggFiRouterError = usize;

trait ExternalLiquidityVenue: venue_staging::Stage {
    fn fill(&mut self);
    fn balance(&self) -> u64;
}
#[derive(Clone)]
struct Independent(u64);
impl ExternalLiquidityVenue for Independent {
    fn fill(&mut self) { self.0 += 1; }
    fn balance(&self) -> u64 { self.0 }
}

// A deliberately nonconforming Clone implementation for the negative control.
#[derive(Clone)]
struct Shared(Rc<Cell<u64>>);
impl ExternalLiquidityVenue for Shared {
    fn fill(&mut self) { self.0.set(self.0.get()+1); }
    fn balance(&self) -> u64 { self.0.get() }
}

struct Probe(usize);
impl Probe {
""")
print(outer)
print(r"""
    fn settle_interchain_cow_and_residual_inner(
        &self, a:&mut u64, b:&mut u64, x:&mut u64, y:&mut u64,
        _: [u64;2], _: (), _: u8, _: u8, _: u64,
        venues:&mut [&mut dyn ExternalLiquidityVenue],
    ) -> Result<(), usize> {
        let after = |n| if self.0 == n { Err(n) } else { Ok(()) };
        after(0)?;
        *a += 1; after(1)?;
        venues[0].fill(); after(2)?;
        *x += 1; after(3)?;
        *b += 1; after(4)?;
        venues[1].fill(); after(5)?;
        *y += 1; after(6)
    }
}

fn run(v:&mut dyn ExternalLiquidityVenue, cut:usize)->bool {
    let (mut a,mut b,mut x,mut y,mut w)=(1,2,3,4,Independent(6));
    let mut apply = |step| Probe(step).settle_interchain_cow_and_residual(
        &mut a,&mut b,&mut x,&mut y,[0;2],(),0,0,0,&mut [v,&mut w]);
    assert_eq!(apply(cut),Err(cut));
    let unchanged=[a,b,x,y,v.balance(),w.balance()]==[1,2,3,4,5,6];
    Probe(7).settle_interchain_cow_and_residual(
        &mut a,&mut b,&mut x,&mut y,[0;2],(),0,0,0,&mut [v,&mut w]).unwrap();
    let once=[a,b,x,y,v.balance(),w.balance()]==[2,3,4,5,6,7];
    unchanged && once
}
#[test]
fn fail_after_each_store_then_retry(){
    for cut in 0..=6 {
        assert!(run(&mut Independent(5),cut));
        assert_eq!(run(&mut Shared(Rc::new(Cell::new(5))),cut),cut<2);
    }
    println!("Independent stores passed all seven cuts. Shared balance diverged at cuts 2 through 6.");
}
""")
