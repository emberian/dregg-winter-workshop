//! Launched kernels that read and write memory: upstream catena-lang's own runtime fixtures, lowered
//! to a `WRegion` with RAM ports and run from Lean, against the walker's evaluation and a direct
//! computation here.

use catena_lang::codegen::GpuDialect;
use dsig_catena::{
    CatenaError, CatenaProgram, Memory, catena_to_region, catena_to_wregion, eval_memory, eval_wregion, sources,
};

const MATMUL: &str = include_str!("../fixtures/catena-lang/matmul_naive_u64.hex");
const BF16: &str = include_str!("../fixtures/catena-lang/bf16.hex");

fn cells(base: u64, size: u64, values: &[u64]) -> Memory {
    (0u64..).zip(values).map(|(i, &v)| (base + size * i, v)).collect()
}

/// The matrix product at fixed shape: the loop bounds and the grid must be known when lowering.
fn matmul(rows: u64, inner: u64, columns: u64, width: u64) -> CatenaProgram {
    let k = |v: u64| format!("(const.u64.0x{v:016x})");
    let entry = format!(
        "(def program test.matmul : {{((cap.ref mem) val) ((cap.ref mem) val) ((cap.own mem) val)}} -> ((cap.own mem) val) =
 ([a b c.]
  ({{{} {} {} [.a] [.b] [.c] {}}} matmul_simple_naive.main.matmul [r.])
  [.r]
 ))",
        k(rows),
        k(inner),
        k(columns),
        k(width)
    );
    CatenaProgram::compile(sources::with_full_stdlib(&[MATMUL, &entry]), &["test.matmul"], GpuDialect::Hip).unwrap()
}

const A: u64 = 0x1000;
const B: u64 = 0x2000;
const C: u64 = 0x4000;

fn check_matmul(rows: usize, inner: usize, columns: usize, width: u64) {
    let prog = matmul(rows as u64, inner as u64, columns as u64, width);
    let a: Vec<u64> = (0..rows * inner).map(|i| ((i * 3 + 1) % 11) as u64).collect();
    // Large entries, so that the products wrap.
    let b: Vec<u64> = (0..inner * columns).map(|i| u64::MAX - ((i * 5 + 2) % 13) as u64).collect();
    let want: Vec<u64> = (0..rows * columns)
        .map(|i| {
            (0..inner)
                .map(|j| a[(i / columns) * inner + j].wrapping_mul(b[j * columns + i % columns]))
                .fold(0, u64::wrapping_add)
        })
        .collect();
    let bytes = |n: usize| 8 * n as u64;
    let inputs = [A, bytes(a.len()), B, bytes(b.len()), C, bytes(want.len())];
    // Every output element starts at a value no product takes.
    let start = [cells(A, 8, &a), cells(B, 8, &b), cells(C, 8, &vec![77; want.len()])].concat();
    let end = [cells(A, 8, &a), cells(B, 8, &b), cells(C, 8, &want)].concat();

    assert_eq!(eval_memory(&prog, "test.matmul", &inputs, &start).unwrap(), (vec![C, bytes(want.len())], end.clone()));
    let wr = catena_to_wregion(&prog, "test.matmul", true).unwrap();
    assert!(wr.has_ram_ports);
    let run = eval_wregion(&wr, &inputs, &[], &[], &start).unwrap();
    assert_eq!(run.outputs, vec![C, bytes(want.len())]);
    assert_eq!(run.memory, end);

    // A buffer one element short: upstream asserts on its size, and so does the region.
    let mut short = inputs;
    short[3] -= 8;
    assert!(matches!(eval_memory(&prog, "test.matmul", &short, &start), Err(CatenaError::Trap(_))));
    assert!(eval_wregion(&wr, &short, &[], &[], &start).is_err());
    // Without RAM ports the kernel is refused.
    assert!(matches!(catena_to_wregion(&prog, "test.matmul", false), Err(CatenaError::Unsupported { .. })));
    assert!(matches!(catena_to_region(&prog, "test.matmul"), Err(CatenaError::Unsupported { .. })));
}

#[test]
fn matmul_launch_with_whole_tiles() {
    check_matmul(4, 3, 2, 2);
}

#[test]
fn matmul_launch_with_partial_tiles() {
    check_matmul(3, 2, 3, 2);
}

#[test]
fn matmul_launch_with_a_tile_larger_than_the_result() {
    check_matmul(1, 1, 1, 4);
}

/// Upstream's bf16 kernel reads pairs (4 bytes) and writes single elements (2 bytes), so a cell is 2
/// bytes and a pair is two cells. The body is cut to `low + high`, the grid to four threads.
#[test]
fn accesses_of_two_sizes_share_cells() {
    let from = BF16.find("  ([.x2 x3] stdlib.test.numeric.add [x4.])").unwrap();
    let to = from + BF16[from..].find("  ([.output x0 x8]").unwrap();
    let src = format!(
        "{}  ([.x2 x3] stdlib.models.memory.bf16.add [x8.])\n{}",
        &BF16[..from],
        &BF16[to..]
    )
    .replace("const.u64.0x0000000000000100", "const.u64.0x0000000000000004")
    .replace("(def program main :", "(def program test.pairs :");
    let prog = CatenaProgram::compile(
        sources::with_core_stdlib(&[sources::MEMORY_HEX, sources::NUMERIC_HEX, &src]),
        &["test.pairs"],
        GpuDialect::Hip,
    )
    .unwrap();
    let bf16 = |x: f32| u64::from(x.to_bits() >> 16);
    let pairs = [(1.0f32, 2.0f32), (-0.5, 0.25), (3.0, -3.0), (96.0, 1.5)];
    let flat: Vec<u64> = pairs.iter().flat_map(|&(l, h)| [bf16(l), bf16(h)]).collect();
    let sums: Vec<u64> = pairs.iter().map(|&(l, h)| bf16(l + h)).collect();
    let inputs = [A, 16, B, 8];
    let start = cells(A, 2, &flat);
    let end = [start.clone(), cells(B, 2, &sums)].concat();
    assert_eq!(eval_memory(&prog, "test.pairs", &inputs, &start).unwrap(), (vec![], end.clone()));
    let wr = catena_to_wregion(&prog, "test.pairs", true).unwrap();
    let run = eval_wregion(&wr, &inputs, &[], &[], &start).unwrap();
    assert_eq!(run.memory, end);
    assert_eq!(run.ram_trace_len, 4 * 3);
    // The output over the second half of the input: threads run in order, so thread 0 overwrites the
    // cell that thread 2 reads as its low half.
    let alias = [A, 16, A + 8, 8];
    let a = eval_memory(&prog, "test.pairs", &alias, &start).unwrap().1;
    assert_eq!(eval_wregion(&wr, &alias, &[], &[], &start).unwrap().memory, a);
    assert_ne!(a[6].1, sums[2]);
}
