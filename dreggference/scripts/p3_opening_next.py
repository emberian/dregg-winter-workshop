"""Price three rate-8 salted WHIR opening shapes without proving or deploying."""

import argparse
from dataclasses import dataclass
from itertools import product
from math import prod
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


QUESTION = """
use p3_binary_pcs::whir::{
    BinaryWhirDomain, BinaryWhirProfile, CommitmentParams, preset::keccak64,
};

fn main() {
    let exit = std::env::args().nth(1).as_deref() == Some("--exit");
    let sizes = if exit { 21 } else { 23 };
    let schedules: &[(usize, usize, usize)] = if exit {
        &[(3, 2, 3), (4, 2, 3)]
    } else {
        &[(4, 2, 4), (5, 2, 3), (5, 1, 3)]
    };
    for &(first, reduction, step) in schedules {
        let params = CommitmentParams {
            security_bits: 104, query_grinding: 0, log_inv_rate: 8,
            first_folding: first, first_reduction: reduction, folding: step,
            commitment_ood: true,
        };
        let commitment = keccak64::witness_commitment(sizes, &params, 1).unwrap();
        let pcs = commitment.pcs();
        let bits = pcs.readings_security(1, false).unwrap().error().bits();
        let shape = pcs.proof_shape(1, false).unwrap();
        let domain = BinaryWhirDomain::<keccak64::Val>::default();
        let config = BinaryWhirProfile::proven_list_decoding(104, 8, step)
            .with_first_round(first, reduction)
            .config::<keccak64::Challenge, keccak64::Val, keccak64::Challenger, _>(sizes - 6, &domain)
            .unwrap();
        let rounds = config.round_parameters();
        let terminal = config.final_round_config();
        let queries = [rounds[0].num_queries, rounds[1].num_queries, config.terminal().num_queries];
        let depths = [rounds[0].log_folded_domain_size, rounds[1].log_folded_domain_size,
                      terminal.log_folded_domain_size];
        let folds = config.folding_schedule();
        assert_eq!(folds.len(), 3);
        assert_eq!(queries.iter().sum::<usize>(), shape.stir_queries);
        assert_eq!(shape.opened_base_elements, queries[0] << folds[0]);
        assert_eq!(shape.opened_extension_elements, (queries[1] << folds[1]) + (queries[2] << folds[2]));
        assert_eq!(shape.grinding_bits, 0);
        assert_eq!(config.max_pow_bits(), 0);
        assert!(rounds.iter().all(|r| r.ood_samples == 1));
        assert_eq!(config.commitment_ood_samples(), 1);
        println!("{reduction} {bits:.6} {} {} {} {} {} {} {} {} {} {}",
            folds[0], folds[1], folds[2], queries[0], queries[1], queries[2],
            depths[0], depths[1], depths[2], config.final_sumcheck_rounds());
    }
}
"""


def schedule_rows(deps, *, exit_only=False):
    (pcs,) = deps.glob("libp3_binary_pcs-*.rlib")
    with TemporaryDirectory(prefix="p3-opening-shape-") as root:
        source = Path(root) / "geometry.rs"
        executable = source.with_suffix("")
        source.write_text(QUESTION)
        subprocess.run(
            ["rustc", "+nightly", "--edition=2024", "-C", "opt-level=1",
             "-L", f"dependency={deps}", "--extern", f"p3_binary_pcs={pcs}",
             str(source), "-o", str(executable)],
            check=True,
        )
        return subprocess.check_output([executable, *(["--exit"] if exit_only else [])], text=True).splitlines()


def frontier(depth, count):
    """Expected sibling and parent counts for the transcript's binary strata."""
    groups = [i for i in range(count.bit_length()) if count & (1 << i)]
    occupied = [
        (1 << level) * (1 - prod(1 - min(1, 2 ** (group - level)) for group in groups))
        for level in range(depth + 1)
    ]
    parents = sum(occupied[:-1])
    return 2 * parents - sum(occupied[1:]), parents


@dataclass(frozen=True)
class Shape:
    reduction: int
    bits: float
    folds: tuple
    queries: tuple
    depths: tuple
    tail: int

    @classmethod
    def parse(cls, line):
        reduction, bits, *rest = line.split()
        a, b, c, n0, n1, n2, d0, d1, d2, tail = map(int, rest)
        return cls(int(reduction), float(bits), (a, b, c), (n0, n1, n2), (d0, d1, d2), tail)

    @property
    def symbols(self):
        a, b, c = (n << k for n, k in zip(self.queries, self.folds, strict=True))
        return a, b + c

    @property
    def siblings_and_parents(self):
        return tuple(map(sum, zip(*(frontier(d, n) for d, n in zip(self.depths, self.queries)))))

    @property
    def packet_bytes(self):
        a, b = self.symbols
        siblings, _ = self.siblings_and_parents
        return 7488 + 8*a + 24*b + 64*sum(self.queries) + 32*siblings + 24*((1 << self.tail) - 32)


def price(base, target):
    """Differences from the rate-8 baseline under a grid of unit gas prices."""
    a0, b0 = base.symbols
    a, b = target.symbols
    more_parents = target.siblings_and_parents[1] - base.siblings_and_parents[1]
    more_bytes = target.packet_bytes - base.packet_bytes
    if target == base:
        return 0, 0

    totals = []
    for gf64, paired, stir32, odd_selector, final_mul in product(
        (500, 750), (1500, 2300), (7500, 13000), (1200, 1800), (1000, 1600)
    ):
        # Fit the observed rate-5 to rate-8 intervals at unchanged row width.
        gf192 = (581193 - 256*gf64) / 224
        batch_fixed = (409929 - 132*paired - 5*stir32) / 25
        fold_delta = (a-a0)*gf64 + (b-b0)*gf192
        terminal_delta = (
            -target.queries[0]*odd_selector
            + (target.queries[1]-base.queries[1])*(4*paired + batch_fixed)
            + (2*target.queries[2]-base.queries[2])*stir32
            + 32*final_mul
        )
        totals.append(fold_delta + terminal_delta + 400*more_parents + 16*more_bytes)
    return round(min(totals)), round(max(totals))


def main():
    command = argparse.ArgumentParser(description=__doc__)
    command.add_argument("--deps", required=True, type=Path, help="warm P3 release dependency directory")
    args = command.parse_args()
    base, *options = map(Shape.parse, schedule_rows(args.deps.resolve()))
    for shape in (base, *options):
        print(shape, "symbols", shape.symbols,
              "siblings", round(shape.siblings_and_parents[0], 1),
              "bytes", round(shape.packet_bytes), "gas_delta", price(base, shape))


if __name__ == "__main__":
    main()
