# Probe: garbled RAM from HSS against a DPF-PIR scan

**Verdict: kill.** Nothing can be built or measured on the garbled-RAM side: the paper has no
implementation. Under any constants it loses on communication by more than 500×. On server compute
it can only win above about 2^20 records, and that figure comes from a floor that leaves out the
paper's own W² and poly(λ) factors. With those factors, the crossover is 2^26 or beyond.

Source idea: §2 of the outside model's note (`gemini-7-0702-fresh-ideas.md`), "Non-interactive dark
agent RAM over terabyte state". It proposed benchmarking an HSS garbled-RAM key-value lookup against
`dpf.rs` EvalAll to find the crossover memory size N*.

## What the paper gives

Fickes, He and Lin, *A Low-Communication Garbled RAM from Homomorphic Secret Sharing*, ePrint
2026/1998.

- **Setting.** A garbler (Alice) garbles a *public* RAM program, its input and its memory. One
  evaluator (Bob) runs it and learns the output. This is not "two non-colluding HSS servers holding
  secret-shared RAM", which is how the idea described it. The garbler's work per program run is the
  same order as the evaluator's.
- **Communication** is O(T·(W+λ)·log N) + W²·poly(λ) bits (abstract; body l.162). Computation for
  both parties is O(T·W²·log N·poly(λ)) (l.165).
- **λ is large.** "For our CP-RLWE-based scheme, λ is the bit-length of a ring element, which is
  often ten or even hundreds of KBs" (l.213–215). For the DDH variants it is "a few thousand bits".
- **No implementation.** "This work is more on the theoretical feasibility, and we do not provide
  implementation" (l.202). It relies on a perfect ORAM that "introduces a large constant"
  (l.204–206).
- **Assumptions.** Circular-power DDH/RLWE, plus a *same-secret* circular variant. The authors "do
  not know whether our assumption is implied by" the earlier ones (CITATIONS.md row 17).

## The baseline we measured

`probe/we/pir-scan` times one server's work for a two-server DPF-PIR read of N 61-bit records. That
work is hfhss's fixed-key-AES GGM full-domain evaluation (`aes_ggm::vdpf_eval_full_into`, hfhss
`d0af4f4`) plus the inner product with the database. The run used one thread on persvati
(`X86AesNi`, `-C target-cpu=native`), and the answer was checked to reconstruct the record.

| N | ns / record | µs / query |
|---|---|---|
| 2^12 | 9.7 | 40 |
| 2^14 | 9.6 | 157 |
| 2^16 | 9.3 | 609 |
| 2^18 | 11.2 | 2,935 |
| 2^19 | 11.7 | 6,154 |

The DPF key is `20 + 16(n−3) + 64` bytes, which is 340 B at n = 19.

The bench found a bug in hfhss. At `domain_bits = 20`, which `vdpf_gen` accepts as its maximum,
every slot of the full evaluation is wrong (1,048,576 of 1,048,576). Two control-bit corrections per
level are packed into a `u32`, and 17 levels need 34 bits. It is reported to the crate's owner on
the board, and the bench stops at 2^19 until it is fixed.

## Crossover, from a floor

To get a **lower bound** on the garbled RAM's cost per memory access, we ignore everything the paper
leaves in poly(λ):

- A tree-ORAM read touches log N buckets. The circuit at each one routes at least the W-bit block, so
  there are at least W·log N homomorphic gate evaluations.
- Each one costs at least one RLWE ring multiplication. At ring dimension 2^12 with AVX-512 NTTs that
  is optimistically about 10 µs. (This is a cost-model figure, not a measurement.)

With W = 64 and N = 2^20, the floor is 1,280 × 10 µs ≈ 13 ms per access. A scan at about 10 ns per
record costs 13 ms at about 1.3 M records. **So even the floor puts N\* near 2^20.** The paper's own
W² factor (Route costs n·ℓ·poly(λ) per cable, and Compress/Extract cost O(ℓ²·poly(λ))) multiplies the
floor by about W = 64 or more, which moves N\* to about 2^26 per core. Real HGate constants push it
further. The scan also parallelises trivially and batches several queries per pass over memory.

On **communication** the garbled RAM never wins. A lookup costs at least λ·log N bits, which is at
least 200 KB at λ = 10 KB and log N = 20. The DPF-PIR query is 340 B per server and the answer 8 B.
Both grow as log N, so the ratio of more than 500× holds at every N. The garbler must also do
poly(λ) work per access, whereas a DPF client does O(log N) AES.

## What would change the verdict

An implemented HSS succinct garbling with a measured cost per homomorphic gate under about 1 µs, and
a garbled RAM whose cost per access is within a small constant of W·log N gates. Those would bring
the compute crossover under 2^20 for workloads where the evaluator, not the link, is the bottleneck.
Programs that *write* data-dependently are the one place a garbled RAM does something a read-only PIR
scan cannot. Nothing in our current dark-inference pipeline needs that.
