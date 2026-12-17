import Dsig.Cost.Plan
import Dsig.Cost.Opening

/-!
# The transparent opening, timed and counted at the chooser's rows

`crates/dsig-binfield/tests/opening_timing.rs` builds the `BinPcs` opening at any row the chooser
prints (`cost-model best ...`, or `Dsig.Cost.Calibrate.calibrationRows`), commits a random table,
opens one claim and verifies it. `run20261217` holds one run of it at 52 rows: `2^20`, `2^24` and
`2^26` bits at every rate from `1/2` to `1/64`; `2^28` at every rate; `2^30` at rates `1/2` to
`1/16`; and `2^24` to `2^26` at rates `1/2` to `1/16` with 16 and 24 bits of grinding. Each row
ran as its own process, stopped after setup, after the commitment, after the opening and at the
end, under `perf stat -e instructions:u,cycles:u`; a phase's counts are the difference of two
stops (`CALIB_STOP`). Conditions: persvati, one isolated Zen 5 core (`bench-mode exec --cpu 2`,
CPUs 1-3 boot-isolated, 4.0 GHz pinned, box load 31 then 17 on the other CCX), one thread
(`DSIG_THREADS=1`), `dsig-field` + `dsig-binfield` at `3c4afddcd` (test profile, `opt-level = 3`),
2026-12-17 15:35-15:50 EST. The instruction counts are the box-independent column, given the
instruction set the kernels select at run time (VPCLMULQDQ and AVX-512 on Zen 5); cycles are user
cycles at 4.0 GHz; wall times are one run each, kernel time included.

What the run shows, stated as the fits below with their worst errors over the rows of `2^24` bits
and more (`#guard`):

* commitment: `99.2` instructions per data word plus `2.49 (n - 6) + 76.1` per codeword word
  (worst 7.5%); `22.9` user cycles per data word plus `2.24 (n - 6) + 1.31` per codeword word (worst
  9.1%): the additive FFT's `log2` of the message length per codeword word, then the leaves. Wall
  time is 1.3 to 1.6 times the user cycles: page faults on the fresh codeword and tree buffers.
* opening: `1,072` instructions and `389` cycles per data word (the ring switch and the first
  stage's sum-check over the data), `40.4` instructions and `16.5` cycles per codeword word, `275`
  instructions per query and level, `318` instructions and `138` cycles (34.5 ns) per grinding try
  (worst 10.6% in instructions, 19.3% in cycles). Grinding `b` bits is `2^b` expected tries: at 24
  bits, 0.58 s on one core, more than the rest of a `2^26`-bit opening at rate `1/2` (0.15 s).
* verification: 14 to 90 million instructions, growing with queries and depth; not fitted here.
* bytes: every proof is within 2% of `Opening.expectedBytes` at its row (`#guard`).
-/

namespace Dsig.Cost.Timing

open Dsig.Cost Dsig.ConcreteSecurity.BinPcsPlan

/-- One measured row: its plan shape (`n` bits, rate `2^-r`, folds, final size, grinding bits,
queries), user instructions and cycles of the commitment and the opening (the verification's
instructions), one-run wall microseconds, the proof's bytes and its grinding nonce (the tries are
`nonce + 1`). -/
structure Sample where
  n : Nat
  r : Nat
  folds : List Nat
  final : Nat
  pow : Nat
  q : Nat
  commitIns : Nat
  openIns : Nat
  verifyIns : Nat
  commitCycles : Nat
  openCycles : Nat
  commitUs : Nat
  openUs : Nat
  verifyUs : Nat
  bytes : Nat
  nonce : Nat
  deriving Repr

def run20261217 : List Sample := [
    ⟨20, 1, [4], 10, 0, 400, 6471707, 20133859, 18315336, 1560489, 7114821, 630, 2220, 1312, 125392, 0⟩,
    ⟨24, 1, [5, 2], 11, 0, 396, 88656805, 303764137, 42505334, 27456959, 111106064, 9170, 33990, 3032, 370832, 0⟩,
    ⟨26, 1, [5, 3, 2], 10, 0, 400, 372377423, 1202719113, 51639672, 126558685, 430724828, 42630, 136060, 3072, 516616, 0⟩,
    ⟨20, 2, [5], 9, 0, 200, 9171374, 19592185, 15094040, 2747987, 6976137, 910, 2060, 1104, 97904, 0⟩,
    ⟨24, 2, [5, 3], 10, 0, 198, 153359099, 328025720, 29042516, 48739040, 118747698, 15830, 33670, 2093, 248360, 0⟩,
    ⟨26, 2, [5, 3, 2], 10, 0, 198, 647015937, 1319793601, 37119265, 222793441, 480804727, 77600, 153900, 2531, 343808, 0⟩,
    ⟨20, 3, [5], 9, 0, 132, 16304246, 19554599, 15600982, 5306999, 6975313, 1750, 2110, 1312, 85104, 0⟩,
    ⟨24, 3, [5, 3], 10, 0, 131, 291191589, 381858005, 29722769, 96783679, 143322371, 32830, 40150, 2491, 198112, 0⟩,
    ⟨26, 3, [5, 3, 3], 9, 0, 132, 1174340385, 1550682395, 29735975, 414015160, 574995554, 140160, 173060, 2061, 268112, 0⟩,
    ⟨20, 4, [5], 9, 0, 99, 28722734, 19534451, 19511025, 9789695, 7144553, 3450, 2050, 1848, 76384, 0⟩,
    ⟨24, 4, [6, 3], 9, 0, 99, 528357468, 441222930, 28239193, 183879630, 164447478, 61790, 47720, 2549, 168816, 0⟩,
    ⟨26, 4, [5, 3, 3], 9, 0, 99, 2396251192, 2016729706, 31520596, 842072159, 847452304, 290960, 221760, 2407, 230992, 0⟩,
    ⟨20, 5, [5], 9, 0, 79, 53700244, 19524885, 15274257, 18424858, 6852103, 6150, 2010, 1072, 69776, 0⟩,
    ⟨24, 5, [6, 3], 9, 0, 79, 981961955, 608860939, 22657129, 353140768, 238189656, 121320, 65200, 1543, 148800, 0⟩,
    ⟨26, 5, [6, 3, 3], 8, 0, 79, 4207064267, 2495163019, 24020338, 1546246752, 975642951, 519630, 281370, 1528, 203280, 0⟩,
    ⟨20, 6, [5], 9, 0, 66, 103652508, 19519536, 13756638, 35655737, 7127661, 11420, 2160, 984, 67408, 0⟩,
    ⟨24, 6, [6, 3], 9, 0, 66, 2067263668, 944158293, 20464827, 739659953, 386962516, 265050, 98170, 1344, 138152, 0⟩,
    ⟨26, 6, [6, 3, 3], 8, 0, 66, 8335652167, 3906057499, 21531655, 3160509475, 1508074478, 1165750, 465720, 1412, 182720, 0⟩,
    ⟨28, 1, [5, 3, 2, 2], 10, 0, 400, 1507225314, 4809148013, 68395649, 571962163, 1776383850, 192260, 596810, 3899, 717912, 0⟩,
    ⟨28, 2, [6, 3, 3], 10, 0, 198, 2596030286, 5036200447, 46551770, 968854325, 1880375139, 315780, 618960, 3085, 439072, 0⟩,
    ⟨28, 3, [6, 3, 3], 10, 0, 131, 4701730031, 5741539195, 42567602, 1758999012, 2184365327, 711640, 711740, 3234, 338968, 0⟩,
    ⟨28, 4, [6, 3, 3], 10, 0, 98, 9093757418, 7152380736, 48729792, 3373858890, 2751309510, 1196400, 878770, 4212, 283256, 0⟩,
    ⟨28, 5, [6, 4, 3], 9, 0, 79, 17870890833, 9784777250, 30151472, 7078500871, 3553202503, 2276230, 1154350, 1912, 253776, 0⟩,
    ⟨28, 6, [6, 4, 3], 9, 0, 66, 35399083634, 15239388310, 26754465, 13363718059, 5927982125, 4478190, 1792680, 1753, 224832, 0⟩,
    ⟨30, 1, [6, 3, 3, 2], 10, 0, 400, 6066181836, 18737641653, 88414575, 2381263285, 6902960463, 807280, 2314400, 5241, 927648, 0⟩,
    ⟨30, 2, [6, 3, 3, 2], 10, 0, 198, 10491783255, 20157653040, 56279734, 4029954491, 7504081740, 1339060, 2562520, 3641, 555512, 0⟩,
    ⟨30, 3, [6, 3, 3, 3], 9, 0, 132, 19882463675, 22994671954, 43701323, 7496618400, 8846519846, 2486350, 2839620, 2837, 423552, 0⟩,
    ⟨30, 4, [6, 3, 3, 3], 9, 0, 99, 38464419929, 28673047951, 42580000, 14323157395, 11059967065, 4674810, 3395700, 2969, 353216, 0⟩,
    ⟨24, 1, [5, 3], 10, 16, 367, 88656248, 302545783, 36519615, 26338946, 108672938, 8390, 31490, 2299, 345480, 4131⟩,
    ⟨24, 1, [5, 3], 10, 24, 350, 88656290, 2143526549, 35446265, 26929585, 908217704, 8260, 232550, 2215, 335048, 5818489⟩,
    ⟨25, 1, [5, 2, 2], 10, 16, 367, 178162436, 614988141, 45523263, 55086742, 222723544, 17940, 64880, 2751, 422304, 14249⟩,
    ⟨25, 1, [5, 2, 2], 10, 24, 350, 178162680, 2488883788, 44025728, 55513556, 1038018476, 18210, 275030, 2688, 407688, 5932614⟩,
    ⟨26, 1, [5, 3, 2], 10, 16, 367, 372378014, 1235638500, 49331851, 122543468, 449537413, 41440, 135120, 2863, 495304, 104080⟩,
    ⟨26, 1, [5, 3, 2], 10, 24, 350, 372377914, 17896292937, 47764121, 123793713, 7694871490, 43830, 1991770, 2816, 479008, 52722921⟩,
    ⟨24, 2, [5, 3], 10, 16, 181, 153357984, 377538562, 27463302, 51121315, 141067323, 15660, 38120, 1925, 230712, 156433⟩,
    ⟨24, 2, [5, 3], 10, 24, 173, 153359369, 3722383121, 26748454, 50460107, 1594137704, 15610, 408570, 1907, 222832, 10720382⟩,
    ⟨25, 2, [5, 3, 2], 9, 16, 183, 322101419, 680145663, 29195895, 104718014, 249758684, 33890, 69940, 1892, 272616, 58851⟩,
    ⟨25, 2, [5, 3, 2], 9, 24, 175, 322101904, 1334199677, 28629961, 103929082, 533953425, 33340, 139120, 1788, 267656, 2124557⟩,
    ⟨26, 2, [5, 3, 2], 10, 16, 181, 647016159, 1336377469, 35107965, 218519805, 485172750, 71000, 148230, 2307, 320944, 52458⟩,
    ⟨26, 2, [5, 3, 2], 10, 24, 173, 647015384, 3853738075, 33962125, 216448941, 1584490629, 73950, 424780, 2237, 307736, 8002990⟩,
    ⟨24, 3, [6, 3], 9, 16, 121, 273502735, 374664227, 25155301, 90315353, 141912557, 30450, 38690, 1811, 187288, 54432⟩,
    ⟨24, 3, [6, 3], 9, 24, 116, 273502227, 7347117860, 24730936, 92385891, 3175180921, 29770, 806590, 1832, 183288, 22075327⟩,
    ⟨25, 3, [6, 3], 10, 16, 120, 549146444, 727137655, 32755717, 191270933, 266469737, 61830, 74380, 2553, 216024, 47680⟩,
    ⟨25, 3, [6, 3], 10, 24, 115, 549147472, 4135087965, 32300323, 185944809, 1753614006, 61010, 442740, 2521, 212320, 10810892⟩,
    ⟨26, 3, [5, 3, 3], 9, 16, 121, 1174341112, 1559579625, 28179859, 400566840, 576793767, 136270, 171110, 1998, 249664, 28234⟩,
    ⟨26, 3, [5, 3, 3], 9, 24, 116, 1174340330, 4961106288, 27478299, 410666177, 2052652853, 136050, 542950, 1886, 241256, 10771178⟩,
    ⟨24, 4, [6, 3], 9, 16, 91, 528357666, 462713186, 27194883, 181372257, 176103225, 61460, 48490, 2231, 158112, 67888⟩,
    ⟨24, 4, [6, 3], 9, 24, 86, 528357489, 8282040309, 26684797, 185240534, 3576059572, 61320, 917490, 2259, 153512, 24763413⟩,
    ⟨25, 4, [6, 3], 10, 16, 90, 1061342085, 887831004, 40962929, 368041471, 339534391, 128970, 95990, 3791, 186840, 25785⟩,
    ⟨25, 4, [5, 3, 2], 9, 24, 86, 1132094132, 19360532307, 28049082, 389715810, 8354503349, 130250, 2161520, 2251, 182512, 57944904⟩,
    ⟨26, 4, [6, 3, 3], 8, 16, 91, 2254753809, 1812181194, 26296129, 790244204, 676160023, 263210, 202090, 1849, 213480, 70947⟩,
    ⟨26, 4, [5, 3, 3], 9, 24, 86, 2396251744, 6820275434, 29104937, 823040554, 2847648566, 279540, 765390, 2363, 201200, 15170969⟩ ]

/-- Data words and codeword words of a `2^n`-bit table at rate `2^-r`. -/
def dataWords (n : Nat) : Nat := 2 ^ (n - 6)
def codeWords (n r : Nat) : Nat := 2 ^ (n - 6 + r)

/-- Grinding tries of a run (none without grinding). -/
def tries (pow nonce : Nat) : Nat := if pow = 0 then 0 else nonce + 1

/-- The fitted counts, in thousandths of an instruction or cycle per unit. -/
def commitIns (n r : Nat) : Nat :=
  (99230 * dataWords n + (2488 * (n - 6) + 76121) * codeWords n r) / 1000
/-- User cycles to commit `d` data words at rate `2^-r` (`d` a power of two in the fit; a later
stage's `5 * 2^w` words of extension coefficients are priced by the same line). -/
def commitCyclesOf (d r : Nat) : Nat :=
  (22875 * d + (2238 * Nat.log2 d + 1314) * (d * 2 ^ r)) / 1000
def commitCycles (n r : Nat) : Nat := commitCyclesOf (dataWords n) r
def openIns (n r q grind : Nat) : Nat :=
  (1071665 * dataWords n + 40377 * codeWords n r + 275107 * q * (n + r) + 318290 * grind) / 1000
def openCycles (n r grind : Nat) : Nat :=
  (388577 * dataWords n + 16459 * codeWords n r + 138093 * grind) / 1000

/-- `pred` is within `pct` percent of `meas`. -/
def within (pct pred meas : Nat) : Bool :=
  100 * pred ≤ (100 + pct) * meas && (100 - pct) * meas ≤ 100 * pred

def fitted (s : Sample) : Bool := 24 ≤ s.n

#guard run20261217.length = 52
#guard (run20261217.filter fitted).all fun s => within 8 (commitIns s.n s.r) s.commitIns
#guard (run20261217.filter fitted).all fun s => within 10 (commitCycles s.n s.r) s.commitCycles
#guard (run20261217.filter fitted).all fun s => within 11 (openIns s.n s.r s.q (tries s.pow s.nonce)) s.openIns
#guard (run20261217.filter fitted).all fun s => within 20 (openCycles s.n s.r (tries s.pow s.nonce)) s.openCycles

-- Each sample's row is the sizer's row for its shape, and its proof's bytes are within 2% of the
-- row's expected bytes.
#guard run20261217.all fun s =>
  match sizeRow s.n .classical128 s.r s.folds s.final s.pow with
  | none => false
  | some row =>
    row.queries == s.q &&
      let e := ((⟨row, .merged, .full⟩ : Opening).expectedBytes 1).total
      (e - s.bytes.toFloat).abs ≤ 0.02 * s.bytes.toFloat

/-! ## Prover time in picoseconds

One core at 4.0 GHz is 250 ps a cycle. A one-shot prover's wall time is its user cycles times the
kernel share measured here: 1.35 for the commitment and 1.25 for the opening (page faults on
buffers touched for the first time; a prover that reuses its buffers pays the user cycles). The
grinding's expected tries are `2^pow`. -/

def commitPsOf (d r : Nat) : Nat := commitCyclesOf d r * 250 * 135 / 100
def commitPs (n r : Nat) : Nat := commitPsOf (dataWords n) r
def openPs (n r pow : Nat) : Nat := openCycles n r (if pow = 0 then 0 else 2 ^ pow) * 250 * 125 / 100
def grindPs (pow : Nat) : Nat := if pow = 0 then 0 else 2 ^ pow * 138093 * 250 / 1000

#guard grindPs 24 / 10 ^ 9 = 579

end Dsig.Cost.Timing
