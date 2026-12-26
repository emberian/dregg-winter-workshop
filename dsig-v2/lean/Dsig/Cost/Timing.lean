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
(`DSIG_THREADS=1`), `dsig-field` + `dsig-binfield` at `db93cb8aa` (test profile, `opt-level = 3`),
2026-12-17 15:35-15:50 EST. The instruction counts are the box-independent column, given the
instruction set the kernels select at run time (VPCLMULQDQ and AVX-512 on Zen 5); cycles are user
cycles at 4.0 GHz; wall times are one run each, kernel time included.

`runHead` repeats the run at `16d59fc25` (after `0047ac8a0` moved the first stage's ring-switching
contractions onto `StageColumns`; 17:00 EST, box load 22 on the other CCX). The commitment did not
change. The opening did: 1.5 to 3.7 times faster at `2^26 .. 2^30` bits and rates `1/2 .. 1/8`
(`2^30` bits at rate `1/2`: 0.57 s against 2.12 s), and no longer linear in the data: per data
word 344 cycles at `2^24` bits falling to 135 at `2^30` (rate `1/2`), about 20 cycles a codeword
word at low rates, and a step with the first fold (`2^24` bits: 31 ms with first fold 5, 65 ms
with 6). The fits below are to `runHead`, with their worst errors over the rows of `2^24` bits and
more (`#guard`); `run20261217` stays as the record of the opening before the change.

* commitment: `99.2` instructions per data word plus `2.49 (n - 6) + 76.1` per codeword word
  (worst 7.5%); `22.9` user cycles per data word plus `2.24 (n - 6) + 1.31` per codeword word (worst
  11.4%): the additive FFT's `log2` of the message length per codeword word, then the leaves. Wall
  time is 1.3 to 1.6 times the user cycles: page faults on the fresh codeword and tree buffers.
* opening: `44.7` cycles per data word, `20.0` per codeword word and `144,497` times the square root
  of the data words (the first stage's row and column contractions), `138` cycles (34.5 ns) per
  grinding try; instructions `149.0`, `49.9`, `544,594` and `318` (worst 40% in cycles, 44% in
  instructions: the three terms do not capture the first fold's step). Wall time is 1.0 to 1.1
  times the user cycles. Grinding `b` bits is `2^b` expected tries: at 24 bits, 0.58 s on one core.
* verification: 14 to 90 million instructions, growing with queries and depth; not fitted here.
* bytes: every proof is within 2% of `Opening.expectedBytes` at its row (`#guard`, both runs).

Before the change (`run20261217`), for the record:

* commitment: `99.2` instructions per data word plus `2.49 (n - 6) + 76.1` per codeword word
  (worst 7.5%); `22.9` user cycles per data word plus `2.24 (n - 6) + 1.31` per codeword word (worst
  9.1%): the additive FFT's `log2` of the message length per codeword word, then the leaves. Wall
  time is 1.3 to 1.6 times the user cycles: page faults on the fresh codeword and tree buffers.
* opening: `1,072` instructions and `389` cycles per data word (the ring switch and the first
  stage's sum-check over the data), `40.4` instructions and `16.5` cycles per codeword word, `275`
  instructions per query and level (worst 10.6% in instructions, 19.3% in cycles).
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

/-- The same rows at `16d59fc25`, after the first stage's change (`0047ac8a0`). -/
def runHead : List Sample := [
    ⟨20, 1, [4], 10, 0, 400, 6471288, 73225783, 18396697, 1824553, 19979441, 610, 4910, 1286, 125392, 0⟩,
    ⟨24, 1, [5, 2], 11, 0, 396, 88656508, 326278408, 42793250, 26571208, 90158057, 8110, 22920, 2835, 370832, 0⟩,
    ⟨26, 1, [5, 3, 2], 10, 0, 400, 372377353, 735034172, 51960457, 123614849, 219324953, 41040, 56480, 2963, 516616, 0⟩,
    ⟨20, 2, [5], 9, 0, 200, 9171515, 194454537, 15100531, 2686094, 51877502, 860, 13020, 1153, 97904, 0⟩,
    ⟨24, 2, [5, 3], 10, 0, 198, 153358381, 350546486, 29168281, 49708092, 101191889, 15470, 25390, 1993, 248360, 0⟩,
    ⟨26, 2, [5, 3, 2], 10, 0, 198, 647015298, 852107018, 37409246, 217945546, 266387935, 71830, 68690, 2381, 343808, 0⟩,
    ⟨20, 3, [5], 9, 0, 132, 16304808, 194395006, 15649590, 5155524, 51806886, 1690, 13010, 1298, 85104, 0⟩,
    ⟨24, 3, [5, 3], 10, 0, 131, 291189938, 404377205, 29882814, 96125219, 123130269, 31750, 31300, 2353, 198112, 0⟩,
    ⟨26, 3, [5, 3, 3], 9, 0, 132, 1174340918, 1082990761, 29954462, 406182260, 360171242, 135050, 95660, 2033, 268112, 0⟩,
    ⟨20, 4, [5], 9, 0, 99, 28722273, 194375569, 19552719, 10114342, 52060512, 3580, 13420, 1905, 76384, 0⟩,
    ⟨24, 4, [6, 3], 9, 0, 99, 528356898, 852962166, 28374488, 177864509, 254215584, 59920, 65050, 2283, 168816, 0⟩,
    ⟨26, 4, [5, 3, 3], 9, 0, 99, 2396252556, 1549046941, 31735563, 821201837, 539050952, 269330, 142280, 2390, 230992, 0⟩,
    ⟨20, 5, [5], 9, 0, 79, 53701008, 194365001, 15319099, 18938926, 51814096, 6250, 13030, 1043, 69776, 0⟩,
    ⟨24, 5, [6, 3], 9, 0, 79, 981961354, 1020601921, 22772586, 349414861, 321924553, 116110, 82300, 1460, 148800, 0⟩,
    ⟨26, 5, [6, 3, 3], 8, 0, 79, 4207065398, 2343724622, 24201231, 1539754062, 832261113, 505920, 218610, 1491, 203280, 0⟩,
    ⟨20, 6, [5], 9, 0, 66, 103652020, 194361742, 13795654, 36532116, 51558026, 11430, 13000, 948, 67408, 0⟩,
    ⟨24, 6, [6, 3], 9, 0, 66, 2067263615, 1355902431, 20580461, 730228602, 462090810, 239670, 118090, 1335, 138152, 0⟩,
    ⟨26, 6, [6, 3, 3], 8, 0, 66, 8335651634, 3754623112, 21686818, 3072685617, 1403391881, 1017440, 367380, 1347, 182720, 0⟩,
    ⟨28, 1, [5, 3, 2, 2], 10, 0, 400, 1507226563, 2377499767, 69052113, 561026032, 754174197, 189010, 210080, 3953, 717912, 0⟩,
    ⟨28, 2, [6, 3, 3], 10, 0, 198, 2596030379, 2628880447, 46835053, 928702798, 806505746, 296300, 209920, 2917, 439072, 0⟩,
    ⟨28, 3, [6, 3, 3], 10, 0, 131, 4701731302, 3334203403, 42807036, 1693480018, 1112641595, 554340, 284720, 3045, 338968, 0⟩,
    ⟨28, 4, [6, 3, 3], 10, 0, 98, 9093757321, 4745062396, 48986200, 3248915473, 1703458231, 1060370, 437020, 4022, 283256, 0⟩,
    ⟨28, 5, [6, 4, 3], 9, 0, 79, 17870890455, 7377449438, 30361665, 6386853114, 2865586955, 2098940, 719460, 1863, 253776, 0⟩,
    ⟨28, 6, [6, 4, 3], 9, 0, 66, 35399084264, 12832062803, 26953538, 12959295534, 5154403853, 4106140, 1302840, 1667, 224832, 0⟩,
    ⟨30, 1, [6, 3, 3, 2], 10, 0, 400, 6066182356, 7302725734, 89179252, 2380792074, 2268387358, 752450, 571920, 4881, 927648, 0⟩,
    ⟨30, 2, [6, 3, 3, 2], 10, 0, 198, 10491782458, 8722720064, 56750200, 3996247591, 2798356250, 1261320, 721960, 3387, 555512, 0⟩,
    ⟨30, 3, [6, 3, 3, 3], 9, 0, 132, 19882465018, 11559731359, 44035366, 7125555029, 3810761938, 2234800, 1017980, 2702, 423552, 0⟩,
    ⟨30, 4, [6, 3, 3, 3], 9, 0, 99, 38464419312, 17238118338, 42913486, 13600093525, 6333904658, 4261780, 1628410, 2976, 353216, 0⟩,
    ⟨24, 1, [5, 3], 10, 16, 367, 88657180, 325073066, 36733288, 26694671, 89678896, 8210, 22430, 2221, 345480, 4131⟩,
    ⟨24, 1, [5, 3], 10, 24, 350, 88656619, 2166046341, 35670384, 26550460, 890341337, 8270, 221920, 2178, 335048, 5818489⟩,
    ⟨25, 1, [5, 2, 2], 10, 16, 367, 178163431, 474069340, 45894696, 56155960, 136024611, 17610, 34210, 2645, 422304, 14249⟩,
    ⟨25, 1, [5, 2, 2], 10, 24, 350, 178163436, 2347973676, 44358829, 55718323, 952481399, 17810, 239020, 2614, 407688, 5932614⟩,
    ⟨26, 1, [5, 3, 2], 10, 16, 367, 372377914, 767942025, 49695619, 119021273, 232701032, 40460, 59710, 2843, 495304, 104080⟩,
    ⟨26, 1, [5, 3, 2], 10, 24, 350, 372376571, 17428601872, 48110400, 118974964, 7480930042, 41450, 1861860, 2766, 479008, 52722921⟩,
    ⟨24, 2, [5, 3], 10, 16, 181, 153360182, 400058455, 27575685, 49016156, 122110759, 15170, 30520, 1910, 230712, 156433⟩,
    ⟨24, 2, [5, 3], 10, 24, 173, 153359044, 3744903292, 26854987, 50041679, 1575545445, 15420, 392420, 1873, 222832, 10720382⟩,
    ⟨25, 2, [5, 3, 2], 9, 16, 183, 322101582, 539223092, 29445357, 108812780, 164460010, 34650, 40790, 1803, 272616, 58851⟩,
    ⟨25, 2, [5, 3, 2], 9, 24, 175, 322102392, 1193276564, 28844328, 105220442, 450049103, 33210, 112270, 1777, 267656, 2124557⟩,
    ⟨26, 2, [5, 3, 2], 10, 16, 181, 647015625, 868690609, 35385645, 220329621, 270394879, 72810, 70600, 2271, 320944, 52458⟩,
    ⟨26, 2, [5, 3, 2], 10, 24, 173, 647015052, 3386047461, 34219771, 217590962, 1367213636, 73020, 342630, 2218, 307736, 8002990⟩,
    ⟨24, 3, [6, 3], 9, 16, 121, 273503377, 786392751, 25296281, 90877801, 226233126, 30040, 56590, 1804, 187288, 54432⟩,
    ⟨24, 3, [6, 3], 9, 24, 116, 273503478, 7758859875, 24844914, 92403003, 3251463457, 29970, 812090, 1784, 183288, 22075327⟩,
    ⟨25, 3, [6, 3], 10, 16, 120, 549146812, 951141199, 32858469, 187727098, 279902709, 61840, 70930, 2569, 216024, 47680⟩,
    ⟨25, 3, [6, 3], 10, 24, 115, 549147601, 4359085515, 32444195, 188186786, 1765904918, 61880, 440640, 2533, 212320, 10810892⟩,
    ⟨26, 3, [5, 3, 3], 9, 16, 121, 1174340156, 1091900560, 28387364, 408096679, 360582299, 132990, 94110, 1897, 249664, 28234⟩,
    ⟨26, 3, [5, 3, 3], 9, 24, 116, 1174340950, 4493427035, 27669185, 406470289, 1841804131, 133300, 462560, 1866, 241256, 10771178⟩,
    ⟨24, 4, [6, 3], 9, 16, 91, 528358224, 874449455, 27309383, 180718788, 261812360, 59100, 66250, 2205, 158112, 67888⟩,
    ⟨24, 4, [6, 3], 9, 24, 86, 528357755, 8693779680, 26798530, 180693218, 3664401338, 59330, 914260, 2176, 153512, 24763413⟩,
    ⟨25, 4, [6, 3], 10, 16, 90, 1061343838, 1111828046, 41088704, 369263565, 350874824, 121270, 88260, 3650, 186840, 25785⟩,
    ⟨25, 4, [5, 3, 2], 9, 24, 86, 1132095682, 19219613890, 28228835, 388779852, 8269213650, 128330, 2067660, 2221, 182512, 57944904⟩,
    ⟨26, 4, [6, 3, 3], 8, 16, 91, 2254752333, 1660747648, 26485232, 785231796, 546544388, 252070, 143970, 1811, 213480, 70947⟩,
    ⟨26, 4, [5, 3, 3], 9, 24, 86, 2396251504, 6352593978, 29295068, 822131206, 2632134789, 265480, 661430, 2271, 201200, 15170969⟩ ]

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
def openIns (n r grind : Nat) : Nat :=
  (148985 * dataWords n + 49908 * codeWords n r + 544594220 * Nat.sqrt (dataWords n) + 318126 * grind) / 1000
def openCycles (n r grind : Nat) : Nat :=
  (44680 * dataWords n + 19991 * codeWords n r + 144496964 * Nat.sqrt (dataWords n) + 138256 * grind) / 1000

/-- `pred` is within `pct` percent of `meas`. -/
def within (pct pred meas : Nat) : Bool :=
  100 * pred ≤ (100 + pct) * meas && (100 - pct) * meas ≤ 100 * pred

def fitted (s : Sample) : Bool := 24 ≤ s.n

#guard run20261217.length = 52 && runHead.length = 52
#guard ((run20261217 ++ runHead).filter fitted).all fun s => within 8 (commitIns s.n s.r) s.commitIns
#guard (run20261217.filter fitted).all fun s => within 10 (commitCycles s.n s.r) s.commitCycles
#guard (runHead.filter fitted).all fun s => within 12 (commitCycles s.n s.r) s.commitCycles
#guard (runHead.filter fitted).all fun s => within 45 (openIns s.n s.r (tries s.pow s.nonce)) s.openIns
#guard (runHead.filter fitted).all fun s => within 41 (openCycles s.n s.r (tries s.pow s.nonce)) s.openCycles

-- Each sample's row is the sizer's row for its shape, and its proof's bytes are within 2% of the
-- row's expected bytes. Both runs exercise the same plans. Deduplicate only
-- identical inputs to this check, including the observed query and byte counts.
#guard
  let samples := (run20261217 ++ runHead).map fun s => (s.n, s.r, s.folds, s.final, s.pow, s.q, s.bytes)
  samples.eraseDups.all fun (n, r, folds, final, pow, q, bytes) =>
    match sizeRow n .classical128 r folds final pow with
    | none => false
    | some row =>
      row.queries == q &&
        let e := ((⟨row, .merged, .full⟩ : Opening).expectedBytes 1).total
        (e - bytes.toFloat).abs ≤ 0.02 * bytes.toFloat

/-! ## Prover time in picoseconds

One core at 4.0 GHz is 250 ps a cycle. A one-shot prover's wall time is its user cycles times the
kernel share measured here: 1.35 for the commitment and 1.05 for the opening (page faults on
buffers touched for the first time; a prover that reuses its buffers pays the user cycles). The
grinding's expected tries are `2^pow`. -/

def commitPsOf (d r : Nat) : Nat := commitCyclesOf d r * 250 * 135 / 100
def commitPs (n r : Nat) : Nat := commitPsOf (dataWords n) r
def openPs (n r pow : Nat) : Nat := openCycles n r (if pow = 0 then 0 else 2 ^ pow) * 250 * 105 / 100
def grindPs (pow : Nat) : Nat := if pow = 0 then 0 else 2 ^ pow * 138093 * 250 / 1000

#guard grindPs 24 / 10 ^ 9 = 579

/-! ## Claims

`opening_timing.rs` with `CALIB_CLAIMS = 1, 4, 16` at the `runHead` tree and core, rate `1/8`, no
grinding: every claim beyond the first adds the same time, about 12.3 ms plus 19.2 ns a data word
(2^20 bits: 12.53 ms a claim against a one-claim opening of 12.91 ms; 2^24: 16.25 ms; 2^28:
92.64 ms; in instructions 571, 748 and 4,172 million). A circuit whose links or batch add claims
pays this per claim: at small tables a claim costs as much as the opening. -/

def extraClaimPs (n : Nat) : Nat := 12270000000 + 19200 * dataWords n

/-- Measured time per claim beyond the first, `(bits, picoseconds)`. -/
def claimRun : List (Nat × Nat) := [(20, 12530000000), (24, 16250000000), (28, 92640000000)]

#guard claimRun.all fun (n, ps) => within 7 (extraClaimPs n) ps

/-! ## The GPU

`gpuprover`'s measurements (hbox, RX 6750 XT, `dsig-vulkan`, kernel time from GPU timestamps, box
load 10-41; every proof byte identical to the CPU's; logs `~/.dww-xbus/gpuprover/logs/`):

* commitment (additive FFT and Merkle tree), Classical128 rate `1/16`: 6 ms plus 0.25 ns a data bit
  (2^24 bits 11 ms, 2^27 39, 2^29 135, 2^30 272); a Qrom128 row at rate `1/8` and 2^27 bits took the
  same 39 ms, so the rate's share is not resolved by these points and the line is per data bit;
  host upload of the bit table adds about 10 ms per 2^27 bits;
* opening after the `gpu-open` kernels (each stage encodes the folded polynomial, the first stage
  from columns in VRAM, no weight tables): 2^27 37 ms, 2^28 46, 2^30 94; fitted 28.9 ms plus
  0.061 ns a data bit.

Against hbox's CPU at 16 threads the commitment is 2.4-7.7 times faster and the opening 2.5-6
times. These are one card's prices under load, not the bench core's: they price a GPU prover,
not a transfer of the one-core fit. Grinding runs on the GPU too; its try price was not measured,
so `grindPs` over CPU threads stays the grinding price. -/

def gpuCommitPs (n : Nat) : Nat := 6000000000 + 250 * 2 ^ n
def gpuOpenPs (n : Nat) : Nat := 28900000000 + 61 * 2 ^ n

/-- Measured GPU points `(bits, commit ps, open ps)`; an opening of `0` was not measured. -/
def gpuRun : List (Nat × Nat × Nat) :=
  [(24, 11000000000, 0), (27, 39000000000, 37000000000), (28, 0, 46000000000),
   (29, 135000000000, 0), (30, 272000000000, 94000000000)]

#guard gpuRun.all fun (n, c, o) =>
  (c == 0 || within 10 (gpuCommitPs n) c) && (o == 0 || within 5 (gpuOpenPs n) o)

end Dsig.Cost.Timing
