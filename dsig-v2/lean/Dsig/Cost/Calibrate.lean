import Dsig.Cost.Plan

/-!
# Rows the prover is measured at

The model's prover-time prices are calibrated, and its predictions tested, by building the opening
at rows it emits and timing it. `calibrationRows` are the fewest-bytes Classical128 schedules
(`Dsig.Cost.PlanTable.bestScheduleWith` with the exact objective, no grinding) at `2^20`, `2^24` and `2^26` bits and every rate from
`1/2` to `1/64`; each is the sizer's row for its shape (`#guard`). The lines pinned at the end
are read by `crates/dsig-binfield/tests/opening_timing.rs` (`#[ignore]`, run on one isolated
persvati core under `bench-mode exec`), which commits a random table, opens one claim and verifies
it at each row and prints commit, open and verify times and the proof's bytes. The run, with
instruction and cycle counts per phase and the fitted prices, is `Dsig.Cost.Timing`.
-/

namespace Dsig.Cost.Calibrate

open Dsig.Cost Dsig.ConcreteSecurity.BinPcsPlan

def calibrationRows : List Row :=
  [ ⟨20, .classical128, 1, [4], 10, 0, 751617, 1279, 13613, 400⟩,
    ⟨24, .classical128, 1, [5, 2], 11, 0, 748801, 594, 8749, 396⟩,
    ⟨26, .classical128, 1, [5, 3, 2], 10, 0, 751617, 1279, 13613, 400⟩,
    ⟨20, .classical128, 2, [5], 9, 0, 538113, 283, 3911, 200⟩,
    ⟨24, .classical128, 2, [5, 3], 10, 0, 533761, 4135, 80216, 198⟩,
    ⟨26, .classical128, 2, [5, 3, 2], 10, 0, 533761, 4135, 80216, 198⟩,
    ⟨20, .classical128, 3, [5], 9, 0, 381697, 876, 19458, 132⟩,
    ⟨24, .classical128, 3, [5, 3], 10, 0, 378369, 315402, 9771902, 131⟩,
    ⟨26, .classical128, 3, [5, 3, 3], 9, 0, 381697, 876, 19458, 132⟩,
    ⟨20, .classical128, 4, [5], 9, 0, 270465, 3440, 116081, 99⟩,
    ⟨24, .classical128, 4, [6, 3], 9, 0, 270465, 3440, 116081, 99⟩,
    ⟨26, .classical128, 4, [5, 3, 3], 9, 0, 270465, 3440, 116081, 99⟩,
    ⟨20, .classical128, 5, [5], 9, 0, 191553, 3107, 155001, 79⟩,
    ⟨24, .classical128, 5, [6, 3], 9, 0, 191553, 3107, 155001, 79⟩,
    ⟨26, .classical128, 5, [6, 3, 3], 8, 0, 194177, 1990, 71671, 79⟩,
    ⟨20, .classical128, 6, [5], 9, 0, 135585, 6445, 467756, 66⟩,
    ⟨24, .classical128, 6, [6, 3], 9, 0, 135585, 6445, 467756, 66⟩,
    ⟨26, .classical128, 6, [6, 3, 3], 8, 0, 137537, 1233, 64400, 66⟩ ]

#guard calibrationRows.all fun r =>
  sizeRow r.bitVars r.target r.logInvRate r.folds r.finalVars r.powBits == some r

/--
info: binpcs n=20 target=c rate=1 folds=4 final=10 pow=0 theta=751617 m=1279 D=13613 q=400 k=19
binpcs n=24 target=c rate=1 folds=5,2 final=11 pow=0 theta=748801 m=594 D=8749 q=396 k=24
binpcs n=26 target=c rate=1 folds=5,3,2 final=10 pow=0 theta=751617 m=1279 D=13613 q=400 k=27
binpcs n=20 target=c rate=2 folds=5 final=9 pow=0 theta=538113 m=283 D=3911 q=200 k=19
binpcs n=24 target=c rate=2 folds=5,3 final=10 pow=0 theta=533761 m=4135 D=80216 q=198 k=24
binpcs n=26 target=c rate=2 folds=5,3,2 final=10 pow=0 theta=533761 m=4135 D=80216 q=198 k=27
binpcs n=20 target=c rate=3 folds=5 final=9 pow=0 theta=381697 m=876 D=19458 q=132 k=19
binpcs n=24 target=c rate=3 folds=5,3 final=10 pow=0 theta=378369 m=315402 D=9771902 q=131 k=24
binpcs n=26 target=c rate=3 folds=5,3,3 final=9 pow=0 theta=381697 m=876 D=19458 q=132 k=27
binpcs n=20 target=c rate=4 folds=5 final=9 pow=0 theta=270465 m=3440 D=116081 q=99 k=19
binpcs n=24 target=c rate=4 folds=6,3 final=9 pow=0 theta=270465 m=3440 D=116081 q=99 k=24
binpcs n=26 target=c rate=4 folds=5,3,3 final=9 pow=0 theta=270465 m=3440 D=116081 q=99 k=27
binpcs n=20 target=c rate=5 folds=5 final=9 pow=0 theta=191553 m=3107 D=155001 q=79 k=19
binpcs n=24 target=c rate=5 folds=6,3 final=9 pow=0 theta=191553 m=3107 D=155001 q=79 k=24
binpcs n=26 target=c rate=5 folds=6,3,3 final=8 pow=0 theta=194177 m=1990 D=71671 q=79 k=27
binpcs n=20 target=c rate=6 folds=5 final=9 pow=0 theta=135585 m=6445 D=467756 q=66 k=19
binpcs n=24 target=c rate=6 folds=6,3 final=9 pow=0 theta=135585 m=6445 D=467756 q=66 k=24
binpcs n=26 target=c rate=6 folds=6,3,3 final=8 pow=0 theta=137537 m=1233 D=64400 q=66 k=27
-/
#guard_msgs in
#eval IO.println ("\n".intercalate (calibrationRows.map Row.line))

end Dsig.Cost.Calibrate
