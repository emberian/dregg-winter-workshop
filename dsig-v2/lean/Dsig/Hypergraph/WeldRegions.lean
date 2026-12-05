import Dsig.Hypergraph.WeldRegion

/-! # `Dsig.Hypergraph.WeldRegions`: the weld's test regions (generated)

Written by `crates/dsig-hypergraph/tests/weld_regions.rs` with `DSIG_WRITE_WELD_REGIONS=1`
from the Rust regions, by `region_lean_term`; do not edit. `WeldEmit.lean` lowers them. -/
namespace Dsig.Hypergraph.Weld

open Dsig.Piop
open Dsig.Hypergraph

/-- `bitwise` -/
def weldRegion0 : Region :=
  (Region.mk [.word] [(.const 0), (.word (.bin .or) (.inp 0) (.out 0 0)), (.const 0), (.word (.bin .xor) (.out 1 0) (.out 2 0)), (.const 6), (.word (.bin .and) (.out 3 0) (.out 4 0)), (.const 255), (.word (.bin .xor) (.inp 0) (.out 6 0)), (.word (.bin .or) (.out 5 0) (.out 7 0))] [(.out 8 0)])

/-- `affine` -/
def weldRegion1 : Region :=
  (Region.mk [.word] [(.const 3), (.word (.bin .mul) (.inp 0) (.out 0 0)), (.const 1), (.word (.bin .add) (.out 1 0) (.out 2 0))] [(.out 3 0)])

/-- `xor_const` -/
def weldRegion2 : Region :=
  (Region.mk [.word] [(.const 21), (.word (.bin .xor) (.inp 0) (.out 0 0))] [(.out 1 0)])

/-- `loop` -/
def weldRegion3 : Region :=
  (Region.mk [.word] [(.const 0), (.theta 3 [(.inp 0), (.out 0 0)] (Region.mk [.word, .word] [(.word (.bin .add) (.inp 0) (.inp 1)), (.const 1), (.word (.bin .add) (.inp 1) (.out 1 0))] [(.out 0 0), (.out 2 0)]))] [(.out 1 0)])

/-- `gated_sub` -/
def weldRegion4 : Region :=
  (Region.mk [.word, .word] [(.const 0), (.word (.cmp .lower) (.inp 0) (.inp 1)), (.gamma (.out 1 0) [(.inp 0), (.inp 1), (.out 0 0)] (Region.mk [.word, .word, .word] [(.word (.bin .sub) (.inp 1) (.inp 0))] [(.inp 0), (.inp 1), (.out 0 0)]) (Region.mk [.word, .word, .word] [(.word (.bin .sub) (.inp 0) (.inp 1))] [(.inp 0), (.inp 1), (.out 0 0)]))] [(.out 2 2)])

/-- `cmp_shift` -/
def weldRegion5 : Region :=
  (Region.mk [.word, .word] [(.shift .asr (.inp 0) 3), (.shift .lsl (.inp 0) 2), (.word (.bin .add) (.out 0 0) (.out 1 0)), (.shift .lsr (.inp 0) 1), (.word (.bin .add) (.out 2 0) (.out 3 0)), (.word (.cmp .notEqual) (.inp 0) (.inp 1)), (.word (.bin .add) (.out 4 0) (.out 5 0)), (.word (.cmp .equal) (.inp 0) (.inp 1)), (.word (.bin .add) (.out 6 0) (.out 7 0)), (.word (.cmp .notLess) (.inp 0) (.inp 1)), (.word (.bin .add) (.out 8 0) (.out 9 0)), (.word (.cmp .less) (.inp 0) (.inp 1)), (.word (.bin .add) (.out 10 0) (.out 11 0))] [(.out 12 0)])

/-- `masks` -/
def weldRegion6 : Region :=
  (Region.mk [.word, .word] [(.const 255), (.word (.bin .and) (.inp 0) (.out 0 0)), (.const 15), (.word (.bin .and) (.out 2 0) (.inp 1)), (.gamma (.inp 0) [(.inp 0), (.inp 1), (.out 1 0), (.out 3 0)] (Region.mk [.word, .word, .word, .word] [(.const 1), (.word (.bin .add) (.inp 2) (.out 0 0))] [(.inp 0), (.inp 1), (.out 1 0), (.inp 3)]) (Region.mk [.word, .word, .word, .word] [] [(.inp 0), (.inp 1), (.inp 2), (.inp 3)])), (.word (.bin .add) (.out 4 2) (.out 4 3))] [(.out 5 0)])

/-- `sub16` -/
def weldRegion7 : Region :=
  (Region.mk [.word, .word] [(.word (.bin .sub) (.inp 0) (.inp 1))] [(.out 0 0)])

/-- `lt59` -/
def weldRegion8 : Region :=
  (Region.mk [.word, .word] [(.word (.cmp .lower) (.inp 0) (.inp 1))] [(.out 0 0)])

/-- `sub59` -/
def weldRegion9 : Region :=
  (Region.mk [.word, .word] [(.word (.bin .sub) (.inp 0) (.inp 1))] [(.out 0 0)])

/-- `preprocess_packet` -/
def weldRegion10 : Region :=
  (Region.mk [.word, .word, .word, .word, .word, .word, .word, .word, .word, .word, .word, .word, .word, .word, .word, .word, .word] [(.shift .lsl (.inp 0) 8), (.word (.bin .or) (.out 0 0) (.inp 1)), (.shift .lsl (.inp 6) 8), (.word (.bin .or) (.out 2 0) (.inp 7)), (.const 0), (.theta 4 [(.inp 0), (.inp 1), (.inp 2), (.inp 3), (.inp 4), (.inp 5), (.inp 6), (.inp 7), (.inp 8), (.inp 9), (.inp 10), (.inp 11), (.inp 12), (.inp 13), (.inp 14), (.inp 15), (.inp 16), (.out 1 0), (.inp 2), (.inp 3), (.inp 4), (.inp 5), (.out 3 0), (.inp 16), (.out 4 0)] (Region.mk [.word, .word, .word, .word, .word, .word, .word, .word, .word, .word, .word, .word, .word, .word, .word, .word, .word, .word, .word, .word, .word, .word, .word, .word, .word] [(.const 33), (.word (.bin .mul) (.inp 23) (.out 0 0)), (.shift .lsr (.inp 23) 5), (.word (.bin .add) (.out 1 0) (.out 2 0)), (.word (.bin .add) (.out 3 0) (.inp 8)), (.const 65535), (.word (.bin .and) (.out 4 0) (.out 5 0)), (.const 1), (.word (.bin .add) (.inp 24) (.out 7 0))] [(.inp 0), (.inp 1), (.inp 2), (.inp 3), (.inp 4), (.inp 5), (.inp 6), (.inp 7), (.inp 8), (.inp 9), (.inp 10), (.inp 11), (.inp 12), (.inp 13), (.inp 14), (.inp 15), (.inp 16), (.inp 17), (.inp 18), (.inp 19), (.inp 20), (.inp 21), (.inp 22), (.out 6 0), (.out 8 0)])), (.shift .lsl (.out 5 8) 8), (.word (.bin .or) (.out 6 0) (.out 5 9)), (.word (.bin .xor) (.out 5 23) (.out 7 0)), (.shift .lsl (.out 5 10) 8), (.word (.bin .or) (.out 9 0) (.out 5 11)), (.word (.bin .xor) (.out 8 0) (.out 10 0)), (.const 51966), (.word (.cmp .equal) (.out 5 17) (.out 12 0)), (.const 1), (.word (.cmp .equal) (.out 5 18) (.out 14 0)), (.word (.bin .and) (.out 13 0) (.out 15 0)), (.const 8), (.word (.cmp .notLower) (.out 17 0) (.out 5 20)), (.word (.bin .and) (.out 16 0) (.out 18 0)), (.const 128), (.word (.bin .and) (.out 5 19) (.out 20 0)), (.const 0), (.word (.cmp .equal) (.out 21 0) (.out 22 0)), (.word (.bin .and) (.out 19 0) (.out 23 0)), (.word (.cmp .equal) (.out 5 22) (.out 11 0)), (.word (.bin .and) (.out 24 0) (.out 25 0)), (.shift .lsr (.out 5 12) 4), (.word (.bin .add) (.out 5 10) (.out 27 0)), (.word (.bin .xor) (.out 5 11) (.out 5 13))] [(.out 26 0), (.out 5 21), (.out 5 8), (.out 5 9), (.out 28 0), (.out 29 0), (.out 11 0)])

/-- `post_guardrail` -/
def weldRegion11 : Region :=
  (Region.mk [.word, .word, .word, .word, .word] [(.const 4), (.const 0), (.gamma (.inp 0) [(.inp 0), (.inp 1), (.inp 2), (.inp 3), (.inp 4), (.out 0 0), (.out 1 0)] (Region.mk [.word, .word, .word, .word, .word, .word, .word] [(.const 3), (.const 1048576), (.word (.cmp .lower) (.inp 2) (.out 1 0)), (.const 4096), (.word (.cmp .lower) (.inp 1) (.out 3 0)), (.word (.bin .and) (.out 2 0) (.out 4 0)), (.gamma (.out 5 0) [(.inp 0), (.inp 1), (.inp 2), (.inp 3), (.inp 4), (.out 0 0), (.inp 6)] (Region.mk [.word, .word, .word, .word, .word, .word, .word] [(.word (.bin .mul) (.inp 1) (.inp 4)), (.word (.cmp .notLower) (.inp 3) (.out 0 0)), (.gamma (.out 1 0) [(.inp 0), (.inp 1), (.inp 2), (.inp 3), (.inp 4), (.inp 5), (.inp 6), (.out 0 0)] (Region.mk [.word, .word, .word, .word, .word, .word, .word, .word] [(.const 1)] [(.inp 0), (.inp 1), (.inp 2), (.inp 3), (.inp 4), (.out 0 0), (.inp 7), (.inp 7)]) (Region.mk [.word, .word, .word, .word, .word, .word, .word, .word] [(.const 2)] [(.inp 0), (.inp 1), (.inp 2), (.inp 3), (.inp 4), (.out 0 0), (.inp 6), (.inp 7)]))] [(.out 2 0), (.out 2 1), (.out 2 2), (.out 2 3), (.out 2 4), (.out 2 5), (.out 2 6)]) (Region.mk [.word, .word, .word, .word, .word, .word, .word] [] [(.inp 0), (.inp 1), (.inp 2), (.inp 3), (.inp 4), (.inp 5), (.inp 6)]))] [(.out 6 0), (.out 6 1), (.out 6 2), (.out 6 3), (.out 6 4), (.out 6 5), (.out 6 6)]) (Region.mk [.word, .word, .word, .word, .word, .word, .word] [] [(.inp 0), (.inp 1), (.inp 2), (.inp 3), (.inp 4), (.inp 5), (.inp 6)])), (.word (.bin .sub) (.out 2 3) (.out 2 6))] [(.out 2 5), (.out 2 6), (.out 3 0)])

/-- `(name, region, input widths)`. -/
def weldPanRegions (_u : Unit := ()) : List (String × Region × List Nat) := [
  ("bitwise", weldRegion0, [8]),
  ("affine", weldRegion1, [16]),
  ("xor_const", weldRegion2, [16]),
  ("loop", weldRegion3, [16]),
  ("gated_sub", weldRegion4, [16, 16]),
  ("cmp_shift", weldRegion5, [12, 12]),
  ("masks", weldRegion6, [12, 12]),
  ("sub16", weldRegion7, [16, 16]),
  ("lt59", weldRegion8, [59, 59]),
  ("sub59", weldRegion9, [59, 59]),
  ("preprocess_packet", weldRegion10, [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]),
  ("post_guardrail", weldRegion11, [16, 16, 16, 16, 16])]

end Dsig.Hypergraph.Weld
