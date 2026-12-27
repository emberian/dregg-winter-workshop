-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfSparseSound.Evaluate

/-!
# `PanZk.Zkvm.SbpfSparseSound.TokenRun`: the token program moves 42 of 1,000

`tokenSlots` are the slots of `spl_token.so` (sBPF v0, 12826 slots, SHA-256
8190d3f7ceb6cb7a7a8d8924bff89f9f611e15ce1f806f2b6237f3311a98f697)
that one `TransferChecked` fetches, as the loader leaves them. The accounts are the source with 1,000, the mint with 6
decimals, the destination with 0 and the owner, who signs. The dictionary has the 38 words the run touches.
`tokenRun_proves` holds of every program of that length with those slots: 105 units, exit code 0, and the two balances
are 958 and 42.
-/

namespace PanZk.Zkvm.SbpfSparseSound.TokenRun

open PanZk.Zkvm.SbpfWordSem PanZk.Zkvm.SbpfChipletSound

set_option autoImplicit false

def tokenSlots : List (Nat × Word) :=
  [ (225, 0x1271#64), (226, 0x3006d0215#64), (227, 0x400740255#64), (228, 0x581279#64),
    (229, 0xa500720255#64), (230, 0x29101271#64), (231, 0xff00700255#64), (232, 0x29601279#64),
    (233, 0x52006e0255#64), (234, 0x51c81271#64), (235, 0xff006c0255#64), (236, 0x52181279#64),
    (237, 0xa5006a0255#64), (238, 0x7ad01271#64), (239, 0xff00680255#64), (240, 0x7b201479#64),
    (241, 0x42bf#64), (242, 0x700000207#64), (243, 0xfffffff800000257#64), (244, 0x15bf#64),
    (245, 0x250f#64), (246, 0x52bf#64), (247, 0xa33000000207#64), (248, 0x2279#64),
    (249, 0xa005e02a5#64), (250, 0x52bf#64), (251, 0xa33800000207#64), (252, 0x2271#64),
    (253, 0xc005a0255#64), (254, 0x3000006b7#64), (255, 0x7b7#64), (256, 0xcc1271#64),
    (257, 0x212d40225#64), (258, 0x145c0215#64), (259, 0x528c1371#64), (260, 0x212d10325#64),
    (261, 0x14590315#64), (262, 0x6b7#64), (263, 0x11000007b7#64), (264, 0x212cd0215#64),
    (265, 0x212cc0315#64), (266, 0x52bf#64), (267, 0xa33900000207#64), (268, 0x2279#64),
    (269, 0x1000007b7#64), (270, 0xa01379#64), (271, 0x12c623ad#64), (272, 0x3000007b7#64),
    (273, 0x601079#64), (274, 0x52201679#64), (275, 0x1607605d#64), (276, 0x681879#64),
    (277, 0x52281679#64), (278, 0x1604685d#64), (279, 0xf7e03a7b#64), (280, 0x701679#64),
    (281, 0x52301979#64), (282, 0x1600965d#64), (283, 0x781979#64), (284, 0x52381379#64),
    (285, 0x15fd395d#64), (286, 0x29181379#64), (287, 0x15fb035d#64), (288, 0x29201379#64),
    (289, 0x15f9835d#64), (290, 0x29281379#64), (291, 0x15f7635d#64), (292, 0x29301379#64),
    (293, 0x6b7#64), (294, 0x12af935d#64), (295, 0x29951071#64), (296, 0x114340055#64),
    (297, 0xa34100000507#64), (298, 0x5371#64), (299, 0x29941571#64), (300, 0x17fe535d#64),
    (301, 0x7ad81579#64), (302, 0xa81371#64), (303, 0x113240355#64), (304, 0xac1379#64),
    (3798, 0x95#64), (3799, 0x7006e0515#64), (5204, 0x4000007b7#64), (5205, 0x801379#64),
    (5206, 0xff7f535d#64), (5207, 0x7ae01379#64), (5208, 0x881579#64), (5209, 0xff7c355d#64),
    (5210, 0x7ae81379#64), (5211, 0x901579#64), (5212, 0xff79355d#64), (5213, 0x7af01379#64),
    (5214, 0x981579#64), (5215, 0xff76355d#64), (5216, 0x16300e20455#64), (5217, 0x7af81479#64),
    (5443, 0x7ad11371#64), (5444, 0x2ca0315#64), (5445, 0x1b20215#64), (5446, 0xf7e0a379#64),
    (5447, 0x231f#64), (5448, 0xa0317b#64), (5449, 0x52601379#64), (5450, 0x230f#64),
    (5451, 0x5260317b#64), (5452, 0xb7#64), (5453, 0xcd1371#64), (5454, 0x1f9870355#64),
    (5455, 0x501379#64) ]

def tokenLen : Nat := 12826
def tokenRoLen : Nat := 105744

/-- The registers the runtime starts a program with: `r1` at the input, `r10` at the top of the first frame. -/
def startRegs : Nat → Word
  | 1 => 0x400000000#64
  | 10 => 0x200001000#64
  | _ => 0#64

/-- The transfer, for a program `code` with the read-only image `ro`. -/
def tokenRun (code : List Word) (ro : ByteList) : Stmt where
  ver := .v0
  code
  entry := 225#64
  ro
  textVaddr := 0x100000120#64
  roVaddr := 0x100000000#64
  gaps := true
  regs := startRegs
  stackLen := 131072#64
  heapLen := 32768#64
  inputLen := 41826#64
  height := 1#64
  dict :=
    [ { addr := 0x2000007e0#64, before := 0x0#64, after := 0x3e8#64 },
      { addr := 0x400000000#64, before := 0x4#64, after := 0x4#64 },
      { addr := 0x400000058#64, before := 0xa5#64, after := 0xa5#64 },
      { addr := 0x400000060#64, before := 0x7#64, after := 0x7#64 },
      { addr := 0x400000068#64, before := 0x0#64, after := 0x0#64 },
      { addr := 0x400000070#64, before := 0x0#64, after := 0x0#64 },
      { addr := 0x400000078#64, before := 0x0#64, after := 0x0#64 },
      { addr := 0x400000080#64, before := 0x1#64, after := 0x1#64 },
      { addr := 0x400000088#64, before := 0x0#64, after := 0x0#64 },
      { addr := 0x400000090#64, before := 0x0#64, after := 0x0#64 },
      { addr := 0x400000098#64, before := 0x0#64, after := 0x0#64 },
      { addr := 0x4000000a0#64, before := 0x3e8#64, after := 0x3be#64 },
      { addr := 0x4000000a8#64, before := 0x0#64, after := 0x0#64 },
      { addr := 0x4000000c8#64, before := 0x100000000#64, after := 0x100000000#64 },
      { addr := 0x400002910#64, before := 0xff#64, after := 0xff#64 },
      { addr := 0x400002918#64, before := 0x7#64, after := 0x7#64 },
      { addr := 0x400002920#64, before := 0x0#64, after := 0x0#64 },
      { addr := 0x400002928#64, before := 0x0#64, after := 0x0#64 },
      { addr := 0x400002930#64, before := 0x0#64, after := 0x0#64 },
      { addr := 0x400002960#64, before := 0x52#64, after := 0x52#64 },
      { addr := 0x400002990#64, before := 0x10600000000#64, after := 0x10600000000#64 },
      { addr := 0x4000051c8#64, before := 0x100ff#64, after := 0x100ff#64 },
      { addr := 0x400005218#64, before := 0xa5#64, after := 0xa5#64 },
      { addr := 0x400005220#64, before := 0x7#64, after := 0x7#64 },
      { addr := 0x400005228#64, before := 0x0#64, after := 0x0#64 },
      { addr := 0x400005230#64, before := 0x0#64, after := 0x0#64 },
      { addr := 0x400005238#64, before := 0x0#64, after := 0x0#64 },
      { addr := 0x400005260#64, before := 0x0#64, after := 0x2a#64 },
      { addr := 0x400005288#64, before := 0x100000000#64, after := 0x100000000#64 },
      { addr := 0x400007ad0#64, before := 0x101ff#64, after := 0x101ff#64 },
      { addr := 0x400007ad8#64, before := 0x1#64, after := 0x1#64 },
      { addr := 0x400007ae0#64, before := 0x0#64, after := 0x0#64 },
      { addr := 0x400007ae8#64, before := 0x0#64, after := 0x0#64 },
      { addr := 0x400007af0#64, before := 0x0#64, after := 0x0#64 },
      { addr := 0x400007b20#64, before := 0x0#64, after := 0x0#64 },
      { addr := 0x40000a330#64, before := 0xa#64, after := 0xa#64 },
      { addr := 0x40000a338#64, before := 0x2a0c#64, after := 0x2a0c#64 },
      { addr := 0x40000a340#64, before := 0x65d7e1f6dd060600#64, after := 0x65d7e1f6dd060600#64 } ]
  tape := []
  exitCode := 0#64
  cuUsed := 105#64
  bus := default

theorem tokenRun_checks : checksOf (tokenRun [] []) tokenLen tokenRoLen (slotOf tokenSlots) = true := by decide +kernel

/-- **The token program's `TransferChecked` of 42 out of 1,000**, on every memory with these words. -/
theorem tokenRun_proves {code : List Word} {ro : ByteList} (len : code.length = tokenLen) (roLen : ro.length = tokenRoLen)
    (has : ∀ s ∈ tokenSlots, code[s.1]? = some s.2) : (tokenRun code ro).Proves :=
  proves_of_slots (st := tokenRun [] []) rfl tokenRun_checks len roLen has

/-- The two balances' words, before and after. -/
theorem tokenRun_balances (code : List Word) (ro : ByteList) :
    (⟨0x4000000a0#64, 1000#64, 958#64⟩ : Touched) ∈ (tokenRun code ro).dict ∧
      (⟨0x400005260#64, 0#64, 42#64⟩ : Touched) ∈ (tokenRun code ro).dict := by
  constructor <;> simp [tokenRun]

/-- With 43 for the destination the same evaluation says no. -/
theorem tokenRun_not_43 : checksOf { tokenRun [] [] with dict := (tokenRun [] []).dict.map fun t =>
    if t.addr = 0x400005260#64 then { t with after := 43#64 } else t } tokenLen tokenRoLen (slotOf tokenSlots) = false := by
  decide +kernel

#assert_std_axioms tokenRun_proves

end PanZk.Zkvm.SbpfSparseSound.TokenRun
