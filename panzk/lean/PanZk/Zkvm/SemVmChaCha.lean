import PanZk.Zkvm.SemVmRefine
import PanZk.ZkTls.ChaChaPolyEmit
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Zkvm.SemVmChaCha` — the ChaCha20 block hosted as a block of a `sem_vm` region's rows

`dsig-v2/notes/structure.md` section 4.7. The Lean-emitted ChaCha20 encryption block
(`ChaChaPolyEmit.chacha20EncBlockProg`, 182 words, 168 AND rows, no products) becomes a hosted
circuit (`SOp.block`) once its words are put in input-first order (`chachaPerm`): inputs `0 .. 14`
(key `0..4`, counter and nonce `4, 5`, plaintext `6..14`), round sums `14 .. 174`, ciphertext
`174 .. 182`.

* `chachaBlock_sound`: a satisfying assignment holds at its eight output words the ciphertext
  `chachaOut`: the plaintext xor the RFC 8439 block of its key, counter and nonce
  (`chacha20EncBlock_sound` through the renaming).
* `chachaBlock_reply`: any `(query, reply)` of this circuit that `ReplyOk` allows (in particular
  every one logged by a satisfying lane of any region, `SemVmRefine.log_block_ok`) has that
  ciphertext as its reply.
* `chachaBlock_total`: every input has a satisfying assignment (a padding lane can always be
  filled).
* `chachaLane_block`: in a satisfying enabled lane of the region `chachaBlockSrc`, the log is one
  block query on the lane's first fourteen input words, answered by their ciphertext.
* Teeth: the RFC 8439 section 2.3.2 lane satisfies the hosted circuit; the same lane with one
  ciphertext bit flipped does not.

The book `chachaBook`: region `chacha_root` reads, for each of `arg1` blocks, eleven arena cells
at `arg0 + 11 k` (key, counter and nonce, plaintext, expected ciphertext) and calls region
`chacha_block` with them as `(arg0, arg1, carry..)`; `chacha_block` hosts the circuit and traps
when its output differs from the expected words. -/

namespace PanZk.Zkvm.SemVmChaCha

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.ZkTls.ChaChaPolyEmit

set_option autoImplicit false

/-! ## 1. The hosted circuit -/

/-- Word `p` of `chacha20EncBlockProg` in the hosted, input-first order. -/
def chachaPerm (p : Nat) : Nat :=
  if p < 6 then p else if p < 166 then p + 8 else if p < 174 then p - 160 else p

/-- The ChaCha20 encryption block with its inputs first. -/
def chachaBlockCircuit : WordCircuit where
  numWords := 182
  inputWords := 14
  outputOffset := 174
  outputWords := 8
  andRows := chacha20EncBlockProg.rows.map (WordAndRow.rename chachaPerm)
  mulRows := []

def chachaBlock : HostedCircuit := ⟨chachaBlockCircuit, rfl⟩

theorem chachaBlockCircuit_sat_iff (w : Nat → BitVec 64) :
    chachaBlockCircuit.Sat w ↔ chacha20EncBlockProg.Sat (w ∘ chachaPerm) := by
  constructor
  · intro h r hr
    exact (WordAndRow.sat_rename _ r w).mp (h.1 _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
  · intro h
    refine ⟨fun r hr => ?_, fun r hr => nomatch hr⟩
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact (WordAndRow.sat_rename _ r' w).mpr (h r' hr')

/-- The ciphertext word `i` of the hosted inputs `ins`: plaintext word `i` xor keystream word
`i` (RFC 8439 block of key `ins 0..4`, counter and nonce `ins 4, 5`). -/
def chachaOut (ins : Nat → BitVec 64) (i : Fin 8) : BitVec 64 :=
  ins (6 + i.val) ^^^ add32Pair (chacha20RoundsBV 10 (chachaInitBV ins) i) (chachaInitBV ins i)

theorem chachaInitBV_congr {f g : Nat → BitVec 64} (h : ∀ k < 6, f k = g k) :
    chachaInitBV f = chachaInitBV g := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => simp [chachaInitBV, chachaInitLin, h 0 (by decide)]
  | 3, _ => simp [chachaInitBV, chachaInitLin, h 1 (by decide)]
  | 4, _ => simp [chachaInitBV, chachaInitLin, h 2 (by decide)]
  | 5, _ => simp [chachaInitBV, chachaInitLin, h 3 (by decide)]
  | 6, _ => simp [chachaInitBV, chachaInitLin, h 4 (by decide)]
  | 7, _ => simp [chachaInitBV, chachaInitLin, h 5 (by decide)]

theorem chachaOut_congr {f g : Nat → BitVec 64} (h : ∀ k < 14, f k = g k) : chachaOut f = chachaOut g := by
  funext i
  unfold chachaOut
  rw [chachaInitBV_congr (fun k hk => h k (by omega)), h (6 + i.val) (by omega)]

private theorem perm_lt6 {p : Nat} (h : p < 6) : chachaPerm p = p := by
  simp [chachaPerm, h]

private theorem perm_out (i : Fin 8) : chachaPerm (174 + i.val) = 174 + i.val := by
  simp only [chachaPerm]
  repeat' split
  all_goals omega

private theorem perm_pt (i : Fin 8) : chachaPerm (166 + i.val) = 6 + i.val := by
  simp only [chachaPerm]
  repeat' split
  all_goals omega

/-- **Soundness of the hosted block.** A satisfying assignment holds the ciphertext of its inputs
at its output words. -/
theorem chachaBlock_sound (w : Nat → BitVec 64) (h : chachaBlockCircuit.Sat w) (i : Fin 8) :
    w (174 + i.val) = chachaOut w i := by
  have hs := chacha20EncBlock_sound (w ∘ chachaPerm) ((chachaBlockCircuit_sat_iff w).mp h) i
  have hinit : chachaInitBV (w ∘ chachaPerm) = chachaInitBV w :=
    chachaInitBV_congr fun k hk => by simp [perm_lt6 hk]
  simp only [Function.comp_apply, perm_out, perm_pt, hinit] at hs
  unfold chachaOut
  rw [← hs, BitVec.xor_comm (w (174 + i.val)), ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- The eight ciphertext words of the hosted inputs `ins`. -/
def chachaOuts (ins : Nat → BitVec 64) : List (BitVec 64) :=
  (List.range 8).map fun j => if h : j < 8 then chachaOut ins ⟨j, h⟩ else 0#64

/-- **A block reply is the ciphertext.** A reply `ReplyOk` allows to the hosted ChaCha20 block on
inputs `ins` is the ciphertext of `ins`. -/
theorem chachaBlock_reply (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (ins : List (BitVec 64)) (r : Reply) (h : ReplyOk heap sponge (.block chachaBlockCircuit ins, r)) :
    r = chachaOuts (fun k => ins.getD k 0#64) := by
  obtain ⟨v, hv, hin, rfl⟩ := h
  unfold chachaOuts
  apply List.map_congr_left
  intro j hj
  have hj8 : j < 8 := List.mem_range.mp hj
  simp only [hj8, ↓reduceDIte]
  exact (chachaBlock_sound v hv ⟨j, hj8⟩).trans (congrFun (chachaOut_congr hin) ⟨j, hj8⟩)

/-- The hosted order back to `chacha20EncBlockProg`'s. -/
def chachaPermInv (j : Nat) : Nat :=
  if j < 6 then j else if j < 14 then j + 160 else if j < 174 then j - 8 else j

theorem chachaPermInv_perm (p : Nat) : chachaPermInv (chachaPerm p) = p := by
  simp only [chachaPerm, chachaPermInv]
  repeat' split
  all_goals omega

/-- **The hosted block is total**: every assignment of its fourteen inputs extends to a
satisfying assignment. So a lane whose inputs are anything (a padding lane's zeros, or what a
disabled lane computes) has its block words. -/
theorem chachaBlock_total (ins : Nat → BitVec 64) : ∃ v, chachaBlockCircuit.Sat v ∧ ∀ j < 14, v j = ins j := by
  obtain ⟨w, hw, hin⟩ := chacha20EncBlockProg_total (fun p => ins (chachaPerm p))
  refine ⟨fun j => w (chachaPermInv j), (chachaBlockCircuit_sat_iff _).mpr ?_, fun j hj => ?_⟩
  · have : ((fun j => w (chachaPermInv j)) ∘ chachaPerm) = w := funext fun p => by simp [chachaPermInv_perm]
    rw [this]; exact hw
  · by_cases h6 : j < 6
    · have hi : chachaPermInv j = j := by simp [chachaPermInv, h6]
      have hp : chachaPerm j = j := by simp [chachaPerm, h6]
      simp only [hi]
      rw [hin j (Or.inl h6), hp]
    · have hi : chachaPermInv j = j + 160 := by simp [chachaPermInv, h6, hj]
      have hp : chachaPerm (j + 160) = j := by
        simp only [chachaPerm]
        repeat' split
        all_goals omega
      simp only [hi]
      rw [hin (j + 160) (Or.inr ⟨by omega, by omega⟩), hp]

/-! ## 2. The region and the book -/

/-- `chacha_block` (region 1, twenty carried inputs): `arg0, arg1` and carried inputs `0 .. 12`
are the block's inputs (key, counter and nonce, plaintext), carried inputs `12 .. 20` the expected
ciphertext. It hosts the block, traps when any output word differs from its expected word, and
returns the first ciphertext word. -/
def chachaBlockSrc : SemSrc := SP.regionC 1 "chacha_block" 1 20 do
  let ins := (List.range 14)
  let outs ← SP.block chachaBlock ins
  let mut acc ← SP.xor (outs.getD 0 0) 14
  for j in [1:8] do
    let d ← SP.xor (outs.getD j 0) (14 + j)
    acc ← SP.or acc d
  let bad ← SP.neZero acc
  SP.trapIf bad
  return outs.getD 0 0

/-- `chacha_root` (region 0): while `arg1 ≠ 0`, read the eleven cells at `arg0 .. arg0 + 11`,
call `chacha_block` on their words, and call itself on `(arg0 + 11, arg1 - 1)`; returns the xor of
the replies. -/
def chachaRootSrc : SemSrc := SP.region 0 "chacha_root" 1 do
  let p ← SP.arg0
  let n ← SP.arg1
  let go ← SP.neZero n
  let mut ws : Array Nat := #[]
  for k in [0:11] do
    let a ← if k = 0 then pure p else SP.addK p (BitVec.ofNat 64 k)
    let (x, y) ← SP.consRead go a
    ws := (ws.push x).push y
  let bid ← SP.const 1#64
  let r ← SP.callC go bid ws[0]! ws[1]! (ws.toList.drop 2)
  let p' ← SP.addK p 11#64
  let n' ← SP.subK n 1#64
  let rid ← SP.const 0#64
  let r2 ← SP.call go rid p' n'
  SP.xor r r2

def chachaBook : SemBook :=
  { name := "chacha20_block", hashKind := .keccak256, rootMode := .retWord, srcs := [chachaRootSrc, chachaBlockSrc] }

theorem chachaBook_costs : ∀ src ∈ chachaBook.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64 := by
  decide +kernel

/-- Write `chacha20_block.sembook` into `outDir`. -/
def emitChaChaBook (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  let bytes := encodeSemBook chachaBook
  IO.FS.writeBinFile s!"{outDir}/chacha20_block.sembook" bytes
  IO.println s!"SEMBOOK {outDir}/chacha20_block.sembook (name={chachaBook.name}, regions={chachaBook.regions.length}, bytes={bytes.size})"
  for r in chachaBook.regions do
    IO.println s!"  region {r.src.name}: words={r.circuit.numWords}, andRows={r.circuit.andRows.length}, mulRows={r.circuit.mulRows.length}, effects={r.effects.length}"

/-! ## 3. A lane of `chacha_block` -/

/-- Operations that make no query (the evaluator's log is untouched). -/
def opSilent : SOp → Bool
  | .xor .. | .or .. | .neZero .. | .trap .. => true
  | _ => false

theorem estep_silent_log (es : ESt) (op : SOp) (h : opSilent op = true) : (estep es op).log = es.log := by
  cases op <;> simp [opSilent] at h
  all_goals first
    | rfl
    | (simp only [estep, trapOp]; split <;> rfl)

theorem fold_silent_log : ∀ (ops : List SOp) (p : ESt × List Dsig.BinField.BinExt320),
    ops.all opSilent = true → (ops.foldl estepX p).1.log = p.1.log
  | [], _, _ => rfl
  | op :: ops, p, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.foldl_cons, fold_silent_log ops _ h.2]
    have hx : estepX p op = (estep p.1 op, p.2) := by
      cases op <;> simp [opSilent] at h <;> rfl
    rw [hx]
    exact estep_silent_log p.1 op h.1

theorem chachaBlockSrc_ops :
    chachaBlockSrc.ops = .block chachaBlock (List.range 14) :: chachaBlockSrc.ops.tail := by
  decide +kernel

theorem chachaBlockSrc_tail_silent : chachaBlockSrc.ops.tail.all opSilent = true := by
  decide +kernel

/-- The fourteen block inputs of a lane on `(arg0, arg1)` and carried inputs `cs`. -/
def laneIns (a0 a1 : BitVec 64) (cs : List (BitVec 64)) : List (BitVec 64) :=
  (List.range 14).map fun i => ([a0, a1] ++ cs).getD i 0#64

/-- The evaluator's log of `chacha_block`: one block query, on the first fourteen input words,
answered by the first reply. -/
theorem chachaBlockSrc_log (a0 a1 fuelIn : BitVec 64) (cs : List (BitVec 64)) (rs : List Reply) :
    (evalSrc chachaBlockSrc a0 a1 fuelIn cs rs).log = [(.block chachaBlockCircuit (laneIns a0 a1 cs), rs.headD [])] := by
  unfold evalSrc
  simp only
  rw [chachaBlockSrc_ops, List.foldl_cons, fold_silent_log _ _ chachaBlockSrc_tail_silent]
  simp only [estepX, estep, blockOp, ESt.ask, ESt.pushAll, ESt.reply, einit, List.nil_append]
  have hc : chachaBlock.val = chachaBlockCircuit := rfl
  have hn : chachaBlockCircuit.inputWords = 14 := rfl
  simp only [hc, hn, laneIns, List.cons.injEq, Prod.mk.injEq, Query.block.injEq, and_true, true_and]
  apply List.map_congr_left
  intro i hi
  have hi14 : i < 14 := List.mem_range.mp hi
  simp [List.getD_eq_getElem?_getD, hi14, ESt.v]

/-- **A satisfying lane of `chacha_block` computes ChaCha20.** In every enabled lane satisfying the
region's circuit, the region's log (`compile_refines`: the evaluator's log on the lane's inputs) is
one query of the hosted block on the lane's `arg0, arg1` and first twelve carried inputs, and its
reply (the lane's output words) is their ChaCha20 ciphertext. -/
theorem chachaLane_block (w : Nat → BitVec 64) (hsat : (compile chachaBlockSrc).circuit.Sat w)
    (hfield : (compile chachaBlockSrc).FieldSat w) (hen : w wEn = BitVec.allOnes 64) :
    ∃ r, (compile chachaBlockSrc).effects.filterMap (portQR w) =
        [(.block chachaBlockCircuit (laneIns (w wArg0) (w wArg1) (carryOf chachaBlockSrc w)), r)] ∧
      r = chachaOuts (fun k => (laneIns (w wArg0) (w wArg1) (carryOf chachaBlockSrc w)).getD k 0#64) := by
  have hc1 : 1 ≤ chachaBlockSrc.cost := by decide +kernel
  have hc64 : chachaBlockSrc.cost < 2 ^ 64 := by decide +kernel
  have href := congrArg Outcome.log (compile_refines chachaBlockSrc hc1 hc64 w hsat hfield hen)
  rw [chachaBlockSrc_log] at href
  simp only at href
  refine ⟨_, href.symm, ?_⟩
  apply chachaBlock_reply (fun _ => (0#64, 0#64)) (fun _ => True)
  exact log_block_ok chachaBlockSrc hc1 hc64 w hsat _ _ _ _ _ (by rw [← href]; exact List.mem_singleton_self _)

/-! ## 4. Teeth -/

/-- The hosted block's words on the RFC 8439 section 2.3.2 vector (key `00 .. 1f`, counter `1`,
nonce `00 00 00 09 00 00 00 4a 00 00 00 00`), plaintext zero: inputs, plaintext, the 160 round
sums, ciphertext (here the keystream). -/
def rfcLane : List (BitVec 64) :=
  [0x0706050403020100#64, 0x0f0e0d0c0b0a0908#64, 0x1716151413121110#64, 0x1f1e1d1c1b1a1918#64,
  0x0900000000000001#64, 0x000000004a000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
  0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
  0x0000000000000000#64, 0x0000000000000000#64, 0x3a26697264727965#64, 0x8088483a8c767582#64,
  0x1efa51eaabbaa25c#64, 0x08eb14b16b3ca454#64, 0x7a2e7280846c363a#64, 0x919e974a5154e784#64,
  0x83d2dc697354fbdf#64, 0xe444df3bbf8a9ac9#64, 0xd02a0812c8390752#64, 0x0b04ee27002e3568#64,
  0x85ab03b4cd52e917#64, 0x761246caf1a1bdf5#64, 0xbe192dff63b06555#64, 0xa7a5e4dd145f9026#64,
  0xf96de7ddb3457395#64, 0x7eddd6447bf7d740#64, 0xe1d91c2e920ab639#64, 0xda125c856a92d047#64,
  0xa6291491e3e1111b#64, 0xf7a52d82e67aec54#64, 0x2ada67f77ca427f6#64, 0x658d2273c8336988#64,
  0x4500fd455a82b80c#64, 0xdfb40f1ddb470914#64, 0xf2f59594d94c01b4#64, 0x694d983ac865ac7e#64,
  0x048927eccf1a7584#64, 0x79fc89c7cd3c9aa0#64, 0x1b5c58a023cfe1ee#64, 0xbed135d1178e2ab1#64,
  0xc244ff2854051fda#64, 0x27c89cd62dafb216#64, 0x7dfde0085f37a4c4#64, 0x8f3608b282f901af#64,
  0xa908cf6ca22695f2#64, 0xf4dab980f2d36da6#64, 0x8f8cfc368b92ef8e#64, 0x8c11152155c87e05#64,
  0xfe0ff04be6ae05b2#64, 0xa78c270d7baf5573#64, 0x032a7afc8a520861#64, 0xb89793fd953ce69c#64,
  0x66b1592703a14032#64, 0x72cd6b74c20e01b6#64, 0x1cde34a36e179216#64, 0xd8a7f2b815ab7959#64,
  0xb84c41099d6b6b42#64, 0x5a202413c90c6b18#64, 0x074c8d04aab57b12#64, 0xd6dbd83f75717b98#64,
  0x160ab468fecd0838#64, 0x87dc1ca91d8a33ea#64, 0xe8255b7c43461aca#64, 0xb3343068ed9fc3f4#64,
  0xbac7154a9a0ddf4e#64, 0x5505ef6289bd34a5#64, 0xd382c557afeaeefc#64, 0xd20b6afcd9c342e0#64,
  0x0b23fc4e9a2d3589#64, 0xf8933f7204fef5aa#64, 0x89a67b6e6c393591#64, 0x93bb32648f861123#64,
  0xceea814440af3b6b#64, 0xc9503229e46c6354#64, 0x697d9045a449354f#64, 0x8bc46fc4c5a5e622#64,
  0x4940cd9e85e7824a#64, 0xc0b4754fa3a66a86#64, 0xdc1dc85cd9b3fe52#64, 0x732a36980696e1d1#64,
  0x7335d03dfbe7684b#64, 0x165151a1771b4ecb#64, 0xdd5466c8418b8d59#64, 0xf8fd54f50d6c3177#64,
  0xca325d96c53318c5#64, 0x975c171d71669aca#64, 0x8f490edea092888b#64, 0x22d9751c30a6fee8#64,
  0x3404e2ca7e7d11cb#64, 0x42f67c72ae2ca8db#64, 0x2abb310fec0ae838#64, 0xdbf2d3b0d83d1b2f#64,
  0xcac7ccc69950b826#64, 0x178ecc0219078de2#64, 0x1715b0833f6dfb88#64, 0x712c8c0c6e44ba3a#64,
  0xdb3109a684a67673#64, 0x52a9d50ee6adbdb2#64, 0x95ab79975a7c9301#64, 0x5dceaa6fc0b178b3#64,
  0x6617630904a3131a#64, 0x918512dc61599491#64, 0xfc521000ddec8d3e#64, 0x2b07503d8e747459#64,
  0x61b880a20415bab1#64, 0xeb0be9af07d13aca#64, 0x25a1a76e3b6f99e1#64, 0x4c2b46acf95d43a3#64,
  0x35ce46a857c5e6da#64, 0x1d459c00434b4749#64, 0x5dc45d32fb9391d1#64, 0xd872104869fcd028#64,
  0xfa91df790c041bb9#64, 0x55942604111cfe2c#64, 0xec0a28a80c4783e0#64, 0x80a2cbe8a7796f91#64,
  0x7ea8ac119b70f51f#64, 0x26acc13dd3fde99e#64, 0x8917b7a8b8d63d9d#64, 0xb6f1ca37ac14b115#64,
  0xca393b2f21e54da9#64, 0x4c06e28ad839165e#64, 0xe8f4fcbf2f217ba5#64, 0xe5fda75a67299f86#64,
  0x087445bac0b18aee#64, 0x687f11eba82d65d4#64, 0x653c64873b067803#64, 0x45370af5344e97b1#64,
  0xa777426a36e52ad9#64, 0x4242ddaee9d36207#64, 0x0f5cae4340de1329#64, 0xaa502c0dab641fdc#64,
  0x93a4f90eca5c85dd#64, 0x54077e08779c27e7#64, 0x862c910672e55159#64, 0xc3cf4593e3f65638#64,
  0x26dd82ddd9f0df58#64, 0x5180bb101c25931a#64, 0x04cfa30d6281e9d5#64, 0xf16ff7f0d4545e50#64,
  0x5ab09b11765c6e9c#64, 0x5117e9b546fa091e#64, 0xbdecf59a018b4140#64, 0x5198efdcabd9b421#64,
  0x37c312033ee7da04#64, 0xa3fcc7a6862ff22b#64, 0x146612eef1e5471e#64, 0x5c1d2e69170495b1#64,
  0x9a016148b6b87de6#64, 0x7d24b98b83e2f5d7#64, 0xc809fead5455c1f1#64, 0x11befc14772e1510#64,
  0x4915e6cc93859815#64, 0xc4b38f9d28c1fcb3#64, 0x32e2f0eb92ec3f08#64, 0xdbfc130edcecb09e#64,
  0x0cadc51c8a07ff15#64, 0xc14280290a39aedc#64, 0x402b3257f3818111#64, 0xcf95e680967b374c#64,
  0x4afbe5df017c8da9#64, 0x5a5f10987b48135f#64, 0x663da8d7ce320b21#64, 0xb1485c099c81585a#64,
  0xe238d763837778ab#64, 0x82e46ebdeabda8fc#64, 0xdc334edd494e15d1#64, 0x5410b92883045ae4#64,
  0x5950bb2fa67ae21e#64, 0xf29489f3335271c2#64, 0x15593bd1e4e7f110#64, 0xc47120a31fdd0f50#64,
  0x0368c033c7f4d1c7#64, 0x4e6cd4c39aaa2204#64, 0x09aa9f07466482d2#64, 0xa2028bd905d7c214#64,
  0xb94e16ded19c12b5#64, 0x4e3c50a2e883d0cb#64]

def rfcW (i : Nat) : BitVec 64 := rfcLane.getD i 0#64

/-- **The known-answer lane satisfies the hosted block.** -/
theorem tooth_rfc_lane_sat : chachaBlockCircuit.Sat rfcW := by
  decide +kernel

/-- Its output words are RFC 8439's keystream block `10 f1 e7 e4 d1 3b 59 15 ...`. -/
theorem tooth_rfc_lane_keystream :
    (List.range 8).map (fun j => rfcW (174 + j)) =
      [0x15593bd1e4e7f110#64, 0xc47120a31fdd0f50#64, 0x0368c033c7f4d1c7#64, 0x4e6cd4c39aaa2204#64,
       0x09aa9f07466482d2#64, 0xa2028bd905d7c214#64, 0xb94e16ded19c12b5#64, 0x4e3c50a2e883d0cb#64] := by
  decide +kernel

/-- **The same lane with one ciphertext bit flipped fails the hosted block.** -/
theorem tooth_rfc_lane_flip_unsat :
    ¬ chachaBlockCircuit.Sat (fun i => if i = 177 then rfcW i ^^^ 1#64 else rfcW i) := by
  decide +kernel

end PanZk.Zkvm.SemVmChaCha

#assert_std_axioms PanZk.Zkvm.SemVmChaCha.chachaBlock_sound
#assert_std_axioms PanZk.Zkvm.SemVmChaCha.chachaBlock_reply
#assert_std_axioms PanZk.Zkvm.SemVmChaCha.chachaLane_block
#assert_std_axioms PanZk.Zkvm.SemVmChaCha.tooth_rfc_lane_sat
#assert_std_axioms PanZk.Zkvm.SemVmChaCha.tooth_rfc_lane_flip_unsat
#assert_std_axioms PanZk.Zkvm.SemVmChaCha.chachaBlock_total
