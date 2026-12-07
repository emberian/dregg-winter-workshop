import Dsig.Compiler.SlabKeccak
import Dsig.Category.BlindedPortZk

/-!
# `Dsig.Category.BlindedPortSlab` — the blinded-port leg as a Lean-emitted `SlabCircuit`

`blindedPortLeg inner portWords` extends any `SlabCircuit` `inner` with a one-block
`TurboSHAKE256` commitment to the port words and four fresh salt words:

| words                                   | content                                              |
|-----------------------------------------|------------------------------------------------------|
| `0 ..< n` (`n = inner.numWords`)        | the inner circuit, unchanged                         |
| `n ..< n + 4`                           | the 256-bit salt, 4 little-endian words              |
| `n + 4 ..< n + 329`                     | 13 Keccak states (state 0 is the padded block)       |
| `n + 329`                               | low 16 bits of limb 6 of the last state              |

Public statement: `inner`'s own public words, then the 7 anchor words
`n + 304 ..< n + 310` and `n + 329` (the 50-byte anchor as 6 little-endian words and a 16-bit tail).

`blindedPortLeg_sound` says an accepted leg satisfies `inner` and its anchor is the 50-byte
one-block `TurboSHAKE256` digest (domain byte `0x1F`) of
`"BLIND_PORT_V1" ++ LE(port words) ++ LE(salt words)`; `portPreimage_eq_encodePortPreimage`
identifies that preimage with `Dsig.Category.encodePortPreimage`.
-/

namespace Dsig.Category.BlindedPortSlab

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabKeccak

set_option autoImplicit false

/-- The four salt words of a leg over `inner`. -/
def saltWords (inner : SlabCircuit) : List Nat :=
  [inner.numWords, inner.numWords + 1, inner.numWords + 2, inner.numWords + 3]

/-- `inner` extended with the salted `TurboSHAKE256` port anchor over `portWords`. -/
def blindedPortLeg (inner : SlabCircuit) (portWords : List Nat) : SlabCircuit :=
  { numWords := inner.numWords + 4 + 326
    pubIoWords := inner.pubIoWords ++ commitPubWords (inner.numWords + 4)
    andRows := inner.andRows ++
      emitTurboShake12Commit (inner.numWords + 4) blindPortDomainTag
        (portWords ++ saltWords inner) 0x1F
    mulRows := inner.mulRows
    shoutTables := inner.shoutTables
    shoutReads := inner.shoutReads
    blocks := inner.blocks }

/-- `"BLIND_PORT_V1" ++ LE(port words) ++ LE(salt words)`. -/
def portPreimage (yPort salt : List (BitVec 64)) : List UInt8 :=
  blindPortDomainTag ++ yPort.flatMap le8 ++ salt.flatMap le8

theorem blindedPortLeg_allAndRows (inner : SlabCircuit) (portWords : List Nat) :
    (blindedPortLeg inner portWords).allAndRows = inner.allAndRows ++
      emitTurboShake12Commit (inner.numWords + 4) blindPortDomainTag
        (portWords ++ saltWords inner) 0x1F := by
  simp only [SlabCircuit.allAndRows, blindedPortLeg, List.append_assoc]

theorem blindedPortLeg_allShoutReads (inner : SlabCircuit) (portWords : List Nat) :
    (blindedPortLeg inner portWords).allShoutReads = inner.allShoutReads := rfl

/-- **A leg holds exactly when the inner circuit holds, the commitment rows hold, and the trailing
public words are the anchor words.** -/
theorem blindedPortLeg_sat_iff (inner : SlabCircuit) (portWords : List Nat)
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) :
    (blindedPortLeg inner portWords).Sat pubIo w ↔
      inner.Sat (pubIo.take inner.pubIoWords.length) w ∧
      (∀ r ∈ emitTurboShake12Commit (inner.numWords + 4) blindPortDomainTag
        (portWords ++ saltWords inner) 0x1F, r.Sat w) ∧
      pubIo.drop inner.pubIoWords.length = (commitPubWords (inner.numWords + 4)).map w := by
  rw [sat_iff_pubIo, sat_iff_pubIo, blindedPortLeg_allAndRows, blindedPortLeg_allShoutReads]
  show (pubIo = (inner.pubIoWords ++ commitPubWords (inner.numWords + 4)).map w ∧
      (∀ r ∈ inner.allAndRows ++ emitTurboShake12Commit (inner.numWords + 4) blindPortDomainTag
        (portWords ++ saltWords inner) 0x1F, r.Sat w) ∧
      (∀ r ∈ inner.mulRows, r.Sat w) ∧
      (∀ rd ∈ inner.allShoutReads, rd.Sat inner.shoutTables w)) ↔ _
  rw [forall_mem_append', List.map_append]
  have hsplit : pubIo = inner.pubIoWords.map w ++ (commitPubWords (inner.numWords + 4)).map w ↔
      pubIo.take inner.pubIoWords.length = inner.pubIoWords.map w ∧
        pubIo.drop inner.pubIoWords.length = (commitPubWords (inner.numWords + 4)).map w := by
    constructor
    · intro h
      rw [h]
      exact ⟨List.take_left' (List.length_map _), List.drop_left' (List.length_map _)⟩
    · intro h
      rw [← List.take_append_drop inner.pubIoWords.length pubIo, h.1, h.2]
  rw [hsplit]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    exact ⟨⟨h1, h3, h5, h6⟩, h4, h2⟩
  · rintro ⟨⟨h1, h3, h5, h6⟩, h4, h2⟩
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩

/-- **Soundness of a blinded-port leg**: the inner relation holds on the committed trace, and the
trailing 7 public words are the 50-byte anchor of the port words under the salt words. -/
theorem blindedPortLeg_sound (inner : SlabCircuit) (portWords : List Nat)
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : (blindedPortLeg inner portWords).Sat pubIo w) :
    inner.Sat (pubIo.take inner.pubIoWords.length) w ∧
      pubIo.drop inner.pubIoWords.length =
        turboShake256Block50 (portPreimage (portWords.map w) ((saltWords inner).map w)) 0x1F := by
  obtain ⟨h1, h2, h3⟩ := (blindedPortLeg_sat_iff inner portWords pubIo w).1 h
  refine ⟨h1, ?_⟩
  rw [h3, turboShake12Commit_sound _ _ _ _ w h2, List.map_append, List.flatMap_append,
    ← List.append_assoc]
  rfl

/-- A leg over a well-formed inner circuit with in-range port words is well formed. -/
theorem blindedPortLeg_wf (inner : SlabCircuit) (portWords : List Nat) (hwf : inner.WF)
    (hp : ∀ i ∈ portWords, i < inner.numWords) : (blindedPortLeg inner portWords).WF := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf
  have hle : inner.numWords ≤ inner.numWords + 4 + 326 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show ∀ idx ∈ inner.pubIoWords ++ commitPubWords (inner.numWords + 4),
      idx < inner.numWords + 4 + 326
    rw [forall_mem_append']
    refine ⟨fun i hi => Nat.lt_of_lt_of_le (h1 i hi) hle, ?_⟩
    intro i hi
    simp [commitPubWords] at hi
    omega
  · show ∀ r ∈ (blindedPortLeg inner portWords).allAndRows, r.Bounded (inner.numWords + 4 + 326)
    rw [blindedPortLeg_allAndRows, forall_mem_append']
    refine ⟨fun r hr => andRow_bounded_mono (h2 r hr) hle,
      emitTurboShake12Commit_bounded (by omega) ?_⟩
    intro i hi
    rcases List.mem_append.1 hi with h | h
    · exact Nat.lt_of_lt_of_le (hp i h) hle
    · simp [saltWords] at h
      omega
  · exact fun r hr => mulRow_bounded_mono (h3 r hr) hle
  · exact fun t ht => table_wf_mono (h4 t ht) hle
  · exact fun rd hrd => read_bounded_mono (h5 rd hrd) hle

/-! ## The preimage is `encodePortPreimage` -/

theorem u8_ofNat_congr {a b : Nat} (h : a % 256 = b % 256) : UInt8.ofNat a = UInt8.ofNat b := by
  show UInt8.ofBitVec (BitVec.ofNat 8 a) = UInt8.ofBitVec (BitVec.ofNat 8 b)
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact h

theorem cons_congr {a b : UInt8} {l m : List UInt8} (h1 : a = b) (h2 : l = m) :
    a :: l = b :: m := by
  rw [h1, h2]

theorem append_congr {a b c d : List UInt8} (h1 : a = b) (h2 : c = d) : a ++ c = b ++ d := by
  rw [h1, h2]

theorem natToLeBytes8 (x : Nat) :
    natToLeBytes 8 x =
      [UInt8.ofNat (x % 256), UInt8.ofNat (x / 256 % 256), UInt8.ofNat (x / 256 / 256 % 256),
        UInt8.ofNat (x / 256 / 256 / 256 % 256), UInt8.ofNat (x / 256 / 256 / 256 / 256 % 256),
        UInt8.ofNat (x / 256 / 256 / 256 / 256 / 256 % 256),
        UInt8.ofNat (x / 256 / 256 / 256 / 256 / 256 / 256 % 256),
        UInt8.ofNat (x / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256)] := rfl

theorem natToLeBytes8_congr {x y : Nat}
    (h : x % 18446744073709551616 = y % 18446744073709551616) :
    natToLeBytes 8 x = natToLeBytes 8 y := by
  rw [natToLeBytes8, natToLeBytes8]
  exact cons_congr (u8_ofNat_congr (by omega)) (cons_congr (u8_ofNat_congr (by omega))
    (cons_congr (u8_ofNat_congr (by omega)) (cons_congr (u8_ofNat_congr (by omega))
    (cons_congr (u8_ofNat_congr (by omega)) (cons_congr (u8_ofNat_congr (by omega))
    (cons_congr (u8_ofNat_congr (by omega)) (cons_congr (u8_ofNat_congr (by omega)) rfl)))))))

/-- `le8` is the 8-byte little-endian encoding `word64ToLeBytes` of `BlindedPortZk`. -/
theorem le8_eq_word64ToLeBytes (v : BitVec 64) : le8 v = word64ToLeBytes v := by
  show [UInt8.ofNat (v.toNat / 1), UInt8.ofNat (v.toNat / 256), UInt8.ofNat (v.toNat / 65536),
      UInt8.ofNat (v.toNat / 16777216), UInt8.ofNat (v.toNat / 4294967296),
      UInt8.ofNat (v.toNat / 1099511627776), UInt8.ofNat (v.toNat / 281474976710656),
      UInt8.ofNat (v.toNat / 72057594037927936)] = natToLeBytes 8 v.toNat
  rw [natToLeBytes8]
  exact cons_congr (u8_ofNat_congr (by omega)) (cons_congr (u8_ofNat_congr (by omega))
    (cons_congr (u8_ofNat_congr (by omega)) (cons_congr (u8_ofNat_congr (by omega))
    (cons_congr (u8_ofNat_congr (by omega)) (cons_congr (u8_ofNat_congr (by omega))
    (cons_congr (u8_ofNat_congr (by omega)) (cons_congr (u8_ofNat_congr (by omega)) rfl)))))))

theorem natToLeBytes_append (a b : Nat) :
    ∀ x, natToLeBytes (a + b) x = natToLeBytes a x ++ natToLeBytes b (x / 256 ^ a) := by
  induction a with
  | zero =>
    intro x
    simp [natToLeBytes]
  | succ a ih =>
    intro x
    rw [Nat.add_right_comm]
    simp only [natToLeBytes, List.cons_append]
    rw [ih, Nat.div_div_eq_div_mul, Nat.pow_succ']

/-- The 256-bit salt whose little-endian words are `r0 r1 r2 r3`. -/
def saltOfWords (r0 r1 r2 r3 : BitVec 64) : Salt256 :=
  BitVec.ofNat 256
    (r0.toNat + 18446744073709551616 * r1.toNat +
      340282366920938463463374607431768211456 * r2.toNat +
      6277101735386680763835789423207666416102355444464034512896 * r3.toNat)

theorem salt256ToLeBytes_saltOfWords (r0 r1 r2 r3 : BitVec 64) :
    salt256ToLeBytes (saltOfWords r0 r1 r2 r3) =
      word64ToLeBytes r0 ++ (word64ToLeBytes r1 ++ (word64ToLeBytes r2 ++ word64ToLeBytes r3)) := by
  have h0 := r0.isLt
  have h1 := r1.isLt
  have h2 := r2.isLt
  have h3 := r3.isLt
  have e8 : (256 : Nat) ^ 8 = 18446744073709551616 := by decide
  have hN : (saltOfWords r0 r1 r2 r3).toNat =
      r0.toNat + 18446744073709551616 * r1.toNat +
        340282366920938463463374607431768211456 * r2.toNat +
        6277101735386680763835789423207666416102355444464034512896 * r3.toNat := by
    unfold saltOfWords
    rw [BitVec.toNat_ofNat]
    omega
  unfold salt256ToLeBytes word64ToLeBytes
  rw [hN]
  show natToLeBytes (8 + (8 + (8 + 8))) _ = _
  rw [natToLeBytes_append 8, natToLeBytes_append 8, natToLeBytes_append 8, e8]
  exact append_congr (natToLeBytes8_congr (by omega))
    (append_congr (natToLeBytes8_congr (by omega))
      (append_congr (natToLeBytes8_congr (by omega)) (natToLeBytes8_congr (by omega))))

/-- The committed preimage is `encodePortPreimage` of the port words and the salt. -/
theorem portPreimage_eq_encodePortPreimage (yPort : List (BitVec 64)) (r0 r1 r2 r3 : BitVec 64) :
    portPreimage yPort [r0, r1, r2, r3] = encodePortPreimage yPort (saltOfWords r0 r1 r2 r3) := by
  have hle : le8 = word64ToLeBytes := funext le8_eq_word64ToLeBytes
  unfold portPreimage encodePortPreimage
  rw [salt256ToLeBytes_saltOfWords, hle]
  simp [List.flatMap_cons]

/-! ## The two demonstration legs -/

/-- A circuit with only flat AND rows and no public words holds iff its rows hold. -/
theorem andOnly_sat_iff (c : SlabCircuit) (hp : c.pubIoWords = []) (hm : c.mulRows = [])
    (hs : c.shoutReads = []) (hb : c.blocks = []) (w : Nat → BitVec 64) :
    c.Sat [] w ↔ ∀ r ∈ c.andRows, r.Sat w := by
  rw [sat_iff_pubIo, hp, hm]
  simp [SlabCircuit.allAndRows, SlabCircuit.allShoutReads, hs, hb]

/-- Buyer relation. Words: `0` initial balance, `1` post balance, `2` limit slack, `3` port asset,
`4` port amount, `5` port price, `6` the spend cap `50000`. -/
def buyerInner : SlabCircuit :=
  { numWords := 7
    pubIoWords := []
    andRows := SlabAndRow.eqLin (SlabLin.word 6) (SlabLin.const 50000#64) ::
      (addNoOverflowRows 1 4 0 ++ (addNoOverflowRows 4 2 6 ++
        [⟨SlabLin.word 5, SlabLin.const 1#64, SlabLin.zero⟩])) }

/-- The buyer relation without balance conservation (a forged circuit for negative tests). -/
def buyerInnerRelaxed : SlabCircuit :=
  { numWords := 7
    pubIoWords := []
    andRows := SlabAndRow.eqLin (SlabLin.word 6) (SlabLin.const 50000#64) ::
      (addNoOverflowRows 4 2 6 ++ [⟨SlabLin.word 5, SlabLin.const 1#64, SlabLin.zero⟩]) }

/-- Seller relation. Words: `0` port asset, `1` port amount, `2` port price, `3` initial balance,
`4` post balance, `5` unconstrained. -/
def sellerInner : SlabCircuit :=
  { numWords := 6
    pubIoWords := []
    andRows := addNoOverflowRows 3 1 4 ++
      [⟨(SlabLin.word 0).xor (SlabLin.const 0xA55E0000#64),
        SlabLin.const 0xFFFFFFFFFFFF0000#64, SlabLin.zero⟩] }

/-- **Buyer relation**: cap word is `50000`, `post + amount = init` and `amount + slack = cap`
over the naturals, and the price is even. -/
theorem buyerInner_sat_iff (w : Nat → BitVec 64) :
    buyerInner.Sat [] w ↔
      w 6 = 50000#64 ∧ (w 1).toNat + (w 4).toNat = (w 0).toNat ∧
        (w 4).toNat + (w 2).toNat = (w 6).toNat ∧ w 5 &&& 1#64 = 0#64 := by
  rw [andOnly_sat_iff buyerInner rfl rfl rfl rfl]
  simp only [buyerInner, forall_mem_cons', forall_mem_append', addNoOverflowRows_sat_iff,
    eqLin_sat_iff, andZero_sat_iff, eval_word, eval_const, List.not_mem_nil, false_implies,
    implies_true, and_true]

/-- **Seller relation**: `init + amount = post` over the naturals, and the asset id is
`0xA55E0000` up to its low 16 bits. -/
theorem sellerInner_sat_iff (w : Nat → BitVec 64) :
    sellerInner.Sat [] w ↔
      (w 3).toNat + (w 1).toNat = (w 4).toNat ∧
        (w 0 ^^^ 0xA55E0000#64) &&& 0xFFFFFFFFFFFF0000#64 = 0#64 := by
  rw [andOnly_sat_iff sellerInner rfl rfl rfl rfl]
  simp only [sellerInner, forall_mem_append', forall_mem_singleton', addNoOverflowRows_sat_iff,
    andZero_sat_iff, eval_xor, eval_word, eval_const]

/-- Buyer leg: port words `3, 4, 5`; salt words `7 ..< 11`; Keccak states `11 ..< 336`; tail
word `336`; public words `311 ..< 317` and `336`. -/
def buyerLeg : SlabCircuit := blindedPortLeg buyerInner [3, 4, 5]

/-- Seller leg: port words `0, 1, 2`; salt words `6 ..< 10`; Keccak states `10 ..< 335`; tail
word `335`; public words `310 ..< 316` and `335`. -/
def sellerLeg : SlabCircuit := blindedPortLeg sellerInner [0, 1, 2]

/-- Buyer leg over the forged relaxed relation. -/
def buyerLegRelaxed : SlabCircuit := blindedPortLeg buyerInnerRelaxed [3, 4, 5]

theorem buyerLeg_sound (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : buyerLeg.Sat pubIo w) :
    (w 6 = 50000#64 ∧ (w 1).toNat + (w 4).toNat = (w 0).toNat ∧
        (w 4).toNat + (w 2).toNat = (w 6).toNat ∧ w 5 &&& 1#64 = 0#64) ∧
      pubIo = turboShake256Block50
        (portPreimage [w 3, w 4, w 5] [w 7, w 8, w 9, w 10]) 0x1F := by
  obtain ⟨h1, h2⟩ := blindedPortLeg_sound buyerInner [3, 4, 5] pubIo w h
  exact ⟨(buyerInner_sat_iff w).1 h1, h2⟩

theorem sellerLeg_sound (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : sellerLeg.Sat pubIo w) :
    ((w 3).toNat + (w 1).toNat = (w 4).toNat ∧
        (w 0 ^^^ 0xA55E0000#64) &&& 0xFFFFFFFFFFFF0000#64 = 0#64) ∧
      pubIo = turboShake256Block50
        (portPreimage [w 0, w 1, w 2] [w 6, w 7, w 8, w 9]) 0x1F := by
  obtain ⟨h1, h2⟩ := blindedPortLeg_sound sellerInner [0, 1, 2] pubIo w h
  exact ⟨(sellerInner_sat_iff w).1 h1, h2⟩

theorem buyerLeg_wf : buyerLeg.WF := by
  apply blindedPortLeg_wf
  · refine ⟨fun i hi => by simp [buyerInner] at hi, ?_, fun r hr => by simp [buyerInner] at hr,
      fun t ht => by simp [buyerInner] at ht, fun rd hrd => by simp [buyerInner, SlabCircuit.allShoutReads] at hrd⟩
    show ∀ r ∈ SlabAndRow.eqLin (SlabLin.word 6) (SlabLin.const 50000#64) ::
      (addNoOverflowRows 1 4 0 ++ (addNoOverflowRows 4 2 6 ++
        [⟨SlabLin.word 5, SlabLin.const 1#64, SlabLin.zero⟩])), r.Bounded 7
    rw [forall_mem_cons', forall_mem_append', forall_mem_append', forall_mem_singleton']
    exact ⟨⟨bounded_zero 7, bounded_zero 7,
        bounded_xor (bounded_word (by decide)) (bounded_const 7 _)⟩,
      addNoOverflowRows_bounded (by decide) (by decide) (by decide),
      addNoOverflowRows_bounded (by decide) (by decide) (by decide),
      ⟨bounded_word (by decide), bounded_const 7 _, bounded_zero 7⟩⟩
  · intro i hi
    simp at hi
    show i < 7
    omega

theorem sellerLeg_wf : sellerLeg.WF := by
  apply blindedPortLeg_wf
  · refine ⟨fun i hi => by simp [sellerInner] at hi, ?_, fun r hr => by simp [sellerInner] at hr,
      fun t ht => by simp [sellerInner] at ht, fun rd hrd => by simp [sellerInner, SlabCircuit.allShoutReads] at hrd⟩
    show ∀ r ∈ addNoOverflowRows 3 1 4 ++
      [⟨(SlabLin.word 0).xor (SlabLin.const 0xA55E0000#64),
        SlabLin.const 0xFFFFFFFFFFFF0000#64, SlabLin.zero⟩], r.Bounded 6
    rw [forall_mem_append', forall_mem_singleton']
    exact ⟨addNoOverflowRows_bounded (by decide) (by decide) (by decide),
      ⟨bounded_xor (bounded_word (by decide)) (bounded_const 6 _), bounded_const 6 _,
        bounded_zero 6⟩⟩
  · intro i hi
    simp at hi
    show i < 6
    omega

/-! ## Emitted artifacts -/

/-- `SLBC` v1 bytes of the production legs, by file name. -/
def slbcArtifacts : List (String × ByteArray) :=
  [("blinded_port_buyer_leg.slbc", encodeSlabCircuitSlbc buyerLeg),
    ("blinded_port_seller_leg.slbc", encodeSlabCircuitSlbc sellerLeg)]

/-- `SLBC` v1 bytes of the forged legs used only by negative tests, by file name. -/
def slbcTestArtifacts : List (String × ByteArray) :=
  [("blinded_port_buyer_leg_relaxed.slbc", encodeSlabCircuitSlbc buyerLegRelaxed)]

end Dsig.Category.BlindedPortSlab
