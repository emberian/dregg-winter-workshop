-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Claims
import SolanaLift.Vault.PermuteSound
import SolanaLift.Vault.Sponge

/-!
# The hash of any bytes

`Permute` takes a message in with `begin`, `part` and `finish`, from anywhere in memory and in pieces of any length. `absorb_ok`: the function that takes bytes in leaves the lanes that TurboSHAKE256 has after
them (`Sponge.soaked`), and writes nothing but its own words. `framed_ok`: after `begin`, some parts and `finish`, the first words of the lanes are those of the digest of the label and the parts, each behind
its length: `dsig_field::keccak::digest50_framed`, whose rows are `TurboShake50Slab`.
-/

namespace SolanaLift.Vault.Absorb
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit Dsig.Compiler.SlabKeccak PanZk.Keccak.TurboShake50Slab Sponge PanZk.Zkvm PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.HiddenSponge

set_option autoImplicit false

section
variable {S : Runtime} {fs : List Stm} {g g' m : GuestMem}

/-! ## Lanes, by their bytes -/

/-- Byte `q` of the state. -/
def sb (g : GuestMem) (q : Nat) : UInt8 := (memOf g).byte (.ofNat (lanes + q))
/-- The state's 200 bytes can be read. -/
abbrev Open_ (g : GuestMem) : Prop := Readable g (.ofNat lanes) 200

theorem Open_.keeps {W : List (Nat × Nat)} (o : Open_ g) (K : Keeps W g m) : Open_ m := fun k hk => by rw [K.rd]; exact o k hk

theorem word_bit (b : UInt64 → UInt8) (a : UInt64) {u : Nat} (hu : u < 64) : (wordOf b a .b8).toBitVec.getLsbD u = (b (a + .ofNat (u / 8))).toNat.testBit (u % 8) := by
  have h := congrArg UInt8.toNat (word_byte b a (k := u / 8) (by omega))
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show 8 * (u / 8) < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 8 * (u / 8) < 64 by omega)] at h
  rw [← h, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true (show u % 8 < 8 by omega), Bool.true_and, show 8 * (u / 8) + u % 8 = u by omega]
  rfl

theorem lane_limb (F : Flat g) (o : Open_ g) {i : Nat} (hi : i < 25) : lane g i = limbOfBytes (sb g) i := by
  have cl : lanes = 12884903088 := rfl
  have r : Readable g (.ofNat (lanes + 8 * i)) 8 := fun k hk => by
    rw [ofNat_add, show lanes + 8 * i + k = lanes + (8 * i + k) by omega, ← ofNat_add]; exact o _ (by omega)
  unfold lane wd
  rw [load_word F (w := .b8) r]
  apply BitVec.eq_of_getLsbD_eq
  intro u hu
  rw [limbOfBytes_bit _ _ _ hu]
  refine (word_bit _ _ hu).trans ?_
  unfold blockBit sb
  rw [ofNat_add, show lanes + 8 * i + u / 8 = lanes + (64 * i + u) / 8 by omega, show (64 * i + u) % 8 = u % 8 by omega]

/-- The bytes `bs` were added to the state from its byte `p` on. -/
def Added (p : Nat) (bs : List UInt8) (g m : GuestMem) : Prop := ∀ q, q < 200 → sb m q = sb g q ^^^ patch p bs q

theorem Added.lanes_ {p : Nat} {bs : List UInt8} (h : Added p bs g m) (F : Flat g) (F' : Flat m) (o : Open_ g) (o' : Open_ m) (fits : p + bs.length ≤ 136) :
    ∀ i, i < 25 → lane m i = lane g i ^^^ added (patch p bs) i := fun i hi => by
  rw [lane_limb F' o' hi, lane_limb F o hi, limb_congr (R := fun q => sb g q ^^^ patch p bs q) fun q _ _ => h q (by omega), limb_xor]
  unfold added
  split
  · rfl
  · have z : limbOfBytes (patch p bs) i = 0 := limb_zero fun q _ _ => by
      unfold patch
      split
      · exact byteAt_out _ (by omega)
      · rfl
    rw [z]

/-- A store at a place of the state, by the bytes there after it. -/
theorem added_store {p : Nat} {bs : List UInt8} (K : Keeps [(lanes + p, bs.length)] g m) 
    (h : ∀ k, k < bs.length → sb m (p + k) = sb g (p + k) ^^^ byteAt bs k) : Added p bs g m := fun q hq => by
  have cl : lanes = 12884903088 := rfl
  unfold patch
  by_cases c : p ≤ q ∧ q < p + bs.length
  · rw [ite_eq_left c.1, show q = p + (q - p) by omega, h _ (by omega), show p + (q - p) - p = q - p by omega]
  · have : sb m q = sb g q := K.byte _ fun ⟨w, hw, a, b⟩ => by
      cases List.mem_singleton.1 hw
      rw [lit_toNat (by omega)] at a b; dsimp only at a b; omega
    rw [this]
    split
    · rw [byteAt_out _ (by omega)]; simp
    · simp

theorem xor8 (a b : UInt8) : a.toUInt64 ^^^ b.toUInt64 = (a ^^^ b).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_xor, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, UInt8.toNat_xor]

theorem byte_put (F : Flat g) {a : UInt64} {b : UInt8} (h : g.store .b1 a b.toUInt64 = some m) : (memOf m).byte a = b := by
  have K := store_keeps F h
  obtain ⟨-, e⟩ := load_some K.flat (store_load_low F h)
  have low : lowOf .b1 b.toUInt64 = b.toUInt64 := by
    have := b.toNat_lt
    have e : (b.toUInt64 &&& 0xFF).toUInt8 = b := by
      apply UInt8.toNat_inj.mp
      rw [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt8.toNat_toUInt64, show (0xFF : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    simp only [lowOf, wordOf, writeBytesLE, get!_set!, e]
    rfl
  rw [low] at e
  apply UInt8.toNat_inj.mp
  have := congrArg UInt64.toNat e
  simpa [wordOf] using this.symm

theorem byteAt_map {n : Nat} {f : Nat → UInt8} {k : Nat} (hk : k < n) : byteAt ((List.range n).map f) k = f k := by
  have get : ∀ (l : List UInt8) (k : Nat) (h : k < l.length), byteAt l k = l[k] := fun l => by
    induction l with
    | nil => intro k h; exact absurd h (by simp)
    | cons x l ih => intro k h; cases k with
      | zero => rfl
      | succ k => exact ih k (by simpa using h)
  rw [get _ _ (by simpa using hk)]; simp

theorem byteAt_bytes {a : UInt64} {n k : Nat} (hk : k < n) : byteAt (bytesAt g a n) k = (memOf g).byte (a + .ofNat k) := byteAt_map hk

theorem bytesAt_length (g : GuestMem) (a : UInt64) (n : Nat) : (bytesAt g a n).length = n := by simp [bytesAt]

/-- The place in the state that `sPos` says. -/
def here : E := lit lanes + at_ sPos

theorem here_val {p : Nat} (h : wd g sPos = some (.ofNat p)) : here.val g = some (.ofNat (lanes + p)) := by
  show ((lit lanes).val g).bind _ = _
  rw [show (lit lanes).val g = some (.ofNat lanes) from rfl, Option.bind_some, at_val, h, Option.map_some]
  exact congrArg some (ofNat_add _ _)

theorem here_load {p : Nat} (h : wd g sPos = some (.ofNat p)) (w : MemWidth) : (E.ld w here 0).val g = g.load w (.ofNat (lanes + p)) := by
  rw [show (E.ld w here 0).val g = (here.val g).bind fun a => g.load w (a + off (.ofNat 0)) from rfl, here_val h, Option.bind_some, off_zero, UInt64.add_zero]

/-- A byte is added at the state's byte `p`, which is `o` from where `e'` is. -/
theorem byte_set {n d p A o : Nat} {pl e : E} {b : UInt8} (F : Flat g) (hp : p < 200) (ho : o < 32768) (at' : pl.val g = some (.ofNat A)) (same : A + o = lanes + p) (he : e.val g = some b.toUInt64)
    (h : (Stm.st .b1 pl o (.bin .xor (w1 pl o) e)).eval S fs (n + 1) d g = .ok g') : Added p [b] g g' ∧ Keeps [(lanes + p, 1)] g g' := by
  have cl : lanes = 12884903088 := rfl
  have h := Res.of_ok h
  simp only [at', Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨v, hv, h⟩ := h
  rw [ofNat_off _ ho, same] at h
  obtain ⟨old, y, ho', hy, ev⟩ := E.bin_some hv
  rw [show (w1 pl o).val g = (pl.val g).bind fun a => g.load .b1 (a + off (.ofNat o)) from rfl, at', Option.bind_some, ofNat_off _ ho, same] at ho'
  rw [he] at hy; cases hy
  have ev : v = old ^^^ b.toUInt64 := ev
  rw [(load_some F ho').2] at ev
  subst ev
  rw [show wordOf (memOf g).byte (.ofNat (lanes + p)) .b1 = ((memOf g).byte (.ofNat (lanes + p))).toUInt64 from rfl, xor8] at h
  have K := store_keeps F h
  rw [lit_toNat (by omega)] at K
  refine ⟨added_store K fun k hk => ?_, K⟩
  obtain rfl : k = 0 := by simpa using hk
  exact byte_put F h

/-- A byte of the message is added. -/
theorem byte_in {n d p : Nat} {e : E} {b : UInt8} (F : Flat g) (hp : p < 200) (pos : wd g sPos = some (.ofNat p)) (he : e.val g = some b.toUInt64)
    (h : (Stm.st .b1 here 0 (.bin .xor (w1 here) e)).eval S fs (n + 1) d g = .ok g') : Added p [b] g g' ∧ Keeps [(lanes + p, 1)] g g' :=
  byte_set F hp (by decide) (here_val pos) rfl he h

/-- Eight bytes of it, at a multiple of eight. -/
theorem word_in {n d p : Nat} {e : E} {a : UInt64} (F : Flat g) (hp : p + 8 ≤ 200) (pos : wd g sPos = some (.ofNat p)) (he : ∀ v, e.val g = some v → g.load .b8 a = some v)
    (h : (Stm.st .b8 here 0 (.bin .xor (w8 here) e)).eval S fs (n + 1) d g = .ok g') : Added p (bytesAt g a 8) g g' ∧ Keeps [(lanes + p, 8)] g g' := by
  have cl : lanes = 12884903088 := rfl
  have h := Res.of_ok h
  simp only [here_val pos, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨v, hv, h⟩ := h
  rw [off_zero, UInt64.add_zero] at h
  obtain ⟨old, y, h1, h2, rfl⟩ := E.bin_some hv
  rw [show w8 here = E.ld .b8 here 0 from rfl, here_load pos] at h1
  have K := store_keeps F h
  rw [lit_toNat (by omega)] at K
  have l2 := store_load F h
  refine ⟨added_store (by rw [bytesAt_length]; exact K) fun k hk => ?_, K⟩
  rw [bytesAt_length] at hk
  rw [byteAt_bytes hk]
  have b1 := word_byte (memOf g').byte (.ofNat (lanes + p)) hk
  have b2 := word_byte (memOf g).byte (.ofNat (lanes + p)) hk
  have b3 := word_byte (memOf g).byte a hk
  rw [← (load_some K.flat l2).2] at b1
  rw [← (load_some F h1).2] at b2
  rw [← (load_some F (he _ h2)).2] at b3
  rw [ofNat_add, show lanes + p + k = lanes + (p + k) by omega] at b1 b2
  unfold sb
  rw [← b1, ← b2, ← b3]
  apply UInt8.toBitVec_inj.1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  show ((old ^^^ y) >>> UInt64.ofNat (8 * k)).toUInt8.toBitVec.getLsbD i = _
  simp [UInt64.toBitVec_shiftRight, hi]

/-! ## Taking bytes in -/

/-- The state has soaked in `msg`. -/
structure Took (msg : List UInt8) (g : GuestMem) : Prop where
  lanes_ : ∀ i, i < 25 → lane g i = soaked msg i
  pos : wd g sPos = some (.ofNat (msg.length % 136))
  open_ : Open_ g

/-- The words that the hash of a message writes, before its text: the block and what the round keeps, then where the block is and what is left. -/
def hashWords : List (Nat × Nat) := [(lanes, 480)]

theorem rounds_are (s : Nat → BitVec 64) : keccakPRounds 12 12 s = keccakP12 s := by
  have : ∀ n, n ≤ 12 → keccakPRounds 12 n s = keccakRounds n s := fun n => by
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro h
      rw [keccakPRounds_succ, keccakRounds_succ, ih (by omega)]
      congr 1
  exact this 12 (Nat.le_refl _)

theorem small_and7 {n : Nat} (hn : n < 2 ^ 64) (h : UInt64.ofNat n &&& 7 = 0) : n % 8 = 0 := by
  have := congrArg UInt64.toNat h
  rw [UInt64.toNat_and, lit_toNat hn, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at this
  exact this


/-- One round of the loop. -/
def absorbRound (permute : Nat) : List Stm := [
  put absorbF.sStep 1,
  .unless (Kit.ne (.bin .and (at_ sPos) 7) 0) <| .unless (Kit.lt (at_ sLeft) 8) <| put absorbF.sStep 8,
  .unless (Kit.ne (at_ absorbF.sStep) 8) <| .st .b8 here 0 (.bin .xor (w8 here) (w8 (at_ sFrom))),
  .unless (Kit.eq (at_ absorbF.sStep) 8) <| .st .b1 here 0 (.bin .xor (w1 here) (w1 (at_ sFrom))),
  put sFrom (at_ sFrom + at_ absorbF.sStep), put sLeft (at_ sLeft - at_ absorbF.sStep), put sPos (at_ sPos + at_ absorbF.sStep),
  .unless (Kit.ne (at_ sPos) (lit rate)) <| .call permute ++ put sPos 0]

theorem absorbF_is (k : Nat) : absorbF k = .unless (Kit.eq (at_ sLeft) 0) (.loop (.all (absorbRound k)) (Kit.ne (at_ sLeft) 0)) := rfl

/-- What it takes: a word at the start of a word of the block, or a byte. -/
theorem step_ok {n d p l : Nat} (F : Flat g) (hp : p < 136) (hl : l < 2 ^ 64) (pos : wd g sPos = some (.ofNat p)) (left : wd g sLeft = some (.ofNat l)) {m1 : GuestMem}
    (h1 : (put absorbF.sStep 1).eval S fs (n + 1) d g = .ok m1)
    (h2 : (Stm.unless (Kit.ne (.bin .and (at_ sPos) 7) 0) <| .unless (Kit.lt (at_ sLeft) 8) <| put absorbF.sStep 8).eval S fs (n + 1) d m1 = .ok m) :
    Keeps [(lanes + 472, 8)] g m ∧ ∃ k, wd m absorbF.sStep = some (.ofNat k) ∧ (k = 1 ∨ k = 8 ∧ p % 8 = 0 ∧ 8 ≤ l) := by
  have cl : lanes = 12884903088 := rfl
  have cp : sPos = 12884903536 := rfl
  have cL : sLeft = 12884903552 := rfl
  have cs : absorbF.sStep = 12884903560 := rfl
  obtain ⟨v, hv, w1_, K1⟩ := put_word (by omega) F h1
  cases hv
  have pos1 : wd m1 sPos = some (.ofNat p) := (K1.wd F (by omega) fun x hx => by cases List.mem_singleton.1 hx; dsimp only; omega).trans pos
  have left1 : wd m1 sLeft = some (.ofNat l) := (K1.wd F (by omega) fun x hx => by cases List.mem_singleton.1 hx; dsimp only; omega).trans left
  rcases unless_ok h2 with ⟨-, rfl⟩ | ⟨t1, h2⟩
  · exact ⟨K1, 1, w1_, .inl rfl⟩
  · rcases unless_ok h2 with ⟨-, rfl⟩ | ⟨t2, h2⟩
    · exact ⟨K1, 1, w1_, .inl rfl⟩
    · obtain ⟨v, hv, w2, K2⟩ := put_word (by omega) K1.flat h2
      cases hv
      refine ⟨K1.trans K2, 8, w2, .inr ⟨rfl, ?_, ?_⟩⟩
      · obtain ⟨x, e1, e2⟩ := ne_false t1
        cases e2
        obtain ⟨a, b, ha, hb, e⟩ := E.bin_some e1
        rw [at_val, pos1] at ha; cases ha; cases hb
        exact small_and7 (by omega) e.symm
      · simp only [Test.val, Kit.lt, at_val, left1, Option.bind_some] at t2
        have t2 : evalJcc64 .lt (UInt64.ofNat l) 8 = false := Option.some.inj t2
        simp only [evalJcc64, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, lit_toNat hl] at t2
        have : (8 : UInt64).toNat = 8 := rfl
        omega

/-- **A round takes in the bytes that come next**, and permutes the block when they fill it. -/
theorem round_in {n d fR fP l : Nat} {a : UInt64} {msg : List UInt8} (hr : fs[fR]? = some roundF) (hp : fs[fP]? = some (permuteF fR)) (F : Flat g) (T : Took msg g)
    (from_ : wd g sFrom = some a) (left : wd g sLeft = some (.ofNat l)) (hl : 0 < l) (small : a.toNat + l < 2 ^ 63) (away : Off hashWords a.toNat l)
    (h : (Stm.all (absorbRound fP)).eval S fs (n + 1) d g = .ok g') :
    ∃ k, 0 < k ∧ k ≤ l ∧ Took (msg ++ bytesAt g a k) g' ∧ wd g' sFrom = some (a + .ofNat k) ∧ wd g' sLeft = some (.ofNat (l - k)) ∧ Keeps hashWords g g' := by
  have cl : lanes = 12884903088 := rfl
  have cp : sPos = 12884903536 := rfl
  have cf : sFrom = 12884903544 := rfl
  have cL : sLeft = 12884903552 := rfl
  have cs : absorbF.sStep = 12884903560 := rfl
  have p136 : msg.length % 136 < 136 := Nat.mod_lt _ (by decide)
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h⟩ := all_ok h
  obtain ⟨m4, h4, h⟩ := all_ok h
  obtain ⟨m5, h5, h⟩ := all_ok h
  obtain ⟨m6, h6, h⟩ := all_ok h
  obtain ⟨m7, h7, h8⟩ := all_ok h
  obtain ⟨K2, k, hk, how⟩ := step_ok F p136 (by omega) T.pos left h1 h2
  have kl : 0 < k ∧ k ≤ l ∧ k ≤ 8 ∧ msg.length % 136 + k ≤ 136 := by omega
  have still : ∀ {u v : GuestMem} {q o c : Nat}, Flat u → Keeps [(o, c)] u v → q < 2 ^ 40 → q + 8 ≤ o ∨ o + c ≤ q → wd v q = wd u q := fun Fu K hq o =>
    K.wd Fu (by omega) fun x hx => by cases List.mem_singleton.1 hx; dsimp only; omega
  have wide : ∀ {u v : GuestMem} {o c : Nat}, Keeps [(o, c)] u v → lanes ≤ o → o + c ≤ lanes + 480 → Keeps hashWords u v := fun K h1 h2 =>
    K.widen fun x hx => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hx; dsimp only; omega⟩
  have K2w := wide K2 (by omega) (by omega)
  have pos2 := (still F K2 (q := sPos) (by omega) (by omega)).trans T.pos
  have from2 := (still F K2 (q := sFrom) (by omega) (by omega)).trans from_
  have left2 := (still F K2 (q := sLeft) (by omega) (by omega)).trans left
  have sb2 : ∀ q, q < 200 → sb m2 q = sb g q := fun q hq => K2.byte _ fun ⟨w, hw, a1, a2⟩ => by
    cases List.mem_singleton.1 hw; rw [lit_toNat (by omega)] at a1; dsimp only at a1; omega
  have src : ∀ {c}, c ≤ l → bytesAt m2 a c = bytesAt g a c := fun hc => K2w.bytes (fun w hw => by have := away w hw; omega) (by omega)
  have fv : (at_ sFrom).val m2 = some a := by rw [at_val]; exact from2
  -- The bytes are added, whichever store does it.
  have add : Added (msg.length % 136) (bytesAt g a k) m2 m4 ∧ Keeps [(lanes + msg.length % 136, k)] m2 m4 := by
    rcases how with rfl | ⟨rfl, -, -⟩
    · rcases unless_ok h3 with ⟨-, rfl⟩ | ⟨t, -⟩
      · rcases unless_ok h4 with ⟨t, -⟩ | ⟨-, h4⟩
        · obtain ⟨x, e1, e2⟩ := eq_held t
          rw [at_val, hk] at e1; cases e1; cases e2
        · have ld : ∃ v, (w1 (at_ sFrom)).val m3 = some v := by
            have h4 := Res.of_ok h4
            simp only [Option.bind_eq_some_iff] at h4
            obtain ⟨_, _, v, hv, _⟩ := h4
            obtain ⟨_, y, _, hy, _⟩ := E.bin_some hv
            exact ⟨y, hy⟩
          obtain ⟨v, hv⟩ := ld
          have hv' : m3.load .b1 a = some v := by
            have : (w1 (at_ sFrom)).val m3 = ((at_ sFrom).val m3).bind fun p => m3.load .b1 (p + off (.ofNat 0)) := rfl
            rw [this, fv, Option.bind_some, off_zero, UInt64.add_zero] at hv; exact hv
          have ev : v = ((memOf m3).byte a).toUInt64 := (load_some K2.flat hv').2
          have := byte_in K2.flat (by omega) pos2 (b := (memOf m3).byte a) (by rw [← ev]; exact hv) h4
          have e : bytesAt g a 1 = [(memOf m3).byte a] := by
            rw [← src (by omega)]; show [(memOf m3).byte (a + .ofNat 0)] = _; simp
          rw [e]; exact this
      · obtain ⟨x, e1, e2⟩ := ne_false t
        rw [at_val, hk] at e1; cases e1; cases e2
    · rcases unless_ok h3 with ⟨t, -⟩ | ⟨-, h3⟩
      · obtain ⟨x, y, e1, e2, ne⟩ := ne_held t
        rw [at_val, hk] at e1; cases e1; cases e2; exact absurd rfl ne
      · have := word_in K2.flat (by omega) pos2 (a := a) (fun v hv => by
          have : (w8 (at_ sFrom)).val m2 = ((at_ sFrom).val m2).bind fun p => m2.load .b8 (p + off (.ofNat 0)) := rfl
          rw [this, fv, Option.bind_some, off_zero, UInt64.add_zero] at hv; exact hv) h3
        have k3 : wd m3 absorbF.sStep = some (.ofNat 8) := (still K2.flat this.2 (by omega) (by omega)).trans hk
        rcases unless_ok h4 with ⟨-, rfl⟩ | ⟨t, -⟩
        · rw [src (by omega)] at this; exact this
        · obtain ⟨x, y, e1, e2, ne⟩ := eq_false t
          rw [at_val, k3] at e1; cases e1; cases e2; exact absurd rfl ne
  obtain ⟨add, K4⟩ := add
  have K4w := wide K4 (by omega) (by omega)
  have k4 := (still K2.flat K4 (q := absorbF.sStep) (by omega) (by omega)).trans hk
  have pos4 := (still K2.flat K4 (q := sPos) (by omega) (by omega)).trans pos2
  have from4 := (still K2.flat K4 (q := sFrom) (by omega) (by omega)).trans from2
  have left4 := (still K2.flat K4 (q := sLeft) (by omega) (by omega)).trans left2
  obtain ⟨v5, e5, from5, K5⟩ := put_word (by omega) K4.flat h5
  obtain ⟨x, y, a1, a2, rfl⟩ := E.bin_some e5
  rw [at_val, from4] at a1; rw [at_val, k4] at a2; cases a1; cases a2
  have k5 := (still K4.flat K5 (q := absorbF.sStep) (by omega) (by omega)).trans k4
  have pos5 := (still K4.flat K5 (q := sPos) (by omega) (by omega)).trans pos4
  have left5 := (still K4.flat K5 (q := sLeft) (by omega) (by omega)).trans left4
  obtain ⟨v6, e6, left6, K6⟩ := put_word (by omega) K5.flat h6
  obtain ⟨x, y, a1, a2, rfl⟩ := E.bin_some e6
  rw [at_val, left5] at a1; rw [at_val, k5] at a2; cases a1; cases a2
  have k6 := (still K5.flat K6 (q := absorbF.sStep) (by omega) (by omega)).trans k5
  have pos6 := (still K5.flat K6 (q := sPos) (by omega) (by omega)).trans pos5
  have from6 := (still K5.flat K6 (q := sFrom) (by omega) (by omega)).trans from5
  obtain ⟨v7, e7, pos7, K7⟩ := put_word (by omega) K6.flat h7
  obtain ⟨x, y, a1, a2, rfl⟩ := E.bin_some e7
  rw [at_val, pos6] at a1; rw [at_val, k6] at a2; cases a1; cases a2
  have from7 := (still K6.flat K7 (q := sFrom) (by omega) (by omega)).trans from6
  have left7 := (still K6.flat K7 (q := sLeft) (by omega) (by omega)).trans left6
  have pos7 : wd m7 sPos = some (.ofNat (msg.length % 136 + k)) := pos7.trans (congrArg some (ofNat_add _ _))
  have left7 : wd m7 sLeft = some (.ofNat (l - k)) := left7.trans (congrArg some (by
    apply UInt64.toNat_inj.mp
    show (UInt64.ofNat l - UInt64.ofNat k).toNat = _
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, lit_toNat (by omega), lit_toNat (by omega)]; omega), lit_toNat (by omega), lit_toNat (by omega), lit_toNat (by omega)]))
  have Kall : Keeps hashWords g m7 := (((K2w.trans K4w).trans (wide K5 (by omega) (by omega))).trans (wide K6 (by omega) (by omega))).trans (wide K7 (by omega) (by omega))
  -- The lanes before the block is permuted, if it is.
  have bl := bytesAt_length g a k
  have o2 := T.open_.keeps K2
  have L7 : ∀ i, i < 25 → lane m7 i = soaked msg i ^^^ added (patch (msg.length % 136) (bytesAt g a k)) i := fun i hi => by
    have far : ∀ {u v : GuestMem} {o : Nat}, Flat u → Keeps [(o, 8)] u v → lanes + 200 ≤ o → lane v i = lane u i := fun Fu K ho => by
      unfold lane; rw [still Fu K (by omega) (by omega)]
    rw [far K6.flat K7 (by omega), far K5.flat K6 (by omega), far K4.flat K5 (by omega), add.lanes_ K2.flat K4.flat o2 (o2.keeps K4) (by rw [bl]; omega) i hi, far F K2 (by omega), T.lanes_ i hi]
  refine ⟨k, kl.1, kl.2.1, ?_⟩
  rcases unless_ok h8 with ⟨t, rfl⟩ | ⟨t, h8⟩
  · -- There is room in the block.
    have lt : msg.length % 136 + k < 136 := by
      obtain ⟨x, y, e1, e2, ne⟩ := ne_held t
      rw [at_val, pos7] at e1; cases e1; cases e2
      have : msg.length % 136 + k ≠ 136 := fun e => ne (by rw [e]; rfl)
      omega
    refine ⟨⟨fun i hi => ?_, ?_, T.open_.keeps Kall⟩, from7, left7, Kall⟩
    · rw [L7 i hi, soaked_more (by rw [bl]; exact lt) i hi]
    · rw [pos7, List.length_append, bl]; congr 2; omega
  · have eq_ : msg.length % 136 + k = 136 := by
      obtain ⟨x, e1, e2⟩ := ne_false t
      rw [at_val, pos7] at e1; cases e2
      have := congrArg UInt64.toNat (Option.some.inj e1)
      rw [lit_toNat (by omega), lit_toNat (by decide)] at this; exact this
    obtain ⟨m8, h8, h9⟩ := Res.bind_ok h8
    obtain ⟨L8, K8⟩ := permute_ok hr K7.flat (called_ok hp h8)
    obtain ⟨v9, e9, pos9, K9⟩ := put_word (by omega) K8.flat h9
    cases e9
    have K8w := wide K8 (by omega) (by omega)
    have Kend := (Kall.trans K8w).trans (wide K9 (by omega) (by omega))
    refine ⟨⟨fun i hi => ?_, ?_, T.open_.keeps Kend⟩, ?_, ?_, Kend⟩
    · have : lane g' i = lane m8 i := by unfold lane; rw [still K8.flat K9 (by omega) (by omega)]
      rw [this, L8 i hi, rounds_are, soaked_full (by rw [bl]; exact eq_) i hi]
      exact perm_congr L7 i hi
    · rw [pos9, List.length_append, bl]
      have : (msg.length + k) % 136 = 0 := by omega
      rw [this]
    · rw [still K8.flat K9 (by omega) (by omega), still K7.flat K8 (by omega) (by omega)]; exact from7
    · rw [still K8.flat K9 (by omega) (by omega), still K7.flat K8 (by omega) (by omega)]; exact left7

/-- The loop, from any point of it. -/
theorem rounds_in {d fR fP : Nat} (hr : fs[fR]? = some roundF) (hp : fs[fP]? = some (permuteF fR)) : ∀ (n : Nat) {l : Nat} {a : UInt64} {msg : List UInt8} {g g' : GuestMem}, Flat g → Took msg g →
    wd g sFrom = some a → wd g sLeft = some (.ofNat l) → 0 < l → a.toNat + l < 2 ^ 63 → Off hashWords a.toNat l →
    (Stm.loop (.all (absorbRound fP)) (Kit.ne (at_ sLeft) 0)).eval S fs n d g = .ok g' → Took (msg ++ bytesAt g a l) g' ∧ Keeps hashWords g g'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, h => by cases h
  | n + 1, l, a, msg, g, g', F, T, from_, left, hl, small, away, h => by
    obtain ⟨m, h1, h2⟩ := Res.bind_ok h
    obtain ⟨k, k0, kl, T1, f1, l1, K1⟩ := round_in hr hp F T from_ left hl small away h1
    have ak : (a + UInt64.ofNat k).toNat = a.toNat + k := add_small (by omega)
    have tv : (Kit.ne (at_ sLeft) 0).val m = some (UInt64.ofNat (l - k) != 0) := by
      show ((at_ sLeft).val m).bind (fun a => some (evalJcc64 .ne a 0)) = _
      rw [at_val, l1]; rfl
    rw [tv] at h2
    split at h2
    · cases h2
    · rename_i e
      have lt : k < l := by
        by_cases c : l - k = 0
        · rw [c] at e; cases e
        · omega
      have away' : Off hashWords (a + UInt64.ofNat k).toNat (l - k) := fun w hw => by have := away w hw; rw [ak]; omega
      obtain ⟨T2, K2⟩ := rounds_in hr hp n K1.flat T1 f1 l1 (by omega) (by rw [ak]; omega) away' h2
      refine ⟨?_, K1.trans K2⟩
      rw [K1.bytes away' (by rw [ak]; omega), List.append_assoc, ← bytes_add, show k + (l - k) = l by omega] at T2
      exact T2
    · rename_i e
      cases h2
      have : k = l := by
        by_cases c : l - k = 0
        · omega
        · have := bne_eq_false_iff_eq.1 (Option.some.inj e)
          have := congrArg UInt64.toNat this
          rw [lit_toNat (by omega)] at this
          exact absurd this c
      subst this
      exact ⟨T1, K1⟩

/-- **The function that takes bytes in takes in those that it is told of**, wherever they are but in its own words. -/
theorem absorb_ok {n d fR fP l : Nat} {a : UInt64} {msg : List UInt8} (hr : fs[fR]? = some roundF) (hp : fs[fP]? = some (permuteF fR)) (F : Flat g) (T : Took msg g)
    (from_ : wd g sFrom = some a) (left : wd g sLeft = some (.ofNat l)) (small : a.toNat + l < 2 ^ 63) (away : Off hashWords a.toNat l)
    (h : (absorbF fP).eval S fs n d g = .ok g') : Took (msg ++ bytesAt g a l) g' ∧ Keeps hashWords g g' := by
  cases n with
  | zero => cases h
  | succ n =>
    rw [absorbF_is] at h
    rcases unless_ok h with ⟨t, rfl⟩ | ⟨t, h⟩
    · obtain ⟨x, e1, e2⟩ := eq_held t
      rw [at_val, left] at e1; cases e2
      have := congrArg UInt64.toNat (Option.some.inj e1)
      rw [lit_toNat (by omega)] at this
      obtain rfl : l = 0 := this
      exact ⟨by rw [show bytesAt g' a 0 = [] from rfl, List.append_nil]; exact T, .refl F⟩
    · have : 0 < l := by
        obtain ⟨x, y, e1, e2, ne⟩ := eq_false t
        rw [at_val, left] at e1; cases e1; cases e2
        exact Nat.pos_of_ne_zero fun e => ne (by rw [e])
      exact rounds_in hr hp (n + 1) F T from_ left this small away h

/-! ### Where it writes, whatever it is given -/

/-- **The function writes its own words alone, and stays in its block**, even where what it takes in is among them. -/
theorem absorb_foot {d fR fP : Nat} (hr : fs[fR]? = some roundF) (hp : fs[fP]? = some (permuteF fR)) {n : Nat} {p : UInt64} (F : Flat g) (pos : wd g sPos = some p) (lt : p.toNat < 136)
    (h : (absorbF fP).eval S fs n d g = .ok g') : Keeps hashWords g g' ∧ ∃ q, wd g' sPos = some q ∧ q.toNat < 136 := by
  have cl : lanes = 12884903088 := rfl
  have cp : sPos = 12884903536 := rfl
  have cf : sFrom = 12884903544 := rfl
  have cL : sLeft = 12884903552 := rfl
  have cs : absorbF.sStep = 12884903560 := rfl
  have wide : ∀ {u v : GuestMem} {o c : Nat}, Keeps [(o, c)] u v → lanes ≤ o → o + c ≤ lanes + 480 → Keeps hashWords u v := fun K h1 h2 =>
    K.widen fun x hx => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hx; dsimp only; omega⟩
  have still : ∀ {u v : GuestMem} {q o c : Nat}, Flat u → Keeps [(o, c)] u v → q < 2 ^ 40 → q + 8 ≤ o ∨ o + c ≤ q → wd v q = wd u q := fun Fu K hq o =>
    K.wd Fu (by omega) fun x hx => by cases List.mem_singleton.1 hx; dsimp only; omega
  have one : ∀ {n : Nat} {p : UInt64} {g g' : GuestMem}, Flat g → wd g sPos = some p → p.toNat < 136 → (Stm.all (absorbRound fP)).eval S fs (n + 1) d g = .ok g' →
      Keeps hashWords g g' ∧ ∃ q, wd g' sPos = some q ∧ q.toNat < 136 := fun {n p g g'} F pos lt h => by
    obtain ⟨m1, h1, h⟩ := all_ok h
    obtain ⟨m2, h2, h⟩ := all_ok h
    obtain ⟨m3, h3, h⟩ := all_ok h
    obtain ⟨m4, h4, h⟩ := all_ok h
    obtain ⟨m5, h5, h⟩ := all_ok h
    obtain ⟨m6, h6, h⟩ := all_ok h
    obtain ⟨m7, h7, h8⟩ := all_ok h
    have pn : p = .ofNat p.toNat := by simp
    obtain ⟨K2, k, hk, room⟩ : Keeps [(lanes + 472, 8)] g m2 ∧ ∃ k, wd m2 absorbF.sStep = some (.ofNat k) ∧ (k = 1 ∨ k = 8 ∧ p.toNat % 8 = 0) := by
      obtain ⟨v, hv, w1_, K1⟩ := put_word (by omega) F h1
      cases hv
      rcases unless_ok h2 with ⟨-, rfl⟩ | ⟨t1, h2⟩
      · exact ⟨K1, 1, w1_, .inl rfl⟩
      · rcases unless_ok h2 with ⟨-, rfl⟩ | ⟨-, h2⟩
        · exact ⟨K1, 1, w1_, .inl rfl⟩
        · obtain ⟨v, hv, w2, K2⟩ := put_word (by omega) K1.flat h2
          cases hv
          refine ⟨K1.trans K2, 8, w2, .inr ⟨rfl, ?_⟩⟩
          obtain ⟨x, e1, e2⟩ := ne_false t1
          cases e2
          obtain ⟨a, b, ha, hb, e⟩ := E.bin_some e1
          rw [at_val, still F K1 (by omega) (by omega), pos, pn] at ha; cases ha; cases hb
          exact small_and7 (by omega) e.symm
    have pos2 : wd m2 sPos = some (.ofNat p.toNat) := (still F K2 (by omega) (by omega)).trans (pos.trans (congrArg some pn))
    have st : ∀ {u v : GuestMem} {w : MemWidth} {e : E}, Flat u → wd u sPos = some (.ofNat p.toNat) → (Stm.st w here 0 e).eval S fs (n + 1) d u = .ok v → Keeps [(lanes + p.toNat, 8)] u v := fun {u v w e} Fu hu h => by
      have h := Res.of_ok h
      simp only [here_val hu, Option.bind_some, Option.bind_eq_some_iff] at h
      obtain ⟨x, -, h⟩ := h
      rw [off_zero, UInt64.add_zero] at h
      refine (store_keeps Fu h).widen fun x hx => ⟨_, List.mem_singleton_self _, ?_⟩
      cases List.mem_singleton.1 hx
      have := size_pos w
      rw [lit_toNat (by omega)]; dsimp only; omega
    have K3 : Keeps [(lanes + p.toNat, 8)] m2 m3 := by
      rcases unless_ok h3 with ⟨-, rfl⟩ | ⟨-, h3⟩
      · exact .refl K2.flat
      · exact st K2.flat pos2 h3
    have pos3 := (still K2.flat K3 (q := sPos) (by omega) (by omega)).trans pos2
    have K4 : Keeps [(lanes + p.toNat, 8)] m3 m4 := by
      rcases unless_ok h4 with ⟨-, rfl⟩ | ⟨-, h4⟩
      · exact .refl K3.flat
      · exact st K3.flat pos3 h4
    obtain ⟨v5, -, -, K5⟩ := put_word (by omega) K4.flat h5
    obtain ⟨v6, -, -, K6⟩ := put_word (by omega) K5.flat h6
    have pos6 : wd m6 sPos = some (.ofNat p.toNat) :=
      (still K5.flat K6 (by omega) (by omega)).trans ((still K4.flat K5 (by omega) (by omega)).trans ((still K3.flat K4 (by omega) (by omega)).trans pos3))
    have k6 : wd m6 absorbF.sStep = some (.ofNat k) :=
      (still K5.flat K6 (by omega) (by omega)).trans ((still K4.flat K5 (by omega) (by omega)).trans ((still K3.flat K4 (by omega) (by omega)).trans ((still K2.flat K3 (by omega) (by omega)).trans hk)))
    obtain ⟨v7, e7, pos7, K7⟩ := put_word (by omega) K6.flat h7
    obtain ⟨x, y, a1, a2, rfl⟩ := E.bin_some e7
    rw [at_val, pos6] at a1; rw [at_val, k6] at a2; cases a1; cases a2
    have pos7 : wd m7 sPos = some (.ofNat (p.toNat + k)) := pos7.trans (congrArg some (ofNat_add _ _))
    have Kall : Keeps hashWords g m7 := (((((wide K2 (by omega) (by omega)).trans (wide K3 (by omega) (by omega))).trans (wide K4 (by omega) (by omega))).trans (wide K5 (by omega) (by omega))).trans
      (wide K6 (by omega) (by omega))).trans (wide K7 (by omega) (by omega))
    rcases unless_ok h8 with ⟨t, rfl⟩ | ⟨-, h8⟩
    · obtain ⟨x, y, e1, e2, ne⟩ := ne_held t
      rw [at_val, pos7] at e1; cases e1; cases e2
      have : p.toNat + k ≠ 136 := fun e => ne (by rw [e]; rfl)
      exact ⟨Kall, _, pos7, by rw [lit_toNat (by omega)]; omega⟩
    · obtain ⟨m8, h8, h9⟩ := Res.bind_ok h8
      obtain ⟨-, K8⟩ := permute_ok hr K7.flat (called_ok hp h8)
      obtain ⟨v9, e9, pos9, K9⟩ := put_word (by omega) K8.flat h9
      cases e9
      exact ⟨(Kall.trans (wide K8 (by omega) (by omega))).trans (wide K9 (by omega) (by omega)), _, pos9, by decide⟩
  have loop : ∀ (n : Nat) {p : UInt64} {g g' : GuestMem}, Flat g → wd g sPos = some p → p.toNat < 136 → (Stm.loop (.all (absorbRound fP)) (Kit.ne (at_ sLeft) 0)).eval S fs n d g = .ok g' →
      Keeps hashWords g g' ∧ ∃ q, wd g' sPos = some q ∧ q.toNat < 136 := fun n => by
    induction n with
    | zero => intro _ _ _ _ _ _ h; cases h
    | succ n ih =>
      intro p g g' F pos lt h
      obtain ⟨m, h1, h2⟩ := Res.bind_ok h
      obtain ⟨K1, q, pq, lq⟩ := one F pos lt h1
      split at h2
      · cases h2
      · obtain ⟨K2, r⟩ := ih K1.flat pq lq h2; exact ⟨K1.trans K2, r⟩
      · cases h2; exact ⟨K1, q, pq, lq⟩
  cases n with
  | zero => cases h
  | succ n =>
    rw [absorbF_is] at h
    rcases unless_ok h with ⟨-, rfl⟩ | ⟨-, h⟩
    · exact ⟨.refl F, p, pos, lt⟩
    · exact loop (n + 1) F pos lt h

/-! ## A framed hash -/

/-- All words that the hash of a framed message writes: its own, a length, and a name of at most 32 bytes. -/
def frameWords : List (Nat × Nat) := [(lanes, 520)]

theorem hash_in_frame (K : Keeps hashWords g m) : Keeps frameWords g m := K.widen fun x hx => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hx; dsimp only; omega⟩

/-- `n` bytes from `a` on, by a call of the function. -/
theorem piece_ok {n d fR fP fA l : Nat} {a k : E} {A : UInt64} {msg : List UInt8} (hr : fs[fR]? = some roundF) (hp : fs[fP]? = some (permuteF fR)) (ha : fs[fA]? = some (absorbF fP)) (F : Flat g)
    (T : Took msg g) (va : a.val g = some A) (vk : ∀ m, Keeps [(sFrom, 8)] g m → k.val m = some (.ofNat l)) (small : A.toNat + l < 2 ^ 63) (away : Off hashWords A.toNat l)
    (h : (absorb fA a k).eval S fs (n + 1) d g = .ok g') : Took (msg ++ bytesAt g A l) g' ∧ Keeps hashWords g g' := by
  have cl : lanes = 12884903088 := rfl
  have cp : sPos = 12884903536 := rfl
  have cf : sFrom = 12884903544 := rfl
  have cL : sLeft = 12884903552 := rfl
  obtain ⟨m2, h12, h3⟩ := Res.bind_ok h
  obtain ⟨m1, h1, h2⟩ := Res.bind_ok h12
  obtain ⟨v1, e1, w1_, K1⟩ := put_word (by omega) F h1
  rw [va] at e1; cases e1
  obtain ⟨v2, e2, w2, K2⟩ := put_word (by omega) K1.flat h2
  rw [vk m1 K1] at e2; cases e2
  have wide : ∀ {u v : GuestMem} {o : Nat}, Keeps [(o, 8)] u v → lanes ≤ o → o + 8 ≤ lanes + 480 → Keeps hashWords u v := fun K h1 h2 =>
    K.widen fun x hx => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hx; dsimp only; omega⟩
  have K := (wide K1 (by omega) (by omega)).trans (wide K2 (by omega) (by omega))
  have T2 : Took msg m2 := by
    refine ⟨fun i hi => ?_, ?_, T.open_.keeps K⟩
    · rw [← T.lanes_ i hi]; unfold lane
      rw [K2.wd K1.flat (by omega) (fun x hx => by cases List.mem_singleton.1 hx; dsimp only; omega), K1.wd F (by omega) (fun x hx => by cases List.mem_singleton.1 hx; dsimp only; omega)]
    · rw [← T.pos, K2.wd K1.flat (by omega) (fun x hx => by cases List.mem_singleton.1 hx; dsimp only; omega), K1.wd F (by omega) (fun x hx => by cases List.mem_singleton.1 hx; dsimp only; omega)]
  have f2 : wd m2 sFrom = some A := (K2.wd K1.flat (by omega) (fun x hx => by cases List.mem_singleton.1 hx; dsimp only; omega)).trans w1_
  obtain ⟨T3, K3⟩ := absorb_ok hr hp K2.flat T2 f2 w2 small away (called_ok ha h3)
  rw [K.bytes away (by omega)] at T3
  exact ⟨T3, K.trans K3⟩

theorem leB_word {p : Nat} {x : UInt64} (F : Flat g) (h : wd g p = some x) : bytesAt g (.ofNat p) 8 = leB 8 x := by rw [bytes_word, wAt_load F h]

/-- A word. -/
theorem word_ok {n d fR fP fA : Nat} {e : E} {x : UInt64} {msg : List UInt8} (hr : fs[fR]? = some roundF) (hp : fs[fP]? = some (permuteF fR)) (ha : fs[fA]? = some (absorbF fP)) (F : Flat g)
    (T : Took msg g) (ve : e.val g = some x) (h : (absorbWord fA e).eval S fs (n + 1) d g = .ok g') : Took (msg ++ leB 8 x) g' ∧ Keeps frameWords g g' := by
  have cl : lanes = 12884903088 := rfl
  have cp : sPos = 12884903536 := rfl
  have cw : sWord = 12884903568 := rfl
  have cf : sFrom = 12884903544 := rfl
  obtain ⟨m1, h1, h2⟩ := Res.bind_ok h
  obtain ⟨v1, e1, w1_, K1⟩ := put_word (by omega) F h1
  rw [ve] at e1; cases e1
  have K1f : Keeps frameWords g m1 := K1.widen fun x hx => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hx; dsimp only; omega⟩
  have T1 : Took msg m1 := by
    refine ⟨fun i hi => ?_, ?_, T.open_.keeps K1⟩
    · rw [← T.lanes_ i hi]; unfold lane
      rw [K1.wd F (by omega) (fun x hx => by cases List.mem_singleton.1 hx; dsimp only; omega)]
    · rw [← T.pos, K1.wd F (by omega) (fun x hx => by cases List.mem_singleton.1 hx; dsimp only; omega)]
  have at' : (UInt64.ofNat sWord).toNat = sWord := lit_toNat (by omega)
  obtain ⟨T2, K2⟩ := piece_ok (l := 8) hr hp ha K1.flat T1 (a := lit sWord) (k := 8) rfl (fun _ _ => rfl) (by omega) (fun w hw => by
    cases List.mem_singleton.1 hw; rw [at']; dsimp only; omega) h2
  rw [leB_word K1.flat w1_] at T2
  exact ⟨T2, K1f.trans (hash_in_frame K2)⟩

/-- A length and as many bytes. -/
def lenBytes (b : List UInt8) : List UInt8 := leB 8 (.ofNat b.length) ++ b

/-- **A part.** -/
theorem part_ok {n d fR fP fA l : Nat} {a k : E} {A : UInt64} {msg : List UInt8} (hr : fs[fR]? = some roundF) (hp : fs[fP]? = some (permuteF fR)) (ha : fs[fA]? = some (absorbF fP)) (F : Flat g)
    (T : Took msg g) (va : ∀ m, Keeps frameWords g m → a.val m = some A) (vk : ∀ m, Keeps frameWords g m → k.val m = some (.ofNat l)) (small : A.toNat + l < 2 ^ 63) (away : Off frameWords A.toNat l)
    (h : (part fA a k).eval S fs (n + 1) d g = .ok g') : Took (msg ++ lenBytes (bytesAt g A l)) g' ∧ Keeps frameWords g g' := by
  obtain ⟨m1, h1, h2⟩ := Res.bind_ok h
  obtain ⟨T1, K1⟩ := word_ok hr hp ha F T (vk g (.refl F)) h1
  have cl : lanes = 12884903088 := rfl
  have cf : sFrom = 12884903544 := rfl
  obtain ⟨T2, K2⟩ := piece_ok hr hp ha K1.flat T1 (va m1 K1) (fun m K => vk m (K1.trans (K.widen fun x hx => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hx; dsimp only; omega⟩))) small
    (fun w hw => by cases List.mem_singleton.1 hw; have := away _ (List.mem_singleton_self _); dsimp only at this ⊢; omega) h2
  rw [K1.bytes away (by omega), List.append_assoc] at T2
  refine ⟨?_, K1.trans (hash_in_frame K2)⟩
  unfold lenBytes
  rw [bytesAt_length]; exact T2

/-! ### The name -/

/-- The words that a name is written as. -/
def textWords (s : String) : List UInt64 :=
  let b := s.toUTF8.data.toList
  (List.range ((b.length + 7) / 8)).map fun i => ((b.drop (8 * i)).take 8).zipIdx.foldl (fun w (x, j) => w ||| x.toUInt64 <<< (.ofNat (8 * j))) 0
/-- The words have its bytes: decided for each name. -/
def textFits (s : String) : Bool := decide (s.toUTF8.data.toList.length = s.utf8ByteSize ∧ s.utf8ByteSize ≤ 32 ∧ 0 < s.utf8ByteSize ∧ (((textWords s).flatMap (leB 8)).take s.utf8ByteSize) = s.toUTF8.data.toList)

theorem words_put {n d : Nat} : ∀ (l : List UInt64) (i : Nat) {g g' : GuestMem} (A : Nat), l ≠ [] → Flat g → A + 8 * (i + l.length) < 2 ^ 40 → 8 * (i + l.length) < 32768 →
    (Stm.all ((l.zipIdx i).map fun x => .st .b8 (lit A) (8 * x.2) (.lit x.1))).eval S fs (n + 1) d g = .ok g' →
    bytesAt g' (.ofNat (A + 8 * i)) (8 * l.length) = l.flatMap (leB 8) ∧ Keeps [(A + 8 * i, 8 * l.length)] g g'
  | [], _, _, _, _, h, _, _, _, _ => absurd rfl h
  | x :: l, i, g, g', A, _, F, s1, s2, h => by
    simp only [List.length_cons] at s1 s2
    have cut : ∃ m, (Stm.st .b8 (lit A) (8 * i) (.lit x)).eval S fs (n + 1) d g = .ok m ∧ ((l = [] ∧ g' = m) ∨ (l ≠ [] ∧ (Stm.all ((l.zipIdx (i + 1)).map fun x => .st .b8 (lit A) (8 * x.2) (.lit x.1))).eval S fs (n + 1) d m = .ok g')) := by
      cases l with
      | nil => exact ⟨g', h, .inl ⟨rfl, rfl⟩⟩
      | cons y l => obtain ⟨m, a, b⟩ := all_ok h; exact ⟨m, a, .inr ⟨by simp, b⟩⟩
    obtain ⟨m, h1, h2⟩ := cut
    obtain ⟨v, hv, w, K⟩ := put_ok F h1
    cases hv
    rw [ofNat_off _ (by omega)] at w K
    rw [lit_toNat (by omega)] at K
    have b1 : bytesAt m (.ofNat (A + 8 * i)) 8 = leB 8 x := leB_word K.flat w
    rcases h2 with ⟨rfl, rfl⟩ | ⟨ne, h2⟩
    · exact ⟨by simpa using b1, K⟩
    · obtain ⟨b2, K2⟩ := words_put l (i + 1) A ne K.flat (by omega) (by omega) h2
      refine ⟨?_, (K.widen fun x hx => ⟨_, List.mem_singleton_self _, ?_⟩).trans (K2.widen fun x hx => ⟨_, List.mem_singleton_self _, ?_⟩)⟩
      · rw [List.length_cons, show 8 * (l.length + 1) = 8 + 8 * l.length by omega, bytes_add, List.flatMap_cons, ofNat_add, show A + 8 * i + 8 = A + 8 * (i + 1) by omega, b2,
          K2.bytes (fun w hw => ?_) (by rw [lit_toNat (by omega)]; omega), b1]
        cases List.mem_singleton.1 hw; rw [lit_toNat (by omega)]; dsimp only; omega
      · cases List.mem_singleton.1 hx; simp only [List.length_cons]; omega
      · cases List.mem_singleton.1 hx; simp only [List.length_cons]; omega

theorem numbered {α : Type} (n : Nat) (f : Nat → UInt64) (h : UInt64 → Nat → α) : (List.range n).map (fun i => h (f i) i) = (((List.range n).map f).zipIdx 0).map fun x => h x.1 x.2 := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_map]
  by_cases c : i < n
  · rw [List.getElem?_range c]; simp
  · rw [List.getElem?_eq_none (by simpa using c)]; rfl

theorem putText_is (A : Nat) (s : String) : putText A s = .all (((textWords s).zipIdx 0).map fun x => .st .b8 (lit A) (8 * x.2) (.lit x.1)) :=
  congrArg Stm.all (numbered ((s.toUTF8.data.toList.length + 7) / 8)
    (fun i => ((s.toUTF8.data.toList.drop (8 * i)).take 8).zipIdx.foldl (fun w (x, j) => w ||| x.toUInt64 <<< (.ofNat (8 * j))) 0) fun x i => Stm.st .b8 (lit A) (8 * i) (.lit x))

/-- **A message begins with its name.** -/
theorem begin_ok {n d fR fP fA : Nat} {label : String} (hr : fs[fR]? = some roundF) (hp : fs[fP]? = some (permuteF fR)) (ha : fs[fA]? = some (absorbF fP)) (F : Flat g) (o : Open_ g)
    (ok : textFits label = true) (h : (begin fA label).eval S fs (n + 1) d g = .ok g') : Took (lenBytes label.toUTF8.data.toList) g' ∧ Keeps frameWords g g' := by
  have cl : lanes = 12884903088 := rfl
  have cp : sPos = 12884903536 := rfl
  have ct : sText = 12884903576 := rfl
  obtain ⟨size_, few, some_, txt⟩ := of_decide_eq_true ok
  have words_ : (textWords label).length = (label.utf8ByteSize + 7) / 8 := by rw [← size_]; simp [textWords]
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h⟩ := all_ok h
  obtain ⟨m4, h4, h5⟩ := all_ok h
  obtain ⟨L1, K1⟩ := clear_ok ((List.range 25).map (0 + ·)) (by decide) (by decide) F h1
  obtain ⟨v, hv, w2, K2⟩ := put_word (by omega) K1.flat h2
  cases hv
  have K1f : Keeps frameWords g m1 := K1.widen fun x hx => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hx; dsimp only; omega⟩
  have K2f : Keeps frameWords m1 m2 := K2.widen fun x hx => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hx; dsimp only; omega⟩
  have T2 : Took [] m2 := by
    refine ⟨fun i hi => ?_, w2, o.keeps (K1f.trans K2f)⟩
    have : lane m2 i = lane m1 i := by unfold lane; rw [K2.wd K1.flat (by omega) (fun x hx => by cases List.mem_singleton.1 hx; dsimp only; omega)]
    rw [this, L1 i hi, ite_eq_left (List.mem_map.2 ⟨i, List.mem_range.2 hi, by omega⟩), soaked_nil]
  obtain ⟨T3, K3⟩ := word_ok hr hp ha K2.flat T2 (x := .ofNat label.utf8ByteSize) rfl h3
  rw [putText_is] at h4
  obtain ⟨b4, K4⟩ := words_put (textWords label) 0 sText (fun e => by rw [e] at words_; simp at words_; omega) K3.flat (by omega) (by omega) h4
  rw [Nat.mul_zero, Nat.add_zero] at b4 K4
  have K4f : Keeps frameWords m3 m4 := K4.widen fun x hx => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hx; dsimp only; omega⟩
  have T4 : Took (leB 8 (.ofNat label.utf8ByteSize)) m4 := by
    refine ⟨fun i hi => ?_, ?_, T3.open_.keeps K4⟩
    · have := T3.lanes_ i hi
      rw [List.nil_append] at this
      rw [← this]; unfold lane
      rw [K4.wd K3.flat (by omega) (fun x hx => by cases List.mem_singleton.1 hx; dsimp only; omega)]
    · have := T3.pos
      rw [List.nil_append] at this
      rw [← this, K4.wd K3.flat (by omega) (fun x hx => by cases List.mem_singleton.1 hx; dsimp only; omega)]
  have at' : (UInt64.ofNat sText).toNat = sText := lit_toNat (by omega)
  obtain ⟨T5, K5⟩ := piece_ok (l := label.utf8ByteSize) hr hp ha K4.flat T4 (a := lit sText) (k := lit label.utf8ByteSize) rfl (fun _ _ => rfl) (by omega) (fun w hw => by
    cases List.mem_singleton.1 hw; rw [at']; dsimp only; omega) h5
  have bytes_ : bytesAt m4 (.ofNat sText) label.utf8ByteSize = label.toUTF8.data.toList := by
    rw [← txt, ← b4]
    unfold bytesAt
    rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
  rw [bytes_] at T5
  refine ⟨?_, (((K1f.trans K2f).trans K3).trans K4f).trans (hash_in_frame K5)⟩
  unfold lenBytes
  rw [size_]; exact T5

/-- **And ends with the digest in the lanes.** -/
theorem finish_ok {n d fR fP : Nat} {msg : List UInt8} (hr : fs[fR]? = some roundF) (hp : fs[fP]? = some (permuteF fR)) (F : Flat g) (T : Took msg g)
    (h : (finish fP).eval S fs (n + 1) d g = .ok g') : (∀ i, i < 25 → lane g' i = state (pad msg) (blocks msg.length) i) ∧ Keeps hashWords g g' := by
  have cl : lanes = 12884903088 := rfl
  have cp : sPos = 12884903536 := rfl
  have p136 : msg.length % 136 < 136 := Nat.mod_lt _ (by decide)
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h3⟩ := all_ok h
  obtain ⟨A1, K1⟩ := byte_in (b := 0x1F) F (by omega) T.pos rfl h1
  obtain ⟨A2, K2⟩ := byte_set (p := 135) (A := lanes) (o := rate - 1) (pl := lit lanes) (b := 0x80) K1.flat (by decide) (by decide) rfl rfl rfl h2
  obtain ⟨L3, K3⟩ := permute_ok hr K2.flat (called_ok hp h3)
  have wide : ∀ {u v : GuestMem} {o c : Nat}, Keeps [(o, c)] u v → lanes ≤ o → o + c ≤ lanes + 480 → Keeps hashWords u v := fun K h1 h2 =>
    K.widen fun x hx => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hx; dsimp only; omega⟩
  have o1 := T.open_.keeps K1
  refine ⟨fun i hi => ?_, ((wide K1 (by omega) (by omega)).trans (wide K2 (by omega) (by omega))).trans (wide K3 (by omega) (by omega))⟩
  rw [L3 i hi, rounds_are, ended msg i hi]
  refine perm_congr (fun j hj => ?_) i hi
  rw [A2.lanes_ K1.flat K2.flat o1 (o1.keeps K2) (by decide) j hj, A1.lanes_ F K1.flat T.open_ o1 (by simp only [List.length_singleton]; omega) j hj, T.lanes_ j hj, BitVec.xor_assoc]
  congr 1
  unfold added
  split
  · rw [← limb_xor]
    refine limb_congr fun q _ _ => ?_
    unfold patch Sponge.ends
    congr 1
    · by_cases c : q = msg.length % 136
      · rw [ite_eq_left (by omega), ite_eq_left c, c, Nat.sub_self]; rfl
      · rw [ite_eq_right c]
        split
        · exact byteAt_out _ (by simp only [List.length_singleton]; omega)
        · rfl
    · by_cases c : q = 135
      · rw [ite_eq_left (by omega), ite_eq_left c, c]; rfl
      · rw [ite_eq_right c]
        split
        · exact byteAt_out _ (by simp only [List.length_singleton]; omega)
        · rfl
  · simp

end
#assert_std_axioms absorb_ok absorb_foot part_ok begin_ok finish_ok
end SolanaLift.Vault.Absorb
