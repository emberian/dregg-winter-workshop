-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Accepted
import SolanaLift.Vault.InputOf

/-!
# From a handler that goes through to a transaction, and one more step of the program's life

`Accepted` says of a handler that it goes through. Here is what becomes of that for who sends the transaction. The runtime lays the named accounts out (`InputOf`), the walk goes through (`Given`), the handler does, and
the file that is deployed ends with success (`Taken`), or for want of units. `one_run` is that; `sent_turn` says that what is left is a `Turn`, the runtime's part of one run; and `one_more` that the accounts
there are afterwards are a `Life` of the program again, in which the vault's books are those of a port that one move of the model led to.

What the run costs is not proved here: that the units given are enough is a premise (`Affords`), which says of one run that it does not end for want of them.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life
open PanZk.Zkvm.HiddenSponge (turbo)

set_option autoImplicit false

/-! ## The walk leaves one memory -/

section
variable {S : Runtime} {g0 g m m' : GuestMem} {c c' D D' l l' : Nat} {A A' L L' : Nat → Nat}

/-- What two walks over one input leave is the same. -/
theorem walks_same (h : Walks S g0 m) (h' : Walks S g0 m') : Keeps [] m m' := by
  obtain ⟨n, u, t, e, v, k, w⟩ := h
  obtain ⟨n', u', t', e', v', k', w'⟩ := h'
  obtain rfl := Stm.eval_one e e'
  cases v.symm.trans v'
  refine ⟨k'.flat, k'.rd.trans k.rd.symm, k'.wr.trans k.wr.symm, fun a _ => ?_⟩
  by_cases i : In [(tagAt, 8)] a.toNat
  · obtain ⟨x, hx, i1, i2⟩ := i
    cases List.mem_singleton.1 hx
    have t0 : tagAt = 12884903064 := rfl
    simp only at i1 i2
    have b : ∀ {q : GuestMem}, Flat q → (at_ tagAt).val q = some t → (memOf q).byte a = (t >>> .ofNat (8 * (a.toNat - tagAt))).toUInt8 := fun {q} F hq => by
      rw [at_val] at hq
      have := word_byte (memOf q).byte (.ofNat tagAt) (k := a.toNat - tagAt) (by omega)
      rw [show wordOf (memOf q).byte (.ofNat tagAt) .b8 = t from (load_some F hq).2.symm, ofNat_add, show tagAt + (a.toNat - tagAt) = a.toNat by omega, UInt64.ofNat_toNat] at this
      exact this.symm
    rw [b k'.flat w', b k.flat w]
  · rw [k'.byte a i, k.byte a i]

theorem Keeps.all (K : Keeps [] m m') (F : Flat m) (w : MemWidth) (p : UInt64) : m'.load w p = m.load w p := K.load F fun _ h => by cases h

/-- And it is of the same accounts and data. -/
theorem began_same (K : Keeps [] m m') (B : Began g0 m c A L D l) (B' : Began g0 m' c' A' L' D' l') : c' = c ∧ D' = D ∧ l' = l ∧ ∀ i, i < c → A' i = A i := by
  have same : ∀ p, wd m' p = wd m p := fun p => K.all B.flat _ _
  have few := B.walked.few; have few' := B'.walked.few
  have hi := B.walked.high; have hi' := B'.walked.high
  have one : ∀ {p a b : Nat}, a < 2 ^ 64 → b < 2 ^ 64 → wd m p = some (.ofNat a) → wd m' p = some (.ofNat b) → b = a := fun ha hb h h' => by
    have := congrArg UInt64.toNat (Option.some.inj (h'.symm.trans ((same _).trans h)))
    rwa [lit_toNat hb, lit_toNat ha] at this
  obtain rfl := one (by omega) (by omega) B.walked.count B'.walked.count
  obtain rfl := one (by omega) (by omega) B.walked.data B'.walked.data
  obtain rfl := one (by omega) (by omega) B.walked.long B'.walked.long
  refine ⟨rfl, rfl, rfl, fun i hi => ?_⟩
  have := B.small hi; have := B'.small hi
  exact one (by omega) (by omega) (B.walked.walk.table i hi) (B'.walked.walk.table i hi)
end

/-! ## One run -/

/-- The run does not end for want of units: `k` steps are enough, and what the machine has at its beginning. -/
def Affords (prog : VerifiedProgram) (h : SyscallHandler) (k : Nat) (vm : VmState) : Prop := ∀ v, runFuel prog h k vm ≠ .halt .outOfCompute v

section
variable {S₀ S : Runtime} {K : List UInt8 → Nat → UInt64} {Q : Asked} {I : Dg} {Vs : Dg → Prop} {W : World} {ns : List Passed} {data : List UInt8} {h : SyscallHandler}

/-- What a handler begins with, when the transaction is `ns` and `data`. -/
abbrev Begins (W : World) (I : Dg) (ns : List Passed) (data : List UInt8) (m : GuestMem) : Prop := Began (inputOf W I ns data) m ns.length (headOf W ns) (lenOf W ns) (dataOf W ns) data.length

/-- **A transaction whose handler goes through ends with success**, and with the handler's memory. -/
theorem one_run {out : Assembled} (b : build = .ok out) (hS : Answers h S) (N : Allowed W ns) (d : data.length < 2 ^ 20) {op : Nat} {s : Stm} (hs : (op, s) ∈ handlers) (hd : data[0]? = some (.ofNat op))
    (goes : ∀ {m : GuestMem}, Begins W I ns data m → Whole m (dataOf W ns) data.length → ∃ g', Thru S 1 s m g' ∧ Ends m g') {vm : VmState} (V : Entry vm) (hm : vm.mem = inputOf W I ns data) {k : Nat} (pays : Affords out.prog h k vm) :
    ∃ v m, Accepts out.prog h k vm v ∧ Ends m v.mem ∧ Walks S vm.mem m ∧ Begins W I ns data m ∧ Whole m (dataOf W ns) data.length ∧ (at_ tagAt).val m = some (.ofNat op) ∧ Thru S 1 s m v.mem := by
  obtain ⟨F, La, Wh, -, bd, rd⟩ := input_laid (I := I) N d
  have small : op < 256 := of_decide_eq_true (List.all_eq_true.mp (show handlers.all (fun x => decide (x.1 < 256)) = true by decide) _ hs)
  have pos : 0 < data.length := (List.getElem?_eq_some_iff.1 hd).1
  have first : (inputOf W I ns data).load .b1 (.ofNat (dataOf W ns)) = some (.ofNat op) := by
    rw [load_word F (w := .b1) fun i hi => rd i (by simp only [size] at hi; omega)]
    have := congrArg (fun l : List UInt8 => l[0]?) bd
    rw [hd] at this
    simp only [bytesAt, List.getElem?_map, List.getElem?_range pos, Option.map_some, Option.some.injEq] at this
    rw [show UInt64.ofNat (dataOf W ns) + UInt64.ofNat 0 = .ofNat (dataOf W ns) by simp] at this
    refine congrArg some ?_
    show ((memOf (inputOf W I ns data)).byte _).toUInt64 = _
    rw [this]
    apply UInt64.toNat_inj.mp
    rw [UInt8.toNat_toUInt64, UInt8.toNat_ofNat', lit_toNat (by omega)]; omega
  obtain ⟨m0, m, r, some_, noted, val, K1, tag, B, Wm⟩ := starts (S := S) F La Wh pos first
  obtain ⟨g', t, E⟩ := goes B Wm
  obtain ⟨n, hn⟩ := r
  have wk : Walks S (inputOf W I ns data) m := ⟨n, m0, _, hn _ (Nat.le_succ _), val, K1, tag⟩
  rcases file_takes b hS V hs (by rw [hm]; exact ⟨n, hn⟩) some_ noted tag t (by rw [at_val] at tag ⊢; exact E.tag _ tag) k with ⟨v, e⟩ | ⟨v, a, rfl⟩
  · exact absurd e (pays v)
  · exact ⟨v, m, a, E, by rw [hm]; exact wk, B, Wm, tag, t⟩

/-- For an input whose handler goes through, the precise remaining cost
condition is equivalent to acceptance by the assembled file at the same fuel. -/
theorem affords_iff_accepts {out : Assembled} (b : build = .ok out) (hS : Answers h S) (N : Allowed W ns) (d : data.length < 2 ^ 20) {op : Nat} {s : Stm} (hs : (op, s) ∈ handlers) (hd : data[0]? = some (.ofNat op))
    (goes : ∀ {m : GuestMem}, Begins W I ns data m → Whole m (dataOf W ns) data.length → ∃ g', Thru S 1 s m g' ∧ Ends m g') {vm : VmState} (V : Entry vm) (hm : vm.mem = inputOf W I ns data) {k : Nat} :
    Affords out.prog h k vm ↔ ∃ v, Accepts out.prog h k vm v := by
  constructor
  · intro pays
    obtain ⟨v, _, ok, _⟩ := one_run b hS N d hs hd goes V hm pays
    exact ⟨v, ok⟩
  · rintro ⟨v, ok⟩ u no
    cases ok.1.symm.trans no

/-! ## The accounts afterwards -/

/-- The account that is laid out for place `i`. -/
theorem slot_of (N : Allowed W ns) {i : Nat} (hi : i < ns.length) : ∃ j x s w, ns[j]? = some (Passed.new x s w) ∧ headOf W ns i = slotAt W ns j := by
  have hs := List.getElem?_eq_getElem hi
  cases e : ns[i] with
  | new x s w => rw [e] at hs; exact ⟨i, x, s, w, hs, by unfold headOf; rw [hs]⟩
  | again j => rw [e] at hs; obtain ⟨-, x, s, w, hj⟩ := N.before _ _ hs; exact ⟨j, x, s, w, hj, by unfold headOf; rw [hs]⟩

/-- An account is as it was after the walk too. -/
theorem AsWas.keeps {g0 m : GuestMem} {a : Nat} {x : Acc} {k : Dg} {s w : Bool} (F : Flat g0) (h : AsWas g0 a x k s w) (Kp : Keeps own_ g0 m) (lo : input ≤ a) (hi : a + aData + x.len + growth < 2 ^ 41) : AsWas m a x k s w := by
  have gr : growth = 10240 := rfl
  have a5 : aData = 88 := rfl
  have i0 : input = 17179869184 := rfl
  have h0 : heap = 12884901888 := rfl
  have ld : ∀ {w' : MemWidth} {o : Nat}, o < 88 → m.load w' (.ofNat (a + o)) = g0.load w' (.ofNat (a + o)) := fun ho => input_same F Kp (by omega) (by omega)
  have by_ : ∀ {o : Nat}, o < aData + x.len + growth → (memOf m).byte (.ofNat (a + o)) = (memOf g0).byte (.ofNat (a + o)) := fun {o} ho => Kp.byte _ fun ⟨y, hy, q1, q2⟩ => by
    cases List.mem_singleton.1 hy; rw [lit_toNat (by omega)] at q1 q2; simp only at q2; omega
  refine ⟨(ld (o := 0) (by decide)).trans h.first, (ld (by decide)).trans h.signs, (ld (by decide)).trans h.writes, ?_, fun o h1 h2 => ?_, fun o h1 h2 => (by_ (by omega)).trans (h.zero o h1 h2)⟩
  · rw [Kp.dg (fun y hy => by cases List.mem_singleton.1 hy; rw [lit_toNat (by have : aKey = 8 := rfl; omega)]; simp only; omega) (by rw [lit_toNat (by have : aKey = 8 := rfl; omega)]; have : aKey = 8 := rfl; omega)]; exact h.key
  · obtain ⟨e1, e2⟩ := h.same o h1 h2
    exact ⟨(by_ (by omega)).trans e1, by rw [Kp.rd]; exact e2⟩

/-- **What is in place `i`** when the handler begins. -/
theorem began_shows (N : Allowed W ns) (d : data.length < 2 ^ 20) {m : GuestMem} (B : Begins W I ns data m) {i : Nat} (hi : i < ns.length) :
    ∃ j x s w, ns[j]? = some (Passed.new x s w) ∧ headOf W ns i = slotAt W ns j ∧ keyOf_ m (headOf W ns) i = x ∧ AsWas m (headOf W ns i) (W x) x s w ∧ Full (W x) := by
  obtain ⟨F, -⟩ := input_laid (I := I) N d
  obtain ⟨j, x, s, w, hj, e⟩ := slot_of N hi
  have fu := N.full _ _ _ _ hj
  have hjl : j < ns.length := (List.getElem?_eq_some_iff.1 hj).1
  have ej : headOf W ns j = slotAt W ns j := by unfold headOf; rw [hj]
  have lj : lenOf W ns j = (W x).len := by unfold lenOf; rw [hj]
  have small := B.small hjl
  rw [ej, lj] at small
  have sh := (input_shows (I := I) N d hj).keeps F B.kept small.1 (by omega)
  exact ⟨j, x, s, w, hj, e, by unfold keyOf_; rw [e]; exact sh.key, by rw [e]; exact sh, fu⟩

open Classical in
/-- **All accounts after the run** that ends with the memory `g'`: those of the transaction are as the program left them, and all others as they were. -/
noncomputable def afterOf (W : World) (ns : List Passed) (g' : GuestMem) : World := fun k => if h : ∃ (j : Nat) (s w : Bool), ns[j]? = some (Passed.new k s w) then ⟨g', slotAt W ns h.choose⟩ else W k

theorem after_at (N : Allowed W ns) {g' : GuestMem} {j : Nat} {k : Dg} {s w : Bool} (hj : ns[j]? = some (Passed.new k s w)) : afterOf W ns g' k = ⟨g', slotAt W ns j⟩ := by
  have h : ∃ (j : Nat) (s w : Bool), ns[j]? = some (Passed.new k s w) := ⟨j, s, w, hj⟩
  unfold afterOf
  rw [dite_eq_left h]
  obtain ⟨s', w', e⟩ := h.choose_spec
  rw [N.once _ _ _ _ _ _ _ e hj]
theorem after_not {g' : GuestMem} {k : Dg} (h : ∀ (j : Nat) s w, ns[j]? ≠ some (Passed.new k s w)) : afterOf W ns g' k = W k := by
  unfold afterOf; rw [dite_eq_right fun ⟨j, s, w, e⟩ => h j s w e]

theorem place_low (j : Nat) : input ≤ slotAt W ns j := by unfold slotAt; omega

/-- **An account of the transaction can be read whole afterwards**, if it grew by no more than the runtime left room for. -/
theorem full_after (N : Allowed W ns) (d : data.length < 2 ^ 20) {m g' : GuestMem} (B : Begins W I ns data m) (E : Ends m g') {j : Nat} {x : Dg} {s w : Bool} (hj : ns[j]? = some (Passed.new x s w))
    (grew : (afterOf W ns g' x).len ≤ (W x).len + growth) (most : (afterOf W ns g' x).len ≤ maxLen) : Full (afterOf W ns g' x) := by
  rw [after_at N hj] at grew most ⊢
  have hjl : j < ns.length := (List.getElem?_eq_some_iff.1 hj).1
  have small := B.small hjl
  rw [show headOf W ns j = slotAt W ns j by unfold headOf; rw [hj], show lenOf W ns j = (W x).len by unfold lenOf; rw [hj]] at small
  have a1 : aOwner = 40 := rfl
  have a5 : aData = 88 := rfl
  have i0 : input = 17179869184 := rfl
  refine ⟨E.flat, ⟨small.1, by dsimp only; omega⟩, most, ?_⟩
  unfold Readable; rw [E.rd]
  obtain ⟨-, -, Wh, -⟩ := input_laid (I := I) N d
  obtain ⟨F0, -⟩ := input_laid (I := I) N d
  obtain ⟨y, hy⟩ := B.kept.there F0 Wh.input
  exact below_readable B.flat hy (by omega) (by dsimp only at grew ⊢; omega) (.inl (by dsimp only; omega))

/-- The ledger's hash was asked of whatever this input can open. -/
def Heard (S : Runtime) (Q : Asked) (g0 : GuestMem) : Prop :=
  ∀ m, Walks S g0 m → ∀ o p y, input ≤ o → o < 2 ^ 41 → input ≤ p → wd m p = some y → ∀ b ∈ openBlocks m o y.toNat, Q b.1 b.2

/-- **What the runtime does for the run is a `Turn`.** Of the premises: nobody signs for the address of a vault or a record; `made`, that an account which the run made at the address of a record has that record's
name, is asked of the instructions that make one (`none_made` for the others). -/
theorem sent_turn (N : Allowed W ns) (d : data.length < 2 ^ 20) (sw : ∀ k, Sound (W k)) {g' : GuestMem} (F' : Flat g') {m₀ : GuestMem} (w0 : Walks S (inputOf W I ns data) m₀) (B0 : Begins W I ns data m₀)
    (signs : ∀ (j : Nat) k w, ns[j]? = some (Passed.new k true w) → Nowhere S₀ Q I Vs k) (heard : Heard S Q (inputOf W I ns data))
    (made : ∀ {m u : GuestMem}, Begins W I ns data m → Whole m (dataOf W ns) data.length → Walks S (inputOf W I ns data) m → Leaves_ S m u → ∀ i, i < ns.length → (Acc.mk m (headOf W ns i)).nobodys → (Acc.mk u (headOf W ns i)).own I →
      ∀ V, Vs V → ∀ {t : Kind} {n : Nat}, At S₀ Q I V t n (keyOf_ m (headOf W ns) i) → (Acc.mk u (headOf W ns i)).w 0 = some (Kit.word t.tag))
    (cert : ∀ {m : GuestMem}, Walks S (inputOf W I ns data) m → Begins W I ns data m → (at_ tagAt).val m = some (.ofNat Settle.opSettle) → Settle.HeaderSays K m ns.length (headOf W ns) (dataOf W ns))
    {m : GuestMem} {c D l : Nat} {A L : Nat → Nat} (wk : Walks S (inputOf W I ns data) m) (B : Began (inputOf W I ns data) m c A L D l) : Turn S₀ S K I Vs Q W (afterOf W ns g') m g' c A D l := by
  obtain ⟨F, -, Wh, prog, -, -⟩ := input_laid (I := I) N d
  have Km := walks_same w0 wk
  obtain ⟨rfl, rfl, rfl, eA⟩ := began_same Km B0 B
  -- It begins with the accounts at the same places.
  have B1 : Begins W I ns data m := by
    have k0 := B0.walked
    have ld : ∀ p, wd m p = wd m₀ p := fun p => Km.all B0.flat _ _
    refine ⟨B.flat, ⟨k0.few, (ld _).trans k0.count, ⟨fun i hi => (ld _).trans (k0.walk.table i hi), k0.walk.low, fun i hi => (ld _).trans (k0.walk.len i hi), k0.walk.most, k0.walk.top, k0.walk.apart⟩,
      (ld _).trans k0.data, (ld _).trans k0.long, k0.most, (ld _).trans k0.prog, k0.low, k0.high⟩, B.kept⟩
  have key : ∀ i, i < ns.length → keyOf_ m A i = keyOf_ m (headOf W ns) i := fun i hi => by unfold keyOf_; rw [eA i hi]
  have h0 : heap = 12884901888 := rfl
  have i0 : input = 17179869184 := rfl
  have lowD := B1.walked.low; have highD := B1.walked.high
  have Wm : Whole m (dataOf W ns) data.length := ⟨B.kept.there F Wh.heap, B.kept.there F Wh.input⟩
  refine ⟨?_, Wm, fun i j hi hj e => ?_, fun i hi => ?_, fun i hi lt x hx => ?_, fun u lv i hi no own V hV t n a => ?_, fun i hi s hs ne => ?_, heard m wk, fun i hi => ?_, fun k no => ?_, fun k => ?_, fun t => ?_⟩
  · -- The program's address.
    have : progOf m (dataOf W ns) data.length = progOf (inputOf W I ns data) (dataOf W ns) data.length := B.kept.dg (fun y hy => by cases List.mem_singleton.1 hy; rw [lit_toNat (by omega)]; simp only; omega) (by rw [lit_toNat (by omega)]; omega)
    rw [this]; exact prog
  · rw [key i hi, key j hj] at e
    obtain ⟨i', x, s, w, h1, h2, h3, -⟩ := began_shows N d B1 hi
    obtain ⟨j', x', s', w', h1', h2', h3', -⟩ := began_shows N d B1 hj
    obtain rfl : x = x' := h3.symm.trans (e.trans h3')
    rw [eA i hi, eA j hj, h2, h2', N.once _ _ _ _ _ _ _ h1 h1']
  · obtain ⟨j, x, s, w, h1, h2, h3, sh, fu⟩ := began_shows N d B1 hi
    rw [key i hi, h3, eA i hi]
    exact sh.like B.flat fu
  · obtain ⟨j, x', s, w, h1, h2, h3, sh, fu⟩ := began_shows N d B1 hi
    rw [eA i hi] at lt hx
    obtain ⟨lk, -⟩ := sh.like B.flat fu
    rw [lk.len_] at lt
    have a5 : aData = 88 := rfl
    have z := sh.zero (aData + 7) (by omega) (by have : growth = 10240 := rfl; omega)
    have e := (load_some B.flat (show m.load .b8 (.ofNat (headOf W ns i + (aData + 0))) = some x from hx)).2
    rw [e, word_nat]
    have z' : (memOf m).byte (.ofNat (headOf W ns i + (aData + 0)) + 7) = 0 := by
      rw [show (7 : UInt64) = .ofNat 7 from rfl, ofNat_add, show headOf W ns i + (aData + 0) + 7 = headOf W ns i + (aData + 7) by omega]; exact z
    rw [z', show (0 : UInt8).toNat = 0 from rfl]
    have := ((memOf m).byte (.ofNat (headOf W ns i + (aData + 0)))).toNat_lt; have := ((memOf m).byte (.ofNat (headOf W ns i + (aData + 0)) + 1)).toNat_lt
    have := ((memOf m).byte (.ofNat (headOf W ns i + (aData + 0)) + 2)).toNat_lt; have := ((memOf m).byte (.ofNat (headOf W ns i + (aData + 0)) + 3)).toNat_lt
    have := ((memOf m).byte (.ofNat (headOf W ns i + (aData + 0)) + 4)).toNat_lt; have := ((memOf m).byte (.ofNat (headOf W ns i + (aData + 0)) + 5)).toNat_lt
    have := ((memOf m).byte (.ofNat (headOf W ns i + (aData + 0)) + 6)).toNat_lt
    omega
  · rw [eA i hi] at no own ⊢
    rw [key i hi] at a
    exact made B1 Wm wk lv i hi no own V hV a
  · obtain ⟨j, x, s', w, h1, h2, h3, sh, fu⟩ := began_shows N d B1 hi
    rw [key i hi, h3]
    rw [eA i hi] at hs
    have := hs.symm.trans sh.signs
    cases s' with
    | true => exact signs j x w h1
    | false => exact absurd (Option.some.inj this) ne
  · obtain ⟨j, x, s, w, h1, h2, h3, -⟩ := began_shows N d B1 hi
    rw [key i hi, h3, eA i hi, h2]; exact after_at N h1
  · refine after_not fun j s w e => ?_
    have hj : j < ns.length := (List.getElem?_eq_some_iff.1 e).1
    obtain ⟨j', x, s', w', h1, h2, h3, -⟩ := began_shows N d B1 hj
    have e1 : headOf W ns j = slotAt W ns j := by unfold headOf; rw [e]
    obtain ⟨F0, -⟩ := input_laid (I := I) N d
    have small := B1.small hj
    rw [e1, show lenOf W ns j = (W k).len by unfold lenOf; rw [e]] at small
    have sh := (input_shows (I := I) N d e).keeps F0 B1.kept small.1 (by omega)
    exact no j hj (by rw [key j hj]; unfold keyOf_; rw [e1]; exact sh.key.symm)
  · by_cases h : ∃ (j : Nat) (s w : Bool), ns[j]? = some (Passed.new k s w)
    · obtain ⟨j, s, w, e⟩ := h
      rw [after_at N e]
      have hj : j < ns.length := (List.getElem?_eq_some_iff.1 e).1
      have small := B1.small hj
      rw [show headOf W ns j = slotAt W ns j by unfold headOf; rw [e]] at small
      exact ⟨F', small.1, by show slotAt W ns j < _; omega⟩
    · rw [after_not fun j s w e => h ⟨j, s, w, e⟩]; exact sw k
  · intro c7 z
    rw [eA 1 (by omega)] at z ⊢
    exact cert wk B1 t c7 z

/-- Where each account that nobody has is at no address of a vault's or of its records', the run made none there. -/
theorem none_made (N : Allowed W ns) (d : data.length < 2 ^ 20) (free : ∀ (j : Nat) k s w, ns[j]? = some (Passed.new k s w) → (W k).nobodys → Nowhere S₀ Q I Vs k) {m u : GuestMem} (B : Begins W I ns data m) {i : Nat} (hi : i < ns.length)
    (no : (Acc.mk m (headOf W ns i)).nobodys) {V : Dg} (hV : Vs V) {t : Kind} {n : Nat} (a : At S₀ Q I V t n (keyOf_ m (headOf W ns) i)) : (Acc.mk u (headOf W ns i)).w 0 = some (Kit.word t.tag) := by
  obtain ⟨j, x, s, w, h1, h2, h3, sh, fu⟩ := began_shows N d B hi
  rw [h3] at a
  exact absurd a ((free j x s w h1 ((sh.like B.flat fu).1.nobodys_.1 no) V hV).2 t n)

/-! ## One more step of a life -/

/-- What is known of the books that the handler `s` leaves, in a transaction of `len` accounts: right, or `C` is so of what the run was given. -/
def KeptOr (len : Nat) (C : GuestMem → Nat → (Nat → Nat) → Nat → List (List Exit) → Prop) (N : Native Unit) (vault : Dg) (S : Runtime) (K : List UInt8 → Nat → UInt64) (Q : Asked) (v : Nat) (s : Stm) : Prop :=
  ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}, c = len → Began g0 g c A L D l → s.eval S statements (n + 1) 1 g = .ok g' → Setting S Q g g' c A D l v → progOf g D l ≠ Dg.zero →
    (∀ i, i < c → (Acc.mk g (A i)).own (progOf g D l) → (Acc.mk g (A i)).w 0 = some Settle.checkTag → WasTold K ⟨g, A i⟩) →
  ∀ {P : Port} {Bs : List (List Exit)} {rent more slot now : Nat}, slot ≤ now → Tells S now → Since turbo Q N vault slot (Settle.patient P more) → Mine P → Slots S P → Held P rent g (A v) → Seat more P Bs g (A v) → Right S K Q g g c A D l v P Bs →
    C g c A D Bs ∨ ∃ P' Bs' ps, (P' = P ∨ Acts turbo Q N vault now (Settle.patient P more) ps (Settle.patient P' more)) ∧ Mine P' ∧ Held P' rent g' (A v) ∧ Seat more P' Bs' g' (A v) ∧ TagSame g g' ∧ Right S K Q g g' c A D l v P' Bs' ∧
      Beside S K Q g c A D l v P P' Bs Bs' ∧ Foot S Q (WasTold K) g g' c A D l v

theorem _root_.SolanaLift.Vault.Sure.or {N : Native Unit} {vault : Dg} {v len : Nat} {s : Stm} (h : Sure turbo N vault S (WasTold K) K Q v s) : KeptOr len (fun _ _ _ _ _ => False) N vault S K Q v s := by
  intro _ _ _ _ _ _ _ _ _ _ b1 b2 b3 b4 b5 _ _ _ _ _ _ c1 c2 c3 c4 c5 c6 c7 c8
  exact .inr (h b1 b2 b3 b4 b5 c1 c2 c3 c4 c5 c6 c7 c8)
theorem _root_.SolanaLift.Vault.Kept.or {N : Native Unit} {vault : Dg} {v len : Nat} {s : Stm} (h : Kept turbo N vault S (WasTold K) K Q v s) : KeptOr len (fun g c A D Bs => Clash K g c A D v Bs) N vault S K Q v s := by
  intro _ _ _ _ _ _ _ _ _ _ b1 b2 b3 b4 b5 _ _ _ _ _ _ c1 c2 c3 c4 c5 c6 c7 c8
  exact h b1 b2 b3 b4 b5 c1 c2 c3 c4 c5 c6 c7 c8

/-- Lift a handler-specific step to the same port and batch list in the new
world. The caller shows both that the step is legal and that the handler
actually produces it on the transaction's input. -/
theorem one_more_using {out : Assembled} (b : build = .ok out) (names : Names S₀ Q I Vs) {Nt : Native Unit} {rs : List Past_} {clock now : Nat} (life : Life S₀ K Q I Vs out rs clock W)
    (st : Stands S₀ (WasTold K) K Q Nt I Vs rs.length clock W) (on : clock ≤ now) (host : Host S₀ S K I h now) (N : Allowed W ns) (d : data.length < 2 ^ 20)
    {op v : Nat} {s : Stm} (hs : (op, s) ∈ handlers) (ne : op = Settle.opSettle → ns.length ≠ 7) (hd : data[0]? = some (.ofNat op)) {V : Dg} {s' w' : Bool} (here : ns[v]? = some (Passed.new V s' w')) (iv : IsVault (W V) I)
    {C : GuestMem → Nat → (Nat → Nat) → Nat → List (List Exit) → Prop}
    (signs : ∀ (j : Nat) k w, ns[j]? = some (Passed.new k true w) → Nowhere S₀ Q I Vs k) (heard : Heard S Q (inputOf W I ns data))
    (made : ∀ {m u : GuestMem}, Begins W I ns data m → Whole m (dataOf W ns) data.length → Walks S (inputOf W I ns data) m → Leaves_ S m u → ∀ i, i < ns.length → (Acc.mk m (headOf W ns i)).nobodys → (Acc.mk u (headOf W ns i)).own I →
      ∀ V, Vs V → ∀ {t : Kind} {n : Nat}, At S₀ Q I V t n (keyOf_ m (headOf W ns) i) → (Acc.mk u (headOf W ns i)).w 0 = some (Kit.word t.tag))
    (goes : ∀ {m : GuestMem}, Begins W I ns data m → Whole m (dataOf W ns) data.length → ∃ g', Thru S 1 s m g' ∧ Ends m g') {vm : VmState} (E : Entry vm) (hm : vm.mem = inputOf W I ns data) {k : Nat} (pays : Affords out.prog h k vm)
    {P : Port} {Bs : List (List Exit)} {rent more slot : Nat} (le : slot ≤ clock) (since : Since turbo Q Nt V slot (Settle.patient P more)) (early : Early rs.length clock P) (bk : BooksOf S₀ K Q I W V P Bs rent more)
    (step : GuestMem → Port → List (List Exit) → List (Dg × Nat) → Prop)
    (legal : ∀ {m P' Bs' ps}, step m P' Bs' ps → P' = P ∨ Acts turbo Q Nt V now (Settle.patient P more) ps (Settle.patient P' more))
    (kept : ∀ {m u : GuestMem} {n r : Nat}, Begins W I ns data m → s.eval S statements (n + 1) 1 m = .ok u →
      let A := headOf W ns
      let D := dataOf W ns
      Setting S Q m u ns.length A D data.length v → progOf m D data.length ≠ Dg.zero →
      (∀ i, i < ns.length → (Acc.mk m (A i)).own (progOf m D data.length) → (Acc.mk m (A i)).w 0 = some Settle.checkTag → WasTold K ⟨m, A i⟩) →
      Held P r m (A v) → Seat more P Bs m (A v) → Right S K Q m m ns.length A D data.length v P Bs →
      C m ns.length A D Bs ∨ ∃ P' Bs' ps, step m P' Bs' ps ∧ Mine P' ∧ Held P' r u (A v) ∧ Seat more P' Bs' u (A v) ∧
        TagSame m u ∧ Right S K Q m u ns.length A D data.length v P' Bs' ∧ Beside S K Q m ns.length A D data.length v P P' Bs Bs' ∧
        Foot S Q (WasTold K) m u ns.length A D data.length v) :
    ∃ g' m, Begins W I ns data m ∧ Whole m (dataOf W ns) data.length ∧ Thru S 1 s m g' ∧ Ends m g' ∧
      (C m ns.length (headOf W ns) (dataOf W ns) Bs ∨ Life S₀ K Q I Vs out (⟨W, afterOf W ns g', now, S, inputOf W I ns data⟩ :: rs) now (afterOf W ns g') ∧ Stands S₀ (WasTold K) K Q Nt I Vs (rs.length + 1) now (afterOf W ns g') ∧ IsVault (afterOf W ns g' V) I ∧
        ∃ P' Bs' rent' ps, step m P' Bs' ps ∧ BooksOf S₀ K Q I (afterOf W ns g') V P' Bs' rent' more ∧
          ∃ slot', slot' ≤ now ∧ Since turbo Q Nt V slot' (Settle.patient P' more) ∧ Early (rs.length + 1) now P') := by
  obtain ⟨F, -⟩ := input_laid (I := I) N d
  obtain ⟨u, m, acc, En, wk, B, Wm, tag, r⟩ := one_run b host.answers N d hs hd goes E hm pays
  rw [hm] at wk
  have hvl : v < ns.length := (List.getElem?_eq_some_iff.1 here).1
  have small : op < 256 := of_decide_eq_true (List.all_eq_true.mp (show handlers.all (fun x => decide (x.1 < 256)) = true by decide) _ hs)
  have cert : ∀ {m' : GuestMem}, Begins W I ns data m' → Walks S (inputOf W I ns data) m' → (at_ tagAt).val m' = some (.ofNat Settle.opSettle) → op = Settle.opSettle := fun {m'} B' wk' t => by
    rw [at_val, show wd m' tagAt = wd m tagAt from (walks_same wk wk').all B.flat _ _] at t
    rw [at_val] at tag
    have e := congrArg UInt64.toNat (Option.some.inj (tag.symm.trans t))
    rw [lit_toNat (by omega), lit_toNat (by decide)] at e
    exact e
  have turn : ∀ {m' : GuestMem} {c D l : Nat} {A L : Nat → Nat}, Walks S (inputOf W I ns data) m' → Began (inputOf W I ns data) m' c A L D l → Turn S₀ S K I Vs Q W (afterOf W ns u.mem) m' u.mem c A D l := fun wk' B' =>
    sent_turn N d st.sound En.flat wk B signs heard made (fun wk'' B'' t c7 _ => absurd c7 (ne (cert B'' wk'' t))) wk' B'
  have tn := turn wk B
  have eI := tn.prog
  have nz := names.prog
  have key : keyOf_ m (headOf W ns) v = V := by
    have e1 : headOf W ns v = slotAt W ns v := by unfold headOf; rw [here]
    have small' := B.small hvl
    rw [e1, show lenOf W ns v = (W V).len by unfold lenOf; rw [here]] at small'
    have sh := (input_shows (I := I) N d here).keeps F B.kept small'.1 (by omega)
    unfold keyOf_; rw [e1]; exact sh.key
  obtain ⟨n, hr⟩ := r
  have r1 : s.eval S statements (n + 1) 1 m = .ok u.mem := hr _ (Nat.le_succ _)
  have lv : Leaves_ S m u.mem := ⟨(op, s), hs, tag, n, r1⟩
  have hV := st.begun V iv
  -- Its books, as the run finds them.
  obtain ⟨lk, lam⟩ := tn.given_ v hvl
  rw [key] at lk lam
  obtain ⟨z, hz, -⟩ := bk.held.lamports
  obtain ⟨rent1, le1, held⟩ := bk.held.like (st.sound _) (began_sound B hvl) lk iv.len ⟨z, z, hz, lam.trans hz, Nat.le_refl _⟩
  have seat := bk.seat.like lk iv.len
  have dv := host.derives
  have right := tn.right B st.sound dv key bk
  have set : Setting S Q m u.mem ns.length (headOf W ns) (dataOf W ns) data.length v :=
    { whole := Wm, keys := tn.keys
      addresses := by rw [eI, key]; exact ⟨fun a b => names.one hV ((at_iff dv).1 a) ((at_iff dv).1 b), fun a b => (names.two hV hV ((at_iff dv).1 a) ((at_iff dv).1 b)).2⟩
      made := by rw [eI, key]; exact fun i hi no own _ _ a => tn.made u.mem lv i hi no own _ hV ((at_iff dv).1 a)
      asked := tn.asked
      signs := by rw [eI, key]; exact fun i hi s h1 h2 _ _ a => (tn.signs i hi s h1 h2 _ hV).2 _ _ ((at_iff dv).1 a) }
  have tx : ∀ i, i < ns.length → (Acc.mk m (headOf W ns i)).own (progOf m (dataOf W ns) data.length) → (Acc.mk m (headOf W ns i)).w 0 = some Settle.checkTag → WasTold K ⟨m, headOf W ns i⟩ := fun i hi o w => tn.had st checks_told.like hi (eI ▸ o) w
  have all := kept B r1 set (by rw [eI]; exact nz) tx held seat right
  -- Every vault there is afterwards was one before.
  have back : (∀ i, i < ns.length → Did S Q (WasTold K) I V (keyOf_ m (headOf W ns) i) ⟨m, headOf W ns i⟩ ⟨u.mem, headOf W ns i⟩) → ∀ k, IsVault (afterOf W ns u.mem k) I → Vs k := fun foot k iv' => by
    by_cases q : ∃ i, i < ns.length ∧ k = keyOf_ m (headOf W ns) i
    · obtain ⟨i, hi, rfl⟩ := q
      obtain ⟨lk, -⟩ := tn.given_ i hi
      rw [tn.after i hi] at iv'
      have apart : (0 : UInt64) ≠ vaultTag_ ∧ Settle.checkTag ≠ vaultTag_ := by decide +kernel
      have is_ : ∀ {q}, (Acc.mk u.mem (headOf W ns i)).w 0 = some q → q = vaultTag_ := fun e => Option.some.inj (e.symm.trans iv'.tag)
      have here_ : AtName S Q I V (keyOf_ m (headOf W ns) i) vaultTag_ → Vs (keyOf_ m (headOf W ns) i) := fun a => by rw [a.vault rfl]; exact hV
      have len_ : (Acc.mk u.mem (headOf W ns i)).len ≠ 0 := by rw [iv'.len]; decide
      cases foot i hi with
      | left like more => exact st.begun _ ((iv'.like like.symm).like lk.symm)
      | kept q own tag here told after =>
        rcases after with ⟨-, no⟩ | ⟨-, w, -⟩
        · exact absurd iv'.own (no.not_own nz)
        · cases is_ w; exact here_ here
      | made q no own tag here other paid => cases is_ tag; exact here_ here
      | given signed none_ => exact absurd none_ len_
      | back own none_ after =>
        rcases after with no | z
        · exact absurd iv'.own (no.not_own nz)
        · exact absurd z len_
      | check own zero own' tag told => exact absurd (is_ tag) apart.2
      | claims by_ own was after =>
        rcases after with no | ⟨-, z⟩
        · exact absurd iv'.own (no.not_own nz)
        · exact absurd (is_ z) claims_apart.1
      | others no some_ still => exact absurd iv'.own still
    · rw [tn.rest k fun i hi e => q ⟨i, hi, e⟩] at iv'; exact st.begun k iv'
  refine ⟨u.mem, m, B, Wm, ⟨n, hr⟩, En, ?_⟩
  rcases all with clash | ⟨P', Bs', ps, took, mine, held', seat', -, right', beside, foot⟩
  · exact .inl clash
  have next : Life S₀ K Q I Vs out (⟨W, afterOf W ns u.mem, now, S, inputOf W I ns data⟩ :: rs) now (afterOf W ns u.mem) := by
    have := Life.ran life on host E (by rw [hm]; exact F) acc (by rw [hm]; exact fun a b => turn a b) (back fun i hi => by have := foot i hi; rwa [eI, key] at this)
    rwa [hm] at this
  have books : BooksOf S₀ K Q I (afterOf W ns u.mem) V P' Bs' rent1 more := by
    refine ⟨?_, ?_, fun k => ?_, mine, Nat.lt_of_lt_of_le bk.rich le1⟩
    · have := tn.after v hvl; rw [key] at this; rw [this]; exact held'
    · have := tn.after v hvl; rw [key] at this; rw [this]; exact seat'
    · by_cases q : ∃ i, i < ns.length ∧ k = keyOf_ m (headOf W ns) i
      · obtain ⟨i, hi, rfl⟩ := q
        have := right' i hi
        rw [eI, key] at this
        rw [tn.after i hi]; exact (rec_iff dv).1 this
      · have q : ∀ i, i < ns.length → k ≠ keyOf_ m (headOf W ns) i := fun i hi e => q ⟨i, hi, e⟩
        have := beside k (W k) q (by rw [eI, key]; exact (rec_iff dv).2 (bk.recs k))
        rw [eI, key] at this
        rw [tn.rest k q]; exact (rec_iff dv).1 this
  have goes_on : ∃ slot', slot' ≤ now ∧ Since turbo Q Nt V slot' (Settle.patient P' more) ∧ Early (rs.length + 1) now P' := by
    rcases legal took with rfl | act
    · exact ⟨slot, Nat.le_trans le on, since, early.later on⟩
    · exact ⟨now, Nat.le_refl _, .then_ now (Nat.le_trans le on) since act, early.acts on act⟩
  -- And all that is so at each moment is so again.
  have foot' : ∀ i, i < ns.length → Did S Q (WasTold K) I V (keyOf_ m (headOf W ns) i) ⟨m, headOf W ns i⟩ ⟨u.mem, headOf W ns i⟩ := fun i hi => by have := foot i hi; rwa [eI, key] at this
  have stays : IsVault (afterOf W ns u.mem V) I := by
    have we := tn.after v hvl
    rw [key] at we
    rw [we]
    have := foot' v hvl
    rw [key] at this
    exact vault_stays nz this (iv.like lk) fun s h1 h2 => by have := (tn.signs v hvl s h1 h2 _ hV).1; rw [key] at this; exact this rfl
  have still : Stands S₀ (WasTold K) K Q Nt I Vs (rs.length + 1) now (afterOf W ns u.mem) := by
    refine st.next on tn.sound (back foot') (· = V) (fun U hU ne' k => tn.spares B lv nz st.sound hU (fun i hi => ⟨S, _, foot' i hi, fun u a => ⟨fun t n e => ?_, fun e => ?_⟩⟩) k) (fun U e => ?_)
      (fun k => tn.told st checks_told.like nz (fun i hi => ⟨S, _, foot' i hi⟩) k) (tn.paid lv st nz host.price fun i hi => ⟨_, foot' i hi⟩)
    · obtain ⟨n', a'⟩ := a.record t e
      exact fun a2 => ne' (names.two hU hV a2 ((at_iff dv).1 a')).1
    · exact fun e' => ne' (e'.symm.trans (a.vault e))
    · subst e
      obtain ⟨s2, h1, h2, h3⟩ := goes_on
      exact ⟨stays, P', Bs', rent1, more, s2, h1, h2, h3, books⟩
  exact .inr ⟨next, still, stays, P', Bs', rent1, ps, took, books, goes_on⟩

/-- **The transaction is one more step of the program's life**, in the slot `now`, and by it the vault `V`, account `v` of the instruction `op`, came to the port `P'` that one move of the model led to; or `C` is
so, which is nothing at all for a handler that is `Sure`, and for a claim that two things hashed for it have one digest (`Clash`). -/
theorem one_more {out : Assembled} (b : build = .ok out) (names : Names S₀ Q I Vs) {Nt : Native Unit} {rs : List Past_} {clock now : Nat} (life : Life S₀ K Q I Vs out rs clock W)
    (st : Stands S₀ (WasTold K) K Q Nt I Vs rs.length clock W) (hn : rs.length < 2 ^ 36) (ht : now < 2 ^ 62) (on : clock ≤ now) (host : Host S₀ S K I h now) (N : Allowed W ns) (d : data.length < 2 ^ 20)
    {op v : Nat} {s : Stm} (hs : (op, s) ∈ handlers) (ne : op = Settle.opSettle → ns.length ≠ 7) (hd : data[0]? = some (.ofNat op)) {V : Dg} {s' w' : Bool} (here : ns[v]? = some (Passed.new V s' w')) (iv : IsVault (W V) I)
    {C : GuestMem → Nat → (Nat → Nat) → Nat → List (List Exit) → Prop} (kept : KeptOr ns.length C Nt V S K Q v s)
    (signs : ∀ (j : Nat) k w, ns[j]? = some (Passed.new k true w) → Nowhere S₀ Q I Vs k) (heard : Heard S Q (inputOf W I ns data))
    (made : ∀ {m u : GuestMem}, Begins W I ns data m → Whole m (dataOf W ns) data.length → Walks S (inputOf W I ns data) m → Leaves_ S m u → ∀ i, i < ns.length → (Acc.mk m (headOf W ns i)).nobodys → (Acc.mk u (headOf W ns i)).own I →
      ∀ V, Vs V → ∀ {t : Kind} {n : Nat}, At S₀ Q I V t n (keyOf_ m (headOf W ns) i) → (Acc.mk u (headOf W ns i)).w 0 = some (Kit.word t.tag))
    (goes : ∀ {m : GuestMem}, Begins W I ns data m → Whole m (dataOf W ns) data.length → ∃ g', Thru S 1 s m g' ∧ Ends m g') {vm : VmState} (E : Entry vm) (hm : vm.mem = inputOf W I ns data) {k : Nat} (pays : Affords out.prog h k vm)
    {P : Port} {Bs : List (List Exit)} {rent more slot : Nat} (le : slot ≤ clock) (since : Since turbo Q Nt V slot (Settle.patient P more)) (early : Early rs.length clock P) (bk : BooksOf S₀ K Q I W V P Bs rent more) :
    ∃ g' m, Begins W I ns data m ∧ Whole m (dataOf W ns) data.length ∧ Thru S 1 s m g' ∧ Ends m g' ∧
      (C m ns.length (headOf W ns) (dataOf W ns) Bs ∨ Life S₀ K Q I Vs out (⟨W, afterOf W ns g', now, S, inputOf W I ns data⟩ :: rs) now (afterOf W ns g') ∧ Stands S₀ (WasTold K) K Q Nt I Vs (rs.length + 1) now (afterOf W ns g') ∧ IsVault (afterOf W ns g' V) I ∧
        ∃ P' Bs' rent' ps, (P' = P ∨ Acts turbo Q Nt V now (Settle.patient P more) ps (Settle.patient P' more)) ∧ BooksOf S₀ K Q I (afterOf W ns g') V P' Bs' rent' more ∧
          ∃ slot', slot' ≤ now ∧ Since turbo Q Nt V slot' (Settle.patient P' more) ∧ Early (rs.length + 1) now P') := by
  refine one_more_using (C := C) b names life st on host N d hs ne hd here iv signs heard made goes E hm pays le since early bk
    (fun _ P' _ ps => P' = P ∨ Acts turbo Q Nt V now (Settle.patient P more) ps (Settle.patient P' more))
    (fun h => h) ?_
  intro m u n r B run
  dsimp only
  exact fun setting nz tx held seat right =>
    kept rfl B run setting nz tx (Nat.le_trans le on) host.clock since bk.mine (early.slots on host.clock hn ht) held seat right

/-! ## Anybody ends a vault whose time is over -/

/-- A vault that is laid out is one as the handlers ask it. -/
theorem IsVault.ours {g0 m : GuestMem} {c D l : Nat} {A L : Nat → Nat} (Wm : Whole m D l) (B : Began g0 m c A L D l) {i : Nat} (hi : i < c) (v : IsVault ⟨m, A i⟩ I) : OurVault I ⟨m, A i⟩ := by
  obtain ⟨x, hx⟩ := Wm.there B hi (o := aLen) (by decide)
  have e : (Acc.mk m (A i)).hw aLen = some x := hx
  have n := v.len
  unfold Acc.len at n
  rw [e] at n
  exact ⟨v.own, e.trans (congrArg some (UInt64.toNat_inj.mp (n.trans (lit_toNat (by decide)).symm))), v.tag⟩

/-- Of the model's moves one alone freezes. -/
theorem freezes_only {Nt : Native Unit} {V : Dg} {now : Nat} {P P' : Port} {ps : List (Dg × Nat)} (live : P.v.frozen = false) (act : Acts turbo Q Nt V now P ps P') (f : P'.v.frozen = true) : P'.v = { P.v with frozen := true } := by
  cases act with
  | send _ _ l => exact absurd (l.symm.trans f) (by decide)
  | settle _ _ _ l => exact absurd (l.symm.trans f) (by decide)
  | rest _ v' mv _ _ _ =>
    cases mv with
    | windOut => rfl
    | deposit _ _ l => exact absurd (l.symm.trans f) (by decide)
    | settle _ _ _ l => exact absurd (l.symm.trans f) (by decide)
    | claim => exact absurd (live.symm.trans f) (by decide)
    | _ => rename_i z _ _ _ _; first | exact absurd (live.symm.trans z) (by decide) | (simp_all)

/-- The transaction: the vault, to be written, and the instruction's number. Nobody has to sign it for the program; Solana asks who pays its fee. -/
def freezeSlots (V : Dg) : List Passed := [.new V false true]
def freezeData : List UInt8 := [.ofNat Life.opFreeze]

/-- **A vault that nobody settled for its lease and the slots after it is ended by one transaction of anybody's**: it is one more step of the program's life, and afterwards the vault is the same port, frozen. -/
theorem anyone_freezes {out : Assembled} (b : build = .ok out) (names : Names S₀ Q I Vs) {Nt : Native Unit} {rs : List Past_} {clock now : Nat} (life : Life S₀ K Q I Vs out rs clock W)
    (st : Stands S₀ (WasTold K) K Q Nt I Vs rs.length clock W) (hn : rs.length < 2 ^ 36) (ht : now < 2 ^ 62) (on : clock ≤ now) (host : Host S₀ S K I h now) (Sv : Serves S) {V : Dg} (iv : IsVault (W V) I) (full : Full (W V))
    {P : Port} {Bs : List (List Exit)} {rent more slot : Nat} (le : slot ≤ clock) (since : Since turbo Q Nt V slot (Settle.patient P more)) (early : Early rs.length clock P) (bk : BooksOf S₀ K Q I W V P Bs rent more)
    (live : P.v.frozen = false) (ends : P.v.wind ≠ 0) (late : P.v.settledAt + P.v.lease + P.v.wind < now) (heard : Heard S Q (inputOf W I (freezeSlots V) freezeData))
    {vm : VmState} (E : Entry vm) (hm : vm.mem = inputOf W I (freezeSlots V) freezeData) {k : Nat} (pays : Affords out.prog h k vm) :
    ∃ W' P' Bs' rent', Life S₀ K Q I Vs out (⟨W, W', now, S, inputOf W I (freezeSlots V) freezeData⟩ :: rs) now W' ∧ Stands S₀ (WasTold K) K Q Nt I Vs (rs.length + 1) now W' ∧ BooksOf S₀ K Q I W' V P' Bs' rent' more ∧
      P'.v = { P.v with frozen := true } ∧ (∃ slot', slot' ≤ now ∧ Since turbo Q Nt V slot' (Settle.patient P' more) ∧ Early (rs.length + 1) now P') ∧ (∀ k, k ≠ V → W' k = W k) ∧ Full (W' V) ∧
      IsVault (W' V) I ∧ (W' V).hw aLamports = (W V).hw aLamports := by
  have only : ∀ {j : Nat} {x : Dg} {s w : Bool}, (freezeSlots V)[j]? = some (Passed.new x s w) → j = 0 ∧ x = V ∧ s = false := fun {j x s w} e => by
    cases j with
    | zero => cases e; exact ⟨rfl, rfl, rfl⟩
    | succ j => simp [freezeSlots] at e
  have N : Allowed W (freezeSlots V) := ⟨by show 1 ≤ 32; decide, fun i j _ _ _ _ _ a b => by rw [(only a).1, (only b).1], fun i j e => by cases i <;> simp [freezeSlots] at e, fun i x s w e => by rw [(only e).2.1]; exact full⟩
  have T := host.tidy; have Y := host.system
  have d : freezeData.length < 2 ^ 20 := by decide
  -- What the handler begins with.
  have was : ∀ {m : GuestMem}, Begins W I (freezeSlots V) freezeData m → progOf m (dataOf W (freezeSlots V)) 1 = I ∧ (W V).Like ⟨m, headOf W (freezeSlots V) 0⟩ ∧ ∃ rent1, Held P rent1 m (headOf W (freezeSlots V) 0) := fun {m} B => by
    obtain ⟨j, x, s, w, h1, -, -, sh, -⟩ := began_shows N d B (i := 0) Nat.zero_lt_one
    obtain ⟨-, rfl, -⟩ := only h1
    obtain ⟨lk, lam⟩ := sh.like B.flat full
    obtain ⟨z, hz, -⟩ := bk.held.lamports
    obtain ⟨r1, -, held⟩ := bk.held.like (st.sound _) (began_sound B (i := 0) Nat.zero_lt_one) lk iv.len ⟨z, z, hz, lam.trans hz, Nat.le_refl _⟩
    obtain ⟨F, -, -, prog, -, -⟩ := input_laid (I := I) N d
    have := B.walked.low; have := B.walked.high
    refine ⟨?_, lk, r1, held⟩
    refine (B.kept.dg (fun y hy => ?_) ?_).trans prog
    · cases List.mem_singleton.1 hy
      have h0 : heap = 12884901888 := rfl
      have i0 : input = 17179869184 := rfl
      have : freezeData.length = 1 := rfl
      rw [lit_toNat (by omega)]; simp only; omega
    · have : freezeData.length = 1 := rfl
      rw [lit_toNat (by omega)]; omega
  have goes : ∀ {m : GuestMem}, Begins W I (freezeSlots V) freezeData m → Whole m (dataOf W (freezeSlots V)) freezeData.length → ∃ g', Thru S 1 Life.freeze m g' ∧ Ends m g' := fun {m} B Wm => by
    obtain ⟨prog, lk, r1, held⟩ := was B
    have iv' := iv.like lk
    exact Life.freeze_accepted Sv T Y B Wm (by rw [prog]; exact IsVault.ours Wm B Nat.zero_lt_one iv') held live ends host.clock late
  obtain ⟨g', m, B, Wm, t, En, c | ⟨next, still, stays, P', Bs', rent', ps, step, bk', on'⟩⟩ := one_more b names life st hn ht on host N d (op := Life.opFreeze) (v := 0) (s := Life.freeze)
    (by decide +kernel) (fun e => absurd e (by decide)) rfl (here := rfl) iv (Sure.or (freeze_sure T Y)) (fun j k w e => by cases (only e).2.2) heard
    (fun B _ _ _ i hi no _ _ hV _ _ a => none_made N d (fun j k s w e z => by obtain ⟨-, rfl, -⟩ := only e; exact absurd iv.own (z.not_own names.prog)) B hi no hV a) goes E hm pays le since early bk
  · exact c.elim
  -- It is the same port, and frozen.
  obtain ⟨-, -, r1, held⟩ := was B
  obtain ⟨n, hr⟩ := t.ok
  obtain ⟨-, -, -, -, held', -, -⟩ := Life.freeze_acts (H := turbo) (Q := Q) (N := Nt) (vault := V) T B (Stm.eval_le (Nat.le_succ n) hr) held
  have shut_ : P'.v.frozen = true := by
    have h1 := bk'.held.frozen
    rw [after_at N (j := 0) rfl] at h1
    have h2 := held'.frozen
    rw [show headOf W (freezeSlots V) 0 = slotAt W (freezeSlots V) 0 from rfl] at h2
    have e := Option.some.inj (h1.symm.trans h2)
    cases f : P'.v.frozen with
    | true => rfl
    | false => rw [f] at e; exact absurd (show (if false = true then (1 : UInt64) else 0) = 1 from e) (by decide)
  refine ⟨_, P', Bs', rent', next, still, bk', ?_, on', fun k hk => after_not fun j s w e => hk (only e).2.1, by
    exact full_after N d B En (j := 0) rfl (by rw [stays.len, iv.len]; exact Nat.le_add_right _ _) (by rw [stays.len]; decide), stays, by
    -- One byte of it was written, and that is of its data.
    obtain ⟨-, -, -, -, -, alone, -⟩ := Life.freeze_acts (H := turbo) (Q := Q) (N := Nt) (vault := V) T B (Stm.eval_le (Nat.le_succ n) hr) held
    obtain ⟨j, x, s, w, h1, -, -, sh, -⟩ := began_shows N d B (i := 0) Nat.zero_lt_one
    obtain ⟨-, rfl, -⟩ := only h1
    obtain ⟨lk, lam⟩ := sh.like B.flat full
    obtain ⟨z, hz, -⟩ := bk.held.lamports
    have hz' : m.load .b8 (.ofNat (headOf W (freezeSlots x) 0 + aLamports)) = some z := lam.trans hz
    have rd := (load_some B.flat hz').1
    have sm := B.small (i := 0) Nat.zero_lt_one
    have i0 : input = 17179869184 := rfl
    have h0 : heap = 12884901888 := rfl
    have a3 : aLamports = 72 := rfl
    have a5 : aData = 88 := rfl
    rw [after_at N (j := 0) rfl]
    refine Eq.trans (show wd g' (headOf W (freezeSlots x) 0 + aLamports) = wd m (headOf W (freezeSlots x) 0 + aLamports) from ?_) lam
    refine (load_word En.flat (w := .b8) (by unfold Readable; rw [En.rd]; exact rd)).trans (Eq.trans (congrArg some (wordOf_congr fun k hk => ?_)) (load_word B.flat rd).symm)
    simp only [size] at hk
    refine alone _ ?_ ?_ <;> rw [ofNat_add, lit_toNat (by omega)] <;> omega⟩
  rcases step with rfl | act
  · rw [live] at shut_; cases shut_
  · obtain ⟨v', sent', window', gap'⟩ := P'
    exact freezes_only (P := Settle.patient P more) (P' := Settle.patient ⟨v', sent', window', gap'⟩ more) live act shut_
end
#assert_std_axioms one_run affords_iff_accepts sent_turn one_more_using one_more anyone_freezes
end SolanaLift.Vault
