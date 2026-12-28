-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsHeadStep
import PanZk.WitnessedCall.ResponseJsonLength
import PanZk.WitnessedCall.ValueCommitGadgets

/-! # The consumed prefix of the public HTTPS head reader

Each phase describes the bytes already read. Completed lines retain the
two lookups used by `readResponse`. While reading a name the two match
bits describe prefixes of its lowercase spelling. While reading a length
the decimal spelling is maintained at each digit. -/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Head

open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SolanaSquared.Book (Word)
open PanZk.WitnessedCall
open PanZk.WitnessedCall.Text (streamByte streamBytes)
open PanZk.WitnessedCall.Resp (decimal_digit decimal_snoc streamBytes_length)

set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## Completed lines -/

private def Lines (pre : Bytes) (cl : Option Bytes) : Prop :=
  ∃ (reason : Bytes) (hs : List (Bytes × Bytes)), pre = ascii "HTTP/1.1 200 " ++ reason ++ [13, 10] ++ hs.flatMap headerLine ∧
    reason.all isPrint = true ∧ (∀ h ∈ hs, HeaderOk h) ∧
    hs.find? (fun h => lower h.1 = ascii "transfer-encoding") = none ∧
    (hs.find? fun h => lower h.1 = ascii "content-length").map (·.2) = cl

private theorem Lines.snoc {pre n v : Bytes} {cl : Option Bytes} (h : Lines pre cl)
    (ok : HeaderOk (n, v)) (te : lower n ≠ ascii "transfer-encoding") :
    Lines (pre ++ n ++ [58, 32] ++ v ++ [13, 10])
      (cl.or (if lower n = ascii "content-length" then some v else none)) := by
  obtain ⟨reason, hs, rfl, hr, hk, ht, hc⟩ := h
  refine ⟨reason, hs ++ [(n, v)], by simp [headerLine, List.append_assoc], hr, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hk x hx
    · rw [List.mem_singleton.mp hx]; exact ok
  · simp [List.find?_append, ht, te]
  · rw [List.find?_append, ← hc]
    cases hs.find? (fun h => lower h.1 = ascii "content-length") <;>
      by_cases eq : lower n = ascii "content-length" <;> simp [eq, Option.or]

private def Frame (pre : Bytes) (val saw : Word) : Prop :=
  (saw = 0#64 ∧ Lines pre none) ∨
  ((saw = 2#64 ∨ saw = 3#64) ∧ Lines pre (some (decimal val.toNat)))

/-- Closing the status line starts a header list without either framing
header. The LF is provisional until the phase-2 guard checks it. -/
private theorem status_frame {s : Carry} {pos : Word} {r : Bytes}
    (p : s.phase = 1#64) (z : s.saw = 0#64) (pr : r.all isPrint = true) :
    let next := advance pos 13#64 s
    next.phase = 2#64 ∧
      Frame (ascii "HTTP/1.1 200 " ++ r ++ [13] ++ [10]) next.val next.saw := by
  refine ⟨by simp [advance, p], .inl ⟨by simp [advance, field, p, z], ?_⟩⟩
  exact ⟨r, [], by simp [List.append_assoc], pr, by simp, rfl, rfl⟩

private structure Other (n : Bytes) : Prop where
  nonempty : n ≠ []
  token : n.all isTchar = true
  te : lower n ≠ ascii "transfer-encoding"
  cl : lower n ≠ ascii "content-length"

private structure LengthField (pre n : Bytes) : Prop where
  prev : Lines pre none
  nonempty : n ≠ []
  token : n.all isTchar = true
  te : lower n ≠ ascii "transfer-encoding"
  cl : lower n = ascii "content-length"

private theorem Frame.snoc {pre n v : Bytes} {val saw : Word} (h : Frame pre val saw)
    (other : Other n) (pr : v.all isPrint = true) :
    Frame (pre ++ n ++ [58, 32] ++ v ++ [13, 10]) val saw := by
  have ok : HeaderOk (n, v) := ⟨other.nonempty, other.token, pr⟩
  rcases h with ⟨e, l⟩ | ⟨e, l⟩
  · exact .inl ⟨e, by simpa [other.cl, Option.or] using l.snoc ok other.te⟩
  · exact .inr ⟨e, by simpa [other.cl, Option.or] using l.snoc ok other.te⟩

/-! ## Name recognition -/

private def Tracks (m : Word) (key n : Bytes) : Prop :=
  m ≠ 0#64 ↔ key.take n.length = lower n

private theorem lower_snoc (n : Bytes) (b : Word) :
    lower (n ++ [b.toNat]) = lower n ++ [(lowerByte b).toNat] := by
  simp only [lower, List.map_append, List.map_cons, List.map_nil, lowerByte]
  split
  · rw [BitVec.toNat_add, show (32#64).toNat = 32 by rfl, Nat.mod_eq_of_lt (by omega)]
  · rfl

private theorem Tracks.snoc {m col : Word} {key n : Bytes}
    (h : Tracks m key n) (hc : col.toNat = n.length) (b : Word) :
    Tracks (updateMatch m col b key) key (n ++ [b.toNat]) := by
  unfold Tracks updateMatch
  rw [hc, List.length_append, List.length_singleton, List.take_add_one, lower_snoc]
  have he : (if m ≠ 0#64 ∧ key[n.length]? = some (lowerByte b).toNat then
      1#64 else 0#64) ≠ 0#64 ↔ m ≠ 0#64 ∧ key[n.length]? = some (lowerByte b).toNat := by
    split <;> rename_i heq <;> simp [heq]
  unfold Tracks at h
  rw [he, h]
  constructor
  · rintro ⟨eq, hit⟩
    rw [eq, hit]; rfl
  · intro eq
    have size := congrArg List.length eq
    simp only [List.length_append, List.length_take, lower, List.length_map, List.length_singleton] at size
    cases hit : key[n.length]? with
    | none => rw [hit] at size; simp at size; omega
    | some x =>
      rw [hit] at eq
      have hlt := (List.getElem?_eq_some_iff.mp hit).choose
      obtain ⟨left, right⟩ := List.append_inj eq (by
        simp [lower, Nat.min_eq_left (Nat.le_of_lt hlt)])
      exact ⟨left, by simpa using right⟩

private theorem Tracks.full {m col : Word} {key n : Bytes} {k : Nat}
    (h : Tracks m key n) (hc : col.toNat = n.length) (hk : key.length = k)
    (small : k < 2 ^ 64) :
    (m ≠ 0#64 ∧ col = BitVec.ofNat 64 k) ↔ lower n = key := by
  unfold Tracks at h
  rw [h, ← BitVec.toNat_inj, hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  constructor
  · rintro ⟨e, l⟩
    rw [← e, l, ← hk, List.take_length]
  · intro e
    have l : n.length = k := by simpa [lower, hk] using congrArg List.length e
    exact ⟨by rw [e, l, ← hk, List.take_length], l⟩

/-! ## Decimal accumulation -/

private def Digits (ds : Bytes) (val saw : Word) : Prop :=
  ds.all isPrint = true ∧
    ((saw = 1#64 ∧ val = 0#64 ∧ ds = []) ∨
     ((saw = 2#64 ∨ saw = 3#64) ∧ (saw = 3#64 → 0 < val.toNat) ∧ ds = decimal val.toNat))

private theorem pushDigit_nat {v b : Word} (small : v.toNat < 1000000) (d : digit b) :
    (pushDigit v b).toNat = 10 * v.toNat + (b.toNat - 48) := by
  unfold digit at d
  simp only [pushDigit, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

private theorem Digits.snoc {ds : Bytes} {v saw b : Word} (h : Digits ds v saw)
    (small : v.toNat < 1000000) (d : digit b) (can : saw = 1#64 ∨ saw = 3#64) :
    Digits (ds ++ [b.toNat]) (pushDigit v b)
      (if saw = 1#64 then (if b = 48#64 then 2#64 else 3#64) else 3#64) := by
  have e := pushDigit_nat small d
  have pr : isPrint b.toNat = true := by unfold digit at d; simp [isPrint]; omega
  have hd : b.toNat - 48 < 10 := by unfold digit at d; omega
  have back : 48 + (b.toNat - 48) = b.toNat := by unfold digit at d; omega
  refine ⟨by simp [h.1, pr], .inr ?_⟩
  rw [e]
  rcases h.2 with ⟨rfl, rfl, rfl⟩ | ⟨hs, hp, rfl⟩
  · by_cases zero : b = 48#64
    · subst b
      exact ⟨.inl rfl, fun e => False.elim ((by decide : 2#64 ≠ 3#64) e), (decimal_digit 0 (by decide)).symm⟩
    · have ne : b.toNat ≠ 48 := fun eq => zero (BitVec.eq_of_toNat_eq eq)
      have nz : 0 < b.toNat - 48 := by unfold digit at d; omega
      simp only [ite_true, ite_eq_right zero, show (0#64).toNat = 0 from rfl, Nat.mul_zero,
        Nat.zero_add, decimal_digit _ hd, back, List.nil_append]
      exact ⟨.inr trivial, fun _ => nz, trivial⟩
  · have hs3 : saw = 3#64 := can.resolve_left (by intro he; simp [he] at hs)
    have pos := hp hs3
    rw [decimal_snoc _ _ pos hd, back, ite_eq_right (show saw ≠ 1#64 by simp [hs3])]
    exact ⟨.inr rfl, fun _ => by omega, rfl⟩

/-! ## The prefix at entry to each phase -/

/-- The LF of phase 2 is included in the completed line provisionally.
The only exit from that phase checks that byte. -/
private inductive Scan (s : Carry) : Bytes → Prop where
  | status {pre : Bytes} (p : s.phase = 0#64) (z : s.saw = 0#64)
      (short : pre.length < 13) (e : (ascii "HTTP/1.1 200 ").take pre.length = pre) :
      Scan s pre
  | reason {r : Bytes} (p : s.phase = 1#64) (z : s.saw = 0#64)
      (pr : r.all isPrint = true) : Scan s (ascii "HTTP/1.1 200 " ++ r)
  | lf {pre : Bytes} (p : s.phase = 2#64) (f : Frame (pre ++ [10]) s.val s.saw) : Scan s pre
  | name {pre n : Bytes} (p : s.phase = 3#64) (f : Frame pre s.val s.saw)
      (tok : n.all isTchar = true) (col : s.col.toNat = n.length)
      (cl : Tracks s.cl (ascii "content-length") n)
      (te : Tracks s.te (ascii "transfer-encoding") n) : Scan s (pre ++ n)
  | spaceCL {pre n : Bytes} (p : s.phase = 7#64) (start : s.saw = 1#64)
      (z : s.val = 0#64) (f : LengthField pre n) : Scan s (pre ++ n ++ [58])
  | spaceOther {pre n : Bytes} (p : s.phase = 8#64) (f : Frame pre s.val s.saw)
      (o : Other n) : Scan s (pre ++ n ++ [58])
  | length {pre n ds : Bytes} (p : s.phase = 4#64) (f : LengthField pre n)
      (d : Digits ds s.val s.saw) : Scan s (pre ++ n ++ [58, 32] ++ ds)
  | value {pre n v : Bytes} (p : s.phase = 5#64) (f : Frame pre s.val s.saw)
      (o : Other n) (pr : v.all isPrint = true) : Scan s (pre ++ n ++ [58, 32] ++ v)
  | last {pre : Bytes} (p : s.phase = 6#64) (f : Frame pre s.val s.saw) : Scan s (pre ++ [13])

/-- The LF guard and carry reset put both name matchers at the same
column of the new line. -/
private theorem Checked.begin_name {pos len b : Word} {s : Carry}
    (h : Checked pos len b s) (p : s.phase = 2#64) :
    let next := advance pos b s
    b = 10#64 ∧ next.phase = 3#64 ∧ next.col.toNat = 0 ∧
      Tracks next.cl (ascii "content-length") [] ∧
      Tracks next.te (ascii "transfer-encoding") [] := by
  exact ⟨h.lf p, by simp [advance, p], by simp [advance, p],
    by simp [Tracks, advance, p, lower], by simp [Tracks, advance, p, lower]⟩

/-- After the mandatory space the accumulator denotes the empty digit
prefix, still requiring a digit even for a zero-length body. -/
private theorem Checked.begin_digits {pos len b : Word} {s : Carry}
    (h : Checked pos len b s) (p : s.phase = 7#64) (start : s.saw = 1#64) (z : s.val = 0#64) :
    let next := advance pos b s
    b = 32#64 ∧ next.phase = 4#64 ∧ Digits [] next.val next.saw := by
  exact ⟨h.spCL p, by simp [advance, p], rfl,
    .inl ⟨by simp [advance, field, p, start], by simp [advance, field, p, z], rfl⟩⟩

/-- A non-CR in the length field has passed both the decimal and
accumulator guards. The zero tag cannot admit another digit. -/
private theorem Checked.next_digit {pos len b : Word} {s : Carry}
    (h : Checked pos len b s) (p : s.phase = 4#64) (ne : b ≠ 13#64) :
    digit b ∧ s.val.toNat < 1000000 ∧ (s.saw = 1#64 ∨ s.saw = 3#64) := by
  obtain ⟨dig, can⟩ := (h.canonical p).resolve_left ne
  exact ⟨dig, h.small ⟨p, dig⟩, can⟩

private theorem name_step {pre n : Bytes} {pos len b : Word} {s : Carry}
    (size : pos.toNat = (pre ++ n).length) (h : Checked pos len b s)
    (p : s.phase = 3#64) (f : Frame pre s.val s.saw)
    (tok : n.all isTchar = true) (col : s.col.toNat = n.length)
    (cl : Tracks s.cl (ascii "content-length") n)
    (te : Tracks s.te (ascii "transfer-encoding") n) :
    Scan (advance pos b s) (pre ++ n ++ [b.toNat]) := by
  by_cases endLine : s.col = 0#64 ∧ b = 13#64
  · obtain ⟨z, rfl⟩ := endLine
    have hn : n = [] := List.eq_nil_of_length_eq_zero (by rw [← col, z]; rfl)
    rw [hn, List.append_nil]
    exact .last (by simp [advance, p, z]) (by simpa [advance, field, p] using f)
  have body : field s b := ⟨p, endLine⟩
  by_cases colon : b = 58#64
  · have ne := h.nonempty ⟨body, colon⟩
    have nn : n ≠ [] := by intro e; rw [e, List.length_nil] at col; exact ne (BitVec.eq_of_toNat_eq col)
    have ce : clName s ↔ lower n = ascii "content-length" :=
      cl.full col (k := 14) (by decide +kernel) (by decide)
    have te' : teName s ↔ lower n = ascii "transfer-encoding" :=
      te.full col (k := 17) (by decide +kernel) (by decide)
    have no : lower n ≠ ascii "transfer-encoding" :=
      fun e => h.noTE ⟨⟨body, colon⟩, te'.mpr e⟩
    subst b
    by_cases hit : clName s
    · have fresh := h.fresh ⟨⟨body, rfl⟩, hit⟩
      have prev : Lines pre none := by
        rcases f with ⟨_, fl⟩ | ⟨hs, _⟩
        · exact fl
        · simp [fresh] at hs
      exact .spaceCL (by simp [advance, p, hit]) (by simp [advance, field, p, hit])
        (by simp [advance, field, p, hit]) ⟨prev, nn, tok, no, ce.mp hit⟩
    · exact .spaceOther (by simp [advance, p, hit]) (by simpa [advance, p, hit] using f)
        ⟨nn, tok, no, fun e => hit (ce.mpr e)⟩
  · have t := (h.name body).resolve_left colon
    have room := h.room
    have lim : s.col.toNat + 1 < 2 ^ 64 := by
      rw [List.length_append] at size
      have := len.isLt
      omega
    rw [List.append_assoc]
    refine .name (by simp [advance, p, endLine, colon]) (by simpa [advance, p, colon] using f)
      (by simp [tok, t]) ?_ ?_ ?_
    · have inc : (s.col + 1#64).toNat = s.col.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64).toNat = 1 by rfl, Nat.mod_eq_of_lt lim]
      simp [advance, p, colon, inc, col]
    · simpa [advance, p] using cl.snoc col b
    · simpa [advance, p] using te.snoc col b

set_option maxHeartbeats 1600000 in
private theorem Scan.step {pre : Bytes} {pos len b : Word} {s : Carry} (hs : Scan s pre)
    (size : pos.toNat = pre.length) (h : Checked pos len b s) (more : s.phase ≠ 6#64) :
    Scan (advance pos b s) (pre ++ [b.toNat]) := by
  cases hs with
  | @status pre p z short e =>
    have hit := h.pref p
    rw [size] at hit
    have step : (ascii "HTTP/1.1 200 ").take (pre.length + 1) = pre ++ [b.toNat] := by
      rw [List.take_add_one, hit, e]; rfl
    by_cases last : pos = 12#64
    · have twelve : pre.length = 12 := by rw [← size, last]; rfl
      have eq : pre ++ [b.toNat] = ascii "HTTP/1.1 200 " := by
        rw [← step, show pre.length + 1 = (ascii "HTTP/1.1 200 ").length from
          (by rw [show (ascii "HTTP/1.1 200 ").length = 13 by decide +kernel]; omega), List.take_length]
      rw [eq]
      simpa only [List.append_nil] using
        (Scan.reason (s := advance pos b s) (r := []) (by simp [advance, p, last])
          (by simp [advance, field, p, z]) rfl)
    · have lt : pre.length ≠ 12 := fun he => last (BitVec.eq_of_toNat_eq (size.trans he))
      exact .status (by simp [advance, p, last]) (by simp [advance, field, p, z])
        (by simp only [List.length_append, List.length_singleton]; omega) (by simpa using step)
  | @reason r p z pr =>
    rcases h.reason p with hcr | valid
    · subst b
      obtain ⟨next, frame⟩ := status_frame (pos := pos) p z pr
      exact .lf next frame
    · have ne : b ≠ 13#64 := by intro e; subst b; contradiction
      rw [List.append_assoc]
      exact .reason (by simp [advance, p, ne]) (by simp [advance, field, p, z]) (by simp [pr, valid])
  | @lf pre p f =>
    obtain ⟨e, next, col, cl, te⟩ := h.begin_name p
    subst b
    rw [← List.append_nil (pre ++ [(10#64).toNat])]
    exact .name next (by simpa [advance, field, p] using f) rfl col cl te
  | name p f tok col cl te => exact name_step size h p f tok col cl te
  | @spaceCL pre n p start z f =>
    obtain ⟨e, next, ds⟩ := h.begin_digits p start z
    subst b
    rw [List.append_assoc, ← List.append_nil ((pre ++ n) ++ ([58] ++ [(32#64).toNat]))]
    exact .length next f ds
  | @spaceOther pre n p f o =>
    have e := h.spOther p
    subst b
    rw [List.append_assoc, ← List.append_nil ((pre ++ n) ++ ([58] ++ [(32#64).toNat]))]
    exact .value (by simp [advance, p]) (by simpa [advance, field, p] using f) o rfl
  | @length pre n ds p f d =>
    by_cases cr : b = 13#64
    · subst b
      have saw := h.digits ⟨p, rfl⟩
      have finished : ds = decimal s.val.toNat := by
        rcases d.2 with ⟨start, _⟩ | ⟨_, _, e⟩
        · simp [done, start] at saw
        · exact e
      have ok : HeaderOk (n, ds) := ⟨f.nonempty, f.token, d.1⟩
      have next := f.prev.snoc ok f.te
      have no : ¬ digit 13#64 := by decide
      refine .lf (by simp [advance, p]) (.inr ⟨by simpa [done, advance, field, p, no] using saw, ?_⟩)
      simpa [advance, field, p, no, f.cl, Option.or, finished, List.append_assoc] using next
    · obtain ⟨dig, small, can⟩ := h.next_digit p cr
      rw [List.append_assoc]
      exact .length (by simp [advance, p, cr]) f
        (by simpa [advance, field, p, dig] using d.snoc small dig can)
  | @value pre n v p f o pr =>
    rcases h.value p with cr | valid
    · subst b
      exact .lf (by simp [advance, p])
        (by simpa [advance, field, p, List.append_assoc] using f.snoc o pr)
    · have ne : b ≠ 13#64 := by intro e; subst b; contradiction
      rw [List.append_assoc]
      exact .value (by simp [advance, p, ne]) (by simpa [advance, field, p] using f) o
        (by simp [pr, valid])
  | last p _ => exact False.elim (more p)

private theorem Scan.finish {pre : Bytes} {s : Carry} (hs : Scan s pre)
    (p : s.phase = 6#64) (d : done s) :
    ∃ bodyHead, pre = bodyHead ++ [13] ∧ Lines bodyHead (some (decimal s.val.toNat)) := by
  cases hs with
  | last _ f =>
    rcases f with ⟨z, _⟩ | ⟨_, l⟩
    · simp [done, z] at d
    · exact ⟨_, rfl, l⟩
  | _ => simp [p] at *

/-- The result includes the byte slice taken by region 28, on the same heap. -/
def Parsed (mem : Heap) (base len ret : Word) : Prop :=
  ret.toNat ≤ len.toNat ∧
  ∃ resp, readResponse (streamBytes mem base 0 len.toNat) = some resp ∧
    resp.status = 200 ∧ resp.body = (streamBytes mem base 0 len.toNat).drop ret.toNat ∧
    resp.body = streamBytes mem base ret.toNat (len.toNat - ret.toNat)

private theorem Checked.successor {pos len b : Word} {s : Carry}
    (h : Checked pos len b s) : (pos + 1#64).toNat = pos.toNat + 1 := by
  have room := h.room
  have hi := len.isLt
  exact Resp.toNat_add_lt pos 1#64 (by rw [show (1#64).toNat = 1 by rfl]; omega)

/-- The position is absolute. A checked read extends the prefix in the
original heap by exactly the byte supplied to the phase transition. -/
private theorem Checked.prefix_eq {mem : Heap} {base pos len b : Word} {s : Carry}
    (h : Checked pos len b s) (byte : b.toNat = streamByte mem base pos.toNat) :
    streamBytes mem base 0 (pos + 1#64).toNat =
      streamBytes mem base 0 pos.toNat ++ [b.toNat] := by
  rw [h.successor, Text.streamBytes_add, Nat.zero_add, byte]
  simp [streamBytes]

/-- At the final LF, room for the byte rules out a wrapped total.
The remaining natural length is exactly the accumulated decimal. -/
private theorem Checked.body_length {pos len b : Word} {s : Carry}
    (h : Checked pos len b s) (last : s.phase = 6#64) :
    b = 10#64 ∧ done s ∧ (pos + 1#64).toNat ≤ len.toNat ∧
      s.val.toNat = len.toNat - (pos + 1#64).toNat := by
  have bound : (pos + 1#64).toNat ≤ len.toNat := by rw [h.successor]; exact h.room
  refine ⟨h.last last, h.sawCL last, bound, ?_⟩
  have hv := s.val.isLt
  have eq := congrArg BitVec.toNat (h.total last)
  rw [BitVec.toNat_add] at eq
  omega

private theorem Run.parsed {mem : Heap} {base len ret pos : Word} {s : Carry}
    (run : Run mem base len ret pos s) (hs : Scan s (streamBytes mem base 0 pos.toNat)) :
    Parsed mem base len ret := by
  induction run with
  | @step pos b s byte h _ stop ih =>
    have pre := h.prefix_eq byte
    by_cases last : s.phase = 6#64
    · have endPos := stop last
      obtain ⟨lf, completed, bound, val⟩ := h.body_length last
      rw [← endPos] at bound val
      obtain ⟨head, e, lines⟩ := hs.finish last completed
      obtain ⟨r, headers, enc, hr, hok, ht, hc⟩ := lines
      let body := streamBytes mem base ret.toNat (len.toNat - ret.toNat)
      have length : s.val.toNat = body.length := by unfold body; rw [val, streamBytes_length]
      rw [length] at hc
      have split : streamBytes mem base 0 len.toNat = head ++ [13, 10] ++ body := by
        have whole := Text.streamBytes_add mem base 0 ret.toNat (len.toNat - ret.toNat)
        rw [Nat.add_sub_of_le bound, Nat.zero_add] at whole
        have first : streamBytes mem base 0 ret.toNat = head ++ [13, 10] := by
          rw [endPos, pre, e, lf, List.append_assoc]
          rfl
        rw [whole, first]
      refine ⟨bound, ⟨200, headers, body⟩, ?_, rfl, ?_, rfl⟩
      · rw [split, enc]
        exact readResponse_length r headers body hr hok ht hc
      · rw [Text.streamBytes_drop _ _ _ _ _ bound, Nat.zero_add]
    · apply ih last
      rw [pre]
      exact hs.step (streamBytes_length ..).symm h last

/-- A nonterminal invocation necessarily reads a checked byte and
makes the adjacent call on the same stream with the computed carry. -/
private theorem checked_next {mem : Heap} {pos len ret : Word} {cs : List Word}
    (run : runC mem pos len cs ret) (more : (unpack cs).phase ≠ 6#64) :
    ∃ b : Word, streamBytes mem (cs.getD 0 0#64) 0 (pos + 1#64).toNat =
        streamBytes mem (cs.getD 0 0#64) 0 pos.toNat ++ [b.toNat] ∧
      Checked pos len b (unpack cs) ∧
      Run mem (cs.getD 0 0#64) len ret (pos + 1#64) (advance pos b (unpack cs)) := by
  unfold runC at run
  cases run with
  | step byte h next _ => exact ⟨_, h.prefix_eq byte, h, next more⟩

/-- The two entry programs start at zero with six cleared carry words.
Only the phase and the length tag need to be zero. -/
theorem runC_parsed {mem : Heap} {pos len ret : Word} {cs : List Word}
    (run : runC mem pos len cs ret) (start : pos = 0#64)
    (phase : cs.getD 1 0#64 = 0#64) (saw : cs.getD 5 0#64 = 0#64) :
    Parsed mem (cs.getD 0 0#64) len ret := by
  subst pos
  have more : (unpack cs).phase ≠ 6#64 := by
    change cs.getD 1 0#64 ≠ 6#64
    rw [phase]
    decide
  obtain ⟨b, pre, h, rest⟩ := checked_next run more
  have initial : Scan (unpack cs) [] := .status phase saw (by decide) rfl
  apply rest.parsed
  rw [pre]
  exact initial.step (pos := 0#64) rfl h more

#assert_std_axioms runC_parsed

end PanZk.Zkvm.SolanaSquared.PublicHttps.Head
