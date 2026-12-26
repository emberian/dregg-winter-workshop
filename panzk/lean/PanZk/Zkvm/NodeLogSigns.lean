-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import Dsig.Tooth
import PanZk.Zkvm.NodeLog
import PanZk.Zkvm.SignsOnce

/-!
# A node whose record is the bytes of its log says one thing a place, through every power cut

`NodeLog` reads the bytes that a power cut left. `SignsOnce` is about a signer whose record is a list that is written in one step. Here the record is what the bytes read as, and nothing else: each step of a
node (`Step`) opens the log, and leaves other bytes. It appends a record and then signs; it says again what it said; the power goes while it appends, and any blocks of that append may be there (`NodeLog.Left`);
it gives up what is before a number (`Rec.floor`); it writes its log anew from what it knows (`snapshot`).

* `says_one_thing`: of all that left a node which began with an empty log, two messages of one place are one message, with the bytes of its signature or share too: what is asked again is answered from the log, and
  never made a second time.
* `always_opens`: its log reads, wherever the power went, and has all that left the node from its floor on.
* `a_cut_keeps_the_log`: a power cut leaves the records before the append, and that one whole or not at all.
* `read_is_there`: what is read is the beginning of the file, byte for byte. So cutting the file off behind it, as `Wal::open` does, leaves the log of these records, which is what `Step` writes for it.
* `reads_before_zeros`: zeros behind the last record, however many, are no record and no damage.

`Step.cut` leaves bytes that are on the disk. A node that is killed, on a machine that goes on, leaves an append that the next life reads and that no disk has yet. `tooth_what_is_read_must_be_durable`: a power cut after
that can take it back when it was said again already. Hence `Wal::open` makes the file and its name durable before anybody goes by what it read.

`Said` and `code` are the records of the log that is not in batches of the committee, by the bytes of `wal.rs`: the vote for an anchor, the share of a venue's flow, the keys of tickets. The second number of a floor,
which is of the older slot encryption, is zero here.
-/

namespace PanZk.Zkvm.NodeLogSigns

open PanZk.Zkvm.NodeLog
open PanZk.Zkvm.SignsOnce (Record said One said_some said_none said_of_mem)

set_option autoImplicit false

/-! ## What is read is there -/

section bytes
variable {C : Sum}

theorem le_val : ∀ b : Bytes, le b.length (val b) = b
  | [] => rfl
  | x :: t => by
    have hx : x.toNat < 256 := x.toNat_lt
    have h1 : (x.toNat + 256 * val t) % 256 = x.toNat := by omega
    have h2 : (x.toNat + 256 * val t) / 256 = val t := by omega
    rw [List.length_cons, le, val, h1, h2, le_val t]
    simp

/-- A whole frame is the frame of its number and its payload. -/
theorem whole_is_frame {r : Bytes} (w : Whole C r) : r = frame C (numberOf r) (payloadOf r) ++ r.drop (24 + lenOf r) := by
  obtain ⟨m, long, s⟩ := w
  have pl : (payloadOf r).length = lenOf r := by rw [payloadOf, List.length_take, List.length_drop]; omega
  have e1 : le 4 (payloadOf r).length = (r.drop 4).take 4 := by
    have := le_val ((r.drop 4).take 4)
    rw [List.length_take, List.length_drop, show min 4 (r.length - 4) = 4 by omega] at this
    rw [pl]; exact this
  have e2 : le 8 (numberOf r) = (r.drop 8).take 8 := by
    have := le_val ((r.drop 8).take 8)
    rw [List.length_take, List.length_drop, show min 8 (r.length - 8) = 8 by omega] at this
    exact this
  have cut : ∀ a b : Nat, r.drop a = (r.drop a).take b ++ r.drop (a + b) := fun a b => by
    rw [← List.drop_drop]; exact (List.take_append_drop b _).symm
  rw [frame, e1, e2, ← s, ← m, sumOf, payloadOf]
  simp only [List.append_assoc]
  rw [← cut 24 (lenOf r), ← cut 16 8, ← cut 8 8, ← cut 4 4]
  exact (List.take_append_drop 4 r).symm

/-- **What is read is the beginning of the file**, byte for byte. -/
theorem read_is_there (n : Nat) (d : Bytes) (ps : List Bytes) (h : scan C n d = some ps) : ∃ t, d = log C n ps ++ t := by
  rw [scan] at h
  split at h
  · cases h; exact ⟨d, rfl⟩
  split at h
  · split at h
    · cases h; exact ⟨d, rfl⟩
    · cases h
  split at h
  · cases h
  split at h
  · split at h
    · cases h
    · cases h; exact ⟨d, rfl⟩
  split at h
  · split at h
    · cases h; exact ⟨d, rfl⟩
    · cases h
  split at h
  · cases h
  rename_i long m _ fits s num
  have m := Classical.not_not.1 m
  have s := Classical.not_not.1 s
  have num := Classical.not_not.1 num
  cases q : scan C (n + 1) (d.drop (24 + lenOf d)) with
  | none => rw [q] at h; cases h
  | some rest =>
    rw [q] at h
    cases h
    obtain ⟨t, e⟩ := read_is_there (n + 1) _ rest q
    refine ⟨t, ?_⟩
    have f := whole_is_frame (C := C) ⟨m, by omega, s⟩
    rw [num, e] at f
    rw [log, List.append_assoc]
    exact f
termination_by d.length
decreasing_by simp only [List.length_drop]; omega

theorem scan_nil (n : Nat) : scan C n [] = some [] := by rw [scan]; simp

theorem scan_zeros (n k : Nat) : scan C n (zeros k) = some [] := by
  have none_ : ∀ i, ((zeros k).drop i).take 4 ≠ magic := fun i e => by
    have : (0x53 : UInt8) ∈ ((zeros k).drop i).take 4 := by rw [e]; simp [magic]
    have := List.mem_of_mem_drop (List.mem_of_mem_take this)
    exact absurd (List.eq_of_mem_replicate this) (by decide)
  rw [scan]
  split; · rfl
  rename_i long
  rw [ite_eq_left (by simpa using none_ 0), ite_eq_left]
  refine ⟨.inl ?_, fun ⟨i, _, _, w, _⟩ => none_ i w.1⟩
  cases k with
  | zero => simp [zeros] at long
  | succ k => simp [zeros, List.replicate_succ]

/-- **Zeros behind the last record**, however many the file was made longer by, are no record and no damage. -/
theorem reads_before_zeros {l : List Bytes} (small : ∀ p ∈ l, p.length ≤ most) (few : l.length ≤ 2 ^ 64) (k : Nat) :
    scan C 0 (log C 0 l ++ zeros k) = some l := by
  rw [scan_log l 0 _ small (by omega), scan_zeros]; simp

end bytes

/-! ## What a log says -/

/-- What is signed or given out: its place, the number that the place is of, and what decides whether two are the same. A message has the bytes of its signature too, which `body` has not. -/
structure Kind (σ β μ : Type) where
  place : μ → σ
  number : σ → Nat
  body : μ → β

inductive Rec (μ : Type) where
  /-- Nothing is said any more of what is before `k`. -/
  | floor (k : UInt64)
  | said (m : μ)

/-- What a node knows of what it said (`ReplayState`). -/
structure Memory (σ μ : Type) where
  floor : UInt64
  has : Record σ μ

inductive Answer (μ : Type) where
  | refuse
  /-- What the log has, as it has it. -/
  | again (m : μ)
  /-- Write it down, and then it may leave. -/
  | fresh

variable {σ β μ : Type} (K : Kind σ β μ)

def later (a b : UInt64) : UInt64 := if a ≤ b then b else a

theorem later_toNat (a b : UInt64) : (later a b).toNat = max a.toNat b.toNat := by
  unfold later; split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le] at h <;> omega

/-- `ReplayState::apply`. -/
def Memory.take (s : Memory σ μ) : Rec μ → Memory σ μ
  | .floor k => ⟨later s.floor k, s.has.filter fun e => decide ((later s.floor k).toNat ≤ K.number e.1)⟩
  | .said m => if s.floor.toNat ≤ K.number (K.place m) then ⟨s.floor, (K.place m, m) :: s.has⟩ else s

/-- `ReplayState::from_records`. -/
def memory (l : List (Rec μ)) : Memory σ μ := l.foldl (Memory.take K) ⟨0, []⟩

/-- What the log is written anew from (`all_said`). -/
def snapshot (s : Memory σ μ) : List (Rec μ) := .floor s.floor :: s.has.reverse.map fun e => .said e.2

/-- Asked for `m` (`record_witness_seal_once` and those beside it): nothing below the floor, what the log has when it is of the same body, and never another at a place that has one. -/
def answer [DecidableEq σ] [DecidableEq β] (s : Memory σ μ) (m : μ) : Answer μ :=
  if K.number (K.place m) < s.floor.toNat then .refuse
  else match said s.has (K.place m) with
    | none => .fresh
    | some was => if K.body was = K.body m then .again was else .refuse

variable {K}

/-- One message a place, each at its own, and none below the floor. -/
def Good (K : Kind σ β μ) (s : Memory σ μ) : Prop := One s.has ∧ ∀ e ∈ s.has, e.1 = K.place e.2 ∧ s.floor.toNat ≤ K.number e.1

/-- `m`, which has left, is there still, or nothing is said at its number any more. -/
def Kept (K : Kind σ β μ) (s : Memory σ μ) (m : μ) : Prop := K.number (K.place m) < s.floor.toNat ∨ (K.place m, m) ∈ s.has

theorem memory_snoc (l : List (Rec μ)) (x : Rec μ) : memory K (l ++ [x]) = (memory K l).take K x := by simp [memory]

theorem good_nil : Good K (memory K []) := ⟨fun _ _ _ h => by simp [memory] at h, fun _ h => by simp [memory] at h⟩

theorem good_floor {s : Memory σ μ} (g : Good K s) (k : UInt64) : Good K (s.take K (.floor k)) := by
  refine ⟨fun p a b ha hb => g.1 p a b (List.mem_filter.1 ha).1 (List.mem_filter.1 hb).1, fun e he => ?_⟩
  have h := List.mem_filter.1 he
  exact ⟨(g.2 e h.1).1, of_decide_eq_true h.2⟩

theorem kept_floor {s : Memory σ μ} {m : μ} (h : Kept K s m) (k : UInt64) : Kept K (s.take K (.floor k)) m := by
  by_cases low : K.number (K.place m) < (later s.floor k).toNat
  · exact .inl low
  · rcases h with h | h
    · exact .inl (Nat.lt_of_lt_of_le h (show s.floor.toNat ≤ (later s.floor k).toNat by rw [later_toNat]; exact Nat.le_max_left ..))
    · exact .inr (List.mem_filter.2 ⟨h, by simpa using Nat.not_lt.1 low⟩)

section answers
variable [DecidableEq σ] [DecidableEq β]

theorem fresh_is {s : Memory σ μ} {m : μ} (h : answer K s m = .fresh) : s.floor.toNat ≤ K.number (K.place m) ∧ said s.has (K.place m) = none := by
  unfold answer at h
  split at h
  · cases h
  rename_i high
  split at h
  · rename_i q; exact ⟨Nat.not_lt.1 high, q⟩
  · split at h <;> cases h

theorem again_is {s : Memory σ μ} {m was : μ} (g : Good K s) (h : answer K s m = .again was) :
    (K.place was, was) ∈ s.has ∧ K.place was = K.place m ∧ K.body was = K.body m := by
  unfold answer at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i q
  split at h
  · rename_i same
    cases h
    have there := said_some q
    have at_ : K.place m = K.place was := (g.2 _ there).1
    exact ⟨at_ ▸ there, at_.symm, same⟩
  · cases h

theorem take_fresh {s : Memory σ μ} {m : μ} (h : answer K s m = .fresh) : s.take K (.said m) = ⟨s.floor, (K.place m, m) :: s.has⟩ :=
  ite_eq_left (fresh_is h).1

theorem good_said {s : Memory σ μ} {m : μ} (g : Good K s) (h : answer K s m = .fresh) : Good K (s.take K (.said m)) := by
  obtain ⟨high, new⟩ := fresh_is h
  rw [take_fresh h]
  refine ⟨fun p a b ha hb => ?_, fun e he => ?_⟩
  · rcases List.mem_cons.1 ha with ea | ha <;> rcases List.mem_cons.1 hb with eb | hb
    · cases ea; cases eb; rfl
    · cases ea; exact absurd hb (said_none new b)
    · cases eb; exact absurd ha (said_none new a)
    · exact g.1 p a b ha hb
  · rcases List.mem_cons.1 he with rfl | he
    · exact ⟨rfl, high⟩
    · exact g.2 e he

theorem kept_said {s : Memory σ μ} {m x : μ} (h : answer K s m = .fresh) (k : Kept K s x) : Kept K (s.take K (.said m)) x := by
  rw [take_fresh h]
  exact k.imp id (List.mem_cons_of_mem _)

/-- What is said is kept. -/
theorem kept_new {s : Memory σ μ} {m : μ} (h : answer K s m = .fresh) : Kept K (s.take K (.said m)) m := by
  rw [take_fresh h]; exact .inr List.mem_cons_self

/-- What is answered again was kept. -/
theorem kept_again {s : Memory σ μ} {m was : μ} (g : Good K s) (h : answer K s m = .again was) : Kept K s was := .inr (again_is g h).1

/-- Two that left and are kept are one, where they have one place: the second was written down when the first was there. -/
theorem fresh_is_new {s : Memory σ μ} {m x : μ} (h : answer K s m = .fresh) (k : Kept K s x) : K.place x ≠ K.place m := fun e => by
  obtain ⟨high, new⟩ := fresh_is h
  rcases k with low | there
  · rw [e] at low; omega
  · rw [e] at there; exact said_none new x there

end answers

/-- **A log that was written anew says the same.** -/
theorem memory_snapshot {s : Memory σ μ} (g : Good K s) : memory K (snapshot s) = s := by
  have all : ∀ h : Record σ μ, (∀ e ∈ h, e.1 = K.place e.2 ∧ s.floor.toNat ≤ K.number e.1) →
      (h.reverse.map fun e => Rec.said e.2).foldl (Memory.take K) ⟨s.floor, []⟩ = ⟨s.floor, h⟩ := by
    intro h
    induction h with
    | nil => intro _; rfl
    | cons e t ih =>
      intro ok
      obtain ⟨at_, high⟩ := ok e (List.mem_cons_self ..)
      rw [List.reverse_cons, List.map_append, List.foldl_append, ih fun x hx => ok x (List.mem_cons_of_mem _ hx)]
      show Memory.take K ⟨s.floor, t⟩ (.said e.2) = _
      rw [Memory.take, ite_eq_left (at_ ▸ high), ← at_]
  show List.foldl _ (Memory.take K ⟨0, []⟩ (.floor s.floor)) _ = s
  have first : Memory.take K ⟨0, []⟩ (.floor s.floor) = ⟨s.floor, []⟩ := by simp [Memory.take, later]
  rw [first, all s.has g.2]

/-! ## The life of a node, by the bytes of its disk -/

/-- How a record is written. -/
structure Code (μ : Type) where
  to : Rec μ → Bytes
  of : Bytes → Option (Rec μ)
  back : ∀ x, of (to x) = some x

/-- The bytes `d` read as the records `l`. -/
def Reads (C : Sum) (E : Code μ) (d : Bytes) (l : List (Rec μ)) : Prop := scan C 0 d = some (l.map E.to)

/-- Bytes read as one list of records. -/
theorem Reads.one {C : Sum} {E : Code μ} {d : Bytes} {l l' : List (Rec μ)} (h : Reads C E d l) (h' : Reads C E d l') : l = l' := by
  have e : l.map E.to = l'.map E.to := Option.some.inj (h.symm.trans h')
  have f := congrArg (List.map E.of) e
  simp only [List.map_map] at f
  have k : E.of ∘ E.to = some := funext E.back
  rw [k] at f
  exact (List.map_inj_right fun _ _ => Option.some.inj).1 f

variable [DecidableEq σ] [DecidableEq β]

/-- What a node may append when it knows `s`. -/
def Writes (K : Kind σ β μ) (s : Memory σ μ) : Rec μ → Prop
  | .floor _ => True
  | .said m => answer K s m = .fresh

/-- **One thing that happens to a node**: the disk before, what leaves the node, and the disk after. Each step reads the log from the bytes that are there, as a node does that starts again. -/
inductive Step (C : Sum) (E : Code μ) (K : Kind σ β μ) : Bytes → Option μ → Bytes → Prop
  /-- It is asked for something new. The record is on the disk whole, and then it leaves. -/
  | says {d : Bytes} {l : List (Rec μ)} {m : μ} (r : Reads C E d l) (new : answer K (memory K l) m = .fresh) (fits : (E.to (.said m)).length ≤ most) (room : l.length < 2 ^ 64) :
      Step C E K d (some m) (log C 0 ((l ++ [Rec.said m]).map E.to))
  /-- It is asked for `m`, and gives what the log has. -/
  | again {d : Bytes} {l : List (Rec μ)} {m was : μ} (r : Reads C E d l) (h : answer K (memory K l) m = .again was) (room : l.length ≤ 2 ^ 64) : Step C E K d (some was) (log C 0 (l.map E.to))
  | floor {d : Bytes} {l : List (Rec μ)} {k : UInt64} (r : Reads C E d l) (fits : (E.to (.floor k)).length ≤ most) (room : l.length < 2 ^ 64) :
      Step C E K d none (log C 0 ((l ++ [Rec.floor k]).map E.to))
  /-- **The power goes** at any time of an append of `x`, also when it is all there and nothing has left. `f` is what the disk has of it. -/
  | cut {d f : Bytes} {l : List (Rec μ)} {x : Rec μ} (r : Reads C E d l) (w : Writes K (memory K l) x) (fits : (E.to x).length ≤ most) (room : l.length < 2 ^ 64)
      (left : Left (frame C l.length (E.to x)) f) (u : f ≠ frame C l.length (E.to x) → Unforged C l.length f) : Step C E K d none (log C 0 (l.map E.to) ++ f)
  /-- The log is written anew beside the old one, and gets its name. When the power goes the one or the other has it. -/
  | anew {d : Bytes} {l : List (Rec μ)} (r : Reads C E d l) (fits : ∀ x ∈ snapshot (memory K l), (E.to x).length ≤ most) (room : (snapshot (memory K l)).length ≤ 2 ^ 64) :
      Step C E K d none (log C 0 ((snapshot (memory K l)).map E.to))

/-- A life: the disk at its beginning, all that left the node, and the disk at its end. -/
inductive Life (C : Sum) (E : Code μ) (K : Kind σ β μ) (d : Bytes) : List μ → Bytes → Prop
  | nil : Life C E K d [] d
  | snoc {out : List μ} {d' d'' : Bytes} {o : Option μ} (a : Life C E K d out d') (b : Step C E K d' o d'') : Life C E K d (out ++ o.toList) d''

variable {C : Sum} {E : Code μ}

theorem reads_log {l : List (Rec μ)} (fits : ∀ x ∈ l, (E.to x).length ≤ most) (room : l.length ≤ 2 ^ 64) : Reads C E (log C 0 (l.map E.to)) l := by
  have := scan_log (C := C) (l.map E.to) 0 [] (fun p hp => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp; exact fits x hx) (by rw [List.length_map]; omega)
  rw [scan_nil, List.append_nil] at this
  simpa [Reads] using this

/-- **A power cut leaves the records before the append, and that one whole or not at all.** -/
theorem a_cut_keeps_the_log {l : List (Rec μ)} {x : Rec μ} {f : Bytes} (fits : ∀ y ∈ l ++ [x], (E.to y).length ≤ most) (room : l.length < 2 ^ 64)
    (left : Left (frame C l.length (E.to x)) f) (u : f ≠ frame C l.length (E.to x) → Unforged C l.length f) :
    Reads C E (log C 0 (l.map E.to) ++ f) l ∨ Reads C E (log C 0 (l.map E.to) ++ f) (l ++ [x]) := by
  have n : (l.map E.to).length = l.length := List.length_map ..
  have := reads_after_a_power_cut (C := C) (l := l.map E.to) (p := E.to x) (r := f)
    (fun q hq => by
      rcases List.mem_cons.1 hq with rfl | hq
      · exact fits x (by simp)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hq; exact fits y (List.mem_append_left _ hy))
    (by rw [n]; exact room) (by rw [n]; exact left) (by rw [n]; exact u)
  simpa [Reads] using this

/-- What holds of the disk whatever happened: it reads, and has what left. -/
def Holds (C : Sum) (E : Code μ) (K : Kind σ β μ) (d : Bytes) (out : List μ) : Prop :=
  ∃ l, Reads C E d l ∧ (∀ x ∈ l, (E.to x).length ≤ most) ∧ Good K (memory K l) ∧ ∀ m ∈ out, Kept K (memory K l) m

theorem snoc_fits {l : List (Rec μ)} {x : Rec μ} (a : ∀ y ∈ l, (E.to y).length ≤ most) (b : (E.to x).length ≤ most) : ∀ y ∈ l ++ [x], (E.to y).length ≤ most := fun y hy => by
  rcases List.mem_append.1 hy with h | h
  · exact a y h
  · rw [List.mem_singleton.1 h]; exact b

theorem writes_holds {l : List (Rec μ)} {x : Rec μ} {out : List μ} (w : Writes K (memory K l) x) (g : Good K (memory K l)) (k : ∀ m ∈ out, Kept K (memory K l) m) :
    Good K (memory K (l ++ [x])) ∧ ∀ m ∈ out, Kept K (memory K (l ++ [x])) m := by
  rw [memory_snoc]
  cases x with
  | floor n => exact ⟨good_floor g n, fun m hm => kept_floor (k m hm) n⟩
  | said y => exact ⟨good_said g w, fun m hm => kept_said w (k m hm)⟩

/-- One step keeps that, and what leaves in it is no second message of a place. -/
theorem step_holds {d d' : Bytes} {o : Option μ} {out : List μ} (h : Holds C E K d out) (s : Step C E K d o d') :
    Holds C E K d' (out ++ o.toList) ∧ ∀ m ∈ o, ∀ x ∈ out, K.place x = K.place m → x = m := by
  obtain ⟨l0, r0, fit, g, k⟩ := h
  cases s with
  | @says l m r new fits room =>
    obtain rfl := r0.one r
    have w := writes_holds (x := .said m) new g k
    have all := snoc_fits fit fits
    refine ⟨⟨_, reads_log all (by simp only [List.length_append, List.length_singleton]; omega), all, w.1, fun x hx => ?_⟩, fun y hy x hx e => ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact w.2 x hx
      · obtain rfl : x = m := by simpa using hx
        rw [memory_snoc]; exact kept_new new
    · cases hy; exact absurd e (fresh_is_new new (k x hx))
  | @again l m was r h room =>
    obtain rfl := r0.one r
    have a := again_is g h
    refine ⟨⟨l0, reads_log fit room, fit, g, fun x hx => ?_⟩, fun y hy x hx e => ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact k x hx
      · obtain rfl : x = was := by simpa using hx
        exact kept_again g h
    · cases hy
      rcases k x hx with low | t
      · rw [e] at low; have := (g.2 _ a.1).2; simp only at this; omega
      · exact g.1 _ x _ t (e ▸ a.1)
  | @floor l n r fits room =>
    obtain rfl := r0.one r
    have w := writes_holds (x := .floor n) trivial g k
    have all := snoc_fits fit fits
    exact ⟨⟨_, reads_log all (by simp only [List.length_append, List.length_singleton]; omega), all, w.1, by simpa using w.2⟩, fun _ h => by cases h⟩
  | @cut f l x r w fits room left u =>
    obtain rfl := r0.one r
    have all := snoc_fits fit fits
    refine ⟨?_, fun _ h => by cases h⟩
    rcases a_cut_keeps_the_log all room left u with a | a
    · exact ⟨_, a, fit, g, by simpa using k⟩
    · have w := writes_holds w g k
      exact ⟨_, a, all, w.1, by simpa using w.2⟩
  | @anew l r fits room =>
    obtain rfl := r0.one r
    refine ⟨⟨_, reads_log fits room, fits, ?_, ?_⟩, fun _ h => by cases h⟩ <;> rw [memory_snapshot g]
    · exact g
    · simpa using k

theorem life_holds {out : List μ} {d : Bytes} (a : Life C E K [] out d) : Holds C E K d out ∧ ∀ m ∈ out, ∀ x ∈ out, K.place x = K.place m → x = m := by
  induction a with
  | nil => exact ⟨⟨[], scan_nil 0, fun _ h => (nomatch h), good_nil, fun _ h => (nomatch h)⟩, fun _ h => (nomatch h)⟩
  | @snoc out d' d'' o _ b ih =>
    obtain ⟨h, one⟩ := ih
    obtain ⟨h', new⟩ := step_holds h b
    refine ⟨h', fun m hm x hx e => ?_⟩
    rcases List.mem_append.1 hm with hm | hm <;> rcases List.mem_append.1 hx with hx | hx
    · exact one m hm x hx e
    · exact (new x (by simpa using hx) m hm e.symm).symm
    · exact new m (by simpa using hm) x hx e
    · have a : o = some m := by simpa using hm
      have b : o = some x := by simpa using hx
      exact Option.some.inj (b.symm.trans a)

/-- **A node says one thing a place**, whoever asks it whatever, and wherever and however often the power goes: of all that left it, two messages of one place are one, their signatures with them. -/
theorem says_one_thing {out : List μ} {d : Bytes} (a : Life C E K [] out d) {m x : μ} (hm : m ∈ out) (hx : x ∈ out) (same : K.place x = K.place m) : x = m :=
  (life_holds a).2 m hm x hx same

/-- **Its log always opens**, and has all that left the node from its floor on. -/
theorem always_opens {out : List μ} {d : Bytes} (a : Life C E K [] out d) :
    ∃ l, Reads C E d l ∧ ∀ m ∈ out, K.number (K.place m) < (memory K l).floor.toNat ∨ said (memory K l).has (K.place m) = some m := by
  obtain ⟨l, r, _, g, k⟩ := (life_holds a).1
  exact ⟨l, r, fun m hm => (k m hm).imp id (said_of_mem g.1)⟩

/-- **What is read has to be durable before anybody goes by it.** A node was killed when it had appended `m` and the disk had not. The next life reads `m` and says it again; the disk may still lose the append, and the life
after that signs `x` at the same place. -/
theorem tooth_what_is_read_must_be_durable {l : List (Rec μ)} {m x : μ} (new : answer K (memory K l) m = .fresh) (same : K.place x = K.place m)
    (fits : ∀ y ∈ l ++ [Rec.said m], (E.to y).length ≤ most) (room : l.length < 2 ^ 64) :
    Reads C E (log C 0 ((l ++ [Rec.said m]).map E.to)) (l ++ [Rec.said m]) ∧ answer K (memory K (l ++ [Rec.said m])) m = .again m ∧
      Left (frame C l.length (E.to (.said m))) [] ∧ Reads C E (log C 0 (l.map E.to) ++ []) l ∧ answer K (memory K l) x = .fresh := by
  obtain ⟨high, none_⟩ := fresh_is new
  refine ⟨reads_log fits (by simp only [List.length_append, List.length_singleton]; omega), ?_, ?_, ?_, ?_⟩
  · rw [memory_snoc, take_fresh new, answer, ite_eq_right (Nat.not_lt.2 high)]
    simp [said]
  · simpa using Left.short (frame C l.length (E.to (.said m))) 0
  · rw [List.append_nil]; exact reads_log (fun y hy => fits y (List.mem_append_left _ hy)) (by omega)
  · rw [answer, same, ite_eq_right (Nat.not_lt.2 high), none_]

/-- **Such lives are**: a node says `m`; the power goes while it writes `x` down, of which less than a header arrives; and it says `m` again. -/
theorem a_life {m x : μ} (hm : (E.to (.said m)).length ≤ most) (hx : (E.to (.said x)).length ≤ most) (other : K.place x ≠ K.place m) {k : Nat} (short : k < 24) :
    ∃ d cut, d = log C 0 ([Rec.said m].map E.to) ∧
      cut = d ++ (frame C 1 (E.to (.said x))).take k ∧ cut.length = d.length + k ∧
      Step C E K [] (some m) d ∧ Writes K (memory K [Rec.said m]) (.said x) ∧
      Step C E K d none cut ∧ Reads C E cut [Rec.said m] ∧
      Step C E K cut (some m) d ∧ Life C E K [] [m, m] d := by
  have r0 : Reads C E [] ([] : List (Rec μ)) := scan_nil 0
  have new : ∀ y, answer K (memory K []) y = .fresh := fun y => by simp [answer, memory, said]
  have one := Step.says r0 (new m) hm (by simp)
  have r1 := reads_log (C := C) (E := E) (l := [Rec.said m]) (by simpa using hm) (by simp)
  have has : memory K [Rec.said m] = ⟨0, [(K.place m, m)]⟩ := by simp [memory, Memory.take]
  have w : answer K (memory K [Rec.said m]) x = .fresh := by simp [has, answer, said, Ne.symm other]
  have two := Step.cut r1 (x := .said x) w hx (by simp) (Left.short _ k) (fun _ => unforged_short (by rw [List.length_take]; omega))
  have r2 : Reads C E (log C 0 ([Rec.said m].map E.to) ++ (frame C 1 (E.to (.said x))).take k) [Rec.said m] := by
    simpa [Reads] using reads_after_a_cut_header (C := C) (l := [E.to (.said m)]) (p := E.to (.said x)) (by simp [hm, hx]) (by simp) short
  have again : answer K (memory K [Rec.said m]) m = .again m := by simp [has, answer, said]
  have three := Step.again r2 again (by simp)
  refine ⟨_, _, rfl, rfl, ?_, one, w, two, r2, three, .snoc (.snoc (.snoc .nil one) two) three⟩
  rw [List.length_append, List.length_take, frame_length]
  omega

/-! ## The records of `wal.rs` that are of the unified log -/

/-- 32 bytes. -/
abbrev B32 := { b : Bytes // b.length = 32 }
/-- Bytes whose length is written in four. -/
abbrev Wire := { b : Bytes // b.length < 2 ^ 32 }
/-- The flattened order commitments in a flow share. The u32 prefix counts bytes,
and Rust's `take_hashes` requires a whole number of 32-byte commitments. -/
abbrev Orders := { w : Wire // w.val.length % 32 = 0 }

inductive Said where
  /-- The vote for the anchor of `log_seq` (`WitnessAnchorSeal`). -/
  | seal (at_ : UInt64) (inputs da : B32) (vote : Wire)
  /-- The share of a venue's flow (`FlowShareRelease`). -/
  | share (at_ : UInt64) (venue digest : B32) (orders : Orders) (wire : Wire)
  /-- The keys of tickets, and which tickets they are of (`GgmTicketRelease`). -/
  | tickets (at_ : UInt64) (digest : B32) (used wire : Wire)

/-- One place for each number of the log, and for each venue there. -/
def kind : Kind (Nat × UInt64 × Bytes) Bytes Said where
  place
    | .seal n _ _ _ => (1, n, [])
    | .share n v _ _ _ => (2, n, v.1)
    | .tickets n _ _ _ => (3, n, [])
  number p := p.2.1.toNat
  body
    | .seal _ i d _ => i.1 ++ d.1
    | .share _ _ d _ _ => d.1
    | .tickets _ d _ _ => d.1

def putWire (w : Wire) : Bytes := le 4 w.1.length ++ w.1

def takeNum (b : Bytes) : Option (Nat × Bytes) := if 8 ≤ b.length then some (val (b.take 8), b.drop 8) else none
def take32 (b : Bytes) : Option (B32 × Bytes) := if h : (b.take 32).length = 32 then some (⟨b.take 32, h⟩, b.drop 32) else none
def takeWire (b : Bytes) : Option (Wire × Bytes) :=
  if h : 4 ≤ b.length ∧ val (b.take 4) ≤ (b.drop 4).length ∧ ((b.drop 4).take (val (b.take 4))).length < 2 ^ 32 then
    some (⟨(b.drop 4).take (val (b.take 4)), h.2.2⟩, (b.drop 4).drop (val (b.take 4)))
  else none

theorem takeNum_put (n : Nat) (h : n < 2 ^ 64) (t : Bytes) : takeNum (le 8 n ++ t) = some (n, t) := by
  have a : (le 8 n ++ t).take 8 = le 8 n := List.take_left' (le_length 8 n)
  have b : (le 8 n ++ t).drop 8 = t := List.drop_left' (le_length 8 n)
  rw [takeNum, a, b, val_le 8 n (by omega), ite_eq_left (by simp)]

theorem take32_put (x : B32) (t : Bytes) : take32 (x.1 ++ t) = some (x, t) := by
  have a : (x.1 ++ t).take 32 = x.1 := List.take_left' x.2
  have b : (x.1 ++ t).drop 32 = t := List.drop_left' x.2
  rw [take32, dite_eq_left (by rw [a]; exact x.2)]
  simp only [a, b]

theorem takeWire_put (w : Wire) (t : Bytes) : takeWire (putWire w ++ t) = some (w, t) := by
  have a : (putWire w ++ t).take 4 = le 4 w.1.length := by rw [putWire, List.append_assoc]; exact List.take_left' (le_length ..)
  have b : (putWire w ++ t).drop 4 = w.1 ++ t := by rw [putWire, List.append_assoc]; exact List.drop_left' (le_length ..)
  have c : val (le 4 w.1.length) = w.1.length := val_le 4 _ (by have := w.2; omega)
  have d : (w.1 ++ t).take w.1.length = w.1 := List.take_left' rfl
  rw [takeWire, dite_eq_left (by rw [a, b, c, d]; exact ⟨by simp [putWire], by simp, w.2⟩)]
  simp only [a, b, c, d, List.drop_left']

/-- `WalRecord::to_bytes`. -/
def write : Rec Said → Bytes
  | .floor k => 10 :: (le 8 k.toNat ++ le 4 0)
  | .said (.seal n i d w) => 11 :: (le 8 n.toNat ++ (i.1 ++ (d.1 ++ (putWire w ++ []))))
  | .said (.share n v d os w) =>
      12 :: (le 8 n.toNat ++ (v.1 ++ (d.1 ++ (putWire os.1 ++ (putWire w ++ [])))))
  | .said (.tickets n d u w) => 13 :: (le 8 n.toNat ++ (d.1 ++ (putWire u ++ (putWire w ++ []))))

/-- `WalRecord::from_bytes`, of these. Bytes that are left over are no record. -/
def read : Bytes → Option (Rec Said)
  | 10 :: b => do
    let (k, b) ← takeNum b
    if b = le 4 0 then some (.floor (.ofNat k)) else none
  | 11 :: b => do
    let (n, b) ← takeNum b
    let (i, b) ← take32 b
    let (d, b) ← take32 b
    let (w, b) ← takeWire b
    if b = [] then some (.said (.seal (.ofNat n) i d w)) else none
  | 12 :: b => do
    let (n, b) ← takeNum b
    let (v, b) ← take32 b
    let (d, b) ← take32 b
    let (os, b) ← takeWire b
    if h : os.1.length % 32 = 0 then
      let (w, b) ← takeWire b
      if b = [] then some (.said (.share (.ofNat n) v d ⟨os, h⟩ w)) else none
    else none
  | 13 :: b => do
    let (n, b) ← takeNum b
    let (d, b) ← take32 b
    let (u, b) ← takeWire b
    let (w, b) ← takeWire b
    if b = [] then some (.said (.tickets (.ofNat n) d u w)) else none
  | _ => none

theorem read_write : ∀ x, read (write x) = some x
  | .floor k => by simp [write, read, takeNum_put _ k.toNat_lt]
  | .said (.seal n i d w) => by simp only [write, read, takeNum_put _ n.toNat_lt, take32_put, takeWire_put, Option.bind_eq_bind, Option.bind_some, ite_true, UInt64.ofNat_toNat]
  | .said (.share n v d os w) => by
    simp only [write, read, takeNum_put _ n.toNat_lt, take32_put, takeWire_put, Option.bind_eq_bind,
      Option.bind_some, dite_eq_left os.property, ite_true, UInt64.ofNat_toNat]
  | .said (.tickets n d u w) => by simp only [write, read, takeNum_put _ n.toNat_lt, take32_put, takeWire_put, Option.bind_eq_bind, Option.bind_some, ite_true, UInt64.ofNat_toNat]

def code : Code Said := ⟨write, read, read_write⟩

/-- **One anchor a number of the log**, of all votes that ever leave a member, through every power cut: the same roots, and the same bytes of the vote. -/
theorem one_anchor_a_number {C : Sum} {out : List Said} {d : Bytes} (a : Life C code kind [] out d) {n : UInt64} {i i' r r' : B32} {v v' : Wire}
    (h : Said.seal n i r v ∈ out) (h' : Said.seal n i' r' v' ∈ out) : i = i' ∧ r = r' ∧ v = v' := by
  have := says_one_thing a h' h rfl
  simpa using this

/-- One share for a venue at a number: whoever asks twice has the same bytes twice, and no second noise to compare them by. -/
theorem one_share_a_venue {C : Sum} {out : List Said} {d : Bytes} (a : Life C code kind [] out d) {n : UInt64} {u g g' : B32}
    {os os' : Orders} {w w' : Wire} (h : Said.share n u g os w ∈ out) (h' : Said.share n u g' os' w' ∈ out) :
    g = g' ∧ os = os' ∧ w = w' := by
  have := says_one_thing a h' h rfl
  simpa using this

/-- And one release of tickets' keys. -/
theorem one_release_a_number {C : Sum} {out : List Said} {d : Bytes} (a : Life C code kind [] out d) {n : UInt64} {g g' : B32} {u u' w w' : Wire}
    (h : Said.tickets n g u w ∈ out) (h' : Said.tickets n g' u' w' ∈ out) : g = g' ∧ u = u' ∧ w = w' := by
  have := says_one_thing a h' h rfl
  simpa using this

/-- A seal is replayed after 23 bytes of a venue share reached disk.
The cut changes the disk and the share cannot be read as a complete record. -/
#tooth tooth_torn_share : ∀ (C : Sum) (z : B32),
    let m := Said.seal 7 z z ⟨[1], by decide⟩
    let x := Said.share 7 z z ⟨⟨[], by decide⟩, by decide⟩ ⟨[2], by decide⟩
    ∃ d cut, Life C code kind [] [m, m] d ∧
      Step C code kind [] (some m) d ∧ Step C code kind d none cut ∧ Step C code kind cut (some m) d ∧
      cut = d ++ (frame C 1 (code.to (.said x))).take 23 ∧ cut ≠ d ∧
      Reads C code cut [.said m] ∧ ¬ Reads C code cut [.said m, .said x] := by
  intro C z m x
  obtain ⟨d, cut, _, torn, len, one, _, two, recovered, three, life⟩ :=
    a_life (C := C) (K := kind) (E := code) (m := m) (x := x) (k := 23)
      (by simp [m, code, write, putWire, z.2, most]) (by simp [x, code, write, putWire, z.2, most])
      (by simp [m, x, kind]) (by decide)
  refine ⟨d, cut, life, one, two, three, torn, ?_, recovered, fun full => ?_⟩
  · intro eq
    rw [eq] at len
    omega
  · cases recovered.one full

/-- Reopening the log recovers the complete share record above the floor. -/
theorem share_replayed {C : Sum} {out : List Said} {d : Bytes} (a : Life C code kind [] out d)
    {n : UInt64} {v g : B32} {os : Orders} {w : Wire} (h : Said.share n v g os w ∈ out) :
    ∃ l, Reads C code d l ∧ (n.toNat < (memory kind l).floor.toNat ∨
      said (memory kind l).has (2, n, v.1) = some (.share n v g os w)) := by
  obtain ⟨l, r, k⟩ := always_opens a
  exact ⟨l, r, k _ h⟩

-- Independent tag-12 payload from wal.rs, including two distinct order commitments.
#guard
  let header : Bytes := [12, 65, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 32 0x41 ++ List.replicate 32 0x42
  let orders : Bytes := List.replicate 32 0x44 ++ List.replicate 32 0x45
  let share : Bytes := List.replicate 128 0x43
  let b := header ++ [64, 0, 0, 0] ++ orders ++ [128, 0, 0, 0] ++ share
  match read b with
  | some (.said (.share n v g os w)) =>
    n == 65 && v.1 == List.replicate 32 0x41 && g.1 == List.replicate 32 0x42 &&
    os.1.1 == orders && w.1 == share && write (.said (.share n v g os w)) == b &&
    (read (header ++ [1, 0, 0, 0, 0x44, 0, 0, 0, 0])).isNone && (read (b ++ [0])).isNone
  | _ => false

#assert_std_axioms a_life tooth_torn_share read_write read_is_there a_cut_keeps_the_log always_opens says_one_thing one_share_a_venue share_replayed

end PanZk.Zkvm.NodeLogSigns
