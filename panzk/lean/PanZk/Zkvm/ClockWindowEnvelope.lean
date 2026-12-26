-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# Forced entries sealed to a window of L1's clock

A sealed entry of L1's inbox (kind 3) is sealed to the ticket of the window that Solana's clock is in when
the entry is posted, `window = slot >> K`. Nobody hands the ticket out, and any number of senders seal to one
window. When the window is over, final and locked, each seat gives its key of that window, once
(`slot_encrypt/l1_window_ticket.rs`, `ggm_envelope.rs`).

* **What a seat gives is a function of the windows.** `answer` reads of the log which windows hold a sealed
  entry, and nothing else of it: `answer_of_windows`, `answer_whatever_the_bytes`. A seat that answers with
  a function of an entry's bytes is told apart by two logs that agree on the windows
  (`a_share_of_the_bytes_tells_logs_apart`): that is the per-epoch key this replaces.
* **A window's key is given once, and only for a window that is over and holds something.**
  `empty_window_never_released`, `open_window_never_released`, `released_once`; an entry that L1 takes after
  the window is final is of a later window (`later_entry_is_of_a_later_window`).
* **One verdict, whichever seats' keys read.** `one_verdict`, over an interface `Reading` whose two
  hypotheses are what the Rust shows by arithmetic on a header's coins: inside the reconciliation radius
  every key that a column admits reads its seat's share (`reconciles`), and as many shares as the threshold
  are of one tape (`one_tape`). `line` is an instance with three seats of which two read, four keys a column,
  and tapes that make no header.
* **An envelope is of one entry.** Its body is closed under the vault, the epoch, the window and the 112
  bytes that L1 keeps beside the payload (`Bound`): `sealed_is_read`, `under_another_entry_void`,
  `copied_entry_void`.
-/

namespace PanZk.Zkvm.ClockWindowEnvelope

set_option autoImplicit false

abbrev Bytes := List UInt8

/-! ## The window of a slot, and its ticket -/

/-- `slot >> K`. -/
def windowOf (K slot : Nat) : Nat := slot / 2 ^ K

theorem windowOf_eq_shift (K slot : Nat) : windowOf K slot = slot >>> K :=
  (Nat.shiftRight_eq_div_pow slot K).symm

/-- Window `w` is the slots from `w * 2^K` up to `(w + 1) * 2^K`, the last not among them. -/
theorem windowOf_eq_iff (K slot w : Nat) :
    windowOf K slot = w ↔ w * 2 ^ K ≤ slot ∧ slot < (w + 1) * 2 ^ K := by
  have pos : 0 < 2 ^ K := Nat.two_pow_pos K
  unfold windowOf
  constructor
  · intro h
    subst h
    exact ⟨(Nat.le_div_iff_mul_le pos).mp (Nat.le_refl _), (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)⟩
  · intro ⟨lo, hi⟩
    have a : w ≤ slot / 2 ^ K := (Nat.le_div_iff_mul_le pos).mpr lo
    have b : slot / 2 ^ K < w + 1 := (Nat.div_lt_iff_lt_mul pos).mpr hi
    omega

/-- The ticket of a window where a slab has `2^L` of them: `(window >> L, window mod 2^L)`. -/
def ticketOf (L w : Nat) : Nat × Nat := (w / 2 ^ L, w % 2 ^ L)

/-- Two windows have two tickets: the ticket is a name of the window, and nobody assigns it. -/
theorem ticketOf_injective (L : Nat) {w w' : Nat} (h : ticketOf L w = ticketOf L w') : w = w' := by
  have hd : w / 2 ^ L = w' / 2 ^ L := congrArg Prod.fst h
  have hm : w % 2 ^ L = w' % 2 ^ L := congrArg Prod.snd h
  calc w = 2 ^ L * (w / 2 ^ L) + w % 2 ^ L := (Nat.div_add_mod w (2 ^ L)).symm
    _ = 2 ^ L * (w' / 2 ^ L) + w' % 2 ^ L := by rw [hd, hm]
    _ = w' := Nat.div_add_mod w' (2 ^ L)

/-! ## What a seat gives -/

/-- An entry of L1's inbox: its number, the slot it was posted in, its kind, the 112 bytes that L1 keeps
beside the payload (mint, amount, `refund_to`, `l2_recipient`, kind, decimals), and the payload. -/
structure Entry where
  seq : Nat
  postedSlot : Nat
  kind : Nat
  header : Bytes
  payload : Bytes

/-- Whether the log has a sealed entry (kind 3) posted in window `w`. -/
def holds (K : Nat) (log : List Entry) (w : Nat) : Bool :=
  log.any fun e => e.kind == 3 && windowOf K e.postedSlot == w

/-- What a seat sees when it is asked: the last slot that is final on L1, the windows whose sealed entries
a locked batch has all taken, and L1's inbox. -/
structure Seen where
  final : Nat
  locked : Nat → Bool
  log : List Entry

/-- The release rule. Window `w` is due when L1 is final past its last slot, a lock holds a batch that
took its sealed entries, and it has one. -/
def due (K : Nat) (s : Seen) (w : Nat) : Bool :=
  decide ((w + 1) * 2 ^ K ≤ s.final) && s.locked w && holds K s.log w

/-- A seat's keys of an epoch, by window. A key that was given or erased is `none`. -/
abbrev Store (Key : Type) := Nat → Option Key

variable {Key : Type}

def punctured (keys : Store Key) (w : Nat) : Store Key := fun v => if v = w then none else keys v

/-- What the seat gives for `w`: its key, if the window is due. -/
def gives (K : Nat) (s : Seen) (keys : Store Key) (w : Nat) : Option Key :=
  if due K s w then keys w else none

/-- The keys after that: what was given is gone. -/
def kept (keys : Store Key) (w : Nat) : Option Key → Store Key
  | some _ => punctured keys w
  | none => keys

def said (w : Nat) : Option Key → List (Nat × Key)
  | some k => [(w, k)]
  | none => []

/-- A seat asked for the windows `ws` in turn: the keys it keeps, and what it said. Its message for a
window is a function of its keys and the window; no byte of an entry is an argument of it. -/
def answer (K : Nat) (s : Seen) : Store Key → List Nat → Store Key × List (Nat × Key)
  | keys, [] => (keys, [])
  | keys, w :: ws =>
    ((answer K s (kept keys w (gives K s keys w)) ws).1,
      said w (gives K s keys w) ++ (answer K s (kept keys w (gives K s keys w)) ws).2)

theorem answer_cons (K : Nat) (s : Seen) (keys : Store Key) (w : Nat) (ws : List Nat) :
    answer K s keys (w :: ws) =
      ((answer K s (kept keys w (gives K s keys w)) ws).1,
        said w (gives K s keys w) ++ (answer K s (kept keys w (gives K s keys w)) ws).2) := rfl

/-- **The transcript is a function of the windows.** Two views with the same final slot, the same locks and
the same windows that hold a sealed entry get the same keys from a seat and leave it the same keys,
whatever the entries are otherwise. -/
theorem answer_of_windows (K : Nat) (s s' : Seen) (final : s.final = s'.final) :
    ∀ (ws : List Nat) (keys : Store Key),
      (∀ w ∈ ws, s.locked w = s'.locked w) → (∀ w ∈ ws, holds K s.log w = holds K s'.log w) →
      answer K s keys ws = answer K s' keys ws
  | [], _, _, _ => rfl
  | w :: ws, keys, locked, same => by
    have g : gives K s keys w = gives K s' keys w := by
      unfold gives due
      rw [final, locked w List.mem_cons_self, same w List.mem_cons_self]
    rw [answer_cons, answer_cons, g,
      answer_of_windows K s s' final ws (kept keys w (gives K s' keys w))
        (fun v hv => locked v (List.mem_cons_of_mem _ hv)) (fun v hv => same v (List.mem_cons_of_mem _ hv))]

/-- Rewriting entries without moving them or changing their kind leaves every window as it was. -/
theorem holds_map (K : Nat) (f : Entry → Entry)
    (keeps : ∀ e, (f e).kind = e.kind ∧ (f e).postedSlot = e.postedSlot) (log : List Entry) (w : Nat) :
    holds K (log.map f) w = holds K log w := by
  unfold holds
  rw [List.any_map]
  congr 1
  funext e
  show ((f e).kind == 3 && windowOf K (f e).postedSlot == w) = (e.kind == 3 && windowOf K e.postedSlot == w)
  rw [(keeps e).1, (keeps e).2]

/-- **A crafted payload learns what an honest one does.** Whatever is written in place of the entries'
headers and payloads, a seat gives the same keys. -/
theorem answer_whatever_the_bytes (K : Nat) (s : Seen) (f : Entry → Entry)
    (keeps : ∀ e, (f e).kind = e.kind ∧ (f e).postedSlot = e.postedSlot) (keys : Store Key) (ws : List Nat) :
    answer K { s with log := s.log.map f } keys ws = answer K s keys ws :=
  answer_of_windows K { s with log := s.log.map f } s rfl ws keys (fun _ _ => rfl)
    (fun w _ => holds_map K f keeps s.log w)

/-- A seat that applies its key to what a sender wrote: one number an entry, here the key times the
payload's length. -/
def sharesOfBytes (key : Nat) (log : List Entry) : List Nat := log.map fun e => key * e.payload.length

/-- Such a seat tells apart two logs that agree on every window: what `answer_of_windows` says of a
seat that gives a window's key is false of it. -/
theorem a_share_of_the_bytes_tells_logs_apart :
    ∃ (log log' : List Entry), (∀ K w, holds K log w = holds K log' w) ∧
      ∀ key, key ≠ 0 → sharesOfBytes key log ≠ sharesOfBytes key log' := by
  refine ⟨([⟨0, 0, 3, [], []⟩] : List Entry),
    List.map (fun e : Entry => { e with payload := [0] }) ([⟨0, 0, 3, [], []⟩] : List Entry),
    fun K w => (holds_map K _ (fun _ => ⟨rfl, rfl⟩) _ w).symm, ?_⟩
  intro key nz h
  have h2 : [key * 0] = [key * 1] := h
  have h3 : key * 0 = key * 1 := (List.cons.inj h2).1
  omega

theorem mem_answer (K : Nat) (s : Seen) (w : Nat) (k : Key) :
    ∀ (ws : List Nat) (keys : Store Key), (w, k) ∈ (answer K s keys ws).2 → due K s w = true ∧ keys w = some k
  | [], _, h => nomatch h
  | v :: ws, keys, h => by
    rw [answer_cons] at h
    rcases List.mem_append.mp h with here | later
    · cases g : gives K s keys v with
      | none => rw [g] at here; exact nomatch here
      | some k' =>
        rw [g] at here
        have e : (w, k) = (v, k') := List.mem_singleton.mp here
        cases e
        unfold gives at g
        by_cases d : due K s w = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true d)] at g
          exact ⟨d, g⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false d)] at g
          exact nomatch g
    · obtain ⟨d, has⟩ := mem_answer K s w k ws _ later
      refine ⟨d, ?_⟩
      cases g : gives K s keys v with
      | none => rw [g] at has; exact has
      | some k' =>
        rw [g] at has
        have p : (if w = v then none else keys w) = some k := has
        by_cases e : w = v
        · rw [ite_eq_left_of_eq_true _ _ (eq_true e)] at p
          exact nomatch p
        · rw [ite_eq_right_of_eq_false _ _ (eq_false e)] at p
          exact p

/-- **A window with no sealed entry is never released.** Its keys stay with the seats until the epoch's are
erased. -/
theorem empty_window_never_released (K : Nat) (s : Seen) (w : Nat) (empty : holds K s.log w = false)
    (keys : Store Key) (ws : List Nat) (k : Key) : (w, k) ∉ (answer K s keys ws).2 := by
  intro h
  have d := (mem_answer K s w k ws keys h).1
  unfold due at d
  rw [empty, Bool.and_false] at d
  exact nomatch d

/-- **A window that is not over on a final L1 is never released**: what is sealed to it may still come. -/
theorem open_window_never_released (K : Nat) (s : Seen) (w : Nat) (early : s.final < (w + 1) * 2 ^ K)
    (keys : Store Key) (ws : List Nat) (k : Key) : (w, k) ∉ (answer K s keys ws).2 := by
  intro h
  have d := (mem_answer K s w k ws keys h).1
  unfold due at d
  have late : (w + 1) * 2 ^ K ≤ s.final := by
    cases c : decide ((w + 1) * 2 ^ K ≤ s.final) with
    | true => exact of_decide_eq_true c
    | false => rw [c, Bool.false_and, Bool.false_and] at d; exact nomatch d
  omega

/-- What L1 takes once a window is final is of a later window: the entries that a window's key is given
for are all there when it is given. -/
theorem later_entry_is_of_a_later_window (K w final slot : Nat) (over : (w + 1) * 2 ^ K ≤ final)
    (after : final ≤ slot) : windowOf K slot ≠ w := by
  intro h
  have := ((windowOf_eq_iff K slot w).mp h).2
  omega

theorem gone_stays_gone (K : Nat) (s : Seen) (w : Nat) :
    ∀ (ws : List Nat) (keys : Store Key), keys w = none → (answer K s keys ws).1 w = none
  | [], _, h => h
  | v :: ws, keys, h => by
    rw [answer_cons]
    apply gone_stays_gone K s w ws
    cases gives K s keys v with
    | none => exact h
    | some _ =>
      show (if w = v then none else keys w) = none
      by_cases e : w = v
      · rw [ite_eq_left_of_eq_true _ _ (eq_true e)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false e)]; exact h

theorem given_is_gone (K : Nat) (s : Seen) (w : Nat) (k : Key) :
    ∀ (ws : List Nat) (keys : Store Key), (w, k) ∈ (answer K s keys ws).2 → (answer K s keys ws).1 w = none
  | [], _, h => nomatch h
  | v :: ws, keys, h => by
    rw [answer_cons] at h ⊢
    rcases List.mem_append.mp h with here | later
    · apply gone_stays_gone K s w ws
      cases g : gives K s keys v with
      | none => rw [g] at here; exact nomatch here
      | some k' =>
        rw [g] at here
        have e : (w, k) = (v, k') := List.mem_singleton.mp here
        cases e
        show (if w = w then none else keys w) = none
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    · exact given_is_gone K s w k ws _ later

/-- **A window's key is given once.** After a seat has said it, no view and no list of windows gets it, or
another key of that window, from the seat again. -/
theorem released_once (K : Nat) (s s' : Seen) (keys : Store Key) (ws ws' : List Nat) (w : Nat) (k k' : Key)
    (given : (w, k) ∈ (answer K s keys ws).2) :
    (w, k') ∉ (answer K s' (answer K s keys ws).1 ws').2 := by
  intro again
  have has := (mem_answer K s' w k' ws' _ again).2
  rw [given_is_gone K s w k ws keys given] at has
  exact nomatch has

/-! ## One verdict, whichever seats' keys read -/

/-- How keys read a header. A seat's column admits keys; a key reads a share in a header; a tape has a share
for every seat; as many shares as the threshold determine a tape; and a tape makes one header under the
seats' columns, or none when its coins leave the reconciliation radius. -/
structure Reading (Key Col Tape Head Share : Type) where
  seats : Nat
  threshold : Nat
  admits : Col → Key → Prop
  reads : Nat → Key → Head → Share
  share : Tape → Nat → Share
  through : List (Nat × Share) → Tape
  make : (Nat → Col) → Tape → Option Head
  /-- In a header that a tape makes, every key that a seat's column admits reads the tape's share for that
  seat: the keys of a column differ by less than the radius leaves room for. -/
  reconciles : ∀ (cols : Nat → Col) (T : Tape) (h : Head) (i : Nat) (k : Key),
    make cols T = some h → i < seats → admits (cols i) k → reads i k h = share T i
  /-- A tape's shares for as many distinct seats as the threshold determine it. -/
  one_tape : ∀ (T : Tape) (is : List Nat), is.Nodup → is.length = threshold → (∀ i ∈ is, i < seats) →
    through (is.map fun i => (i, share T i)) = T

variable {Col Tape Head Share Aad Sealed : Type}

/-- Keys that count: as many as the threshold, of distinct seats, each admitted by its seat's column. -/
structure Checked (R : Reading Key Col Tape Head Share) (cols : Nat → Col) (keys : List (Nat × Key)) : Prop where
  distinct : (keys.map Prod.fst).Nodup
  count : keys.length = R.threshold
  seated : ∀ p ∈ keys, p.1 < R.seats
  admitted : ∀ p ∈ keys, R.admits (cols p.1) p.2

/-- Count seats, not distinct (seat, key) pairs. A column can admit
more than one key for a single seat. -/
def checkKeys (R : Reading Key Col Tape Head Share) [∀ c k, Decidable (R.admits c k)]
    (cols : Nat → Col) (keys : List (Nat × Key)) : Bool :=
  decide (keys.length = R.threshold) && decide (keys.map Prod.fst).Nodup &&
    keys.all fun p => decide (p.1 < R.seats) && decide (R.admits (cols p.1) p.2)

theorem checkKeys_iff (R : Reading Key Col Tape Head Share) [∀ c k, Decidable (R.admits c k)]
    (cols : Nat → Col) (keys : List (Nat × Key)) :
    checkKeys R cols keys = true ↔ Checked R cols keys := by
  simp only [checkKeys, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨count, distinct⟩, ok⟩
    exact ⟨distinct, count, fun p hp => (ok p hp).1, fun p hp => (ok p hp).2⟩
  · intro h
    exact ⟨⟨h.count, h.distinct⟩, fun p hp => ⟨h.seated p hp, h.admitted p hp⟩⟩

/-- The tape that keys find in a header. -/
def Reading.found (R : Reading Key Col Tape Head Share) (h : Head) (keys : List (Nat × Key)) : Tape :=
  R.through (keys.map fun p => (p.1, R.reads p.1 p.2 h))

/-- Checked keys find the tape that made the header. -/
theorem Reading.found_eq (R : Reading Key Col Tape Head Share) {cols : Nat → Col} {T : Tape} {h : Head}
    {keys : List (Nat × Key)} (made : R.make cols T = some h) (c : Checked R cols keys) :
    R.found h keys = T := by
  have e : keys.map (fun p => (p.1, R.reads p.1 p.2 h)) = (keys.map Prod.fst).map fun i => (i, R.share T i) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro p hp
    show (p.1, R.reads p.1 p.2 h) = (p.1, R.share T p.1)
    rw [R.reconciles cols T h p.1 p.2 made (c.seated p hp) (c.admitted p hp)]
  unfold Reading.found
  rw [e]
  refine R.one_tape T _ c.distinct ?_ ?_
  · rw [List.length_map]
    exact c.count
  · intro i hi
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
    exact c.seated p hp

/-- A body closed under a tape and what it is bound to: read under the same, and under nothing else. -/
structure Body (Tape Aad Sealed : Type) where
  close : Tape → Aad → Bytes → Sealed
  read : Tape → Aad → Sealed → Option Bytes
  reads_own : ∀ T a m, read T a (close T a m) = some m
  bound : ∀ T a a' m, a' ≠ a → read T a' (close T a m) = none

inductive Verdict where
  | valid (m : Bytes)
  | void
  deriving DecidableEq

/-- What an envelope is, read with `keys`: valid with a plaintext if the tape they find makes its header
again and its body is that tape's under `aad`; void otherwise. -/
def verdict [DecidableEq Head] (R : Reading Key Col Tape Head Share) (B : Body Tape Aad Sealed)
    (cols : Nat → Col) (aad : Aad) (h : Head) (body : Sealed) (keys : List (Nat × Key)) : Verdict :=
  if R.make cols (R.found h keys) = some h then
    match B.read (R.found h keys) aad body with
    | some m => .valid m
    | none => .void
  else .void

/-- **Every quorum reads an envelope alike**: valid with one plaintext under all checked keys, or void
under all. The envelope is any header and body; nobody is assumed to have sealed it. -/
theorem one_verdict [DecidableEq Head] (R : Reading Key Col Tape Head Share) (B : Body Tape Aad Sealed)
    (cols : Nat → Col) (aad : Aad) (h : Head) (body : Sealed) {a b : List (Nat × Key)}
    (ca : Checked R cols a) (cb : Checked R cols b) :
    verdict R B cols aad h body a = verdict R B cols aad h body b := by
  unfold verdict
  by_cases ma : R.make cols (R.found h a) = some h
  · rw [R.found_eq ma cb]
  · by_cases mb : R.make cols (R.found h b) = some h
    · rw [R.found_eq mb ca] at ma
      exact absurd mb ma
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ma), ite_eq_right_of_eq_false _ _ (eq_false mb)]

/-- A failed quorum check gives no verdict. A checked quorum can return
a verdict of void for the envelope. -/
def readChecked [DecidableEq Head] (R : Reading Key Col Tape Head Share)
    [∀ c k, Decidable (R.admits c k)] (B : Body Tape Aad Sealed) (cols : Nat → Col)
    (aad : Aad) (h : Head) (body : Sealed) (keys : List (Nat × Key)) : Option Verdict :=
  if checkKeys R cols keys then some (verdict R B cols aad h body keys) else none

theorem readChecked_unique [DecidableEq Head] (R : Reading Key Col Tape Head Share)
    [∀ c k, Decidable (R.admits c k)] (B : Body Tape Aad Sealed) (cols : Nat → Col)
    (aad : Aad) (h : Head) (body : Sealed) {a b : List (Nat × Key)} {v w : Verdict}
    (left : readChecked R B cols aad h body a = some v)
    (right : readChecked R B cols aad h body b = some w) : v = w := by
  unfold readChecked at left right
  split at left <;> try contradiction
  split at right <;> try contradiction
  cases left
  cases right
  exact one_verdict R B cols aad h body ((checkKeys_iff R cols a).mp (by assumption))
    ((checkKeys_iff R cols b).mp (by assumption))

/-- What a sender sealed is read, by every quorum. -/
theorem sealed_is_read [DecidableEq Head] (R : Reading Key Col Tape Head Share) (B : Body Tape Aad Sealed)
    (cols : Nat → Col) (aad : Aad) (T : Tape) (h : Head) (m : Bytes) (keys : List (Nat × Key))
    (made : R.make cols T = some h) (c : Checked R cols keys) :
    verdict R B cols aad h (B.close T aad m) keys = .valid m := by
  unfold verdict
  rw [R.found_eq made c, ite_eq_left_of_eq_true _ _ (eq_true made), B.reads_own]

/-- The same envelope under anything else than it was sealed under is void, for every quorum. -/
theorem under_another_entry_void [DecidableEq Head] (R : Reading Key Col Tape Head Share)
    (B : Body Tape Aad Sealed) (cols : Nat → Col) (aad aad' : Aad) (T : Tape) (h : Head) (m : Bytes)
    (keys : List (Nat × Key)) (made : R.make cols T = some h) (c : Checked R cols keys) (other : aad' ≠ aad) :
    verdict R B cols aad' h (B.close T aad m) keys = .void := by
  unfold verdict
  rw [R.found_eq made c, ite_eq_left_of_eq_true _ _ (eq_true made), B.bound T aad aad' m other]

/-! ## What an envelope is bound to on L1 -/

/-- `"SSQL1WT1" ‖ vault ‖ epoch ‖ window ‖ entry header`: the vault, its epoch, the window, and the 112
bytes of the entry. -/
structure Bound where
  vault : Bytes
  epoch : Nat
  window : Nat
  header : Bytes
  deriving DecidableEq

/-- What L1 says an entry is bound to. The window is the clock's at the slot the entry was posted in, which
is the window that a kind-3 payload has to name (`OP_ENQUEUE`, checks 233 and 234). -/
def boundOf (vault : Bytes) (epoch K : Nat) (e : Entry) : Bound :=
  ⟨vault, epoch, windowOf K e.postedSlot, e.header⟩

/-- **A copy of an envelope in another entry is void.** Under another header (another payer's refund
address, recipient, mint or amount) or posted in another window, the bytes that were valid for `e` open
nothing for `e'`, whichever seats read. -/
theorem copied_entry_void [DecidableEq Head] (R : Reading Key Col Tape Head Share) (B : Body Tape Bound Sealed)
    (cols : Nat → Col) (vault : Bytes) (epoch K : Nat) (e e' : Entry) (T : Tape) (h : Head) (m : Bytes)
    (keys : List (Nat × Key)) (made : R.make cols T = some h) (c : Checked R cols keys)
    (other : e'.header ≠ e.header ∨ windowOf K e'.postedSlot ≠ windowOf K e.postedSlot) :
    verdict R B cols (boundOf vault epoch K e') h (B.close T (boundOf vault epoch K e) m) keys = .void := by
  apply under_another_entry_void R B cols _ _ T h m keys made c
  intro same
  have hh : e'.header = e.header := congrArg Bound.header same
  have hw : windowOf K e'.postedSlot = windowOf K e.postedSlot := congrArg Bound.window same
  rcases other with o | o
  · exact o hh
  · exact o hw

/-! ## An instance: three seats, two read -/

/-- Shares on a line. A tape is `(x, c)` and its share for seat `i` is `x + (i + 1) * c`. A seat's column
is a number and admits the four keys `k` with `k / 4` that number; the wrap of a seat is its share plus
its column. Two shares give the line. Only a tape with `c = x % 7 + 1` makes a header. -/
def line : Reading Int Int (Int × Int) (List Int) Int where
  seats := 3
  threshold := 2
  admits col k := k / 4 = col
  reads i k h := h.getD i 0 - k / 4
  share T i := match i with
    | 0 => T.1 + T.2
    | 1 => T.1 + 2 * T.2
    | _ => T.1 + 3 * T.2
  through
    | [(0, a), (1, b)] => (2 * a - b, b - a)
    | [(1, a), (0, b)] => (2 * b - a, a - b)
    | [(0, a), (2, b)] => ((3 * a - b) / 2, (b - a) / 2)
    | [(2, a), (0, b)] => ((3 * b - a) / 2, (a - b) / 2)
    | [(1, a), (2, b)] => (3 * a - 2 * b, b - a)
    | [(2, a), (1, b)] => (3 * b - 2 * a, a - b)
    | _ => (0, 0)
  make cols T :=
    if T.2 = T.1 % 7 + 1 then
      some [T.1 + T.2 + cols 0, T.1 + 2 * T.2 + cols 1, T.1 + 3 * T.2 + cols 2]
    else none
  reconciles := by
    intro cols T h i k made lt adm
    obtain ⟨x, c⟩ := T
    by_cases canon : c = x % 7 + 1
    · have made' : some [x + c + cols 0, x + 2 * c + cols 1, x + 3 * c + cols 2] = some h := by
        rw [← made]
        exact (ite_eq_left_of_eq_true _ _ (eq_true canon)).symm
      cases made'
      match i, lt, adm with
      | 0, _, adm =>
        have adm' : k / 4 = cols 0 := adm
        show x + c + cols 0 - k / 4 = x + c
        omega
      | 1, _, adm =>
        have adm' : k / 4 = cols 1 := adm
        show x + 2 * c + cols 1 - k / 4 = x + 2 * c
        omega
      | 2, _, adm =>
        have adm' : k / 4 = cols 2 := adm
        show x + 3 * c + cols 2 - k / 4 = x + 3 * c
        omega
      | n + 3, lt, _ => exact absurd lt (by omega)
    · have none_ : (none : Option (List Int)) = some h := by
        rw [← made]
        exact (ite_eq_right_of_eq_false _ _ (eq_false canon)).symm
      exact nomatch none_
  one_tape := by
    intro T is nd len lt
    obtain ⟨x, c⟩ := T
    match is, nd, len, lt with
    | [i, j], nd, _, lt =>
      have hi : i < 3 := lt i List.mem_cons_self
      have hj : j < 3 := lt j (List.mem_cons_of_mem _ List.mem_cons_self)
      have ne : i ≠ j := by
        intro e
        subst e
        exact (List.nodup_cons.mp nd).1 List.mem_cons_self
      match i, j, hi, hj, ne with
      | 0, 1, _, _, _ =>
        show ((2 * (x + c) - (x + 2 * c), (x + 2 * c) - (x + c)) : Int × Int) = (x, c)
        exact Prod.ext (by show 2 * (x + c) - (x + 2 * c) = x; omega) (by show (x + 2 * c) - (x + c) = c; omega)
      | 1, 0, _, _, _ =>
        show ((2 * (x + c) - (x + 2 * c), (x + 2 * c) - (x + c)) : Int × Int) = (x, c)
        exact Prod.ext (by show 2 * (x + c) - (x + 2 * c) = x; omega) (by show (x + 2 * c) - (x + c) = c; omega)
      | 0, 2, _, _, _ =>
        show (((3 * (x + c) - (x + 3 * c)) / 2, ((x + 3 * c) - (x + c)) / 2) : Int × Int) = (x, c)
        exact Prod.ext (by show (3 * (x + c) - (x + 3 * c)) / 2 = x; omega) (by show ((x + 3 * c) - (x + c)) / 2 = c; omega)
      | 2, 0, _, _, _ =>
        show (((3 * (x + c) - (x + 3 * c)) / 2, ((x + 3 * c) - (x + c)) / 2) : Int × Int) = (x, c)
        exact Prod.ext (by show (3 * (x + c) - (x + 3 * c)) / 2 = x; omega) (by show ((x + 3 * c) - (x + c)) / 2 = c; omega)
      | 1, 2, _, _, _ =>
        show ((3 * (x + 2 * c) - 2 * (x + 3 * c), (x + 3 * c) - (x + 2 * c)) : Int × Int) = (x, c)
        exact Prod.ext (by show 3 * (x + 2 * c) - 2 * (x + 3 * c) = x; omega) (by show (x + 3 * c) - (x + 2 * c) = c; omega)
      | 2, 1, _, _, _ =>
        show ((3 * (x + 2 * c) - 2 * (x + 3 * c), (x + 3 * c) - (x + 2 * c)) : Int × Int) = (x, c)
        exact Prod.ext (by show 3 * (x + 2 * c) - 2 * (x + 3 * c) = x; omega) (by show (x + 3 * c) - (x + 2 * c) = c; omega)
      | 0, 0, _, _, ne => exact absurd rfl ne
      | 1, 1, _, _, ne => exact absurd rfl ne
      | 2, 2, _, _, ne => exact absurd rfl ne
      | n + 3, _, hi, _, _ => exact absurd hi (by omega)
      | _, n + 3, _, hj, _ => exact absurd hj (by omega)

/-- A body that is its tape, what it is bound to and its plaintext, compared as they are. It hides
nothing; it is bound. -/
def plain (Tape Aad : Type) [DecidableEq Tape] [DecidableEq Aad] : Body Tape Aad (Tape × Aad × Bytes) where
  close T a m := (T, a, m)
  read T a b := if b.1 = T ∧ b.2.1 = a then some b.2.2 else none
  reads_own := by
    intro T a m
    exact ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl⟩)
  bound := by
    intro T a a' m other
    exact ite_eq_right_of_eq_false _ _ (eq_false fun h => other h.2.symm)

/-- The seats' columns. Seat 0 admits the keys 40 to 43, seat 1 the keys 80 to 83, seat 2 the keys 120 to 123. -/
def cols3 : Nat → Int := fun i => [10, 20, 30].getD i 0

def entryA : Bound := ⟨[1], 9, 4002, [7]⟩

/-- The header of the tape `(5, 6)` under `cols3`, and a body under `entryA`. -/
def headA : List Int := [21, 37, 53]
def bodyA : (Int × Int) × Bound × Bytes := (plain (Int × Int) Bound).close (5, 6) entryA [1, 2, 3]

def readA (aad : Bound) (h : List Int) (keys : List (Nat × Int)) : Verdict :=
  verdict line (plain (Int × Int) Bound) cols3 aad h bodyA keys

private def checkedA (h : List Int) (keys : List (Nat × Int)) : Option Verdict :=
  letI : ∀ c k, Decidable (line.admits c k) := fun c k => inferInstanceAs (Decidable (k / 4 = c))
  readChecked line (plain (Int × Int) Bound) cols3 entryA h bodyA keys

/-- Two different keys admitted by seat zero still give one seat.
Seat three is outside the roster even with its default column's key. -/
#tooth tooth_quorum_or_void :
    checkedA headA [(0, 40), (2, 123)] = some (.valid [1, 2, 3]) ∧
    checkedA [21, 37, 54] [(0, 40), (1, 80)] = some .void ∧
    checkedA headA [(0, 40), (0, 43)] = none ∧
    checkedA headA [(0, 40), (3, 0)] = none ∧
    checkedA headA [(0, 40), (1, 84)] = none ∧
    checkedA headA [(0, 40)] = none := by decide +kernel

/-- Every two seats read the envelope, with whichever of their columns' keys, in either order. -/
theorem every_two_seats_read_it :
    readA entryA headA [(0, 40), (1, 83)] = .valid [1, 2, 3] ∧
    readA entryA headA [(0, 43), (2, 121)] = .valid [1, 2, 3] ∧
    readA entryA headA [(2, 122), (1, 80)] = .valid [1, 2, 3] := by decide +kernel

/-- A header whose wrap of seat 2 is another: void under every two seats, also under seats 0 and 1, whose
keys do find the tape, because the tape makes another wrap for seat 2. -/
theorem a_wrong_wrap_is_void_for_every_two_seats :
    readA entryA [21, 37, 54] [(0, 40), (1, 80)] = .void ∧
    readA entryA [21, 37, 54] [(0, 40), (2, 120)] = .void ∧
    readA entryA [21, 37, 54] [(1, 80), (2, 120)] = .void := by decide +kernel

/-- A header whose wraps are all of the tape `(5, 9)`, which makes no header: every two seats find that
tape, and the envelope is void. -/
theorem a_tape_that_makes_no_header_is_void :
    line.found [24, 43, 62] [(0, 41), (1, 82)] = (5, 9) ∧
    line.found [24, 43, 62] [(1, 80), (2, 123)] = (5, 9) ∧
    readA entryA [24, 43, 62] [(0, 41), (1, 82)] = .void ∧
    readA entryA [24, 43, 62] [(1, 80), (2, 123)] = .void := by decide +kernel

/-- The same bytes in an entry with another header, or of another window, are void. -/
theorem another_entry_is_void :
    readA { entryA with header := [8] } headA [(0, 40), (1, 83)] = .void ∧
    readA { entryA with window := 4003 } headA [(0, 40), (1, 83)] = .void := by decide +kernel

/-- A seat with keys of the windows 0 to 9, asked for the windows 1, 2, 2 and 3 when L1 is final at slot
200 with 64 slots a window, a lock over the windows 1 and 2, and one sealed entry, posted in slot 130:
it gives the key of window 2, once. Window 1 holds nothing and window 3 is not over. -/
theorem a_seat_gives_the_key_of_a_due_window_once :
    (answer 6 ⟨200, fun w => w == 1 || w == 2, [⟨0, 130, 3, [], [5]⟩, ⟨1, 70, 0, [], []⟩]⟩
      (fun w => if w < 10 then some (100 + w) else none) [1, 2, 2, 3]).2 = [(2, 102)] := by decide +kernel

#assert_std_axioms
  windowOf_eq_iff
  ticketOf_injective
  answer_of_windows
  answer_whatever_the_bytes
  a_share_of_the_bytes_tells_logs_apart
  empty_window_never_released
  open_window_never_released
  later_entry_is_of_a_later_window
  released_once
  one_verdict
  checkKeys_iff
  readChecked_unique
  tooth_quorum_or_void
  sealed_is_read
  under_another_entry_void
  copied_entry_void
  every_two_seats_read_it
  a_wrong_wrap_is_void_for_every_two_seats
  a_tape_that_makes_no_header_is_void
  another_entry_is_void
  a_seat_gives_the_key_of_a_due_window_once

end PanZk.Zkvm.ClockWindowEnvelope
