-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SlotEncryption
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# Sealing an order through the vault alone: the slab whose tickets the vault's log numbers

`SlotEncryption` seals an order to a ticket `(slabId, ticketJ)` that is used once, and a sender comes by a ticket
off-chain, where a ticket service and a node stand before it. Here is the path for a sender that they turn away
(`panzk-zkvm`, `solana_squared::slot_encrypt::ggm_envelope`, `seal_for_l1_forced_seq`). The last slab,
`L1_FORCED_SLAB = 0xFFFF_FFFF`, is the vault's: its ticket `seq` belongs to the entry that the vault's log of
sealed entries numbers `seq`, and the seats commit that slab's columns on the vault when they take their seats. A
sender reads the vault's next number, seals to that ticket and shows no token.

1. **Two namespaces** (`lt_forced_iff_ne`, `ticketPath_disjoint`, `l1_forced_slab_disjoint_from_offchain_tickets`).
   A slab is below the vault's or is the vault's. The off-chain path takes no order on the vault's slab, whatever
   its gate, so a ticket it uses is none of the vault's; and puncturing that ticket, or retiring its whole slab,
   leaves a seat deriving each of the vault's tickets as before. `tooth_token_on_the_vault_slab_takes_its_ticket`
   is an off-chain path that takes the vault's slab.
2. **One entry, one ticket** (`l1_monotonic_log_assigns_unique_single_use_column`, `zero_ticket_server_trust`). An
   entry that the vault's path takes is sealed to the ticket of its own number in the log, and two entries taken
   under one ticket are one entry. The test asks no gate: a sender that reads the next number passes it, and the
   off-chain path would not have taken that order. `tooth_number_past_the_slab_wraps_onto_a_used_ticket` is a
   window past the slab's `2^32` tickets.
3. **What a puncture leaves** (`puncture_covers`, `l1_forced_seal_preserves_s2_leave_out_secrecy`). When a seat
   punctures the vault's ticket `seq`, at its release or when it lapses, it derives that ticket no more and every
   other ticket, the vault's and any other slab's, as before; and of another ticket that the locked batch leaves
   out, fewer than `t` seats hold the key, whatever was released for `seq`.

What the seats' keys hide is counted as in `SlotEncryption`: the seats that hold a ticket's key, not what fewer than
`t` of them compute. And one ticket opens for whoever sealed to it: an order sealed to a number that another entry
takes shares that entry's column and opens with it (`tooth_order_that_loses_its_number_shares_the_column`). The
vault takes one entry a number; what a sender does with an order that lost its number is not stated here.
-/

namespace PanZk.Zkvm.TicketlessL1Seal

set_option autoImplicit false

open PanZk.Zkvm.FractalSolanaSquared (cnt)
open PanZk.Zkvm.BlindSequencing (Votes Locked Follows)
open PanZk.Zkvm.SlotEncryption (isBitPrefix ggmSplitNode ggmPuncture TicketId SingleUseReleaseRule
  excluded_single_use_ticket_stays_sealed)

/-! ## 1. Two namespaces of ticket paths -/

/-- The slab whose tickets the vault's log numbers (`L1_FORCED_SLAB_ID`, `u32::MAX`). -/
def L1_FORCED_SLAB : BitVec 32 := 0xFFFF_FFFF#32

/-- The 64-bit path of a ticket in a seat's tree: the slab above the ticket (`ticket_path`). -/
def ticketPath (slabId ticketJ : BitVec 32) : BitVec 64 := slabId ++ ticketJ

/-- The bits of a word from the highest down, which is the order the tree is walked in (`path_bit`). -/
def bitsOf {w : Nat} (x : BitVec w) : List Bool := (List.range w).map x.getMsbD

/-- The way down the tree to a ticket. -/
def pathBits (slabId ticketJ : BitVec 32) : List Bool := bitsOf (ticketPath slabId ticketJ)

/-- The way down the tree to a slab, which is the first half of the way to each of its tickets. -/
def slabBits (slabId : BitVec 32) : List Bool := bitsOf slabId

/-- The path as the Rust computes it: `(slab_id << 32) | ticket_j`. -/
theorem ticketPath_toNat (slabId ticketJ : BitVec 32) :
    (ticketPath slabId ticketJ).toNat = slabId.toNat <<< 32 ||| ticketJ.toNat :=
  BitVec.toNat_append slabId ticketJ

theorem bitsOf_length {w : Nat} (x : BitVec w) : (bitsOf x).length = w := by simp [bitsOf]

theorem bitsOf_inj {w : Nat} {x y : BitVec w} (h : bitsOf x = bitsOf y) : x = y := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  have := congrArg (fun l => l[i]?) h
  simpa [bitsOf, hi] using this

theorem bitsOf_append {n m : Nat} (x : BitVec n) (y : BitVec m) : bitsOf (x ++ y) = bitsOf x ++ bitsOf y := by
  simp only [bitsOf, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi' : ¬ n ≤ i := Nat.not_le.mpr (List.mem_range.mp hi)
    simp only [BitVec.getMsbD_append, hi', ↓reduceIte]
  · apply List.map_congr_left
    intro i _
    simp [BitVec.getMsbD_append]

theorem pathBits_eq (slabId ticketJ : BitVec 32) : pathBits slabId ticketJ = slabBits slabId ++ bitsOf ticketJ :=
  bitsOf_append slabId ticketJ

theorem pathBits_length (slabId ticketJ : BitVec 32) : (pathBits slabId ticketJ).length = 64 := bitsOf_length _

theorem slabBits_length (slabId : BitVec 32) : (slabBits slabId).length = 32 := bitsOf_length _

/-- A way down the tree names one slab and one ticket. -/
theorem pathBits_inj {s s' j j' : BitVec 32} (h : pathBits s j = pathBits s' j') : s = s' ∧ j = j' := by
  rw [pathBits_eq, pathBits_eq] at h
  have := List.append_inj h (by rw [slabBits_length, slabBits_length])
  exact ⟨bitsOf_inj this.1, bitsOf_inj this.2⟩

theorem ticketPath_inj {s s' j j' : BitVec 32} (h : ticketPath s j = ticketPath s' j') : s = s' ∧ j = j' :=
  pathBits_inj (congrArg bitsOf h)

/-- **Tickets of two slabs are apart**, whichever tickets they are. -/
theorem ticketPath_disjoint {s s' : BitVec 32} (h : s ≠ s') (j j' : BitVec 32) : ticketPath s j ≠ ticketPath s' j' :=
  fun e => h (ticketPath_inj e).1

/-- A slab is below the vault's or is the vault's: the two namespaces leave no slab out and share none. -/
theorem lt_forced_iff_ne (s : BitVec 32) : s < L1_FORCED_SLAB ↔ s ≠ L1_FORCED_SLAB := by
  have hs := s.isLt
  have hF : L1_FORCED_SLAB.toNat = 4294967295 := by decide
  rw [BitVec.lt_def, hF]
  constructor
  · intro h e
    rw [e, hF] at h
    omega
  · intro h
    have : s.toNat ≠ 4294967295 := fun e => h (BitVec.eq_of_toNat_eq (e.trans hF.symm))
    omega

/-- Two paths as the Rust's `ticket_path` gives them. -/
theorem ticket_path_kat :
    ticketPath L1_FORCED_SLAB 7#32 = 0xFFFF_FFFF_0000_0007#64 ∧ ticketPath 3#32 5#32 = 0x0000_0003_0000_0005#64 := by
  decide

/-! ### Prefixes -/

theorem isBitPrefix_append_left : ∀ (a a' c : List Bool), a.length = a'.length →
    isBitPrefix a (a' ++ c) = decide (a = a')
  | [], [], c, _ => by cases c <;> rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, c, h => by
    have ih := isBitPrefix_append_left xs ys c (by simpa using h)
    simp only [List.cons_append, isBitPrefix, ih]
    cases x <;> cases y <;> simp

theorem isBitPrefix_of_length_eq (p q : List Bool) (h : p.length = q.length) : isBitPrefix p q = decide (p = q) := by
  have := isBitPrefix_append_left p q [] h
  rwa [List.append_nil] at this

/-- One ticket's path is under another's only when they are one ticket. -/
theorem ticket_under_ticket (s j s' j' : BitVec 32) :
    isBitPrefix (pathBits s j) (pathBits s' j') = decide (s = s' ∧ j = j') := by
  rw [isBitPrefix_of_length_eq _ _ (by rw [pathBits_length, pathBits_length])]
  by_cases h : s = s' ∧ j = j'
  · rw [decide_eq_true h, h.1, h.2]; simp
  · rw [decide_eq_false h]
    exact decide_eq_false fun e => h (pathBits_inj e)

/-- A ticket's path is under a slab's only when it is that slab's ticket. -/
theorem ticket_under_slab (s s' j' : BitVec 32) : isBitPrefix (slabBits s) (pathBits s' j') = decide (s = s') := by
  rw [pathBits_eq, isBitPrefix_append_left _ _ _ (by rw [slabBits_length, slabBits_length])]
  by_cases h : s = s'
  · rw [decide_eq_true h, h]; simp
  · rw [decide_eq_false h]
    exact decide_eq_false fun e => h (bitsOf_inj e)

/-! ## 2. What a puncture keeps -/

/-- What a puncture of the subtree at `target` keeps of one retained node: nothing of a node inside that subtree, a
node elsewhere whole, and of a node above it the siblings off the way down (`GgmTicketMaster::puncture_prefix`, for
a ticket's 64 bits and for a slab's 32). -/
def punctureNode : List Bool → List Bool → List (List Bool)
  | _, [] => []
  | [], b :: bs => [!b] :: (punctureNode [] bs).map (b :: ·)
  | a :: as, b :: bs => if a == b then (punctureNode as bs).map (a :: ·) else [a :: as]

/-- The retained nodes after a puncture. -/
def puncture (nodes : List (List Bool)) (target : List Bool) : List (List Bool) :=
  nodes.flatMap (punctureNode · target)

/-- Whether the retained nodes still derive the leaf at `q`. -/
def covers (nodes : List (List Bool)) (q : List Bool) : Bool := nodes.any (isBitPrefix · q)

theorem covers_map_cons (b c : Bool) (subs : List (List Bool)) (cs : List Bool) :
    covers (subs.map (b :: ·)) (c :: cs) = ((b == c) && covers subs cs) := by
  induction subs with
  | nil => simp [covers]
  | cons s ss ih =>
    simp only [covers] at ih
    simp only [covers, List.map_cons, List.any_cons, isBitPrefix, ih]
    cases (b == c) <;> simp

theorem punctureNode_covers : ∀ (pfx target q : List Bool), target.length ≤ q.length →
    covers (punctureNode pfx target) q = (isBitPrefix pfx q && !isBitPrefix target q)
  | pfx, [], q, _ => by cases pfx <;> simp [punctureNode, covers, isBitPrefix]
  | _, _ :: _, [], h => by simp at h
  | [], b :: bs, c :: cs, h => by
    have ih := punctureNode_covers [] bs cs (by simpa using h)
    simp only [covers] at ih
    simp only [punctureNode, covers, List.any_cons, isBitPrefix, Bool.true_and] at ih ⊢
    have hm := covers_map_cons b c (punctureNode [] bs) cs
    simp only [covers] at hm
    rw [hm, ih]
    cases b <;> cases c <;> simp
  | a :: as, b :: bs, c :: cs, h => by
    have ih := punctureNode_covers as bs cs (by simpa using h)
    unfold punctureNode
    by_cases hab : (a == b) = true
    · have e : a = b := eq_of_beq hab
      subst e
      simp only [beq_self_eq_true, ↓reduceIte, covers_map_cons, ih, isBitPrefix]
      cases (a == c) <;> simp
    · simp only [Bool.not_eq_true] at hab
      simp only [hab, Bool.false_eq_true, ↓reduceIte, covers, List.any_cons, List.any_nil, Bool.or_false, isBitPrefix]
      cases a <;> cases b <;> cases c <;> simp_all

/-- **What a puncture keeps.** After the subtree at `target` is punctured, the retained nodes derive a leaf exactly
when they derived it before and it is not in that subtree. Nothing is asked of the retained nodes, so this holds
after any punctures before it, of tickets and of whole slabs. -/
theorem puncture_covers (nodes : List (List Bool)) (target q : List Bool) (h : target.length ≤ q.length) :
    covers (puncture nodes target) q = (covers nodes q && !isBitPrefix target q) := by
  induction nodes with
  | nil => simp [puncture, covers]
  | cons pfx rest ih =>
    have hp := punctureNode_covers pfx target q h
    simp only [puncture, covers] at ih hp ⊢
    simp only [List.flatMap_cons, List.any_append, List.any_cons, hp, ih]
    cases isBitPrefix pfx q <;> cases (rest.any fun r => isBitPrefix r q) <;> cases isBitPrefix target q <;> rfl

/-- On a node no deeper than the target this is `SlotEncryption.ggmSplitNode`. -/
theorem punctureNode_eq_ggmSplitNode : ∀ (pfx target : List Bool), pfx.length ≤ target.length →
    punctureNode pfx target = ggmSplitNode pfx target
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], b :: bs, _ => by
    simp only [punctureNode, ggmSplitNode, punctureNode_eq_ggmSplitNode [] bs (Nat.zero_le _)]
  | a :: as, b :: bs, h => by
    simp only [punctureNode, ggmSplitNode, punctureNode_eq_ggmSplitNode as bs (by simpa using h)]

/-- And on such nodes the puncture is `SlotEncryption.ggmPuncture`. -/
theorem puncture_eq_ggmPuncture (nodes : List (List Bool)) (target : List Bool)
    (h : ∀ pfx ∈ nodes, pfx.length ≤ target.length) : puncture nodes target = ggmPuncture nodes target := by
  induction nodes with
  | nil => rfl
  | cons pfx rest ih =>
    have hr := ih fun p hp => h p (List.mem_cons_of_mem pfx hp)
    simp only [puncture, ggmPuncture] at hr ⊢
    simp only [List.flatMap_cons, hr, punctureNode_eq_ggmSplitNode pfx target (h pfx List.mem_cons_self)]

/-! ## 3. Who is let in, and under which number -/

/-- A blind token, as far as the addressing goes: the slab it was paid for. -/
structure BlindTicketToken where
  slabId : BitVec 32
  serial : Nat
  deriving DecidableEq

/-- A sealed order: the ticket it is sealed to, the token it shows if any, and what it carries. -/
structure Envelope (P : Type) where
  slabId : BitVec 32
  ticketJ : BitVec 32
  token : Option BlindTicketToken
  body : P

/-- Whoever stands before the off-chain path: the ticket service and the node that takes orders. Nothing is assumed
of it; it may turn every order away. -/
abbrev Gate (P : Type) := Envelope P → Bool

/-- The off-chain path takes an order that its gate lets through, on a slab other than the vault's, whose token (if
it shows one) is of that slab (`seal_single_use_ticket`, `TicketMintKeypair::verify_and_redeem`). -/
def offchainAccepts {P : Type} (gate : Gate P) (e : Envelope P) : Bool :=
  gate e && e.slabId != L1_FORCED_SLAB &&
    match e.token with
    | some tok => tok.slabId == e.slabId
    | none => true

/-- The vault's path takes the entry that its log numbers `seq` when the entry shows no token and is sealed to the
ticket `seq` of the vault's slab, a ticket of the window the seats committed columns for
(`verify_l1_forced_envelope`). No gate is asked. -/
def l1Accepts {P : Type} (window seq : Nat) (e : Envelope P) : Bool :=
  e.token.isNone && e.slabId == L1_FORCED_SLAB && e.ticketJ == BitVec.ofNat 32 seq && decide (seq < window)

/-- What a sender makes for the number `seq` (`seal_for_l1_forced_seq`). -/
def forcedEnvelope {P : Type} (seq : Nat) (body : P) : Envelope P :=
  { slabId := L1_FORCED_SLAB, ticketJ := BitVec.ofNat 32 seq, token := none, body }

theorem offchain_slab_lt {P : Type} {gate : Gate P} {e : Envelope P} (h : offchainAccepts gate e = true) :
    e.slabId < L1_FORCED_SLAB := by
  rw [lt_forced_iff_ne]
  simp only [offchainAccepts, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact h.1.2

theorem l1Accepts_iff {P : Type} {window seq : Nat} {e : Envelope P} :
    l1Accepts window seq e = true ↔
      e.token = none ∧ e.slabId = L1_FORCED_SLAB ∧ e.ticketJ = BitVec.ofNat 32 seq ∧ seq < window := by
  simp [l1Accepts, and_assoc]

theorem ofNat32_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : BitVec.ofNat 32 a = BitVec.ofNat 32 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- **1. The off-chain path does not reach the vault's tickets.** An order that the off-chain path takes, whatever
its gate, is on a slab below the vault's. Its ticket is none of the vault's; and when that ticket is punctured, or
its whole slab retired, a seat derives each of the vault's tickets as it did before. -/
theorem l1_forced_slab_disjoint_from_offchain_tickets {P : Type} (gate : Gate P) (e : Envelope P)
    (h : offchainAccepts gate e = true) (seq : BitVec 32) (nodes : List (List Bool)) :
    e.slabId < L1_FORCED_SLAB ∧
      ticketPath e.slabId e.ticketJ ≠ ticketPath L1_FORCED_SLAB seq ∧
      covers (puncture nodes (pathBits e.slabId e.ticketJ)) (pathBits L1_FORCED_SLAB seq) =
        covers nodes (pathBits L1_FORCED_SLAB seq) ∧
      covers (puncture nodes (slabBits e.slabId)) (pathBits L1_FORCED_SLAB seq) =
        covers nodes (pathBits L1_FORCED_SLAB seq) := by
  have hlt := offchain_slab_lt h
  have hne : e.slabId ≠ L1_FORCED_SLAB := (lt_forced_iff_ne _).mp hlt
  refine ⟨hlt, ticketPath_disjoint hne _ _, ?_, ?_⟩
  · rw [puncture_covers _ _ _ (by rw [pathBits_length, pathBits_length]; exact Nat.le_refl _),
      ticket_under_ticket, decide_eq_false (fun c => hne c.1)]
    simp
  · rw [puncture_covers _ _ _ (by rw [slabBits_length, pathBits_length]; decide), ticket_under_slab,
      decide_eq_false hne]
    simp

/-- **2. One entry, one ticket.** Let a vault's log hold the sealed entries `log`, numbered from `first` in the
order it took them, and let the window be no more than the `2^32` tickets of a slab. An entry that the vault's path
takes shows no token and is sealed to the ticket of its own number; and two entries that it takes and that are
sealed to one ticket are one entry of the log. -/
theorem l1_monotonic_log_assigns_unique_single_use_column {P : Type} (first window : Nat) (hw : window ≤ 2 ^ 32)
    (log : List (Envelope P)) {a b : Nat} {ea eb : Envelope P} (ha : log[a]? = some ea) (hb : log[b]? = some eb)
    (hacc : l1Accepts window (first + a) ea = true) (hacc' : l1Accepts window (first + b) eb = true) :
    ea.token = none ∧
      ticketPath ea.slabId ea.ticketJ = ticketPath L1_FORCED_SLAB (BitVec.ofNat 32 (first + a)) ∧
      (ticketPath ea.slabId ea.ticketJ = ticketPath eb.slabId eb.ticketJ → a = b ∧ ea = eb) := by
  obtain ⟨ht, hs, hj, hlt⟩ := l1Accepts_iff.mp hacc
  obtain ⟨_, _, hj', hlt'⟩ := l1Accepts_iff.mp hacc'
  refine ⟨ht, by rw [hs, hj], fun hp => ?_⟩
  have hjj := (ticketPath_inj hp).2
  rw [hj, hj'] at hjj
  have hab : a = b := by
    have := ofNat32_inj (by omega) (by omega) hjj
    omega
  subst hab
  rw [ha] at hb
  exact ⟨rfl, Option.some.inj hb⟩

/-- **No ticket service is asked.** Whatever the gate of the off-chain path does, a sender that reads the vault's
next number `seq`, inside the window, makes an entry that the vault's path takes. It shows no token, the test it
passes has no gate in it, and the off-chain path would not have taken it. -/
theorem zero_ticket_server_trust {P : Type} (gate : Gate P) (window seq : Nat) (hroom : seq < window) (body : P) :
    (forcedEnvelope seq body).token = none ∧
      l1Accepts window seq (forcedEnvelope seq body) = true ∧
      offchainAccepts gate (forcedEnvelope seq body) = false := by
  refine ⟨rfl, l1Accepts_iff.mpr ⟨rfl, rfl, rfl, hroom⟩, ?_⟩
  simp [offchainAccepts, forcedEnvelope]

/-! ## 4. What a puncture of the vault's ticket leaves -/

/-- A ticket as `SlotEncryption` names it. -/
def ticketId (slabId ticketJ : BitVec 32) : TicketId := ⟨slabId.toNat, ticketJ.toNat⟩

theorem ticketId_inj {s s' j j' : BitVec 32} (h : ticketId s j = ticketId s' j') : s = s' ∧ j = j' := by
  simp only [ticketId, TicketId.mk.injEq] at h
  exact ⟨BitVec.eq_of_toNat_eq h.1, BitVec.eq_of_toNat_eq h.2⟩

/-- **3. A puncture of the vault's ticket leaves every other ticket as it was.** A seat punctures the vault's
ticket `seq`, at its release or when it lapses, from whatever nodes it retains. It derives that ticket no more.
Any other ticket `(slab, j)`, another of the vault's or one of any other slab, it derives exactly when it did
before; and when the locked batch leaves that ticket out, the seats `S` that hold its key (`hS`: a seat that is not
corrupt holds it only by having released it) are no more than the `f` corrupt ones and fewer than `t`, whatever
was released for `seq`. -/
theorem l1_forced_seal_preserves_s2_leave_out_secrecy {n q f t : Nat} {corrupt : Nat → Bool} {V : Votes}
    {included : Nat → TicketId → Bool} {relTk : TicketId → Nat → Bool} (hV : Follows n q corrupt V)
    (hR : SingleUseReleaseRule n q corrupt V included relTk) (hC : cnt n corrupt ≤ f) (hq : n + f + 1 ≤ 2 * q)
    (hf : f < q) (hft : f < t) {r v : Nat} (hv : Locked n q V r v) (nodes : List (List Bool))
    (seq slab j : BitVec 32) (hother : ¬(slab = L1_FORCED_SLAB ∧ j = seq))
    (hexcl : included v (ticketId slab j) = false) (S : Nat → Bool)
    (hS : ∀ i, i < n → S i = true → corrupt i = true ∨ relTk (ticketId slab j) i = true) :
    covers (puncture nodes (pathBits L1_FORCED_SLAB seq)) (pathBits L1_FORCED_SLAB seq) = false ∧
      covers (puncture nodes (pathBits L1_FORCED_SLAB seq)) (pathBits slab j) = covers nodes (pathBits slab j) ∧
      cnt n S ≤ f ∧ cnt n S < t := by
  have hlen : ∀ s' j' : BitVec 32, (pathBits L1_FORCED_SLAB seq).length ≤ (pathBits s' j').length := fun s' j' => by
    rw [pathBits_length, pathBits_length]; exact Nat.le_refl _
  refine ⟨?_, ?_, excluded_single_use_ticket_stays_sealed hV hR hC hq hf hft hv hexcl S hS⟩
  · rw [puncture_covers _ _ _ (hlen _ _), ticket_under_ticket, decide_eq_true ⟨rfl, rfl⟩]
    simp
  · rw [puncture_covers _ _ _ (hlen _ _), ticket_under_ticket,
      decide_eq_false (fun c => hother ⟨c.1.symm, c.2.symm⟩)]
    simp

/-! ## What the conditions are for -/

/-- **An off-chain path that takes the vault's slab uses up a ticket of the log.** A seat that holds the whole tree
derives the vault's ticket 5; once it punctures the ticket `(0xFFFF_FFFF, 5)` for an order of the off-chain path,
it does not, and the entry that the log numbers 5 has no key. -/
#tooth tooth_token_on_the_vault_slab_takes_its_ticket :
    covers [[]] (pathBits L1_FORCED_SLAB 5#32) = true ∧
      covers (puncture [[]] (pathBits L1_FORCED_SLAB 5#32)) (pathBits L1_FORCED_SLAB 5#32) = false :=
  ⟨rfl, by
    rw [puncture_covers _ _ _ (Nat.le_refl _), ticket_under_ticket, decide_eq_true ⟨rfl, rfl⟩]
    simp⟩

/-- **A window past the slab's tickets gives two entries one ticket.** With a window of `2^32 + 6`, the entry
numbered `2^32 + 5` is taken under the ticket 5, which is the entry numbered 5's. -/
#tooth tooth_number_past_the_slab_wraps_onto_a_used_ticket :
    l1Accepts (2 ^ 32 + 6) 5 (forcedEnvelope 5 ()) = true ∧
      l1Accepts (2 ^ 32 + 6) (2 ^ 32 + 5) (forcedEnvelope 5 ()) = true := by
  decide

/-- **A gate that turns every order away, and the vault's path beside it.** -/
#tooth tooth_gate_that_turns_every_order_away :
    (∀ e : Envelope Unit, offchainAccepts (fun _ => false) e = false) ∧
      l1Accepts 1 0 (forcedEnvelope 0 ()) = true :=
  ⟨fun e => by simp [offchainAccepts], by decide⟩

/-- **An order that loses its number shares the column.** Two senders seal to the number 5. The vault takes one of
them under 5, and the other, at 6, it does not take; both are sealed to the one ticket, whose keys the seats
release for the first. -/
#tooth tooth_order_that_loses_its_number_shares_the_column :
    ticketPath (forcedEnvelope 5 1).slabId (forcedEnvelope 5 1).ticketJ =
        ticketPath (forcedEnvelope 5 2).slabId (forcedEnvelope 5 2).ticketJ ∧
      l1Accepts 8 5 (forcedEnvelope 5 1) = true ∧ l1Accepts 8 6 (forcedEnvelope 5 2) = false := by
  decide

#assert_std_axioms ticketPath_toNat bitsOf_inj bitsOf_append pathBits_inj ticketPath_inj ticketPath_disjoint
  lt_forced_iff_ne ticket_path_kat isBitPrefix_append_left ticket_under_ticket ticket_under_slab
  punctureNode_covers puncture_covers punctureNode_eq_ggmSplitNode puncture_eq_ggmPuncture offchain_slab_lt
  l1Accepts_iff ofNat32_inj l1_forced_slab_disjoint_from_offchain_tickets
  l1_monotonic_log_assigns_unique_single_use_column zero_ticket_server_trust ticketId_inj
  l1_forced_seal_preserves_s2_leave_out_secrecy tooth_token_on_the_vault_slab_takes_its_ticket
  tooth_number_past_the_slab_wraps_onto_a_used_ticket tooth_gate_that_turns_every_order_away
  tooth_order_that_loses_its_number_shares_the_column

end PanZk.Zkvm.TicketlessL1Seal
