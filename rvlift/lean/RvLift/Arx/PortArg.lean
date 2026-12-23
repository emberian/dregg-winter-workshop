import RvLift.Arx.PortTwist
import Dsig.Piop.TwistMemPort
import Dsig.Compiler.SlabKey
import Dsig.Compiler.Arx

/-!
# The call `rvmem`: the memory coprocessor discharges the port's contract

A key that makes port accesses has one call `rvmem`: its parameters are the image (`memParams`), its
input words the accesses in order, three words each (`triples`). `MemRel` is what the receiver's
theorems read of a node that accepts such a call: the accesses meet the port's contract from that
image. This module derives it from the coprocessor's acceptance.

`PortLayout` is what the call's proof names beside the image: a page table, the widths of the digits
of a cell's number in its page, the size of the host segment and of the trace, and the host positions
of the call's words. `PortLayout.ok` is the receiver's check of it. `PortLayout.port` is the instance
of `Dsig.Piop.Twist.Shared.MemPort` it stands for: the page number is Twist's top digit, so the page
table is that digit's table (`tabAddr_page`), and the cycles past the last access read its cell again.
`PortAccepted`: more challenges than the coprocessor's error share are accepted with both of its
output claims true. `portValid_of_accepted`: then the accesses are `PortValid`, by `memPort_sound`,
`portValid_of_reads` and the tie of addresses to indices. `MemAccepted R e` says the node accepts an
`rvmem` call only so; `memRel_of_accepted` is `MemRel R e`.
-/

namespace RvLift.Arx

open RvLift RvLift.Isa Dsig.Compiler.Arx Dsig.BinField
open Dsig.Piop (CommRingOps.zero CommRingOps.one)
open Dsig.Piop.MemTwist (TOp Reads)
open Dsig.Piop.Twist (NodesDistinct tuples)
open Dsig.Piop.Twist.Shared (MemPort MProver tabAddr lwF)
open Dsig.Compiler.SlabKey (Rels)

set_option autoImplicit false

/-! ## The call -/

/-- The parameters of the `rvmem` call: the image's segments (address, size, flags, file bytes),
from which the node's memory argument takes the initial cells and the keys the port holds. -/
def memParams (e : Elf) : List UInt8 :=
  e.segments.flatMap fun s => u64le s.vaddr.toNat ++ u64le s.memsz.toNat ++ u32le s.flags.toNat ++
    u64le s.data.size ++ s.data.data.toList

/-- Words read in threes as port accesses: key, read, written. -/
def triples : List Word → List PW
  | k :: r :: w :: t => ⟨k, r, w⟩ :: triples t
  | _ => []

/-- **The node's memory argument.** Every instance of the call `rvmem` under the image's parameters
that the node accepts reads its input words as port accesses (key, read, written, in order) that
meet the port's contract from that image (`PortValid`: consistent memory, access `j` at time
`j + 1`, from the image's cells on keys the port holds). `memRel_of_accepted` derives it from the
coprocessor's acceptance. -/
def MemRel (R : Rels) (e : Elf) : Prop :=
  ∀ i o, R "rvmem" (memParams e) i o → PortValid e (triples i)

/-- Host positions read in threes. -/
def posTriples : List Nat → List (Nat × Nat × Nat)
  | a :: b :: c :: t => (a, b, c) :: posTriples t
  | _ => []

theorem triples_map (h : Nat → Word) : ∀ ws : List Nat,
    triples (ws.map h) = (posTriples ws).map fun x => ⟨h x.1, h x.2.1, h x.2.2⟩
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: t => by simp only [List.map_cons, triples, posTriples, triples_map h t]

theorem posTriples_mem {n : Nat} : ∀ {ws : List Nat}, (∀ a ∈ ws, a < n) →
    ∀ x ∈ posTriples ws, x.1 < n ∧ x.2.1 < n ∧ x.2.2 < n
  | [], _, x, hx => by cases hx
  | [_], _, x, hx => by cases hx
  | [_, _], _, x, hx => by cases hx
  | a :: b :: c :: t, h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h _ (by simp), h _ (by simp), h _ (by simp)⟩
    · exact posTriples_mem (fun y hy => h y (by simp [hy])) x hx

/-- Positions whose count is a multiple of three are all read: none is left over. -/
theorem posTriples_length : ∀ {ws : List Nat}, ws.length % 3 = 0 → ws.length = 3 * (posTriples ws).length
  | [], _ => rfl
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | _ :: _ :: _ :: t, h => by
    have := posTriples_length (ws := t) (by simp only [List.length_cons] at h; omega)
    simp only [posTriples, List.length_cons]
    omega

/-! ## A page table as digit tables -/

/-- The tables of the digits: a digit of the cell's number, from bit `s` on, gives those bits of the
address; the digit after them is the page's number. -/
def pageTabs (pages : List Word) (lows : List Nat) (s : Nat) (c v : Nat) : Word :=
  if c < lows.length then BitVec.ofNat 64 (2 ^ (s + (lows.take c).sum) * v) else pages.getD v 0

theorem xor_eq_add {t q x : Nat} (hx : x < 2 ^ t) : x ^^^ 2 ^ t * q = x + 2 ^ t * q := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.add_comm, Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul]
  by_cases hi : i < t
  · simp [hi, Nat.not_le.2 hi]
  · simp [hi, Nat.le_of_not_lt hi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))]

theorem tabAddr_pages (pages : List Word) (h : Nat) : ∀ (lows : List Nat) (s k : Nat),
    tabAddr (lows ++ [h]) (pageTabs pages lows s) k
      = pages.getD (k / 2 ^ lows.sum % 2 ^ h) 0 ^^^ BitVec.ofNat 64 (2 ^ s * (k % 2 ^ lows.sum))
  | [], s, k => by
    show pages.getD (k % 2 ^ h) 0 ^^^ 0#64 = _
    simp [Nat.mod_one]
  | w :: ws, s, k => by
    have ht : (fun c => pageTabs pages (w :: ws) s (c + 1)) = pageTabs pages ws (s + w) := by
      funext c v
      simp only [pageTabs, List.length_cons, Nat.add_lt_add_iff_right, List.take_succ_cons, List.sum_cons, Nat.add_assoc]
    show pageTabs pages (w :: ws) s 0 (k % 2 ^ w) ^^^ tabAddr (ws ++ [h]) (fun c => pageTabs pages (w :: ws) s (c + 1)) (k / 2 ^ w) = _
    rw [ht, tabAddr_pages pages h ws (s + w) (k / 2 ^ w)]
    have h0 : pageTabs pages (w :: ws) s 0 (k % 2 ^ w) = BitVec.ofNat 64 (2 ^ s * (k % 2 ^ w)) := by
      simp [pageTabs]
    have hl : 2 ^ s * (k % 2 ^ w) < 2 ^ (s + w) := by
      rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
    have hs : 2 ^ s * (k % 2 ^ w) ^^^ 2 ^ (s + w) * (k / 2 ^ w % 2 ^ ws.sum) = 2 ^ s * (k % 2 ^ (w :: ws).sum) := by
      rw [xor_eq_add hl, List.sum_cons, Nat.pow_add 2 w, Nat.mod_mul, Nat.mul_add, Nat.pow_add, Nat.mul_assoc]
    rw [h0, ← hs, BitVec.ofNat_xor, List.sum_cons, Nat.pow_add 2 w ws.sum, Nat.div_div_eq_div_mul]
    rw [← BitVec.xor_assoc, BitVec.xor_comm (BitVec.ofNat 64 (2 ^ s * (k % 2 ^ w))), BitVec.xor_assoc]

/-- **The page table is the top digit's table.** -/
theorem tabAddr_page {m : PageMap} {lows : List Nat} (hl : lows.sum = m.low) {k : Nat} (hk : k < 2 ^ m.bits) :
    tabAddr (lows ++ [m.high]) (pageTabs m.pages lows 3) k = m.addr k := by
  rw [tabAddr_pages, hl, PageMap.addr, Nat.mod_eq_of_lt]
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← Nat.pow_add]; exact hk

/-! ## What the proof names, and its check -/

/-- The page table, the digits of a cell's number, the host's `2^k` words, the `2^τ` cycles and the
host positions of the call's words. -/
structure PortLayout where
  map : PageMap
  lows : List Nat
  k : Nat
  τ : Nat
  ws : List Nat

namespace PortLayout

variable (L : PortLayout)

/-- Twist's digits: the cell's number, then the page's. -/
def digits : List Nat := L.lows ++ [L.map.high]

/-- The receiver's check: the page table's, the digits' widths (their indicators fit one word), the
accesses' count and positions, and that every word of the call is in an access (`posTriples_length`). -/
def ok (e : Elf) : Bool :=
  L.map.ok e && L.lows.sum == L.map.low && L.digits.all (0 < ·) && decide ((L.digits.map fun w => 2 ^ w - 1).sum ≤ 64) &&
    decide (0 < (posTriples L.ws).length) && decide ((posTriples L.ws).length ≤ 2 ^ L.τ) && L.ws.all (· < 2 ^ L.k) &&
    L.ws.length % 3 == 0

/-- The host words of cycle `j`: access `j`, and past the last one a read of what it wrote. -/
def cycle (j : Nat) : Nat × Nat × Nat :=
  match (posTriples L.ws)[j]? with
  | some x => x
  | none => let x := (posTriples L.ws).getLastD (0, 0, 0); (x.1, x.2.2, x.2.2)

/-- The coprocessor's instance on the host words `host` and the digits' words `dig`. -/
noncomputable def port (F : ChallengeField) (e : Elf) (host dig : Nat → Word) : MemPort F.E where
  cs := L.digits
  τ := L.τ
  k := L.k
  host := host
  dig := dig
  key j := (L.cycle j).1
  rd j := (L.cycle j).2.1
  wr j := (L.cycle j).2.2
  init i := e.cell (L.map.addr i)
  tabs := pageTabs L.map.pages L.lows 3
  lw := lwF F

end PortLayout

/-- The verifier's nodes: `0`, `1`, and distinct on every index of a word. -/
structure Nodes (F : ChallengeField) (node : Nat → F.E) : Prop where
  zero : node 0 = CommRingOps.zero
  one : node 1 = CommRingOps.one
  distinct : ∀ n, n ≤ 2 ^ 64 → NodesDistinct node n

/-- **The coprocessor is accepted** on the host words `host`: for some digits' words and prover
strategy, the challenges on which its verifier accepts and its two output claims (on the digits'
segment and on the host) are true are more than its error share. -/
def PortAccepted (F : ChallengeField) (node : Nat → F.E) (e : Elf) (L : PortLayout) (host : Nat → Word) : Prop :=
  ∃ (dig : Nat → Word) (P : MProver F.E),
    (L.port F e host dig).errorNumerator * F.elems.length ^ (L.port F e host dig).len
      < ((tuples F.elems (L.port F e host dig).len).filter fun t =>
          decide ((L.port F e host dig).Accepts P node t ∧ (L.port F e host dig).Opens P t)).length * F.elems.length

theorem PortLayout.cycle_lt {L : PortLayout} (h0 : 0 < (posTriples L.ws).length) (hw : ∀ a ∈ L.ws, a < 2 ^ L.k) (j : Nat) :
    (L.cycle j).1 < 2 ^ L.k ∧ (L.cycle j).2.1 < 2 ^ L.k ∧ (L.cycle j).2.2 < 2 ^ L.k := by
  unfold PortLayout.cycle
  split
  · rename_i x hx
    exact posTriples_mem hw x (List.mem_of_getElem? hx)
  · have hne : posTriples L.ws ≠ [] := List.length_pos_iff.1 h0
    have hm : (posTriples L.ws).getLastD (0, 0, 0) ∈ posTriples L.ws := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]; exact List.getLast_mem hne
    obtain ⟨a, _, c⟩ := posTriples_mem hw _ hm
    exact ⟨a, c, c⟩

theorem used_eq (F : ChallengeField) (e : Elf) (L : PortLayout) (host dig : Nat → Word) :
    (L.port F e host dig).inst.rowUsed = 64 + (L.digits.map fun w => 2 ^ w - 1).sum := by
  show 2 ^ 6 * 1 + ((List.range L.digits.length).map fun i => 2 ^ L.digits.getD i 0 - 1).sum = _
  congr 2
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

theorem length_le_sum : ∀ l : List Nat, (∀ w ∈ l, 0 < w) → l.length ≤ (l.map fun w => 2 ^ w - 1).sum
  | [], _ => Nat.le_refl _
  | w :: l, h => by
    have h1 := h w (by simp)
    have h2 := length_le_sum l fun x hx => h x (by simp [hx])
    have : 2 ≤ 2 ^ w := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) h1
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- **An accepted memory call meets the port's contract.** For a checked layout (`hok`) on which the
coprocessor is accepted (`hacc`), the accesses the call's words spell are `PortValid` from the image.
Who discharges the hypotheses: `hok` the receiver runs; `hn` is `nodes_bin320` or `nodes_bin192`;
`hacc` is the proof system's: the coprocessor's checks and the opening of its two claims. -/
theorem portValid_of_accepted {F : ChallengeField} {node : Nat → F.E} (hn : Nodes F node) {e : Elf} {L : PortLayout}
    (hok : L.ok e = true) {host : Nat → Word} (hacc : PortAccepted F node e L host) :
    PortValid e (triples (L.ws.map host)) := by
  obtain ⟨dig, P, hcount⟩ := hacc
  simp only [PortLayout.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hm, hlow⟩, hpos⟩, hused⟩, hN0⟩, hN⟩, hws⟩, -⟩ := hok
  have hcyc := L.cycle_lt hN0 hws
  have hlen : L.digits.length ≤ 64 := Nat.le_trans (length_le_sum _ hpos) hused
  have hsum : L.digits.sum = L.map.bits := by simp [PortLayout.digits, PageMap.bits, hlow]
  have hd : (L.port F e host dig).inst.redDeg + 1 ≤ 2 ^ 64 := by
    show max (L.digits.length + 1) 3 + 1 ≤ 2 ^ 64
    omega
  obtain ⟨idx, hidx, hreads⟩ := (L.port F e host dig).memPort_sound F P rfl node hn.zero hn.one (hn.distinct _ hd)
    (by show 0 < L.digits.length; simp [PortLayout.digits])
    (fun i hi => by
      have hi' : i < L.digits.length := hi
      show 0 < L.digits.getD i 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      exact hpos _ (List.getElem_mem hi'))
    (by rw [used_eq]; omega) (fun j _ => hcyc j) hcount
  have hidx' : ∀ j, j < 2 ^ L.τ → idx j < 2 ^ L.map.bits ∧ host (L.cycle j).1 = L.map.addr (idx j) := fun j hj => by
    obtain ⟨h1, h2⟩ := hidx j hj
    have h1' : idx j < 2 ^ L.map.bits := by rw [← hsum]; exact h1
    exact ⟨h1', h2.trans (tabAddr_page hlow h1')⟩
  let op : Nat → TOp Nat 64 := fun j => ⟨idx j, host (L.cycle j).2.1, host (L.cycle j).2.2⟩
  obtain ⟨r, hr⟩ : ∃ r, 2 ^ L.τ = (posTriples L.ws).length + r := ⟨_, (Nat.add_sub_cancel' hN).symm⟩
  have hsplit : (List.range (2 ^ L.τ)).map op
      = (List.range (posTriples L.ws).length).map op ++ ((List.range r).map ((posTriples L.ws).length + ·)).map op := by
    rw [hr, List.range_add, List.map_append]
  refine portValid_of_reads hm (tr := (List.range (posTriples L.ws).length).map op)
    (pad := ((List.range r).map ((posTriples L.ws).length + ·)).map op) (by rw [← hsplit]; exact hreads) ?_ ?_
  · rw [← hsplit]
    intro o ho
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ho
    exact (hidx' j (List.mem_range.1 hj)).1
  · rw [triples_map]
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      simp only [List.length_map] at h1
      have hc : L.cycle j = (posTriples L.ws)[j] := by
        unfold PortLayout.cycle; rw [List.getElem?_eq_getElem h1]
      simp only [List.getElem_map, List.getElem_range, PageMap.pw, op, ← (hidx' j (by omega)).2, hc]

/-! ## The node -/

/-- **The node's rule for `rvmem`**: it accepts a call under an image's parameters only on a checked
layout of the call's words on which the coprocessor is accepted. This is the memory argument's own
soundness, the floor under the port: `sound` of the receiver's theorems is used with it. -/
def MemAccepted (F : ChallengeField) (node : Nat → F.E) (R : Rels) (e : Elf) : Prop :=
  ∀ i o, R "rvmem" (memParams e) i o → ∃ (L : PortLayout) (host : Nat → Word),
    L.ok e = true ∧ i = L.ws.map host ∧ PortAccepted F node e L host

/-- **The memory coprocessor's acceptance gives the port's contract.** -/
theorem memRel_of_accepted {F : ChallengeField} {node : Nat → F.E} (hn : Nodes F node) {R : Rels} {e : Elf}
    (h : MemAccepted F node R e) : MemRel R e := fun i o hR => by
  obtain ⟨L, host, hok, rfl, hacc⟩ := h i o hR
  exact portValid_of_accepted hn hok hacc

theorem nodes_bin320 : Nodes bin320 Dsig.Piop.Twist.binNode :=
  ⟨Dsig.Piop.Twist.binNode_zero, Dsig.Piop.Twist.binNode_one, fun _ h => Dsig.Piop.Twist.binNode_distinct _ h⟩

theorem nodes_bin192 : Nodes bin192 Dsig.Piop.Twist.Shared.k192Node :=
  ⟨Dsig.Piop.Twist.Shared.k192Node_zero, Dsig.Piop.Twist.Shared.k192Node_one, fun _ h => Dsig.Piop.Twist.Shared.k192Node_distinct _ h⟩

/-! ## The `framebuffer` guest -/

/-- The digits of the guest's table, as `mem_port.rs` cuts it: five and four bits for the cell, the
page's of four; 61 indicators. -/
def framebufferLayout (k τ : Nat) (ws : List Nat) : PortLayout := ⟨framebufferMap, [5, 4], k, τ, ws⟩

/-- **The guest `framebuffer` has a checked layout**, for any host positions of its 24,513 accesses. -/
theorem framebuffer_layout (e : Elf) (h : e.segments.map segHead =
    [(0x200000, 0x1c8, 4), (0x200800, 0x2fc, 5), (0x200b00, 0x19, 4), (0x201000, 0x8000, 6)]) {k : Nat} {ws : List Nat}
    (hlen : ws.length = 3 * 24513) (hw : ∀ a ∈ ws, a < 2 ^ k) : (framebufferLayout k 15 ws).ok e = true := by
  have hall : ws.all (· < 2 ^ k) = true := List.all_eq_true.2 fun a ha => decide_eq_true (hw a ha)
  have hn : (posTriples ws).length = 24513 := by
    have := posTriples_length (ws := ws) (by omega)
    omega
  unfold PortLayout.ok
  rw [show (framebufferLayout k 15 ws).ws.all (· < 2 ^ (framebufferLayout k 15 ws).k) = true from hall, Bool.and_true,
    show ((framebufferLayout k 15 ws).ws.length % 3 == 0) = true from by
      show (ws.length % 3 == 0) = true
      rw [hlen]; rfl, Bool.and_true]
  simp only [framebufferLayout, framebuffer_ok e h, hn, Bool.true_and, PortLayout.digits]
  rfl

#assert_std_axioms tabAddr_page portValid_of_accepted memRel_of_accepted nodes_bin320 nodes_bin192 framebuffer_layout

end RvLift.Arx
