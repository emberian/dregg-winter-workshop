-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SamasikaBook.Path

/-!
# A one-time signature of chains, one lane a chain

A block is signed with a key made for its slot alone. The key is `wotsChains` secrets; a chain takes a secret through three
steps of the hash, each with the chain's number and the step's in its second block, and the public key is the digest of the
chains' ends in order. A message of 256 bits is 128 digits below four, lowest first. The signature shows, for a digit `d`, the
chain's value after `d` steps, and a reader walks the `3 - d` that are left.

Only messages whose digits add to `wotsTarget` are signed (the signer hashes the block with a nonce until they do), so no
signed message has every digit at least another's, and nothing shown for one message is a step short of what another needs.

A lane walks one chain. A step that is not taken makes no call of the hash: with the target met a signature costs
`3 * 128 - 192` steps and 128 calls to gather the ends.

* `chainEnd`, `openWots`: what the reader computes.
* `WotsLeft`: the lanes' contract. `Signs` is the whole signature: 128 lanes from the zero digest and the sum zero.
* `wots_region`: the region meets it, in any book that has it as region `2`.
* `chainEnd_walk`, `openWots_signs`: the signer's values are accepted, for every key and message whose digits meet the target.
-/

namespace PanZk.Zkvm.Samasika.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-! ## What a reader computes -/

/-- `"SSQ/WOTS"`. -/
def wotsTag : Word := 0x53544f572f515353#64
/-- Chains of a key: two bits of the message each. -/
def wotsChains : Word := 128#64
/-- What the digits of a signed message add to. -/
def wotsTarget : Word := 192#64

/-- The lowest digit of what is left of a message. -/
def digit (m : Dg) : Word := m.a &&& 3#64

/-- The message without its lowest digit. -/
def shr2 (m : Dg) : Dg :=
  ⟨m.a >>> 2 ||| m.b <<< 62, m.b >>> 2 ||| m.c <<< 62, m.c >>> 2 ||| m.d <<< 62, m.d >>> 2⟩

section
variable (H : Comp)

/-- Step `k` of chain `n`, when `c`. -/
def stepIf (c : Bool) (n k : Word) (v : Dg) : Dg := if c then H v ⟨wotsTag, n, k, 0#64⟩ else v

/-- From the value shown for the digit `d` to the end of chain `n`. -/
def chainEnd (n d : Word) (v : Dg) : Dg :=
  stepIf H (decide (d.toNat < 3)) n 3#64 (stepIf H (decide (d.toNat < 2)) n 2#64 (stepIf H (decide (d.toNat < 1)) n 1#64 v))

/-- The digest of the chains' ends after `sigs`, and the sum of the digits read, from `acc` and `s` with `n` chains left. -/
def openWots : List Dg → Word → Dg → Dg → Word → Dg × Word
  | [], _, _, acc, s => (acc, s)
  | σ :: l, n, m, acc, s => openWots l (n - 1#64) (shr2 m) (H acc (chainEnd H n (digit m) σ)) (s + digit m)

/-- `n` chains of a signature are left on the message `m`, from `acc` and the sum `sum`: they open to `key`, and the digits meet the
target. -/
def WotsLeft (n : Word) (m acc key : Dg) (sum : Word) : Prop :=
  ∃ sigs : List Dg, sigs.length = n.toNat ∧ openWots H sigs n m acc sum = (key, wotsTarget)

/-- `m` is signed under the one-time key `key`. -/
def Signs (key m : Dg) : Prop := WotsLeft H wotsChains m Dg.zero key 0#64

end

/-! ## The lanes -/

/-- Step `k` of chain `n` on `v`, taken when `c`: the hash is called only then. -/
def linkM (c : W .mask) (v : DW) (tag n k zero : W .u64) : SemM DW := do
  let f ← withGuard c (hashD v ⟨tag, n, k, zero⟩)
  muxD c f v

/-- `2`: the values shown are hash records one after another from `arg0`; `arg1` chains are left. Carried: the message left, the
digest of the ends so far, the key, the sum of the digits read. -/
def wotsProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let m : DW := dwAt 2
  let acc : DW := dwAt 6
  let key : DW := dwAt 10
  let sum ← carryInW 12
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let three ← constW 3#64
  let tag ← constW wotsTag
  let more ← neZeroW n
  let _ ← withGuard more (do
    let σ ← readD p
    let d ← m.a &&w three
    let c₁ ← d <w one
    let c₂ ← d <w two
    let c₃ ← d <w three
    let v₁ ← linkM c₁ σ tag n one zero
    let v₂ ← linkM c₂ v₁ tag n two zero
    let v₃ ← linkM c₃ v₂ tag n three zero
    let acc' ← hashD acc v₃
    let sum' ← sum +w d
    let a₀ ← shrW m.a 2
    let a₃ ← shlW m.b 62
    let ma ← a₀ ||w a₃
    let b₀ ← shrW m.b 2
    let b₃ ← shlW m.c 62
    let mb ← b₀ ||w b₃
    let c₀ ← shrW m.c 2
    let c₄ ← shlW m.d 62
    let mc ← c₀ ||w c₄
    let md ← shrW m.d 2
    let p' ← addKW p 2#64
    let n' ← n -w one
    callNextW two p' n' ([ma, mb, mc, md] ++ acc'.wires ++ key.wires ++ [sum']))
  let last ← ~w more
  let _ ← withGuard last (do
    sameD acc key
    let t ← constW wotsTarget
    requireEqW sum t)
  pure zero

def wotsSrc : SemSrc := SemM.regionC 2 "samasika_wots" 1 13 wotsProg

theorem shr2_eq (m : Dg) :
    (⟨m.a >>> (2 : UInt8).toNat ||| m.b <<< (62 : UInt8).toNat, m.b >>> (2 : UInt8).toNat ||| m.c <<< (62 : UInt8).toNat,
      m.c >>> (2 : UInt8).toNat ||| m.d <<< (62 : UInt8).toNat, m.d >>> (2 : UInt8).toNat⟩ : Dg) = shr2 m := rfl

section
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem linkM_bwp (hs : IsComp H Q sponge) {c : W .mask} {v : DW} {tag nn k zero : W .u64} (hc : c.id < n) (hv : v.Lt n)
    (h₁ : tag.id < n) (h₂ : nn.id < n) (h₃ : k.id < n) (h₄ : zero.id < n) (t : V tag.id = wotsTag) (z : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g gVal n es (linkM c v tag nn k zero) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      (gVal = true → o.v V = stepIf H ((V c.id).getLsbD 0) (V nn.id) (V k.id) (v.v V))) := by
  unfold linkM
  refine bwp_withGuard_bind hc fun g' _ _ _ _ => ?_
  refine (hashD_bwp hs (by dlt) ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩).weaken ?_
  intro f _ _ _ ⟨_, hf, e⟩
  refine (muxD_bwp (by omega) (by dlt) (by dlt)).weaken ?_
  intro o _ _ _ ⟨_, ho, e'⟩
  refine ⟨by omega, ho, fun on => ?_⟩
  rw [e']
  unfold stepIf
  by_cases b : (V c.id).getLsbD 0 = true
  · rw [ite_eq_left b, ite_eq_left b]
    have e := (e (by rw [on, b]; rfl)).1
    rw [e]
    simp only [DW.v, t, z]
  · rw [ite_eq_right b, ite_eq_right b]

end

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

set_option maxHeartbeats 1000000 in
/-- What the region proves of the words it is handed, in any book that has it as region `2`. -/
theorem wots_region (hs : IsComp H Q sponge) (book : SemBook) (C : BookContracts book)
    (hC : ∀ mem a0 a1 cs ret, C 2 mem a0 a1 cs ret ↔ WotsLeft H a1 (dgAt cs 0) (dgAt cs 4) (dgAt cs 8) (cs.getD 12 0#64)) :
    RegionSatisfiesContract book sponge C wotsSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  have hm : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have ha : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hk : DW.v V (dwAt 10) = dgAt cs 8 := Dg.ext (hvc 8 (by decide)) (hvc 9 (by decide)) (hvc 10 (by decide)) (hvc 11 (by decide))
  have hsum : V 14 = cs.getD 12 0#64 := hvc 12 (by decide)
  clear hvc hcs
  show SemBWP mem sponge _ V _ true _ es₁ wotsProg (fun r _ _ => C 2 mem a0 a1 cs (V r.id))
  simp only [hC]
  rw [← hm, ← ha, ← hk, ← hsum]
  unfold wotsProg
  dsimp only
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, h2⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro sum _ _ _ ⟨_, _, _, _, h3⟩
  bstep zero k0
  bstep one k1
  bstep two k2
  bstep three k3
  bstep tag k4
  bstep more h6
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  bfrag readD_bwp (by wlt) with σ h7
  bstep d h8
  refine (SemBWP.of_semWP (wp_ltW (by wlt) (by wlt))).step ?_
  intro c₁ _ _ _ ⟨_, _, _, q1⟩
  refine (SemBWP.of_semWP (wp_ltW (by wlt) (by wlt))).step ?_
  intro c₂ _ _ _ ⟨_, _, _, q2⟩
  refine (SemBWP.of_semWP (wp_ltW (by wlt) (by wlt))).step ?_
  intro c₃ _ _ _ ⟨_, _, _, q3⟩
  bfrag linkM_bwp hs (by wlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) k4 k0 with v₁ s1
  bfrag linkM_bwp hs (by wlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) k4 k0 with v₂ s2
  bfrag linkM_bwp hs (by wlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) k4 k0 with v₃ s3
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro acc' _ _ _ ⟨_, hacc, h9⟩
  have ⟨_, _, _, _⟩ := hacc
  bstep sum' h10
  bstep a₀ h11
  bstep a₃ h12
  bstep ma h13
  bstep b₀ h14
  bstep b₃ h15
  bstep mb h16
  bstep c₀ h17
  bstep c₄ h18
  bstep mc h19
  bstep md h20
  bstep p' h21
  bstep n' h22
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro x hx
    simp only [dwAt, DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | (dsimp only; omega)
  intro next _ _ _ ⟨_, _, h23, _⟩
  bstep last h24
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, h25⟩
  bstep t h26
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_, _, h27⟩
  refine .pure fun _ _ _ => ?_
  have h2 : V n.id = a1 := (by assumption : V n.id = V 1).trans e1
  have h3 : V sum.id = V 14 := by assumption
  rw [h2] at h6 h22 s1 s2 s3
  rw [h3] at h10 h27
  by_cases z : a1 = 0#64
  · have on : (V last.id).getLsbD 0 = true := by rw [h24, h6, maskOf_not_eq, maskOf_getLsbD_zero]; simp [z]
    have tt : (true && (V last.id).getLsbD 0) = true := by rw [on]; rfl
    refine ⟨[], by rw [z]; rfl, ?_⟩
    show (DW.v V (dwAt 6), V 14) = _
    rw [h25 tt, h27 tt, h26]
  · have on : (V more.id).getLsbD 0 = true := by rw [h6, maskOf_getLsbD_zero]; simp [z]
    have tt : (true && (V more.id).getLsbD 0) = true := by rw [on]; rfl
    have c := h23 tt rfl
    dsimp only at c
    rw [k2] at c
    have c := (hC _ _ _ _ _).1 c
    change WotsLeft H (V n'.id) ⟨V ma.id, V mb.id, V mc.id, V md.id⟩ (acc'.v V) (DW.v V (dwAt 10)) (V sum'.id) at c
    obtain ⟨j, hj, hj'⟩ := step_down z
    rw [h22, k1, h13, h16, h19, h11, h12, h14, h15, h17, h18, h20, h10] at c
    change WotsLeft H (a1 - 1#64) (shr2 (DW.v V (dwAt 2))) (acc'.v V) (DW.v V (dwAt 10)) (V 14 + V d.id) at c
    obtain ⟨sigs, hl, ho⟩ := c
    refine ⟨σ.v V :: sigs, by rw [List.length_cons, hl, hj, hj'], ?_⟩
    have e : acc'.v V = H (DW.v V (dwAt 6)) (chainEnd H a1 (digit (DW.v V (dwAt 2))) (σ.v V)) := by
      rw [(h9 tt).1, s3 tt, s2 tt, s1 tt, q1, q2, q3, maskOf_getLsbD_zero, maskOf_getLsbD_zero, maskOf_getLsbD_zero, h8, k1, k2, k3]
      rfl
    rw [e, h8, k3] at ho
    exact ho

/-! ## The signer's side -/

/-- `j` steps of chain `n` from `v`, the first of them step `k + 1`. -/
def walk (H : Comp) (n : Word) : Nat → Nat → Dg → Dg
  | 0, _, v => v
  | j + 1, k, v => walk H n j (k + 1) (H v ⟨wotsTag, n, BitVec.ofNat 64 (k + 1), 0#64⟩)

/-- **A reader ends where the chain ends**: from the value after `d` steps, the `3 - d` that are left give the value after three. -/
theorem chainEnd_walk (H : Comp) (n d : Word) (x : Dg) (hd : d.toNat ≤ 3) :
    chainEnd H n d (walk H n d.toNat 0 x) = walk H n 3 0 x := by
  have h : d.toNat = 0 ∨ d.toNat = 1 ∨ d.toNat = 2 ∨ d.toNat = 3 := by omega
  unfold chainEnd stepIf
  rcases h with h | h | h | h <;> rw [h] <;> simp [walk]

/-- The values a signer shows for the message `m` with the secrets `xs`, the first chain's number `n`. -/
def signWots (H : Comp) : List Dg → Word → Dg → List Dg
  | [], _, _ => []
  | x :: l, n, m => walk H n (digit m).toNat 0 x :: signWots H l (n - 1#64) (shr2 m)

/-- The key of the secrets `xs`: the digest of their chains' ends from `acc`. -/
def keyWots (H : Comp) : List Dg → Word → Dg → Dg
  | [], _, acc => acc
  | x :: l, n, acc => keyWots H l (n - 1#64) (H acc (walk H n 3 0 x))

/-- The sum of the digits of `m` read by `k` lanes, from `s`. -/
def digitSum : Nat → Dg → Word → Word
  | 0, _, s => s
  | k + 1, m, s => digitSum k (shr2 m) (s + digit m)

theorem digit_le (m : Dg) : (digit m).toNat ≤ 3 := by
  unfold digit
  rw [BitVec.toNat_and]
  exact Nat.and_le_right

/-- **What a signer shows is accepted**: the reader comes to the key of the secrets and to the sum of the message's digits. -/
theorem openWots_signs (H : Comp) : ∀ (xs : List Dg) (n : Word) (m acc : Dg) (s : Word),
    openWots H (signWots H xs n m) n m acc s = (keyWots H xs n acc, digitSum xs.length m s)
  | [], _, _, _, _ => rfl
  | x :: l, n, m, acc, s => by
    show openWots H (signWots H l (n - 1#64) (shr2 m)) (n - 1#64) (shr2 m)
      (H acc (chainEnd H n (digit m) (walk H n (digit m).toNat 0 x))) (s + digit m) = _
    rw [chainEnd_walk H n (digit m) x (digit_le m), openWots_signs H l]
    rfl

theorem signWots_length (H : Comp) : ∀ (xs : List Dg) (n : Word) (m : Dg), (signWots H xs n m).length = xs.length
  | [], _, _ => rfl
  | _ :: l, n, m => by show (signWots H l _ _).length + 1 = _; rw [signWots_length H l]; rfl

/-- **A signer who holds the secrets signs every message whose digits meet the target.** -/
theorem signs_of_secrets (H : Comp) (xs : List Dg) (m : Dg) (hx : xs.length = wotsChains.toNat)
    (hm : digitSum wotsChains.toNat m 0#64 = wotsTarget) : Signs H (keyWots H xs wotsChains Dg.zero) m :=
  ⟨signWots H xs wotsChains m, by rw [signWots_length, hx], by rw [openWots_signs, hx, hm]⟩

#assert_std_axioms wots_region linkM_bwp chainEnd_walk openWots_signs signs_of_secrets

end PanZk.Zkvm.Samasika.Book
