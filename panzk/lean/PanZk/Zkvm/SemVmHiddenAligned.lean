-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmHiddenLinks
import Dsig.Crypto.HiddenBatch
import Dsig.Piop.PointerLinkOneTrue
import Dsig.Piop.PointerLinkBatch
import Dsig.Piop.PointerLinkSound
import Dsig.Piop.TwistClosedForms

/-! # `PanZk.Zkvm.SemVmHiddenAligned` — the aligned link's verifier as a program, and its bound

`AlignedLinkCo::verify_in` (`dsig_slab::aligned_link`) draws `τ_b` and one lane point `ρ_h` per host,
then for each host receives the compressed value of every port column at `(τ_b, ρ_h)`, batches the
host's claims `x~(τ_b, w, ρ_h) = v` into one (`verify_batch_in` on the host with the lane block
shared), and batches each port's claims on its companion `x~(τ_b, column, ρ_h) = v` likewise.

* `APort`, `AHost`, `ALink`: hosts, ports and companions with their layout (`AlignedHost`,
  `AlignedPort`, `TargetPart`, the segments' selectors of `Layout::lift`).
* `alignedProg`: the verifier as a `HiddenRun.VProg` over the claims `P = List R` (points of the
  committed table), with `segBatch` for each batch.
* `hostTab`, `tgtTab`, `hostPt_mle`, `tgtPt_mle`: a claim the batch returns at `pt x` is a claim on the
  table with the lane block bound; `host_honest`, `tgt_honest`: the true values of the claims are
  the compressed column of the host's words and of the companion's entries.
* `alignedProg_bound`: if some bit of some lane's word differs from its companion entry's, the
  verifier is accepted, on any strategy, on at most `(6 + m + X) / |S|` of its coins: `6` and `m`
  for `(τ_b, ρ_h)` hiding the difference, and `X` for the host's or the companion's batch.
* `aligned_checked`: the `LinkRuns.aligned` field for a trace read off the committed table.
-/

namespace PanZk.Zkvm.HiddenAligned

set_option autoImplicit false

open Dsig.Crypto.HiddenRun
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Piop.PointerLink (count_slice)
open Dsig.Piop.PointerLink.One (bitsPt bitsPt_eq bitIndex_range)

/-! ## 1. Extensions at points with Boolean and bound blocks -/

section Geometry

variable {R : Type} [LawfulCommRing R]

theorem mle_append (v : Nat → R) (x y : List R) :
    mle v (x ++ y) = mle (fun j => mle (fun lo => v (lo + 2 ^ x.length * j)) x) y := by
  show foldAll v (x ++ y) 0 = foldAll _ y 0
  rw [foldAll_append, show foldAll v x = fun j => mle (fun lo => v (lo + 2 ^ x.length * j)) x from
    funext (foldAll_eq_mle_low x v)]

theorem mle_bitsPt (v : Nat → R) (a k : Nat) : mle v (bitsPt a k) = v (a % 2 ^ k) := by
  rw [bitsPt_eq, mle_bits, bitIndex_range]

theorem mle_bitsPt_append (v : Nat → R) (a k : Nat) (y : List R) :
    mle v (bitsPt a k ++ y) = mle (fun j => v (a % 2 ^ k + 2 ^ k * j)) y := by
  rw [bitsPt_eq]
  show foldAll v (_ ++ y) 0 = foldAll _ y 0
  rw [foldAll_append, show foldAll v (((List.range k).map fun i => a.testBit i).map bitVal)
      = fun j => v (a % 2 ^ k + 2 ^ k * j) from funext fun j => by
    rw [foldAll_bits, bitIndex_range, List.length_map, List.length_range]]

/-- Two extensions over independent variables commute. -/
theorem mle_fubini (G : Nat → Nat → R) (x ρ : List R) :
    mle (fun j => mle (G j) ρ) x = mle (fun u => mle (fun j => G j u) x) ρ := by
  rw [← sum_eq_mul_eq_mle ρ (fun u => mle (fun j => G j u) x)]
  have h : (fun j => mle (G j) ρ) = fun j => sumTo (fun u => mul (eqTab ρ u) (G j u)) (2 ^ ρ.length) :=
    funext fun j => (sum_eq_mul_eq_mle ρ (G j)).symm
  rw [h, mle_sumTo (fun u j => mul (eqTab ρ u) (G j u)) x]
  exact sumTo_congr _ fun u _ => mle_scale _ _ _

end Geometry

/-! ## 2. Hosts, ports and companions -/

/-- A port (`AlignedPort` with its `TargetPart`): its value words; its companion's segment
variables and selector, slot variables and columns (bit offsets for entry 0). -/
structure APort where
  words : List Nat
  tvars : Nat
  tsel : Nat
  s : Nat
  cols : List Nat

/-- A host (`AlignedHost`): lane variables, word variables of a lane (`stride_vars - 6`), the
segment's selector, its ports. -/
structure AHost where
  m : Nat
  wv : Nat
  sel : Nat
  ports : List APort

/-- An aligned link of the table's `nv` variables. -/
structure ALink where
  nv : Nat
  hosts : List AHost

namespace AHost
def stride (h : AHost) : Nat := 6 + h.wv
/-- The value words of every port, port-major (`seg_claims`). -/
def words (h : AHost) : List Nat := h.ports.flatMap (·.words)
def nvals (h : AHost) : Nat := h.words.length
/-- The value index of port `q`'s first column. -/
def j0 (h : AHost) (q : Nat) : Nat := ((h.ports.take q).map (·.words.length)).sum
end AHost

/-- The lane variables of every host. -/
def ALink.M (L : ALink) : Nat := (L.hosts.map (·.m)).sum
/-- The first lane-point coin of host `g`. -/
def ALink.off (L : ALink) (g : Nat) : Nat := ((L.hosts.take g).map (·.m)).sum

/-- The shape `AlignedLinkCo::new` and `TargetPart::fits` check. -/
def ALink.WF (L : ALink) : Prop :=
  ∀ h ∈ L.hosts, ∀ p ∈ h.ports, 6 ≤ p.s ∧ p.s + h.m ≤ p.tvars

section Points

variable {R : Type} [LawfulCommRing R]

/-- `layout.lift(host, x ‖ ρ)`. -/
def hostPt (nv : Nat) (h : AHost) (ρ x : List R) : List R :=
  x ++ ρ ++ bitsPt h.sel (nv - (h.stride + h.m))

/-- `layout.lift(target, point(x))`: the entry block `ρ` at `slot_vars`. -/
def tgtPt (nv : Nat) (p : APort) (ρ x : List R) : List R :=
  x.take p.s ++ ρ ++ x.drop p.s ++ bitsPt p.tsel (nv - p.tvars)

/-- The host claim of word `w` over the free variables: `τ_b ‖ bits(w)`. -/
def hostZ (h : AHost) (τb : List R) (w : Nat) : List R := τb ++ bitsPt w h.wv

/-- `column_point(vars, c, τ_b, [])` over the free variables. -/
def tgtZ (m : Nat) (p : APort) (τb : List R) (c : Nat) : List R :=
  τb ++ bitsPt ((p.cols.getD c 0 % 2 ^ p.s) / 64) (p.s - 6) ++ bitsPt (p.cols.getD c 0 / 2 ^ (p.s + m)) (p.tvars - p.s - m)

/-- The table's index of bit `b` of word `w` of lane `u` of host `h`. -/
def hostIdx (nv : Nat) (h : AHost) (w u b : Nat) : Nat :=
  b + 2 ^ 6 * (w % 2 ^ h.wv + 2 ^ h.wv * (u + 2 ^ h.m * (h.sel % 2 ^ (nv - (h.stride + h.m)))))

/-- The table's index of bit `b` of column `c` of entry `u` of port `p`'s companion. -/
def tgtIdx (nv m : Nat) (p : APort) (c u b : Nat) : Nat :=
  b + 2 ^ 6 * ((p.cols.getD c 0 % 2 ^ p.s) / 64 % 2 ^ (p.s - 6) + 2 ^ (p.s - 6) * (u + 2 ^ m *
    (p.cols.getD c 0 / 2 ^ (p.s + m) % 2 ^ (p.tvars - p.s - m) + 2 ^ (p.tvars - p.s - m) * (p.tsel % 2 ^ (nv - p.tvars)))))

/-- The host's segment with the lane block bound at `ρ`, over its free variables. -/
def hostTab (nv : Nat) (h : AHost) (ρ : List R) (V : Nat → R) (j : Nat) : R :=
  mle (fun u => V (j + 2 ^ h.stride * (u + 2 ^ h.m * (h.sel % 2 ^ (nv - (h.stride + h.m)))))) ρ

/-- The companion's segment with the entry block bound at `ρ`, over its free variables. -/
def tgtTab (nv m : Nat) (p : APort) (ρ : List R) (V : Nat → R) (j : Nat) : R :=
  mle (fun u => V (j % 2 ^ p.s + 2 ^ p.s * (u + 2 ^ m * (j / 2 ^ p.s + 2 ^ (p.tvars - m - p.s) *
    (p.tsel % 2 ^ (nv - p.tvars)))))) ρ

/-- The compressed column of a lane table `col u b` at `(τ_b, ρ)`. -/
def colVal (τb ρ : List R) (col : Nat → Nat → R) : R := mle (fun u => mle (col u) τb) ρ

end Points

/-! ## 3. The program -/

section Prog

variable {R : Type} [LawfulField R]

def hostClaims (h : AHost) (τb : List R) (n0 : Nat) : List (BClaim R) :=
  (List.range h.nvals).map fun j => ⟨eqTab (hostZ h τb (h.words.getD j 0)), Lin.at' (n0 + j)⟩

def tgtClaims (m : Nat) (p : APort) (τb : List R) (n0 j0 : Nat) : List (BClaim R) :=
  (List.range p.words.length).map fun c => ⟨eqTab (tgtZ m p τb c), Lin.at' (n0 + (j0 + c))⟩

/-- The companions' batches of host `h`, whose values are the wires from `n0`. -/
def portsProg (node : Nat → R) (nv : Nat) (τb ρ : List R) (h : AHost) (n0 : Nat) :
    List APort → Nat → Nat → (Nat → VProg R (List R)) → VProg R (List R)
  | [], _, n, k => k n
  | p :: ps, j0, n, k => segBatch node (p.tvars - h.m) n (tgtPt nv p ρ) (tgtClaims h.m p τb n0 j0)
      (fun n' => portsProg node nv τb ρ h n0 ps (j0 + p.words.length) n' k)

/-- Host `h`'s lane point among the bind coins. -/
def lanePt (ρs : List R) (off m : Nat) : List R := (ρs.drop off).take m

/-- Each host: its values, its batch, its companions' batches. -/
def hostsProg (node : Nat → R) (nv : Nat) (τb ρs : List R) : List AHost → Nat → Nat → VProg R (List R)
  | [], _, _ => .done
  | h :: hs, off, n => recvs h.nvals
      (segBatch node h.stride (n + h.nvals) (hostPt nv h (lanePt ρs off h.m)) (hostClaims h τb n)
        (fun n1 => portsProg node nv τb (lanePt ρs off h.m) h n h.ports 0 n1
          (fun n2 => hostsProg node nv τb ρs hs (off + h.m) n2)))

/-- **`AlignedLinkCo::verify_in`**: `τ_b`, the hosts' lane points, then each host. -/
def alignedProg (node : Nat → R) (L : ALink) : VProg R (List R) :=
  coins 6 fun τb => coins L.M fun ρs => hostsProg node L.nv τb ρs L.hosts 0 0

def portsN (m : Nat) : List APort → Nat
  | [] => 0
  | p :: ps => 1 + ((p.tvars - m) + portsN m ps)

def hostsN : List AHost → Nat
  | [] => 0
  | h :: hs => 1 + (h.stride + (portsN h.m h.ports + hostsN hs))

/-- The coins of the aligned link's run. -/
def ALink.coins (L : ALink) : Nat := 6 + (L.M + hostsN L.hosts)

end Prog

/-! ## 4. What a returned claim and a true value are -/

section Values

variable {R : Type} [LawfulCommRing R]

theorem hostPt_mle (nv : Nat) (h : AHost) (V : Nat → R) {ρ x : List R} (hρ : ρ.length = h.m)
    (hx : x.length = h.stride) : mle V (hostPt nv h ρ x) = mle (hostTab nv h ρ V) x := by
  unfold hostPt hostTab
  rw [List.append_assoc, mle_append, mle_append, mle_bitsPt, hx, hρ, mle_fubini]

theorem tgtPt_mle (nv m : Nat) (p : APort) (V : Nat → R) {ρ x : List R} (hρ : ρ.length = m)
    (hs : p.s ≤ x.length) (hx : x.length = p.tvars - m) :
    mle V (tgtPt nv p ρ x) = mle (tgtTab nv m p ρ V) x := by
  have hl : (x.take p.s).length = p.s := by simp [hs]
  have hd : (x.drop p.s).length = p.tvars - m - p.s := by simp [hx]
  unfold tgtPt
  rw [List.append_assoc, List.append_assoc, mle_append, hl, mle_append, hρ, mle_append, hd, mle_bitsPt]
  conv => rhs; rw [← List.take_append_drop p.s x, mle_append, hl]
  refine mle_congr _ fun j _ => ?_
  rw [← mle_fubini (fun lo u => V (lo + 2 ^ p.s * (u + 2 ^ m * (j + 2 ^ (p.tvars - m - p.s) *
    (p.tsel % 2 ^ (nv - p.tvars)))))) (x.take p.s) ρ]
  refine mle_congr _ fun lo hlo => ?_
  rw [hl] at hlo
  unfold tgtTab
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hlo, Nat.zero_add]

/-- **The true value of a host claim** is the compressed column of the host's word `w`. -/
theorem host_honest (nv : Nat) (h : AHost) (V : Nat → R) {τb ρ : List R} (hτ : τb.length = 6)
    (hρ : ρ.length = h.m) (w : Nat) :
    mle (hostTab nv h ρ V) (hostZ h τb w) = colVal τb ρ (fun u b => V (hostIdx nv h w u b)) := by
  rw [← hostPt_mle nv h V hρ (by simp [hostZ, hτ, AHost.stride, bitsPt])]
  unfold hostPt hostZ colVal hostIdx
  rw [List.append_assoc, List.append_assoc, mle_append, hτ, mle_bitsPt_append, mle_append, hρ, mle_bitsPt]

/-- **The true value of a companion claim** is the compressed column of the companion's entries. -/
theorem tgt_honest (nv m : Nat) (p : APort) (V : Nat → R) {τb ρ : List R} (hτ : τb.length = 6)
    (hρ : ρ.length = m) (hs : 6 ≤ p.s) (hsm : p.s + m ≤ p.tvars) (c : Nat) :
    mle (tgtTab nv m p ρ V) (tgtZ m p τb c) = colVal τb ρ (fun u b => V (tgtIdx nv m p c u b)) := by
  have hlen : (τb ++ bitsPt ((p.cols.getD c 0 % 2 ^ p.s) / 64) (p.s - 6) : List R).length = p.s := by
    simp [hτ, bitsPt]; omega
  rw [← tgtPt_mle nv m p V hρ (by simp [tgtZ, hτ, bitsPt]; omega) (by simp [tgtZ, hτ, bitsPt]; omega)]
  unfold tgtPt tgtZ colVal tgtIdx
  rw [List.take_left' hlen, List.drop_left' hlen]
  rw [List.append_assoc, List.append_assoc, List.append_assoc, mle_append, hτ, mle_bitsPt_append, mle_append, hρ,
    mle_bitsPt_append, mle_bitsPt]

end Values

/-! ## 5. Bounds -/

section Bounds

variable {R : Type} [LawfulField R] [DecidableEq R] {Q : List R → R → Bool} {msg : Nat → List R → R}
  {S : List R}

omit [DecidableEq R] in
/-- The values of a host's columns on the wires from `n0`. -/
theorem tgtClaims_vals (m : Nat) (p : APort) (τb : List R) {n0 j0 : Nat} {env : List R}
    (h : n0 + (j0 + p.words.length) ≤ env.length) :
    ClaimVals env (tgtClaims m p τb n0 j0) ((List.range p.words.length).map fun c => env.getD (n0 + (j0 + c)) zero) :=
  ClaimVals.map _ _ _ fun c hc => Val.at (by rw [List.mem_range] at hc; omega)

omit [DecidableEq R] in
theorem hostClaims_vals (h : AHost) (τb : List R) {n0 : Nat} {env : List R} (hl : n0 + h.nvals ≤ env.length) :
    ClaimVals env (hostClaims h τb n0) ((List.range h.nvals).map fun j => env.getD (n0 + j) zero) :=
  ClaimVals.map _ _ _ fun j hj => Val.at (by rw [List.mem_range] at hj; omega)

/-- The companions' batches pass their continuation's bound on. -/
theorem portsProg_any (h2 : Char2 R) (node : Nat → R) (nv : Nat) (τb ρ : List R) (h : AHost) (n0 : Nat)
    {k : Nat → VProg R (List R)} {N Y : Nat}
    (hk : ∀ i' dr' env', Bound Q msg S (k env'.length) i' dr' env' N Y) :
    ∀ (ps : List APort) (j0 i : Nat) (dr env : List R), n0 + (j0 + (ps.map (·.words.length)).sum) ≤ env.length →
      Bound Q msg S (portsProg node nv τb ρ h n0 ps j0 env.length k) i dr env (portsN h.m ps + N) Y
  | [], _, i, dr, env, _ => by
    show Bound Q msg S (k env.length) i dr env (0 + N) Y
    rw [Nat.zero_add]; exact hk i dr env
  | p :: ps, j0, i, dr, env, hl => by
    have hl' : n0 + (j0 + p.words.length) ≤ env.length := by simp at hl; omega
    have hb := Bound.segBatch_any (Q := Q) (msg := msg) (S := S) (i := i) (dr := dr) (free := p.tvars - h.m)
      (pt := tgtPt nv p ρ) h2 node (tgtClaims_vals h.m p τb hl') (N := portsN h.m ps + N) (Y := Y)
      (k := fun n' => portsProg node nv τb ρ h n0 ps (j0 + p.words.length) n' k)
      (fun i' dr' ext => portsProg_any h2 node nv τb ρ h n0 hk ps _ i' dr' (env ++ ext) (by
        simp only [List.map_cons, List.sum_cons, List.length_append] at hl ⊢; omega))
    show Bound Q msg S (portsProg node nv τb ρ h n0 (p :: ps) j0 env.length k) i dr env (1 + ((p.tvars - h.m) + portsN h.m ps) + N) Y
    rw [show 1 + ((p.tvars - h.m) + portsN h.m ps) + N = 1 + ((p.tvars - h.m) + (portsN h.m ps + N)) by omega]
    exact hb


omit [LawfulField R] [DecidableEq R] in
theorem sum_take_lt (f : APort → Nat) : ∀ (l : List APort) (q : Nat) (hq : q < l.length) (c : Nat), c < f l[q] →
    ((l.take q).map f).sum + c < (l.map f).sum
  | p :: l, 0, _, c, hc => by simp at hc ⊢; omega
  | p :: l, q + 1, hq, c, hc => by
    have := sum_take_lt f l q (by simpa using hq) c hc
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega

omit [DecidableEq R] in
theorem getD_append_lt {l l' : List R} {j : Nat} (h : j < l.length) : (l ++ l').getD j zero = l.getD j zero := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- The vals of a batch differ from its true values where one value does. -/
theorem vals_ne {K : Nat} {a b : Nat → R} {c : Nat} (hc : c < K) (hne : a c ≠ b c) :
    (List.range K).map a ≠ (List.range K).map b := by
  intro h
  have := congrArg (fun l => l[c]?) h
  simp [hc] at this
  exact hne this

/-- **A companion batch with a false claim** bounds the companions' batches, whatever follows. -/
theorem portsProg_bad (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 3) (nv : Nat) (τb ρ : List R) (hτ : τb.length = 6) (h : AHost) (n0 : Nat)
    (V : Nat → R) (hQ : ∀ x e, Q x e = true → mle V x = e) (hρ : ρ.length = h.m) {k : Nat → VProg R (List R)}
    {N X : Nat} :
    ∀ (ps : List APort) (j0 i : Nat) (dr env : List R) (q : Nat) (hq : q < ps.length),
      (∀ p ∈ ps, 6 ≤ p.s ∧ p.s + h.m ≤ p.tvars) →
      (ps[q].words.length - 1) + (ps[q].tvars - h.m) * 2 ≤ X →
      n0 + (j0 + (ps.map (·.words.length)).sum) ≤ env.length →
      (∃ c < ps[q].words.length, env.getD (n0 + (j0 + (((ps.take q).map (·.words.length)).sum + c))) zero
          ≠ mle (tgtTab nv h.m ps[q] ρ V) (tgtZ h.m ps[q] τb c)) →
      Bound Q msg S (portsProg node nv τb ρ h n0 ps j0 env.length k) i dr env (portsN h.m ps + N) X
  | p :: ps, j0, i, dr, env, 0, _, hwf, hX, hl, ⟨c, hc, hne⟩ => by
    have hl' : n0 + (j0 + p.words.length) ≤ env.length := by simp at hl; omega
    obtain ⟨hs6, hsm⟩ := hwf p List.mem_cons_self
    have hzl : ∀ c, (tgtZ h.m p τb c).length = p.tvars - h.m := fun c => by simp [tgtZ, hτ, bitsPt]; omega
    have hb := Bound.segBatch (Q := Q) (msg := msg) (S := S) (i := i) (dr := dr) (k := fun n' =>
        portsProg node nv τb ρ h n0 ps (j0 + p.words.length) n' k)
      h2 hS node h0 h1 hnd (tgtTab nv h.m p ρ V)
      (fun x hx e he => by rw [← tgtPt_mle nv h.m p V hρ (by omega) hx]; exact hQ _ e he)
      (tgtClaims_vals h.m p τb hl')
      (by
        unfold tgtClaims
        rw [List.map_map]
        refine vals_ne hc ?_
        show env.getD (n0 + (j0 + c)) zero ≠ sumTo (fun x => mul (eqTab (tgtZ h.m p τb c) x) (tgtTab nv h.m p ρ V x)) _
        rw [← hzl c, sum_eq_mul_eq_mle]
        simpa using hne)
      (portsN h.m ps + N)
    show Bound Q msg S (portsProg node nv τb ρ h n0 (p :: ps) j0 env.length k) i dr env
      (1 + ((p.tvars - h.m) + portsN h.m ps) + N) X
    rw [show 1 + ((p.tvars - h.m) + portsN h.m ps) + N = 1 + ((p.tvars - h.m) + (portsN h.m ps + N)) by omega]
    refine Bound.mono hb ?_
    simpa [tgtClaims] using hX
  | p :: ps, j0, i, dr, env, q + 1, hq, hwf, hX, hl, ⟨c, hc, hne⟩ => by
    have hl' : n0 + (j0 + p.words.length) ≤ env.length := by simp at hl; omega
    have hb := Bound.segBatch_any (Q := Q) (msg := msg) (S := S) (i := i) (dr := dr) (free := p.tvars - h.m)
      (pt := tgtPt nv p ρ) h2 node (tgtClaims_vals h.m p τb hl') (N := portsN h.m ps + N) (Y := X)
      (k := fun n' => portsProg node nv τb ρ h n0 ps (j0 + p.words.length) n' k)
      (fun i' dr' ext => by
        have hlt := sum_take_lt (·.words.length) ps q (by simpa using hq) c hc
        refine portsProg_bad h2 hS node h0 h1 hnd nv τb ρ hτ h n0 V hQ hρ ps _ i' dr' (env ++ ext) q
          (by simpa using hq) (fun p hp => hwf p (List.mem_cons_of_mem _ hp)) hX
          (by simp only [List.map_cons, List.sum_cons, List.length_append] at hl ⊢; omega) ⟨c, hc, ?_⟩
        have hidx : n0 + (j0 + p.words.length + (((ps.take q).map (·.words.length)).sum + c))
            = n0 + (j0 + ((((p :: ps).take (q + 1)).map (·.words.length)).sum + c)) := by
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega
        have hlt : n0 + (j0 + ((((p :: ps).take (q + 1)).map (·.words.length)).sum + c)) < env.length := by
          simp only [List.map_cons, List.sum_cons] at hl
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega
        rw [hidx, getD_append_lt hlt]
        exact hne)
    show Bound Q msg S (portsProg node nv τb ρ h n0 (p :: ps) j0 env.length k) i dr env
      (1 + ((p.tvars - h.m) + portsN h.m ps) + N) X
    rw [show 1 + ((p.tvars - h.m) + portsN h.m ps) + N = 1 + ((p.tvars - h.m) + (portsN h.m ps + N)) by omega]
    exact hb

omit [LawfulField R] [DecidableEq R] in
theorem lanePt_length {ρs : List R} {off m : Nat} (h : off + m ≤ ρs.length) : (lanePt ρs off m).length = m := by
  simp [lanePt]; omega

omit [LawfulField R] [DecidableEq R] in
theorem nvals_eq (h : AHost) : h.nvals = (h.ports.map (·.words.length)).sum := by
  simp [AHost.nvals, AHost.words, List.length_flatMap]

/-- **A host whose column's value cannot be both true values** bounds the hosts from it on. -/
theorem hostsProg_bad (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 3) (nv : Nat) (τb ρs : List R) (hτ : τb.length = 6) (V : Nat → R)
    (hQ : ∀ x e, Q x e = true → mle V x = e) {X : Nat} :
    ∀ (hs : List AHost) (off g : Nat) (hg : g < hs.length) (i : Nat) (dr env : List R),
      (∀ h ∈ hs, ∀ p ∈ h.ports, 6 ≤ p.s ∧ p.s + h.m ≤ p.tvars) →
      (∀ h ∈ hs, ∀ p ∈ h.ports, (h.nvals - 1 + h.stride * 2) + (p.words.length - 1 + (p.tvars - h.m) * 2) ≤ X) →
      off + (hs.map (·.m)).sum ≤ ρs.length →
      (∃ q, ∃ hq : q < hs[g].ports.length, ∃ c < hs[g].ports[q].words.length,
        mle (hostTab nv hs[g] (lanePt ρs (off + ((hs.take g).map (·.m)).sum) hs[g].m) V)
            (hostZ hs[g] τb (hs[g].words.getD (hs[g].j0 q + c) 0))
          ≠ mle (tgtTab nv hs[g].m hs[g].ports[q] (lanePt ρs (off + ((hs.take g).map (·.m)).sum) hs[g].m) V)
            (tgtZ hs[g].m hs[g].ports[q] τb c)) →
      Bound Q msg S (hostsProg node nv τb ρs hs off env.length) i dr env (hostsN hs) X
  | h :: hs, off, 0, _, i, dr, env, hwf, hX, hρs, ⟨q, hq, c, hc, hne⟩ => by
    simp only [List.getElem_cons_zero, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero] at hne hq hc
    have hρ : (lanePt ρs off h.m).length = h.m := lanePt_length (by simp at hρs; omega)
    let ms : List R := (List.range h.nvals).map fun j => msg (i + j) dr
    have hlen : (env ++ ms).length = env.length + h.nvals := by simp [ms]
    have hj : h.j0 q + c < h.nvals := by
      rw [nvals_eq]; exact sum_take_lt (·.words.length) h.ports q hq c hc
    refine Bound.recvs ?_
    show Bound Q msg S (segBatch node h.stride (env.length + h.nvals) _ (hostClaims h τb env.length) _)
      (i + h.nvals) dr (env ++ ms) (1 + (h.stride + (portsN h.m h.ports + hostsN hs))) X
    rw [← hlen]
    have hv := hostClaims_vals h τb (env := env ++ ms) (n0 := env.length) (by omega)
    by_cases he : (env ++ ms).getD (env.length + (h.j0 q + c)) zero
        = mle (hostTab nv h (lanePt ρs off h.m) V) (hostZ h τb (h.words.getD (h.j0 q + c) 0))
    · refine Bound.segBatch_any h2 node hv fun i' dr' ext => ?_
      have := portsProg_bad (Q := Q) (msg := msg) (S := S) (N := hostsN hs) (X := X)
        (k := fun n2 => hostsProg node nv τb ρs hs (off + h.m) n2)
        h2 hS node h0 h1 hnd nv τb _ hτ h env.length V hQ hρ h.ports 0 i' dr' (env ++ ms ++ ext) q hq
        (fun p hp => hwf h List.mem_cons_self p hp) (by have := hX h List.mem_cons_self _ (List.getElem_mem hq); omega)
        (by rw [← nvals_eq]; simp [ms]) ⟨c, hc, by
          have hlt : env.length + (h.j0 q + c) < (env ++ ms).length := by rw [hlen]; omega
          have e1 : (env ++ ms ++ ext).getD (env.length + (h.j0 q + c)) zero
              = (env ++ ms).getD (env.length + (h.j0 q + c)) zero := getD_append_lt hlt
          show (env ++ ms ++ ext).getD (env.length + (0 + (h.j0 q + c))) zero ≠ _
          rw [Nat.zero_add, e1, he]; exact hne⟩
      simpa [List.append_assoc] using this
    · have hb := Bound.segBatch (Q := Q) (msg := msg) (S := S) (i := i + h.nvals) (dr := dr)
        (k := fun n1 => portsProg node nv τb (lanePt ρs off h.m) h env.length h.ports 0 n1
          (fun n2 => hostsProg node nv τb ρs hs (off + h.m) n2))
        h2 hS node h0 h1 hnd (hostTab nv h (lanePt ρs off h.m) V)
        (fun x hx e hq' => by rw [← hostPt_mle nv h V hρ hx]; exact hQ _ e hq') hv
        (by
          unfold hostClaims
          rw [List.map_map]
          refine vals_ne hj ?_
          show (env ++ ms).getD (env.length + (h.j0 q + c)) zero
            ≠ sumTo (fun x => mul (eqTab (hostZ h τb (h.words.getD (h.j0 q + c) 0)) x) (hostTab nv h (lanePt ρs off h.m) V x)) _
          rw [show h.stride = (hostZ h τb (h.words.getD (h.j0 q + c) 0)).length by
            simp [hostZ, hτ, bitsPt, AHost.stride], sum_eq_mul_eq_mle]
          exact he)
        (portsN h.m h.ports + hostsN hs)
      refine Bound.mono hb ?_
      have := hX h List.mem_cons_self _ (List.getElem_mem hq)
      simp [hostClaims]; omega
  | h :: hs, off, g + 1, hg, i, dr, env, hwf, hX, hρs, hbad => by
    let ms : List R := (List.range h.nvals).map fun j => msg (i + j) dr
    have hlen : (env ++ ms).length = env.length + h.nvals := by simp [ms]
    refine Bound.recvs ?_
    show Bound Q msg S (segBatch node h.stride (env.length + h.nvals) _ (hostClaims h τb env.length) _)
      (i + h.nvals) dr (env ++ ms) (1 + (h.stride + (portsN h.m h.ports + hostsN hs))) X
    rw [← hlen]
    refine Bound.segBatch_any h2 node (hostClaims_vals h τb (by omega)) fun i' dr' ext => ?_
    refine portsProg_any h2 node nv τb _ h env.length (fun i'' dr'' env'' => ?_) h.ports 0 i' dr' _
      (by rw [← nvals_eq]; simp [ms])
    refine hostsProg_bad h2 hS node h0 h1 hnd nv τb ρs hτ V hQ hs (off + h.m) g (by simpa using hg) i'' dr'' env''
      (fun h' hh' => hwf h' (List.mem_cons_of_mem _ hh')) (fun h' hh' => hX h' (List.mem_cons_of_mem _ hh'))
      (by simp at hρs; omega) ?_
    obtain ⟨q, hq, c, hc, hne⟩ := hbad
    refine ⟨q, hq, c, hc, ?_⟩
    simpa [List.take_succ_cons, Nat.add_assoc] using hne

omit [LawfulField R] [DecidableEq R] in
theorem flat_getD : ∀ (ps : List APort) (q : Nat) (hq : q < ps.length) (c : Nat), c < ps[q].words.length →
    (ps.flatMap (·.words)).getD (((ps.take q).map (·.words.length)).sum + c) 0 = ps[q].words.getD c 0
  | p :: ps, 0, _, c, hc => by
    simp only [List.flatMap_cons, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.getElem_cons_zero] at hc ⊢
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hc]
  | p :: ps, q + 1, hq, c, hc => by
    have ih := flat_getD ps q (by simpa using hq) c hc
    simp only [List.flatMap_cons, List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
    rw [List.getD_eq_getElem?_getD, Nat.add_assoc, List.getElem?_append_right (by omega),
      show p.words.length + ((((ps.take q).map (·.words.length)).sum) + c) - p.words.length
        = ((ps.take q).map (·.words.length)).sum + c by omega, ← List.getD_eq_getElem?_getD, ih]

omit [LawfulField R] [DecidableEq R] in
theorem sum_take_add_le : ∀ (l : List AHost) (g : Nat) (hg : g < l.length),
    ((l.take g).map (·.m)).sum + l[g].m ≤ (l.map (·.m)).sum
  | h :: l, 0, _ => by simp
  | h :: l, g + 1, hg => by
    have := sum_take_add_le l g (by simpa using hg)
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]; omega

omit [LawfulField R] [DecidableEq R] in
theorem off_add_le (L : ALink) (g : Nat) (hg : g < L.hosts.length) : L.off g + L.hosts[g].m ≤ L.M :=
  sum_take_add_le L.hosts g hg

/-- **The aligned link's bound.** If bit `b₀` of word `w` of lane `u₀` of host `g` is not bit `b₀` of
column `c` of entry `u₀` of port `q`'s companion, then on any strategy the verifier is accepted on
at most `(6 + m + X) / |S|` of its coins, `m` the host's lane variables and `X` a bound on every
host batch with one companion batch. -/
theorem alignedProg_bound (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero)
    (h1 : node 1 = one) (hnd : NodesDistinct node 3) (L : ALink) (V : Nat → R)
    (hQ : ∀ x e, Q x e = true → mle V x = e) (hwf : L.WF) {X : Nat}
    (hX : ∀ h ∈ L.hosts, ∀ p ∈ h.ports, (h.nvals - 1 + h.stride * 2) + (p.words.length - 1 + (p.tvars - h.m) * 2) ≤ X)
    (g : Nat) (hg : g < L.hosts.length) (q : Nat) (hq : q < L.hosts[g].ports.length) (c : Nat)
    (hc : c < L.hosts[g].ports[q].words.length) (u₀ b₀ : Nat) (hu : u₀ < 2 ^ L.hosts[g].m) (hb : b₀ < 64)
    (hne : V (hostIdx L.nv L.hosts[g] (L.hosts[g].ports[q].words.getD c 0) u₀ b₀)
      ≠ V (tgtIdx L.nv L.hosts[g].m L.hosts[g].ports[q] c u₀ b₀)) :
    Bound Q msg S (alignedProg node L) 0 [] [] L.coins (6 + (L.hosts[g].m + X)) := by
  let h := L.hosts[g]
  let hcol : Nat → Nat → R := fun u b => V (hostIdx L.nv h (h.ports[q].words.getD c 0) u b)
  let tcol : Nat → Nat → R := fun u b => V (tgtIdx L.nv h.m h.ports[q] c u b)
  let diff : Nat → R := fun b => sub (hcol u₀ b) (tcol u₀ b)
  refine Bound.coins (a := 6) (fun τb => decide (mle diff τb = zero))
    (mle_zero_count S hS diff 6 ⟨b₀, by omega, fun h0' => hne (eq_of_sub_eq_zero h0')⟩) (fun τb hτ hA => ?_)
  have hτl : τb.length = 6 := tuples_length S 6 τb hτ
  have hdτ : mle diff τb ≠ zero := fun h' => by simp [h'] at hA
  let tab : Nat → R := fun u => sub (mle (hcol u) τb) (mle (tcol u) τb)
  have htab : tab u₀ ≠ zero := by
    show sub (mle (hcol u₀) τb) (mle (tcol u₀) τb) ≠ zero
    rw [← mle_sub]; exact hdτ
  have hle : L.off g + h.m ≤ L.M := off_add_le L g hg
  have hA2 := count_slice S (L.off g) h.m (L.M - L.off g - h.m) h.m (fun ρ => decide (mle tab ρ = zero))
    (mle_zero_count S hS tab h.m ⟨u₀, hu, htab⟩)
  rw [show L.off g + (h.m + (L.M - L.off g - h.m)) = L.M by omega] at hA2
  refine Bound.coins (a := L.M) (fun ρs => decide (mle tab (lanePt ρs (L.off g) h.m) = zero)) hA2
    (fun ρs hρs hB => ?_)
  have hρl : ρs.length = L.M := tuples_length S L.M ρs hρs
  have hρ : (lanePt ρs (L.off g) h.m).length = h.m := lanePt_length (by omega)
  have hdρ : mle tab (lanePt ρs (L.off g) h.m) ≠ zero := fun h' => by simp [h'] at hB
  obtain ⟨hs6, hsm⟩ := hwf h (List.getElem_mem hg) _ (List.getElem_mem hq)
  refine hostsProg_bad h2 hS node h0 h1 hnd L.nv τb ρs hτl V hQ L.hosts 0 g hg 0 ([] ++ τb ++ ρs) []
    (fun h' hh p hp => hwf h' hh p hp) hX (by unfold ALink.M at hρl; omega) ⟨q, hq, c, hc, ?_⟩
  rw [Nat.zero_add]
  show mle (hostTab L.nv h (lanePt ρs (L.off g) h.m) V) (hostZ h τb (h.words.getD (h.j0 q + c) 0))
    ≠ mle (tgtTab L.nv h.m h.ports[q] (lanePt ρs (L.off g) h.m) V) (tgtZ h.m h.ports[q] τb c)
  rw [show h.words.getD (h.j0 q + c) 0 = h.ports[q].words.getD c 0 from flat_getD h.ports q hq c hc,
    host_honest L.nv h V hτl hρ, tgt_honest L.nv h.m h.ports[q] V hτl hρ hs6 hsm]
  intro heq
  apply hdρ
  show mle (fun u => sub (mle (hcol u) τb) (mle (tcol u) τb)) _ = zero
  rw [mle_sub]
  exact (LawfulIntegralDomain.sub_eq_zero_iff _ _).mpr heq

end Bounds

/-! ## 6. The aligned links of a `sem_vm` trace -/

section Trace

open PanZk.Zkvm.SemVmLinks PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRegionsEmit.SemReg PanZk.Zkvm.SemVmRefine

variable {R : Type} [LawfulField R] [DecidableEq R] {S : List R}

/-- **The committed table holds a trace's aligned ports.** Each checked aligned port `p` of region
lanes `t` is port `q` of host `g` of the aligned link, with one value word per column; the host has
a lane for each of `t`'s; and the table's bits are the bits of each lane's words and of the
companion's entries. -/
def AlignedHolds (L : ALink) (V : Nat → R) (T : Trace) : Prop :=
  ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, ¬ isPerm p →
    ∃ g, ∃ hg : g < L.hosts.length, ∃ q, ∃ hq : q < L.hosts[g].ports.length,
      L.hosts[g].ports[q].words.length = p.vals.length ∧ t.2.length ≤ 2 ^ L.hosts[g].m ∧
      ∀ c, c < p.vals.length → ∀ (u : Nat) (hu : u < t.2.length), ∀ b, b < 64 →
        V (hostIdx L.nv L.hosts[g] (L.hosts[g].ports[q].words.getD c 0) u b)
            = bitVal ((t.2[u] (p.vals.getD c 0)).getLsbD b) ∧
          V (tgtIdx L.nv L.hosts[g].m L.hosts[g].ports[q] c u b) = bitVal ((T.comp t.1 p u c).getLsbD b)

/-- **`LinkRuns.aligned`**: run `i` of the proof is the aligned link's verifier on a table that
holds the trace, so a checked aligned port that does not hold its companion makes that run sound
with `X` at least `6 + m + Xb` for every host, `Xb` a bound on a host batch with one companion
batch. -/
theorem aligned_checked (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero)
    (h1 : node 1 = one) (hnd : NodesDistinct node 3) (L : ALink) (V : Nat → R) (T : Trace)
    {Q : List R → R → Bool} (hQ : ∀ x e, Q x e = true → mle V x = e) (hwf : L.WF)
    (cs : List (Co R (List R))) (i : Nat) (hi : i < cs.length) (hprog : cs[i].prog = alignedProg node L)
    (hn : cs[i].n = L.coins) {Xb X : Nat}
    (hXb : ∀ h ∈ L.hosts, ∀ p ∈ h.ports, (h.nvals - 1 + h.stride * 2) + (p.words.length - 1 + (p.tvars - h.m) * 2) ≤ Xb)
    (hX : ∀ h ∈ L.hosts, 6 + (h.m + Xb) ≤ X)
    (hold : AlignedHolds L V T) :
    ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, ¬ isPerm p → Checked S Q cs X (AlignedOk T t p) := by
  intro t ht p hp hperm hbad
  obtain ⟨g, hg, q, hq, hlen, hlanes, hbits⟩ := hold t ht p hp hperm
  have : ∃ c, c < p.vals.length ∧ ∃ (u : Nat) (hu : u < t.2.length), t.2[u] (p.vals.getD c 0) ≠ T.comp t.1 p u c := by
    apply Classical.byContradiction
    intro hn
    exact hbad fun c hc u hu => Classical.byContradiction fun hne => hn ⟨c, hc, u, hu, hne⟩
  obtain ⟨c, hc, u, hu, hne⟩ := this
  obtain ⟨b, hb, hbne⟩ := Dsig.Piop.PointerLink.wordBits_differ (R := R) (t.2[u] (p.vals.getD c 0)).isLt
    (T.comp t.1 p u c).isLt (fun h' => hne (BitVec.eq_of_toNat_eq h'))
  have hb64 : b < 64 := by simpa using hb
  obtain ⟨e1, e2⟩ := hbits c hc u hu b hb64
  refine ⟨i, hi, fun msg => ?_⟩
  have hB := alignedProg_bound (Q := Q) (msg := msg) (X := Xb) h2 hS node h0 h1 hnd L V hQ hwf hXb
    g hg q hq c (by rw [hlen]; exact hc) u b (Nat.lt_of_lt_of_le hu hlanes) hb64 (by
      rw [e1, e2]
      intro heq
      apply hbne
      show sub (bitVal ((t.2[u] (p.vals.getD c 0)).toNat.testBit b)) (bitVal ((T.comp t.1 p u c).toNat.testBit b)) = zero
      have := heq
      simp only [BitVec.getLsbD] at this
      rw [this]; exact LawfulCommRing.sub_self _)
  rw [hprog, hn]
  exact Nat.le_trans hB (Nat.mul_le_mul_right _ (hX _ (List.getElem_mem hg)))

end Trace

#assert_std_axioms mle_append mle_bitsPt mle_bitsPt_append mle_fubini hostPt_mle tgtPt_mle host_honest tgt_honest
  portsProg_any portsProg_bad hostsProg_bad alignedProg_bound aligned_checked

end PanZk.Zkvm.HiddenAligned
