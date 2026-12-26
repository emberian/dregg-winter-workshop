-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.Wqo
import Dsig.Compiler.WRegionSlab

/-! # `Dsig.Compiler.LoopSupercompile`: a loop driven along the exits it may take

`WRegionSlab` unrolls a counted loop and folds constants as it goes, so a loop whose state is known costs
nothing. A loop that may stop early loses that: after one test on data every carried word is a choice
between "stopped" and "went on", and a counter or a power that was a constant is one no longer. Later rounds
then multiply and look up where a shift or a table entry would do.

`drive` keeps the two cases apart. It follows a loop whose body starts with a conditional on a carried
flag, including the shape `WordRvsdg.roundW` gives every tail-controlled loop and Catena's counted
fold with an index update after the test. Each arm runs the same remaining nodes. Known words stay
known along that arm, and a round proved to leave the state unchanged returns at once. Only the
carried words that are read later are returned.

* `drive_eval`: whatever is known and whenever driving stops, the result is the loop, with the same outputs,
  memory, traces and traps.
* `drive_size_bounded`: the code is bounded by a number that does not depend on the loop's bound. Past
  `limit` rounds from the end, a configuration in which an earlier one embeds ends the driving and the rest
  stays a loop; that this happens on every path is Kruskal's theorem (`Wqo.homeoEmbed_wqo`).
* `supercompile_eval`: the pass on a region that ends in such a loop, its first configuration read off the
  nodes before the loop. Only the carried words the region returns come out of the loop.
* `driveAt_eval`, `superAll_eval`: the pass on a loop that has nodes after it. It keeps as many results as it has
  carried words, a copy of a word that is read in place of each that is not (`keepAt`), so those nodes are as they
  were (`nodes_set`); `superAll` drives every loop that is a node of the region.
* `compileBest_sat_iff`, `compileBest_rows_le`: the circuit of the driven region where that has no more rows
  of any kind, and otherwise the one of `Slab.compileOpt`. -/

namespace Dsig.Compiler.WRegion.Loop

open Dsig.Compiler.WRegion Dsig.Compiler.WRegion.Opt Dsig.Compiler.Wqo

set_option autoImplicit false

/-! ## What is known of a word -/

/-- A word, or nothing known. -/
abbrev Abs := Option Word64

/-- What is known of the values `vs` holds of them. -/
def Sound (as : List Abs) (vs : List WVal) : Prop :=
  ∀ (i : Nat) (c : Word64) (v : WVal), as[i]? = some (some c) → vs[i]? = some v → v.asWord64 = c

def absPort (ins : List Abs) (vals : List (List Abs)) : WPort → Abs
  | .inp i => (ins[i]?).join
  | .out n k => ((vals[n]?).bind (·[k]?)).join

def meet (a b : Abs) : Abs := if a = b then a else none

def lift2 (f : Word64 → Word64 → Word64) (a b : Abs) : Abs := a.bind fun x => b.map (f x)

def iterA (f : List Abs → List Abs) : Nat → List Abs → List Abs
  | 0, as => as
  | n + 1, as => iterA f n (f as)

mutual
/-- What is known of the outputs of a region. -/
def absR : WRegion → List Abs → List Abs
  | .mk _ ns outs, as => outs.map (absPort as (absNs ns as []))

def absNs : List WNode → List Abs → List (List Abs) → List (List Abs)
  | [], _, vals => vals
  | n :: ns, as, vals => absNs ns as (vals ++ [absN n as vals])

def absN : WNode → List Abs → List (List Abs) → List Abs
  | .const64 c, _, _ => [some c]
  | .binOp op a b, as, vals => [lift2 op.eval (absPort as vals a) (absPort as vals b)]
  | .cmpOp op a b, as, vals =>
    [lift2 (fun x y => if op.eval x y then 1#64 else 0#64) (absPort as vals a) (absPort as vals b)]
  | .shiftConst op a k, as, vals => [(absPort as vals a).map fun x => op.eval x k]
  | .gamma p args t e, as, vals =>
    match absPort as vals p with
    | some c => if c != 0#64 then absR t (args.map (absPort as vals)) else absR e (args.map (absPort as vals))
    | none => List.zipWith meet (absR t (args.map (absPort as vals))) (absR e (args.map (absPort as vals)))
  | .theta n args body, as, vals => iterA (absR body) n (args.map (absPort as vals))
  | .assertNz _, _, _ => []
  | .angelicWitness _ _ _, _, _ => []
  | .ramLoad _ _, _, _ => []
  | .ramStore _ _ _, _, _ => []
  | .shoutRead _ _ _, _, _ => []
  | .coprocCall _ _ _, _, _ => []
end

/-- Every value a port holds is as `absPort` says. -/
def SoundE (as : List Abs) (avals : List (List Abs)) (ins : List WVal) (vals : List (List WVal)) : Prop :=
  avals.length = vals.length ∧ ∀ (p : WPort) (c : Word64) (v : WVal), absPort as avals p = some c → getWVal ins vals p = some v → v.asWord64 = c

theorem soundE_nil {as : List Abs} {ins : List WVal} (h : Sound as ins) : SoundE as [] ins [] := by
  refine ⟨rfl, fun p c v h1 h2 => ?_⟩
  cases p with
  | inp i =>
    simp only [absPort, Option.join_eq_some_iff] at h1
    exact h i c v h1 h2
  | out n k => simp [absPort] at h1

theorem soundE_snoc {as : List Abs} {avals : List (List Abs)} {ins : List WVal} {vals : List (List WVal)}
    (h : SoundE as avals ins vals) {a : List Abs} {o : List WVal} (ha : Sound a o) :
    SoundE as (avals ++ [a]) ins (vals ++ [o]) := by
  refine ⟨by simp [h.1], fun p c v h1 h2 => ?_⟩
  cases p with
  | inp i => exact h.2 (.inp i) c v h1 h2
  | out n k =>
    by_cases hn : n = vals.length
    · subst hn
      rw [getWVal_new] at h2
      simp only [absPort, ← h.1, List.getElem?_concat_length, Option.bind_some, Option.join_eq_some_iff] at h1
      exact ha k c v h1 h2
    · rw [getWVal_other _ _ _ _ hn] at h2
      refine h.2 (.out n k) c v ?_ h2
      simp only [absPort] at h1 ⊢
      rcases Nat.lt_or_ge n avals.length with hl | hl
      · rwa [List.getElem?_append_left hl] at h1
      · rw [List.getElem?_eq_none (by simp; have := h.1; omega)] at h1
        simp at h1

theorem sound_ports {as : List Abs} {avals : List (List Abs)} {ins : List WVal} {vals : List (List WVal)}
    (h : SoundE as avals ins vals) : ∀ (ps : List WPort) (vs : List WVal), ps.mapM (getWVal ins vals) = some vs →
      Sound (ps.map (absPort as avals)) vs
  | [], vs, hv => by
    intro i c v h1
    simp at h1
  | p :: ps, vs, hv => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hv
    obtain ⟨v, hv1, vs', hv2, rfl⟩ := hv
    intro i c u h1 h2
    cases i with
    | zero =>
      simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      subst h2
      exact h.2 p c v h1 hv1
    | succ i =>
      simp only [List.map_cons, List.getElem?_cons_succ] at h1 h2
      exact sound_ports h ps vs' hv2 i c u h1 h2

theorem sound_one {a : Abs} {w : Word64} (h : ∀ c, a = some c → w = c) : Sound [a] [.w64 w] := by
  intro i c v h1 h2
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h2
    exact h c h1
  | succ i => simp at h1

theorem sound_nil (vs : List WVal) : Sound [] vs := fun i c v h => by simp at h

theorem lift2_some {f : Word64 → Word64 → Word64} {a b : Abs} {c : Word64} (h : lift2 f a b = some c) :
    ∃ x y, a = some x ∧ b = some y ∧ f x y = c := by
  unfold lift2 at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨x, h1, y, h2, h3⟩ := h
  exact ⟨x, y, h1, h2, h3⟩

theorem sound_meet {a b : List Abs} {vs : List WVal} (h : Sound a vs ∨ Sound b vs) : Sound (List.zipWith meet a b) vs := by
  intro i c v h1 h2
  rw [List.getElem?_zipWith] at h1
  cases ha : a[i]? with
  | none => rw [ha] at h1; simp at h1
  | some x =>
    cases hb : b[i]? with
    | none => rw [ha, hb] at h1; simp at h1
    | some y =>
      rw [ha, hb] at h1
      simp only [Option.some.injEq] at h1
      unfold meet at h1
      split at h1
      · rename_i e
        subst e; subst h1
        rcases h with h | h
        · exact h i c v ha h2
        · exact h i c v hb h2
      · cases h1

theorem iterA_sound {f : List WVal → WExecState → Option (List WVal × WExecState)} {g : List Abs → List Abs}
    (hf : ∀ as xs st o st', Sound as xs → f xs st = some (o, st') → Sound (g as) o) :
    ∀ (n : Nat) (as : List Abs) (xs : List WVal) (st : WExecState) (o : List WVal) (st' : WExecState), Sound as xs →
      iterateW f n xs st = some (o, st') → Sound (iterA g n as) o
  | 0, as, xs, st, o, st', h, he => by
    simp only [iterateW, Option.some.injEq, Prod.mk.injEq] at he
    rw [← he.1]; exact h
  | n + 1, as, xs, st, o, st', h, he => by
    simp only [iterateW] at he
    split at he
    · cases he
    · rename_i xs' s1 h1
      exact iterA_sound hf n _ xs' s1 o st' (hf as xs st xs' s1 h h1) he

mutual
theorem absR_sound : ∀ (r : WRegion) (as : List Abs) (ins : List WVal) (st : WExecState) (act : Bool) (o : List WVal)
    (st' : WExecState), Sound as ins → r.eval ins st act = some (o, st') → Sound (absR r as) o
  | .mk tys ns outs, as, ins, st, act, o, st', h, he => by
    simp only [WRegion.eval] at he
    split at he
    · split at he
      · cases he
      · rename_i vals s1 h1
        split at he
        · cases he
        · rename_i res h2
          simp only [Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, _⟩ := he
          rw [absR]
          exact sound_ports (absNs_sound ns as [] ins [] st act vals s1 (soundE_nil h) h1) outs res h2
    · cases he

theorem absNs_sound : ∀ (ns : List WNode) (as : List Abs) (avals : List (List Abs)) (ins : List WVal)
    (vals : List (List WVal)) (st : WExecState) (act : Bool) (vals' : List (List WVal)) (st' : WExecState),
    SoundE as avals ins vals → evalWNodes ns ins vals st act = some (vals', st') →
      SoundE as (absNs ns as avals) ins vals'
  | [], as, avals, ins, vals, st, act, vals', st', h, he => by
    simp only [evalWNodes, Option.some.injEq, Prod.mk.injEq] at he
    rw [← he.1, absNs]; exact h
  | n :: ns, as, avals, ins, vals, st, act, vals', st', h, he => by
    simp only [evalWNodes] at he
    split at he
    · cases he
    · rename_i o s1 h1
      rw [absNs]
      exact absNs_sound ns as _ ins _ s1 act vals' st'
        (soundE_snoc h (absN_sound n as avals ins vals st act o s1 h h1)) he

theorem absN_sound : ∀ (n : WNode) (as : List Abs) (avals : List (List Abs)) (ins : List WVal)
    (vals : List (List WVal)) (st : WExecState) (act : Bool) (o : List WVal) (st' : WExecState),
    SoundE as avals ins vals → evalWNode n ins vals st act = some (o, st') → Sound (absN n as avals) o
  | .const64 c, as, avals, ins, vals, st, act, o, st', h, he => by
    simp only [evalWNode, Option.some.injEq, Prod.mk.injEq] at he
    rw [← he.1, absN]
    exact sound_one fun d hd => Option.some.inj hd
  | .binOp op a b, as, avals, ins, vals, st, act, o, st', h, he => by
    simp only [evalWNode] at he
    split at he
    · rename_i x y hx hy
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      rw [← he.1, absN]
      refine sound_one fun c hc => ?_
      obtain ⟨u, v, h1, h2, rfl⟩ := lift2_some hc
      rw [h.2 _ _ _ h1 hx, h.2 _ _ _ h2 hy]
    · cases he
  | .cmpOp op a b, as, avals, ins, vals, st, act, o, st', h, he => by
    simp only [evalWNode] at he
    split at he
    · rename_i x y hx hy
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      rw [← he.1, absN]
      refine sound_one fun c hc => ?_
      obtain ⟨u, v, h1, h2, rfl⟩ := lift2_some hc
      rw [h.2 _ _ _ h1 hx, h.2 _ _ _ h2 hy]
    · cases he
  | .shiftConst op a k, as, avals, ins, vals, st, act, o, st', h, he => by
    simp only [evalWNode] at he
    split at he
    · rename_i x hx
      split at he
      · simp only [Option.some.injEq, Prod.mk.injEq] at he
        rw [← he.1, absN]
        refine sound_one fun c hc => ?_
        obtain ⟨u, h1, rfl⟩ := Option.map_eq_some_iff.mp hc
        rw [h.2 _ _ _ h1 hx]
      · cases he
    · cases he
  | .gamma p args t e, as, avals, ins, vals, st, act, o, st', h, he => by
    simp only [evalWNode] at he
    split at he
    · rename_i pv av hp ha
      have hs := sound_ports h args av ha
      rw [absN]
      split
      · rename_i c hc
        rw [h.2 _ _ _ hc hp] at he
        split at he
        · rename_i hb; rw [ite_eq_left hb]; exact absR_sound t _ av st act o st' hs he
        · rename_i hb; rw [ite_eq_right hb]; exact absR_sound e _ av st act o st' hs he
      · split at he
        · exact sound_meet (.inl (absR_sound t _ av st act o st' hs he))
        · exact sound_meet (.inr (absR_sound e _ av st act o st' hs he))
    · cases he
  | .theta n args body, as, avals, ins, vals, st, act, o, st', h, he => by
    simp only [evalWNode] at he
    split at he
    · rename_i av ha
      rw [absN]
      exact iterA_sound (f := fun xs s => body.eval xs s act)
        (fun as xs st o st' h he => absR_sound body as xs st act o st' h he) n _ av st o st' (sound_ports h args av ha) he
    · cases he
  | .assertNz _, _, _, _, _, _, _, _, _, _, _ => by rw [absN]; exact sound_nil _
  | .angelicWitness .., _, _, _, _, _, _, _, _, _, _ => by rw [absN]; exact sound_nil _
  | .ramLoad .., _, _, _, _, _, _, _, _, _, _ => by rw [absN]; exact sound_nil _
  | .ramStore .., _, _, _, _, _, _, _, _, _, _ => by rw [absN]; exact sound_nil _
  | .shoutRead .., _, _, _, _, _, _, _, _, _, _ => by rw [absN]; exact sound_nil _
  | .coprocCall .., _, _, _, _, _, _, _, _, _, _ => by rw [absN]; exact sound_nil _
end

/-! ## Regions put together -/

variable {k : Nat}

def sorts (n : Nat) : List WRegSort := List.replicate n .word64
def inps (n : Nat) : List WPort := (List.range n).map .inp

/-- What is known of carried word `i`. -/
def at' (cfg : List Abs) (i : Nat) : Abs := (cfg[i]?).join

/-- One node for each carried word, its value where it is known. -/
def pins (k : Nat) (cfg : List Abs) : List WNode := (List.range k).map fun i => .const64 ((at' cfg i).getD 0#64)

/-- Carried word `i`, as a constant where it is known. -/
def pin (cfg : List Abs) (i : Nat) : WPort := if (at' cfg i).isSome then .out i 0 else .inp i

/-- The carried words `keep`, at once. -/
def ret (k : Nat) (keep : List Nat) (cfg : List Abs) : WRegion := .mk (sorts k) (pins k cfg) (keep.map (pin cfg))

/-- One round `a`, then `r`. -/
def andThen (k m : Nat) (cfg : List Abs) (a r : WRegion) : WRegion :=
  .mk (sorts k) (pins k cfg ++ [.theta 1 ((List.range k).map (pin cfg)) a, .theta 1 ((List.range k).map (.out k)) r])
    ((List.range m).map (.out (k + 1)))

/-- `n` rounds of `body`. -/
def rounds (k : Nat) (keep : List Nat) (cfg : List Abs) (n : Nat) (body : WRegion) : WRegion :=
  .mk (sorts k) (pins k cfg ++ [.theta n ((List.range k).map (pin cfg)) body]) (keep.map (.out k))

/-- `t` when carried word `f` is not 0, else `e`. -/
def branch (k m f : Nat) (t e : WRegion) : WRegion :=
  .mk (sorts k) [.gamma (.inp f) (inps k) t e] ((List.range m).map (.out 0))

/-- What a configuration says holds of the words `ws`. -/
def Fits (cfg : List Abs) (ws : List Word64) : Prop := ∀ (i : Nat) (c : Word64), at' cfg i = some c → ws[i]? = some c ∨ ws.length ≤ i

theorem fits_sound {cfg : List Abs} {ws : List Word64} (h : Sound cfg (ws.map .w64)) : Fits cfg ws := by
  intro i c hc
  rcases Nat.lt_or_ge i ws.length with hi | hi
  · refine .inl ?_
    have := h i c (.w64 ws[i]) (Option.join_eq_some_iff.mp hc) (by simp [hi])
    rw [List.getElem?_eq_getElem hi, ← this]; rfl
  · exact .inr hi

theorem sound_fits {cfg : List Abs} {ws : List Word64} (h : Fits cfg ws) : Sound cfg (ws.map .w64) := by
  intro i c v h1 h2
  simp only [List.getElem?_map, Option.map_eq_some_iff] at h2
  obtain ⟨w, hw, rfl⟩ := h2
  rcases h i c (by rw [at', h1]; rfl) with h | h
  · rw [hw] at h; exact Option.some.inj h
  · rw [List.getElem?_eq_none h] at hw; cases hw

theorem eval_mk (tys : List WRegSort) (ns : List WNode) (outs : List WPort) (ins : List WVal) (st : WExecState) (act : Bool) :
    (WRegion.mk tys ns outs).eval ins st act = if ins.length = tys.length then
      (evalWNodes ns ins [] st act).bind fun r => (outs.mapM (getWVal ins r.1)).map (·, r.2) else none := by
  simp only [WRegion.eval]
  split
  · cases evalWNodes ns ins [] st act with
    | none => rfl
    | some r =>
      simp only [Option.bind_some]
      cases outs.mapM (getWVal ins r.1) <;> rfl
  · rfl

theorem nodes_one (n : WNode) (ins : List WVal) (vals : List (List WVal)) (st : WExecState) (act : Bool) :
    evalWNodes [n] ins vals st act = (evalWNode n ins vals st act).map fun r => (vals ++ [r.1], r.2) := by
  simp only [evalWNodes]
  cases evalWNode n ins vals st act <;> rfl

theorem iterate_one (f : List WVal → WExecState → Option (List WVal × WExecState)) (xs : List WVal) (st : WExecState) :
    iterateW f 1 xs st = f xs st := by
  simp only [iterateW]
  cases f xs st <;> rfl

theorem iterate_succ (f : List WVal → WExecState → Option (List WVal × WExecState)) (n : Nat) (xs : List WVal) (st : WExecState) :
    iterateW f (n + 1) xs st = (f xs st).bind fun r => iterateW f n r.1 r.2 := by
  simp only [iterateW]
  cases f xs st <;> rfl

theorem mapM_some {α β : Type} {g : α → Option β} {h : α → β} : ∀ (l : List α), (∀ a ∈ l, g a = some (h a)) → l.mapM g = some (l.map h)
  | [], _ => rfl
  | a :: l, H => by
    rw [List.mapM_cons, H a List.mem_cons_self, mapM_some l fun b hb => H b (List.mem_cons_of_mem _ hb)]; rfl

theorem mapM_map' {α β γ : Type} (f : α → β) (g : β → Option γ) (l : List α) : (l.map f).mapM g = l.mapM fun a => g (f a) :=
  List.mapM_map

theorem pins_eval (cfg : List Abs) (ins : List WVal) (st : WExecState) (act : Bool) : ∀ (l : List Nat) (vals : List (List WVal)),
    evalWNodes (l.map fun i => .const64 ((at' cfg i).getD 0#64)) ins vals st act =
      some (vals ++ l.map fun i => [.w64 ((at' cfg i).getD 0#64)], st)
  | [], vals => by simp [evalWNodes]
  | i :: l, vals => by simp [evalWNodes, evalWNode, pins_eval cfg ins st act l]

/-- The words of the pinned ports are the words. -/
theorem pin_get {cfg : List Abs} {ws : List Word64} (h : Fits cfg ws) (hk : ws.length = k) (more : List (List WVal)) {i : Nat} (hi : i < k) :
    getWVal (ws.map .w64) ((List.range k).map (fun i => [WVal.w64 ((at' cfg i).getD 0#64)]) ++ more) (pin cfg i) =
      some (.w64 (ws.getD i 0#64)) := by
  have hw : ws[i]? = some (ws.getD i 0#64) := by simp [hk ▸ hi, List.getD_eq_getElem?_getD]
  unfold pin
  cases hc : at' cfg i with
  | none => simp only [Option.isSome_none, Bool.false_eq_true, ite_false, getWVal, List.getElem?_map, hw, Option.map_some]
  | some c =>
    rcases h i c hc with h1 | h1
    · rw [hw] at h1
      rw [Option.some.inj h1]
      simp [getWVal, List.getElem?_append_left, hi, hc]
    · omega

theorem pin_all {cfg : List Abs} {ws : List Word64} (h : Fits cfg ws) (hk : ws.length = k) (more : List (List WVal)) :
    ((List.range k).map (pin cfg)).mapM
      (getWVal (ws.map .w64) ((List.range k).map (fun i => [WVal.w64 ((at' cfg i).getD 0#64)]) ++ more)) = some (ws.map .w64) := by
  rw [mapM_map', mapM_some (h := fun i => .w64 (ws.getD i 0#64)) _ fun i hi => pin_get h hk more (List.mem_range.mp hi)]
  congr 1
  apply List.ext_getElem (by simp [hk])
  intro i h1 h2
  simp at h1 h2
  simp [List.getD_eq_getElem?_getD, h2]

/-- The words at `keep`. -/
def project (keep : List Nat) (vs : List WVal) : Option (List WVal) := keep.mapM (vs[·]?)

theorem range_get (o : List WVal) (m : Nat) (h : o.length = m) : (List.range m).mapM (o[·]?) = some o := by
  subst h
  rw [mapM_some (h := fun i => o.getD i (.w64 0#64)) _ fun i hi => by
    have := List.mem_range.mp hi
    simp [List.getD_eq_getElem?_getD, this]]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, h2]

section
variable {keep : List Nat} {cfg : List Abs} {ws : List Word64} (h : Fits cfg ws) (hk : ws.length = k)
include h hk

theorem ret_eval (hkeep : ∀ i ∈ keep, i < k) (st : WExecState) (act : Bool) :
    (ret k keep cfg).eval (ws.map .w64) st act = (project keep (ws.map .w64)).map (·, st) := by
  rw [ret, eval_mk, ite_eq_left (by simp [sorts, hk]), pins, pins_eval, Option.bind_some, List.nil_append]
  have e : ∀ i, i < k → getWVal (ws.map .w64) ((List.range k).map fun i => [WVal.w64 ((at' cfg i).getD 0#64)]) (pin cfg i) =
      some (.w64 (ws.getD i 0#64)) := fun i hi => by
    have := pin_get h hk [] hi
    rwa [List.append_nil] at this
  have e' : project keep (ws.map .w64) = some (keep.map fun i => .w64 (ws.getD i 0#64)) := mapM_some _ fun i hi => by
    have : i < ws.length := hk ▸ hkeep i hi
    simp [List.getD_eq_getElem?_getD, this]
  dsimp only
  rw [mapM_map', mapM_some _ fun i hi => e i (hkeep i hi), e']

theorem rounds_eval (n : Nat) (body : WRegion) (st : WExecState) (act : Bool) :
    (rounds k keep cfg n body).eval (ws.map .w64) st act =
      (iterateW (fun xs s => body.eval xs s act) n (ws.map .w64) st).bind fun r => (project keep r.1).map (·, r.2) := by
  rw [rounds, eval_mk, ite_eq_left (by simp [sorts, hk]), evalWNodes_append, pins, pins_eval, Option.bind_some, nodes_one, List.nil_append]
  have e := pin_all h hk []
  rw [List.append_nil] at e
  simp only [evalWNode, e]
  cases iterateW (fun xs s => body.eval xs s act) n (ws.map .w64) st with
  | none => rfl
  | some r =>
    simp only [Option.map_some, Option.bind_some]
    congr 1
    rw [mapM_map', project]
    congr 1
    funext i
    have hl : ((List.range k).map fun i => [WVal.w64 ((at' cfg i).getD 0#64)]).length = k := by simp
    have := getWVal_new (ws.map .w64) ((List.range k).map fun i => [WVal.w64 ((at' cfg i).getD 0#64)]) r.1 i
    rwa [hl] at this

theorem andThen_eval (m : Nat) (a r : WRegion) (ha : a.outputs.length = k) (hr : r.outputs.length = m) (st : WExecState) (act : Bool) :
    (andThen k m cfg a r).eval (ws.map .w64) st act =
      (a.eval (ws.map .w64) st act).bind fun q => r.eval q.1 q.2 act := by
  rw [andThen, eval_mk, ite_eq_left (by simp [sorts, hk]), evalWNodes_append, pins, pins_eval, Option.bind_some, List.nil_append]
  have e := pin_all h hk []
  rw [List.append_nil] at e
  simp only [evalWNodes, evalWNode, e, iterate_one]
  cases h1 : a.eval (ws.map .w64) st act with
  | none => rfl
  | some q =>
    obtain ⟨us, hu, hul⟩ := region_words a ws st act q.1 q.2 h1
    have hl : ((List.range k).map fun i => [WVal.w64 ((at' cfg i).getD 0#64)]).length = k := by simp
    have g1 : ((List.range k).map (WPort.out k)).mapM
        (getWVal (ws.map .w64) ((List.range k).map (fun i => [WVal.w64 ((at' cfg i).getD 0#64)]) ++ [q.1])) = some q.1 := by
      rw [mapM_map']
      have : ∀ i, getWVal (ws.map .w64) ((List.range k).map (fun i => [WVal.w64 ((at' cfg i).getD 0#64)]) ++ [q.1]) (.out k i) = q.1[i]? := fun i => by
        have := getWVal_new (ws.map .w64) ((List.range k).map fun i => [WVal.w64 ((at' cfg i).getD 0#64)]) q.1 i
        rwa [hl] at this
      simp only [this]
      exact range_get _ _ (by rw [hu]; simp [hul, ha])
    simp only [g1, Option.bind_some]
    cases h2 : r.eval q.1 q.2 act with
    | none => rfl
    | some p =>
      rw [hu] at h2
      obtain ⟨vs, hv, hvl⟩ := region_words r us q.2 act p.1 p.2 h2
      simp only [Option.bind_some]
      rw [mapM_map']
      have hl2 : ((List.range k).map (fun i => [WVal.w64 ((at' cfg i).getD 0#64)]) ++ [q.1]).length = k + 1 := by simp
      have : ∀ i, getWVal (ws.map .w64) ((List.range k).map (fun i => [WVal.w64 ((at' cfg i).getD 0#64)]) ++ [q.1] ++ [p.1]) (.out (k + 1) i) = p.1[i]? := fun i => by
        have := getWVal_new (ws.map .w64) ((List.range k).map (fun i => [WVal.w64 ((at' cfg i).getD 0#64)]) ++ [q.1]) p.1 i
        rwa [hl2] at this
      simp only [this]
      rw [range_get _ _ (by rw [hv]; simp [hvl, hr])]
      rfl

omit h in
theorem branch_eval (m f : Nat) (hf : f < k) (t e : WRegion) (ht : t.outputs.length = m) (he : e.outputs.length = m)
    (st : WExecState) (act : Bool) : (branch k m f t e).eval (ws.map .w64) st act =
      if ws.getD f 0#64 != 0#64 then t.eval (ws.map .w64) st act else e.eval (ws.map .w64) st act := by
  have hw : ws[f]? = some (ws.getD f 0#64) := by simp [hk ▸ hf, List.getD_eq_getElem?_getD]
  have g1 : (inps k).mapM (getWVal (ws.map .w64) []) = some (ws.map .w64) := by
    rw [inps, mapM_map']
    exact range_get _ _ (by simp [hk])
  rw [branch, eval_mk, ite_eq_left (by simp [sorts, hk]), nodes_one]
  have g0 : getWVal (ws.map .w64) [] (.inp f) = some (.w64 (ws.getD f 0#64)) := by
    simp only [getWVal, List.getElem?_map, hw, Option.map_some]
  simp only [evalWNode, g0, g1, WVal.asWord64]
  have key : ∀ r : WRegion, r.outputs.length = m → (((r.eval (ws.map .w64) st act).map fun r => ([] ++ [r.1], r.2)).bind fun r =>
      (((List.range m).map (WPort.out 0)).mapM (getWVal (ws.map .w64) r.1)).map (·, r.2)) = r.eval (ws.map .w64) st act := fun r hr => by
    cases h1 : r.eval (ws.map .w64) st act with
    | none => rfl
    | some q =>
      obtain ⟨us, hu, hul⟩ := region_words r ws st act q.1 q.2 h1
      simp only [Option.map_some, Option.bind_some, List.nil_append]
      rw [mapM_map']
      have : ∀ i, getWVal (ws.map .w64) [q.1] (.out 0 i) = q.1[i]? := fun i => getWVal_new (ws.map .w64) [] q.1 i
      simp only [this]
      rw [range_get _ _ (by rw [hu]; simp [hul, hr])]
      rfl
  by_cases hb : (ws.getD f 0#64 != 0#64) = true
  · simp only [hb, ite_true]; exact key t ht
  · simp only [hb, Bool.false_eq_true, ite_false]; exact key e he
end

/-! ## Rounds that change nothing -/

/-- A carried word as it was, or a constant. -/
inductive Sym where
  | old (i : Nat)
  | const (c : Word64)
  deriving DecidableEq

def Sym.val (ws : List Word64) : Sym → Word64
  | .old i => ws.getD i 0#64
  | .const c => c

def symPort (ss : List Sym) (vals : List (List Sym)) : WPort → Option Sym
  | .inp i => ss[i]?
  | .out n k => (vals[n]?).bind (·[k]?)

mutual
/-- The outputs of a region of constants and calls on `ss`: `none` for any other node or a port out of range. -/
def symR : WRegion → List Sym → Option (List Sym)
  | .mk tys ns outs, ss => if ss.length = tys.length then (symNs ns ss []).bind fun vals => outs.mapM (symPort ss vals) else none

def symNs : List WNode → List Sym → List (List Sym) → Option (List (List Sym))
  | [], _, vals => some vals
  | n :: ns, ss, vals => (symN n ss vals).bind fun o => symNs ns ss (vals ++ [o])

def symN : WNode → List Sym → List (List Sym) → Option (List Sym)
  | .const64 c, _, _ => some [.const c]
  | .theta 1 args body, ss, vals => (args.mapM (symPort ss vals)).bind (symR body)
  | _, _, _ => none
end

def vals' (ws : List Word64) (l : List Sym) : List WVal := l.map fun s => .w64 (s.val ws)

theorem symPort_eval (ws : List Word64) {ss : List Sym} {vals : List (List Sym)} {p : WPort} {s : Sym} (h : symPort ss vals p = some s) :
    getWVal (vals' ws ss) (vals.map (vals' ws)) p = some (.w64 (s.val ws)) := by
  cases p with
  | inp i => rw [symPort] at h; simp [getWVal, vals', h]
  | out n k =>
    rw [symPort, Option.bind_eq_some_iff] at h
    obtain ⟨row, h1, h2⟩ := h
    simp [getWVal, h1, vals', h2]

theorem symPorts_eval (ws : List Word64) {ss : List Sym} {vals : List (List Sym)} : ∀ (ps : List WPort) (o : List Sym),
    ps.mapM (symPort ss vals) = some o → ps.mapM (getWVal (vals' ws ss) (vals.map (vals' ws))) = some (vals' ws o)
  | [], o, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | p :: ps, o, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨s, h1, o', h2, rfl⟩ := h
    rw [List.mapM_cons, symPort_eval ws h1, symPorts_eval ws ps o' h2]; rfl

mutual
theorem symR_eval (ws : List Word64) (st : WExecState) (act : Bool) : ∀ (r : WRegion) (ss o : List Sym), symR r ss = some o →
    r.eval (vals' ws ss) st act = some (vals' ws o, st)
  | .mk tys ns outs, ss, o, h => by
    rw [symR] at h
    split at h
    · rename_i hl
      obtain ⟨vals, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      have e := symNs_eval ws st act ns ss [] vals h1
      rw [List.map_nil] at e
      rw [eval_mk, ite_eq_left (by simpa [vals'] using hl), e, Option.bind_some, symPorts_eval ws outs o h2]
      rfl
    · cases h

theorem symNs_eval (ws : List Word64) (st : WExecState) (act : Bool) : ∀ (ns : List WNode) (ss : List Sym) (vals out : List (List Sym)),
    symNs ns ss vals = some out → evalWNodes ns (vals' ws ss) (vals.map (vals' ws)) st act = some (out.map (vals' ws), st)
  | [], ss, vals, out, h => by
    rw [symNs] at h
    cases h; rfl
  | n :: ns, ss, vals, out, h => by
    rw [symNs] at h
    obtain ⟨o, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    have := symNs_eval ws st act ns ss _ out h2
    rw [List.map_append] at this
    simp only [evalWNodes, symN_eval ws st act n ss vals o h1]
    exact this

theorem symN_eval (ws : List Word64) (st : WExecState) (act : Bool) : ∀ (n : WNode) (ss : List Sym) (vals : List (List Sym)) (o : List Sym),
    symN n ss vals = some o → evalWNode n (vals' ws ss) (vals.map (vals' ws)) st act = some (vals' ws o, st)
  | .const64 c, ss, vals, o, h => by
    rw [symN] at h
    cases h; rfl
  | .theta 1 args body, ss, vals, o, h => by
    rw [symN] at h
    obtain ⟨as, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    simp only [evalWNode, symPorts_eval ws args as h1, iterate_one]
    exact symR_eval ws st act body as o h2
  | .theta 0 .., _, _, _, h => by simp [symN] at h
  | .theta (n + 2) .., _, _, _, h => by simp [symN] at h
  | .binOp .., _, _, _, h | .cmpOp .., _, _, _, h | .shiftConst .., _, _, _, h | .assertNz .., _, _, _, h
  | .gamma .., _, _, _, h | .angelicWitness .., _, _, _, h | .ramLoad .., _, _, _, h | .ramStore .., _, _, _, h
  | .shoutRead .., _, _, _, h | .coprocCall .., _, _, _, h => by simp [symN] at h
end

/-- A configuration as symbols. -/
def symsOf (k : Nat) (cfg : List Abs) : List Sym :=
  (List.range k).map fun i => match at' cfg i with | some c => .const c | none => .old i

/-- From this configuration the round `a` returns the words it was given and does nothing else. -/
def settled (k : Nat) (cfg : List Abs) (a : WRegion) : Bool := symR a (symsOf k cfg) = some (symsOf k cfg)

theorem symsOf_vals {cfg : List Abs} {ws : List Word64} (h : Fits cfg ws) (hk : ws.length = k) :
    vals' ws (symsOf k cfg) = ws.map .w64 := by
  apply List.ext_getElem (by simp [vals', symsOf, hk])
  intro i h1 h2
  simp only [List.length_map] at h2
  simp only [vals', symsOf, List.getElem_map, List.getElem_range]
  cases hc : at' cfg i with
  | none => simp [Sym.val, List.getD_eq_getElem?_getD, h2]
  | some c =>
    rcases h i c hc with h1 | h1
    · rw [List.getElem?_eq_getElem h2] at h1
      simp [Sym.val, Option.some.inj h1]
    · omega

theorem settled_eval {cfg : List Abs} {ws : List Word64} (h : Fits cfg ws) (hk : ws.length = k) {a : WRegion}
    (hs : settled k cfg a = true) (st : WExecState) (act : Bool) : a.eval (ws.map .w64) st act = some (ws.map .w64, st) := by
  have := symR_eval ws st act a _ _ (of_decide_eq_true hs)
  rwa [symsOf_vals h hk] at this

/-! ## Driving -/

/-- A configuration as a tree: which words are known, and the lengths in bits of those. -/
def tree : List Abs → TreeTerm
  | [] => .leaf 0
  | a :: as => .bin 1 (.leaf (match a with | none => 2 | some c => if c = 0#64 then 3 else 4 + c.toNat.log2)) (tree as)

theorem tree_tags : ∀ cfg : List Abs, TagsBelow 68 (tree cfg)
  | [] => by simp [tree, TagsBelow]
  | a :: as => by
    refine ⟨by decide, ?_, tree_tags as⟩
    simp only [TagsBelow]
    split
    · decide
    · rename_i c
      split
      · decide
      · rename_i hc
        have : c.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
        have := (Nat.log2_lt this).mpr c.isLt
        omega

/-- A loop on `k` carried words: while word `flag` is not 0 a round is `go`, and otherwise `stop`. -/
structure Loop where
  k : Nat
  flag : Nat
  body : WRegion
  go : WRegion
  stop : WRegion
  /-- The carried words that are returned. -/
  keep : List Nat
  /-- With this many rounds left or fewer, driving does not look at its history. -/
  limit : Nat

namespace Loop

variable (L : Loop)

/-- An earlier configuration embeds in this one. -/
def seen (cfg : List Abs) (hist : List TreeTerm) : Bool := hist.any fun t => homeoEmbed t (tree cfg)

/-- The round `a` from `cfg` and then `rest`, or a return when `a` changes nothing. -/
def step (cfg : List Abs) (a rest : WRegion) : WRegion :=
  if settled L.k cfg a then ret L.k L.keep cfg else andThen L.k L.keep.length cfg a rest

/-- `n` rounds from the configuration `cfg`, reached through `hist`. -/
def drive : Nat → List Abs → List TreeTerm → WRegion
  | 0, cfg, _ => ret L.k L.keep cfg
  | n + 1, cfg, hist =>
    if L.limit ≤ n ∧ seen cfg hist = true then rounds L.k L.keep cfg (n + 1) L.body else
    match at' cfg L.flag with
    | some c =>
      let a := if c != 0#64 then L.go else L.stop
      L.step cfg a (drive n (absR a cfg) (tree cfg :: hist))
    | none =>
      let cfg0 := cfg.set L.flag (some 0#64)
      branch L.k L.keep.length L.flag
        (L.step cfg L.go (drive n (absR L.go cfg) (tree cfg :: hist)))
        (L.step cfg0 L.stop (drive n (absR L.stop cfg0) (tree cfg :: hist)))

/-- What driving asks of a loop. -/
structure WF : Prop where
  flag : L.flag < L.k
  keep : ∀ i ∈ L.keep, i < L.k
  go : L.go.outputs.length = L.k
  stop : L.stop.outputs.length = L.k
  body : ∀ (ws : List Word64) st act, ws.length = L.k → L.body.eval (ws.map .w64) st act =
    if ws.getD L.flag 0#64 != 0#64 then L.go.eval (ws.map .w64) st act else L.stop.eval (ws.map .w64) st act

/-- `n` rounds, and the words that are kept. -/
def run (n : Nat) (ws : List Word64) (st : WExecState) (act : Bool) : Option (List WVal × WExecState) :=
  (iterateW (fun xs s => L.body.eval xs s act) n (ws.map .w64) st).bind fun r => (project L.keep r.1).map (·, r.2)

variable {L}

theorem ret_outputs (cfg : List Abs) : (ret L.k L.keep cfg).outputs.length = L.keep.length := by simp [ret, WRegion.outputs]

theorem step_outputs (cfg : List Abs) (a rest : WRegion) : (L.step cfg a rest).outputs.length = L.keep.length := by
  unfold step
  split
  · exact ret_outputs cfg
  · simp [andThen, WRegion.outputs]

theorem drive_outputs : ∀ (n : Nat) (cfg : List Abs) (hist : List TreeTerm), (L.drive n cfg hist).outputs.length = L.keep.length
  | 0, cfg, _ => by rw [drive]; exact ret_outputs cfg
  | n + 1, cfg, hist => by
    rw [drive]
    split
    · simp [rounds, WRegion.outputs]
    · split
      · exact step_outputs _ _ _
      · simp [branch, WRegion.outputs]

/-- One more round `a`, when that is what the body does. -/
theorem step_eval (wf : L.WF) {n : Nat} {cfg : List Abs} {ws : List Word64} (h : Fits cfg ws) (hk : ws.length = L.k) {a : WRegion}
    (ha : a.outputs.length = L.k) (st : WExecState) (act : Bool)
    (hb : ∀ st, L.body.eval (ws.map .w64) st act = a.eval (ws.map .w64) st act) {hist : List TreeTerm}
    (ih : ∀ (cfg : List Abs) (ws : List Word64) (st : WExecState), Fits cfg ws → ws.length = L.k →
      (L.drive n cfg hist).eval (ws.map .w64) st act = L.run n ws st act) :
    (L.step cfg a (L.drive n (absR a cfg) hist)).eval (ws.map .w64) st act = L.run (n + 1) ws st act := by
  unfold step
  split
  · rename_i hs
    have fix : ∀ m st, iterateW (fun xs s => L.body.eval xs s act) m (ws.map .w64) st = some (ws.map .w64, st) := by
      intro m
      induction m with
      | zero => intro st; rfl
      | succ m im => intro st; rw [iterate_succ, hb, settled_eval h hk hs]; exact im st
    rw [ret_eval h hk wf.keep, run, fix]; rfl
  · rw [andThen_eval h hk _ _ _ ha (drive_outputs n _ hist), run, iterate_succ, hb]
    cases h1 : a.eval (ws.map .w64) st act with
    | none => rfl
    | some q =>
      obtain ⟨us, hu, hul⟩ := region_words a ws st act q.1 q.2 h1
      have hs := absR_sound a cfg (ws.map .w64) st act q.1 q.2 (sound_fits h) h1
      simp only [Option.bind_some]
      rw [hu] at hs ⊢
      exact ih _ us q.2 (fits_sound hs) (hul.trans ha)

/-- **Driving changes nothing**: from words of which `cfg` holds, the result is `n` rounds of the loop. -/
theorem drive_eval (wf : L.WF) (act : Bool) : ∀ (n : Nat) (hist : List TreeTerm) (cfg : List Abs) (ws : List Word64) (st : WExecState),
    Fits cfg ws → ws.length = L.k → (L.drive n cfg hist).eval (ws.map .w64) st act = L.run n ws st act
  | 0, hist, cfg, ws, st, h, hk => by
    rw [drive, ret_eval h hk wf.keep]; rfl
  | n + 1, hist, cfg, ws, st, h, hk => by
    have hw : ws[L.flag]? = some (ws.getD L.flag 0#64) := by
      have := wf.flag
      simp [hk ▸ this, List.getD_eq_getElem?_getD]
    rw [drive]
    split
    · exact rounds_eval h hk _ _ st act
    · split
      · rename_i c hc
        have he : ws.getD L.flag 0#64 = c := by
          rcases h _ c hc with h1 | h1
          · rw [hw] at h1; exact Option.some.inj h1
          · have := wf.flag; omega
        refine step_eval wf h hk ?_ st act (fun st => ?_) (fun cfg ws st h hk => drive_eval wf act n _ cfg ws st h hk)
        · split
          · exact wf.go
          · exact wf.stop
        · rw [wf.body ws st act hk, he]
          split <;> rfl
      · rename_i hc
        rw [branch_eval hk _ _ wf.flag _ _ (step_outputs _ _ _) (step_outputs _ _ _)]
        split
        · rename_i hb
          exact step_eval wf h hk wf.go st act (fun st => by rw [wf.body ws st act hk, ite_eq_left hb])
            (fun cfg ws st h hk => drive_eval wf act n _ cfg ws st h hk)
        · rename_i hb
          have hz : ws.getD L.flag 0#64 = 0#64 := by simpa using hb
          refine step_eval wf (fun i c hi => ?_) hk wf.stop st act (fun st => by rw [wf.body ws st act hk, ite_eq_right hb])
            (fun cfg ws st h hk => drive_eval wf act n _ cfg ws st h hk)
          by_cases hf : i = L.flag
          · subst hf
            unfold at' at hi
            rw [List.getElem?_set] at hi
            simp only [ite_true] at hi
            split at hi
            · simp only [Option.join_some, Option.some.injEq] at hi
              exact .inl (by rw [hw, hz, hi])
            · cases hi
          · refine h i c ?_
            unfold at' at hi ⊢
            rwa [List.getElem?_set_ne (Ne.symm hf)] at hi

end Loop

/-! ## The size of what comes out -/

mutual
/-- Nodes, those of nested regions included. -/
def sizeR : WRegion → Nat
  | .mk _ ns _ => sizeNs ns
def sizeNs : List WNode → Nat
  | [] => 0
  | n :: ns => sizeN n + sizeNs ns
def sizeN : WNode → Nat
  | .gamma _ _ t e => 1 + sizeR t + sizeR e
  | .theta _ _ b => 1 + sizeR b
  | _ => 1
end

theorem sizeNs_append : ∀ a b : List WNode, sizeNs (a ++ b) = sizeNs a + sizeNs b
  | [], b => by simp [sizeNs]
  | n :: a, b => by simp [sizeNs, sizeNs_append a b, Nat.add_assoc]

theorem sizeNs_pins (cfg : List Abs) : ∀ l : List Nat, sizeNs (l.map fun i => .const64 ((at' cfg i).getD 0#64)) = l.length
  | [] => rfl
  | _ :: l => by simp [sizeNs, sizeN, sizeNs_pins cfg l, Nat.add_comm]

theorem ret_size (k : Nat) (keep : List Nat) (cfg : List Abs) : sizeR (ret k keep cfg) = k := by
  simp [ret, sizeR, pins, sizeNs_pins]

theorem andThen_size (k m : Nat) (cfg : List Abs) (a r : WRegion) : sizeR (andThen k m cfg a r) = k + 2 + sizeR a + sizeR r := by
  simp only [andThen, sizeR, sizeNs_append, pins, sizeNs_pins, List.length_range, sizeNs, sizeN]; omega

theorem rounds_size (k : Nat) (keep : List Nat) (cfg : List Abs) (n : Nat) (b : WRegion) : sizeR (rounds k keep cfg n b) = k + 1 + sizeR b := by
  simp only [rounds, sizeR, sizeNs_append, pins, sizeNs_pins, List.length_range, sizeNs, sizeN]; omega

theorem branch_size (k m f : Nat) (t e : WRegion) : sizeR (branch k m f t e) = 1 + sizeR t + sizeR e := by
  simp [branch, sizeR, sizeNs, sizeN]

/-- A bound for the first values of a function. -/
theorem bounded_below (f : Nat → Nat) : ∀ m, ∃ N, ∀ n, n ≤ m → f n ≤ N
  | 0 => ⟨f 0, fun n h => by rw [Nat.le_zero.mp h]; exact Nat.le_refl _⟩
  | m + 1 => by
    obtain ⟨N, h⟩ := bounded_below f m
    refine ⟨max N (f (m + 1)), fun n hn => ?_⟩
    rcases Nat.lt_or_eq_of_le hn with h1 | rfl
    · exact Nat.le_trans (h n (by omega)) (Nat.le_max_left _ _)
    · exact Nat.le_max_right _ _

theorem Loop.step_size (L : Loop) (cfg : List Abs) (a r : WRegion) : sizeR (L.step cfg a r) ≤ L.k + 2 + sizeR a + sizeR r := by
  unfold Loop.step
  split
  · rw [ret_size]; omega
  · rw [andThen_size]; exact Nat.le_refl _

/-- **The code does not grow with the loop's bound**: one number is above the size of `drive n cfg hist` for every
number `n` of rounds. -/
theorem Loop.drive_size_bounded (L : Loop) (cfg : List Abs) (hist : List TreeTerm) :
    ∃ N, ∀ n, sizeR (L.drive n cfg hist) ≤ N := by
  have wf : WellFounded (BadExt (TagsBelow 68) fun a b => homeoEmbed a b = true) := badExt_wf (homeoEmbed_wqo 68)
  induction hist using wf.induction generalizing cfg with
  | _ hist ih =>
  cases hs : seen cfg hist with
  | true =>
    obtain ⟨N, hN⟩ := bounded_below (fun n => sizeR (L.drive n cfg hist)) L.limit
    refine ⟨max N (L.k + 1 + sizeR L.body), fun n => ?_⟩
    rcases Nat.lt_or_ge L.limit n with h | h
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [drive, ite_eq_left ⟨by omega, hs⟩, rounds_size]
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (hN n h) (Nat.le_max_left _ _)
  | false =>
    have next : BadExt (TagsBelow 68) (fun a b => homeoEmbed a b = true) (tree cfg :: hist) hist :=
      ⟨tree cfg, rfl, tree_tags cfg, fun a ha hr => by
        have : seen cfg hist = true := List.any_eq_true.mpr ⟨a, ha, hr⟩
        rw [hs] at this; cases this⟩
    obtain ⟨N1, h1⟩ := ih _ next (absR L.go cfg)
    obtain ⟨N2, h2⟩ := ih _ next (absR L.stop cfg)
    obtain ⟨N3, h3⟩ := ih _ next (absR L.stop (cfg.set L.flag (some 0#64)))
    refine ⟨2 * L.k + 5 + sizeR L.go + sizeR L.stop + N1 + N2 + N3, fun n => ?_⟩
    cases n with
    | zero => rw [drive, ret_size]; omega
    | succ n =>
      rw [drive, ite_eq_right (by simp [hs])]
      split
      · refine Nat.le_trans (L.step_size _ _ _) ?_
        split
        · have := h1 n; omega
        · have := h2 n; omega
      · rw [branch_size]
        have a1 := L.step_size cfg L.go (L.drive n (absR L.go cfg) (tree cfg :: hist))
        have a2 := L.step_size (cfg.set L.flag (some 0#64)) L.stop
          (L.drive n (absR L.stop (cfg.set L.flag (some 0#64))) (tree cfg :: hist))
        have := h1 n
        have := h3 n
        omega

/-! ## The pass -/

/-- A loop whose first node branches on a carried word. The selected arm replaces just that
node, leaving its output ports and the evaluation of the suffix (including effects) intact. -/
def Loop.of? (k : Nat) (keep : List Nat) (limit : Nat) : WRegion → Option Loop
  | .mk tys (.gamma (.inp f) args t e :: tail) outs =>
    if tys.length = k ∧ f < k ∧ outs.length = k ∧ (∀ i ∈ keep, i < k) then
      some { k, flag := f, body := .mk tys (.gamma (.inp f) args t e :: tail) outs,
             go := .mk tys (.theta 1 args t :: tail) outs,
             stop := .mk tys (.theta 1 args e :: tail) outs, keep, limit }
    else none
  | _ => none

theorem Loop.of?_spec {k : Nat} {keep : List Nat} {limit : Nat} {r : WRegion} {L : Loop} (h : Loop.of? k keep limit r = some L) :
    L.WF ∧ L.k = k ∧ L.keep = keep ∧ L.body = r := by
  unfold Loop.of? at h
  split at h
  · rename_i tys f args t e tail outs
    split at h
    · rename_i hc
      cases h
      refine ⟨⟨hc.2.1, hc.2.2.2, hc.2.2.1, hc.2.2.1, fun ws st act hl => ?_⟩, rfl, rfl, rfl⟩
      have hf : f < ws.length := by rw [hl]; exact hc.2.1
      have hw : ws[f]? = some (ws.getD f 0#64) := by simp [hf, List.getD_eq_getElem?_getD]
      have g0 : getWVal (ws.map .w64) [] (.inp f) = some (.w64 (ws.getD f 0#64)) := by
        simp only [getWVal, List.getElem?_map, hw, Option.map_some]
      by_cases hb : (ws.getD f 0#64 != 0#64) = true
      · rw [ite_eq_left hb]
        simp only [eval_mk, evalWNodes, evalWNode, g0, iterate_one]
        cases args.mapM (getWVal (ws.map .w64) []) with
        | none => rfl
        | some a => simp only [WVal.asWord64, hb, ite_true]
      · rw [ite_eq_right hb]
        simp only [eval_mk, evalWNodes, evalWNode, g0, iterate_one]
        cases args.mapM (getWVal (ws.map .w64) []) with
        | none => rfl
        | some a => simp only [WVal.asWord64, hb, Bool.false_eq_true, ite_false]
    · cases h
  · cases h

/-- The results of node `j` that the ports read. -/
def readsOf (j : Nat) (outs : List WPort) : List Nat :=
  (outs.filterMap fun | .out n l => if n = j then some l else none | .inp _ => none).eraseDups

/-- A port after node `j` returns only the results `keep`. -/
def rekey (j : Nat) (keep : List Nat) : WPort → WPort
  | .out n l => if n = j then .out j (keep.idxOf l) else .out n l
  | .inp i => .inp i

/-- Drive the loop at the end of a region. Any other region is returned as it is. -/
def supercompile (limit : Nat) : WRegion → WRegion
  | .mk tys ns outs =>
    match ns.getLast? with
    | some (.theta n args body) =>
      let pre := ns.dropLast
      let keep := readsOf pre.length outs
      match Loop.of? args.length keep limit body with
      | some L =>
        let known := args.map (absPort [] (absNs pre [] []))
        .mk tys (pre ++ [.theta 1 args (L.drive n known [])]) (outs.map (rekey pre.length keep))
      | none => .mk tys ns outs
    | _ => .mk tys ns outs

theorem nodes_length : ∀ (ns : List WNode) (ins : List WVal) (vals : List (List WVal)) (st : WExecState) (act : Bool)
    (r : List (List WVal) × WExecState), evalWNodes ns ins vals st act = some r → r.1.length = vals.length + ns.length
  | [], ins, vals, st, act, r, h => by
    simp only [evalWNodes, Option.some.injEq] at h
    subst h; rfl
  | n :: ns, ins, vals, st, act, r, h => by
    simp only [evalWNodes] at h
    split at h
    · cases h
    · have := nodes_length ns ins _ _ act r h
      simp at this ⊢
      omega

theorem mem_readsOf {j l : Nat} {outs : List WPort} (h : .out j l ∈ outs) : l ∈ readsOf j outs := by
  unfold readsOf
  rw [List.mem_eraseDups, List.mem_filterMap]
  exact ⟨_, h, by simp⟩

theorem mapM_congr' {α β : Type} {g h : α → Option β} : ∀ (l : List α), (∀ a ∈ l, g a = h a) → l.mapM g = l.mapM h
  | [], _ => rfl
  | a :: l, H => by
    rw [List.mapM_cons, List.mapM_cons, H a List.mem_cons_self, mapM_congr' l fun b hb => H b (List.mem_cons_of_mem _ hb)]

/-- On word inputs, from any state and whether or not the region is active, the driven region stops exactly when the
region does and otherwise gives the same outputs, memory and traces. -/
theorem supercompile_eval (limit : Nat) (r : WRegion) (ws : List Word64) (st : WExecState) (act : Bool) :
    (supercompile limit r).eval (ws.map .w64) st act = r.eval (ws.map .w64) st act := by
  obtain ⟨tys, ns, outs⟩ := r
  rw [supercompile]
  split
  · rename_i n args body hlast
    dsimp only
    split
    · rename_i L hL
      obtain ⟨wf, hk, hkeep, hbody⟩ := Loop.of?_spec hL
      have hns : ns = ns.dropLast ++ [.theta n args body] := by
        have hne : ns ≠ [] := by rintro rfl; simp at hlast
        rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast
        rw [← hlast]; exact (List.dropLast_concat_getLast hne).symm
      generalize ns.dropLast = pre at *
      subst hns
      rw [eval_mk, eval_mk]
      split
      · rw [evalWNodes_append, evalWNodes_append]
        cases h1 : evalWNodes pre (ws.map .w64) [] st act with
        | none => rfl
        | some p =>
          obtain ⟨vals, st1⟩ := p
          have hlen : vals.length = pre.length := by simpa using nodes_length pre _ _ _ _ _ h1
          have hsound := absNs_sound pre [] [] (ws.map .w64) [] st act vals st1 (soundE_nil (sound_nil _)) h1
          simp only [Option.bind_some, nodes_one, evalWNode]
          cases h2 : args.mapM (getWVal (ws.map .w64) vals) with
          | none => rfl
          | some a =>
            obtain ⟨us, rfl, hul⟩ := words_mapM (nodes_words pre _ [] (words_nil ws) st act vals st1 h1) args a h2
            have hfit := fits_sound (sound_ports hsound args _ h2)
            simp only [iterate_one]
            rw [Loop.drive_eval wf act n [] _ us st1 hfit (hul.trans hk.symm), Loop.run, hbody, hkeep]
            cases h3 : iterateW (fun xs s => body.eval xs s act) n (us.map .w64) st1 with
            | none => rfl
            | some q =>
              obtain ⟨o, st2⟩ := q
              obtain ⟨vs, rfl, hvl⟩ := words_iterate (fun ws st o st' h => region_words body ws st act o st' h) n us st1 o st2 h3
              have hbl : body.outputs.length = args.length := by
                unfold Loop.of? at hL
                split at hL
                · split at hL
                  · rename_i hc; exact hc.2.2.1
                  · cases hL
                · cases hL
              have hvk : vs.length = args.length := by
                rw [hvl]; split
                · exact hul
                · exact hbl
              have hkl : ∀ i ∈ readsOf pre.length outs, i < args.length := fun i hi => by
                have := wf.keep i (hkeep ▸ hi); rwa [hk] at this
              have hproj : project (readsOf pre.length outs) (vs.map .w64) =
                  some ((readsOf pre.length outs).map fun i => .w64 (vs.getD i 0#64)) :=
                mapM_some _ fun i hi => by
                  have : i < vs.length := hvk ▸ hkl i hi
                  simp [List.getD_eq_getElem?_getD, this]
              simp only [Option.bind_some, hproj, Option.map_some]
              congr 1
              rw [mapM_map']
              refine mapM_congr' outs fun p hp => ?_
              cases p with
              | inp i => rfl
              | out j l =>
                rw [rekey]
                split
                · rename_i hj
                  subst hj
                  have hm := mem_readsOf hp
                  rw [← hlen] at hm ⊢
                  rw [getWVal_new, getWVal_new]
                  have hi := List.idxOf_lt_length_of_mem hm
                  have : l < vs.length := by rw [hvk]; exact hkl l (by rwa [hlen] at hm)
                  rw [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem_idxOf hi]
                  simp [List.getD_eq_getElem?_getD, this]
                · rename_i hj
                  rw [getWVal_other _ _ _ _ (by rw [hlen]; exact hj), getWVal_other _ _ _ _ (by rw [hlen]; exact hj)]
      · rfl
    · rfl
  · rfl

theorem supercompile_inputs (limit : Nat) (r : WRegion) : (supercompile limit r).inputs = r.inputs := by
  obtain ⟨tys, ns, outs⟩ := r
  rw [supercompile]
  split
  · dsimp only
    split <;> rfl
  · rfl

/-! ## A loop with code after it -/

/-- A node's value is a function of the ports it reads. -/
theorem evalWNode_congr (ins : List WVal) (st : WExecState) (act : Bool) : ∀ (nd : WNode) (vals vals' : List (List WVal)),
    (∀ p ∈ Opt.reads nd, getWVal ins vals p = getWVal ins vals' p) → evalWNode nd ins vals st act = evalWNode nd ins vals' st act := by
  intro nd vals vals' hr
  have list : ∀ ps : List WPort, (∀ p ∈ ps, p ∈ Opt.reads nd) → ps.mapM (getWVal ins vals) = ps.mapM (getWVal ins vals') :=
    fun ps hps => mapM_congr' ps fun p hp => hr p (hps p hp)
  cases nd with
  | const64 c => simp only [evalWNode]
  | binOp op a b =>
    have ha := hr a (by simp [Opt.reads])
    have hb := hr b (by simp [Opt.reads])
    simp only [evalWNode, ha, hb]
  | cmpOp op a b =>
    have ha := hr a (by simp [Opt.reads])
    have hb := hr b (by simp [Opt.reads])
    simp only [evalWNode, ha, hb]
  | shiftConst op a k =>
    have ha := hr a (by simp [Opt.reads])
    simp only [evalWNode, ha]
  | assertNz c =>
    have hc := hr c (by simp [Opt.reads])
    simp only [evalWNode, hc]
  | gamma p args t e =>
    have hp := hr p (by simp [Opt.reads])
    have hargs := list args fun q hq => by simp [Opt.reads, hq]
    simp only [evalWNode, hp, hargs]
  | theta n args body =>
    have hargs := list args fun q hq => by simp [Opt.reads, hq]
    simp only [evalWNode, hargs]
  | angelicWitness w g deps =>
    have hdeps := list deps fun q hq => by simp [Opt.reads, hq]
    simp only [evalWNode, hdeps]
  | ramLoad l a =>
    have hl := hr l (by simp [Opt.reads])
    have ha := hr a (by simp [Opt.reads])
    simp only [evalWNode, hl, ha]
  | ramStore l a v =>
    have hl := hr l (by simp [Opt.reads])
    have ha := hr a (by simp [Opt.reads])
    have hv := hr v (by simp [Opt.reads])
    simp only [evalWNode, hl, ha, hv]
  | shoutRead t l i =>
    have hl := hr l (by simp [Opt.reads])
    have hi := hr i (by simp [Opt.reads])
    simp only [evalWNode, hl, hi]
  | coprocCall k i o =>
    have ho := hr o (by simp [Opt.reads])
    simp only [evalWNode, ho]

/-- For each carried word the one returned in its place: itself where it is read, and elsewhere one that is read. -/
def keepAt (k : Nat) (rs : List Nat) : List Nat := (List.range k).map fun i => if i ∈ rs then i else rs.headD 0

theorem keepAt_get {α : Type} (g : Nat → α) (k : Nat) (rs : List Nat) {l : Nat} (hl : l ∈ rs) :
    ((keepAt k rs).map g)[l]? = if l < k then some (g l) else none := by
  unfold keepAt
  rw [List.getElem?_map, List.getElem?_map]
  split
  · rename_i h
    rw [List.getElem?_range h]
    simp [hl]
  · rename_i h
    rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt h)]
    rfl

/-- Node `j` with other results where nobody reads: the ports that are read say the same. -/
theorem getWVal_set {ins : List WVal} {vals : List (List WVal)} {j : Nat} {x x' : List WVal} {rs : List Nat}
    (hx : vals[j]? = some x) (hag : ∀ l ∈ rs, x'[l]? = x[l]?) {p : WPort} (hp : ∀ l, p = .out j l → l ∈ rs) :
    getWVal ins (vals.set j x') p = getWVal ins vals p := by
  cases p with
  | inp i => rfl
  | out n l =>
    simp only [getWVal]
    by_cases hn : n = j
    · subst hn
      have hlt : n < vals.length := by
        rcases Nat.lt_or_ge n vals.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hx; cases hx
      rw [List.getElem?_set_self hlt, hx]
      exact hag l (hp l rfl)
    · rw [List.getElem?_set_ne (Ne.symm hn)]

theorem set_last {α : Type} (vals : List α) (o o' : α) {j : Nat} (hj : j = vals.length) : (vals ++ [o]).set j o' = vals ++ [o'] := by
  subst hj
  rw [List.set_append_right _ _ (Nat.le_refl _)]
  simp

/-- Nodes that read of node `j` only the results `rs` run the same when its other results are replaced. -/
theorem nodes_set (ins : List WVal) (act : Bool) {j : Nat} {x x' : List WVal} {rs : List Nat} (hag : ∀ l ∈ rs, x'[l]? = x[l]?) :
    ∀ (post : List WNode) (vals : List (List WVal)) (st : WExecState), vals[j]? = some x →
      (∀ nd ∈ post, ∀ p ∈ Opt.reads nd, ∀ l, p = .out j l → l ∈ rs) →
      evalWNodes post ins (vals.set j x') st act = (evalWNodes post ins vals st act).map (fun r => (r.1.set j x', r.2)) ∧
        ∀ r, evalWNodes post ins vals st act = some r → r.1[j]? = some x
  | [], vals, st, hx, _ => by
    simp only [evalWNodes, Option.map_some, true_and]
    intro r h
    cases h
    exact hx
  | nd :: post, vals, st, hx, hr => by
    have hlt : j < vals.length := by
      rcases Nat.lt_or_ge j vals.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hx; cases hx
    have e : evalWNode nd ins (vals.set j x') st act = evalWNode nd ins vals st act :=
      evalWNode_congr ins st act nd _ _ fun p hp => getWVal_set hx hag (hr nd List.mem_cons_self p hp)
    simp only [evalWNodes, e]
    cases h : evalWNode nd ins vals st act with
    | none => simp
    | some q =>
      obtain ⟨o, st1⟩ := q
      have hx' : (vals ++ [o])[j]? = some x := by rw [List.getElem?_append_left hlt]; exact hx
      have ih := nodes_set ins act hag post (vals ++ [o]) st1 hx' fun n hn => hr n (List.mem_cons_of_mem _ hn)
      rw [List.set_append_left _ _ hlt] at ih
      exact ih

/-- Drive the loop at node `j`. It keeps as many results as it has carried words, so the nodes after it are as they
were: a carried word they read is where it was, and one nobody reads is a copy of one that is read, which costs no
row. Any other region is returned as it is. -/
def driveAt (limit j : Nat) : WRegion → WRegion
  | .mk tys ns outs =>
    match ns[j]? with
    | some (.theta n args body) =>
      match Loop.of? args.length (keepAt args.length (readsOf j ((ns.drop (j + 1)).flatMap Opt.reads ++ outs))) limit body with
      | some L =>
        let known := args.map (absPort [] (absNs (ns.take j) [] []))
        .mk tys (ns.take j ++ .theta 1 args (L.drive n known []) :: ns.drop (j + 1)) outs
      | none => .mk tys ns outs
    | _ => .mk tys ns outs

theorem driveAt_eval (limit j : Nat) (r : WRegion) (ws : List Word64) (st : WExecState) (act : Bool) :
    (driveAt limit j r).eval (ws.map .w64) st act = r.eval (ws.map .w64) st act := by
  obtain ⟨tys, ns, outs⟩ := r
  rw [driveAt]
  split
  · rename_i n args body hj
    dsimp only
    split
    · rename_i L hL
      obtain ⟨wf, hk, hkeep, hbody⟩ := Loop.of?_spec hL
      have hlt : j < ns.length := by
        rcases Nat.lt_or_ge j ns.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hj; cases hj
      have hns : ns = ns.take j ++ .theta n args body :: ns.drop (j + 1) := by
        have hget : ns[j] = .theta n args body := by
          rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hj; exact hj
        rw [← hget, List.getElem_cons_drop, List.take_append_drop]
      have hpl : (ns.take j).length = j := by rw [List.length_take]; omega
      generalize ns.take j = pre at *
      generalize ns.drop (j + 1) = post at *
      subst hpl
      subst hns
      have hrd : ∀ p ∈ post.flatMap Opt.reads ++ outs, ∀ l, p = .out pre.length l →
          l ∈ readsOf pre.length (post.flatMap Opt.reads ++ outs) := fun p hp l e => mem_readsOf (e ▸ hp)
      generalize readsOf pre.length (post.flatMap Opt.reads ++ outs) = rs at *
      rw [eval_mk, eval_mk]
      split
      · rw [evalWNodes_append, evalWNodes_append]
        cases h1 : evalWNodes pre (ws.map .w64) [] st act with
        | none => rfl
        | some p =>
          obtain ⟨vals, st1⟩ := p
          have hlen : vals.length = pre.length := by simpa using nodes_length pre _ _ _ _ _ h1
          have hsound := absNs_sound pre [] [] (ws.map .w64) [] st act vals st1 (soundE_nil (sound_nil _)) h1
          simp only [Option.bind_some, evalWNodes, evalWNode]
          cases h2 : args.mapM (getWVal (ws.map .w64) vals) with
          | none => rfl
          | some a =>
            obtain ⟨us, rfl, hul⟩ := words_mapM (nodes_words pre _ [] (words_nil ws) st act vals st1 h1) args a h2
            have hfit := fits_sound (sound_ports hsound args _ h2)
            simp only [iterate_one]
            rw [Loop.drive_eval wf act n [] _ us st1 hfit (hul.trans hk.symm), Loop.run, hbody, hkeep]
            cases h3 : iterateW (fun xs s => body.eval xs s act) n (us.map .w64) st1 with
            | none => rfl
            | some q =>
              obtain ⟨o, st2⟩ := q
              obtain ⟨vs, rfl, hvl⟩ := words_iterate (fun ws st o st' h => region_words body ws st act o st' h) n us st1 o st2 h3
              have hbl : body.outputs.length = args.length := by
                unfold Loop.of? at hL
                split at hL
                · split at hL
                  · rename_i hc; exact hc.2.2.1
                  · cases hL
                · cases hL
              have hvk : vs.length = args.length := by
                rw [hvl]; split
                · exact hul
                · exact hbl
              have hkl : ∀ i ∈ keepAt args.length rs, i < args.length := fun i hi => by
                have := wf.keep i (hkeep ▸ hi); rwa [hk] at this
              have hproj : project (keepAt args.length rs) (vs.map .w64) =
                  some ((keepAt args.length rs).map fun i => .w64 (vs.getD i 0#64)) :=
                mapM_some _ fun i hi => by
                  have : i < vs.length := hvk ▸ hkl i hi
                  simp [List.getD_eq_getElem?_getD, this]
              simp only [Option.bind_some, hproj, Option.map_some]
              have hag : ∀ l ∈ rs, ((keepAt args.length rs).map fun i => WVal.w64 (vs.getD i 0#64))[l]? =
                  (vs.map WVal.w64)[l]? := fun l hl => by
                rw [keepAt_get _ _ _ hl]
                split
                · rename_i h
                  have : l < vs.length := hvk ▸ h
                  simp [List.getD_eq_getElem?_getD, this]
                · rename_i h
                  rw [List.getElem?_eq_none (by simp; omega)]
              have hx : (vals ++ [vs.map WVal.w64])[pre.length]? = some (vs.map .w64) := by
                rw [← hlen]; simp
              obtain ⟨e1, e2⟩ := nodes_set (ws.map .w64) act hag post (vals ++ [vs.map .w64]) st2 hx
                fun nd hn p hp => hrd p (List.mem_append_left _ (List.mem_flatMap.mpr ⟨nd, hn, hp⟩))
              rw [set_last _ _ _ hlen.symm] at e1
              rw [e1]
              cases h4 : evalWNodes post (ws.map .w64) (vals ++ [vs.map .w64]) st2 act with
              | none => rfl
              | some r =>
                simp only [Option.map_some, Option.bind_some]
                rw [mapM_congr' outs fun p hp => getWVal_set (ins := ws.map .w64) (e2 r h4) hag (hrd p (List.mem_append_right _ hp))]
      · rfl
    · rfl
  · rfl

theorem driveAt_inputs (limit j : Nat) (r : WRegion) : (driveAt limit j r).inputs = r.inputs := by
  obtain ⟨tys, ns, outs⟩ := r
  rw [driveAt]
  split
  · dsimp only
    split <;> rfl
  · rfl

/-- Drive every loop of a region that is a node of it: the last one returning only what is read (`supercompile`), the
others as many words as they carry (`driveAt`). -/
def superAll (limit : Nat) (r : WRegion) : WRegion :=
  let js := r.nodes.dropLast.zipIdx.filterMap fun
    | (.theta .., j) => some j
    | _ => none
  supercompile limit (js.foldl (fun r j => driveAt limit j r) r)

theorem driveAll_eval (limit : Nat) (ws : List Word64) (st : WExecState) (act : Bool) : ∀ (js : List Nat) (r : WRegion),
    (js.foldl (fun r j => driveAt limit j r) r).eval (ws.map .w64) st act = r.eval (ws.map .w64) st act
  | [], _ => rfl
  | j :: js, r => by
    simp only [List.foldl_cons]
    rw [driveAll_eval limit ws st act js, driveAt_eval]

theorem driveAll_inputs (limit : Nat) : ∀ (js : List Nat) (r : WRegion),
    (js.foldl (fun r j => driveAt limit j r) r).inputs = r.inputs
  | [], _ => rfl
  | j :: js, r => by
    simp only [List.foldl_cons]
    rw [driveAll_inputs limit js, driveAt_inputs]

theorem superAll_eval (limit : Nat) (r : WRegion) (ws : List Word64) (st : WExecState) (act : Bool) :
    (superAll limit r).eval (ws.map .w64) st act = r.eval (ws.map .w64) st act := by
  rw [superAll, supercompile_eval, driveAll_eval]

theorem superAll_inputs (limit : Nat) (r : WRegion) : (superAll limit r).inputs = r.inputs := by
  rw [superAll, supercompile_inputs, driveAll_inputs]

/-! ## The circuit -/

open Dsig.Compiler.SlabCircuit

/-- The rows of a circuit by kind: products of words, of integers, and table reads. -/
def rowsOf (c : SlabCircuit) : Nat × Nat × Nat := (c.andRows.length, c.mulRows.length, c.shoutReads.length)

/-- The circuit of the region with its loops driven when it has no more rows of any kind, else that of the region. -/
def compileBest (limit : Nat) (T : List (List Word64)) (pubIn : List Nat) (r : WRegion) : Option SlabCircuit :=
  match Slab.compileOpt T pubIn r with
  | none => Slab.compileOpt T pubIn (superAll limit r)
  | some a =>
    match Slab.compileOpt T pubIn (superAll limit r) with
    | none => some a
    | some b =>
      if b.andRows.length ≤ a.andRows.length ∧ b.mulRows.length ≤ a.mulRows.length ∧ b.shoutReads.length ≤ a.shoutReads.length
      then some b else some a

theorem superAll_statement (limit : Nat) (T : List (List Word64)) (pubIn : List Nat) (r : WRegion) (ins pub : List Word64) :
    Slab.Statement T pubIn (superAll limit r) ins pub ↔ Slab.Statement T pubIn r ins pub := by
  unfold Slab.Statement
  rw [superAll_inputs, superAll_eval]

/-- Every run on a particular input has a satisfying witness whose first words are exactly
that input, and any such witness gives the run. This includes private input words. -/
def Implements (T : List (List Word64)) (pubIn : List Nat) (r : WRegion) (c : SlabCircuit) : Prop :=
  c.WF ∧ ∀ ins pub, Slab.Statement T pubIn r ins pub ↔
    ∃ w, (List.range r.inputs.length).map w = ins ∧ c.Sat pub w

theorem compileOpt_implements {T : List (List Word64)} {pubIn : List Nat} {r : WRegion} {c : SlabCircuit}
    (h : Slab.compileOpt T pubIn r = some c) : Implements T pubIn r c := by
  refine ⟨Slab.compileOpt_wf h, fun ins pub => ⟨Slab.compileOpt_complete h, ?_⟩⟩
  rintro ⟨w, rfl, hw⟩
  exact Slab.compileOpt_sound h hw

theorem compileBest_implements {limit : Nat} {T : List (List Word64)} {pubIn : List Nat} {r : WRegion} {c : SlabCircuit}
    (h : compileBest limit T pubIn r = some c) : Implements T pubIn r c := by
  have driven : ∀ {b}, Slab.compileOpt T pubIn (superAll limit r) = some b → Implements T pubIn r b := fun hb => by
    obtain ⟨wf, hs⟩ := compileOpt_implements hb
    refine ⟨wf, fun ins pub => ?_⟩
    simpa only [superAll_statement, superAll_inputs] using hs ins pub
  unfold compileBest at h
  split at h
  · exact driven h
  · rename_i a ha
    split at h
    · cases h; exact compileOpt_implements ha
    · rename_i b hb
      split at h
      · cases h; exact driven hb
      · cases h; exact compileOpt_implements ha

/-- The circuit has a witness on `pub` exactly when `r` runs on some inputs with the public words `pub`. -/
theorem compileBest_sat_iff {limit : Nat} {T : List (List Word64)} {pubIn : List Nat} {r : WRegion} {c : SlabCircuit}
    (h : compileBest limit T pubIn r = some c) (pub : List Word64) :
    (∃ w, c.Sat pub w) ↔ ∃ ins, Slab.Statement T pubIn r ins pub := by
  have hs := (compileBest_implements h).2
  refine ⟨fun ⟨w, hw⟩ => ⟨_, (hs _ pub).mpr ⟨w, rfl, hw⟩⟩, ?_⟩
  rintro ⟨ins, hr⟩
  obtain ⟨w, _, hw⟩ := (hs ins pub).mp hr
  exact ⟨w, hw⟩

theorem compileBest_wf {limit : Nat} {T : List (List Word64)} {pubIn : List Nat} {r : WRegion} {c : SlabCircuit}
    (h : compileBest limit T pubIn r = some c) : c.WF :=
  (compileBest_implements h).1

/-- It never has more rows of any kind than the circuit without driving. -/
theorem compileBest_rows_le {limit : Nat} {T : List (List Word64)} {pubIn : List Nat} {r : WRegion} {a c : SlabCircuit}
    (ha : Slab.compileOpt T pubIn r = some a) (h : compileBest limit T pubIn r = some c) :
    c.andRows.length ≤ a.andRows.length ∧ c.mulRows.length ≤ a.mulRows.length ∧ c.shoutReads.length ≤ a.shoutReads.length := by
  unfold compileBest at h
  rw [ha] at h
  simp only at h
  split at h
  · cases h; exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  · split at h
    · rename_i hc; cases h; exact hc
    · cases h; exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

#assert_std_axioms absR_sound Loop.drive_eval Loop.drive_size_bounded supercompile_eval driveAt_eval superAll_eval
  Loop.of?_spec compileOpt_implements compileBest_implements compileBest_sat_iff compileBest_wf compileBest_rows_le

end Dsig.Compiler.WRegion.Loop
