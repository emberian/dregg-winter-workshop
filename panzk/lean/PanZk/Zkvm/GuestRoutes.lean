import PanZk.Zkvm.SemVmRegionsEmit

/-! Replace pointer lookups at single-use chain heads with SemVM row-zero calls.
Run on a closed book entered at region 0 at most once, **before** relocation.
The linker must give each such entry its own region range. -/

namespace PanZk.Zkvm.GuestRoutes

open PanZk.Zkvm.SemVmRegionsEmit

set_option autoImplicit false

/-- Only track the exact expression `(arg0 + literal) <ᵤ arg1`.
No assumptions about either argument, the increment, or absence of overflow. -/
private inductive Value where
  | unknown
  | literal (word : BitVec 64)
  | increment (step : BitVec 64)
  | below (step : BitVec 64)

private def Value.word? : Value → Option (BitVec 64)
  | .literal w => some w
  | _ => none

private def Value.step? : Value → Option (BitVec 64)
  | .below k => some k
  | _ => none

private structure Site where
  owner : Nat
  opIndex : Nat
  target : Nat
  adj : Bool
  positional : Bool
  arg0 : Option (BitVec 64)
  arg1 : Option (BitVec 64)
  step : Option (BitVec 64)

/-- Resolve every edge, including guards that might be dead. A destination
must come directly from a literal. This keeps the compiled operand and word
layout identical. A computed destination might alias *any* other head, so
decline the entire pass in that case. Likewise leave books with static
reads alone, as introducing a second row-zero anchor can invalidate them. -/
private def sites? (book : SemBook) : Option (List Site) := do
  let srcs := book.srcs.toArray
  let mut sites := []
  for src in srcs, id in [:srcs.size] do
    guard (src.regionId == id)
    let mut values : Array Value := Array.replicate (2 + src.ncarry) .unknown
    for op in src.ops, i in [:src.ops.length] do
      let val := fun j => values[j]?.getD .unknown
      match op with
      | .call c dest a b cs adj =>
        let target := (← (val dest).word?).toNat
        let dst ← srcs[target]?
        guard (dst.ncarry == cs.length && (!adj || target == id))
        sites := ⟨id, i, target, adj, false, (val a).word?, (val b).word?, (val c).step?⟩ :: sites
      | .callRow0 _ target a b cs =>
        let dst ← srcs[target]?
        guard (dst.ncarry == cs.length)
        sites := ⟨id, i, target, false, true, (val a).word?, (val b).word?, none⟩ :: sites
      | .look .. | .peek .. => failure
      | _ => pure ()
      match op with
      | .const k => values := values.push (.literal k)
      | .add 0 j =>
        values := values.push (match val j with
          | .literal k => .increment k
          | _ => .unknown)
      | .ltu j 1 =>
        values := values.push (match val j with
          | .increment k => .below k
          | _ => .unknown)
      | _ =>
        for _ in [:op.outs] do values := values.push .unknown
  return sites.reverse

private def headsFor (sites : List Site) (id : Nat) : List Site :=
  (sites.filter (!·.adj)).filter (·.target == id)

/-- A first adjacent call is impossible if its guard is known false on
the initial arguments. Unknown arguments or unrecognized guards may fire. -/
private def canExtend (head loop : Site) : Bool :=
  match head.arg0, head.arg1, loop.step with
  | some i, some n, some k => decide ((i + k).toNat < n.toNat)
  | _, _, _ => true

private def mayLoop (sites : List Site) (id : Nat) (head : Site) : Bool :=
  sites.any fun s => s.adj && s.target == id && canExtend head s

/-- A unique incoming site can still fire many times. Walk back to entry,
excluding any owner where the first adjacent step could execute. -/
private def singleUse (sites : List Site) (id : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    match headsFor sites id with
    | [] => id == 0 && !sites.any (fun s => s.adj && s.target == id)
    | [head] => id != 0 && !mayLoop sites id head && singleUse sites head.owner fuel
    | _ => false

/-- The only non-adjacent edge into a non-entry region starts its first
chain if its owner runs at most once. A possible self-loop excludes
the target from being a single-use owner itself. -/
private def routes (book : SemBook) : List Site :=
  let sites := (sites? book).getD []
  let once := (List.range book.srcs.length).filter fun id => singleUse sites id book.srcs.length
  let heads := sites.filter (!·.adj)
  heads.filter fun s =>
    !s.positional && s.target != 0 && once.contains s.owner &&
    ((headsFor sites s.target).map (·.owner) == [s.owner])

/-- New row-zero links as (caller, target), in source order. -/
def bindings (book : SemBook) : List (Nat × Nat) :=
  (routes book).map fun s => (s.owner, s.target)

/-- Specialize calls of a closed single-entry book. See the module contract.
The replacement keeps the guard, arguments, carries, result id and call
order. `SemReg.opCall` implements both instructions with the same fuel,
return and status handling. -/
def specialize (book : SemBook) : SemBook :=
  let plan := routes book
  if plan.isEmpty then book else
  { book with srcs := book.srcs.map fun src =>
    let owned := plan.filter (·.owner == src.regionId)
    if owned.isEmpty then src else
    { src with ops := src.ops.mapIdx fun i op =>
      match op, owned.find? (·.opIndex == i) with
      | .call c _ a b cs false, some site => .callRow0 c site.target a b cs
      | _, _ => op } }

/-- Necessary trace conditions. Each non-adjacent site starts at most
one chain per invocation of its owner. If a chain extends, there must be
a first adjacent edge enabled on some head's arguments. Entry arguments
are unknown, so at entry any adjacent site suffices. -/
def CallBounds (book : SemBook) (runs starts : Nat → Nat) : Prop :=
  let sites := (sites? book).getD []
  ∀ id,
    starts id ≤ (if id = 0 then 1 else 0) + (((headsFor sites id).map (·.owner)).map runs).sum ∧
    (starts id < runs id →
      (id = 0 ∧ sites.any (fun s => s.adj && s.target == id) = true) ∨
      ∃ head ∈ headsFor sites id, mayLoop sites id head = true)

private theorem singleUse_sound {book : SemBook} {runs starts : Nat → Nat}
    (hb : CallBounds book runs starts) (id fuel : Nat)
    (h : singleUse ((sites? book).getD []) id fuel = true) :
    runs id ≤ 1 := by
  induction fuel generalizing id with
  | zero => simp [singleUse] at h
  | succ fuel ih =>
    obtain ⟨upper, first⟩ := hb id
    rw [singleUse] at h
    split at h
    · next he =>
        rw [he] at upper first
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
        obtain ⟨rfl, hn⟩ := h
        simp [hn] at upper first
        omega
    · next site he =>
        rw [he] at upper first
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at h
        obtain ⟨⟨hn, hl⟩, hu⟩ := h
        simp [hn, hl] at upper first
        have := ih site.owner hu
        omega
    · contradiction

/-- Under the call-count bound, each selected owner executes at most
once and each target starts at most one chain, however long it is. -/
theorem binding_bound {book : SemBook} {runs starts : Nat → Nat} (hb : CallBounds book runs starts)
    {owner target : Nat} (h : (owner, target) ∈ bindings book) :
    runs owner ≤ 1 ∧ starts target ≤ 1 := by
  obtain ⟨s, hs, eq⟩ := List.mem_map.mp h
  cases eq
  simp only [routes, List.mem_filter, Bool.and_eq_true, bne_iff_ne,
    List.contains_iff_mem, beq_iff_eq] at hs
  obtain ⟨_, ⟨⟨⟨_, hn⟩, _, hu⟩, hi⟩⟩ := hs
  have hr := singleUse_sound hb _ _ hu
  refine ⟨hr, Nat.le_trans (hb s.target).1 ?_⟩
  rw [hi]
  simpa [hn] using hr

/- Regression: 0 → 1 → 2, where 2 loops and calls 3. Region 3 has
a unique call site but its owner can execute that site repeatedly. -/
private def fixture (extra : List SOp) : SemBook :=
  let src := fun id ops =>
    ({ regionId := id, name := "test", cost := 1, ops,
       ret := 0, slotBase := 0 } : SemSrc)
  { name := "guest_routes", rootMode := .arenaHashPtr, hashKind := .turboShake12,
    srcs := [
      src 0 ([.const 1#64, .call 0 2 0 1 [] false] ++ extra),
      src 1 [.consRead 0 1, .const 2#64, .call 0 4 0 1 [] false],
      src 2 [.const 3#64, .call 0 2 0 1 [] false, .const 2#64, .call 0 4 1 0 [] true],
      src 3 []] }

#guard bindings (fixture []) == [(0, 1), (1, 2)]
#guard (specialize (fixture [])).srcs.map (·.ops) ==
  [[.const 1#64, .callRow0 0 1 0 1 []],
   [.consRead 0 1, .const 2#64, .callRow0 0 2 0 1 []],
   [.const 3#64, .call 0 2 0 1 [] false, .const 2#64, .call 0 4 1 0 [] true], []]
#guard bindings (specialize (fixture [])) == []
#guard bindings (fixture [.call 0 2 1 0 [] false]) == []
#guard bindings (fixture [.callRow0 0 1 1 0 []]) == []
#guard bindings (fixture [.call 0 0 1 0 [] false]) == []
#guard bindings (fixture [.call 0 2 1 0 [0] false]) == []
#guard bindings (fixture [.const 0#64, .call 0 4 1 0 [] false]) == []
#guard bindings (fixture [.const 9#64, .call 0 4 1 0 [] false]) == []
#guard bindings (fixture [.call 0 2 1 0 [] true]) == []
#guard bindings (fixture [.peek 0 2 (.row 0) 0]) == []

/- The claims loop passes a long carry to another chain. It can use a
row-zero link only when its first iteration is the last. -/
private def counted (i n : BitVec 64) (unknownGuard : Bool := false) : SemBook :=
  let book := fixture []
  let entry := SP.region 0 "entry" 1 do
    SP.call (← SP.const 1#64) (← SP.const 1#64) (← SP.const i) (← SP.const n)
  let loop := SP.region 1 "loop" 1 do
    let _ ← SP.call (← SP.const 1#64) (← SP.const 2#64) 0 1
    let next ← SP.addK 0 1#64
    let more ← SP.ltu next 1
    SP.callNext (if unknownGuard then 1 else more) (← SP.const 1#64) next 1
  { book with srcs := [entry, loop, { entry with regionId := 2, ops := [], ret := 0 }] }

#guard bindings (counted 0 1) == [(0, 1), (1, 2)]
#guard bindings (counted 0 2) == [(0, 1)]
#guard bindings (counted 0 1 true) == [(0, 1)]
#guard bindings (counted 0xffffffffffffffff 1) == [(0, 1)]

end PanZk.Zkvm.GuestRoutes
