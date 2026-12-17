import PanZk.Layerless.ChainClass
import PanZk.Layerless.ChainWorkSpec

/-!
# `PanZk.Layerless.ChainCell` — the chain's words and `ChainBlock`'s chain

What the correspondence between the chain class (`ChainProg.cls`) and `ChainBlock` reads and
writes:

* digests as words: `w4`/`of4` (32 bytes, four little-endian words) and `w7`/`of7` (50 bytes,
  seven words, the last holding two bytes), with `of4_w4`, `w4_of4`, `w7_of7`;
* `hashesOf h`: `ChainBlock.Hashes` whose content commitment, job sigma, bound content and spine
  tip are the images the class's hash ports state at the cycle's image `h`, the turns root and the
  decoded registry left as parameters (the ledger leaf computes them);
* `Encodes P D s c`: the state words `s` are the chain `c` under the parameters `P` and the ledger
  digest `D`, in the ranges the arithmetic is exact in;
* `TicketWords`, `LeafWords`, `Domains`: a block call's words are a ticket, the ledger leaf's
  statement and the domain constants;
* the block's final environment (`blockEnv`): its call and state slots, its guards' values, and the
  state its body writes (`sets_run`, `getD_foldl_set`).
-/

namespace PanZk.Layerless.ChainProg

open PanZk.Bushel
open PanZk.Bushel.Kit (W)
open PanZk.Layerless.ChainWords
open PanZk.Layerless.ChainBlock (Chain Params Hashes Ticket Block Kind D32 Dg50 eraOf required)
open PanZk.Layerless.Spine (NecessityState)
open PanZk.Pancake (boolWord wordCmp)

set_option autoImplicit false

/-! ## Digests as words -/

/-- The number of little-endian words. -/
def valW : List W → Nat
  | [] => 0
  | w :: r => w.toNat + 2 ^ 64 * valW r

/-- The low `k` little-endian words of `n`. -/
def wordsOf : Nat → Nat → List W
  | 0, _ => []
  | k + 1, n => BitVec.ofNat 64 n :: wordsOf k (n / 2 ^ 64)

theorem valW_wordsOf : ∀ (k n : Nat), valW (wordsOf k n) = n % 2 ^ (64 * k)
  | 0, n => by simp [wordsOf, valW, Nat.mod_one]
  | k + 1, n => by
    simp only [wordsOf, valW, valW_wordsOf k, BitVec.toNat_ofNat]
    rw [show 64 * (k + 1) = 64 + 64 * k by omega, Nat.pow_add, Nat.mod_mul]

theorem wordsOf_length : ∀ (k n : Nat), (wordsOf k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [wordsOf, wordsOf_length k]

theorem valW_lt : ∀ ws : List W, valW ws < 2 ^ (64 * ws.length)
  | [] => by simp [valW]
  | w :: r => by
    have h1 := w.isLt
    have h2 := valW_lt r
    simp only [valW, List.length_cons]
    rw [show 64 * (r.length + 1) = 64 + 64 * r.length by omega, Nat.pow_add]
    have : 2 ^ 64 * valW r + 2 ^ 64 ≤ 2 ^ 64 * 2 ^ (64 * r.length) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
    omega

theorem wordsOf_valW : ∀ ws : List W, wordsOf ws.length (valW ws) = ws
  | [] => rfl
  | w :: r => by
    simp only [List.length_cons, wordsOf, valW]
    have hw := w.isLt
    have e1 : BitVec.ofNat 64 (w.toNat + 2 ^ 64 * valW r) = w := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    have e2 : (w.toNat + 2 ^ 64 * valW r) / 2 ^ 64 = valW r := by omega
    rw [e1, e2, wordsOf_valW r]

/-- A 32-byte digest as four words. -/
def w4 (x : D32) : List W := wordsOf 4 x.toNat

/-- The 32-byte digest of words. -/
def of4 (ws : List W) : D32 := BitVec.ofNat 256 (valW ws)

/-- A 50-byte digest as seven words. -/
def w7 (x : Dg50) : List W := wordsOf 7 x.toNat

/-- The 50-byte digest of words. -/
def of7 (ws : List W) : Dg50 := BitVec.ofNat 400 (valW ws)

theorem of4_w4 (x : D32) : of4 (w4 x) = x := by
  apply BitVec.eq_of_toNat_eq
  simp [of4, w4, valW_wordsOf, Nat.mod_eq_of_lt x.isLt]

theorem w4_inj {x y : D32} (h : w4 x = w4 y) : x = y := by
  rw [← of4_w4 x, ← of4_w4 y, h]

theorem w4_of4 (ws : List W) (h : ws.length = 4) : w4 (of4 ws) = ws := by
  have hl := valW_lt ws
  rw [h] at hl
  simp only [w4, of4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  conv => rhs; rw [← wordsOf_valW ws]
  rw [h]

theorem of7_w7 (x : Dg50) : of7 (w7 x) = x := by
  apply BitVec.eq_of_toNat_eq
  have hx : x.toNat % 2 ^ (64 * 7) = x.toNat := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt
    (Nat.pow_le_pow_right (by decide) (by decide)))
  rw [of7, w7, valW_wordsOf, hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

/-- Seven words with the last kept to its low 16 bits: the words of a 50-byte digest. -/
def maskTip (ws : List W) : List W := ws.take 6 ++ [ws.getD 6 0 &&& 65535#64]

theorem valW_append (a b : List W) : valW (a ++ b) = valW a + 2 ^ (64 * a.length) * valW b := by
  induction a with
  | nil => simp [valW]
  | cons w r ih =>
    simp only [List.cons_append, valW, ih, List.length_cons]
    rw [show 64 * (r.length + 1) = 64 + 64 * r.length by omega, Nat.pow_add]
    grind

theorem w7_of7 (ws : List W) (h : ws.length = 7) : w7 (of7 (maskTip ws)) = maskTip ws := by
  have hlen : (maskTip ws).length = 7 := by simp [maskTip, h]
  have hv : valW (maskTip ws) < 2 ^ 400 := by
    unfold maskTip
    rw [valW_append]
    have h6 := valW_lt (ws.take 6)
    have l6 : (ws.take 6).length = 6 := by simp [h]
    rw [l6] at h6 ⊢
    have hm : (ws.getD 6 0 &&& 65535#64).toNat < 2 ^ 16 := by
      rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    simp only [valW, Nat.mul_zero, Nat.add_zero]
    omega
  simp only [w7, of7, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  conv => rhs; rw [← wordsOf_valW (maskTip ws)]
  rw [hlen]

/-! ## A call's and a state's words -/

/-- Operand `i` of a call. -/
def opw (x : Call) (i : Nat) : W := x.w.getD (8 + i) 0

/-- Operands `i .. i + n - 1`. -/
def ops (x : Call) (i n : Nat) : List W := (List.range n).map fun j => opw x (i + j)

/-- State word `j`. -/
def cw (s : St) (j : Nat) : W := s.w.getD j 0

/-- State words `j .. j + n - 1`. -/
def cws (s : St) (j n : Nat) : List W := (List.range n).map fun i => cw s (j + i)

/-! ## The chain's hashes from the ports' image -/

/-- The hash functions of `ChainBlock` that the class's hash ports compute at the image `h`: the
content commitment, the job sigma and the bound content are the first four words of `h` of
their port's words, the spine tip the first seven with the last kept to two bytes; `TR` (the turns
root) and `RG` (the decoded registry root) are the ledger leaf's. -/
def hashesOf (h : List W → List W) (TR : List Spine.TurnEnvelope → List Spine.EphemeralLink → Dg50)
    (RG : Dg50 → D32) (D : NecessityState → List W) : Hashes where
  turnsRoot := TR
  content tr nft f := of4 ((h ([BitVec.ofNat 64 domContentW] ++ w7 tr ++ w7 nft ++
    [BitVec.ofNat 64 f])).take 4)
  jobSigma prev ht tg job pay cb := of4 ((h ([BitVec.ofNat 64 domSigmaW] ++ w4 prev ++
    [BitVec.ofNat 64 ht] ++ [BitVec.ofNat 64 tg] ++ [BitVec.ofNat 64 job] ++ w4 pay ++
    w4 cb)).take 4)
  bindContent sg ct := of4 ((h ([BitVec.ofNat 64 domBoundW] ++ w4 sg ++ w4 ct)).take 4)
  registry := RG
  tip hash l := of7 (maskTip ((h ([BitVec.ofNat 64 domTipW] ++ w4 hash ++ D l)).take 7))

/-! ## The encodings -/

/-- **The state words are the chain** `c` under the parameters `P` and the ledger digest `D`,
within the ranges the open call guards and every accepted block keeps. -/
structure Encodes (P : Params) (D : NecessityState → List W) (s : St) (c : Chain) : Prop where
  opened : cw s Cell.opened = 1
  chainId : cws s Cell.chainId 4 = w4 P.chainId
  spacing : (cw s Cell.spacing).toNat = P.spacing
  halflife : (cw s Cell.halflife).toNat = P.halflife
  minTarget : (cw s Cell.minTarget).toNat = P.minTarget
  maxTarget : (cw s Cell.maxTarget).toNat = P.maxTarget
  gammaNum : (cw s Cell.gammaNum).toNat = P.gammaNum
  gammaDen : (cw s Cell.gammaDen).toNat = P.gammaDen
  emaWindow : (cw s Cell.emaWindow).toNat = P.emaWindow
  minBurnRef : (cw s Cell.minBurnRef).toNat = P.minBurnRef
  safetyBps : (cw s Cell.safetyBps).toNat = P.safetyBps
  genesisEra : (cw s Cell.genesisEra).toNat = P.genesisEra
  eraLength : (cw s Cell.eraLength).toNat = P.eraLength
  spacingLt : P.spacing < 2 ^ 30
  halflifePos : 1 ≤ P.halflife
  halflifeLt : P.halflife < 2 ^ 32
  minPos : 1 ≤ P.minTarget
  minLeMax : P.minTarget ≤ P.maxTarget
  gammaLt : P.gammaNum < P.gammaDen
  gammaDenLt : P.gammaDen < 2 ^ 32
  windowPos : 1 ≤ P.emaWindow
  windowLt : P.emaWindow < 2 ^ 32
  minBurnRefPos : 1 ≤ P.minBurnRef
  minBurnRefLt : P.minBurnRef < 2 ^ 48
  safetyPos : 1 ≤ P.safetyBps
  safetyLe : P.safetyBps ≤ 5000
  genesisEraLt : P.genesisEra < 2 ^ 63
  eraLengthPos : 1 ≤ P.eraLength
  ledger : cws s Cell.ledger 7 = D c.ledger
  tip : cws s Cell.tip 4 = w4 c.tip
  count : (cw s Cell.count).toNat = c.count
  countLt : c.count < 2 ^ 32
  tipTime : (cw s Cell.tipTime).toNat = c.tipTime
  tipTimeLt : c.tipTime < 2 ^ 62
  recentLen : c.recent.length = min c.count 11
  recent : ∀ i, i < 11 → (cw s (Cell.recent + i)).toNat = c.recent.getD i 0
  anchorTarget : (cw s Cell.anchorTarget).toNat = c.anchorTarget
  anchorTargetPos : 1 ≤ c.anchorTarget
  anchorTime : (cw s Cell.anchorTime).toNat = c.anchorTime
  anchorTimeLt : c.anchorTime < 2 ^ 62
  burnEma : (cw s Cell.burnEma).toNat + 2 ^ 64 * (cw s (Cell.burnEma + 1)).toNat = c.burnEma
  burnEmaLt : c.burnEma < 2 ^ 80
  cumWork : (cw s Cell.cumWork).toNat + 2 ^ 64 * (cw s (Cell.cumWork + 1)).toNat =
    c.ledger.cumWork.toNat
  era : (cw s Cell.era).toNat = eraOf P c.count
  eraPos : (cw s Cell.eraPos).toNat = c.count % P.eraLength
  required : (cw s Cell.required).toNat = required P c
  spineTip : cws s Cell.spineTip 7 = w7 c.spineTip

/-- **A block call's words are the ticket** `t`: its 32-byte fields as four words each, its
numbers as words, and its kind as `useful` (`0` idle, `1` useful with the job id and payload). -/
structure TicketWords (x : Call) (t : Ticket) : Prop where
  chainId : ops x Op.chainId 4 = w4 t.chainId
  prev : ops x Op.prev 4 = w4 t.prev
  height : (opw x Op.height).toNat = t.height
  target : (opw x Op.target).toNat = t.target
  coinbase : ops x Op.coinbase 4 = w4 t.coinbase
  txRoot : ops x Op.txRoot 4 = w4 t.txRoot
  eta : (opw x Op.eta).toNat = t.eta
  time : (opw x Op.time).toNat = t.time
  kind : match t.kind with
    | .idle => opw x Op.useful = 0
    | .useful job pay => opw x Op.useful = 1 ∧ (opw x Op.jobId).toNat = job ∧
        ops x Op.payload 4 = w4 pay
  hash : ops x Op.hash 4 = w4 t.hash
  registry : ops x Op.registry 4 = w4 t.registry
  era : (opw x Op.era).toNat = t.era

/-- **A block call's words are the ledger leaf's statement** of the chain's ledger and the block's
body, true of them: the ledger's digest before and after (`l'`, what `spineStep` takes it to),
its era and decoded registry root, the fee the body burns, its work, its turns root (`TR`) and its
post nullifier root. -/
structure LeafWords (P : Params) (D : NecessityState → List W)
    (TR : List Spine.TurnEnvelope → List Spine.EphemeralLink → Dg50) (RG : Dg50 → D32)
    (x : Call) (c : Chain) (b : Block) (l' : NecessityState) : Prop where
  pre : ops x Op.ledgerPre 7 = D c.ledger
  post : ops x Op.ledgerPost 7 = D l'
  era : (opw x Op.preEra).toNat = c.ledger.eraRing.era.toNat
  registry : ops x Op.regRoot 4 = w4 (RG c.ledger.weightRegistryRoot)
  fee : (opw x Op.fee).toNat = ChainBlock.fee P c b.body
  work : (opw x Op.work).toNat + 2 ^ 64 * (opw x (Op.work + 1)).toNat = b.body.work
  turns : ops x Op.turnsRoot 7 = w7 (TR b.body.turns b.body.ephemeralLinks)
  nft : ops x Op.postNftRoot 7 = w7 b.body.postNftRoot

/-- The call's port domain words are the constants. -/
structure Domains (x : Call) : Prop where
  content : (opw x Op.domContent).toNat = domContentW
  sigma : (opw x Op.domSigma).toNat = domSigmaW
  bound : (opw x Op.domBound).toNat = domBoundW
  tip : (opw x Op.domTip).toNat = domTipW

/-! ## The ports in a call's words -/

private theorem args_read (x : Call) (s : St) (a n : Nat) :
    (args a n).map (Kit.Src.read x.w s.w) = ops x a n := by
  simp [args, ops, opw, Kit.Src.read, Nat.add_assoc]

private theorem outs_read (x : Call) (a n : Nat) :
    (outs a n).map (fun i => x.w.getD i 0) = ops x a n := by
  simp [outs, ops, opw, Nat.add_assoc]

private theorem one_op (x : Call) (a : Nat) : ops x a 1 = [opw x a] := by
  simp [ops]

theorem port_content {h : List W → List W} {x : Call} {s : St} (hp : cls.Ported h x s) :
    ops x Op.content 4 = (h ([opw x Op.domContent] ++ ops x Op.turnsRoot 7 ++
      ops x Op.postNftRoot 7 ++ [opw x Op.fee])).take 4 := by
  have := hp contentPort (by simp [cls, ports])
  change (contentPort.output.map fun i => x.w.getD i 0) =
    (h (contentPort.input.map (Kit.Src.read x.w s.w))).take contentPort.output.length at this
  simp only [contentPort, List.map_append, args_read, outs_read, one_op] at this
  simpa [outs] using this

theorem port_sigma {h : List W → List W} {x : Call} {s : St} (hp : cls.Ported h x s) :
    ops x Op.sigma 4 = (h ([opw x Op.domSigma] ++ ops x Op.prev 4 ++ [opw x Op.height] ++
      [opw x Op.target] ++ [opw x Op.jobId] ++ ops x Op.payload 4 ++ ops x Op.coinbase 4)).take 4 := by
  have := hp sigmaPort (by simp [cls, ports])
  change (sigmaPort.output.map fun i => x.w.getD i 0) =
    (h (sigmaPort.input.map (Kit.Src.read x.w s.w))).take sigmaPort.output.length at this
  simp only [sigmaPort, List.map_append, args_read, outs_read, one_op] at this
  simpa [outs] using this

theorem port_bound {h : List W → List W} {x : Call} {s : St} (hp : cls.Ported h x s) :
    ops x Op.bound 4 = (h ([opw x Op.domBound] ++ ops x Op.sigma 4 ++ ops x Op.content 4)).take 4 := by
  have := hp boundPort (by simp [cls, ports])
  change (boundPort.output.map fun i => x.w.getD i 0) =
    (h (boundPort.input.map (Kit.Src.read x.w s.w))).take boundPort.output.length at this
  simp only [boundPort, List.map_append, args_read, outs_read, one_op] at this
  simpa [outs] using this

theorem port_tip {h : List W → List W} {x : Call} {s : St} (hp : cls.Ported h x s) :
    ops x Op.spineTip 7 = (h ([opw x Op.domTip] ++ ops x Op.hash 4 ++ ops x Op.ledgerPost 7)).take 7 := by
  have := hp tipPort (by simp [cls, ports])
  change (tipPort.output.map fun i => x.w.getD i 0) =
    (h (tipPort.input.map (Kit.Src.read x.w s.w))).take tipPort.output.length at this
  simp only [tipPort, List.map_append, args_read, outs_read, one_op] at this
  simpa [outs] using this

end PanZk.Layerless.ChainProg
