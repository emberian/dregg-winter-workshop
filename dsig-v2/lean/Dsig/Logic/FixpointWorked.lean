import Dsig.Logic.ModalMuParityBridge
import Dsig.Logic.CartesianOpenFixDecompile
import Dsig.Logic.AggregateSingleRank
import Dsig.Logic.WfsLoglinearJoin

/-!
# One graph, four readings

Vertices a, b, c, d, e, f are 0 to 5. The edges are a → b, b → a, b → c, c → d,
c → f, d → a, e → a and e → f, and f has none. The graph is a parity game, a
Kripke frame, a set of threshold rules and a database relation.
-/

namespace Dsig.Logic.FixpointWorked
open Dsig.Kripke Dsig.Logic.WfsDualRank
set_option autoImplicit false

def moves : List (List Nat) := [[1], [0,2], [3,5], [0], [0,5], []]

/-! ## A parity game with priorities 1, 2, 1, 4, 3, 0 -/
section Game
open Dsig.Logic.ParitySinglePerm Dsig.Logic.SimplicialNerveCocycle
open Dsig.Logic.CartesianOpenFixDecompile

/-- Odd owns b, d and e. -/
def game : ParityGame :=
  ⟨6, #[false,true,false,true,true,false], #[1,2,1,4,3,0], #[0,1,3,5,6,8,8], #[1,0,2,3,5,0,0,5]⟩
/-- Even wins a, b, c and d. The rank is the alphabetical position. -/
def answer : SinglePermCert := ⟨#[false,false,false,false,true,true], #[1,0,3,0,5,0], #[0,1,2,3,4,5]⟩

theorem game_rows : game.WF ∧ (List.range 6).map game.adj = moves := by decide +kernel
theorem game_accepted : checkParitySinglePermCounted game answer = (true, 43) ∧
    monotoneLeftBound (priorities game answer) = #[0,0,2,0,4,5] := by decide +kernel
/-- Exchanging the ranks of a and b puts the edge from a to b backwards. -/
theorem game_refused : checkParitySinglePerm game { answer with rank := #[1,0,2,3,4,5] } = false := by
  decide +kernel

/-- The edges that remain for Even's strategy, by rank. -/
def kept : Edges := fun i => ([[1], [0,2], [3], [0]] : List (List Nat)).getD i []
/-- Even's region is a feedback at d around the sequence of a feedback at b around a, and c. -/
theorem game_term : shuntingYardParse #[1,2,1,4] kept =
    .seq (.nuTrace
      (.seq (.nuTrace (.seq (.nuTrace .empty 1 [] [1]) .empty) 2 [0] [2])
        (.seq (.nuTrace .empty 1 [] [3]) .empty)) 4 [0] []) .empty := by rfl
theorem game_term_regions : (List.range 4).map (regionGraph game answer false).adj = [[1],[0,2],[3],[0]] ∧
    (parse #[1,2,1,4] kept 4).2 + (parse #[1,2,1,4] kept 4).1.length = 8 := by decide +kernel
end Game

/-! ## A Kripke frame with one proposition, true at d -/
def frame : KripkeFrame := ⟨6, 1, 1, fun _ w => moves.getD w [], fun _ w => w == 3⟩
/-- Some path visits the proposition infinitely often. -/
def recurring : ModalFormula :=
  .nu 0 (.mu 1 (.or (.and (.atom 0) (.dia 0 (.var 0))) (.dia 0 (.var 1))))
theorem frame_value : recurring.WF frame = true ∧
    (List.range 6).map (evalModal frame emptyVarEnv recurring) = [true,true,true,true,true,false] := by
  decide +kernel

/-! ## Threshold rules: a position is won if some successor is not -/
section Rules
open Dsig.Logic.AggregateSingleRank
/-- Atoms 6 and 7 are g ← 2c + e + a ≥ 3 and h ← h + d ≥ 2. -/
def rules : AggProgram :=
  ⟨8, [⟨0,[],[(1,1)],1⟩, ⟨1,[],[(0,1)],1⟩, ⟨1,[],[(2,1)],1⟩, ⟨2,[],[(3,1)],1⟩, ⟨2,[],[(5,1)],1⟩,
       ⟨3,[],[(0,1)],1⟩, ⟨4,[],[(0,1)],1⟩, ⟨4,[],[(5,1)],1⟩, ⟨6,[(2,2),(4,1),(0,1)],[],3⟩,
       ⟨7,[(7,1),(3,1)],[],2⟩]⟩
def values : Array WfsVal :=
  #[.undefVal,.undefVal,.trueVal,.undefVal,.trueVal,.falseVal,.trueVal,.falseVal]
theorem rules_accepted :
    checkAggSingleCounted rules values #[5,5,2,5,2,0,4,0] = (true, 39) := by decide +kernel
theorem rules_solved : aggStatus rules = values ∧ aggRanks rules = #[5,5,2,5,2,0,4,0] := by
  decide +kernel
end Rules

/-! ## The relation move and the clause win(X) ← move(X,Y), ¬win(Y) -/
section Table
open Dsig.Logic.WfsNonGround Dsig.Logic.WfsLoglinearJoin Dsig.Datalog.Positive
def schema : Schema := ⟨[2,1], [⟨⟨1,[.var 0]⟩, [⟨0,[.var 0,.var 1]⟩], [⟨1,[.var 1]⟩]⟩]⟩
def facts : List Fact :=
  [(0,[0,1]),(0,[1,0]),(0,[1,2]),(0,[2,3]),(0,[2,5]),(0,[3,0]),(0,[4,0]),(0,[4,5])]
/-- The moves and the positions that have one. There is no row for win(f). -/
def table : Array Fact :=
  (facts ++ [(1,[0]),(1,[1]),(1,[2]),(1,[3]),(1,[4])]).toArray
theorem table_accepted :
    checkTableLoglinear schema facts table
      (Array.replicate 8 .trueVal ++ #[.undefVal,.undefVal,.trueVal,.undefVal,.trueVal])
      (Array.replicate 8 0 ++ #[2,2,1,2,1]) = true ∧ table.size = 13 := by decide +kernel
end Table

#assert_std_axioms game_rows game_accepted game_refused game_term game_term_regions frame_value
  rules_accepted rules_solved table_accepted

end Dsig.Logic.FixpointWorked
