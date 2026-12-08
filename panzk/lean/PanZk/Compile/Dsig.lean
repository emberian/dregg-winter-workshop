import Dsig.Compiler.PanCatenaWeld
import Dsig.Ir.LogUpBridge
import Dsig.Emit.DcborEmit
import Dsig.Tooth

/-! The parts of dsig-v2's Lean library the compiler builds on: the Pancake fragment
`PanCatenaWeld`, the descriptor IR with its `Sat` relation, the LogUp row lemmas, and the
canonical dCBOR emitter. -/
