import PanZk.ZkHol.SlabEmit

/-! `ZkHolSlabEmit SHAPE.zhsh OUT.slbc`: write the `SLBC` v1 bytes of the zkHOL checker circuit
(`PanZk.ZkHol.Slab.zkHolSlabCircuit`) of a `ZHSH` v1 shape. -/

def main (args : List String) : IO UInt32 := PanZk.ZkHol.Slab.emitMain args
