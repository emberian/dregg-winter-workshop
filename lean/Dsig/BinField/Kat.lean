/-
# `Dsig.BinField.Kat` — known answers from the Rust `dsig-binfield`

Products (and two inverses) of pseudorandom elements, computed by `dsig_binfield::GF2_64` and
`dsig_binfield::BinExt` (operators `*` and `GF2_64::inverse`), restated about the Lean models and
proved by kernel evaluation.

Representation map: the Rust `GF2_64(w)` is `GF2_64.ofNat w` (the word `w < 2^64`, bit `i` the
coefficient of `X^i`); the Rust `BinExt([GF2_64(c₀), …, GF2_64(c₄)])` is
`BinExt320.ofWords c₀ c₁ c₂ c₃ c₄`, the element `c₀ + c₁ Y + … + c₄ Y^4`.
-/
import Dsig.BinField.BinExt

namespace Dsig.BinField.Kat

set_option autoImplicit false

open Dsig.Piop CommRingOps Dsig.BinField

/-! ## `GF2_64` -/

theorem gf64_mul_1 :
    mul (GF2_64.ofNat 0x66be18f0827972da) (GF2_64.ofNat 0x4678816ff24be3e1) =
      GF2_64.ofNat 0x677e8a798a1a6d46 := by
  decide +kernel

theorem gf64_mul_2 :
    mul (GF2_64.ofNat 0x4a6dfcb3f843987f) (GF2_64.ofNat 0xa0fc0ac17e15dca2) =
      GF2_64.ofNat 0xcf03c86f363127e9 := by
  decide +kernel

theorem gf64_mul_3 :
    mul (GF2_64.ofNat 0xc838452aac1b3a39) (GF2_64.ofNat 0x94a552544bac5c8b) =
      GF2_64.ofNat 0x2080fb07dabc3258 := by
  decide +kernel

theorem gf64_mul_4 :
    mul (GF2_64.ofNat 0x592425b3c1f5e565) (GF2_64.ofNat 0xc483a432dac00448) =
      GF2_64.ofNat 0xab008d18063fe375 := by
  decide +kernel

theorem gf64_mul_5 :
    mul (GF2_64.ofNat 0xf901ce23320406cf) (GF2_64.ofNat 0xc2b3420f545554be) =
      GF2_64.ofNat 0x8305fad55bcff3c7 := by
  decide +kernel

theorem gf64_mul_6 :
    mul (GF2_64.ofNat 0xd17f9c546178d1fd) (GF2_64.ofNat 0xb4be4efaad6dd2e4) =
      GF2_64.ofNat 0xc6cda484af5af251 := by
  decide +kernel

theorem gf64_inv_1 : GF2_64.inv (GF2_64.ofNat 0xfa6cb1bb3b04f408) =
      GF2_64.ofNat 0x1718e5185e120324 := by
  decide +kernel

theorem gf64_inv_2 : GF2_64.inv (GF2_64.ofNat 0x328bb859cabce413) =
      GF2_64.ofNat 0x84022bf443c1ffec := by
  decide +kernel

/-! ## `BinExt` -/

theorem binext_mul_1 :
    mul (BinExt320.ofWords 0x6592f21adc8e06ca 0x781e6f5161d43317 0x09f68c15b0bb2569
          0x457391b90985c311 0xc6ae722df5839ed0)
      (BinExt320.ofWords 0x62073d177013d23b 0x1aef8d293d844843 0x668a878a3edb4653
          0x539b3cac758649e0 0x0a42629b11bad671) =
      BinExt320.ofWords 0x3cd9aa09159d30eb 0xf6f170012fd80a3e 0x0f370655a2ca8914
          0x10b07b3376ffb187 0x85fe351cf75c34d2 := by
  decide +kernel

theorem binext_mul_2 :
    mul (BinExt320.ofWords 0x3df98c8d93f62f4c 0x9dc0d3842af849dd 0xca1de4c76dcb2284
          0x6e40459df7d54ec3 0x68658669137c3fc4)
      (BinExt320.ofWords 0x464ab1b6075c82e1 0xa49d6c5c33511fd4 0xe1a331cf66baa64e
          0x42e3b9ffc0b97725 0x1bef5259270b2bbf) =
      BinExt320.ofWords 0x4bc8ec71b8f910be 0x55b8d2d65a52fe85 0x5df81de15b2cf457
          0x526a5d2ef92f7173 0xdb191f45715e8a92 := by
  decide +kernel

theorem binext_mul_3 :
    mul (BinExt320.ofWords 0x340d346f75e39bf0 0x3e25211d35743720 0x4fa2d295e0d7c580
          0x8edbbe72c8d70ec0 0x9e2a926674746634)
      (BinExt320.ofWords 0x90b7ad1350e810fb 0x4b9bc20cdfefbdc1 0x34d1ebbacb4a5237
          0x15b5d733c2873e70 0x428d393e0ec3cea6) =
      BinExt320.ofWords 0x0834c55d6b7e9b63 0x119134bede02694f 0x7adee26213f6c2fb
          0xec01794bb81994e0 0x3683716d3e26620e := by
  decide +kernel

theorem binext_mul_4 :
    mul (BinExt320.ofWords 0xb2310f96617138f3 0xae3e02983b4f3cfe 0xfe61310b93407307
          0xd1d282480fc5ff6c 0xc2374ee19ff8643a)
      (BinExt320.ofWords 0x309093618b82d226 0x1fc2f24e619b020f 0x4ec707c1520579f3
          0xca0720bb0905bad6 0x3460f01df089bbbf) =
      BinExt320.ofWords 0x9e7b52331c71a8eb 0xa9c4e0ab12d065ec 0xbf7db52c4f33004a
          0x845a1019a13d79af 0xef07e02e1a575ef3 := by
  decide +kernel

end Dsig.BinField.Kat
