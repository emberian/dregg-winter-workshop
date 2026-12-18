// The challenge field E of a kernel, fixed when glslang compiles it (tools/regenerate_spirv.sh
// writes each kernel that includes this twice, `<name>.spv` and `<name>_192.spv`):
//   BX_LIMBS = 5 (the default): E = GF(2^64)[Y]/(Y^5 + Y^2 + 1), GF(2^320) (dsig_binfield::BinExt);
//   BX_LIMBS = 3:               E = GF(2^64)[Z]/(Z^3 + Z + 1),   GF(2^192) (dsig_binfield::BinExt192).
// An element is BX_LIMBS little-endian GF(2^64) limbs, packed: 40 or 24 bytes, BX_U32 u32 words.
#ifndef BX_WIDTH_GLSL
#define BX_WIDTH_GLSL

#ifndef BX_LIMBS
#define BX_LIMBS 5
#endif

#if BX_LIMBS == 5
#define BX_L 5
#define BX_LU 5u
#define BX_ZEROS uint[5](0u, 0u, 0u, 0u, 0u)
#define BX_ZEROS_U32 uint[10](0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u)
#define BX_ZEROS64 uint64_t[5](0ul, 0ul, 0ul, 0ul, 0ul)
// `V *= Y` for limbs V (Y^5 = Y^2 + 1), the top limb held in the new uint64_t T.
#define BX_MUL_Y64(T, V) uint64_t T = V[4]; V[4] = V[3]; V[3] = V[2]; V[2] = V[1] ^ T; V[1] = V[0]; V[0] = T;
#elif BX_LIMBS == 3
#define BX_L 3
#define BX_LU 3u
#define BX_ZEROS uint[3](0u, 0u, 0u)
#define BX_ZEROS_U32 uint[6](0u, 0u, 0u, 0u, 0u, 0u)
#define BX_ZEROS64 uint64_t[3](0ul, 0ul, 0ul)
// `V *= Z` for limbs V (Z^3 = Z + 1), the top limb held in the new uint64_t T.
#define BX_MUL_Y64(T, V) uint64_t T = V[2]; V[2] = V[1]; V[1] = V[0] ^ T; V[0] = T;
#else
#error "BX_LIMBS is 3 or 5"
#endif

// u32 words, bits and 4-bit groups of an element.
#define BX_U32 (2u * BX_LU)
#define BX_BITS (64u * BX_LU)
#define BX_NIBS (16u * BX_LU)

#endif
