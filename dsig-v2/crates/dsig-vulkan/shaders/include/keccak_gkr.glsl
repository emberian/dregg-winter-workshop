// Shared pieces of the Keccak GKR layer kernels (keccak_gkr_linear, keccak_gkr_grid, keccak_gkr_table).
//
// Trace: `[block][layer][1600]` u64 words, bit i of word `64 lane + z` = bit z of lane `lane` of
// instance `64 block + i` (dsig_keccak_gkr's bitsliced trace). keccak_gkr_linear writes a
// layer's linear image u = pi(rho(theta(A))) as `[block][1600]` words in the same bit order. A
// group is four consecutive blocks (256 instances, sixteen packs of sixteen); pack k = 4 b + q is
// bits 16 q .. 16 q + 15 of block b's words.
//
// Constants buffer (uint words, written by dsig_vulkan::keccak_gkr from dsig_keccak_gkr::rmfe and
// dsig_field::keccak::bitsliced::maps):
//   [0, 256)       embed of the low byte of a pack      (rmfe EMBED_LO)
//   [256, 512)     embed of the high byte               (rmfe EMBED_HI)
//   [512, 1536)    e(1) e(v << 8 h) as (lo, hi) pairs, entry 2 (256 h + v)
//   [1536, 3136)   rho_pi_src: u[j] = T[rho_pi_src[j]], T = theta(A)

const uint KG_EMBED = 0u;
const uint KG_TIMES1 = 512u;
const uint KG_RPS = 1536u;
