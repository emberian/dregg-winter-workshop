// Shared pieces of the Keccak GKR layer kernels (keccak_gkr_grid, keccak_gkr_table).
//
// Trace: `[block][layer][1600]` u64 words, bit i of word `64 lane + z` = bit z of lane `lane` of
// instance `64 block + i` (dsig_keccak_gkr's bitsliced trace). A group is four consecutive
// blocks (256 instances, sixteen packs of sixteen); pack k = 4 b + q is bits 16 q .. 16 q + 15 of
// block b's words.
//
// Constants buffer (uint words, written by dsig_vulkan::keccak_gkr from dsig_keccak_gkr::rmfe and
// dsig_field::keccak::bitsliced::maps):
//   [0, 256)       embed of the low byte of a pack      (rmfe EMBED_LO)
//   [256, 512)     embed of the high byte               (rmfe EMBED_HI)
//   [512, 1536)    e(1) e(v << 8 h) as (lo, hi) pairs, entry 2 (256 h + v)
//   [1536, 1617)   the packs in each skip-grid point's box (16-bit masks)
//   [1617, 3217)   rho_pi_src: u[j] = T[rho_pi_src[j]], T = theta(A)

const uint KG_EMBED = 0u;
const uint KG_TIMES1 = 512u;
const uint KG_BOX = 1536u;
const uint KG_RPS = 1617u;

// Column parities C[b][x][z] = XOR_y A_b[64 (x + 5 y) + z] of the four blocks of a group.
shared uint64_t kg_par[4 * 5 * 64];

// Fill kg_par for the group whose first block is `blk0` at trace layer `layer` (all threads; the
// caller puts a barrier after).
void kg_parities(uint blk0, uint layers, uint layer, uint tid, uint nthreads) {
    for (uint idx = tid; idx < 1280u; idx += nthreads) {
        uint b = idx / 320u;
        uint r = idx - 320u * b;
        uint x = r >> 6u;
        uint z = r & 63u;
        uint base = ((blk0 + b) * layers + layer) * 1600u + 64u * x + z;
        kg_par[idx] = trace[base] ^ trace[base + 320u] ^ trace[base + 640u] ^ trace[base + 960u] ^ trace[base + 1280u];
    }
}

// Word j of u = pi(rho(theta(A))) of block b of the group (kg_par filled).
uint64_t kg_u(uint blk0, uint b, uint layers, uint layer, uint j) {
    uint s = consts[KG_RPS + j];
    uint xs = (s >> 6u) % 5u;
    uint zs = s & 63u;
    uint base = ((blk0 + b) * layers + layer) * 1600u;
    return trace[base + s] ^ kg_par[320u * b + 64u * ((xs + 4u) % 5u) + zs]
        ^ kg_par[320u * b + 64u * ((xs + 1u) % 5u) + ((zs + 63u) & 63u)];
}
