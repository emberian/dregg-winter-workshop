// The 26-byte header of the Keccak-256 tree suite (dsig_binfield::merkle::BinMerkleHash::keccak):
// domain | be64(tree) | be64(level) | be64(index) | branch, for a tree and a level below 256 and an
// index below 2^32. It fills lanes 0 to 2 and the low two bytes of lane 3; the data follow there.
uint64_t tree_header_lane(uint lane, uint64_t domain, uint tree, uint level, uint index, uint branch) {
    if (lane == 0u) return domain;
    if (lane == 1u) return uint64_t(tree);
    if (lane == 2u) {
        return uint64_t(level) | (uint64_t(index >> 24u) << 40u) | (uint64_t((index >> 16u) & 0xFFu) << 48u)
            | (uint64_t((index >> 8u) & 0xFFu) << 56u);
    }
    if (lane == 3u) return uint64_t((index & 0xFFu) | (branch << 8u));
    return 0ul;
}
