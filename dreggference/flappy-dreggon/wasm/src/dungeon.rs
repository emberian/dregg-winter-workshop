//! Dungeon grid, 5 distinct tile dynamics, 3 handcrafted solvable dungeons,
//! compact shareable level codec, and RFC 9861 4-ary `TurboSHAKE256`
//! `DungeonMerkleRoot` + `FrustumMembrane` Fog-of-War Keeper reveal & verification.

use dsig_field::keccak::TurboShake256;

/// Number of columns in every Flappy DREGGon dungeon (`4^3 = 64` for exact depth-3 4-ary Merkle tree).
pub const GRID_W: usize = 64;
/// Number of rows per column (`12` tiles high).
pub const GRID_H: usize = 12;
/// Total cells in a dungeon grid (`768` bytes).
pub const GRID_CELLS: usize = GRID_W * GRID_H;
/// Depth of the 4-ary `TurboSHAKE256` column Merkle tree (`4^3 == 64`).
pub const MERKLE_DEPTH: usize = 3;
/// RFC 9861 `TurboSHAKE256` domain separation byte (matching `DRGPOOL5`).
pub const TS256_DOMAIN: u8 = 0x1F;
/// Fog-of-War forward reveal horizon in columns (`[0 ..= player_col + VISION_RADIUS]`).
pub const VISION_RADIUS: usize = 7;

/// Tile types spanning all 5 dungeon dynamics:
/// 1. Obsidian pillars/spikes (lethal static geometry),
/// 2. Thermal Updraft / Downdraft wind force fields,
/// 3. Crumbling Ash (proximity-triggered collapse after N ticks),
/// 4. `DRGLINK` Wormhole Portal pairs A & B (instant teleport preserving `vy`),
/// 5. Treasure Crystal shards & Exit Gate clear trigger.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TileKind {
    Empty = 0,
    Obsidian = 1,
    Updraft = 2,
    Downdraft = 3,
    CrumblingAsh = 4,
    PortalAIn = 5,
    PortalAOut = 6,
    PortalBIn = 7,
    PortalBOut = 8,
    Crystal = 9,
    ExitGate = 10,
}

/// Exact unpadded URL-safe Base64 character length for 384 packed tile bytes (`384 * 4 / 3`).
pub const FD1_ENCODED_LEN: usize = (GRID_CELLS / 2) * 4 / 3;

impl TileKind {
    /// Strict canonical nibble decoder: accepts ONLY `0..=10`, rejecting unknown tile codes (`W5_04 #17`).
    #[inline]
    pub const fn try_from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Empty),
            1 => Some(Self::Obsidian),
            2 => Some(Self::Updraft),
            3 => Some(Self::Downdraft),
            4 => Some(Self::CrumblingAsh),
            5 => Some(Self::PortalAIn),
            6 => Some(Self::PortalAOut),
            7 => Some(Self::PortalBIn),
            8 => Some(Self::PortalBOut),
            9 => Some(Self::Crystal),
            10 => Some(Self::ExitGate),
            _ => None,
        }
    }

    #[inline]
    pub const fn from_u8(v: u8) -> Self {
        match Self::try_from_u8(v) {
            Some(k) => k,
            None => Self::Empty,
        }
    }

    #[inline]
    pub const fn as_u8(self) -> u8 {
        self as u8
    }
}

/// Column-major dungeon grid (`tiles[col * GRID_H + row]`).
/// Column-major layout makes each Merkle leaf a contiguous 12-byte slice!
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DungeonGrid {
    pub name: String,
    pub tiles: [u8; GRID_CELLS],
}

impl DungeonGrid {
    pub fn empty(name: impl Into<String>) -> Self {
        Self { name: name.into(), tiles: [0u8; GRID_CELLS] }
    }

    #[inline]
    pub fn get(&self, col: usize, row: usize) -> TileKind {
        if col >= GRID_W || row >= GRID_H {
            return TileKind::Obsidian;
        }
        TileKind::from_u8(self.tiles[col * GRID_H + row])
    }

    #[inline]
    pub fn set(&mut self, col: usize, row: usize, kind: TileKind) {
        if col < GRID_W && row < GRID_H {
            self.tiles[col * GRID_H + row] = kind.as_u8();
        }
    }

    #[inline]
    pub fn column(&self, col: usize) -> [u8; GRID_H] {
        let mut out = [0u8; GRID_H];
        if col < GRID_W {
            let base = col * GRID_H;
            out.copy_from_slice(&self.tiles[base..base + GRID_H]);
        }
        out
    }

    /// Locate the first tile matching `target` (used for `DRGLINK` wormhole exit coordinates).
    pub fn find_tile(&self, target: TileKind) -> Option<(usize, usize)> {
        let code = target.as_u8();
        for col in 0..GRID_W {
            for row in 0..GRID_H {
                if self.tiles[col * GRID_H + row] == code {
                    return Some((col, row));
                }
            }
        }
        None
    }

    /// Count total collectible crystals in this dungeon.
    pub fn crystal_count(&self) -> usize {
        self.tiles.iter().filter(|&&t| t == TileKind::Crystal.as_u8()).count()
    }

    /// Paint a vertical column segment `[row_start..=row_end]`.
    pub fn fill_col(&mut self, col: usize, row_start: usize, row_end: usize, kind: TileKind) {
        for r in row_start..=row_end.min(GRID_H - 1) {
            self.set(col, r, kind);
        }
    }

    /// Paint an obsidian pillar with a gap `[gap_top..=gap_bot]` left open.
    pub fn pillar_with_gap(&mut self, col: usize, gap_top: usize, gap_bot: usize) {
        for r in 0..GRID_H {
            if r < gap_top || r > gap_bot {
                self.set(col, r, TileKind::Obsidian);
            }
        }
    }

    /// Paint ceiling (`row 0`) and floor (`row GRID_H - 1`) obsidian crust across all columns.
    pub fn add_border_crust(&mut self) {
        for c in 0..GRID_W {
            self.set(c, 0, TileKind::Obsidian);
            self.set(c, GRID_H - 1, TileKind::Obsidian);
        }
    }

    /// Compute the canonical 4-ary `TurboSHAKE256` `DungeonMerkleRoot`.
    pub fn merkle_root(&self) -> [u8; 32] {
        DungeonMerkleTree::build(&self.tiles).root
    }

    /// Compact URL-safe base64 level encoding (`"FD1:"` + base64 of 4-bit packed tiles = 384 B raw).
    pub fn encode_compact(&self) -> String {
        let mut packed = [0u8; GRID_CELLS / 2];
        for i in 0..packed.len() {
            let lo = self.tiles[2 * i] & 0x0F;
            let hi = self.tiles[2 * i + 1] & 0x0F;
            packed[i] = lo | (hi << 4);
        }
        format!("FD1:{}", base64_url_encode(&packed))
    }

    /// Decode compact canonical `"FD1:..."` level string into a `DungeonGrid`.
    ///
    /// Enforces exact 512-char unpadded URL-safe Base64 length *before* any allocation, rejects
    /// `=` padding and standard `+`/`/` alphabets, and rejects non-canonical tile nibbles `11..=15`
    /// (`W5_04 #17`).
    pub fn decode_compact(code: &str, name: impl Into<String>) -> Result<Self, String> {
        let trimmed = code.trim();
        let body = trimmed.strip_prefix("FD1:").ok_or("Level code must start with FD1:")?;
        if body.len() != FD1_ENCODED_LEN {
            return Err(format!(
                "Canonical FD1 body must be exactly {} chars, got {}",
                FD1_ENCODED_LEN,
                body.len()
            ));
        }
        let packed = base64_url_decode_exact_384(body)?;
        let mut tiles = [0u8; GRID_CELLS];
        for (i, &b) in packed.iter().enumerate() {
            let lo = TileKind::try_from_u8(b & 0x0F)
                .ok_or_else(|| format!("Invalid tile nibble {} at cell {}", b & 0x0F, 2 * i))?;
            let hi = TileKind::try_from_u8((b >> 4) & 0x0F)
                .ok_or_else(|| format!("Invalid tile nibble {} at cell {}", (b >> 4) & 0x0F, 2 * i + 1))?;
            tiles[2 * i] = lo.as_u8();
            tiles[2 * i + 1] = hi.as_u8();
        }
        Ok(Self { name: name.into(), tiles })
    }
}

/// 3 built-in handcrafted playable dungeons showcasing every mechanic!
pub fn builtin_dungeon(id: u32) -> DungeonGrid {
    match id {
        1 => dungeon_wind_and_wormholes(),
        2 => dungeon_blind_fog_gauntlet(),
        _ => dungeon_ember_cavern(),
    }
}

/// Dungeon 1: "1: Ember Cavern" — balanced intro showcasing all 5 tile dynamics!
fn dungeon_ember_cavern() -> DungeonGrid {
    let mut g = DungeonGrid::empty("1: Ember Cavern");
    g.add_border_crust();

    // Launch zone cols 0..7 with first crystal
    g.set(6, 5, TileKind::Crystal);

    // Col 10: classic obsidian cavern gate (generous 5-tile gap: rows 3..=7)
    g.pillar_with_gap(10, 3, 7);
    g.set(10, 5, TileKind::Crystal);

    // Cols 15..17: thermal updraft cushion lifting smoothly over low ridge at col 18
    for c in 15..=17 {
        g.fill_col(c, 5, 10, TileKind::Updraft);
    }
    g.fill_col(18, 6, 10, TileKind::Obsidian);
    g.set(18, 3, TileKind::Crystal);

    // Col 24: obsidian stalactite/stalagmite (gap rows 4..=8)
    g.pillar_with_gap(24, 4, 8);
    g.set(24, 6, TileKind::Crystal);

    // Col 31: crumbling ash wall across the middle passage (collapses on proximity!)
    g.pillar_with_gap(31, 3, 8);
    g.fill_col(31, 3, 8, TileKind::CrumblingAsh);
    g.set(34, 5, TileKind::Crystal);

    // Col 38..45: DRGLINK Wormhole Portal A skipping solid obsidian wall at col 42!
    g.fill_col(42, 1, 10, TileKind::Obsidian);
    g.fill_col(39, 5, 7, TileKind::PortalAIn);
    g.set(45, 4, TileKind::PortalAOut);
    g.set(47, 4, TileKind::Crystal);

    // Cols 50..51: thermal downdraft guiding into lower cavern corridor at col 54
    for c in 50..=51 {
        g.fill_col(c, 1, 6, TileKind::Downdraft);
    }
    g.pillar_with_gap(54, 5, 9);
    g.set(54, 7, TileKind::Crystal);

    // Col 60..61: Exit Gate!
    g.fill_col(60, 2, 9, TileKind::ExitGate);
    g.fill_col(61, 2, 9, TileKind::ExitGate);
    g
}

/// Dungeon 2: "2: Wind & Wormholes" — thermal shafts + double DRGLINK warps + crumbling ash!
fn dungeon_wind_and_wormholes() -> DungeonGrid {
    let mut g = DungeonGrid::empty("2: Wind & Wormholes");
    g.add_border_crust();

    g.set(6, 6, TileKind::Crystal);

    // Updraft cushion cols 9..11 lifting to upper gallery at col 13
    for c in 9..=11 {
        g.fill_col(c, 5, 10, TileKind::Updraft);
    }
    g.pillar_with_gap(13, 2, 6);
    g.set(13, 4, TileKind::Crystal);

    // Portal A warp from upper gallery (17, 2..5) -> deep sub-cavern (22, 8) past obsidian wall col 20
    g.fill_col(20, 1, 10, TileKind::Obsidian);
    g.fill_col(17, 2, 6, TileKind::PortalAIn);
    g.set(22, 8, TileKind::PortalAOut);
    g.set(24, 8, TileKind::Crystal);

    // Rising updraft chimney out of sub-cavern over col 30 ridge
    for c in 26..=28 {
        g.fill_col(c, 5, 10, TileKind::Updraft);
    }
    g.fill_col(30, 6, 10, TileKind::Obsidian);
    g.set(30, 3, TileKind::Crystal);

    // Crumbling ash chamber at col 35
    g.pillar_with_gap(35, 3, 8);
    g.fill_col(35, 3, 8, TileKind::CrumblingAsh);
    g.set(37, 5, TileKind::Crystal);

    // Downdraft plunge into Portal B (43, 6..9) -> (49, 4) skipping obsidian monolith at col 46
    for c in 40..=41 {
        g.fill_col(c, 1, 6, TileKind::Downdraft);
    }
    g.fill_col(46, 1, 10, TileKind::Obsidian);
    g.fill_col(43, 6, 9, TileKind::PortalBIn);
    g.set(49, 4, TileKind::PortalBOut);
    g.set(51, 4, TileKind::Crystal);

    // Final obsidian gate at col 55
    g.pillar_with_gap(55, 3, 8);
    g.set(55, 6, TileKind::Crystal);

    // Exit Gate
    g.fill_col(60, 2, 9, TileKind::ExitGate);
    g.fill_col(61, 2, 9, TileKind::ExitGate);
    g
}

/// Dungeon 3: "3: Blind Fog Gauntlet" — designed for Fog-of-War Merkle reveals & shielded bounty!
fn dungeon_blind_fog_gauntlet() -> DungeonGrid {
    let mut g = DungeonGrid::empty("3: Blind Fog Gauntlet");
    g.add_border_crust();

    g.set(6, 5, TileKind::Crystal);

    // Tight obsidian gate at col 11
    g.pillar_with_gap(11, 3, 7);
    g.set(11, 5, TileKind::Crystal);

    // Crumbling ash corridor at col 17 (revealed in fog right as it begins cracking!)
    g.pillar_with_gap(17, 4, 8);
    g.fill_col(17, 4, 8, TileKind::CrumblingAsh);
    g.set(19, 6, TileKind::Crystal);

    // Downdraft pocket into lower cavern at col 25
    for c in 22..=23 {
        g.fill_col(c, 1, 6, TileKind::Downdraft);
    }
    g.pillar_with_gap(25, 5, 9);
    g.set(25, 7, TileKind::Crystal);

    // Hidden Wormhole A at col 30 -> col 36 past solid vault wall at col 33 (triggers instant Merkle frustum jump!)
    g.fill_col(33, 1, 10, TileKind::Obsidian);
    g.fill_col(30, 6, 9, TileKind::PortalAIn);
    g.set(36, 4, TileKind::PortalAOut);
    g.set(38, 4, TileKind::Crystal);

    // Thermal updraft pocket before high vault gate at col 45
    for c in 41..=42 {
        g.fill_col(c, 5, 10, TileKind::Updraft);
    }
    g.pillar_with_gap(45, 2, 6);
    g.set(45, 4, TileKind::Crystal);

    // Crumbling ash vault door at col 51 + Portal B shortcut (53, 3..6) -> (57, 5)
    g.pillar_with_gap(51, 3, 7);
    g.fill_col(51, 3, 7, TileKind::CrumblingAsh);
    g.fill_col(55, 1, 10, TileKind::Obsidian);
    g.fill_col(53, 3, 7, TileKind::PortalBIn);
    g.set(57, 5, TileKind::PortalBOut);
    g.set(58, 5, TileKind::Crystal);

    // Exit Gate
    g.fill_col(60, 2, 9, TileKind::ExitGate);
    g.fill_col(61, 2, 9, TileKind::ExitGate);
    g
}

// ================================================================================================
// 4-ary TurboSHAKE256 Dungeon Merkle Tree & FrustumMembrane Fog-of-War Keeper
// ================================================================================================

/// Hash a single dungeon column leaf with RFC 9861 `TurboSHAKE256`.
pub fn hash_column_leaf(col: usize, tiles: &[u8; GRID_H]) -> [u8; 32] {
    let mut h = TurboShake256::new(TS256_DOMAIN);
    h.absorb(b"FLAPPY_DREGGON/COL/v1");
    h.absorb_u32(col as u32);
    h.absorb(tiles);
    let mut out = [0u8; 32];
    h.squeeze(&mut out);
    out
}

/// Hash 4 children into a 4-ary internal Merkle node with RFC 9861 `TurboSHAKE256`.
pub fn hash_quad_node(level: u8, node_idx: u32, children: &[[u8; 32]; 4]) -> [u8; 32] {
    let mut h = TurboShake256::new(TS256_DOMAIN);
    h.absorb(b"FLAPPY_DREGGON/QUAD/v1");
    h.absorb(&[level]);
    h.absorb_u32(node_idx);
    for c in children {
        h.absorb(c);
    }
    let mut out = [0u8; 32];
    h.squeeze(&mut out);
    out
}

/// One level of a 4-ary Merkle authentication path (position `0..4` + 3 sibling digests).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuadMerkleStep {
    pub pos: u8,
    pub siblings: [[u8; 32]; 3],
}

/// Authenticated column reveal packet transmitted from Dungeon Keeper to Player `FrustumMembrane`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ColumnRevealPacket {
    pub col: usize,
    pub tiles: [u8; GRID_H],
    pub path: [QuadMerkleStep; MERKLE_DEPTH],
}

/// Complete depth-3 4-ary `TurboSHAKE256` Merkle tree over `64` dungeon columns.
#[derive(Clone, Debug)]
pub struct DungeonMerkleTree {
    pub level0: [[u8; 32]; 64],
    pub level1: [[u8; 32]; 16],
    pub level2: [[u8; 32]; 4],
    pub root: [u8; 32],
}

impl DungeonMerkleTree {
    pub fn build(tiles: &[u8; GRID_CELLS]) -> Self {
        let mut level0 = [[0u8; 32]; 64];
        for col in 0..GRID_W {
            let mut col_tiles = [0u8; GRID_H];
            col_tiles.copy_from_slice(&tiles[col * GRID_H..(col + 1) * GRID_H]);
            level0[col] = hash_column_leaf(col, &col_tiles);
        }
        let mut level1 = [[0u8; 32]; 16];
        for i in 0..16 {
            let ch = [level0[4 * i], level0[4 * i + 1], level0[4 * i + 2], level0[4 * i + 3]];
            level1[i] = hash_quad_node(1, i as u32, &ch);
        }
        let mut level2 = [[0u8; 32]; 4];
        for i in 0..4 {
            let ch = [level1[4 * i], level1[4 * i + 1], level1[4 * i + 2], level1[4 * i + 3]];
            level2[i] = hash_quad_node(2, i as u32, &ch);
        }
        let root = hash_quad_node(3, 0, &level2);
        Self { level0, level1, level2, root }
    }

    /// Open column `col` with a 4-ary Merkle authentication path, returning `None` for any out-of-range
    /// index `col >= GRID_W` instead of panicking (`W5_04 #17`).
    pub fn open_column(&self, col: usize, tiles: &[u8; GRID_CELLS]) -> Option<ColumnRevealPacket> {
        if col >= GRID_W {
            return None;
        }
        let mut col_tiles = [0u8; GRID_H];
        col_tiles.copy_from_slice(&tiles[col * GRID_H..(col + 1) * GRID_H]);

        let p0 = (col & 3) as u8;
        let g0 = col >> 2;
        let s0 = gather_siblings(&self.level0[4 * g0..4 * g0 + 4], p0 as usize);

        let p1 = (g0 & 3) as u8;
        let g1 = g0 >> 2;
        let s1 = gather_siblings(&self.level1[4 * g1..4 * g1 + 4], p1 as usize);

        let p2 = (g1 & 3) as u8;
        let s2 = gather_siblings(&self.level2[0..4], p2 as usize);

        Some(ColumnRevealPacket {
            col,
            tiles: col_tiles,
            path: [
                QuadMerkleStep { pos: p0, siblings: s0 },
                QuadMerkleStep { pos: p1, siblings: s1 },
                QuadMerkleStep { pos: p2, siblings: s2 },
            ],
        })
    }
}

fn gather_siblings(group: &[[u8; 32]], pos: usize) -> [[u8; 32]; 3] {
    let mut out = [[0u8; 32]; 3];
    let mut k = 0;
    for i in 0..4 {
        if i != pos {
            out[k] = group[i];
            k += 1;
        }
    }
    out
}

/// Recompute the 4-ary `TurboSHAKE256` root from a `ColumnRevealPacket` and verify it against `expected_root`.
pub fn verify_column_reveal(expected_root: &[u8; 32], pkt: &ColumnRevealPacket) -> Result<[u8; 32], [u8; 32]> {
    if pkt.col >= GRID_W {
        return Err([0u8; 32]);
    }
    let mut cur = hash_column_leaf(pkt.col, &pkt.tiles);
    let mut idx = pkt.col;
    for (lvl, step) in pkt.path.iter().enumerate() {
        let expected_pos = (idx & 3) as u8;
        if step.pos != expected_pos || step.pos >= 4 {
            return Err([0u8; 32]);
        }
        let parent_idx = (idx >> 2) as u32;
        let mut children = [[0u8; 32]; 4];
        let mut s = 0usize;
        for slot in 0..4 {
            if slot == step.pos as usize {
                children[slot] = cur;
            } else {
                children[slot] = step.siblings[s];
                s += 1;
            }
        }
        cur = hash_quad_node((lvl + 1) as u8, parent_idx, &children);
        idx >>= 2;
    }
    if &cur == expected_root {
        Ok(cur)
    } else {
        Err(cur)
    }
}

/// Dungeon Keeper: holds the secret full tile array + 4-ary Merkle tree and enforces
/// frustum-horizon authorization on every column reveal (`[0 ..= player_col + VISION_RADIUS]`).
///
/// Note (`FD-08` / `FUNGUS-05`): when instantiated inside the player's browser WASM module, fog of
/// war provides honest-client presentation isolation and authenticates every revealed column
/// against `DungeonMerkleRoot`; adversarial fog withholding requires hosting `DungeonKeeper` on an
/// independent remote server outside the player's trust domain.
#[derive(Clone)]
pub struct DungeonKeeper {
    secret_tiles: [u8; GRID_CELLS],
    tree: DungeonMerkleTree,
}

impl core::fmt::Debug for DungeonKeeper {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("DungeonKeeper")
            .field("root", &self.tree.root)
            .field("secret_tiles", &"<redacted>")
            .finish()
    }
}

impl Drop for DungeonKeeper {
    fn drop(&mut self) {
        for slot in &mut self.secret_tiles {
            // SAFETY: valid writable reference to `u8`.
            unsafe { core::ptr::write_volatile(slot, 0) };
        }
        core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
    }
}

impl DungeonKeeper {
    pub fn new(grid: &DungeonGrid) -> Self {
        let tree = DungeonMerkleTree::build(&grid.tiles);
        Self { secret_tiles: grid.tiles, tree }
    }

    #[inline]
    pub fn root(&self) -> [u8; 32] {
        self.tree.root
    }

    /// Reveal column `col` strictly authorized against `(player_col, fog_enabled)` (`W5_04 #16`).
    pub fn reveal_column_authorized(
        &self,
        col: usize,
        player_col: usize,
        fog_enabled: bool,
    ) -> Result<ColumnRevealPacket, String> {
        if col >= GRID_W {
            return Err(format!("Column {col} out of bounds (GRID_W={GRID_W})"));
        }
        if fog_enabled {
            let max_allowed = player_col.saturating_add(VISION_RADIUS).min(GRID_W - 1);
            if col > max_allowed {
                return Err(format!(
                    "Fog-of-War authorization denied: col {col} exceeds frustum horizon {max_allowed}"
                ));
            }
        }
        self.tree
            .open_column(col, &self.secret_tiles)
            .ok_or_else(|| format!("Column {col} out of bounds"))
    }

    /// Deliberately forge a bait-and-switch packet for column `col` (flipping one tile without
    /// changing the committed `DungeonMerkleRoot`), used strictly for interactive Merkle verification
    /// demonstrations and negative tests.
    pub fn forge_tampered_reveal_within_frustum(
        &self,
        col: usize,
        player_col: usize,
    ) -> Option<ColumnRevealPacket> {
        let max_allowed = player_col.saturating_add(VISION_RADIUS).min(GRID_W - 1);
        let safe_col = col.min(max_allowed);
        let mut pkt = self.tree.open_column(safe_col, &self.secret_tiles)?;
        let r = 5;
        pkt.tiles[r] = if pkt.tiles[r] == TileKind::Obsidian.as_u8() {
            TileKind::Empty.as_u8()
        } else {
            TileKind::Obsidian.as_u8()
        };
        Some(pkt)
    }
}

/// Player's `FrustumMembrane` Fog-of-War state: strictly blinded to unrevealed columns and
/// only populates columns whose `TurboSHAKE256` 4-ary Merkle inclusion proof verifies against
/// `committed_root`!
#[derive(Clone, Debug)]
pub struct PlayerFrustumView {
    pub committed_root: [u8; 32],
    pub fog_enabled: bool,
    pub revealed_mask: u64,
    pub visible_tiles: [u8; GRID_CELLS],
    pub merkle_reveals_verified: u32,
    pub merkle_rejects: u32,
    pub last_verified_col: i32,
    pub last_proof_bytes: usize,
    pub last_alert: String,
}

impl PlayerFrustumView {
    pub fn new(committed_root: [u8; 32], fog_enabled: bool) -> Self {
        Self {
            committed_root,
            fog_enabled,
            revealed_mask: 0,
            visible_tiles: [0u8; GRID_CELLS],
            merkle_reveals_verified: 0,
            merkle_rejects: 0,
            last_verified_col: -1,
            last_proof_bytes: 0,
            last_alert: String::new(),
        }
    }

    #[inline]
    pub fn is_revealed(&self, col: usize) -> bool {
        col < GRID_W && ((self.revealed_mask >> col) & 1) != 0
    }

    pub fn revealed_count(&self) -> u32 {
        self.revealed_mask.count_ones()
    }

    /// Verify and accept a Keeper column reveal packet, enforcing BOTH frustum-horizon authorization
    /// (when `fog_enabled`) AND 4-ary `TurboSHAKE256` Merkle root inclusion (`W5_04 #16`).
    pub fn accept_reveal_for_player(
        &mut self,
        pkt: &ColumnRevealPacket,
        player_col: usize,
    ) -> Result<(), String> {
        if pkt.col >= GRID_W {
            self.merkle_rejects += 1;
            return Err(format!("Reveal column {} out of bounds", pkt.col));
        }
        if self.fog_enabled {
            let max_allowed = player_col.saturating_add(VISION_RADIUS).min(GRID_W - 1);
            if pkt.col > max_allowed {
                self.merkle_rejects += 1;
                let msg = format!(
                    "FRUSTUM HORIZON VIOLATION: col {} exceeds authorized horizon {}",
                    pkt.col, max_allowed
                );
                self.last_alert = msg.clone();
                return Err(msg);
            }
        }
        match verify_column_reveal(&self.committed_root, pkt) {
            Ok(_) => {
                let base = pkt.col * GRID_H;
                self.visible_tiles[base..base + GRID_H].copy_from_slice(&pkt.tiles);
                self.revealed_mask |= 1u64 << pkt.col;
                self.merkle_reveals_verified += 1;
                self.last_verified_col = pkt.col as i32;
                // 12 B column tiles + 3 levels * (1 B pos + 3 * 32 B siblings) = 303 B
                self.last_proof_bytes = GRID_H + MERKLE_DEPTH * (1 + 3 * 32);
                Ok(())
            }
            Err(got_root) => {
                self.merkle_rejects += 1;
                let msg = format!(
                    "KEEPER BAIT-AND-SWITCH REJECTED at col {}: root {:02x}{:02x}{:02x}{:02x} != {:02x}{:02x}{:02x}{:02x}",
                    pkt.col,
                    got_root[0], got_root[1], got_root[2], got_root[3],
                    self.committed_root[0], self.committed_root[1], self.committed_root[2], self.committed_root[3],
                );
                self.last_alert = msg.clone();
                Err(msg)
            }
        }
    }

    /// Reveal all unrevealed columns in `[0 ..= min(GRID_W - 1, player_col + VISION_RADIUS)]`
    /// (or all 64 columns when Fog-of-War is off) via verified 4-ary Merkle inclusion proofs!
    pub fn sync_frustum(&mut self, keeper: &DungeonKeeper, player_col: usize) -> Result<u32, String> {
        let max_col = if self.fog_enabled {
            (player_col + VISION_RADIUS).min(GRID_W - 1)
        } else {
            GRID_W - 1
        };
        let mut newly_revealed = 0u32;
        for c in 0..=max_col {
            if !self.is_revealed(c) {
                let pkt = keeper.reveal_column_authorized(c, player_col, self.fog_enabled)?;
                self.accept_reveal_for_player(&pkt, player_col)?;
                newly_revealed += 1;
            }
        }
        Ok(newly_revealed)
    }
}

// Strict canonical URL-safe unpadded Base64 encoder/decoder (`W5_04 #17`).
const B64_TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";

pub fn base64_url_encode(input: &[u8]) -> String {
    let mut out = String::with_capacity(input.len().div_ceil(3) * 4);
    let mut i = 0;
    while i + 3 <= input.len() {
        let n = ((input[i] as u32) << 16) | ((input[i + 1] as u32) << 8) | (input[i + 2] as u32);
        out.push(B64_TABLE[((n >> 18) & 63) as usize] as char);
        out.push(B64_TABLE[((n >> 12) & 63) as usize] as char);
        out.push(B64_TABLE[((n >> 6) & 63) as usize] as char);
        out.push(B64_TABLE[(n & 63) as usize] as char);
        i += 3;
    }
    let rem = input.len() - i;
    if rem == 1 {
        let n = (input[i] as u32) << 16;
        out.push(B64_TABLE[((n >> 18) & 63) as usize] as char);
        out.push(B64_TABLE[((n >> 12) & 63) as usize] as char);
    } else if rem == 2 {
        let n = ((input[i] as u32) << 16) | ((input[i + 1] as u32) << 8);
        out.push(B64_TABLE[((n >> 18) & 63) as usize] as char);
        out.push(B64_TABLE[((n >> 12) & 63) as usize] as char);
        out.push(B64_TABLE[((n >> 6) & 63) as usize] as char);
    }
    out
}

#[inline]
fn decode_b64_url_char(b: u8) -> Result<u8, String> {
    match b {
        b'A'..=b'Z' => Ok(b - b'A'),
        b'a'..=b'z' => Ok(b - b'a' + 26),
        b'0'..=b'9' => Ok(b - b'0' + 52),
        b'-' => Ok(62),
        b'_' => Ok(63),
        _ => Err(format!("Non-canonical base64url character 0x{b:02x}")),
    }
}

/// Zero-allocation strict unpadded URL-safe Base64 decoder for exactly `512` chars -> `384` bytes.
pub fn base64_url_decode_exact_384(input: &str) -> Result<[u8; GRID_CELLS / 2], String> {
    let bytes = input.as_bytes();
    if bytes.len() != FD1_ENCODED_LEN {
        return Err(format!(
            "Expected exactly {FD1_ENCODED_LEN} canonical base64url chars, got {}",
            bytes.len()
        ));
    }
    let mut out = [0u8; GRID_CELLS / 2];
    let mut i = 0usize;
    let mut o = 0usize;
    while i < FD1_ENCODED_LEN {
        let v0 = decode_b64_url_char(bytes[i])? as u32;
        let v1 = decode_b64_url_char(bytes[i + 1])? as u32;
        let v2 = decode_b64_url_char(bytes[i + 2])? as u32;
        let v3 = decode_b64_url_char(bytes[i + 3])? as u32;
        let n = (v0 << 18) | (v1 << 12) | (v2 << 6) | v3;
        out[o] = (n >> 16) as u8;
        out[o + 1] = ((n >> 8) & 0xFF) as u8;
        out[o + 2] = (n & 0xFF) as u8;
        i += 4;
        o += 3;
    }
    Ok(out)
}
