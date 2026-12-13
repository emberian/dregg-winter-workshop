//! Flappy DREGGon — Deterministic `60 Hz` Q16.16 Rust-WASM Game Engine, Dungeon Mapmaker,
//! `FrustumMembrane` 4-ary `TurboSHAKE256` Fog-of-War Keeper, Causal `Rmfe96_320` Silent-VOLE
//! Witness Streamer, and Post-Quantum `MicroVoleith` Run Prover with `DRGPOOL5` Bounty Binding.
#![deny(warnings)]

pub mod causal_vole;
pub mod dungeon;
pub mod physics;
pub mod run_proof;

#[cfg(target_arch = "wasm32")]
fn wasm_reject_implicit_getrandom(_dest: &mut [u8]) -> Result<(), getrandom::Error> {
    // All Flappy DREGGon WASM entrypoints receive explicit WebCrypto entropy (`seed_ptr`).
    Err(getrandom::Error::UNSUPPORTED)
}

#[cfg(target_arch = "wasm32")]
getrandom::register_custom_getrandom!(wasm_reject_implicit_getrandom);

use std::cell::RefCell;

use dsig_slab::micro_voleith::MicroVoleithProfile;

use crate::causal_vole::{CausalRunSession, CausalTickStats};
use crate::dungeon::{
    DungeonGrid, DungeonKeeper, GRID_CELLS, GRID_H, GRID_W, PlayerFrustumView, TileKind,
    VISION_RADIUS, builtin_dungeon,
};
use crate::physics::{ASH_COLLAPSE_TICKS, PhysicsState, RunStatus, TickTransition};
use crate::run_proof::{
    BountyEscrowConfig, RunSealInput, SealedRunProof, seal_run_proof, verify_sealed_run_proof,
};

struct GameEngine {
    /// Editable dungeon grid (used by Mapmaker & cloned into `DungeonKeeper` when a run starts).
    editor_grid: DungeonGrid,
    /// Active run's immutable grid copy for deterministic Q16.16 physics.
    run_grid: DungeonGrid,
    /// Secret-holding Keeper serving authenticated 4-ary TurboSHAKE256 Merkle column proofs.
    keeper: DungeonKeeper,
    /// Player's Fog-of-War `FrustumMembrane` view (only populated after Merkle verification!).
    frustum: PlayerFrustumView,
    /// Deterministic Q16.16 fixed-point physics state (`0` floats).
    physics: PhysicsState,
    /// Last tick's deterministic transition waiting for causal VOLE witnessing.
    pending_transition: Option<TickTransition>,
    /// Live per-frame `StreamingVoleProver` + `StreamingVoleVerifier` (`GF(2^320)` QuickSilver).
    causal_vole: CausalRunSession,
    /// Most recent causal tick stats.
    last_vole_stats: CausalTickStats,
    /// Active `DRGPOOL5` Shielded Bounty Pot configuration.
    bounty: BountyEscrowConfig,
    /// Private per-run prover secret (seeded from WebCrypto on run start).
    run_secret: [u8; 32],
    /// Most recently sealed post-quantum `MicroVoleith` run proof.
    sealed_proof: Option<SealedRunProof>,
    /// Current built-in preset ID (`0`, `1`, `2`, or `99` for custom).
    preset_id: u32,
}

impl GameEngine {
    fn new_with_grid(
        grid: DungeonGrid,
        preset_id: u32,
        fog_enabled: bool,
        bounty_enabled: bool,
        bounty_amount: u64,
        seed32: [u8; 32],
    ) -> Self {
        let keeper = DungeonKeeper::new(&grid);
        let root = keeper.root();
        let mut frustum = PlayerFrustumView::new(root, fog_enabled);
        let physics = PhysicsState::new(&root);
        let _ = frustum.sync_frustum(&keeper, physics.player_col());

        let mut session_id = [0u8; 32];
        for i in 0..32 {
            session_id[i] = root[i] ^ seed32[i].wrapping_add(0xA5);
        }
        let mut run_secret = [0u8; 32];
        for i in 0..32 {
            run_secret[i] = seed32[i] ^ 0x5C;
        }
        let causal_vole = CausalRunSession::new(session_id, root, seed32);
        let bounty = BountyEscrowConfig::for_dungeon(&root, bounty_amount, bounty_enabled);

        Self {
            editor_grid: grid.clone(),
            run_grid: grid,
            keeper,
            frustum,
            physics,
            pending_transition: None,
            causal_vole,
            last_vole_stats: CausalTickStats::default(),
            bounty,
            run_secret,
            sealed_proof: None,
            preset_id,
        }
    }

    fn restart_from_editor(&mut self, fog_enabled: bool, seed32: [u8; 32]) {
        let grid = self.editor_grid.clone();
        let keeper = DungeonKeeper::new(&grid);
        let root = keeper.root();
        let mut frustum = PlayerFrustumView::new(root, fog_enabled);
        let physics = PhysicsState::new(&root);
        let _ = frustum.sync_frustum(&keeper, physics.player_col());

        let mut session_id = [0u8; 32];
        for i in 0..32 {
            session_id[i] = root[i] ^ seed32[i].wrapping_add(0xA5);
        }
        let mut run_secret = [0u8; 32];
        for i in 0..32 {
            run_secret[i] = seed32[i] ^ 0x5C;
        }

        self.run_grid = grid;
        self.keeper = keeper;
        self.frustum = frustum;
        self.physics = physics;
        self.pending_transition = None;
        self.causal_vole = CausalRunSession::new(session_id, root, seed32);
        self.last_vole_stats = CausalTickStats::default();
        self.bounty = BountyEscrowConfig::for_dungeon(
            &root,
            self.bounty.bounty_amount,
            self.bounty.enabled,
        );
        self.run_secret = run_secret;
        self.sealed_proof = None;
    }

    fn step_physics(&mut self, flap: bool) -> bool {
        if let Some(tr) = self.physics.step(&self.run_grid, flap) {
            let _ = self.frustum.sync_frustum(&self.keeper, self.physics.player_col());
            self.pending_transition = Some(tr);
            true
        } else {
            self.pending_transition = None;
            false
        }
    }

    fn step_causal_vole(&mut self) -> Result<CausalTickStats, String> {
        let Some(tr) = self.pending_transition.take() else {
            return Ok(self.last_vole_stats);
        };
        let stats = self
            .causal_vole
            .prove_and_verify_tick(&tr)
            .map_err(|e| format!("Causal VOLE rejected tick {}: {e:?}", tr.tick))?;
        self.last_vole_stats = stats;
        Ok(stats)
    }

    fn hud_json(&self) -> String {
        let root_hex = hex_encode(&self.keeper.root());
        let editor_root_hex = hex_encode(&self.editor_grid.merkle_root());
        let tape_hex = hex_encode(&self.physics.input_tape_commit(&self.keeper.root()));
        let vole_root_hex = hex_encode(&self.causal_vole.current_root());
        let (_, bounty_app_tag, bounty_note_cm) = self.bounty.build_coreceipt(&self.keeper.root());
        let winner_hex = hex_encode(&self.bounty.winner_owner_root);
        let app_tag_hex = hex_encode(&bounty_app_tag);
        let note_cm_hex = hex_encode(&bounty_note_cm);
        let bm_tail = self.causal_vole.bitmap_tail();

        format!(
            concat!(
                "{{",
                "\"presetId\":{},",
                "\"dungeonName\":\"{}\",",
                "\"gridW\":{},\"gridH\":{},",
                "\"visionRadius\":{},\"ashCollapseTicks\":{},",
                "\"tick\":{},\"xQ16\":{},\"yQ16\":{},\"vyQ16\":{},",
                "\"playerCol\":{},\"status\":{},",
                "\"score\":{},\"crystals\":{},\"totalCrystals\":{},",
                "\"portalsUsed\":{},\"ashCollapsed\":{},\"events\":{},",
                "\"warpFromX\":{},\"warpFromY\":{},\"warpToX\":{},\"warpToY\":{},",
                "\"fogEnabled\":{},\"revealedMaskLo\":{},\"revealedMaskHi\":{},",
                "\"revealedCols\":{},\"merkleRevealsVerified\":{},\"merkleRejects\":{},",
                "\"lastVerifiedCol\":{},\"lastProofBytes\":{},\"fogAlert\":\"{}\",",
                "\"dungeonRoot\":\"{}\",\"editorRoot\":\"{}\",",
                "\"inputTapeCommit\":\"{}\",\"causalVoleRoot\":\"{}\",",
                "\"voleTicksVerified\":{},\"voleTotalGates\":{},\"voleLastPacketBytes\":{},",
                "\"bitmapHighWater\":{},\"bitmapTail0\":\"{:016x}\",\"ringSwaps\":{},",
                "\"bountyEnabled\":{},\"bountyAmount\":{},",
                "\"winnerOwnerRoot\":\"{}\",\"bountyAppTag\":\"{}\",\"bountyNoteCommit\":\"{}\"",
                "}}"
            ),
            self.preset_id,
            json_escape(&self.run_grid.name),
            GRID_W,
            GRID_H,
            VISION_RADIUS,
            ASH_COLLAPSE_TICKS,
            self.physics.tick,
            self.physics.x_q16,
            self.physics.y_q16,
            self.physics.vy_q16,
            self.physics.player_col(),
            self.physics.status as u8,
            self.physics.score,
            self.physics.crystals_collected,
            self.run_grid.crystal_count(),
            self.physics.portals_used,
            self.physics.ash_collapsed,
            self.physics.last_events,
            self.physics.last_warp_from.0,
            self.physics.last_warp_from.1,
            self.physics.last_warp_to.0,
            self.physics.last_warp_to.1,
            self.frustum.fog_enabled,
            (self.frustum.revealed_mask & 0xFFFF_FFFF) as u32,
            (self.frustum.revealed_mask >> 32) as u32,
            self.frustum.revealed_count(),
            self.frustum.merkle_reveals_verified,
            self.frustum.merkle_rejects,
            self.frustum.last_verified_col,
            self.frustum.last_proof_bytes,
            json_escape(&self.frustum.last_alert),
            root_hex,
            editor_root_hex,
            tape_hex,
            vole_root_hex,
            self.causal_vole.verifier.accepted_ticks(),
            self.causal_vole.total_gates_checked,
            self.causal_vole.last_packet_bytes,
            self.causal_vole.bitmap_high_water(),
            bm_tail[0],
            self.causal_vole.prover.ring_stats().buffer_swaps,
            self.bounty.enabled,
            self.bounty.bounty_amount,
            winner_hex,
            app_tag_hex,
            note_cm_hex,
        )
    }
}

thread_local! {
    static ENGINE: RefCell<Option<GameEngine>> = const { RefCell::new(None) };
    static RESULT_BUF: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

fn set_result(bytes: Vec<u8>) {
    RESULT_BUF.with(|b| *b.borrow_mut() = bytes);
}

fn with_engine<F: FnOnce(&mut GameEngine) -> Result<String, String>>(f: F) -> i32 {
    ENGINE.with(|cell| {
        let mut guard = cell.borrow_mut();
        let eng = guard.get_or_insert_with(|| {
            let g = builtin_dungeon(0);
            GameEngine::new_with_grid(g, 0, false, true, 250_000_000, [0x42u8; 32])
        });
        match f(eng) {
            Ok(s) => {
                set_result(s.into_bytes());
                0
            }
            Err(e) => {
                set_result(e.into_bytes());
                1
            }
        }
    })
}

fn read_seed32(ptr: *const u8) -> [u8; 32] {
    if ptr.is_null() {
        return [0x37u8; 32];
    }
    // SAFETY: host passes a valid 32-byte seed slice allocated via `fd_alloc`.
    let slice = unsafe { std::slice::from_raw_parts(ptr, 32) };
    let mut out = [0u8; 32];
    out.copy_from_slice(slice);
    out
}

fn hex_encode(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0F) as usize] as char);
    }
    out
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

// ================================================================================================
// Exported C-ABI Browser WASM Entrypoints
// ================================================================================================

#[unsafe(no_mangle)]
pub extern "C" fn fd_alloc(len: usize) -> *mut u8 {
    let mut buf = Vec::<u8>::with_capacity(len.max(1));
    let ptr = buf.as_mut_ptr();
    std::mem::forget(buf);
    ptr
}

/// # Safety
/// `ptr` must have been allocated by `fd_alloc(len)`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fd_free(ptr: *mut u8, len: usize) {
    // SAFETY: capacity matches `fd_alloc(len)`.
    drop(unsafe { Vec::from_raw_parts(ptr, 0, len.max(1)) });
}

#[unsafe(no_mangle)]
pub extern "C" fn fd_result_ptr() -> *const u8 {
    RESULT_BUF.with(|b| b.borrow().as_ptr())
}

#[unsafe(no_mangle)]
pub extern "C" fn fd_result_len() -> usize {
    RESULT_BUF.with(|b| b.borrow().len())
}

/// Load one of the 3 built-in handcrafted dungeons (`0`, `1`, `2`) and initialize a fresh run.
#[unsafe(no_mangle)]
pub extern "C" fn fd_load_builtin(
    preset_id: u32,
    fog_enabled: u32,
    bounty_enabled: u32,
    bounty_amount: u64,
    seed_ptr: *const u8,
) -> i32 {
    let seed = read_seed32(seed_ptr);
    let grid = builtin_dungeon(preset_id);
    let eng = GameEngine::new_with_grid(
        grid,
        preset_id,
        fog_enabled != 0,
        bounty_enabled != 0,
        bounty_amount,
        seed,
    );
    let json = eng.hud_json();
    ENGINE.with(|cell| *cell.borrow_mut() = Some(eng));
    set_result(json.into_bytes());
    0
}

/// Restart a fresh 60 Hz run on the current Mapmaker grid (1-click Test-Fly or quick restart!).
#[unsafe(no_mangle)]
pub extern "C" fn fd_restart_run(fog_enabled: u32, seed_ptr: *const u8) -> i32 {
    let seed = read_seed32(seed_ptr);
    with_engine(|eng| {
        eng.restart_from_editor(fog_enabled != 0, seed);
        Ok(eng.hud_json())
    })
}

/// Toggle Fog-of-War mode live or update Shielded Bounty Pot settings.
#[unsafe(no_mangle)]
pub extern "C" fn fd_set_bounty(enabled: u32, amount_micro_drg: u64) -> i32 {
    with_engine(|eng| {
        let root = eng.keeper.root();
        eng.bounty = BountyEscrowConfig::for_dungeon(&root, amount_micro_drg, enabled != 0);
        Ok(eng.hud_json())
    })
}

/// Step deterministic Q16.16 physics by 1 tick (`16.66 ms`) + sync Fog-of-War Merkle reveals.
/// Returns `1` if the tick advanced, `0` if run already ended (`Cleared` or `Dead`).
#[unsafe(no_mangle)]
pub extern "C" fn fd_step_physics(flap: u32) -> i32 {
    ENGINE.with(|cell| {
        let mut guard = cell.borrow_mut();
        let Some(eng) = guard.as_mut() else {
            return 0;
        };
        i32::from(eng.step_physics(flap != 0))
    })
}

/// Execute the real `Rmfe96_320` (`GF(2^320)`) causal Silent-VOLE prove + immediate verify
/// for the most recent physics tick. Zero string formatting — pure crypto hot path!
/// Returns `0` on verified accept, `1` on verification failure.
#[unsafe(no_mangle)]
pub extern "C" fn fd_step_causal_vole() -> i32 {
    ENGINE.with(|cell| {
        let mut guard = cell.borrow_mut();
        let Some(eng) = guard.as_mut() else {
            return 1;
        };
        match eng.step_causal_vole() {
            Ok(_) => 0,
            Err(msg) => {
                set_result(msg.into_bytes());
                1
            }
        }
    })
}

/// Fetch full live HUD & cryptographic telemetry JSON snapshot.
#[unsafe(no_mangle)]
pub extern "C" fn fd_get_hud_json() -> i32 {
    with_engine(|eng| Ok(eng.hud_json()))
}

/// Copy `768` visible tile bytes (`PlayerFrustumView.visible_tiles`) into `RESULT_BUF`.
/// Strictly enforces Fog-of-War: unrevealed columns are never exposed to the canvas renderer!
#[unsafe(no_mangle)]
pub extern "C" fn fd_read_visible_tiles() -> i32 {
    ENGINE.with(|cell| {
        let guard = cell.borrow();
        let Some(eng) = guard.as_ref() else {
            return 1;
        };
        set_result(eng.frustum.visible_tiles.to_vec());
        0
    })
}

/// Copy `768` Mapmaker editor tile bytes into `RESULT_BUF`.
#[unsafe(no_mangle)]
pub extern "C" fn fd_read_editor_tiles() -> i32 {
    ENGINE.with(|cell| {
        let guard = cell.borrow();
        let Some(eng) = guard.as_ref() else {
            return 1;
        };
        set_result(eng.editor_grid.tiles.to_vec());
        0
    })
}

/// Copy `768` ash crumble timer bytes (clamped to `u8`, `0..=ASH_COLLAPSE_TICKS`) into `RESULT_BUF`.
#[unsafe(no_mangle)]
pub extern "C" fn fd_read_ash_timers() -> i32 {
    ENGINE.with(|cell| {
        let guard = cell.borrow();
        let Some(eng) = guard.as_ref() else {
            return 1;
        };
        let bytes: Vec<u8> = eng.physics.ash_timers.iter().map(|&t| t.min(255) as u8).collect();
        set_result(bytes);
        0
    })
}

/// Copy `96` bytes (`12` `u64`s = `768` bits) of collected crystal flags into `RESULT_BUF`.
#[unsafe(no_mangle)]
pub extern "C" fn fd_read_collected_crystals() -> i32 {
    ENGINE.with(|cell| {
        let guard = cell.borrow();
        let Some(eng) = guard.as_ref() else {
            return 1;
        };
        let mut bytes = Vec::with_capacity(GRID_CELLS / 8);
        for &w in &eng.physics.collected_crystals {
            bytes.extend_from_slice(&w.to_le_bytes());
        }
        set_result(bytes);
        0
    })
}

/// Paint one tile `(col, row)` in the Mapmaker and recompute `editorRoot` live!
#[unsafe(no_mangle)]
pub extern "C" fn fd_mapmaker_set_tile(col: u32, row: u32, tile_kind: u32) -> i32 {
    with_engine(|eng| {
        let c = col as usize;
        let r = row as usize;
        if c >= GRID_W || r >= GRID_H {
            return Err("Out of bounds tile coordinate".into());
        }
        let kind = TileKind::from_u8(tile_kind as u8);
        // Keep unique Portal exit markers clean when painting PortalAOut / PortalBOut
        if kind == TileKind::PortalAOut || kind == TileKind::PortalBOut {
            for cc in 0..GRID_W {
                for rr in 0..GRID_H {
                    if eng.editor_grid.get(cc, rr) == kind {
                        eng.editor_grid.set(cc, rr, TileKind::Empty);
                    }
                }
            }
        }
        eng.editor_grid.set(c, r, kind);
        eng.preset_id = 99;
        let editor_root = hex_encode(&eng.editor_grid.merkle_root());
        let code = eng.editor_grid.encode_compact();
        Ok(format!(
            "{{\"editorRoot\":\"{editor_root}\",\"levelCode\":\"{code}\",\"crystals\":{}}}",
            eng.editor_grid.crystal_count()
        ))
    })
}

/// Clear the Mapmaker canvas back to empty border crust + Exit Gate.
#[unsafe(no_mangle)]
pub extern "C" fn fd_mapmaker_clear() -> i32 {
    with_engine(|eng| {
        let mut g = DungeonGrid::empty("Custom Dungeon");
        g.add_border_crust();
        g.fill_col(60, 2, 9, TileKind::ExitGate);
        g.fill_col(61, 2, 9, TileKind::ExitGate);
        eng.editor_grid = g;
        eng.preset_id = 99;
        let editor_root = hex_encode(&eng.editor_grid.merkle_root());
        let code = eng.editor_grid.encode_compact();
        Ok(format!(
            "{{\"editorRoot\":\"{editor_root}\",\"levelCode\":\"{code}\",\"crystals\":0}}"
        ))
    })
}

/// Export the current Mapmaker dungeon as compact shareable `FD1:...` code + JSON metadata.
#[unsafe(no_mangle)]
pub extern "C" fn fd_export_level_code() -> i32 {
    with_engine(|eng| {
        let root = hex_encode(&eng.editor_grid.merkle_root());
        let code = eng.editor_grid.encode_compact();
        Ok(format!(
            "{{\"name\":\"{}\",\"editorRoot\":\"{root}\",\"levelCode\":\"{code}\",\"crystals\":{}}}",
            json_escape(&eng.editor_grid.name),
            eng.editor_grid.crystal_count()
        ))
    })
}

/// Import a compact `FD1:...` shareable level code into the Mapmaker and active run.
///
/// # Safety
/// `ptr..ptr+len` must point to readable UTF-8 bytes allocated via `fd_alloc`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fd_import_level_code(
    ptr: *const u8,
    len: usize,
    fog_enabled: u32,
    seed_ptr: *const u8,
) -> i32 {
    let seed = read_seed32(seed_ptr);
    let raw = unsafe { std::slice::from_raw_parts(ptr, len) };
    let Ok(code) = std::str::from_utf8(raw) else {
        set_result(b"Level code must be valid UTF-8".to_vec());
        return 1;
    };
    with_engine(|eng| {
        let grid = DungeonGrid::decode_compact(code, "Imported Dungeon")?;
        eng.editor_grid = grid;
        eng.preset_id = 99;
        eng.restart_from_editor(fog_enabled != 0, seed);
        Ok(eng.hud_json())
    })
}

/// Interactive Fog-of-War security test: Dungeon Keeper attempts a bait-and-switch mutation on
/// an upcoming column without updating `DungeonMerkleRoot`; Player's `FrustumMembrane` MUST reject!
#[unsafe(no_mangle)]
pub extern "C" fn fd_test_keeper_cheat() -> i32 {
    with_engine(|eng| {
        let target_col = (eng.physics.player_col() + VISION_RADIUS + 2).min(GRID_W - 1);
        let pkt = eng
            .keeper
            .forge_tampered_reveal(target_col)
            .ok_or("No column available")?;
        match eng.frustum.accept_reveal(&pkt) {
            Ok(()) => Err("BUG: tampered Keeper column was unexpectedly accepted".into()),
            Err(reason) => Ok(format!(
                "{{\"rejected\":true,\"col\":{target_col},\"merkleRejects\":{},\"reason\":\"{}\"}}",
                eng.frustum.merkle_rejects,
                json_escape(&reason)
            )),
        }
    })
}

/// Interactive Causal VOLE soundness test: attempts to stream a forged `vy_next` physics tick
/// (ignoring gravity) and asserts `StreamingVoleVerifier` rejects it as `FaultyTick`!
#[unsafe(no_mangle)]
pub extern "C" fn fd_test_causal_vole_cheat() -> i32 {
    with_engine(|eng| {
        let probe_tr = TickTransition {
            tick: eng.physics.tick,
            flap: 0,
            vy_prev: eng.physics.vy_q16,
            vy_base: eng.physics.vy_q16,
            delta_vy: 540,
            vy_next: eng.physics.vy_q16.wrapping_add(540),
            y_prev: eng.physics.y_q16,
            dy_applied: eng.physics.vy_q16.wrapping_add(540),
            y_next: eng.physics.y_q16.wrapping_add(eng.physics.vy_q16.wrapping_add(540)),
            x_prev: eng.physics.x_q16,
            dx_applied: 4369,
            x_next: eng.physics.x_q16.wrapping_add(4369),
            score_prev: eng.physics.score,
            score_next: eng.physics.score,
            events: 0,
            status: eng.physics.status,
            state_digest: eng.physics.state_digest,
        };
        eng.causal_vole.probe_forged_tick_rejected(&probe_tr)?;
        Ok("{\"rejected\":true,\"error\":\"FaultyTick (GF(2^320) QuickSilver IT-MAC mismatch)\"}".into())
    })
}

/// Run real `MicroVoleithProver` (`profile_id`: `0 = Fast128`, `1 = Compact128`, `2 = Qrom128`)
/// to seal the current run + `DRGPOOL5` bounty binding, immediately verify it in WASM, and
/// return full proof telemetry JSON!
#[unsafe(no_mangle)]
pub extern "C" fn fd_seal_run_proof(profile_id: u32, seed_ptr: *const u8) -> i32 {
    let seed = read_seed32(seed_ptr);
    let profile = MicroVoleithProfile::from_id(profile_id as u8).unwrap_or(MicroVoleithProfile::Fast128);
    with_engine(|eng| {
        let dungeon_root = eng.keeper.root();
        let input_tape_commit = eng.physics.input_tape_commit(&dungeon_root);
        let input = RunSealInput {
            dungeon_merkle_root: dungeon_root,
            input_tape_commit,
            causal_vole_root: eng.causal_vole.current_root(),
            bitmap_high_water: eng.causal_vole.bitmap_high_water(),
            bitmap_tail: eng.causal_vole.bitmap_tail(),
            final_score: eng.physics.score,
            ticks: eng.physics.tick,
            crystals: eng.physics.crystals_collected,
            portals: eng.physics.portals_used,
            cleared: eng.physics.status == RunStatus::Cleared,
            bounty: eng.bounty.clone(),
            prover_secret: eng.run_secret,
        };
        let sealed = seal_run_proof(profile, &input, seed)
            .map_err(|e| format!("MicroVoleith prove error: {e:?}"))?;
        let verify_ok = verify_sealed_run_proof(&sealed, None).is_ok();
        if !verify_ok {
            return Err("Sealed MicroVoleith proof failed local self-verification".into());
        }

        let json = format!(
            concat!(
                "{{",
                "\"profile\":\"{:?}\",",
                "\"proofBytes\":{},",
                "\"verified\":{},",
                "\"qromBits\":{:.1},",
                "\"rbrBits\":[{:.1},{:.1},{:.1}],",
                "\"finalScore\":{},",
                "\"ticks\":{},",
                "\"cleared\":{},",
                "\"bountyEnabled\":{},",
                "\"bountyClaimable\":{},",
                "\"bountyAmount\":{},",
                "\"dungeonRoot\":\"{}\",",
                "\"inputTapeCommit\":\"{}\",",
                "\"causalVoleRoot\":\"{}\",",
                "\"bountyAppTag\":\"{}\",",
                "\"bountyNoteCommit\":\"{}\",",
                "\"winnerOwnerRoot\":\"{}\",",
                "\"attestationDigest\":\"{}\",",
                "\"proofHeadHex\":\"{}\"",
                "}}"
            ),
            sealed.profile,
            sealed.proof_bytes.len(),
            verify_ok,
            sealed.qrom_security_bits,
            sealed.rbr_bits[0],
            sealed.rbr_bits[1],
            sealed.rbr_bits[2],
            sealed.final_score,
            sealed.ticks,
            sealed.cleared,
            sealed.bounty_enabled,
            sealed.bounty_claimable,
            sealed.bounty_amount,
            hex_encode(&sealed.dungeon_merkle_root),
            hex_encode(&sealed.input_tape_commit),
            hex_encode(&sealed.causal_vole_root),
            hex_encode(&sealed.bounty_app_tag),
            hex_encode(&sealed.bounty_note_commitment),
            hex_encode(&sealed.winner_owner_root),
            hex_encode(&sealed.run_attestation_digest),
            hex_encode(&sealed.proof_bytes[..sealed.proof_bytes.len().min(32)]),
        );
        eng.sealed_proof = Some(sealed);
        Ok(json)
    })
}

/// Re-verify the most recently sealed `MicroVoleithProof` with genuine public I/O (separate
/// call so browser JS can time pure WASM `Verify ms` cleanly!).
#[unsafe(no_mangle)]
pub extern "C" fn fd_verify_sealed_proof() -> i32 {
    with_engine(|eng| {
        let Some(sealed) = eng.sealed_proof.as_ref() else {
            return Err("No sealed proof yet — click Seal Post-Quantum Run Proof first".into());
        };
        match verify_sealed_run_proof(sealed, None) {
            Ok(()) => Ok(format!(
                "{{\"verified\":true,\"proofBytes\":{},\"score\":{}}}",
                sealed.proof_bytes.len(),
                sealed.final_score
            )),
            Err(e) => Err(format!("Verification failed: {e:?}")),
        }
    })
}

/// Live DevTools Tamper Test: re-runs `MicroVoleithProver::verify_word_system` on the exact
/// sealed proof bytes while substituting `final_score = tampered_score` (e.g. `9999`) into
/// `pub_io` and `statement` — MUST be cryptographically REJECTED!
#[unsafe(no_mangle)]
pub extern "C" fn fd_verify_tampered_score(tampered_score: u32) -> i32 {
    with_engine(|eng| {
        let Some(sealed) = eng.sealed_proof.as_ref() else {
            return Err("No sealed proof yet — click Seal Post-Quantum Run Proof first".into());
        };
        let attack_score = if tampered_score == sealed.final_score {
            tampered_score.wrapping_add(1)
        } else {
            tampered_score
        };
        match verify_sealed_run_proof(sealed, Some(attack_score)) {
            Ok(()) => Err("CRITICAL: tampered score unexpectedly passed verification!".into()),
            Err(e) => Ok(format!(
                "{{\"rejected\":true,\"originalScore\":{},\"tamperedScore\":{},\"verifierError\":\"{:?}\"}}",
                sealed.final_score, attack_score, e
            )),
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    /// Smart deterministic autopilot used in tests to prove all 3 built-in handcrafted dungeons
    /// are genuinely flyable & solvable to `RunStatus::Cleared` while exercising every tile type!
    fn autopilot_clear_dungeon(preset_id: u32, fog_enabled: bool) -> GameEngine {
        let grid = builtin_dungeon(preset_id);
        let mut eng = GameEngine::new_with_grid(grid, preset_id, fog_enabled, true, 250_000_000, [0x77; 32]);

        for _ in 0..1600 {
            if eng.physics.status != RunStatus::Running {
                break;
            }
            // Look ahead 1..6 columns for safe gap center (treating ExitGate & PortalIn as high-value targets).
            let cur_col = eng.physics.player_col();
            let mut target_row_q16 = (6 << 16) + (1 << 15);
            'scan: for dc in 0..=6 {
                let c = (cur_col + dc).min(GRID_W - 1);
                // Prefer portals in front of solid obsidian walls!
                let mut portal_rows = Vec::new();
                for r in 1..GRID_H - 1 {
                    let t = eng.run_grid.get(c, r);
                    if t == TileKind::PortalAIn || t == TileKind::PortalBIn {
                        portal_rows.push(r);
                    }
                }
                if !portal_rows.is_empty() {
                    let mid = portal_rows[portal_rows.len() / 2];
                    target_row_q16 = ((mid as i32) << 16) + (1 << 15);
                    break 'scan;
                }
                // Check if column has obsidian obstacle; aim for midpoint of open gap!
                let mut open_rows = Vec::new();
                let mut has_obs = false;
                for r in 1..GRID_H - 1 {
                    let t = eng.run_grid.get(c, r);
                    if t == TileKind::Obsidian {
                        has_obs = true;
                    } else if t != TileKind::CrumblingAsh || eng.physics.is_ash_collapsed(c, r) || dc >= 2 {
                        open_rows.push(r);
                    }
                }
                if has_obs && !open_rows.is_empty() {
                    let mid = open_rows[open_rows.len() / 2];
                    target_row_q16 = ((mid as i32) << 16) + (1 << 15);
                    break 'scan;
                }
            }
            // Clamp target safely inside ceiling/floor borders and avoid flapping while already rising!
            target_row_q16 = target_row_q16.clamp((2 << 16) + (1 << 15), (9 << 16) + (1 << 15));
            let predicted_y = eng.physics.y_q16 + eng.physics.vy_q16 * 5;
            let flap = eng.physics.y_q16 > (2 << 16) + (1 << 15)
                && eng.physics.vy_q16 > -2_500
                && predicted_y > target_row_q16;
            assert!(eng.step_physics(flap));
            eng.step_causal_vole().expect("causal VOLE must accept every honest tick");
        }
        eng
    }

    #[test]
    fn all_three_builtin_dungeons_are_solvable_with_causal_vole_and_fog() {
        for preset in 0..3 {
            let eng = autopilot_clear_dungeon(preset, true);
            assert_eq!(
                eng.physics.status,
                RunStatus::Cleared,
                "Dungeon preset {preset} ({}) failed to clear (col={}, y={:.2}, tick={})",
                eng.run_grid.name,
                eng.physics.player_col(),
                eng.physics.y_q16 as f64 / 65536.0,
                eng.physics.tick,
            );
            assert!(eng.physics.portals_used >= 1, "Preset {preset} should exercise DRGLINK portals");
            assert!(eng.physics.ash_collapsed >= 1, "Preset {preset} should exercise Crumbling Ash collapse");
            assert!(eng.frustum.merkle_reveals_verified >= 50, "Fog-of-War must verify column Merkle proofs");
            assert_eq!(eng.frustum.merkle_rejects, 0);
            assert_eq!(eng.causal_vole.verifier.accepted_ticks(), eng.physics.tick);
        }
    }

    #[test]
    fn fog_of_war_keeper_bait_and_switch_rejected() {
        let grid = builtin_dungeon(2);
        let keeper = DungeonKeeper::new(&grid);
        let mut frustum = PlayerFrustumView::new(keeper.root(), true);
        frustum.sync_frustum(&keeper, 2).expect("initial frustum valid");
        assert!(frustum.is_revealed(2 + VISION_RADIUS));
        assert!(!frustum.is_revealed(2 + VISION_RADIUS + 1));

        let forged = keeper.forge_tampered_reveal(20).unwrap();
        let err = frustum.accept_reveal(&forged).expect_err("forged tile must fail 4-ary Merkle check");
        assert!(err.contains("KEEPER BAIT-AND-SWITCH REJECTED"));
        assert_eq!(frustum.merkle_rejects, 1);
        assert!(!frustum.is_revealed(20));
    }

    #[test]
    fn level_codec_roundtrip_preserves_merkle_root() {
        for preset in 0..3 {
            let g = builtin_dungeon(preset);
            let code = g.encode_compact();
            let decoded = DungeonGrid::decode_compact(&code, &g.name).expect("decode ok");
            assert_eq!(g.tiles, decoded.tiles);
            assert_eq!(g.merkle_root(), decoded.merkle_root());
        }
    }

    #[test]
    fn causal_vole_catches_forged_physics_and_meets_latency_budget() {
        let grid = builtin_dungeon(0);
        let mut eng = GameEngine::new_with_grid(grid, 0, false, true, 250_000_000, [0x11; 32]);
        let mut total_ns = 0u128;
        let ticks = 120u64;
        for i in 0..ticks {
            let flap = i % 14 == 0;
            if !eng.step_physics(flap) {
                break;
            }
            let t0 = Instant::now();
            eng.step_causal_vole().expect("honest tick verifies");
            total_ns += t0.elapsed().as_nanos();
        }
        let avg_us = (total_ns as f64) / (eng.causal_vole.verifier.accepted_ticks() as f64) / 1000.0;
        eprintln!("[flappy-dreggon native] Causal VOLE avg: {avg_us:.2} us/frame");
        assert!(avg_us < 200.0, "Causal VOLE should be fast (got {avg_us:.2} us)");

        // Negative soundness check: forged vy_next rejected immediately!
        let bad_tr = TickTransition {
            tick: eng.physics.tick,
            flap: 0,
            vy_prev: 0,
            vy_base: 0,
            delta_vy: 540,
            vy_next: 540,
            y_prev: 6 << 16,
            dy_applied: 540,
            y_next: (6 << 16) + 540,
            x_prev: 4 << 16,
            dx_applied: 4369,
            x_next: (4 << 16) + 4369,
            score_prev: 0,
            score_next: 0,
            events: 0,
            status: RunStatus::Running,
            state_digest: [0x22; 32],
        };
        eng.causal_vole
            .probe_forged_tick_rejected(&bad_tr)
            .expect("forged tick must trigger FaultyTick");
    }

    #[test]
    fn micro_voleith_seal_verify_bounty_and_tamper_9999_rejected() {
        let eng = autopilot_clear_dungeon(0, true);
        assert_eq!(eng.physics.status, RunStatus::Cleared);

        let root = eng.keeper.root();
        let input = RunSealInput {
            dungeon_merkle_root: root,
            input_tape_commit: eng.physics.input_tape_commit(&root),
            causal_vole_root: eng.causal_vole.current_root(),
            bitmap_high_water: eng.causal_vole.bitmap_high_water(),
            bitmap_tail: eng.causal_vole.bitmap_tail(),
            final_score: eng.physics.score,
            ticks: eng.physics.tick,
            crystals: eng.physics.crystals_collected,
            portals: eng.physics.portals_used,
            cleared: true,
            bounty: eng.bounty.clone(),
            prover_secret: eng.run_secret,
        };

        for profile in [MicroVoleithProfile::Fast128, MicroVoleithProfile::Qrom128] {
            let t0 = Instant::now();
            let sealed = seal_run_proof(profile, &input, [0x99; 32]).expect("prove ok");
            let prove_ms = t0.elapsed().as_secs_f64() * 1000.0;

            let t1 = Instant::now();
            verify_sealed_run_proof(&sealed, None).expect("honest proof verifies");
            let verify_ms = t1.elapsed().as_secs_f64() * 1000.0;

            assert!(sealed.bounty_claimable, "Cleared run with bounty enabled must be claimable");
            assert!(sealed.proof_bytes.len() > 1000);

            // DevTools Tamper Test: score=9999 MUST be REJECTED!
            let tamper_err = verify_sealed_run_proof(&sealed, Some(9999))
                .expect_err("Tampered score=9999 MUST fail MicroVoleith verification");
            eprintln!(
                "[flappy-dreggon native] {profile:?}: {} B, prove={prove_ms:.2}ms, verify={verify_ms:.2}ms, qrom={:.1}b, tamper9999={tamper_err:?}",
                sealed.proof_bytes.len(),
                sealed.qrom_security_bits
            );
        }
    }
}
