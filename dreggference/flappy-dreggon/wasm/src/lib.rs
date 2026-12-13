//! Flappy DREGGon — Deterministic `60 Hz` Q16.16 Rust-WASM Game Engine, Dungeon Mapmaker,
//! `FrustumMembrane` 4-ary `TurboSHAKE256` Fog-of-War Keeper, Causal `Rmfe96_320` Silent-VOLE
//! Witness Streamer, and Law #1 Single-Source Lean-SLBC Post-Quantum `MicroVoleith` Run Prover
//! with `DRGPOOL5` Bounty Binding.
//!
//! Security boundary notes (`FD-08`, `FUNGUS-05`):
//! - Browser-local execution co-locates the player, physics, causal VOLE verifier, and Keeper for
//!   interactive demonstrations and latency benchmarking.
//! - Adversarial Fog-of-War withholding requires hosting `DungeonKeeper` outside the player's
//!   browser, and real bounty settlement MUST verify exported `FDRP0002` proofs on an independent
//!   relying party (such as `dreggfi-devnetd` `POST /v1/flappy/bounty`).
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

use dsig_field::keccak::TurboShake256;
use dsig_slab::micro_voleith::MicroVoleithProfile;

use crate::causal_vole::{CausalRunSession, CausalTickStats};
use crate::dungeon::{
    DungeonGrid, DungeonKeeper, GRID_CELLS, GRID_H, GRID_W, PlayerFrustumView, TS256_DOMAIN,
    TileKind, VISION_RADIUS, builtin_dungeon,
};
use crate::physics::{ASH_COLLAPSE_TICKS, PhysicsState, RunStatus, TickTransition};
use crate::run_proof::{
    BountyEscrowConfig, RunSealInput, SealedRunProof, compute_prover_pk_commit, seal_run_proof,
    verify_sealed_run_proof,
};

#[inline]
fn zeroize_bytes(buf: &mut [u8]) {
    for b in buf.iter_mut() {
        // SAFETY: valid writable reference to `u8`.
        unsafe { core::ptr::write_volatile(b, 0) };
    }
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

/// Independent one-way session key bundle derived via domain-separated `TurboSHAKE256` from
/// 32-byte WebCrypto entropy (`FD-02`, `FD-04`, `FD-07`, `SEC-01`).
struct DerivedSessionKeys {
    session_id: [u8; 32],
    vole_seed: [u8; 32],
    prover_secret: [u8; 32],
    creator_wallet_entropy: [u8; 32],
    winner_wallet_entropy: [u8; 32],
    escrow_nonce: [u8; 32],
    fill_secret: [u8; 32],
    note_salt: [u8; 24],
}

impl Drop for DerivedSessionKeys {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.vole_seed);
        zeroize_bytes(&mut self.prover_secret);
        zeroize_bytes(&mut self.creator_wallet_entropy);
        zeroize_bytes(&mut self.winner_wallet_entropy);
        zeroize_bytes(&mut self.fill_secret);
        zeroize_bytes(&mut self.note_salt);
    }
}

fn kdf32(domain: &[u8], dungeon_root: &[u8; 32], seed32: &[u8; 32]) -> [u8; 32] {
    let mut h = TurboShake256::new(TS256_DOMAIN);
    h.absorb(domain);
    h.absorb(dungeon_root);
    h.absorb(seed32);
    let mut out = [0u8; 32];
    h.squeeze(&mut out);
    out
}

/// Derive independent, non-invertible public `session_id` and private session secrets from
/// validated 32-byte CSPRNG entropy (`FD-02`, `FD-07`).
fn derive_session_keys(
    dungeon_root: &[u8; 32],
    seed32: &[u8; 32],
) -> Result<DerivedSessionKeys, String> {
    if *seed32 == [0u8; 32] {
        return Err("Entropy seed must be non-zero 32-byte WebCrypto CSPRNG output".into());
    }
    let session_id = kdf32(b"FLAPPY/SID/v1", dungeon_root, seed32);
    let vole_seed = kdf32(b"FLAPPY/VOLE_SEED/v1", dungeon_root, seed32);
    let prover_secret = kdf32(b"FLAPPY/PROVER_SECRET/v1", dungeon_root, seed32);
    let creator_wallet_entropy = kdf32(b"FLAPPY/CREATOR_WALLET/v1", dungeon_root, seed32);
    let winner_wallet_entropy = kdf32(b"FLAPPY/WINNER_WALLET/v1", dungeon_root, seed32);
    let escrow_nonce = kdf32(b"FLAPPY/ESCROW_NONCE/v1", dungeon_root, seed32);
    let fill_secret = kdf32(b"FLAPPY/FILL_SECRET/v1", dungeon_root, seed32);
    let mut salt_full = kdf32(b"FLAPPY/NOTE_SALT/v1", dungeon_root, seed32);
    let mut note_salt = [0u8; 24];
    note_salt.copy_from_slice(&salt_full[..24]);
    zeroize_bytes(&mut salt_full);
    Ok(DerivedSessionKeys {
        session_id,
        vole_seed,
        prover_secret,
        creator_wallet_entropy,
        winner_wallet_entropy,
        escrow_nonce,
        fill_secret,
        note_salt,
    })
}

struct GameEngine {
    /// Editable dungeon grid (used by Mapmaker & cloned into `DungeonKeeper` when a run starts).
    editor_grid: DungeonGrid,
    /// Active run's immutable grid copy for deterministic Q16.16 physics.
    run_grid: DungeonGrid,
    /// Secret-holding Keeper serving authorized 4-ary TurboSHAKE256 Merkle column proofs.
    keeper: DungeonKeeper,
    /// Player's Fog-of-War `FrustumMembrane` view (only populated after Merkle verification!).
    frustum: PlayerFrustumView,
    /// Deterministic Q16.16 fixed-point physics state (`0` floats).
    physics: PhysicsState,
    /// Last tick's deterministic transition waiting for causal VOLE witnessing (if split step used).
    pending_transition: Option<TickTransition>,
    /// Live per-frame `StreamingVoleProver` + `StreamingVoleVerifier` (`GF(2^320)` QuickSilver).
    causal_vole: CausalRunSession,
    /// Most recent causal tick stats.
    last_vole_stats: CausalTickStats,
    /// Active `DRGPOOL5` Shielded Bounty Pot configuration (locked at run genesis, `FD-04`).
    bounty: BountyEscrowConfig,
    /// Private per-run prover secret (seeded via one-way KDF from WebCrypto, zeroized on Drop).
    run_secret: [u8; 32],
    /// Public prover key commitment registered at run genesis (`FD-01`).
    prover_pk_commit: [u8; 32],
    /// Most recently sealed post-quantum `MicroVoleith` run proof.
    sealed_proof: Option<SealedRunProof>,
    /// Current built-in preset ID (`0`, `1`, `2`, or `99` for custom).
    preset_id: u32,
}

impl Drop for GameEngine {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.run_secret);
    }
}

impl GameEngine {
    fn new_with_grid(
        grid: DungeonGrid,
        preset_id: u32,
        fog_enabled: bool,
        bounty_enabled: bool,
        bounty_amount: u64,
        mut seed32: [u8; 32],
    ) -> Result<Self, String> {
        let keeper = DungeonKeeper::new(&grid);
        let root = keeper.root();
        let keys = derive_session_keys(&root, &seed32)?;
        zeroize_bytes(&mut seed32);

        let mut frustum = PlayerFrustumView::new(root, fog_enabled);
        let physics = PhysicsState::new(&root);
        frustum.sync_frustum(&keeper, physics.player_col())?;

        let causal_vole = CausalRunSession::new(keys.session_id, root, keys.vole_seed)
            .map_err(|e| format!("Causal VOLE init failed: {e:?}"))?;
        let bounty = BountyEscrowConfig::new_with_entropy(
            &root,
            bounty_amount,
            bounty_enabled,
            &keys.creator_wallet_entropy,
            &keys.winner_wallet_entropy,
            keys.escrow_nonce,
            keys.fill_secret,
            keys.note_salt,
        )
        .map_err(|e| format!("Invalid bounty config: {e:?}"))?;
        let prover_pk_commit = compute_prover_pk_commit(&keys.prover_secret, &root);

        Ok(Self {
            editor_grid: grid.clone(),
            run_grid: grid,
            keeper,
            frustum,
            physics,
            pending_transition: None,
            causal_vole,
            last_vole_stats: CausalTickStats::default(),
            bounty,
            run_secret: keys.prover_secret,
            prover_pk_commit,
            sealed_proof: None,
            preset_id,
        })
    }

    fn restart_from_editor(&mut self, fog_enabled: bool, mut seed32: [u8; 32]) -> Result<(), String> {
        let grid = self.editor_grid.clone();
        let keeper = DungeonKeeper::new(&grid);
        let root = keeper.root();
        let keys = derive_session_keys(&root, &seed32)?;
        zeroize_bytes(&mut seed32);

        let mut frustum = PlayerFrustumView::new(root, fog_enabled);
        let physics = PhysicsState::new(&root);
        frustum.sync_frustum(&keeper, physics.player_col())?;

        let causal_vole = CausalRunSession::new(keys.session_id, root, keys.vole_seed)
            .map_err(|e| format!("Causal VOLE init failed: {e:?}"))?;
        let bounty = BountyEscrowConfig::new_with_entropy(
            &root,
            self.bounty.bounty_amount,
            self.bounty.enabled,
            &keys.creator_wallet_entropy,
            &keys.winner_wallet_entropy,
            keys.escrow_nonce,
            keys.fill_secret,
            keys.note_salt,
        )
        .map_err(|e| format!("Invalid bounty config: {e:?}"))?;
        let prover_pk_commit = compute_prover_pk_commit(&keys.prover_secret, &root);

        zeroize_bytes(&mut self.run_secret);
        self.run_grid = grid;
        self.keeper = keeper;
        self.frustum = frustum;
        self.physics = physics;
        self.pending_transition = None;
        self.causal_vole = causal_vole;
        self.last_vole_stats = CausalTickStats::default();
        self.bounty = bounty;
        self.run_secret = keys.prover_secret;
        self.prover_pk_commit = prover_pk_commit;
        self.sealed_proof = None;
        Ok(())
    }

    /// Atomic lockstep transition: steps deterministic Q16.16 physics, syncs Fog-of-War frustum
    /// Merkle reveals, AND immediately proves+verifies the tick over `Rmfe96_320` causal VOLE
    /// (`FD-05` — impossible to skip or overwrite a tick!).
    fn step_physics_and_vole(&mut self, flap: bool) -> Result<bool, String> {
        if self.pending_transition.is_some() {
            return Err("Unverified pending physics transition must be verified first".into());
        }
        let Some(tr) = self.physics.step(&self.run_grid, flap) else {
            return Ok(false);
        };
        self.frustum.sync_frustum(&self.keeper, self.physics.player_col())?;
        let stats = self
            .causal_vole
            .prove_and_verify_tick(&tr)
            .map_err(|e| format!("Causal VOLE rejected tick {}: {e:?}", tr.tick))?;
        self.last_vole_stats = stats;
        Ok(true)
    }

    fn step_physics(&mut self, flap: bool) -> Result<bool, String> {
        if self.pending_transition.is_some() {
            return Err("Cannot step physics again while prior transition is unverified by causal VOLE".into());
        }
        if let Some(tr) = self.physics.step(&self.run_grid, flap) {
            self.frustum.sync_frustum(&self.keeper, self.physics.player_col())?;
            self.pending_transition = Some(tr);
            Ok(true)
        } else {
            Ok(false)
        }
    }

    fn step_causal_vole(&mut self) -> Result<CausalTickStats, String> {
        let Some(tr) = self.pending_transition.take() else {
            return Err("No pending physics transition to prove".into());
        };
        let stats = self
            .causal_vole
            .prove_and_verify_tick(&tr)
            .map_err(|e| format!("Causal VOLE rejected tick {}: {e:?}", tr.tick))?;
        self.last_vole_stats = stats;
        Ok(stats)
    }

    /// Enforce strict run/VOLE consistency before sealing (`FD-05`, `FD-01`).
    fn verify_ready_to_seal(&self) -> Result<(), String> {
        if self.pending_transition.is_some() {
            return Err("Cannot seal: an unverified physics tick is still pending causal VOLE".into());
        }
        let verified_ticks = self.causal_vole.verifier.accepted_ticks();
        if verified_ticks != self.physics.tick {
            return Err(format!(
                "Cannot seal: causal VOLE verified {} ticks != physics {} ticks",
                verified_ticks, self.physics.tick
            ));
        }
        if self.causal_vole.last_state_digest() != self.physics.state_digest {
            return Err("Cannot seal: causal VOLE state digest does not match physics state".into());
        }
        if self.causal_vole.verifier.current_root() != self.causal_vole.prover.current_root() {
            return Err("Cannot seal: prover and verifier causal VOLE roots diverge".into());
        }
        if self.physics.status == RunStatus::Cleared && self.physics.tick == 0 {
            return Err("Cannot seal: cleared run requires ticks > 0".into());
        }
        Ok(())
    }

    fn is_fog_active_play(&self) -> bool {
        self.frustum.fog_enabled && self.physics.status == RunStatus::Running && self.physics.tick > 0
    }

    fn hud_json(&self) -> String {
        let root_hex = hex_encode(&self.keeper.root());
        let editor_root_hex = hex_encode(&self.editor_grid.merkle_root());
        let tape_hex = hex_encode(&self.physics.input_tape_commit(&self.keeper.root()));
        let vole_root_hex = hex_encode(&self.causal_vole.current_root());
        let winner_hex = hex_encode(&self.bounty.winner_owner_root);
        let app_tag_hex = hex_encode(&self.bounty.bounty_app_tag);
        let note_cm_hex = hex_encode(&self.bounty.bounty_note_commitment);
        let pk_commit_hex = hex_encode(&self.prover_pk_commit);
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
                "\"voleFailures\":{},\"bitmapHighWater\":{},\"bitmapTail0\":\"{:016x}\",\"ringSwaps\":{},",
                "\"bountyEnabled\":{},\"bountyAmount\":{},\"bountyAmountStr\":\"{}\",",
                "\"winnerOwnerRoot\":\"{}\",\"bountyAppTag\":\"{}\",\"bountyNoteCommit\":\"{}\",",
                "\"proverPkCommit\":\"{}\"",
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
            self.causal_vole.verify_failures,
            self.causal_vole.bitmap_high_water(),
            bm_tail[0],
            self.causal_vole.prover.ring_stats().buffer_swaps,
            self.bounty.enabled,
            self.bounty.bounty_amount,
            self.bounty.bounty_amount,
            winner_hex,
            app_tag_hex,
            note_cm_hex,
            pk_commit_hex,
        )
    }
}

thread_local! {
    static ENGINE: RefCell<Option<GameEngine>> = const { RefCell::new(None) };
    static RESULT_BUF: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

fn set_result(bytes: Vec<u8>) {
    RESULT_BUF.with(|b| {
        let mut guard = b.borrow_mut();
        zeroize_bytes(&mut guard);
        *guard = bytes;
    });
}

/// Fail-closed engine access: NEVER lazily initializes an engine with a hardcoded fallback seed (`FD-07`).
fn with_engine<F: FnOnce(&mut GameEngine) -> Result<String, String>>(f: F) -> i32 {
    ENGINE.with(|cell| {
        let mut guard = cell.borrow_mut();
        let Some(eng) = guard.as_mut() else {
            set_result(
                b"Engine not initialized: call fd_load_builtin with 32-byte WebCrypto entropy first"
                    .to_vec(),
            );
            return 1;
        };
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

/// Strict 32-byte CSPRNG seed reader: fails closed on null pointers or all-zero entropy (`FD-07`).
fn read_seed32(ptr: *const u8) -> Result<[u8; 32], String> {
    if ptr.is_null() {
        return Err("Null entropy seed pointer rejected: WebCrypto 32-byte seed required".into());
    }
    // SAFETY: host passes a valid 32-byte seed slice allocated via `fd_alloc`.
    let slice = unsafe { std::slice::from_raw_parts(ptr, 32) };
    let mut out = [0u8; 32];
    out.copy_from_slice(slice);
    if out == [0u8; 32] {
        return Err("All-zero entropy seed rejected: WebCrypto CSPRNG entropy required".into());
    }
    Ok(out)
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
    let cap = len.max(1);
    // Zeroize caller buffers (including entropy seeds) before freeing (`SEC-01`).
    if !ptr.is_null() && len > 0 {
        // SAFETY: caller allocated `cap >= len` bytes via `fd_alloc`.
        let slice = unsafe { std::slice::from_raw_parts_mut(ptr, len) };
        zeroize_bytes(slice);
    }
    // SAFETY: capacity matches `fd_alloc(len)`.
    drop(unsafe { Vec::from_raw_parts(ptr, 0, cap) });
}

#[unsafe(no_mangle)]
pub extern "C" fn fd_result_ptr() -> *const u8 {
    RESULT_BUF.with(|b| b.borrow().as_ptr())
}

#[unsafe(no_mangle)]
pub extern "C" fn fd_result_len() -> usize {
    RESULT_BUF.with(|b| b.borrow().len())
}

/// Load one of the 3 built-in handcrafted dungeons (`0`, `1`, `2`) and initialize a fresh run
/// with mandatory 32-byte WebCrypto entropy (`FD-02`, `FD-07`).
#[unsafe(no_mangle)]
pub extern "C" fn fd_load_builtin(
    preset_id: u32,
    fog_enabled: u32,
    bounty_enabled: u32,
    bounty_amount: u64,
    seed_ptr: *const u8,
) -> i32 {
    let seed = match read_seed32(seed_ptr) {
        Ok(s) => s,
        Err(e) => {
            set_result(e.into_bytes());
            return 1;
        }
    };
    let grid = builtin_dungeon(preset_id);
    match GameEngine::new_with_grid(
        grid,
        preset_id,
        fog_enabled != 0,
        bounty_enabled != 0,
        bounty_amount,
        seed,
    ) {
        Ok(eng) => {
            let json = eng.hud_json();
            ENGINE.with(|cell| *cell.borrow_mut() = Some(eng));
            set_result(json.into_bytes());
            0
        }
        Err(e) => {
            set_result(e.into_bytes());
            1
        }
    }
}

/// Restart a fresh 60 Hz run on the current Mapmaker grid with mandatory WebCrypto entropy.
#[unsafe(no_mangle)]
pub extern "C" fn fd_restart_run(fog_enabled: u32, seed_ptr: *const u8) -> i32 {
    let seed = match read_seed32(seed_ptr) {
        Ok(s) => s,
        Err(e) => {
            set_result(e.into_bytes());
            return 1;
        }
    };
    with_engine(|eng| {
        eng.restart_from_editor(fog_enabled != 0, seed)?;
        Ok(eng.hud_json())
    })
}

/// Bind a new Shielded Bounty Pot configuration with fresh WebCrypto entropy (`FD-04`, `FD-10`).
///
/// Locked once a run has started (`tick > 0`): refuses mid-run or post-run bounty mutation!
#[unsafe(no_mangle)]
pub extern "C" fn fd_set_bounty(enabled: u32, amount_micro_drg: u64, seed_ptr: *const u8) -> i32 {
    let mut seed = match read_seed32(seed_ptr) {
        Ok(s) => s,
        Err(e) => {
            set_result(e.into_bytes());
            return 1;
        }
    };
    with_engine(|eng| {
        if eng.physics.tick > 0 {
            zeroize_bytes(&mut seed);
            return Err("Bounty terms are locked at run genesis: restart run before changing bounty".into());
        }
        let root = eng.keeper.root();
        let keys = derive_session_keys(&root, &seed)?;
        zeroize_bytes(&mut seed);
        eng.bounty = BountyEscrowConfig::new_with_entropy(
            &root,
            amount_micro_drg,
            enabled != 0,
            &keys.creator_wallet_entropy,
            &keys.winner_wallet_entropy,
            keys.escrow_nonce,
            keys.fill_secret,
            keys.note_salt,
        )
        .map_err(|e| format!("Invalid bounty config: {e:?}"))?;
        Ok(eng.hud_json())
    })
}

/// Atomic lockstep 60 Hz tick: steps deterministic Q16.16 physics + Fog-of-War Merkle reveals +
/// `Rmfe96_320` causal Silent-VOLE prove & verify in ONE indivisible call (`FD-05`)!
/// Returns `1` if advanced & verified, `0` if run already ended, `-1` on cryptographic error.
#[unsafe(no_mangle)]
pub extern "C" fn fd_step_frame(flap: u32) -> i32 {
    ENGINE.with(|cell| {
        let mut guard = cell.borrow_mut();
        let Some(eng) = guard.as_mut() else {
            set_result(b"Engine not initialized".to_vec());
            return -1;
        };
        match eng.step_physics_and_vole(flap != 0) {
            Ok(true) => 1,
            Ok(false) => 0,
            Err(msg) => {
                set_result(msg.into_bytes());
                -1
            }
        }
    })
}

/// Step deterministic Q16.16 physics by 1 tick (`16.66 ms`) + sync Fog-of-War Merkle reveals.
/// Refuses (`-1`) if a previous transition has not yet been verified by `fd_step_causal_vole` (`FD-05`).
#[unsafe(no_mangle)]
pub extern "C" fn fd_step_physics(flap: u32) -> i32 {
    ENGINE.with(|cell| {
        let mut guard = cell.borrow_mut();
        let Some(eng) = guard.as_mut() else {
            return -1;
        };
        match eng.step_physics(flap != 0) {
            Ok(true) => 1,
            Ok(false) => 0,
            Err(msg) => {
                set_result(msg.into_bytes());
                -1
            }
        }
    })
}

/// Execute the real `Rmfe96_320` (`GF(2^320)`) causal Silent-VOLE prove + immediate verify
/// for the most recent physics tick. Returns `0` on verified accept, `1` on error/missing tick (`FD-05`).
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
/// Refuses while an active Fog-of-War run is in progress (`FD-08`).
#[unsafe(no_mangle)]
pub extern "C" fn fd_read_editor_tiles() -> i32 {
    ENGINE.with(|cell| {
        let guard = cell.borrow();
        let Some(eng) = guard.as_ref() else {
            return 1;
        };
        if eng.is_fog_active_play() {
            set_result(b"Editor tiles withheld while active Fog-of-War run is in progress".to_vec());
            return 1;
        }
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
        let kind = TileKind::try_from_u8(tile_kind as u8)
            .ok_or_else(|| format!("Invalid tile kind {tile_kind}"))?;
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
/// Refuses while an active Fog-of-War run is in progress (`FD-08`).
#[unsafe(no_mangle)]
pub extern "C" fn fd_export_level_code() -> i32 {
    with_engine(|eng| {
        if eng.is_fog_active_play() {
            return Err("Level export withheld while active Fog-of-War run is in progress".into());
        }
        let root = hex_encode(&eng.editor_grid.merkle_root());
        let code = eng.editor_grid.encode_compact();
        Ok(format!(
            "{{\"name\":\"{}\",\"editorRoot\":\"{root}\",\"levelCode\":\"{code}\",\"crystals\":{}}}",
            json_escape(&eng.editor_grid.name),
            eng.editor_grid.crystal_count()
        ))
    })
}

/// Import a canonical `FD1:...` shareable level code into the Mapmaker and active run.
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
    let seed = match read_seed32(seed_ptr) {
        Ok(s) => s,
        Err(e) => {
            set_result(e.into_bytes());
            return 1;
        }
    };
    if ptr.is_null() || len > 1024 {
        set_result(b"Invalid or oversized FD1 level code buffer".to_vec());
        return 1;
    }
    let raw = unsafe { std::slice::from_raw_parts(ptr, len) };
    let Ok(code) = std::str::from_utf8(raw) else {
        set_result(b"Level code must be valid UTF-8".to_vec());
        return 1;
    };
    with_engine(|eng| {
        let grid = DungeonGrid::decode_compact(code, "Imported Dungeon")?;
        eng.editor_grid = grid;
        eng.preset_id = 99;
        eng.restart_from_editor(fog_enabled != 0, seed)?;
        Ok(eng.hud_json())
    })
}

/// Interactive Fog-of-War security test: Dungeon Keeper attempts a bait-and-switch mutation on
/// a frustum column without updating `DungeonMerkleRoot`; Player's `FrustumMembrane` MUST reject!
#[unsafe(no_mangle)]
pub extern "C" fn fd_test_keeper_cheat() -> i32 {
    with_engine(|eng| {
        let pcol = eng.physics.player_col();
        let target_col = (pcol + VISION_RADIUS).min(GRID_W - 1);
        let pkt = eng
            .keeper
            .forge_tampered_reveal_within_frustum(target_col, pcol)
            .ok_or("No column available")?;
        match eng.frustum.accept_reveal_for_player(&pkt, pcol) {
            Ok(()) => Err("BUG: tampered Keeper column was unexpectedly accepted".into()),
            Err(reason) => Ok(format!(
                "{{\"rejected\":true,\"col\":{},\"merkleRejects\":{},\"reason\":\"{}\"}}",
                pkt.col,
                eng.frustum.merkle_rejects,
                json_escape(&reason)
            )),
        }
    })
}

/// Interactive Causal VOLE soundness test (`FD-03`!): submits a **consistent zero-gravity cheat**
/// (`accel = 0, vy_next = vy_base, y_next = y_prev + vy_next`) and asserts `StreamingVoleVerifier`
/// rejects it as `FaultyTick`!
#[unsafe(no_mangle)]
pub extern "C" fn fd_test_causal_vole_cheat() -> i32 {
    with_engine(|eng| {
        let base_tr = TickTransition {
            tick: 0,
            flap: 0,
            in_updraft: 0,
            in_downdraft: 0,
            vy_prev: eng.physics.vy_q16,
            vy_base: eng.physics.vy_q16,
            accel: 0,
            vy_unclamped: eng.physics.vy_q16,
            clamp_hi: 0,
            clamp_lo: 0,
            delta_vy: 0,
            vy_next: eng.physics.vy_q16,
            y_prev: eng.physics.y_q16,
            y_integrated: eng.physics.y_q16,
            dy_applied: 0,
            y_next: eng.physics.y_q16,
            x_prev: eng.physics.x_q16,
            x_integrated: eng.physics.x_q16,
            dx_applied: 0,
            x_next: eng.physics.x_q16,
            warp_active: 0,
            warp_dest_x: 0,
            warp_dest_y: 0,
            hit_crystal: 0,
            hit_clear: 0,
            hit_crash: 0,
            col_gained: 0,
            score_prev: eng.physics.score,
            score_next: eng.physics.score,
            events: 0,
            prev_status: RunStatus::Running,
            status: RunStatus::Running,
            prev_state_digest: eng.physics.state_digest,
            state_digest: eng.physics.state_digest,
        };
        eng.causal_vole.probe_zero_gravity_cheat_rejected(&base_tr)?;
        Ok("{\"rejected\":true,\"cheat\":\"consistent-zero-gravity\",\"error\":\"FaultyTick (GF(2^320) QuickSilver IT-MAC mismatch)\"}".into())
    })
}

/// Run real Law #1 Lean-SLBC `MicroVoleithProver` (`profile_id`: `0 = Fast128`, `1 = Compact128`,
/// `2 = Qrom128`; rejects unknown IDs, `FD-07`) to seal the current run + `DRGPOOL5` bounty
/// binding, verify it locally against expected genesis anchors, and return telemetry + canonical
/// portable `FDRP0002` hex!
#[unsafe(no_mangle)]
pub extern "C" fn fd_seal_run_proof(profile_id: u32, seed_ptr: *const u8) -> i32 {
    let seed = match read_seed32(seed_ptr) {
        Ok(s) => s,
        Err(e) => {
            set_result(e.into_bytes());
            return 1;
        }
    };
    let Some(profile) = u8::try_from(profile_id).ok().and_then(MicroVoleithProfile::from_id) else {
        set_result(format!("Invalid MicroVoleith profile_id {profile_id}").into_bytes());
        return 1;
    };
    with_engine(|eng| {
        eng.verify_ready_to_seal()?;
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
        let wire_bytes = sealed.to_bytes();
        let att = SealedRunProof::verify_against_expected(
            &wire_bytes,
            &dungeon_root,
            &eng.bounty.bounty_app_tag,
            Some(&eng.prover_pk_commit),
        )
        .map_err(|e| format!("Sealed MicroVoleith proof failed local self-verification: {e:?}"))?;

        let wire_hex = hex_encode(&wire_bytes);
        let json = format!(
            concat!(
                "{{",
                "\"profile\":\"{:?}\",",
                "\"proofBytes\":{},",
                "\"wireBytes\":{},",
                "\"verified\":true,",
                "\"qromBits\":{:.1},",
                "\"rbrBits\":[{:.1},{:.1},{:.1}],",
                "\"finalScore\":{},",
                "\"ticks\":{},",
                "\"cleared\":{},",
                "\"bountyEnabled\":{},",
                "\"bountyClaimable\":{},",
                "\"bountyAmount\":{},",
                "\"bountyAmountStr\":\"{}\",",
                "\"dungeonRoot\":\"{}\",",
                "\"inputTapeCommit\":\"{}\",",
                "\"causalVoleRoot\":\"{}\",",
                "\"bountyAppTag\":\"{}\",",
                "\"bountyNoteCommit\":\"{}\",",
                "\"winnerOwnerRoot\":\"{}\",",
                "\"proverPkCommit\":\"{}\",",
                "\"attestationDigest\":\"{}\",",
                "\"bountyNullifier\":\"{}\",",
                "\"proofHeadHex\":\"{}\",",
                "\"sealedWireHex\":\"{}\"",
                "}}"
            ),
            att.profile,
            att.proof_bytes_len,
            wire_bytes.len(),
            att.qrom_security_bits,
            att.rbr_bits[0],
            att.rbr_bits[1],
            att.rbr_bits[2],
            att.final_score,
            att.ticks,
            att.cleared,
            att.bounty_enabled,
            att.bounty_claimable,
            att.bounty_amount,
            att.bounty_amount,
            hex_encode(&att.dungeon_merkle_root),
            hex_encode(&att.input_tape_commit),
            hex_encode(&att.causal_vole_root),
            hex_encode(&att.bounty_app_tag),
            hex_encode(&sealed.bounty_note_commitment),
            hex_encode(&att.winner_owner_root),
            hex_encode(&att.prover_pk_commit),
            hex_encode(&att.run_attestation_digest),
            hex_encode(&sealed.bounty_nullifier()),
            hex_encode(&sealed.proof_bytes[..sealed.proof_bytes.len().min(32)]),
            wire_hex,
        );
        eng.sealed_proof = Some(sealed);
        Ok(json)
    })
}

/// Export the most recently sealed canonical `FDRP0002` wire proof bundle + expected anchors
/// for submission to an external verifier / `/v1/flappy/bounty` (`W5_10 #36`, `FUNGUS-04`).
#[unsafe(no_mangle)]
pub extern "C" fn fd_export_sealed_proof() -> i32 {
    with_engine(|eng| {
        let Some(sealed) = eng.sealed_proof.as_ref() else {
            return Err("No sealed proof yet — seal a run proof first".into());
        };
        let wire = sealed.to_bytes();
        Ok(format!(
            concat!(
                "{{",
                "\"format\":\"FDRP0002\",",
                "\"wireBytes\":{},",
                "\"dungeonRoot\":\"{}\",",
                "\"escrowId\":\"{}\",",
                "\"proverPkCommit\":\"{}\",",
                "\"bountyAmountStr\":\"{}\",",
                "\"bountyNullifier\":\"{}\",",
                "\"proofHex\":\"{}\"",
                "}}"
            ),
            wire.len(),
            hex_encode(&sealed.dungeon_merkle_root),
            hex_encode(&sealed.bounty_app_tag),
            hex_encode(&sealed.prover_pk_commit),
            sealed.bounty_amount,
            hex_encode(&sealed.bounty_nullifier()),
            hex_encode(&wire),
        ))
    })
}

/// Re-verify the most recently sealed `MicroVoleithProof` with genuine expected public anchors.
#[unsafe(no_mangle)]
pub extern "C" fn fd_verify_sealed_proof() -> i32 {
    with_engine(|eng| {
        let Some(sealed) = eng.sealed_proof.as_ref() else {
            return Err("No sealed proof yet — click Seal Post-Quantum Run Proof first".into());
        };
        let root = eng.keeper.root();
        match verify_sealed_run_proof(
            sealed,
            &root,
            &eng.bounty.bounty_app_tag,
            Some(&eng.prover_pk_commit),
            None,
        ) {
            Ok(att) => Ok(format!(
                "{{\"verified\":true,\"proofBytes\":{},\"score\":{},\"qromBits\":{:.1}}}",
                att.proof_bytes_len, att.final_score, att.qrom_security_bits
            )),
            Err(e) => Err(format!("Verification failed: {e:?}")),
        }
    })
}

/// Live DevTools Tamper Test: re-runs `MicroVoleithProver::verify_slab_circuit` on the exact
/// sealed proof bytes while substituting `final_score = tampered_score` (e.g. `9999`) — MUST reject!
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
        let root = eng.keeper.root();
        match verify_sealed_run_proof(
            sealed,
            &root,
            &eng.bounty.bounty_app_tag,
            Some(&eng.prover_pk_commit),
            Some(attack_score),
        ) {
            Ok(_) => Err("CRITICAL: tampered score unexpectedly passed verification!".into()),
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
    use crate::dungeon::{DungeonMerkleTree, FD1_ENCODED_LEN};
    use crate::run_proof::{FLAPPY_RUN_SLBC, flappy_run_circuit, flappy_run_vk_digest, vk_digest_for_circuit};
    use dsig_slab::slab_circuit::LoadedSlabCircuit;
    use std::time::Instant;

    fn autopilot_clear_dungeon(preset_id: u32, fog_enabled: bool) -> GameEngine {
        let grid = builtin_dungeon(preset_id);
        let mut eng = GameEngine::new_with_grid(
            grid,
            preset_id,
            fog_enabled,
            true,
            250_000_000,
            [0x77; 32],
        )
        .expect("engine init");

        for _ in 0..1600 {
            if eng.physics.status != RunStatus::Running {
                break;
            }
            let cur_col = eng.physics.player_col();
            let mut target_row_q16 = (6 << 16) + (1 << 15);
            'scan: for dc in 0..=6 {
                let c = (cur_col + dc).min(GRID_W - 1);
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
            target_row_q16 = target_row_q16.clamp((2 << 16) + (1 << 15), (9 << 16) + (1 << 15));
            let predicted_y = eng.physics.y_q16 + eng.physics.vy_q16 * 5;
            let flap = eng.physics.y_q16 > (2 << 16) + (1 << 15)
                && eng.physics.vy_q16 > -2_500
                && predicted_y > target_row_q16;
            assert!(eng.step_physics_and_vole(flap).expect("atomic physics+VOLE tick passes"));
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
            assert_eq!(eng.causal_vole.verify_failures, 0);
        }
    }

    #[test]
    fn fog_of_war_keeper_bait_and_switch_redacted_debug_and_horizon_enforced() {
        let grid = builtin_dungeon(2);
        let keeper = DungeonKeeper::new(&grid);
        // W5_04 #16: Debug MUST redact `secret_tiles`!
        let dbg = format!("{keeper:?}");
        assert!(dbg.contains("<redacted>"));
        assert!(!dbg.contains("[1,"));

        // W5_04 #16: Keeper interface MUST enforce frustum horizon!
        assert!(keeper.reveal_column_authorized(2 + VISION_RADIUS, 2, true).is_ok());
        assert!(keeper.reveal_column_authorized(2 + VISION_RADIUS + 1, 2, true).is_err());

        let mut frustum = PlayerFrustumView::new(keeper.root(), true);
        frustum.sync_frustum(&keeper, 2).expect("initial frustum valid");
        assert!(frustum.is_revealed(2 + VISION_RADIUS));
        assert!(!frustum.is_revealed(2 + VISION_RADIUS + 1));

        // PlayerFrustumView ALSO rejects out-of-horizon packets even with valid Merkle proof!
        let ooh_pkt = keeper.reveal_column_authorized(20, 20, true).unwrap();
        assert!(frustum.accept_reveal_for_player(&ooh_pkt, 2).is_err());
        assert!(!frustum.is_revealed(20));

        // Forged tile inside frustum fails 4-ary Merkle check!
        let forged = keeper.forge_tampered_reveal_within_frustum(2 + VISION_RADIUS, 2).unwrap();
        let err = frustum
            .accept_reveal_for_player(&forged, 2)
            .expect_err("forged tile must fail 4-ary Merkle check");
        assert!(err.contains("KEEPER BAIT-AND-SWITCH REJECTED"));
    }

    #[test]
    fn level_codec_canonical_bounds_and_open_column_safety() {
        for preset in 0..3 {
            let g = builtin_dungeon(preset);
            let code = g.encode_compact();
            assert_eq!(code.len(), 4 + FD1_ENCODED_LEN);
            let decoded = DungeonGrid::decode_compact(&code, &g.name).expect("decode ok");
            assert_eq!(g.tiles, decoded.tiles);
            assert_eq!(g.merkle_root(), decoded.merkle_root());
        }
        // W5_04 #17: reject wrong length, padding '=', standard '+'/'/', and invalid tile nibbles!
        let base = builtin_dungeon(0).encode_compact();
        assert!(DungeonGrid::decode_compact(&format!("{base}A"), "bad").is_err());
        assert!(DungeonGrid::decode_compact(&base[..base.len() - 1], "bad").is_err());
        let mut with_pad = base.clone().into_bytes();
        with_pad[10] = b'=';
        assert!(DungeonGrid::decode_compact(std::str::from_utf8(&with_pad).unwrap(), "bad").is_err());
        let mut with_plus = base.clone().into_bytes();
        with_plus[10] = b'+';
        assert!(DungeonGrid::decode_compact(std::str::from_utf8(&with_plus).unwrap(), "bad").is_err());
        // Invalid nibble 15 (0xFF -> "___..." in base64url = all 63s -> bytes 0xFF -> nibbles 15 > 10)
        let bad_nibble = format!("FD1:{}", "_".repeat(FD1_ENCODED_LEN));
        assert!(DungeonGrid::decode_compact(&bad_nibble, "bad").is_err());
        // `open_column(64)` MUST return `None` instead of panicking!
        let tree = DungeonMerkleTree::build(&builtin_dungeon(0).tiles);
        assert!(tree.open_column(GRID_W, &builtin_dungeon(0).tiles).is_none());
    }

    #[test]
    fn causal_vole_catches_consistent_zero_gravity_cheat_and_lockstep_skips() {
        let grid = builtin_dungeon(0);
        let mut eng = GameEngine::new_with_grid(grid, 0, false, true, 250_000_000, [0x11; 32])
            .expect("init");
        let mut total_ns = 0u128;
        let ticks = 120u64;
        for i in 0..ticks {
            let flap = i % 14 == 0;
            let t0 = Instant::now();
            if !eng.step_physics_and_vole(flap).expect("honest tick verifies") {
                break;
            }
            total_ns += t0.elapsed().as_nanos();
        }
        let avg_us = (total_ns as f64) / (eng.causal_vole.verifier.accepted_ticks() as f64) / 1000.0;
        eprintln!("[flappy-dreggon native] Causal VOLE avg: {avg_us:.2} us/frame");

        // FD-03 CRITICAL: Consistent zero-gravity cheat (`accel = 0, vy_next = vy_base, y_next = y_prev + vy_next`)
        // MUST be rejected by the RMFE-96 circuit as `FaultyTick`!
        let base_tr = TickTransition {
            tick: 0,
            flap: 0,
            in_updraft: 0,
            in_downdraft: 0,
            vy_prev: 0,
            vy_base: 0,
            accel: 0,
            vy_unclamped: 0,
            clamp_hi: 0,
            clamp_lo: 0,
            delta_vy: 0,
            vy_next: 0,
            y_prev: 6 << 16,
            y_integrated: 6 << 16,
            dy_applied: 0,
            y_next: 6 << 16,
            x_prev: 4 << 16,
            x_integrated: (4 << 16) + 4369,
            dx_applied: 4369,
            x_next: (4 << 16) + 4369,
            warp_active: 0,
            warp_dest_x: 0,
            warp_dest_y: 0,
            hit_crystal: 0,
            hit_clear: 0,
            hit_crash: 0,
            col_gained: 0,
            score_prev: 0,
            score_next: 0,
            events: 0,
            prev_status: RunStatus::Running,
            status: RunStatus::Running,
            prev_state_digest: [0x22; 32],
            state_digest: [0x22; 32],
        };
        eng.causal_vole
            .probe_zero_gravity_cheat_rejected(&base_tr)
            .expect("consistent zero-gravity cheat MUST trigger FaultyTick");

        // FD-05: calling step_physics twice without causal VOLE verification MUST fail, and sealing MUST fail!
        let mut eng2 = GameEngine::new_with_grid(builtin_dungeon(0), 0, false, true, 1_000_000, [0x22; 32])
            .expect("init");
        assert!(eng2.step_physics(false).unwrap());
        assert!(eng2.step_physics(false).is_err(), "double physics step without VOLE must fail");
        assert!(eng2.verify_ready_to_seal().is_err(), "sealing with pending unverified tick must fail");
        eng2.step_causal_vole().unwrap();
        assert!(eng2.step_causal_vole().is_err(), "VOLE step with no pending tick must fail");
    }

    #[test]
    fn micro_voleith_lean_slbc_seal_verify_bounty_codec_and_regressions() {
        // FD-02 / FD-07: zero seed rejected; distinct seeds produce non-invertible, distinct keys!
        assert!(read_seed32(std::ptr::null()).is_err());
        let zero_seed = [0u8; 32];
        assert!(read_seed32(zero_seed.as_ptr()).is_err());
        let k1 = derive_session_keys(&[0xAA; 32], &[0x11; 32]).unwrap();
        let k2 = derive_session_keys(&[0xAA; 32], &[0x22; 32]).unwrap();
        assert_ne!(k1.session_id, k2.session_id);
        assert_ne!(k1.vole_seed, k1.prover_secret);
        assert_ne!(k1.session_id, k1.vole_seed);
        // Verify old XOR formula does NOT recover seed32!
        let fake_recover: [u8; 32] =
            core::array::from_fn(|i| (k1.session_id[i] ^ 0xAA).wrapping_sub(0xA5));
        assert_ne!(fake_recover, [0x11; 32]);

        // FD-10: zero-amount enabled bounty rejected!
        assert!(
            GameEngine::new_with_grid(builtin_dungeon(0), 0, false, true, 0, [0x33; 32]).is_err()
        );

        // FD-06: mutating one row in SLBC (preserving word/row counts) MUST change VK digest!
        let vk_orig = flappy_run_vk_digest();
        let mut mutated_slbc = FLAPPY_RUN_SLBC.to_vec();
        // Flip a constant bit in the SLBC payload and check either decode fails or digest changes!
        let mut found_different_valid_vk = false;
        for idx in (32..mutated_slbc.len()).rev() {
            mutated_slbc[idx] ^= 1;
            if let Ok(circ2) = LoadedSlabCircuit::from_slbc_bytes(&mutated_slbc) {
                if circ2.num_words() == flappy_run_circuit().num_words()
                    && circ2.word_system().flat_num_rows() == flappy_run_circuit().word_system().flat_num_rows()
                {
                    assert_ne!(vk_digest_for_circuit(&circ2), vk_orig);
                    found_different_valid_vk = true;
                    break;
                }
            }
            mutated_slbc[idx] ^= 1;
        }
        assert!(found_different_valid_vk, "mutating one SLBC row constant must change VK digest");

        // Full end-to-end Law #1 Lean-SLBC seal, FDRP0002 codec roundtrip, expected-anchor check & tamper=9999!
        let eng = autopilot_clear_dungeon(0, true);
        assert_eq!(eng.physics.status, RunStatus::Cleared);
        eng.verify_ready_to_seal().expect("synced run ready to seal");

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

            let wire = sealed.to_bytes();
            let t1 = Instant::now();
            let att = SealedRunProof::verify_against_expected(
                &wire,
                &root,
                &eng.bounty.bounty_app_tag,
                Some(&eng.prover_pk_commit),
            )
            .expect("honest Lean-SLBC proof verifies against expected anchors");
            let verify_ms = t1.elapsed().as_secs_f64() * 1000.0;

            assert!(att.bounty_claimable);
            assert!(att.proof_bytes_len > 1000);
            // Wrong expected dungeon root / escrow id / prover pk MUST fail!
            assert!(SealedRunProof::verify_against_expected(
                &wire, &[0xFF; 32], &eng.bounty.bounty_app_tag, Some(&eng.prover_pk_commit)
            ).is_err());
            assert!(SealedRunProof::verify_against_expected(
                &wire, &root, &[0xFF; 32], Some(&eng.prover_pk_commit)
            ).is_err());
            assert!(SealedRunProof::verify_against_expected(
                &wire, &root, &eng.bounty.bounty_app_tag, Some(&[0xFF; 32])
            ).is_err());
            // Truncated wire rejected!
            assert!(SealedRunProof::from_bytes(&wire[..wire.len() - 1]).is_err());

            // DevTools Tamper Test: score=9999 MUST be REJECTED!
            let tamper_err = verify_sealed_run_proof(
                &sealed,
                &root,
                &eng.bounty.bounty_app_tag,
                Some(&eng.prover_pk_commit),
                Some(9999),
            )
            .expect_err("Tampered score=9999 MUST fail MicroVoleith Lean-SLBC verification");
            eprintln!(
                "[flappy-dreggon native Lean-SLBC] {profile:?}: {} B (wire {} B), prove={prove_ms:.2}ms, verify={verify_ms:.2}ms, qrom={:.1}b, tamper9999={tamper_err:?}",
                att.proof_bytes_len,
                wire.len(),
                att.qrom_security_bits
            );
        }
    }
}
