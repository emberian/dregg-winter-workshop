const TILE = {
  EMPTY: 0,
  OBSIDIAN: 1,
  UPDRAFT: 2,
  DOWNDRAFT: 3,
  ASH: 4,
  PORTAL_A_IN: 5,
  PORTAL_A_OUT: 6,
  PORTAL_B_IN: 7,
  PORTAL_B_OUT: 8,
  CRYSTAL: 9,
  EXIT: 10,
};

const STATUS = {
  READY: 0,
  RUNNING: 1,
  CLEARED: 2,
  DEAD: 3,
};

const GRID_W = 64;
const GRID_H = 12;

const textDecoder = new TextDecoder();
const textEncoder = new TextEncoder();

// ============================================================================
// Thin Raw WASM Bridge (zero wasm-bindgen bloat)
// ============================================================================
class FlappyWasm {
  constructor(instance) {
    this.exports = instance.exports;
    this.memory = instance.exports.memory;
  }

  static async load() {
    let resp;
    try {
      resp = await fetch("./public/flappy_dreggon.wasm");
      if (!resp.ok) throw new Error(`HTTP ${resp.status}`);
    } catch {
      resp = await fetch("./flappy_dreggon.wasm");
      if (!resp.ok) throw new Error(`Failed to fetch flappy_dreggon.wasm (HTTP ${resp.status})`);
    }
    const bytes = await resp.arrayBuffer();
    const { instance } = await WebAssembly.instantiate(bytes, {});
    return new FlappyWasm(instance);
  }

  readResultBytes() {
    const ptr = this.exports.fd_result_ptr();
    const len = this.exports.fd_result_len();
    return new Uint8Array(this.memory.buffer, ptr, len).slice();
  }

  readResultText() {
    return textDecoder.decode(this.readResultBytes());
  }

  readResultJson(rc) {
    const text = this.readResultText();
    if (rc !== 0) {
      throw new Error(text || `WASM call failed with code ${rc}`);
    }
    return JSON.parse(text);
  }

  withSeed32(fn) {
    const seed = new Uint8Array(32);
    crypto.getRandomValues(seed);
    const ptr = this.exports.fd_alloc(32);
    try {
      new Uint8Array(this.memory.buffer, ptr, 32).set(seed);
      return fn(ptr);
    } finally {
      this.exports.fd_free(ptr, 32);
    }
  }

  withBytes(bytes, fn) {
    const ptr = this.exports.fd_alloc(bytes.length || 1);
    try {
      if (bytes.length > 0) {
        new Uint8Array(this.memory.buffer, ptr, bytes.length).set(bytes);
      }
      return fn(ptr, bytes.length);
    } finally {
      this.exports.fd_free(ptr, bytes.length || 1);
    }
  }

  loadBuiltin(presetId, fogEnabled, bountyEnabled, bountyMicroDrg) {
    const micro = typeof bountyMicroDrg === "bigint" ? bountyMicroDrg : BigInt(bountyMicroDrg);
    return this.withSeed32((seedPtr) => {
      const rc = this.exports.fd_load_builtin(
        presetId,
        fogEnabled ? 1 : 0,
        bountyEnabled ? 1 : 0,
        micro,
        seedPtr,
      );
      return this.readResultJson(rc);
    });
  }

  restartRun(fogEnabled) {
    return this.withSeed32((seedPtr) => {
      const rc = this.exports.fd_restart_run(fogEnabled ? 1 : 0, seedPtr);
      return this.readResultJson(rc);
    });
  }

  setBounty(enabled, bountyMicroDrg) {
    const micro = typeof bountyMicroDrg === "bigint" ? bountyMicroDrg : BigInt(bountyMicroDrg);
    return this.withSeed32((seedPtr) => {
      const rc = this.exports.fd_set_bounty(enabled ? 1 : 0, micro, seedPtr);
      return this.readResultJson(rc);
    });
  }

  /** Atomic lockstep physics + Fog-of-War Merkle + Causal VOLE step (`FD-05`). */
  stepFrame(flap) {
    const rc = this.exports.fd_step_frame(flap ? 1 : 0);
    if (rc < 0) {
      throw new Error(this.readResultText() || "Atomic stepFrame failed");
    }
    return rc === 1;
  }

  stepPhysics(flap) {
    const rc = this.exports.fd_step_physics(flap ? 1 : 0);
    if (rc < 0) throw new Error(this.readResultText() || "stepPhysics failed");
    return rc === 1;
  }

  stepCausalVole() {
    const rc = this.exports.fd_step_causal_vole();
    if (rc !== 0) {
      throw new Error(this.readResultText());
    }
  }

  getHud() {
    return this.readResultJson(this.exports.fd_get_hud_json());
  }

  readVisibleTiles() {
    const rc = this.exports.fd_read_visible_tiles();
    if (rc !== 0) throw new Error("readVisibleTiles failed");
    return this.readResultBytes();
  }

  readEditorTiles() {
    const rc = this.exports.fd_read_editor_tiles();
    if (rc !== 0) throw new Error("readEditorTiles failed");
    return this.readResultBytes();
  }

  readAshTimers() {
    const rc = this.exports.fd_read_ash_timers();
    if (rc !== 0) throw new Error("readAshTimers failed");
    return this.readResultBytes();
  }

  readCollectedCrystals() {
    const rc = this.exports.fd_read_collected_crystals();
    if (rc !== 0) throw new Error("readCollectedCrystals failed");
    return this.readResultBytes();
  }

  mapmakerSetTile(col, row, kind) {
    return this.readResultJson(this.exports.fd_mapmaker_set_tile(col, row, kind));
  }

  mapmakerClear() {
    return this.readResultJson(this.exports.fd_mapmaker_clear());
  }

  exportLevelCode() {
    return this.readResultJson(this.exports.fd_export_level_code());
  }

  importLevelCode(codeStr, fogEnabled) {
    const raw = textEncoder.encode(codeStr);
    return this.withBytes(raw, (ptr, len) =>
      this.withSeed32((seedPtr) => {
        const rc = this.exports.fd_import_level_code(ptr, len, fogEnabled ? 1 : 0, seedPtr);
        return this.readResultJson(rc);
      }),
    );
  }

  testKeeperCheat() {
    return this.readResultJson(this.exports.fd_test_keeper_cheat());
  }

  testCausalVoleCheat() {
    return this.readResultJson(this.exports.fd_test_causal_vole_cheat());
  }

  sealRunProof(profileId) {
    return this.withSeed32((seedPtr) => {
      const t0 = performance.now();
      const rc = this.exports.fd_seal_run_proof(profileId, seedPtr);
      const proveMs = performance.now() - t0;
      const data = this.readResultJson(rc);
      const tv0 = performance.now();
      const vrc = this.exports.fd_verify_sealed_proof();
      const verifyMs = performance.now() - tv0;
      this.readResultJson(vrc);
      return { ...data, proveMs, verifyMs };
    });
  }

  exportSealedProof() {
    return this.readResultJson(this.exports.fd_export_sealed_proof());
  }

  verifyTamperedScore(score) {
    return this.readResultJson(this.exports.fd_verify_tampered_score(score >>> 0));
  }
}

function isColRevealed(hud, col) {
  if (!hud) return true;
  if (col < 32) return ((hud.revealedMaskLo >>> col) & 1) !== 0;
  return ((hud.revealedMaskHi >>> (col - 32)) & 1) !== 0;
}

// ============================================================================
// Autopilot Helper (uses only visibleTiles — respects Fog-of-War!)
// ============================================================================
function computeAutopilotFlap(hud, visibleTiles, ashTimers) {
  if (!hud) return false;
  const curCol = hud.playerCol;
  let targetY = 6.5 * 65536;
  for (let dc = 0; dc <= 6; dc++) {
    const c = Math.min(GRID_W - 1, curCol + dc);
    if (!isColRevealed(hud, c)) break;
    // Prefer DRGLINK wormholes
    const portalRows = [];
    for (let r = 1; r < GRID_H - 1; r++) {
      const t = visibleTiles[c * GRID_H + r];
      if (t === TILE.PORTAL_A_IN || t === TILE.PORTAL_B_IN) {
        portalRows.push(r);
      }
    }
    if (portalRows.length > 0) {
      const mid = portalRows[Math.floor(portalRows.length / 2)];
      targetY = (mid + 0.5) * 65536;
      break;
    }
    let hasObs = false;
    const openRows = [];
    for (let r = 1; r < GRID_H - 1; r++) {
      const t = visibleTiles[c * GRID_H + r];
      if (t === TILE.OBSIDIAN) {
        hasObs = true;
      } else if (t !== TILE.ASH || ashTimers[c * GRID_H + r] >= hud.ashCollapseTicks || dc >= 2) {
        openRows.push(r);
      }
    }
    if (hasObs && openRows.length > 0) {
      const mid = openRows[Math.floor(openRows.length / 2)];
      targetY = (mid + 0.5) * 65536;
      break;
    }
  }
  targetY = Math.max(2.5 * 65536, Math.min(9.5 * 65536, targetY));
  return hud.yQ16 > 2.5 * 65536 && hud.vyQ16 > -2500 && hud.yQ16 + hud.vyQ16 * 5 > targetY;
}

export { FlappyWasm, GRID_H, GRID_W, STATUS, TILE, computeAutopilotFlap, isColRevealed };
