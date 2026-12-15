// Flappy DREGGon — 60 Hz HTML5 Canvas + Real Rust-WASM Game & Fog-of-War Bounty Mapmaker
// Pure ES module, zero external CDN dependencies.

import { matchesClaim } from "./claim-receipt.mjs";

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

const EVT = {
  FLAP: 1 << 0,
  UPDRAFT: 1 << 1,
  DOWNDRAFT: 1 << 2,
  ASH_CRACK: 1 << 3,
  ASH_COLLAPSE: 1 << 4,
  PORTAL_WARP: 1 << 5,
  CRYSTAL: 1 << 6,
  CLEAR: 1 << 7,
  CRASH: 1 << 8,
};

const GRID_W = 64;
const GRID_H = 12;
const FIXED_DT_MS = 1000 / 60;
const TILE_PX = 44; // 12 * 44 = 528 px arena height
const MM_CELL = 28; // Mapmaker cell size (64 * 28 = 1792 px)
const MM_TOP_RULER = 24;

const MICRO_DRG_SCALE = 1_000_000n;
const U64_MAX = 18_446_744_073_709_551_615n;

/**
 * Exact BigInt decimal parser for DRG -> micro-DRG (`W5_10 #23`):
 * never passes through IEEE-754 Number, validates canonical syntax and `0 <= micro <= u64::MAX`.
 */
function parseDrgToMicroDrg(raw) {
  const s = String(raw ?? "").trim();
  if (!/^\d+(?:\.\d{1,6})?$/.test(s)) {
    throw new Error(`Invalid DRG amount "${s}" (expected canonical non-negative decimal with <= 6 decimals)`);
  }
  const [wholeStr, fracStr = ""] = s.split(".");
  const fracPadded = fracStr.padEnd(6, "0");
  const micro = BigInt(wholeStr) * MICRO_DRG_SCALE + BigInt(fracPadded);
  if (micro < 0n || micro > U64_MAX) {
    throw new Error("DRG amount exceeds u64::MAX atomic micro-DRG units");
  }
  return micro;
}

/** Exact BigInt formatter for atomic micro-DRG -> canonical DRG decimal string (`W5_10 #23`). */
function formatMicroDrg(microRaw) {
  const micro = typeof microRaw === "bigint" ? microRaw : BigInt(String(microRaw ?? "0"));
  const whole = micro / MICRO_DRG_SCALE;
  const rem = micro % MICRO_DRG_SCALE;
  if (rem === 0n) return whole.toString();
  const frac = rem.toString().padStart(6, "0").replace(/0+$/, "");
  return `${whole.toString()}.${frac}`;
}

const domTextCache = new WeakMap();
function setTextIfChanged(node, val) {
  if (!node) return;
  const s = String(val);
  if (domTextCache.get(node) !== s) {
    node.textContent = s;
    domTextCache.set(node, s);
  }
}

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

// ============================================================================
// Optional Retro WebAudio Chiptune Synth (off by default for clean headless runs)
// ============================================================================
class RetroSynth {
  constructor() {
    this.enabled = false;
    this.ctx = null;
  }

  toggle() {
    this.enabled = !this.enabled;
    if (this.enabled && !this.ctx && typeof AudioContext !== "undefined") {
      this.ctx = new AudioContext();
    }
    return this.enabled;
  }

  tone(freq, endFreq, dur, type = "square", gainPeak = 0.07) {
    if (!this.enabled || !this.ctx) return;
    if (this.ctx.state === "suspended") this.ctx.resume().catch(() => {});
    const now = this.ctx.currentTime;
    const osc = this.ctx.createOscillator();
    const g = this.ctx.createGain();
    osc.type = type;
    osc.frequency.setValueAtTime(freq, now);
    osc.frequency.exponentialRampToValueAtTime(Math.max(40, endFreq), now + dur);
    g.gain.setValueAtTime(gainPeak, now);
    g.gain.exponentialRampToValueAtTime(0.0001, now + dur);
    osc.connect(g).connect(this.ctx.destination);
    osc.start(now);
    osc.stop(now + dur + 0.01);
  }

  flap() { this.tone(240, 440, 0.07, "triangle", 0.07); }
  crystal() { this.tone(660, 1320, 0.12, "sine", 0.08); }
  portal() { this.tone(300, 960, 0.18, "sawtooth", 0.06); }
  ash() { this.tone(180, 75, 0.14, "square", 0.05); }
  crash() { this.tone(160, 42, 0.25, "sawtooth", 0.09); }
  clear() {
    this.tone(523, 784, 0.12, "triangle", 0.08);
    setTimeout(() => this.tone(784, 1046, 0.22, "triangle", 0.08), 110);
  }
}

// ============================================================================
// Main Application Controller
// ============================================================================
const synth = new RetroSynth();
let wasm = null;
let hud = null;
let visibleTiles = new Uint8Array(GRID_W * GRID_H);
let editorTiles = new Uint8Array(GRID_W * GRID_H);
let ashTimers = new Uint8Array(GRID_W * GRID_H);
let collectedCrystals = new Uint8Array((GRID_W * GRID_H) / 8);

let activeTab = "play";
let armed = true; // Waiting for first flap on a freshly loaded run
let queuedFlap = false;
let autopilotOn = false;
let currentPreset = 0;
let selectedTile = TILE.OBSIDIAN;
let mmPainting = false;
let mmPaintKind = TILE.OBSIDIAN;
let mmHover = { col: -1, row: -1 };
let lastSealedProof = null;

// Telemetry buffers
const voleSamplesUs = [];
let lastVoleUs = 0;
let avgVoleUs = 0;
let fpsEma = 60.0;
let lastRafTs = 0;
let accumMs = 0;
let animClock = 0;
let prevRevealedCols = 0;
let merkleToast = { text: "", ttl: 0 };

// Particles for cyber-arcade juice!
const particles = [];

function spawnParticles(wx, wy, color, count, speed = 2.6) {
  for (let i = 0; i < count; i++) {
    const a = (Math.PI * 2 * i) / count + (Math.random() - 0.5) * 0.5;
    const sp = speed * (0.45 + Math.random() * 0.85);
    particles.push({
      wx,
      wy,
      vx: Math.cos(a) * sp * 0.04,
      vy: Math.sin(a) * sp * 0.04,
      color,
      life: 1.0,
      size: 2.5 + Math.random() * 3.5,
    });
  }
}

function isCrystalCollected(col, row) {
  const idx = col * GRID_H + row;
  return ((collectedCrystals[idx >> 3] >> (idx & 7)) & 1) !== 0;
}

function isColRevealed(col) {
  if (!hud) return true;
  if (col < 32) return ((hud.revealedMaskLo >>> col) & 1) !== 0;
  return ((hud.revealedMaskHi >>> (col - 32)) & 1) !== 0;
}

function shortHex(h) {
  if (!h || h.length < 16) return h || "—";
  return `${h.slice(0, 10)}…${h.slice(-8)}`;
}

// ============================================================================
// DOM References
// ============================================================================
const el = {
  tabPlay: document.getElementById("tab-play"),
  tabMapmaker: document.getElementById("tab-mapmaker"),
  panelPlay: document.getElementById("panel-play"),
  panelMapmaker: document.getElementById("panel-mapmaker"),
  hdrFps: document.getElementById("hdr-fps"),
  hdrVoleUs: document.getElementById("hdr-vole-us"),
  hdrVerifiedTicks: document.getElementById("hdr-verified-ticks"),
  btnSfx: document.getElementById("btn-sfx"),

  presetBtns: Array.from(document.querySelectorAll(".preset-btn")),
  customBadge: document.getElementById("custom-badge"),
  chkFog: document.getElementById("chk-fog"),
  chkBounty: document.getElementById("chk-bounty"),
  lblBountyDrg: document.getElementById("lbl-bounty-drg"),
  btnAutopilot: document.getElementById("btn-autopilot"),
  btnRestart: document.getElementById("btn-restart"),

  gameCanvas: document.getElementById("game-canvas"),
  startOverlay: document.getElementById("start-overlay"),
  overlayTitle: document.getElementById("overlay-title"),
  btnOverlayStart: document.getElementById("btn-overlay-start"),
  endOverlay: document.getElementById("end-overlay"),
  endKicker: document.getElementById("end-kicker"),
  endTitle: document.getElementById("end-title"),
  endScore: document.getElementById("end-score"),
  endTicks: document.getElementById("end-ticks"),
  endCrystals: document.getElementById("end-crystals"),
  endPortals: document.getElementById("end-portals"),
  endVoleUs: document.getElementById("end-vole-us"),
  endBountyStatus: document.getElementById("end-bounty-status"),
  btnOverlaySeal: document.getElementById("btn-overlay-seal"),
  btnOverlayRetry: document.getElementById("btn-overlay-retry"),

  cvAvgUs: document.getElementById("cv-avg-us"),
  cvLastUs: document.getElementById("cv-last-us"),
  cvTicks: document.getElementById("cv-ticks"),
  cvGates: document.getElementById("cv-gates"),
  cvBitmap: document.getElementById("cv-bitmap"),
  cvPktBytes: document.getElementById("cv-pkt-bytes"),
  cvRoot: document.getElementById("cv-root"),
  btnTestVoleCheat: document.getElementById("btn-test-vole-cheat"),
  voleCheatOut: document.getElementById("vole-cheat-out"),

  badgeFogState: document.getElementById("badge-fog-state"),
  fogRevealed: document.getElementById("fog-revealed"),
  fogVerified: document.getElementById("fog-verified"),
  fogProofBytes: document.getElementById("fog-proof-bytes"),
  fogRejects: document.getElementById("fog-rejects"),
  fogRoot: document.getElementById("fog-root"),
  btnTestKeeper: document.getElementById("btn-test-keeper"),
  keeperCheatOut: document.getElementById("keeper-cheat-out"),

  selProfile: document.getElementById("sel-profile"),
  bountyAppTag: document.getElementById("bounty-app-tag"),
  bountyNoteCm: document.getElementById("bounty-note-cm"),
  btnSealProof: document.getElementById("btn-seal-proof"),
  btnExportProof: document.getElementById("btn-export-proof"),
  btnClaimBounty: document.getElementById("btn-claim-bounty"),
  inputClaimUrl: document.getElementById("input-claim-url"),
  btnTamperScore: document.getElementById("btn-tamper-score"),
  proofResult: document.getElementById("proof-result"),
  prStatusBadge: document.getElementById("pr-status-badge"),
  prProfileLbl: document.getElementById("pr-profile-lbl"),
  prBytes: document.getElementById("pr-bytes"),
  prProveMs: document.getElementById("pr-prove-ms"),
  prVerifyMs: document.getElementById("pr-verify-ms"),
  prQrom: document.getElementById("pr-qrom"),
  prScore: document.getElementById("pr-score"),
  prBounty: document.getElementById("pr-bounty"),
  prTape: document.getElementById("pr-tape"),
  prAttest: document.getElementById("pr-attest"),
  claimResult: document.getElementById("claim-result"),
  tamperResult: document.getElementById("tamper-result"),

  // Mapmaker
  paletteBtns: Array.from(document.querySelectorAll(".pal-btn")),
  btnTestFly: document.getElementById("btn-test-fly"),
  btnMmClear: document.getElementById("btn-mm-clear"),
  mmCanvas: document.getElementById("mapmaker-canvas"),
  mmRoot: document.getElementById("mm-root"),
  mmLoadPresetBtns: Array.from(document.querySelectorAll(".mm-load-preset")),
  inputBountyDrg: document.getElementById("input-bounty-drg"),
  btnApplyBounty: document.getElementById("btn-apply-bounty"),
  txtLevelCode: document.getElementById("txt-level-code"),
  mmShareStatus: document.getElementById("mm-share-status"),
  btnCopyCode: document.getElementById("btn-copy-code"),
  btnExportJson: document.getElementById("btn-export-json"),
  btnImportCode: document.getElementById("btn-import-code"),
};

const gctx = el.gameCanvas.getContext("2d");
const mmctx = el.mmCanvas.getContext("2d");

// ============================================================================
// Sync & UI Updates (once per rendered frame, dirty-checked DOM writes, #30)
// ============================================================================
function syncPlayBuffersFromWasm() {
  hud = wasm.getHud();
  visibleTiles = wasm.readVisibleTiles();
  ashTimers = wasm.readAshTimers();
  collectedCrystals = wasm.readCollectedCrystals();
}

function syncBuffersFromWasm(includeEditor = false) {
  syncPlayBuffersFromWasm();
  if (includeEditor || activeTab === "mapmaker") {
    try {
      editorTiles = wasm.readEditorTiles();
    } catch {
      // Withheld during active Fog-of-War play (`FD-08`).
    }
  }
}

function resetRunUIState() {
  voleSamplesUs.length = 0;
  lastVoleUs = 0;
  avgVoleUs = 0;
  particles.length = 0;
  armed = true;
  queuedFlap = false;
  lastSealedProof = null;
  prevRevealedCols = hud.revealedCols;
  el.proofResult.classList.add("hidden");
  el.tamperResult.classList.add("hidden");
  el.claimResult.classList.add("hidden");
  el.voleCheatOut.classList.add("hidden");
  el.keeperCheatOut.classList.add("hidden");
  el.btnTamperScore.disabled = true;
  el.btnExportProof.disabled = true;
  el.btnClaimBounty.disabled = true;
  el.endOverlay.classList.add("hidden");
  el.startOverlay.classList.remove("hidden");
  setTextIfChanged(el.overlayTitle, hud.dungeonName);
  updateHudDom();
  if (!hud.fogEnabled || activeTab === "mapmaker") {
    refreshMapmakerExport();
  }
}

function updateHudDom() {
  if (!hud) return;
  setTextIfChanged(el.hdrFps, fpsEma.toFixed(1));
  setTextIfChanged(el.hdrVoleUs, `${avgVoleUs.toFixed(1)} µs`);
  setTextIfChanged(el.hdrVerifiedTicks, hud.voleTicksVerified);

  setTextIfChanged(el.cvAvgUs, `${avgVoleUs.toFixed(1)} µs/tick`);
  setTextIfChanged(el.cvLastUs, `${Math.round(avgVoleUs > 0 ? 1_000_000 / avgVoleUs : 0).toLocaleString()} Hz cap`);
  setTextIfChanged(el.cvTicks, hud.voleTicksVerified);
  setTextIfChanged(el.cvGates, hud.voleTotalGates);
  setTextIfChanged(el.cvBitmap, `seq ${hud.bitmapHighWater} (${hud.bitmapTail0.slice(-6)})`);
  setTextIfChanged(el.cvPktBytes, `${hud.voleLastPacketBytes} B`);
  setTextIfChanged(el.cvRoot, shortHex(hud.causalVoleRoot));
  el.cvRoot.title = hud.causalVoleRoot;

  setTextIfChanged(el.badgeFogState, hud.fogEnabled ? `FOG R=${hud.visionRadius}` : "OPEN MAP");
  el.badgeFogState.className = hud.fogEnabled ? "pill pill-gold" : "pill pill-cyan";
  setTextIfChanged(el.fogRevealed, `${hud.revealedCols} / ${GRID_W}`);
  setTextIfChanged(el.fogVerified, hud.merkleRevealsVerified);
  setTextIfChanged(el.fogProofBytes, `${hud.lastProofBytes} B`);
  setTextIfChanged(el.fogRejects, hud.merkleRejects);
  setTextIfChanged(el.fogRoot, shortHex(hud.dungeonRoot));
  el.fogRoot.title = hud.dungeonRoot;

  const drgStr = formatMicroDrg(hud.bountyAmountStr ?? hud.bountyAmount);
  setTextIfChanged(el.lblBountyDrg, drgStr);
  setTextIfChanged(el.bountyAppTag, shortHex(hud.bountyAppTag));
  el.bountyAppTag.title = hud.bountyAppTag;
  setTextIfChanged(el.bountyNoteCm, shortHex(hud.bountyNoteCommit));
  el.bountyNoteCm.title = hud.bountyNoteCommit;

  setTextIfChanged(el.mmRoot, hud.editorRoot);
  el.customBadge.classList.toggle("hidden", hud.presetId !== 99);
  for (const btn of el.presetBtns) {
    btn.classList.toggle("active", Number(btn.dataset.preset) === hud.presetId);
  }
}

function showEndOverlay() {
  const cleared = hud.status === STATUS.CLEARED;
  el.endKicker.textContent = cleared ? "EXIT GATE REACHED · BOUNTY WITNESS READY" : "COLLISION DETECTED · PARTIAL RUN SEALABLE";
  el.endTitle.textContent = cleared ? "DUNGEON CLEARED!" : "DREGGON CRASHED";
  el.endTitle.style.color = cleared ? "var(--green)" : "var(--ember)";
  el.endScore.textContent = String(hud.score);
  el.endTicks.textContent = String(hud.tick);
  el.endCrystals.textContent = `${hud.crystals}/${hud.totalCrystals}`;
  el.endPortals.textContent = String(hud.portalsUsed);
  el.endVoleUs.textContent = `${avgVoleUs.toFixed(1)} µs`;
  const drgStr = formatMicroDrg(hud.bountyAmountStr ?? hud.bountyAmount);
  el.endBountyStatus.textContent = cleared && hud.bountyEnabled ? `SEAL RUN FOR ${drgStr} DRG` : "LOCKED";
  el.endBountyStatus.style.color = cleared && hud.bountyEnabled ? "var(--gold)" : "var(--text-dim)";
  el.endOverlay.classList.remove("hidden");
}

function refreshMapmakerExport() {
  try {
    const exp = wasm.exportLevelCode();
    el.mmRoot.textContent = exp.editorRoot;
    el.txtLevelCode.value = exp.levelCode;
  } catch {
    // Level export withheld during active Fog-of-War play (`FD-08`).
  }
}

// ============================================================================
// Autopilot Helper (uses only visibleTiles — respects Fog-of-War!)
// ============================================================================
function computeAutopilotFlap() {
  if (!hud) return false;
  const curCol = hud.playerCol;
  let targetY = 6.5 * 65536;
  for (let dc = 0; dc <= 6; dc++) {
    const c = Math.min(GRID_W - 1, curCol + dc);
    if (!isColRevealed(c)) break;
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

// ============================================================================
// Core 60 Hz Deterministic Simulation + Real Causal VOLE Step
// ============================================================================
function triggerFlapInput() {
  if (activeTab !== "play" || !wasm || !hud) return;
  if (hud.status === STATUS.CLEARED || hud.status === STATUS.DEAD) return;
  if (armed) {
    armed = false;
    el.startOverlay.classList.add("hidden");
  }
  queuedFlap = true;
}

/** Execute ONE atomic lockstep physics + causal VOLE substep (no JSON parse / DOM write, #30). */
function stepSubstepCore(forceFlap = null) {
  if (!wasm || !hud || hud.status !== STATUS.RUNNING) return false;

  const flap = forceFlap !== null ? forceFlap : (queuedFlap || (autopilotOn && computeAutopilotFlap()));
  queuedFlap = false;

  const tv0 = performance.now();
  const advanced = wasm.stepFrame(flap);
  const voleUs = (performance.now() - tv0) * 1000;
  if (!advanced) return false;

  lastVoleUs = voleUs;
  voleSamplesUs.push(voleUs);
  if (voleSamplesUs.length > 60) voleSamplesUs.shift();
  avgVoleUs = voleSamplesUs.reduce((a, b) => a + b, 0) / voleSamplesUs.length;
  return true;
}

/** Sync play buffers + emit juice + update HUD once per rendered frame (`W5_10 #30`). */
function syncAndRenderFrameEffects() {
  syncPlayBuffersFromWasm();

  const wx = hud.xQ16 / 65536;
  const wy = hud.yQ16 / 65536;
  if (hud.events & EVT.FLAP) {
    spawnParticles(wx - 0.3, wy + 0.12, "#ff6a2b", 7, 2.2);
    spawnParticles(wx - 0.25, wy + 0.1, "#ffd447", 4, 1.5);
    synth.flap();
  }
  if (hud.events & EVT.CRYSTAL) {
    spawnParticles(wx, wy, "#ffd447", 14, 3.2);
    synth.crystal();
  }
  if (hud.events & EVT.PORTAL_WARP) {
    spawnParticles(hud.warpFromX / 65536, hud.warpFromY / 65536, "#2bff9e", 16, 3.5);
    spawnParticles(hud.warpToX / 65536, hud.warpToY / 65536, "#2ef2ff", 18, 3.8);
    synth.portal();
  }
  if (hud.events & EVT.ASH_COLLAPSE) {
    spawnParticles(wx + 1.8, wy, "#ff8b47", 12, 2.8);
    synth.ash();
  }
  if (hud.events & EVT.CLEAR) {
    spawnParticles(wx, wy, "#2bff9e", 28, 4.5);
    spawnParticles(wx, wy, "#ffd447", 20, 3.8);
    synth.clear();
    showEndOverlay();
  }
  if (hud.events & EVT.CRASH) {
    spawnParticles(wx, wy, "#ff3b5c", 22, 4.2);
    synth.crash();
    showEndOverlay();
  }

  if (hud.fogEnabled && hud.revealedCols > prevRevealedCols) {
    merkleToast = {
      text: `✓ 4-ARY MERKLE REVEAL COL #${hud.lastVerifiedCol} (${hud.lastProofBytes} B)`,
      ttl: 1.4,
    };
    prevRevealedCols = hud.revealedCols;
  }

  updateHudDom();
}

function stepOneFrame(forceFlap = null) {
  if (!stepSubstepCore(forceFlap)) return false;
  syncAndRenderFrameEffects();
  return true;
}

// ============================================================================
// Retro-Cyberpunk Canvas Renderer (Play Arena)
// ============================================================================
function renderArena() {
  const W = el.gameCanvas.width;
  const H = el.gameCanvas.height;
  gctx.clearRect(0, 0, W, H);

  // 1. Deep volcanic cavern gradient + parallax stalactites & cyber grid
  const bgGrad = gctx.createLinearGradient(0, 0, 0, H);
  bgGrad.addColorStop(0, "#090714");
  bgGrad.addColorStop(0.55, "#120c24");
  bgGrad.addColorStop(1, "#1e0d1f");
  gctx.fillStyle = bgGrad;
  gctx.fillRect(0, 0, W, H);

  const playerX = hud ? hud.xQ16 / 65536 : 2.5;
  const playerY = hud ? hud.yQ16 / 65536 : 6.0;
  const viewCols = W / TILE_PX; // ~21.8 columns visible
  const camX = Math.max(0, Math.min(GRID_W - viewCols, playerX - 5.2));

  // Parallax cyber horizon grid
  gctx.strokeStyle = "rgba(46, 242, 255, 0.055)";
  gctx.lineWidth = 1;
  const gxOff = -((camX * TILE_PX * 0.35) % 44);
  for (let x = gxOff; x < W; x += 44) {
    gctx.beginPath();
    gctx.moveTo(x, 0);
    gctx.lineTo(x, H);
    gctx.stroke();
  }
  for (let y = 0; y < H; y += 44) {
    gctx.beginPath();
    gctx.moveTo(0, y);
    gctx.lineTo(W, y);
    gctx.stroke();
  }

  // Distant glowing volcanic peaks parallax
  gctx.fillStyle = "rgba(42, 22, 68, 0.32)";
  gctx.beginPath();
  gctx.moveTo(0, H);
  for (let px = 0; px <= W + 80; px += 80) {
    const worldSample = px + camX * TILE_PX * 0.2;
    const peak = H - 70 - Math.abs(Math.sin(worldSample * 0.006)) * 120;
    gctx.lineTo(px, peak);
  }
  gctx.lineTo(W, H);
  gctx.closePath();
  gctx.fill();

  const colStart = Math.max(0, Math.floor(camX) - 1);
  const colEnd = Math.min(GRID_W - 1, Math.ceil(camX + viewCols) + 1);

  // 2. Render Visible Tiles + Fog-of-War Veil
  for (let c = colStart; c <= colEnd; c++) {
    const sx = (c - camX) * TILE_PX;
    const revealed = isColRevealed(c);

    if (!revealed) {
      // Strictly unrevealed Fog-of-War column!
      const fogGrad = gctx.createLinearGradient(sx, 0, sx + TILE_PX, H);
      fogGrad.addColorStop(0, "rgba(10, 8, 22, 0.96)");
      fogGrad.addColorStop(0.5, "rgba(20, 14, 42, 0.95)");
      fogGrad.addColorStop(1, "rgba(10, 8, 22, 0.96)");
      gctx.fillStyle = fogGrad;
      gctx.fillRect(sx, 0, TILE_PX + 1, H);

      gctx.strokeStyle = "rgba(46, 242, 255, 0.09)";
      gctx.strokeRect(sx + 0.5, 0.5, TILE_PX - 1, H - 1);

      // Encrypted hex veil glyph shimmer
      gctx.fillStyle = "rgba(46, 242, 255, 0.22)";
      gctx.font = "bold 11px monospace";
      gctx.textAlign = "center";
      for (let r = 1; r < GRID_H - 1; r += 2) {
        const glyph = ((c * 13 + r * 7 + Math.floor(animClock * 4)) & 0xFF)
          .toString(16)
          .padStart(2, "0")
          .toUpperCase();
        gctx.fillText(glyph, sx + TILE_PX / 2, r * TILE_PX + 28);
      }
      continue;
    }

    for (let r = 0; r < GRID_H; r++) {
      const t = visibleTiles[c * GRID_H + r];
      if (t === TILE.EMPTY) continue;
      const sy = r * TILE_PX;
      drawTile(gctx, t, sx, sy, TILE_PX, c, r, false);
    }
  }

  // Fog-of-War Merkle scanline frontier glow
  if (hud && hud.fogEnabled) {
    const frontierCol = Math.min(GRID_W, hud.playerCol + hud.visionRadius + 1);
    const fx = (frontierCol - camX) * TILE_PX;
    if (fx >= 0 && fx <= W) {
      const scanGrad = gctx.createLinearGradient(fx - 18, 0, fx + 12, 0);
      scanGrad.addColorStop(0, "rgba(46, 242, 255, 0)");
      scanGrad.addColorStop(0.6, "rgba(46, 242, 255, 0.55)");
      scanGrad.addColorStop(1, "rgba(46, 242, 255, 0)");
      gctx.fillStyle = scanGrad;
      gctx.fillRect(fx - 18, 0, 30, H);

      gctx.strokeStyle = "#2ef2ff";
      gctx.lineWidth = 2;
      gctx.beginPath();
      gctx.moveTo(fx, 0);
      gctx.lineTo(fx, H);
      gctx.stroke();

      gctx.fillStyle = "#2ef2ff";
      gctx.font = "bold 10px monospace";
      gctx.textAlign = "right";
      gctx.fillText("MERKLE FRUSTUM", fx - 6, 56);
    }
  }

  // 3. Particles
  for (let i = particles.length - 1; i >= 0; i--) {
    const p = particles[i];
    p.wx += p.vx;
    p.wy += p.vy;
    p.life -= 0.032;
    if (p.life <= 0) {
      particles.splice(i, 1);
      continue;
    }
    const px = (p.wx - camX) * TILE_PX;
    const py = p.wy * TILE_PX;
    gctx.globalAlpha = Math.max(0, p.life);
    gctx.fillStyle = p.color;
    gctx.fillRect(px - p.size / 2, py - p.size / 2, p.size, p.size);
  }
  gctx.globalAlpha = 1;

  // 4. Flappy DREGGon Sprite
  if (hud) {
    const px = (playerX - camX) * TILE_PX;
    const py = playerY * TILE_PX;
    drawDreggon(gctx, px, py, hud.vyQ16 / 65536, hud.status === STATUS.DEAD);
  }

  // 5. Crisp In-Canvas Arcade + VOLE HUD Overlay
  if (hud) {
    drawCanvasHud(gctx, W, H);
  }
}

function drawTile(ctx, t, sx, sy, sz, col, row, isMapmaker) {
  switch (t) {
    case TILE.OBSIDIAN: {
      // Beveled volcanic obsidian block + neon crimson crystal edges
      ctx.fillStyle = "#1a112b";
      ctx.fillRect(sx, sy, sz, sz);
      ctx.fillStyle = "#291844";
      ctx.fillRect(sx + 2, sy + 2, sz - 4, sz - 4);
      ctx.strokeStyle = "#ff2e93";
      ctx.lineWidth = isMapmaker ? 1 : 1.5;
      ctx.strokeRect(sx + 1, sy + 1, sz - 2, sz - 2);
      // Inner volcanic facet gleam
      ctx.fillStyle = "rgba(255, 46, 147, 0.22)";
      ctx.beginPath();
      ctx.moveTo(sx + 4, sy + sz - 4);
      ctx.lineTo(sx + sz / 2, sy + 6);
      ctx.lineTo(sx + sz - 4, sy + sz - 4);
      ctx.closePath();
      ctx.fill();
      break;
    }
    case TILE.UPDRAFT: {
      ctx.fillStyle = "rgba(46, 242, 255, 0.13)";
      ctx.fillRect(sx, sy, sz, sz);
      const phase = (animClock * 2.8 + col * 0.3) % 1;
      ctx.strokeStyle = "rgba(46, 242, 255, 0.72)";
      ctx.lineWidth = 2;
      for (let k = 0; k < 2; k++) {
        const off = ((phase + k * 0.5) % 1) * sz;
        const cy = sy + sz - off;
        ctx.beginPath();
        ctx.moveTo(sx + sz * 0.25, cy + 5);
        ctx.lineTo(sx + sz * 0.5, cy - 3);
        ctx.lineTo(sx + sz * 0.75, cy + 5);
        ctx.stroke();
      }
      break;
    }
    case TILE.DOWNDRAFT: {
      ctx.fillStyle = "rgba(138, 110, 255, 0.16)";
      ctx.fillRect(sx, sy, sz, sz);
      const phase = (animClock * 2.8 + col * 0.3) % 1;
      ctx.strokeStyle = "rgba(167, 139, 255, 0.8)";
      ctx.lineWidth = 2;
      for (let k = 0; k < 2; k++) {
        const off = ((phase + k * 0.5) % 1) * sz;
        const cy = sy + off;
        ctx.beginPath();
        ctx.moveTo(sx + sz * 0.25, cy - 4);
        ctx.lineTo(sx + sz * 0.5, cy + 4);
        ctx.lineTo(sx + sz * 0.75, cy - 4);
        ctx.stroke();
      }
      break;
    }
    case TILE.ASH: {
      const timer = isMapmaker ? 0 : ashTimers[col * GRID_H + row];
      const collapseTicks = hud ? hud.ashCollapseTicks : 33;
      if (!isMapmaker && timer >= collapseTicks) {
        // Collapsed — faint drifting ash outline showing passable cleared tile
        ctx.strokeStyle = "rgba(255, 106, 43, 0.2)";
        ctx.setLineDash([3, 3]);
        ctx.strokeRect(sx + 4, sy + 4, sz - 8, sz - 8);
        ctx.setLineDash([]);
        break;
      }
      const frac = timer / collapseTicks;
      const shake = frac > 0 ? Math.sin(animClock * 65 + row) * 2.5 * frac : 0;
      ctx.fillStyle = frac > 0 ? "#4d2f28" : "#3b3036";
      ctx.fillRect(sx + 1 + shake, sy + 1, sz - 2, sz - 2);
      ctx.strokeStyle = frac > 0 ? "#ff6a2b" : "#9c7c72";
      ctx.lineWidth = 1.5;
      ctx.strokeRect(sx + 1.5 + shake, sy + 1.5, sz - 3, sz - 3);
      // Glowing magma fissures proportional to countdown
      ctx.strokeStyle = frac > 0 ? "#ffd447" : "rgba(255, 106, 43, 0.5)";
      ctx.beginPath();
      ctx.moveTo(sx + 6 + shake, sy + 6);
      ctx.lineTo(sx + sz * 0.45 + shake, sy + sz * 0.52);
      ctx.lineTo(sx + sz - 6 + shake, sy + sz - 7);
      ctx.moveTo(sx + sz - 8 + shake, sy + 8);
      ctx.lineTo(sx + sz * 0.48 + shake, sy + sz * 0.52);
      ctx.stroke();
      if (frac > 0 && !isMapmaker) {
        ctx.fillStyle = "#ff6a2b";
        ctx.fillRect(sx + 3, sy + sz - 5, (sz - 6) * (1 - frac), 3);
      }
      break;
    }
    case TILE.PORTAL_A_IN:
    case TILE.PORTAL_A_OUT:
    case TILE.PORTAL_B_IN:
    case TILE.PORTAL_B_OUT: {
      const isA = t === TILE.PORTAL_A_IN || t === TILE.PORTAL_A_OUT;
      const isIn = t === TILE.PORTAL_A_IN || t === TILE.PORTAL_B_IN;
      const primary = isA ? "#2bff9e" : "#ff2e93";
      const secondary = isA ? "#2ef2ff" : "#ffd447";
      const cx = sx + sz / 2;
      const cy = sy + sz / 2;
      const rad = sz * 0.41;

      ctx.save();
      ctx.translate(cx, cy);
      ctx.rotate(animClock * (isIn ? 3.5 : -2.6));
      ctx.strokeStyle = primary;
      ctx.lineWidth = isIn ? 3 : 2;
      ctx.beginPath();
      ctx.arc(0, 0, rad, 0, Math.PI * 1.55);
      ctx.stroke();

      ctx.strokeStyle = secondary;
      ctx.lineWidth = 2;
      ctx.beginPath();
      ctx.arc(0, 0, rad * 0.62, Math.PI * 0.3, Math.PI * 1.9);
      ctx.stroke();
      ctx.restore();

      ctx.fillStyle = primary;
      ctx.font = `bold ${isMapmaker ? 9 : 11}px monospace`;
      ctx.textAlign = "center";
      ctx.textBaseline = "middle";
      ctx.fillText(isA ? (isIn ? "A▶" : "◀A") : (isIn ? "B▶" : "◀B"), cx, cy);
      ctx.textBaseline = "alphabetic";
      break;
    }
    case TILE.CRYSTAL: {
      if (!isMapmaker && isCrystalCollected(col, row)) break;
      const cx = sx + sz / 2;
      const bob = isMapmaker ? 0 : Math.sin(animClock * 5 + col) * 3;
      const cy = sy + sz / 2 + bob;
      const r = sz * 0.3;
      ctx.fillStyle = "rgba(255, 212, 71, 0.22)";
      ctx.beginPath();
      ctx.arc(cx, cy, r * 1.45, 0, Math.PI * 2);
      ctx.fill();

      ctx.fillStyle = "#ffd447";
      ctx.strokeStyle = "#fff7cc";
      ctx.lineWidth = 1.5;
      ctx.beginPath();
      ctx.moveTo(cx, cy - r);
      ctx.lineTo(cx + r * 0.72, cy);
      ctx.lineTo(cx, cy + r);
      ctx.lineTo(cx - r * 0.72, cy);
      ctx.closePath();
      ctx.fill();
      ctx.stroke();
      break;
    }
    case TILE.EXIT: {
      const pulse = 0.55 + 0.35 * Math.sin(animClock * 4.5 + row * 0.6);
      ctx.fillStyle = `rgba(43, 255, 158, ${0.22 + pulse * 0.25})`;
      ctx.fillRect(sx, sy, sz, sz);
      ctx.strokeStyle = "#ffd447";
      ctx.lineWidth = 2;
      ctx.strokeRect(sx + 2, sy + 2, sz - 4, sz - 4);
      ctx.fillStyle = "#ffffff";
      ctx.font = `bold ${isMapmaker ? 9 : 10}px monospace`;
      ctx.textAlign = "center";
      ctx.fillText("EXIT", sx + sz / 2, sy + sz / 2 + 3);
      break;
    }
  }
}

function drawDreggon(ctx, x, y, vy, dead) {
  ctx.save();
  ctx.translate(x, y);
  const tilt = Math.max(-0.55, Math.min(0.65, vy * 2.6));
  ctx.rotate(tilt);

  // Flame jet behind tail when flapping upward
  if (!dead && vy < -0.02) {
    ctx.fillStyle = "#ff6a2b";
    ctx.beginPath();
    ctx.moveTo(-18, 2);
    ctx.lineTo(-32 - Math.random() * 8, -3);
    ctx.lineTo(-27, 7);
    ctx.closePath();
    ctx.fill();
    ctx.fillStyle = "#ffd447";
    ctx.beginPath();
    ctx.moveTo(-18, 2);
    ctx.lineTo(-25 - Math.random() * 5, 1);
    ctx.lineTo(-22, 5);
    ctx.closePath();
    ctx.fill();
  }

  // Animated cyber-dragon wing
  const wingFlap = dead ? 0.4 : Math.sin(animClock * 20) * 9 - vy * 30;
  ctx.fillStyle = dead ? "#6b3848" : "#ff2e93";
  ctx.strokeStyle = "#2ef2ff";
  ctx.lineWidth = 1.5;
  ctx.beginPath();
  ctx.moveTo(-4, -4);
  ctx.lineTo(-15, -18 + wingFlap);
  ctx.lineTo(6, -12 + wingFlap * 0.5);
  ctx.closePath();
  ctx.fill();
  ctx.stroke();

  // Spiked tail
  ctx.strokeStyle = "#ff6a2b";
  ctx.lineWidth = 3;
  ctx.beginPath();
  ctx.moveTo(-12, 3);
  ctx.lineTo(-21, 5 + Math.sin(animClock * 16) * 2.5);
  ctx.stroke();

  // Body (armored obsidian-ember dragon torso)
  ctx.fillStyle = dead ? "#553344" : "#25144a";
  ctx.strokeStyle = dead ? "#ff3b5c" : "#ff6a2b";
  ctx.lineWidth = 2;
  ctx.beginPath();
  ctx.roundRect(-14, -10, 28, 20, 7);
  ctx.fill();
  ctx.stroke();

  // Ember belly plates
  ctx.fillStyle = "#ffd447";
  ctx.fillRect(-7, 4, 14, 4);

  // Snout + horns
  ctx.fillStyle = "#2ef2ff";
  ctx.beginPath();
  ctx.moveTo(-4, -10);
  ctx.lineTo(-8, -17);
  ctx.lineTo(1, -10);
  ctx.closePath();
  ctx.fill();

  // Glowing neon eye
  ctx.fillStyle = dead ? "#ff3b5c" : "#2ef2ff";
  ctx.beginPath();
  ctx.arc(7, -3, 3.3, 0, Math.PI * 2);
  ctx.fill();
  ctx.fillStyle = "#ffffff";
  ctx.beginPath();
  ctx.arc(8, -4, 1.2, 0, Math.PI * 2);
  ctx.fill();

  ctx.restore();
}

function drawCanvasHud(ctx, W, _H) {
  // Top-left arcade stats
  ctx.fillStyle = "rgba(8, 7, 16, 0.78)";
  ctx.strokeStyle = "rgba(46, 242, 255, 0.4)";
  ctx.lineWidth = 1;
  ctx.beginPath();
  ctx.roundRect(12, 10, 290, 40, 7);
  ctx.fill();
  ctx.stroke();

  ctx.font = "bold 12px monospace";
  ctx.textAlign = "left";
  ctx.fillStyle = "#ffd447";
  ctx.fillText(`SCORE ${hud.score}`, 22, 27);
  ctx.fillStyle = "#2ef2ff";
  ctx.fillText(`SHARDS ${hud.crystals}/${hud.totalCrystals}`, 118, 27);
  ctx.fillStyle = "#2bff9e";
  ctx.fillText(`COL ${hud.playerCol}/${GRID_W}`, 226, 27);

  ctx.font = "10.5px monospace";
  ctx.fillStyle = "#b8b3d6";
  ctx.fillText(`TICK ${hud.tick} · PORTALS ${hud.portalsUsed} · ASH ${hud.ashCollapsed}`, 22, 43);

  // Top-right live VOLE µs/tick sparkline box
  ctx.fillStyle = "rgba(8, 7, 16, 0.82)";
  ctx.strokeStyle = "rgba(43, 255, 158, 0.45)";
  ctx.beginPath();
  ctx.roundRect(W - 236, 10, 224, 46, 7);
  ctx.fill();
  ctx.stroke();

  ctx.font = "bold 11px monospace";
  ctx.fillStyle = "#2bff9e";
  ctx.textAlign = "left";
  ctx.fillText(`VOLE ${avgVoleUs.toFixed(1)} µs/f`, W - 226, 26);
  ctx.fillStyle = "#2ef2ff";
  ctx.textAlign = "right";
  ctx.fillText(`${fpsEma.toFixed(0)} Hz`, W - 20, 26);

  // Sparkline bars
  const sx0 = W - 226;
  const syBase = 50;
  const maxBar = Math.max(50, ...voleSamplesUs);
  for (let i = 0; i < voleSamplesUs.length; i++) {
    const v = voleSamplesUs[i];
    const bh = Math.max(2, Math.min(18, (v / maxBar) * 18));
    ctx.fillStyle = v <= 50 ? "#2bff9e" : "#ffd447";
    ctx.fillRect(sx0 + i * 3.4, syBase - bh, 2.4, bh);
  }

  // Merkle reveal toast placed cleanly at bottom-center (never overlaps top HUD!)
  if (merkleToast.ttl > 0) {
    merkleToast.ttl -= 0.016;
    ctx.fillStyle = "rgba(10, 22, 34, 0.88)";
    ctx.strokeStyle = "#2ef2ff";
    ctx.beginPath();
    ctx.roundRect(W / 2 - 205, _H - 36, 410, 26, 6);
    ctx.fill();
    ctx.stroke();
    ctx.fillStyle = "#2ef2ff";
    ctx.font = "bold 11px monospace";
    ctx.textAlign = "center";
    ctx.fillText(merkleToast.text, W / 2, _H - 19);
  }
}

// ============================================================================
// Interactive Dungeon Mapmaker Renderer & Paint Events
// ============================================================================
function renderMapmaker() {
  const W = el.mmCanvas.width;
  const H = el.mmCanvas.height;
  mmctx.clearRect(0, 0, W, H);
  mmctx.fillStyle = "#090813";
  mmctx.fillRect(0, 0, W, H);

  // Top 4-ary Merkle group ruler
  mmctx.fillStyle = "#120f24";
  mmctx.fillRect(0, 0, W, MM_TOP_RULER);
  for (let c = 0; c < GRID_W; c++) {
    const x = c * MM_CELL;
    if (c % 4 === 0) {
      mmctx.strokeStyle = "rgba(46, 242, 255, 0.38)";
      mmctx.beginPath();
      mmctx.moveTo(x + 0.5, 0);
      mmctx.lineTo(x + 0.5, H);
      mmctx.stroke();

      mmctx.fillStyle = "#2ef2ff";
      mmctx.font = "bold 10px monospace";
      mmctx.textAlign = "left";
      mmctx.fillText(`Q${c >> 2}:c${c}`, x + 4, 15);
    } else {
      mmctx.strokeStyle = "rgba(255, 255, 255, 0.06)";
      mmctx.beginPath();
      mmctx.moveTo(x + 0.5, MM_TOP_RULER);
      mmctx.lineTo(x + 0.5, H);
      mmctx.stroke();
    }
  }

  for (let r = 0; r <= GRID_H; r++) {
    const y = MM_TOP_RULER + r * MM_CELL;
    mmctx.strokeStyle = "rgba(255, 255, 255, 0.08)";
    mmctx.beginPath();
    mmctx.moveTo(0, y + 0.5);
    mmctx.lineTo(W, y + 0.5);
    mmctx.stroke();
  }

  // Draw tiles + track portal links for visual connector arrows!
  const portals = { aIn: [], aOut: null, bIn: [], bOut: null };
  for (let c = 0; c < GRID_W; c++) {
    for (let r = 0; r < GRID_H; r++) {
      const t = editorTiles[c * GRID_H + r];
      const sx = c * MM_CELL;
      const sy = MM_TOP_RULER + r * MM_CELL;
      if (t !== TILE.EMPTY) {
        drawTile(mmctx, t, sx, sy, MM_CELL, c, r, true);
      }
      if (t === TILE.PORTAL_A_IN) portals.aIn.push([c, r]);
      if (t === TILE.PORTAL_A_OUT) portals.aOut = [c, r];
      if (t === TILE.PORTAL_B_IN) portals.bIn.push([c, r]);
      if (t === TILE.PORTAL_B_OUT) portals.bOut = [c, r];
    }
  }

  // Draw start marker (col 2, row 6)
  mmctx.strokeStyle = "#ffd447";
  mmctx.lineWidth = 2;
  mmctx.strokeRect(2 * MM_CELL + 2, MM_TOP_RULER + 6 * MM_CELL + 2, MM_CELL - 4, MM_CELL - 4);
  mmctx.fillStyle = "#ffd447";
  mmctx.font = "bold 9px monospace";
  mmctx.textAlign = "center";
  mmctx.fillText("START", 2.5 * MM_CELL, MM_TOP_RULER + 6.5 * MM_CELL + 3);

  // Portal link curves
  const drawPortalArc = (fromList, toCell, color) => {
    if (!toCell || fromList.length === 0) return;
    const mid = fromList[Math.floor(fromList.length / 2)];
    const x1 = (mid[0] + 0.5) * MM_CELL;
    const y1 = MM_TOP_RULER + (mid[1] + 0.5) * MM_CELL;
    const x2 = (toCell[0] + 0.5) * MM_CELL;
    const y2 = MM_TOP_RULER + (toCell[1] + 0.5) * MM_CELL;
    mmctx.save();
    mmctx.strokeStyle = color;
    mmctx.lineWidth = 2;
    mmctx.setLineDash([5, 4]);
    mmctx.beginPath();
    mmctx.moveTo(x1, y1);
    mmctx.quadraticCurveTo((x1 + x2) / 2, Math.min(y1, y2) - 40, x2, y2);
    mmctx.stroke();
    mmctx.restore();
  };
  drawPortalArc(portals.aIn, portals.aOut, "#2bff9e");
  drawPortalArc(portals.bIn, portals.bOut, "#ff2e93");

  // Hover reticle
  if (mmHover.col >= 0 && mmHover.col < GRID_W && mmHover.row >= 0 && mmHover.row < GRID_H) {
    mmctx.strokeStyle = "#ffffff";
    mmctx.lineWidth = 2;
    mmctx.strokeRect(
      mmHover.col * MM_CELL + 1,
      MM_TOP_RULER + mmHover.row * MM_CELL + 1,
      MM_CELL - 2,
      MM_CELL - 2,
    );
  }
}

function mapmakerCoordsFromEvent(ev) {
  const rect = el.mmCanvas.getBoundingClientRect();
  const scaleX = el.mmCanvas.width / rect.width;
  const scaleY = el.mmCanvas.height / rect.height;
  const x = (ev.clientX - rect.left) * scaleX;
  const y = (ev.clientY - rect.top) * scaleY;
  const col = Math.floor(x / MM_CELL);
  const row = Math.floor((y - MM_TOP_RULER) / MM_CELL);
  return { col, row };
}

function paintMapmakerCell(col, row, kind) {
  if (col < 0 || col >= GRID_W || row < 0 || row >= GRID_H) return;
  const res = wasm.mapmakerSetTile(col, row, kind);
  editorTiles = wasm.readEditorTiles();
  el.mmRoot.textContent = res.editorRoot;
  el.txtLevelCode.value = res.levelCode;
  el.mmShareStatus.textContent = `Painted (${col},${row}) · ${res.crystals} shards`;
  renderMapmaker();
}

// ============================================================================
// Main 60 Hz RequestAnimationFrame Loop
// ============================================================================
function tickLoop(ts) {
  if (lastRafTs === 0) lastRafTs = ts;
  const dt = Math.min(50, Math.max(0, ts - lastRafTs));
  lastRafTs = ts;
  if (dt > 0) {
    const instFps = 1000 / dt;
    fpsEma = fpsEma * 0.9 + Math.min(120, instFps) * 0.1;
  }
  animClock += dt / 1000;

  if (activeTab === "play" && !armed && hud && hud.status === STATUS.RUNNING) {
    accumMs += dt;
    let substeps = 0;
    let advancedAny = false;
    while (accumMs >= FIXED_DT_MS && substeps < 3) {
      if (!stepSubstepCore()) break;
      advancedAny = true;
      accumMs -= FIXED_DT_MS;
      substeps++;
    }
    if (advancedAny) {
      // Sync WASM buffers & update HUD ONCE per rendered RAF frame (`W5_10 #30`).
      syncAndRenderFrameEffects();
    }
  } else {
    accumMs = 0;
  }

  if (activeTab === "play") {
    renderArena();
  } else {
    renderMapmaker();
  }
  setTextIfChanged(el.hdrFps, fpsEma.toFixed(1));
  requestAnimationFrame(tickLoop);
}

// ============================================================================
// Actions & Event Wiring
// ============================================================================
function switchTab(tab) {
  activeTab = tab;
  el.tabPlay.classList.toggle("active", tab === "play");
  el.tabMapmaker.classList.toggle("active", tab === "mapmaker");
  el.tabPlay.setAttribute("aria-selected", String(tab === "play"));
  el.tabMapmaker.setAttribute("aria-selected", String(tab === "mapmaker"));
  el.panelPlay.classList.toggle("active", tab === "play");
  el.panelMapmaker.classList.toggle("active", tab === "mapmaker");
  if (tab === "mapmaker") {
    editorTiles = wasm.readEditorTiles();
    refreshMapmakerExport();
    renderMapmaker();
  }
}

function loadPreset(presetId, overrideFog = null) {
  currentPreset = presetId;
  const fog = overrideFog !== null ? overrideFog : (presetId === 2 ? true : el.chkFog.checked);
  el.chkFog.checked = fog;
  let microDrg = 250n * MICRO_DRG_SCALE;
  try {
    microDrg = parseDrgToMicroDrg(el.inputBountyDrg.value || "250");
  } catch {
    el.inputBountyDrg.value = "250";
  }
  const bountyOn = el.chkBounty.checked && microDrg > 0n;
  el.chkBounty.checked = bountyOn;
  wasm.loadBuiltin(presetId, fog, bountyOn, bountyOn ? microDrg : 0n);
  syncBuffersFromWasm(!fog);
  resetRunUIState();
}

function runSealProof() {
  if (!wasm) return;
  const profileId = parseInt(el.selProfile.value, 10);
  const res = wasm.sealRunProof(Number.isNaN(profileId) ? 2 : profileId);
  lastSealedProof = res;

  el.proofResult.classList.remove("hidden");
  el.tamperResult.classList.add("hidden");
  el.claimResult.classList.add("hidden");
  el.btnTamperScore.disabled = false;
  el.btnExportProof.disabled = false;
  el.btnClaimBounty.disabled = !res.bountyClaimable;

  el.prStatusBadge.textContent = res.verified ? "VERIFIED PASS (LOCAL)" : "FAILED";
  el.prStatusBadge.className = res.verified ? "pill pill-green" : "pill pill-danger";
  el.prProfileLbl.textContent = `${res.profile} · ${res.rbrBits.map((b) => Math.round(b)).join("/")}b RBR`;
  el.prBytes.textContent = `${res.proofBytes.toLocaleString()} B (${res.wireBytes.toLocaleString()} B wire)`;
  el.prProveMs.textContent = `${res.proveMs.toFixed(2)} ms`;
  el.prVerifyMs.textContent = `${res.verifyMs.toFixed(2)} ms`;
  el.prQrom.textContent = res.qromBits > 0
    ? `${res.qromBits.toFixed(1)}b QROM`
    : `${Math.min(...res.rbrBits).toFixed(0)}b RBR`;
  el.prScore.textContent = `${res.finalScore} (${res.cleared ? "CLEARED" : "PARTIAL"})`;
  const drgStr = formatMicroDrg(res.bountyAmountStr ?? res.bountyAmount);
  el.prBounty.textContent = res.bountyClaimable
    ? `WITNESS READY (${drgStr} DRG target)`
    : "LOCKED (not cleared)";
  el.prBounty.style.color = res.bountyClaimable ? "var(--gold)" : "var(--text-dim)";
  el.prTape.textContent = shortHex(res.inputTapeCommit);
  el.prAttest.textContent = shortHex(res.attestationDigest);
  return res;
}

async function exportPortableProof() {
  if (!wasm || !lastSealedProof) return null;
  const bundle = wasm.exportSealedProof();
  const payload = JSON.stringify(bundle, null, 2);
  if (navigator.clipboard) {
    await navigator.clipboard.writeText(payload).catch(() => {});
  }
  el.claimResult.classList.remove("hidden");
  el.claimResult.className = "probe-out reject-ok";
  el.claimResult.textContent =
    `Exported ${bundle.format} portable proof (${bundle.wireBytes.toLocaleString()} B, nullifier ${shortHex(bundle.bountyNullifier)})`;
  return bundle;
}

async function submitBountyClaim(overrideUrl = null) {
  if (!wasm || !lastSealedProof) return null;
  const bundle = wasm.exportSealedProof();
  const submitted = lastSealedProof;
  const endpoint = (overrideUrl || el.inputClaimUrl?.value || "http://127.0.0.1:47920/v1/flappy/bounty").trim();
  el.claimResult.classList.remove("hidden");
  el.claimResult.className = "probe-out";
  el.claimResult.textContent = `Submitting FDRP0002 proof to ${endpoint}…`;
  try {
    const resp = await fetch(endpoint, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({
        action: "claim",
        dungeon_root_hex: bundle.dungeonRoot,
        escrow_id_hex: bundle.escrowId,
        prover_pk_commit_hex: bundle.proverPkCommit,
        proof_hex: bundle.proofHex,
      }),
    });
    const data = await resp.json().catch(() => ({ error: `HTTP ${resp.status}` }));
    if (submitted !== lastSealedProof) return { ok: false, status: resp.status, data };
    if (!resp.ok || !matchesClaim(bundle, data)) {
      el.claimResult.className = "probe-out";
      el.claimResult.textContent = resp.ok
        ? "Claim outcome unknown. The daemon receipt does not match this run."
        : `Daemon returned HTTP ${resp.status} · ${data?.error || "claim unconfirmed"}`;
      return { ok: false, status: resp.status, data };
    }
    el.claimResult.className = "probe-out reject-ok";
    el.claimResult.textContent =
      `Daemon accepted proof · local reference ${data.claim_tx_id} · nullifier ${shortHex(data.bounty_nullifier_hex)}`;
    el.prBounty.textContent = `PROOF ACCEPTED · NO PAYOUT CONFIRMED`;
    el.prBounty.style.color = "var(--green)";
    el.btnClaimBounty.disabled = true;
    return { ok: true, status: resp.status, data };
  } catch (err) {
    if (submitted !== lastSealedProof) return { ok: false, error: String(err) };
    el.claimResult.className = "probe-out";
    el.claimResult.textContent = `Claim outcome unknown · ${err.message || err}`;
    return { ok: false, error: String(err) };
  }
}

function runTamperScore9999() {
  if (!wasm || !lastSealedProof) return;
  const res = wasm.verifyTamperedScore(9999);
  el.tamperResult.classList.remove("hidden");
  el.tamperResult.className = "probe-out reject-ok";
  el.tamperResult.textContent =
    `REJECTED! DevTools score=${res.tamperedScore} (true=${res.originalScore}) failed ` +
    `MicroVoleith verification: ${res.verifierError}`;
  return res;
}

function wireEvents() {
  el.tabPlay.addEventListener("click", () => switchTab("play"));
  el.tabMapmaker.addEventListener("click", () => switchTab("mapmaker"));

  el.btnSfx.addEventListener("click", () => {
    const on = synth.toggle();
    el.btnSfx.textContent = `SFX: ${on ? "ON" : "OFF"}`;
    el.btnSfx.classList.toggle("on", on);
  });

  for (const btn of el.presetBtns) {
    btn.addEventListener("click", () => loadPreset(Number(btn.dataset.preset)));
  }

  el.chkFog.addEventListener("change", () => {
    wasm.restartRun(el.chkFog.checked);
    syncBuffersFromWasm();
    resetRunUIState();
  });

  el.chkBounty.addEventListener("change", () => {
    try {
      const microDrg = parseDrgToMicroDrg(el.inputBountyDrg.value || "250");
      const enable = el.chkBounty.checked && microDrg > 0n;
      el.chkBounty.checked = enable;
      if (hud && hud.tick > 0) {
        // Bounty terms lock at run genesis (`FD-04`); start a fresh run with new terms.
        wasm.restartRun(el.chkFog.checked);
      }
      wasm.setBounty(enable, enable ? microDrg : 0n);
      syncPlayBuffersFromWasm();
      updateHudDom();
    } catch (err) {
      el.mmShareStatus.textContent = `Bounty error: ${err.message}`;
    }
  });

  el.btnAutopilot.addEventListener("click", () => {
    autopilotOn = !autopilotOn;
    el.btnAutopilot.textContent = `Autopilot: ${autopilotOn ? "ON" : "OFF"}`;
    if (autopilotOn && armed) {
      armed = false;
      el.startOverlay.classList.add("hidden");
    }
  });

  const doRestart = () => {
    wasm.restartRun(el.chkFog.checked);
    syncBuffersFromWasm();
    resetRunUIState();
  };
  el.btnRestart.addEventListener("click", doRestart);
  el.btnOverlayRetry.addEventListener("click", doRestart);
  el.btnOverlayStart.addEventListener("click", () => triggerFlapInput());
  el.btnOverlaySeal.addEventListener("click", () => runSealProof());

  el.gameCanvas.addEventListener("pointerdown", (ev) => {
    ev.preventDefault();
    triggerFlapInput();
  });

  window.addEventListener("keydown", (ev) => {
    if (ev.target && (ev.target.tagName === "TEXTAREA" || ev.target.tagName === "INPUT")) return;
    if (activeTab === "play") {
      if (ev.code === "Space" || ev.code === "ArrowUp" || ev.code === "KeyW") {
        ev.preventDefault();
        triggerFlapInput();
      } else if (ev.code === "KeyR") {
        ev.preventDefault();
        doRestart();
      }
    } else if (activeTab === "mapmaker") {
      const keyMap = {
        Digit0: 0, Digit1: 1, Digit2: 2, Digit3: 3, Digit4: 4,
        Digit5: 5, Digit6: 6, Digit7: 7, Digit8: 8, Digit9: 9, KeyE: 10,
      };
      if (ev.code in keyMap) {
        selectedTile = keyMap[ev.code];
        for (const b of el.paletteBtns) {
          b.classList.toggle("active", Number(b.dataset.tile) === selectedTile);
        }
      }
    }
  });

  // Cryptographic probe & proof buttons
  el.btnTestVoleCheat.addEventListener("click", () => {
    const res = wasm.testCausalVoleCheat();
    el.voleCheatOut.classList.remove("hidden");
    el.voleCheatOut.className = "probe-out reject-ok";
    el.voleCheatOut.textContent = `REJECTED! Forged vy_next caught immediately: ${res.error}`;
  });

  el.btnTestKeeper.addEventListener("click", () => {
    const res = wasm.testKeeperCheat();
    syncBuffersFromWasm();
    updateHudDom();
    el.keeperCheatOut.classList.remove("hidden");
    el.keeperCheatOut.className = "probe-out reject-ok";
    el.keeperCheatOut.textContent = res.reason;
  });

  el.btnSealProof.addEventListener("click", () => runSealProof());
  el.btnExportProof.addEventListener("click", () => { exportPortableProof(); });
  el.btnClaimBounty.addEventListener("click", () => { submitBountyClaim(); });
  el.btnTamperScore.addEventListener("click", () => runTamperScore9999());

  // Mapmaker wiring
  for (const b of el.paletteBtns) {
    b.addEventListener("click", () => {
      selectedTile = Number(b.dataset.tile);
      for (const x of el.paletteBtns) x.classList.toggle("active", x === b);
    });
  }

  el.mmCanvas.addEventListener("contextmenu", (ev) => ev.preventDefault());
  el.mmCanvas.addEventListener("pointerdown", (ev) => {
    mmPainting = true;
    mmPaintKind = ev.button === 2 ? TILE.EMPTY : selectedTile;
    const { col, row } = mapmakerCoordsFromEvent(ev);
    paintMapmakerCell(col, row, mmPaintKind);
  });
  el.mmCanvas.addEventListener("pointermove", (ev) => {
    const { col, row } = mapmakerCoordsFromEvent(ev);
    mmHover = { col, row };
    if (mmPainting) {
      paintMapmakerCell(col, row, mmPaintKind);
    } else {
      renderMapmaker();
    }
  });
  window.addEventListener("pointerup", () => { mmPainting = false; });

  el.btnMmClear.addEventListener("click", () => {
    const res = wasm.mapmakerClear();
    editorTiles = wasm.readEditorTiles();
    el.mmRoot.textContent = res.editorRoot;
    el.txtLevelCode.value = res.levelCode;
    el.mmShareStatus.textContent = "Cleared grid";
    renderMapmaker();
  });

  for (const b of el.mmLoadPresetBtns) {
    b.addEventListener("click", () => {
      loadPreset(Number(b.dataset.preset));
      renderMapmaker();
      el.mmShareStatus.textContent = `Loaded preset ${Number(b.dataset.preset) + 1}`;
    });
  }

  el.btnTestFly.addEventListener("click", () => {
    wasm.restartRun(el.chkFog.checked);
    syncBuffersFromWasm();
    resetRunUIState();
    switchTab("play");
  });

  el.btnApplyBounty.addEventListener("click", () => {
    try {
      const microDrg = parseDrgToMicroDrg(el.inputBountyDrg.value || "0");
      const enable = microDrg > 0n;
      el.chkBounty.checked = enable;
      if (hud && hud.tick > 0) {
        wasm.restartRun(el.chkFog.checked);
      }
      wasm.setBounty(enable, microDrg);
      syncPlayBuffersFromWasm();
      updateHudDom();
      el.mmShareStatus.textContent = `Set ${formatMicroDrg(microDrg)} DRG target in run terms`;
    } catch (err) {
      el.mmShareStatus.textContent = `Invalid bounty amount: ${err.message}`;
    }
  });

  el.btnCopyCode.addEventListener("click", async () => {
    const exp = wasm.exportLevelCode();
    el.txtLevelCode.value = exp.levelCode;
    if (navigator.clipboard) {
      await navigator.clipboard.writeText(exp.levelCode).catch(() => {});
    }
    el.mmShareStatus.textContent = `Copied ${exp.levelCode.length} chars`;
  });

  el.btnExportJson.addEventListener("click", () => {
    const exp = wasm.exportLevelCode();
    el.txtLevelCode.value = JSON.stringify(exp, null, 2);
    el.mmShareStatus.textContent = "Exported JSON";
  });

  el.btnImportCode.addEventListener("click", () => {
    let raw = el.txtLevelCode.value.trim();
    try {
      if (raw.startsWith("{")) {
        const parsed = JSON.parse(raw);
        raw = parsed.levelCode;
      }
      wasm.importLevelCode(raw, el.chkFog.checked);
      syncBuffersFromWasm();
      resetRunUIState();
      renderMapmaker();
      el.mmShareStatus.textContent = `Imported! Root ${shortHex(hud.dungeonRoot)}`;
    } catch (err) {
      el.mmShareStatus.textContent = `Import error: ${err.message}`;
    }
  });
}

// ============================================================================
// Bootstrap
// ============================================================================
async function main() {
  wasm = await FlappyWasm.load();
  wireEvents();
  loadPreset(0, false);

  // Expose clean inspection/automation hook on window for testing
  window.__flappyDreggon = {
    getHud: () => hud,
    getVoleStats: () => ({ avgVoleUs, lastVoleUs, samples: voleSamplesUs.length }),
    stepDeterministic: (n, flapFn) => {
      armed = false;
      el.startOverlay.classList.add("hidden");
      let stepped = 0;
      for (let i = 0; i < n; i++) {
        const f = typeof flapFn === "function" ? flapFn(i, hud) : computeAutopilotFlap();
        if (!stepOneFrame(f)) break;
        stepped++;
      }
      renderArena();
      return { stepped, hud, avgVoleUs };
    },
    sealProof: (profileId = 2) => {
      el.selProfile.value = String(profileId);
      return runSealProof();
    },
    exportProof: () => exportPortableProof(),
    claimBounty: (url) => submitBountyClaim(url),
    parseDrgToMicroDrg,
    tamperScore: (score = 9999) => runTamperScore9999(),
    testKeeperCheat: () => {
      el.btnTestKeeper.click();
      return el.keeperCheatOut.textContent;
    },
    testVoleCheat: () => {
      el.btnTestVoleCheat.click();
      return el.voleCheatOut.textContent;
    },
    paintCell: (c, r, kind) => paintMapmakerCell(c, r, kind),
  };

  requestAnimationFrame(tickLoop);
}

main().catch((err) => {
  console.error("Flappy DREGGon boot failed:", err);
  const pre = document.createElement("pre");
  pre.style.cssText = "color:#ff5577;padding:24px";
  pre.textContent = `Flappy DREGGon WASM init failed:\n${err && err.stack ? err.stack : String(err)}`;
  document.body.replaceChildren(pre);
});
