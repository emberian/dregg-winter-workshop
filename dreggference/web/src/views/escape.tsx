// SPDX-License-Identifier: AGPL-3.0-or-later
// Frozen-vault exit door (`#/you/escape`), lazy-loaded with `escape.wasm`.
// Works for passkey wallets, recovery-code wallets, and Solana-wallet accounts — even when every
// node of the network is switched off — using either one surviving light client (`solana-squared follow`)
// OR coded ZODA stripes (`SSQZODA1`) OR a saved `solana2-way-out.json` record.
import { For, Show, createEffect, createMemo, createSignal } from "solid-js";
import { type NodeAccount, Solana, clusterOf } from "../../wallet-ext/src/node";
import { tokenAddress, inspectCrossedToken, recoverCrossedToken } from "../frozen-token";
import type { Network } from "../../wallet-ext/src/wallet";
import type { WayOut } from "../../wallet-ext/src/wayout";
import { base58, hex, unhex } from "../../wallet-ext/src/wire";
import { type Chain, checker } from "../chain";
import {
  type ActiveEscapeSession,
  type CostEstimate,
  type DiscoveredAccount,
  type DiscoveredEscape,
  type DiscoveredNote,
  type FrozenEscapeBundle,
  type ProvedNoteEscape,
  type SignedAccountEscape,
  type SignedAuth,
  type SubmitFailure,
  type VaultV3Info,
  type VkStatus,
  clearActiveSession,
  escapeCall,
  fetchEvidenceFromLight,
  loadActiveSession,
  isLastState,
  openingOf,
  openingsFromWayOut,
  parseLinkSeed,
  readMintProgram,
  readVaultOnL1,
  reclaimEscapeRent,
  replayZodaEvidence,
  saveActiveSession,
  submitFrozenBundle,
  unbase58_32,
} from "../escape";
import { decimal, short, sol } from "../format";
import { PortDoor } from "./port-door";
import { objectHref } from "../objects";
import type { Session } from "../session";
import { checkExitReplay, exitCountProblem, exitFile } from "../lib/exit_file";
import { Badge, Copy, Facts, Field, Go, Outcome, Panel, doing } from "../ui";
import { ByPasskey, Locked } from "./passkey";

function formatToken(amount: bigint, decimals: number, mintHex: string): string {
  return `${decimal(amount, decimals)} (${short(base58(mintHex), 4, 4)})`;
}

type PdaReply = {
  accounts: { key: string; pdaHex: string; pdaBase58: string }[];
  accountTokens: { key: string; pdaHex: string; pdaBase58: string }[];
  notes: { key: string; pdaHex: string; pdaBase58: string }[];
  atas: { key: string; pdaHex: string; pdaBase58: string }[];
  noteVk: { pdaHex: string; pdaBase58: string } | null;
  sealerNoteVk: { pdaHex: string; pdaBase58: string } | null;
};

/** The lazy-loaded frozen-vault exit door page (`#/you/escape`). */
export function EscapeDoor(p: { chain: Chain; session: Session }) {
  const { chain, session } = p;
  const net = (): Network | undefined => chain.network();

  const [lightUrl, setLightUrl] = createSignal<string>();
  type Source = "saved" | "file" | "light" | "other";
  const [evidence, setEvidence] = createSignal<Source>();
  const [destination, setDestination] = createSignal("");
  const [extraLinks, setExtraLinks] = createSignal("");
  const [zodaBlob, setZodaBlob] = createSignal<Uint8Array | undefined>();
  const [zodaName, setZodaName] = createSignal("");
  const [wayOutFile, setWayOutFile] = createSignal<WayOut | undefined>();
  const [discovered, setDiscovered] = createSignal<DiscoveredEscape | undefined>();
  const [progress, setProgress] = createSignal("");
  const [sigs, setSigs] = createSignal<string[]>([]);
  const [failures, setFailures] = createSignal<SubmitFailure[]>([]);
  const [exported, setExported] = createSignal<FrozenEscapeBundle | undefined>();
  const [mintPrograms, setMintPrograms] = createSignal<Map<string, string>>(new Map());
  const [useOutsidePayer, setUseOutsidePayer] = createSignal(false);
  const [myL2Addr, setMyL2Addr] = createSignal("");
  const [myOtkVk, setMyOtkVk] = createSignal("");
  const [myNoteAddr, setMyNoteAddr] = createSignal("");
  const [activeSession, setActiveSession] = createSignal<ActiveEscapeSession | undefined>();
  const [reclaimedCount, setReclaimedCount] = createSignal(0);

  // A wallet opens here too: with every node off there is no other page of an account.
  const [code, setCode] = createSignal("");
  const byCode = doing(async () => { await session.start({ code: code() }); setCode(""); });

  createEffect(() => {
    const n = net();
    setActiveSession(n ? loadActiveSession(n.vault) : undefined);
  });

  createEffect(() => {
    if (!session.me() || session.waits()) return;
    void session.accountKey().then(setMyL2Addr, () => {});
    void session.ledger().wallet.oneTimeKey().then(setMyOtkVk, () => {});
    void session.address().then(setMyNoteAddr, () => {});
  });

  // Default destination to connected outside Solana wallet or this wallet's own Solana address.
  createEffect(() => {
    if (!destination()) {
      const def = session.solana.outside()?.address ?? session.me()?.address;
      if (def) setDestination(def);
    }
  });
  createEffect(() => {
    if (session.solana.outside()) setUseOutsidePayer(true);
  });

  const payerAddress = () => (useOutsidePayer() && session.solana.outside()?.address) || session.me()?.address || "";
  const payerHex = () => {
    const a = payerAddress();
    if (!a) return "";
    try { return hex(unbase58_32(a)); } catch { return ""; }
  };
  const destHex = () => {
    const a = destination().trim();
    if (!a) return "";
    try { return hex(unbase58_32(a)); } catch { return ""; }
  };

  /** Inspect L1 vault + evidence source (light client, ZODA stripes, or saved way-out.json)
   *  and compute exact recoverable balances + L1 fees/rent BEFORE signing anything. */
  const scan = doing(async () => {
    const n = net();
    if (!n) throw new Error("No pinned network descriptor is available. Open the site once while online or restore from a saved network.");
    const me = session.me();
    if (!me) throw new Error("Open your wallet first.");
    const to = destHex();
    if (!to) throw new Error("Enter a valid Solana destination address.");
    const payer = payerHex() || to;

    setProgress("Reading vault state directly from Solana RPC…");
    setExported(undefined);
    setDiscovered(undefined);
    const direct = n.escape?.direct === true;
    const vault: VaultV3Info = await readVaultOnL1(n.rpc, n.vault, n.bridge, direct);
    const solana = new Solana(n.rpc);
    const core = await checker();
    const warnings: string[] = [];

    // Determine primary account address (one-time-key home or Ed25519 key)
    const primaryAddr = await session.accountKey();
    const isOneTime = n.oneTime;

    // Collect un-opened payment link seeds (from wallet activity journal + pasted seeds/URLs)
    const savedLinks = await session.ledger().openLinks().catch(() => []);
    const extraSeeds = extraLinks()
      .split(/[\s,]+/)
      .map(parseLinkSeed)
      .filter((s): s is string => s !== null);
    const linkSeeds = Array.from(new Set([...savedLinks.map(l => l.seed.toLowerCase()), ...extraSeeds]));
    const linkEntries = linkSeeds.map(seed => {
      const info = core.call<{ address: string; key?: string }>({ link: { vault: n.vault, seed } });
      return { seed, addressHex: info.address };
    });

    const owner = hex(unbase58_32(me.address));
    const tokenAccounts = await Promise.all((direct ? n.bridgedMints ?? [] : []).map(async m =>
      ({ mint: m.mint, ata: await tokenAddress(n, owner, m.mint) })));
    const allAddresses = [primaryAddr, ...linkEntries.map(l => l.addressHex), ...tokenAccounts.map(t => t.ata)];
    const notesAccountHex = n.escape?.notesAccount;

    // Gather candidate openings per address + bridge openings by mint (W5, W7)
    let sourceLabel = "";
    const candidatesByAddr = new Map<string, NodeAccount[]>();
    const pushCand = (addr: string, cand: NodeAccount) => {
      const list = candidatesByAddr.get(addr) ?? [];
      list.push(cand);
      candidatesByAddr.set(addr, list);
    };
    const bridgeOpeningByMint = new Map<string, string>();
    const collectBridgeOpenings = (a?: NodeAccount) => {
      if (!a) return;
      if (a.bridged?.mint_hex && a.bridged.bridge_opening_hex) {
        bridgeOpeningByMint.set(a.bridged.mint_hex.toLowerCase(), a.bridged.bridge_opening_hex);
      }
      for (const bo of a.bridge_openings ?? []) {
        if (bo.mint_hex && bo.bridge_opening_hex) {
          bridgeOpeningByMint.set(bo.mint_hex.toLowerCase(), bo.bridge_opening_hex);
        }
      }
    };

    let notesOpeningHex: string | undefined;
    let notesTold: Record<string, unknown> | undefined;
    const accountErrors = new Map<string, string>();
    let notesError: string | undefined;

    // A chosen file or light client overrides automatic recovery. Never rely
    // on the stored sequence alone. Replay and compare against Solana first.
    const upload = zodaBlob(), chosen = lightUrl()?.trim();
    const light = chosen ?? chain.url();
    const saved = !upload && !chosen && !wayOutFile() ? await exitFile(n).catch(() => undefined) : undefined;
    const file = upload ?? (saved?.seq === vault.seq ? saved.file : undefined);
    let via: Source = "other";
    if (file) {
      setProgress("Reading the network’s last state in this browser…");
      const rep = await replayZodaEvidence(file, allAddresses, n.bridgedMints ?? [], notesAccountHex);
      const snapshot = isLastState(file);
      checkExitReplay(vault, rep, direct, snapshot);
      via = upload ? "file" : "saved";
      const name = upload ? zodaName() || "uploaded" : "exit.ssq saved automatically in this browser";
      sourceLabel = snapshot
        ? `The network’s last state (${name}, file lists ${rep.seq} batches)`
        : `Coded ZODA stripes (${name}, replayed ${rep.seq} batches)`;
      if (!direct) sourceLabel += ". Only the state is checked against Solana. The batch history is unconfirmed.";
      for (const bo of rep.bridgeOpenings ?? []) {
        bridgeOpeningByMint.set(bo.mintHex.toLowerCase(), bo.bridgeOpeningHex);
      }
      for (const a of rep.accounts) {
        const na: NodeAccount = {
          seq: String(rep.seq),
          lamports: a.lamports,
          nonce: a.nonce,
          account_hex: a.addressHex,
          opening_hex: a.openingHex,
          package_hex: "",
          owner_hex: null,
          data_hex: null,
          number: null,
          escape: {},
          ...(a.bridged ? {
            bridged: {
              mint_hex: a.bridged.mintHex,
              decimals: a.bridged.decimals,
              asset: a.bridged.asset,
              amount: a.bridged.amount,
              bridge_opening_hex: a.bridged.bridgeOpeningHex,
            },
          } : {}),
        };
        collectBridgeOpenings(na);
        pushCand(a.addressHex, na);
      }
      if (rep.notes) {
        notesOpeningHex = rep.notes.openingHex;
        notesTold = rep.notes.told;
      }
    } else {
      const lc = light.replace(/\/+$/, "");
      if (lc) {
        setProgress(`Fetching verified openings from light client ${lc}…`);
        const ev = await fetchEvidenceFromLight(lc, allAddresses, notesAccountHex);
        for (const [k, v] of ev.accounts) {
          collectBridgeOpenings(v);
          pushCand(k, v);
        }
        for (const [k, err] of ev.accountErrors) accountErrors.set(k, err);
        if (ev.notesAccount) {
          collectBridgeOpenings(ev.notesAccount);
          notesOpeningHex = openingOf(ev.notesAccount);
        }
        if (ev.notesTold) notesTold = ev.notesTold;
        if (ev.notesError) notesError = ev.notesError;
        if (ev.accounts.size || notesTold) { sourceLabel = `Light client (${lc})`; via = "light"; }
      }
      if (saved && via !== "light") warnings.push(exitCountProblem(saved.seq, vault.seq, direct));
      // W7: ALWAYS append saved way-out.json candidates (all kept entries, not just kept[0]!) as fallbacks
      // in case a light client is slightly ahead/behind the frozen L1 root.
      const uploadedFile = wayOutFile();
      if (uploadedFile) {
        if (uploadedFile.vault !== n.vault) {
          warnings.push("The uploaded solana2-way-out.json file belongs to another vault and was ignored.");
        } else {
          for (const c of openingsFromWayOut(uploadedFile, n.vault)) {
            collectBridgeOpenings(c);
            pushCand(uploadedFile.address || primaryAddr, c);
          }
          sourceLabel = sourceLabel ? `${sourceLabel} + uploaded account record` : "Uploaded account record (solana2-way-out.json)";
        }
      }
      const localWayOut = await session.ledger().wayOut().catch(() => undefined);
      for (const c of openingsFromWayOut(localWayOut, n.vault)) {
        collectBridgeOpenings(c);
        pushCand(primaryAddr, c);
      }
      if (!sourceLabel && localWayOut?.vault === n.vault && localWayOut.kept.length) {
        sourceLabel = "Saved browser account record (solana2-way-out.json)";
      }
    }

    // W3 + W5 + W7: Verify candidate openings cryptographically against the L1 frozen vault root + inbox.
    // Try every candidate; keep the first that verifies AND matches `addr`; read balances strictly from the verified record!
    const crossed: DiscoveredEscape["crossed"] = [];
    for (const { mint, ata } of tokenAccounts) {
      const candidate = candidatesByAddr.get(ata)?.[0];
      try {
        const token = await inspectCrossedToken(n, owner, mint, candidate && openingOf(candidate));
        if (token) crossed.push(token);
      } catch (e) {
        warnings.push("Could not verify the token account " + base58(ata) + ": " + String(e));
      }
    }
    const bridgedSpecs = (n.bridgedMints ?? []).map(m => ({ mintHex: m.mint, decimals: m.decimals }));
    const verifyOne = async (addr: string, label: string, oneTime: boolean, seedHex?: string) => {
      const cands = candidatesByAddr.get(addr) ?? [];
      if (!cands.length) {
        const err = accountErrors.get(addr);
        if (err) {
          warnings.push(`No answer for ${label} (${addr.slice(0, 10)}…): ${err}`);
        } else if (!file && !light && label !== "Your account") {
          warnings.push(`${label} (${addr.slice(0, 10)}…) was not checked: no light client URL or coded ZODA stripes were provided.`);
        }
        return undefined;
      }
      let verified: {
        openingHex: string;
        parsed: {
          addressHex: string;
          lamports: string;
          nonce: string | null;
          vkHex?: string;
          tag: number;
          bridgedAsset?: string;
          bridgedAmount?: string;
          bridgedMintHex?: string;
          bridgedDecimals?: number;
        };
        raw: NodeAccount;
      } | undefined;
      let why = "";
      for (const raw of cands) {
        const opening = openingOf(raw);
        if (!opening) continue;
        try {
          const parsed = await escapeCall<{
            addressHex: string;
            lamports: string;
            nonce: string | null;
            vkHex?: string;
            tag: number;
            bridgedAsset?: string;
            bridgedAmount?: string;
            bridgedMintHex?: string;
            bridgedDecimals?: number;
          }>({
            parseOpening: {
              stateRootHex: vault.stateRootHex,
              inbox: vault.inbox,
              openingHex: opening,
              bridgedMints: bridgedSpecs,
            },
          });
          if (parsed.addressHex.toLowerCase() !== addr.toLowerCase()) continue;
          verified = { openingHex: opening, parsed, raw };
          break;
        } catch (e) {
          // It may be of another batch: the next one is tried.
          why = e instanceof Error ? e.message : String(e);
        }
      }
      if (!verified) {
        warnings.push(`${label} (${addr.slice(0, 10)}…): no opening matched the frozen vault root${why && ` (${why})`}.`);
        return undefined;
      }
      const { parsed, openingHex, raw } = verified;
      const lamports = BigInt(parsed.lamports);
      // Read token amount & mint STRICTLY from the verified parsed record (W7), looking up bridge_opening_hex by verified mint!
      const bAmt = parsed.bridgedAmount ? BigInt(parsed.bridgedAmount) : 0n;
      const mintHex = parsed.bridgedMintHex?.toLowerCase();
      const decimals = parsed.bridgedDecimals ?? 0;
      const bOpen = mintHex
        ? (bridgeOpeningByMint.get(mintHex) ?? (raw.bridged?.mint_hex.toLowerCase() === mintHex ? raw.bridged.bridge_opening_hex : undefined))
        : undefined;
      if (bAmt > 0n && (!mintHex || !bOpen)) {
        warnings.push(
          `${label} holds ${bAmt.toString()} base units of token asset ${parsed.bridgedAsset ?? "unknown"}, `
          + `but its bridged mint registry opening is missing from the loaded evidence — that token cannot be withdrawn yet.`,
        );
      }
      if (lamports === 0n && (bAmt === 0n || !mintHex || !bOpen)) return undefined;
      return {
        label,
        addressHex: addr,
        oneTime,
        vkHex: parsed.vkHex,
        nonce: parsed.nonce ?? undefined,
        lamports,
        openingHex,
        seedHex,
        bridgedRaw: mintHex && bAmt > 0n && bOpen
          ? { mintHex, decimals, asset: parsed.bridgedAsset ?? "0", amount: bAmt, bridgeOpeningHex: bOpen }
          : undefined,
      };
    };

    const primaryParsed = await verifyOne(primaryAddr, "Your account", isOneTime);
    const linkParsedList = (await Promise.all(
      linkEntries.map((l, i) => verifyOne(l.addressHex, `Un-opened payment link #${i + 1}`, true, l.seed)),
    )).filter((x): x is NonNullable<typeof x> => x !== undefined);

    // W5: Discover private notes (SOL + bridged tokens) inside wallet.wasm using verified notes history & mint-keyed bridge openings!
    let notesList: { nullifierHex: string; amount: bigint; mintHex?: string; decimals: number }[] = [];
    let notesData: DiscoveredEscape["notesData"] | undefined;
    if (notesAccountHex && notesOpeningHex && notesTold) {
      setProgress("Scanning private notes inside wallet.wasm…");
      const leaves = (notesTold.leaves as string[] | undefined) ?? [];
      const spentPairs = (notesTold.spent as ([string, number] | string)[] | undefined) ?? [];
      const spent = spentPairs.map(s => (Array.isArray(s) ? s[0] : s));
      // A node's names for what a payment is, and the wallet's.
      const records = ((notesTold.records as Record<string, unknown>[] | undefined) ?? []).map(r => ({
        commitment: r.commitment_hex, leafIndex: String(r.leaf_index), ciphertext: r.ciphertext_hex, body: r.body_hex, sealed: r.sealed_hex ?? null,
      }));
      const scopeHex = await session.noteScope(notesAccountHex);
      const scanned = await session.scanNotes(records, scopeHex);
      const gone = new Set(spent);
      const leavesPos = new Map<string, number>();
      leaves.forEach((cm, i) => { if (!leavesPos.has(cm)) leavesPos.set(cm, i); });
      const seenNf = new Set<string>();

      const mintByNoteAsset = new Map<string, { mint: string; decimals: number; asset: string }>();
      for (const bm of n.bridgedMints ?? []) {
        const buf = new Uint8Array(32);
        new DataView(buf.buffer).setBigUint64(0, BigInt(bm.asset), true);
        mintByNoteAsset.set(hex(buf), bm);
      }

      const bridgedNoteReqs: { asset: string; mint: string; decimals: number; bridge_opening: Uint8Array }[] = [];
      let blockedNotes = 0;
      for (const f of scanned) {
        if (BigInt(f.amount) === 0n || gone.has(f.nullifier) || seenNf.has(f.nullifier) || !leavesPos.has(f.commitment)) continue;
        seenNf.add(f.nullifier);
        if (f.asset === "00".repeat(32)) {
          notesList.push({ nullifierHex: f.nullifier, amount: BigInt(f.amount), decimals: 0 });
        } else {
          const bm = mintByNoteAsset.get(f.asset);
          if (!bm) {
            blockedNotes++;
            warnings.push(`Private note (${f.amount} units, asset ${f.asset.slice(0, 12)}…) is not in the network's bridgedMints list and cannot be withdrawn.`);
            continue;
          }
          const boHex = bridgeOpeningByMint.get(bm.mint.toLowerCase());
          if (!boHex) {
            blockedNotes++;
            warnings.push(`Private token note (${decimal(BigInt(f.amount), bm.decimals)} of ${short(base58(bm.mint), 4, 4)}) is missing its bridged mint opening from the light client / ZODA stripes.`);
            continue;
          }
          notesList.push({ nullifierHex: f.nullifier, amount: BigInt(f.amount), mintHex: bm.mint.toLowerCase(), decimals: bm.decimals });
          if (!bridgedNoteReqs.some(x => x.mint === bm.mint.toLowerCase())) {
            bridgedNoteReqs.push({ asset: bm.asset, mint: bm.mint.toLowerCase(), decimals: bm.decimals, bridge_opening: unhex(boHex) });
          }
        }
      }
      if (notesList.length) {
        if (!n.escape?.notesKeyShown || !n.escape?.exitVerifier) {
          warnings.push(`Found ${notesList.length} unspent private note(s), but the pinned network descriptor is missing notesKeyShown or exitVerifier so they cannot be proved here.`);
        } else {
          notesData = {
            notesAccountHex,
            scopeHex,
            openingHex: notesOpeningHex,
            keyShownHex: n.escape.notesKeyShown,
            leaves,
            spent,
            records,
            toldJsonBytes: new TextEncoder().encode(JSON.stringify(notesTold)),
            bridged: bridgedNoteReqs,
            poolAsset: n.escape.poolAsset,
          };
        }
      }
      void blockedNotes;
    }

    if (n.notes && (!notesAccountHex || !notesOpeningHex || !notesTold)) {
      warnings.push(
        notesError
          ? `Private notes were not checked (${notesError}). Provide a surviving follower or coded ZODA stripes to inspect private notes.`
          : "Private notes were not checked: recovering private notes requires a surviving follower or coded ZODA stripes.",
      );
    }

    // Check every L1 mint owner (SPL Token vs Token-2022), destination ATA existence, SSQESCAP replay PDAs, and VK state!
    setProgress("Checking on-chain receipts, token programs, verifier key, and destination ATAs…");
    const uniqueMints = Array.from(new Set([
      ...(primaryParsed?.bridgedRaw ? [primaryParsed.bridgedRaw.mintHex] : []),
      ...linkParsedList.flatMap(l => l.bridgedRaw ? [l.bridgedRaw.mintHex] : []),
      ...notesList.flatMap(x => x.mintHex ? [x.mintHex] : []),
    ]));
    const mp = new Map<string, string>();
    for (const m of uniqueMints) {
      const info = await readMintProgram(solana, m);
      mp.set(m, info.programHex);
    }
    setMintPrograms(mp);

    // From 4^12 notes on the tree is of depth 20, and a proof is under the verifier's key for that depth.
    const grown = (notesData?.leaves.length ?? 0) >= 4 ** 12;
    const pdaRes = await escapeCall<PdaReply>({
      [direct ? "directPdas" : "receiptPdas"]: {
        ...(direct ? { notesAccountHex, unmade: [primaryParsed, ...linkParsedList]
          .flatMap(x => x && x.nonce == null ? [x.addressHex] : []) } : { grown }),
        vaultHex: n.vault,
        bridgeHex: n.bridge,
        toHex: to,
        payerHex: payer,
        sealerHex: (direct ? n.escape?.authority : n.escape?.sealer) ?? null,
        exitVerifierHex: n.escape?.exitVerifier ?? null,
        accounts: [
          ...(primaryParsed ? [primaryParsed.addressHex] : []),
          ...linkParsedList.map(l => l.addressHex),
        ],
        accountTokens: [
          ...(primaryParsed?.bridgedRaw ? [{ addressHex: primaryParsed.addressHex, mintHex: primaryParsed.bridgedRaw.mintHex }] : []),
          ...linkParsedList.flatMap(l => l.bridgedRaw ? [{ addressHex: l.addressHex, mintHex: l.bridgedRaw.mintHex }] : []),
        ],
        noteNullifiers: notesList.map(x => x.nullifierHex),
        mints: uniqueMints.map(m => ({ mintHex: m, tokenProgramHex: mp.get(m) ?? null })),
      },
    });

    const queryAddrs = [
      ...pdaRes.accounts.map(x => x.pdaBase58),
      ...pdaRes.accountTokens.map(x => x.pdaBase58),
      ...pdaRes.notes.map(x => x.pdaBase58),
      ...pdaRes.atas.map(x => x.pdaBase58),
      ...(pdaRes.sealerNoteVk ? [pdaRes.sealerNoteVk.pdaBase58] : []),
      ...(pdaRes.noteVk ? [pdaRes.noteVk.pdaBase58] : []),
    ];
    // Chunk getMultipleAccounts calls to <= 100 addresses per RPC request (Solana RPC limit).
    const existsAt = new Map<string, { owner: string; data: Uint8Array }>();
    for (let i = 0; i < queryAddrs.length; i += 100) {
      const slice = queryAddrs.slice(i, i + 100);
      const infos = await solana.accounts(slice);
      slice.forEach((a, idx) => {
        const info = infos[idx];
        if (info && info.data.length > 0) existsAt.set(a, { owner: info.owner, data: info.data });
      });
    }

    const isReceiptPaid = (b58: string) => {
      const a = existsAt.get(b58);
      if (direct) {
        if (!a || a.owner !== base58(n.bridge)) return false;
        const tag = new TextDecoder().decode(a.data.subarray(0, 8));
        return tag === "SSQESCAP" || tag === "SSQNFOUT" || (tag === "SSQWENT1" && a.data.length >= 16 &&
          new DataView(a.data.buffer, a.data.byteOffset).getBigUint64(8, true) > 0n);
      }
      return Boolean(a && a.data.length >= 8 && new TextDecoder().decode(a.data.subarray(0, 8)) === "SSQESCAP");
    };
    const solPaidMap = new Map(pdaRes.accounts.map(x => [x.key, isReceiptPaid(x.pdaBase58)]));
    const tokPaidMap = new Map(pdaRes.accountTokens.map(x => [x.key, isReceiptPaid(x.pdaBase58)]));
    const notePaidMap = new Map(pdaRes.notes.map(x => [x.key, isReceiptPaid(x.pdaBase58)]));
    const missingAtaSet = new Set(pdaRes.atas.filter(x => !existsAt.has(x.pdaBase58)).map(x => x.key));

    const toDiscoveredAccount = (x: NonNullable<typeof primaryParsed>): DiscoveredAccount => ({
      label: x.label,
      addressHex: x.addressHex,
      oneTime: x.oneTime,
      vkHex: x.vkHex,
      nonce: x.nonce,
      lamports: x.lamports,
      solAlreadyPaid: solPaidMap.get(x.addressHex) ?? false,
      openingHex: x.openingHex,
      seedHex: x.seedHex,
      ...(x.bridgedRaw ? {
        bridged: {
          ...x.bridgedRaw,
          tokenProgramHex: mp.get(x.bridgedRaw.mintHex)!,
          alreadyPaid: tokPaidMap.get(`${x.addressHex}:${x.bridgedRaw.mintHex}`) ?? false,
          needsAta: missingAtaSet.has(x.bridgedRaw.mintHex),
        },
      } : {}),
    });

    const acc = primaryParsed ? toDiscoveredAccount(primaryParsed) : undefined;
    const links = linkParsedList.map(toDiscoveredAccount);
    const notes: DiscoveredNote[] = notesList.map(x => ({
      ...x,
      alreadyPaid: notePaidMap.get(x.nullifierHex) ?? false,
      needsAta: Boolean(x.mintHex && missingAtaSet.has(x.mintHex)),
      tokenProgramHex: x.mintHex ? mp.get(x.mintHex) : undefined,
    }));

    // W6: inspect VK accounts INSIDE escape.wasm using wire::VK_PHASE / PHASE_FROZEN (never hardcoded JS offsets!).
    // Check the manifest sealer's already-sealed VK PDA first, then the payer's own VK PDA.
    const unpaidNotes = notes.filter(x => !x.alreadyPaid);
    let sealedVkHex: string | undefined;
    if (pdaRes.sealerNoteVk) {
      const sa = existsAt.get(pdaRes.sealerNoteVk.pdaBase58);
      if (sa) {
        const st = await escapeCall<VkStatus>({ [direct ? "inspectDirectVk" : "inspectVk"]: {} }, sa.data);
        if (st.frozen) sealedVkHex = pdaRes.sealerNoteVk.pdaHex;
      }
    }
    if (!sealedVkHex && pdaRes.noteVk) {
      const pa = existsAt.get(pdaRes.noteVk.pdaBase58);
      if (pa) {
        const st = await escapeCall<VkStatus>({ [direct ? "inspectDirectVk" : "inspectVk"]: {} }, pa.data);
        if (st.frozen) sealedVkHex = pdaRes.noteVk.pdaHex;
      }
    }
    const needsNoteVkSeal = unpaidNotes.length > 0 && !sealedVkHex;

    const accountsSol = (acc && acc.lamports > 0n && !acc.solAlreadyPaid ? 1 : 0) + links.filter(l => l.lamports > 0n && !l.solAlreadyPaid).length;
    const accountsToken = (acc?.bridged && !acc.bridged.alreadyPaid ? 1 : 0) + links.filter(l => l.bridged && !l.bridged.alreadyPaid).length;
    const oneTimeRuns = (acc && acc.oneTime && ((!acc.solAlreadyPaid && acc.lamports > 0n) || (acc.bridged && !acc.bridged.alreadyPaid)) ? 1 : 0)
      + links.filter(l => (!l.solAlreadyPaid && l.lamports > 0n) || (l.bridged && !l.bridged.alreadyPaid)).length;

    const cost: CostEstimate = await escapeCall<CostEstimate>({
      estimateCost: {
        direct,
        directNote: direct && notesData ? {
          namedBytes: (n.escape?.named?.length ?? 0) / 2,
          openingBytes: notesData.openingHex.length / 2,
          anchorCount: Array.isArray(notesTold?.anchors) ? notesTold.anchors.length : 1,
          spentCount: notesData.spent.length,
          tier: n.escape?.exitTier ?? 1,
        } : undefined,
        accountsSol,
        accountsToken: accountsToken + crossed.length,
        oneTimeRuns,
        notesSol: unpaidNotes.filter(x => !x.mintHex).length,
        notesToken: unpaidNotes.filter(x => Boolean(x.mintHex)).length,
        missingAtas: missingAtaSet.size,
        needsNoteVkSeal,
        grown,
        rentPerByte: 0,
      },
    });

    setProgress("");
    setEvidence(via);
    setDiscovered({
      crossed,
      vault,
      source: sourceLabel || "Solana RPC only (no opening evidence loaded yet)",
      account: acc,
      links,
      notes,
      warnings,
      notesData,
      cost,
      needsNoteVkSeal,
      sealedVkHex,
    });
  });

  /** Authorize inside wallet.wasm + prove private notes inside escape.wasm -> secret-free FrozenEscapeBundle. */
  async function buildSignedBundle(): Promise<{ bundle: FrozenEscapeBundle; disc: DiscoveredEscape }> {
    const n = net(), disc = discovered();
    if (!n || !disc) throw new Error("Inspect your balances first.");
    if (!disc.vault.canWindOut) throw new Error("This vault is not frozen yet.");
    const to = destHex();
    if (!to) throw new Error("Enter a valid Solana destination address.");

    const needsAcc = disc.account && ((!disc.account.solAlreadyPaid && disc.account.lamports > 0n) || (disc.account.bridged && !disc.account.bridged.alreadyPaid));
    const unpaidLinks = disc.links.filter(l => (!l.solAlreadyPaid && l.lamports > 0n) || (l.bridged && !l.bridged.alreadyPaid));
    const unpaidNotes = disc.notes.filter(x => !x.alreadyPaid);
    if (!needsAcc && !unpaidLinks.length && !unpaidNotes.length && !disc.crossed.length) {
      throw new Error("Everything discovered has already been withdrawn from this frozen vault.");
    }
    if (unpaidNotes.length && !disc.notesData) {
      throw new Error("Private notes are ready to withdraw, but the network descriptor is missing note-exit metadata (notesKeyShown or exitVerifier).");
    }

    // Leave already-paid notes out of the proving job by appending their nullifiers to `spent`!
    const alreadyPaidNfs = disc.notes.filter(x => x.alreadyPaid).map(x => x.nullifierHex);

    setProgress("Authorizing withdrawal inside wallet.wasm (zero keys exported) and proving private notes inside escape.wasm…");
    const req: Record<string, unknown> = {
      to,
      account: needsAcc && disc.account
        ? { address: disc.account.addressHex, oneTime: disc.account.oneTime, vk: disc.account.vkHex ?? null, nonce: disc.account.nonce ?? null }
        : null,
      links: unpaidLinks.length ? unpaidLinks.map(l => l.seedHex!) : null,
      notes: unpaidNotes.length && disc.notesData && n.escape?.exitVerifier
        ? {
            ...(n.escape?.direct ? { direct: true } : {}),
            stateRoot: disc.vault.stateRootHex,
            inbox: String(disc.vault.inbox),
            exitVerifier: n.escape.exitVerifier,
            exitTier: n.escape.exitTier ?? 1,
            notesAccount: disc.notesData.notesAccountHex,
            scope: disc.notesData.scopeHex,
            leaves: disc.notesData.leaves,
            spent: [...disc.notesData.spent, ...alreadyPaidNfs],
            records: disc.notesData.records,
            poolAsset: disc.notesData.poolAsset ?? null,
            bridged: disc.notesData.bridged.map(b => ({
              asset: b.asset,
              mint: b.mint,
              decimals: b.decimals,
              bridgeOpening: hex(b.bridge_opening),
            })),
            keyShown: disc.notesData.keyShownHex,
            notesOpening: disc.notesData.openingHex,
            toldJson: hex(disc.notesData.toldJsonBytes),
          }
        : null,
    };

    const res = (needsAcc || unpaidLinks.length || unpaidNotes.length ? await session.frozenExit(req) : {}) as {
      account?: (SignedAuth & { unmade_hex?: string | null }) | null;
      links?: Array<{ address_hex: string; vk_hex: string; generation: string | number; salt: string | number; shown_hex: string[]; path_hex: string[]; unmade_hex?: string | null }>;
      provedNotes?: ProvedNoteEscape[];
    };

    const normalizeAuth = (a: SignedAuth): SignedAuth => a.kind === "one_time"
      ? { kind: "one_time", vk_hex: a.vk_hex, generation: Number(a.generation), salt: Number(a.salt), shown_hex: a.shown_hex, path_hex: a.path_hex }
      : { kind: "ed25519", public_key_hex: a.public_key_hex, signature_hex: a.signature_hex };

    const accounts: SignedAccountEscape[] = [];
    if (needsAcc && disc.account) {
      if (!res.account) throw new Error("The wallet did not return a signature for your primary account.");
      const unmadeHex = !disc.account.nonce ? (res.account.unmade_hex ?? disc.account.unmadeHex) : undefined;
      accounts.push({
        address_hex: disc.account.addressHex,
        opening_hex: disc.account.openingHex,
        ...(unmadeHex ? { unmade_hex: unmadeHex } : {}),
        ...(disc.account.bridged && !disc.account.bridged.alreadyPaid ? {
          bridged: {
            mint_hex: disc.account.bridged.mintHex,
            decimals: disc.account.bridged.decimals,
            bridge_opening_hex: disc.account.bridged.bridgeOpeningHex,
          },
        } : {}),
        auth: normalizeAuth(res.account),
      });
    }

    const links: SignedAccountEscape[] = [];
    for (const l of unpaidLinks) {
      const signed = res.links?.find(x => x.address_hex === l.addressHex);
      if (!signed) {
        throw new Error(`The wallet did not return a signature for payment link ${l.addressHex.slice(0, 10)}….`);
      }
      const unmadeHex = !l.nonce ? (signed.unmade_hex ?? l.unmadeHex) : undefined;
      links.push({
        address_hex: l.addressHex,
        opening_hex: l.openingHex,
        ...(unmadeHex ? { unmade_hex: unmadeHex } : {}),
        ...(l.bridged && !l.bridged.alreadyPaid ? {
          bridged: {
            mint_hex: l.bridged.mintHex,
            decimals: l.bridged.decimals,
            bridge_opening_hex: l.bridged.bridgeOpeningHex,
          },
        } : {}),
        auth: {
          kind: "one_time",
          vk_hex: signed.vk_hex,
          generation: Number(signed.generation),
          salt: Number(signed.salt),
          shown_hex: signed.shown_hex,
          path_hex: signed.path_hex,
        },
      });
    }

    if (unpaidNotes.length && (!res.provedNotes || res.provedNotes.length < unpaidNotes.length)) {
      throw new Error(`Expected ${unpaidNotes.length} proved private note(s), got ${res.provedNotes?.length ?? 0}.`);
    }

    const bundle: FrozenEscapeBundle = {
      version: "ssq-frozen-escape/v1",
      vault_hex: n.vault,
      state_root_hex: disc.vault.stateRootHex,
      inbox: disc.vault.inbox,
      to: destination().trim(),
      accounts,
      links,
      notes: res.provedNotes ?? [],
    };
    setExported(bundle);
    return { bundle, disc };
  }

  /** One-button withdraw directly from the browser (persisting bundle & salts for resumable retry per W8)! */
  const withdrawAll = doing(async () => {
    const n = net(), disc = discovered();
    if (!n || !disc) throw new Error("Inspect your balances first.");
    const payer = payerHex(), to = destHex();
    if (!payer || !to) throw new Error("A payer and Solana destination address are required.");

    // W8: Resume any persisted bundle + salts for the same vault/root/destination instead of re-proving & stranding stage rent!
    const existing = loadActiveSession(n.vault);
    const canResume = existing
      && existing.stateRootHex === disc.vault.stateRootHex
      && existing.toHex === to
      && existing.payerHex === payer;

    let sessionRecord: ActiveEscapeSession;
    if (canResume) {
      setProgress("Resuming previously signed withdrawal bundle with original salts…");
      sessionRecord = existing;
      setExported(existing.bundle);
    } else {
      const prevExport = exported();
      const canReuseExport = prevExport
        && prevExport.vault_hex === n.vault
        && prevExport.state_root_hex === disc.vault.stateRootHex
        && prevExport.to === destination().trim();
      const bundle = canReuseExport ? prevExport : (await buildSignedBundle()).bundle;
      const rnd = new Uint32Array(2);
      crypto.getRandomValues(rnd);
      const saltBase = ((BigInt(rnd[0]!) << 20n) ^ BigInt(rnd[1]!)) & 0xffffffffffffn;
      sessionRecord = {
        vaultHex: n.vault,
        stateRootHex: disc.vault.stateRootHex,
        to: destination().trim(),
        toHex: to,
        payerHex: payer,
        saltBase: saltBase.toString(),
        bundle,
        openAccountRuns: [],
        openNoteRuns: [],
        openStages: [],
        openConsentRuns: [],
        openBuffers: [],
        createdAt: Date.now(),
      };
      saveActiveSession(sessionRecord);
      setActiveSession(sessionRecord);
    }

    const outside = useOutsidePayer() ? session.solana.outside() : undefined;
    const chainId = await clusterOf(n).catch(() => "solana:localnet" as const);
    const signTx = outside
      ? (wireHex: string) => outside.sign(wireHex)
      : (wireHex: string) => session.signL1Transaction(wireHex, chainId);

    // Z1: When resuming an interrupted attempt, first close any leftover account consent runs,
    // account receipts, or buffers from the previous try (preserving note runs & proof stages!).
    if (
      canResume
      && (
        (sessionRecord.openConsentRuns?.length ?? 0) > 0
        || (sessionRecord.openAccountRuns?.length ?? 0) > 0
        || (sessionRecord.openBuffers?.length ?? 0) > 0
      )
    ) {
      setProgress("Cleaning up temporary accounts left open by the interrupted try…");
      try {
        await reclaimEscapeRent({
          network: n,
          session: sessionRecord,
          signTx,
          keepStages: true,
          onProgress: msg => { setProgress(msg); },
        });
        sessionRecord.openConsentRuns = [];
        sessionRecord.openAccountRuns = [];
        sessionRecord.openBuffers = [];
        saveActiveSession(sessionRecord);
      } catch {
        // Keep the open-account lists intact so Reclaim temporary rent can close them later.
      }
    }

    const skipSol = new Set<string>();
    const skipToken = new Set<string>();
    const missingAtas = new Set<string>();
    for (const a of [disc.account, ...disc.links].filter((x): x is DiscoveredAccount => Boolean(x))) {
      if (a.solAlreadyPaid || a.lamports === 0n) skipSol.add(a.addressHex);
      if (a.bridged) {
        if (a.bridged.alreadyPaid) skipToken.add(`${a.addressHex}:${a.bridged.mintHex}`);
        if (a.bridged.needsAta) missingAtas.add(a.bridged.mintHex);
      }
    }
    const skipNotes = new Set(disc.notes.filter(x => x.alreadyPaid).map(x => x.nullifierHex));
    for (const x of disc.notes) if (x.mintHex && x.needsAta) missingAtas.add(x.mintHex);

    setFailures([]);
    const trackBuffer = (buf: import("../escape").TrackedBuffer) => {
      sessionRecord.openBuffers ??= [];
      if (!sessionRecord.openBuffers.some(b => b.pdaHex === buf.pdaHex)) {
        sessionRecord.openBuffers.push(buf);
        saveActiveSession(sessionRecord);
        setActiveSession({ ...sessionRecord });
      }
    };
    const result = await submitFrozenBundle({
      network: n,
      vault: disc.vault,
      bundle: sessionRecord.bundle,
      payerHex: payer,
      toHex: to,
      signTx,
      mintPrograms: mintPrograms(),
      skipSol,
      skipToken,
      skipNotes,
      missingAtas,
      sealedVkHex: disc.sealedVkHex,
      saltBase: BigInt(sessionRecord.saltBase),
      onTrackTemp: (kind, pdaHex) => {
        const list = kind === "accountRun"
          ? (sessionRecord.openAccountRuns ??= [])
          : kind === "noteRun"
            ? (sessionRecord.openNoteRuns ??= [])
            : kind === "stage"
              ? (sessionRecord.openStages ??= [])
              : (sessionRecord.openConsentRuns ??= []);
        if (!list.includes(pdaHex)) {
          list.push(pdaHex);
          saveActiveSession(sessionRecord);
          setActiveSession({ ...sessionRecord });
        }
      },
      onTrackBuffer: trackBuffer,
      onProgress: msg => { setProgress(msg); },
    });
    for (const token of disc.crossed) {
      setProgress("Returning the bridged token account to this wallet…");
      try {
        const owner = hex(unbase58_32(session.me()!.address));
        result.signatures.push(...await recoverCrossedToken(n, owner, payer, token, signTx, trackBuffer));
      } catch (e) {
        result.failures.push({ label: "Bridged token " + base58(token.mintHex), error: String(e) });
      }
    }
    setSigs(prev => [...prev, ...result.signatures.filter(Boolean)]);
    setFailures(result.failures);
    setProgress("");
    if (result.failures.length === 0) {
      clearActiveSession(n.vault);
      setActiveSession(undefined);
    }
    await scan.start();
    if (result.failures.length > 0) {
      throw new Error(`${result.failures.length} item(s) did not finish. Press Withdraw again to resume with the same bundle, or Reclaim temporary rent.`);
    }
  });

  /** Reclaim rent from any temporary accounts left open by an interrupted withdrawal (W8). */
  const reclaimRent = doing(async () => {
    const n = net(), act = activeSession();
    if (!n || !act) throw new Error("No interrupted withdrawal session to clean up.");
    const outside = useOutsidePayer() ? session.solana.outside() : undefined;
    const chainId = await clusterOf(n).catch(() => "solana:localnet" as const);
    const signTx = outside
      ? (wireHex: string) => outside.sign(wireHex)
      : (wireHex: string) => session.signL1Transaction(wireHex, chainId);
    const closed = await reclaimEscapeRent({ network: n, session: act, signTx, onProgress: setProgress });
    setReclaimedCount(closed.length);
    setProgress("");
    clearActiveSession(n.vault);
    setActiveSession(undefined);
  });

  /** Export a destination-bound, zero-secret signed bundle for `solana-squared escape --bundle`. */
  const exportBundle = doing(async () => {
    const { bundle } = await buildSignedBundle();
    setProgress("");
    const blob = new Blob([JSON.stringify(bundle, null, 2)], { type: "application/json" });
    const url = URL.createObjectURL(blob);
    const a = document.createElement("a");
    a.href = url;
    a.download = "frozen-exit.json";
    a.click();
    setTimeout(() => URL.revokeObjectURL(url), 10_000);
  });

  const hasUnpaid = createMemo(() => {
    const d = discovered();
    if (!d) return false;
    return Boolean(
      (d.account && ((!d.account.solAlreadyPaid && d.account.lamports > 0n) || (d.account.bridged && !d.account.bridged.alreadyPaid)))
      || d.links.some(l => (!l.solAlreadyPaid && l.lamports > 0n) || (l.bridged && !l.bridged.alreadyPaid))
      || d.crossed.length || d.notes.some(n => !n.alreadyPaid),
    );
  });

  const isFullyDone = createMemo(() => !!discovered() && sigs().length > 0 && failures().length === 0 && !hasUnpaid() && !(discovered()?.warnings.length));

  return <div class="narrow" data-escape-door="true">
    <h1>Withdraw from a frozen vault</h1>
    <p class="lead">Take out your SOL, bridged tokens, private notes, and un-opened payment links directly on Solana — for passkey, recovery-code, and Solana-wallet accounts alike.</p>

    <Show when={session.me() && !session.waits()} fallback={
      <Show when={session.me() && session.waits()} fallback={
        <Panel title="Open your wallet first">
          <Show when={session.waits() || session.passkeys() !== "no"}>
            <ByPasskey session={session} name={session.waits() ? "Open my account" : "Open the account of my passkey"} disabled={!net()} then={from => session.start(session.waits() ? from : "my passkey")} />
          </Show>
          <form class="form" onSubmit={e => { e.preventDefault(); void byCode.start(); }}>
            <Field name="Recovery code" value={code()} set={setCode} area />
            <Go of={byCode} name="Open the account of this code" busy="Making your keys…" quiet disabled={!net() || !code().trim()} />
          </form>
          <Outcome of={byCode} />
        </Panel>
      }><Locked session={session} /></Show>
    }>
      <Panel title="1. Evidence and destination" note="This browser checks its saved exit.ssq against Solana first. Enter a light client URL or choose a file to use that instead.">
        <Show when={chain.savedExit()}>{count => <p class="fine">The saved exit.ssq lists {count()} batches.</p>}</Show>
        <Show when={chain.exitProblem()}>{error => <p class="fine">Couldn’t update the saved exit file. {error()}</p>}</Show>
        <Show when={myL2Addr()}>
          <p class="fine" data-escape-l2-addr={myL2Addr()} data-escape-otk-vk={myOtkVk()} data-escape-note-addr={myNoteAddr()}>
            Wallet L2 account: <span class="mono">{short(myL2Addr(), 8, 8)}</span>
          </p>
        </Show>
        <div class="form">
          <Field name="Solana destination address" value={destination()} set={setDestination} />
          <Field name="Surviving light client URL (optional with a file)" value={lightUrl() ?? ""} set={setLightUrl} placeholder={chain.url()} />
          <Field name="Extra payment link seeds or /take/<seed> URLs (optional, one per line)" value={extraLinks()} set={setExtraLinks} area />
          <label class="field">
            <span>The network’s last state (<code>exit.ssq</code>), from anybody’s follower. With it no node is needed.</span>
            <input type="file" data-zoda-input="true" onChange={async e => {
              const f = e.currentTarget.files?.[0];
              if (!f) { setZodaBlob(undefined); setZodaName(""); return; }
              setZodaBlob(new Uint8Array(await f.arrayBuffer()));
              setZodaName(f.name);
            }} />
          </label>
          <label class="field">
            <span>Saved account record (<code>solana2-way-out.json</code>, optional)</span>
            <input type="file" accept="application/json" onChange={async e => {
              const f = e.currentTarget.files?.[0];
              if (!f) { setWayOutFile(undefined); return; }
              setWayOutFile(JSON.parse(await f.text()) as WayOut);
            }} />
          </label>
          <Show when={session.solana.outside()}>
            {out => <label class="check"><input type="checkbox" checked={useOutsidePayer()} onChange={e => setUseOutsidePayer(e.currentTarget.checked)} /> Pay L1 fees with connected {out().name} ({short(out().address, 4, 4)})</label>}
          </Show>
          <div class="actions">
            <Go of={scan} name="Inspect recoverable balances" busy="Inspecting…" />
            <Show when={activeSession()}>
              <Go of={reclaimRent} name="Reclaim temporary rent" busy="Reclaiming rent…" quiet />
            </Show>
          </div>
        </div>
        <Outcome of={scan} />
        <Outcome of={reclaimRent} />
        <Show when={reclaimedCount() > 0}>
          <p class="fine">Closed {reclaimedCount()} temporary account(s) and returned their rent to your payer.</p>
        </Show>
      </Panel>

      <Show when={session.me() && !!net()?.escape?.circuit && !net()?.escape?.direct && !session.elsewhere() && session.devices()} keyed fallback={
      <Show when={session.wallets().length}>
        <div data-escape-devices="true">
          <Panel title="Wallets of three devices" note="This page cannot take these out.">
            <p>{session.elsewhere() ? "The wallet is pinned to another network. Pin this one in it to take these out here."
              : "The vault of this network pays a wallet of three devices only for a turn in a batch that settles. Once it is frozen no batch does, and what such a wallet holds stays there. While the network still runs, have the devices pay it out to its address."}</p>
            <ul class="relations"><For each={session.wallets()}>{k =>
              <li><a href={objectHref({ kind: "devices", address: k.address, of: k })}>{k.name || "Wallet of three devices"}</a><small class="mono">{short(base58(k.address), 6, 6)}, pays {short(base58(k.terms.payee), 5, 5)}</small></li>}</For></ul>
          </Panel>
        </div>
      </Show>
      }>{ports => <PortDoor ports={ports} network={net()!} wallets={session.wallets()} file={zodaBlob()} light={lightUrl()}
          payer={payerHex()} sign={async wire => {
            const outside = useOutsidePayer() && session.solana.outside();
            const id = await clusterOf(net()!);
            return outside ? outside.sign(wire) : session.signL1Transaction(wire, id);
          }} />}</Show>

      <Show when={progress()}><p class="empty" role="status" data-escape-progress="true">{progress()}</p></Show>

      <Show when={discovered()}>{d => <>
        <Show when={d().warnings.length}>
          <div data-escape-warnings="true">
            <Panel title="Items that could not be prepared">
              <ul class="rows"><For each={d().warnings}>{w => <li class="fine">{w}</li>}</For></ul>
            </Panel>
          </div>
        </Show>

        <Panel title="2. What will come out and what it costs" side={<Badge kind={d().vault.canWindOut ? "ok" : "wait"}>{d().vault.canWindOut ? "Vault frozen" : "Vault still live"}</Badge>}>
          <Facts of={[
            ["Evidence source", <span data-escape-source={evidence()}>{d().source}</span>],
            ["Frozen state root", <Copy text={d().vault.stateRootHex} what="frozen state root" head={10} tail={8} />],
            [net()?.escape?.direct ? "Settled batches" : "Settlement proofs", String(d().vault.seq)],
            ["Inbox entries consumed", String(d().vault.inbox)],
            ["Destination on Solana", <Copy text={destination().trim()} what="destination address" head={8} tail={8} />],
            ["Estimated L1 transactions", String(d().cost.txCount)],
            ["Estimated L1 fees", sol(BigInt(d().cost.feeLamports))],
            ["Temporary refundable rent", `${sol(BigInt(d().cost.refundableRentLamports))} (returned when temp accounts close)`],
            ...(d().cost.vkRentLamports > 0 ? [["One-time note verifier key rent", `${sol(BigInt(d().cost.vkRentLamports))} (stays sealed on Solana)`] as [string, string]] : []),
            ...(d().cost.ataRentLamports > 0 ? [["New token account (ATA) rent", sol(BigInt(d().cost.ataRentLamports))] as [string, string]] : []),
            ["Peak SOL needed in payer", sol(BigInt(d().cost.peakSolRequiredLamports))],
          ]} />

          <Show when={d().account}>{acc => <div data-escape-account="true">
            <h3>{acc().label}</h3>
            <ul class="rows">
              <Show when={acc().lamports > 0n}>
                <li><strong>{sol(acc().lamports)}</strong><span>{acc().solAlreadyPaid ? "Already withdrawn" : "Ready to withdraw"}</span></li>
              </Show>
              <Show when={acc().bridged}>{b =>
                <li><strong>{formatToken(b().amount, b().decimals, b().mintHex)}</strong><span>{b().alreadyPaid ? "Already withdrawn" : "Bridged token · ready"}</span></li>
              }</Show>
            </ul>
          </div>}</Show>

          <Show when={d().links.length}>
            <div data-escape-links="true">
              <h3>Un-opened payment links</h3>
              <ul class="rows"><For each={d().links}>{l => <>
                <Show when={l.lamports > 0n}>
                  <li><strong>{l.label}: {sol(l.lamports)}</strong><span>{l.solAlreadyPaid ? "Already withdrawn" : "Ready"}</span></li>
                </Show>
                <Show when={l.bridged}>{b =>
                  <li><strong>{l.label}: {formatToken(b().amount, b().decimals, b().mintHex)}</strong><span>{b().alreadyPaid ? "Already withdrawn" : "Bridged token · ready"}</span></li>
                }</Show>
              </>}</For></ul>
            </div>
          </Show>

          <Show when={d().notes.length}>
            <div data-escape-notes="true">
              <h3>Private notes</h3>
              <ul class="rows"><For each={d().notes}>{n =>
                <li>
                  <strong>{n.mintHex ? formatToken(n.amount, n.decimals, n.mintHex) : sol(n.amount)}</strong>
                  <span>{n.alreadyPaid ? "Already withdrawn" : "Private note · ready"}</span>
                </li>
              }</For></ul>
            </div>
          </Show>

          <For each={d().crossed}>{token => <div data-escape-crossed>
            <h3>Bridged token</h3>
            <p>{formatToken(token.amount, net()!.bridgedMints!.find(m => m.mint === token.mintHex)!.decimals, token.mintHex)} returns to your original Solana token account.</p>
            <Copy text={base58(token.ata)} what="token account" head={8} tail={8} />
          </div>}</For>
          <Show when={!hasUnpaid()}>
            <p class="fine" data-escape-empty="true">No unpaid items remain for this wallet under the loaded evidence.</p>
          </Show>

          <div class="actions">
            <Go of={withdrawAll} name={activeSession() ? "Resume withdrawal to Solana" : "Sign and withdraw all to Solana"} busy="Withdrawing…" disabled={!d().vault.canWindOut || !hasUnpaid()} />
            <Show when={!net()?.escape?.direct}><Go of={exportBundle} name="Export signed bundle for CLI" busy="Signing bundle…" quiet disabled={!d().vault.canWindOut || !hasUnpaid()} />
            </Show>
          </div>
          <Show when={!net()?.escape?.direct}><p class="fine">Secrets never leave this browser. Exporting a bundle writes only destination-bound signatures and proofs for <code>solana-squared escape --bundle frozen-exit.json</code>.</p></Show>
          <Outcome of={withdrawAll} />
          <Outcome of={exportBundle} />
        </Panel>
      </>}</Show>

      <Show when={failures().length}>
        <div data-escape-failures="true">
          <Panel title="Items still owed (partial withdrawal)">
            <p class="fine">Some items failed while others may have succeeded. Press <strong>Resume withdrawal to Solana</strong> to retry with the same bundle and salts, or <strong>Reclaim temporary rent</strong> to close open temp accounts.</p>
            <ul class="rows"><For each={failures()}>{f => <li><strong>{f.label}</strong><span>{f.error}</span></li>}</For></ul>
          </Panel>
        </div>
      </Show>

      <Show when={isFullyDone()}>
        <div data-escape-done="true">
          <Panel title="Withdrawal complete">
            <p>Submitted and confirmed {sigs().length} Solana transactions. Temporary receipt and proof-stage rent was reclaimed.</p>
            <ul class="rows"><For each={sigs().slice(-6)}>{s => <li><span class="mono">{short(s, 10, 8)}</span></li>}</For></ul>
          </Panel>
        </div>
      </Show>

      <Show when={exported()}>
        <Panel title="CLI submission command (zero secrets exported)">
          <p class="fine">Run on any machine with a funded Solana fee payer:</p>
          <pre><code>{`solana-squared escape --manifest network.toml --payer-key payer.json --bundle frozen-exit.json`}</code></pre>
        </Panel>
      </Show>
    </Show>
  </div>;
}
