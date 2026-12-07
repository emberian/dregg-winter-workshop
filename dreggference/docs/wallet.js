// SPDX-License-Identifier: Apache-2.0 OR MIT
// dreggference wallet adapter for Wallet Standard and legacy providers.
// Discovers Wallet Standard Solana wallets (Talisman, Phantom, Solflare, Backpack, ...)
// preferring solana:devnet on devnet/localnet, plus legacy window injections (window.talismanSol,
// window.phantom.solana, window.solflare, window.backpack, window.glow, window.solana), AND
// provides a 1-click ephemeral Devnet Solana L1 burner wallet + paired Ed448 protocol identity.
"use strict";

(function (root) {
  const standard = [];
  const register = (...ws) => {
    for (const w of ws) {
      if (
        w &&
        w.chains &&
        w.chains.some((c) => String(c).startsWith("solana:")) &&
        w.features &&
        w.features["standard:connect"] &&
        w.features["solana:signTransaction"] &&
        !standard.includes(w)
      ) {
        standard.push(w);
      }
    }
  };
  try {
    window.addEventListener("wallet-standard:register-wallet", (e) => {
      try {
        e.detail(register);
      } catch (_) {}
    });
  } catch (_) {}
  const rescan = () => {
    try {
      window.dispatchEvent(new CustomEvent("wallet-standard:app-ready", { detail: { register } }));
    } catch (_) {}
  };
  rescan();

  function toPubkeyBytes(pk) {
    if (!pk) return null;
    if (pk instanceof Uint8Array) return new Uint8Array(pk);
    if (typeof pk.toBytes === "function") return new Uint8Array(pk.toBytes());
    if (typeof pk === "string") return root.dreggCrypto.base58ToBytes(pk, 32);
    if (typeof pk.toBase58 === "function") return root.dreggCrypto.base58ToBytes(pk.toBase58(), 32);
    return new Uint8Array(pk);
  }

  function wrapStandard(w, preferredChain) {
    let account = null;
    let chain = null;
    const feat = () => w.features["solana:signTransaction"];
    return {
      name: w.name,
      icon: w.icon || null,
      kind: "standard",
      isConnected: false,
      publicKeyBytes: null,
      publicKeyBase58: null,
      chain: null,
      async connect() {
        const r = await w.features["standard:connect"].connect();
        const accounts = (r && r.accounts && r.accounts.length ? r.accounts : w.accounts) || [];
        account =
          accounts.find((a) => a.chains && a.chains.some((c) => String(c).startsWith("solana:"))) ||
          accounts[0];
        if (!account) throw new Error(`${w.name} connected but exposed no Solana account`);
        const chains = account.chains || w.chains || [];
        const want = preferredChain || "solana:devnet";
        chain =
          chains.find((c) => c === want && ["solana:devnet","solana:testnet","solana:localnet"].includes(c)) ||
          chains.find((c) => c === "solana:devnet") ||
          chains.find((c) => c === "solana:testnet") ||
          chains.find((c) => c === "solana:localnet");
        if (!chain) throw new Error("Wallet requires a development cluster account");
        this.publicKeyBytes = toPubkeyBytes(account.publicKey || account.address);
        this.publicKeyBase58 = root.dreggCrypto.bytesToBase58(this.publicKeyBytes);
        this.chain = chain;
        this.isConnected = true;
        return { publicKeyBytes: this.publicKeyBytes, publicKeyBase58: this.publicKeyBase58, chain };
      },
      async signTransaction(unsignedTx) {
        const rawBytes = unsignedTx instanceof Uint8Array ? unsignedTx : unsignedTx.serialize();
        const [out] = await feat().signTransaction({ transaction: rawBytes, account, chain });
        return out && out.signedTransaction ? new Uint8Array(out.signedTransaction) : rawBytes;
      },
    };
  }

  function wrapLegacy(name, p) {
    return {
      name,
      icon: null,
      kind: "legacy",
      isConnected: !!p.isConnected,
      publicKeyBytes: p.publicKey ? toPubkeyBytes(p.publicKey) : null,
      publicKeyBase58: p.publicKey ? root.dreggCrypto.bytesToBase58(toPubkeyBytes(p.publicKey)) : null,
      chain: "solana:devnet",
      async connect() {
        const r = await p.connect();
        const pk = r && r.publicKey ? r.publicKey : p.publicKey;
        if (!pk) throw new Error(`${name} connected without returning a publicKey`);
        this.publicKeyBytes = toPubkeyBytes(pk);
        this.publicKeyBase58 = root.dreggCrypto.bytesToBase58(this.publicKeyBytes);
        this.isConnected = true;
        return { publicKeyBytes: this.publicKeyBytes, publicKeyBase58: this.publicKeyBase58, chain: this.chain };
      },
      async signTransaction(unsignedTx) {
        const signed = await p.signTransaction(unsignedTx);
        if (signed instanceof Uint8Array) return signed;
        if (signed && typeof signed.serialize === "function") return new Uint8Array(signed.serialize());
        if (signed && signed.signedTransaction) return new Uint8Array(signed.signedTransaction);
        return unsignedTx instanceof Uint8Array ? unsignedTx : unsignedTx.serialize();
      },
    };
  }

  async function createBurnerWallet(seedOpt, ed448SeedOpt) {
    const seed = seedOpt ? new Uint8Array(seedOpt) : root.dreggCrypto.randomBytes(32);
    const kp = await root.dreggCrypto.solanaL1KeypairFromSeed(seed);
    const ed448Seed = ed448SeedOpt
      ? new Uint8Array(ed448SeedOpt)
      : root.dreggCrypto.turboShake256(0x1f, [root.dreggCrypto.asciiBytes("dregg-burner/ed448/v1"), seed], 57);
    const ed448Keypair = root.dreggCrypto.ed448KeypairFromSeed(ed448Seed);
    const b58 = root.dreggCrypto.bytesToBase58(kp.publicKey);
    return {
      name: "Devnet Ephemeral Burner",
      icon: null,
      kind: "burner",
      isConnected: true,
      chain: "solana:devnet",
      publicKeyBytes: kp.publicKey,
      publicKeyBase58: b58,
      keypair: kp,
      ed448Keypair,
      async connect() {
        return { publicKeyBytes: kp.publicKey, publicKeyBase58: b58, chain: "solana:devnet" };
      },
      async signTransaction(unsignedTx) {
        if (unsignedTx && typeof unsignedTx.signWithSeed === "function") {
          return await unsignedTx.signWithSeed(kp.seed);
        }
        throw new Error("Burner wallet expects an unsigned legacy transaction builder object");
      },
    };
  }

  function legacy() {
    const found = [];
    const add = (name, p) => {
      if (
        p &&
        typeof p.connect === "function" &&
        typeof p.signTransaction === "function" &&
        !found.some((f) => f.p === p)
      ) {
        found.push({ name, p });
      }
    };
    try { add("Talisman", window.talismanSol); } catch (_) {}
    try { add("Phantom", window.phantom && window.phantom.solana); } catch (_) {}
    try { add("Solflare", window.solflare); } catch (_) {}
    try { add("Backpack", window.backpack); } catch (_) {}
    try { add("Glow", window.glow); } catch (_) {}
    try {
      if (window.solana) {
        add(
          window.solana.isPhantom
            ? "Phantom"
            : window.solana.isSolflare
              ? "Solflare"
              : window.solana.isTalisman
                ? "Talisman"
                : "window.solana",
          window.solana
        );
      }
    } catch (_) {}
    return found;
  }

  root.dreggWallets = {
    async list(preferredChain = "solana:devnet") {
      rescan();
      await new Promise((r) => setTimeout(r, 60));
      rescan();
      const out = standard.map((w) => wrapStandard(w, preferredChain));
      const names = new Set(out.map((w) => w.name.toLowerCase()));
      for (const { name, p } of legacy()) {
        if (!names.has(name.toLowerCase())) {
          out.push(wrapLegacy(name, p));
          names.add(name.toLowerCase());
        }
      }
      return out;
    },
    createBurnerWallet,
    debug() {
      let globals = [];
      try {
        globals = Object.keys(window).filter((k) => /sol|talisman|phantom|backpack|solflare|wallet/i.test(k));
      } catch (_) {}
      return {
        standard: standard.map((w) => ({ name: w.name, chains: w.chains || [] })),
        legacy: legacy().map((l) => l.name),
        globals,
      };
    },
  };
})(typeof self !== "undefined" ? self : globalThis);
