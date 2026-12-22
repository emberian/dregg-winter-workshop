// Offline. From web/ run
// node_modules/.bin/esbuild src/buyer/funding-check.ts --bundle --format=esm | node --input-type=module
// Replays published one- and two-token reservations (docs/notes/fi-operations.md).
// No key material, live wallet, or network. Run in a fresh Node process.
import { base58ToBytes, base64ToBytes, bytesToBase64 } from "../encoding";
import { genesisHash, verifierId } from "../pool5-deployment";
import { fundingFixture } from "./funding-fixture";
import { confirmDeposit, depositStatus, poolState, sessionWallet, wallets } from "./funding";

if (typeof window !== "undefined") throw Error("Run in a standalone Node process.");
const wire = "AQdrYinYudHOFYpu2mVaSMdcJ1hOQBYoPKYFWHCSYJu0zjcCzMUS24JZP5xLDQPFVSXWPRFpdYAGWEF+rqF+2wEBAAIFdAfhqGk0tDL5Qxw3yklbqTdb2Yi5pEhBNsNDkGyBh/h1KkC9DL1MHUOjyoRuS3dkSTK/mc0rlkS4mr7bHa1YuZzAwgEJA2fao0+N+ORmTFhoJByuM/0SSlCUwHSML/4XAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA6oD6ryWInb5ctFxn3fRGtBXzsR1s1sIbvxCfvZFk2G/yeQi3I3HnLi00ykM+5Kt6+HskukSJAtJRoFN5EX0SPAQQEAAIBA4kBYURSR1BONQEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAgAAAAAAAAAaH/5f9qLe28meTv5jASAsuxm4MzIqW+BheXmvFe4/4xd1E9pvTIDESM14Fqp0qHMsC/Jg4gDBOcjnUwOEdloAy37ZL2x78MmhI4oa5e+f89czz5of6Vq6AA=";
const signature = "9c1hb5P2CB4Z9dKBJoVcFjeWsrQKVWThVLVuPrwYNbcZJC2vaBhseBy92yE63E1XHj9Wju66JQ4XhSarCDJECCY";
const earlierWire = "AYQh452Ue19I+U+SIC6caMTNhBVhTPQuVF1NFrXu51pFbVPc8/Rsh/mUogZoy6RNn/ohHX6G/UYfOGZP9dXMJAkBAAIFdAfhqGk0tDL5Qxw3yklbqTdb2Yi5pEhBNsNDkGyBh/h1KkC9DL1MHUOjyoRuS3dkSTK/mc0rlkS4mr7bHa1YuZzAwgEJA2fao0+N+ORmTFhoJByuM/0SSlCUwHSML/4XAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA6oD6ryWInb5ctFxn3fRGtBXzsR1s1sIbvxCfvZFk2GyuHBn3AoLHrQ5S6poqmTiiUpigk982mpyryJ0n8bofmAQQEAAIBA4kBYURSR1BONQEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAQAAAAAAAAA7F7G7I2KQi4CInmVDL7xV2Zec8bcGUYvssSeSVZ/LAhXHfIInvWB+09KT6U5SMzgtaAlKz1kQsJkfUPsM0dHFbl6wKv61XAhV9cLfpTxA5Q+GcD+BRovaQA=";
const note = base64ToBytes(wire).slice(-136, -1);
const slot = 533572236;
const signal = new AbortController().signal;

function check(ok: boolean, what: string) {
  if (!ok) throw Error(what);
}
async function reject(run: Promise<unknown>, expected: RegExp) {
  try { await run; }
  catch (e) { if (expected.test(String(e))) return; throw e; }
  throw Error("Accepted wrong input " + expected);
}

const { pool, vault, vk, account } = fundingFixture();
let mode = "", signed = 0, saved = "", sent = 0, checks = 0;
const currentWire = () => base64ToBytes(mode === "cancel" ? earlierWire : wire);
const context = (value: unknown) => ({ context: { slot }, value });
function result(method: string, params: unknown[]) {
  switch (method) {
    case "getGenesisHash": return mode === "genesis" ? "wrong" : genesisHash();
    case "getMultipleAccounts": {
      const addresses = params[0] as string[];
      check(addresses[4] === "2RZFKaLtZShjLWHon9o3vGgkQhk4tp2HV8rSKjq1AdE9", "VK address");
      const extra = addresses.length === 6 && mode !== "truncated" ? [mode === "spent" ? {} : null] : [];
      return context([account(pool), mode === "rent" ? null : account(vault), { executable: true },
        { executable: true }, account(vk, verifierId(), 2_810_148), ...extra]);
    }
    case "getMinimumBalanceForRentExemption": return params[0] === 104 ? 597_400 : 329_600;
    case "getBalance": return context(mode === "short" ? 334_607 : 334_608);
    case "getLatestBlockhash": return context({ blockhash: mode === "cancel"
      ? "3vuwzTJ8BMrVSFPaXdBHzKyxQbhSTp36eMSwoYQAWRBB" : "J17hrpeCUzJ5fTic5XxfDdnEru77Ei2KTfk6m313QmhQ" });
    case "getFeeForMessage":
      check(params[0] === bytesToBase64(currentWire().slice(65)), "message differs from published SDK bytes");
      return context(mode === "fee" ? 5001 : 5000);
    case "sendTransaction":
      check(saved === signature && params[0] === wire, "unsigned, unrecorded or altered deposit");
      sent++;
      return signature;
    case "getSignatureStatuses":
      check((params[0] as string[])[0] === signature, "lookup signature");
      return context([{ confirmationStatus: mode === "pending" ? "processed" : "confirmed", slot, err: mode === "failed" ? {} : null }]);
    default: throw Error("Unexpected RPC method " + method);
  }
}
globalThis.fetch = async (url, opts) => {
  check(url === "https://api.devnet.solana.com" && opts?.redirect === "error", "RPC changed");
  const { method, params, id } = JSON.parse(String(opts?.body));
  const value = result(method, params);
  if (method === "sendTransaction") {
    if (sent === 1) return new Response(null, { status: 500 });
    if (sent === 2) throw new DOMException("lost response", "TimeoutError");
    return Response.json({ id, jsonrpc: "2.0", error: { code: -32002 } }); // already processed
  }
  if (method === "getSignatureStatuses" && mode === "confirmed") {
    if (++checks === 1) return new Response(null, { status: 429 });
    if (checks === 2) return new Response(null, { status: 500 });
  }
  return Response.json({ id, jsonrpc: "2.0", result: value });
};

const events = new EventTarget();
Object.defineProperty(globalThis, "window", { value: events });
const address = "8owGGwEaXVFh3rxtbxSQyMUqfnV3zopvmCcTbjLrJRRH";
const chains = ["solana:devnet"];
events.addEventListener("wallet-standard:app-ready", event => (event as CustomEvent).detail.register({
  name: "Replay", chains, features: {
    "standard:connect": { connect: () => ({ accounts: [
      { publicKey: base58ToBytes(address), address, chains, features: ["solana:signTransaction"] },
    ] }) },
    "solana:signTransaction": {
      supportedTransactionVersions: ["legacy"],
      signTransaction({ transaction, chain }: { transaction: Uint8Array; chain: string }) {
        signed++;
        const unsigned = currentWire().fill(0, 1, 65);
        check(chain === chains[0] && bytesToBase64(transaction) === bytesToBase64(unsigned), "wallet bytes");
        const signedTransaction = currentWire();
        if (mode === "altered") signedTransaction[70] = 0;
        if (mode === "signature") signedTransaction[1] = 0;
        return [{ signedTransaction }];
      },
    },
  },
}));
const payer = await wallets()[0]!.connect();
check(payer.address === address, "incorrect payer");
const submit = (input = note) => payer.deposit(input, signal, async s => {
  if (mode === "journal") throw Error("journal unavailable");
  saved = s;
});
await reject(submit(note.slice().fill(20, 39, 40)), /one to four/);
await reject(submit(note.slice().fill(1, 7, 8)), /native/);
await reject(poolState(signal, slot + 1), /Stale/);
vk[72] = 0;
await reject(submit(), /frozen/);
vk[72] = 1;
pool[234] = 2;
await reject(submit(), /D12/);
pool[234] = 1;
for (const [test, error] of [["genesis", /genesis/], ["rent", /account/], ["short", /reserve/], ["fee", /fee/]] as const) {
  mode = test;
  await reject(submit(), error);
}
check(!signed && !sent, "unsafe request reached wallet");
mode = "truncated";
await reject(poolState(signal, slot, address), /Incomplete/);
mode = "spent";
check((await poolState(signal, slot, address)).spent, "missed marker");
mode = "absent";
check(!(await poolState(signal, slot, address)).spent, "missing nullifier");
mode = "altered";
await reject(submit(), /changed/);
mode = "signature";
await reject(submit(), /signature/);
mode = "journal";
await reject(submit(), /journal unavailable/);
check(!sent, "sent before persistence");
mode = "cancel";
const stop = new AbortController();
await reject(payer.deposit(currentWire().slice(-136, -1), stop.signal, async s => {
  saved = s;
  stop.abort();
}), /Stopped before sending/);
check(!!saved && !sent, "stop during journal went to RPC");
mode = "failed";
await reject(confirmDeposit(signature, signal), /failed/);
mode = "pending";
check(await depositStatus(signature, signal) === undefined, "used an unconfirmed slot");
mode = "confirmed";
const before = signed;
const first = submit();
await reject(submit(), /already requested/);
const receipt = await first;
await reject(submit(), /already requested/);
check(receipt.signature === signature && receipt.slot === slot && sent === 3 &&
  checks === 3 && signed === before + 1, "retry changed the message, signed twice or lost the receipt");
check(await sessionWallet() === await sessionWallet(), "session key changed");
console.log("D12 funding replay passed at slot", slot);
