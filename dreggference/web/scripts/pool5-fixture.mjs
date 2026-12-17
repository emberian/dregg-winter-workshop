// Public synthetic relay, browser cryptography remains real. Never sends any RPC.
import assert from "node:assert/strict";
import { randomBytes } from "node:crypto";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { keccak_256 } from "@noble/hashes/sha3.js";

export const deployment = {
  network: "solana-devnet",
  dreggfi_program_id: "4wrNLFWSEBbQPbPRT6rJYJnd7aULW8V62YgtTBh9UW4a",
  dsig_verifier_program_id: "BjY7RhDXchJM1QKXgnzjV3WWU14EgBDBf9j9ubmTZ1PS",
  pool_id: "5b44915c71bb70797d952473313475f8e4a501cfdc8ca508d14c5358d21b047a",
  pool5_pda: "BYu5TXc1CJLw1Z5GjFmAauyXVNuQ7CrpGx6PH4HY5Bwc",
  pool_scope: "704a8d9fd26d31b68595ca13470485450f9576e586709dfe8016873750bd6034",
  relayer_pubkey: "07".repeat(32),
  pool_depth: 12, atomic_swap_available: true, atomic_swap_change: "DRGJSM03",
  direct_joinsplit_vk_digest: "17bde09e12a441d03a1390acadcbd5f75397de3ad0b0f03f771ffcfc17c6d43d",
  spine_joinsplit_vk_digest: "9b3a8de7eaf10b8dd71c1790a040da2935712602535762f096e913f9eafa26be",
  coreceipt_funding_vk_digest: "6ed8efa2c150572787070485e484a5801a73d473502b6bebf3b0d6386d8b82d1",
};
export const d2 = {
  ...deployment, pool_depth: 2,
  direct_joinsplit_vk_digest: "00465a46fd1c4e91f98436a1c65988b56dddb45c5c7fa3c4e72a5d0e1790a306",
  spine_joinsplit_vk_digest: "00465a46fd1c4e91f98436a1c65988b56dddb45c5c7fa3c4e72a5d0e1790a306",
  coreceipt_funding_vk_digest: "16ef711d96a7561662220497b9da612ce7bdf4e8476d42019430c2727f4d720a",
};

const hex = value => Buffer.from(value).toString("hex");
const bytes = value => Buffer.from(value, "hex");
const word = n => Buffer.alloc(8).fill(0).map((_, i) => Number(BigInt(n) >> (8n * BigInt(i)) & 255n));
const hash = (tag,...parts) => Buffer.from(turboshake256(Buffer.concat([Buffer.from(tag),...parts]), {D:31,dkLen:32}));
const node = leaves => hash("DRGPQN1", ...leaves);

function acceptPair(body) {
  assert.equal(body.drgdisc3_memos.length,2);
  const envelopes = body.drgdisc3_memos.map((s, slot) => {
    const memo = Buffer.from(s,"base64"), size = Buffer.alloc(4);
    assert.equal(memo.length,2136);
    assert.equal(memo.subarray(0,8).toString(),"DRGJSM03");
    assert.equal(memo[8],0);
    assert.equal(memo[9],slot);
    assert.equal(memo.subarray(10,18).toString(),"DRGDISC2");
    assert.equal(memo.readUInt32LE(memo.length-516),512);
    size.writeUInt32LE(memo.length);
    return Buffer.concat([size,memo]);
  });
  const hashInput = Buffer.concat([Buffer.from("DRGJS5/MEMO/v1"),Buffer.of(2,0,0,0),...envelopes]);
  assert.equal(body.memo_hash,hex(keccak_256(hashInput)));
}

function tree(items, depth) {
  let empty = Buffer.alloc(32);
  let layer = items.slice();
  const paths = layer.map(() => []);
  for (let level = 0; level < depth; ++level) {
    while (layer.length % 4) layer.push(empty);
    paths.forEach((steps,i) => {
      const at = i >> (2*level);
      const siblings = layer.slice(at & ~3, (at & ~3) + 4).map(hex);
      siblings.splice(at % 4, 1);
      steps.push({ position: at % 4, siblings });
    });
    layer = Array.from({length: layer.length/4}, (_,i) => node(layer.slice(4*i, 4*i+4)));
    empty = node([empty,empty,empty,empty]);
  }
  return { paths: {...paths}, root: hex(layer[0] ?? empty) };
}

// The DRGPOOL5 account a Devnet RPC would return for a snapshot: the header
// Pool5State::load checks and the snapshot root in its recent-root slot.
export async function poolAccount(server, root, count) {
  const { base58ToBytes } = await server.ssrLoadModule("/src/encoding.ts");
  const { DEVNET_GENESIS } = await server.ssrLoadModule("/src/pool5-deployment.ts");
  const account = Buffer.alloc(10_128);
  account.write("DRGPOOL5", 0);
  bytes(deployment.pool_id).copy(account, 8);
  Buffer.from(base58ToBytes(DEVNET_GENESIS)).copy(account, 40);
  Buffer.from(base58ToBytes(deployment.dsig_verifier_program_id)).copy(account, 72);
  for (let i = 0; i < 4; ++i) account.fill(0x61 + i, 104 + 32 * i, 136 + 32 * i);
  account[232] = 12; account[233] = 255; account[234] = 1;
  account.writeUInt32LE(count, 236);
  bytes(root).copy(account, 1392 + (count % 208) * 32);
  return account.toString("base64");
}

export async function fixture(server) {
  const { VaultWasm, descriptorFromBytes } = await server.ssrLoadModule("/src/vault.ts");
  const previous = globalThis.document;
  globalThis.document = {baseURI: server.resolvedUrls.local[0]};
  const vault = await VaultWasm.load({threads:1});
  globalThis.document = previous;
  const commitments=[], pairs=[], spent=[], memos=[], deposits=[];
  const gap = tree([hash("DRGPOI/GAP/v1", word(0), word(2n**64n-1n))],6);
  const status = { ...deployment, assets: {usdc: "03".repeat(32), wsol: "01".repeat(32)},
    current_slot: "850", min_security_tier: "Everyday80", poi_depth: 6, bad_gap_root: gap.root };
  function snapshot() {
    const notes = tree(commitments,12);
    const clean = tree(commitments.map((cm,i)=>hash("DRGPOI/CLN/v1",word(i),cm)),6);
    return { ...status, current_pool_root: notes.root, pool_root: notes.root, leaf_count: commitments.length,
      paths: notes.paths, drgdisc3_pairs: pairs, drgdisc2_memos: memos, spent_nullifiers: spent,
      clean_assoc_root:clean.root, association_witnesses: commitments.map((cm,i)=>({
        deposit_leaf_idx:String(i),note_cm:hex(cm),assoc_leaf_idx:String(i),clean_path:clean.paths[i],
        bad_gap_lo:"0",bad_gap_hi:String(2n**64n-1n),gap_slot_idx:"0",gap_path:gap.paths[0],
      })) };
  }
  async function deposit(desc,asset,amount,salt) {
    const note = Buffer.concat([Buffer.from("DRGPN5\x01"),bytes(asset),word(amount),desc.ownerRoot,Buffer.alloc(32),salt]);
    const cm = await vault.noteCommitment(note);
    deposits.push(note);
    const index = commitments.length;
    const env = await vault.call("pool5_seal_discovery_memo", [desc.ek1024,desc.dirId,note,word(index),Buffer.alloc(0),randomBytes(32)],"pz");
    commitments.push(cm);
    memos.push(Buffer.from(env).toString("base64"));
    return {leaf_index:String(index), pool_root:snapshot().pool_root, note_cm:hex(cm),drgdisc2_memo:memos.at(-1)};
  }
  async function handle(path, body) {
    if (path === "/v1/inference/status") return {ready:false};
    if (path === "/v1/status" || path === "/v1/sync") return snapshot();
    const tx_signature = "3".repeat(88);
    if (path === "/v1/devnet/faucet") {
      const desc=descriptorFromBytes(Buffer.from(body.receive_descriptor,"base64"));
      assert.equal(body.ownerRoot5,hex(desc.ownerRoot));
      assert.equal(body.pool_scope,status.pool_scope);
      assert.match(body.note_salt,/^[0-9a-f]{48}$/);
      return {tx_signature,pool_scope:status.pool_scope,...await deposit(desc,status.assets[body.asset],body.amount,bytes(body.note_salt))};
    }
    if (path === "/v1/intent/swap") {
      assert.deepEqual(Object.keys(body).sort(), ["buy_asset","coreceipt_proof","drgdisc3_memos","fill_secret",
        "memo_hash","order_salt","receive_descriptor","sell_asset","settlement_mode","terms_bytes"]);
      const desc = descriptorFromBytes(Buffer.from(body.receive_descriptor,"base64"));
      const terms = Buffer.from(body.terms_bytes,"base64");
      const stmt = body.coreceipt_proof.statement;
      assert.equal(body.settlement_mode,"atomic_flash_swap");
      assert.equal(body.sell_asset,"usdc");
      assert.equal(body.buy_asset,"wsol");
      acceptPair(body);
      assert.equal(body.coreceipt_proof.vk_digest,status.coreceipt_funding_vk_digest);
      assert.equal(terms.readBigUInt64LE(64),10000000n);
      assert.equal(terms.readBigUInt64LE(72),10000000n);
      assert.equal(terms.readBigUInt64LE(80),10000000n);
      assert.equal(hex(terms.subarray(120,152)),hex(desc.ownerRoot));
      assert.equal(hex(terms.subarray(152,184)),hex(desc.ownerRoot));
      assert.equal(hex(terms.subarray(248)),hex(keccak_256(Buffer.concat([Buffer.from("DRGPOOL5/SWAP-DESCRIPTOR/v1"),
        bytes(body.order_salt),desc.raw]))));
      assert.equal(stmt.pool_root,snapshot().pool_root);
      assert.equal(stmt.pool_scope,status.pool_scope);
      assert.equal(stmt.pub_out,"0");
      const { base58ToBytes } = await server.ssrLoadModule("/src/encoding.ts");
      const binding = keccak_256(Buffer.concat([Buffer.from("DRGPOOL5/SPEND/v1"),
        base58ToBytes(status.dreggfi_program_id),bytes(status.pool_id),bytes(status.relayer_pubkey),Buffer.alloc(33),bytes(body.memo_hash)]));
      assert.equal(stmt.binding,hex(binding));
      spent.push(stmt.nf0,stmt.nf1);
      pairs.push({first_leaf_index:String(commitments.length+1),cm_out0:stmt.cm_out1,cm_out1:stmt.cm_out2,
        atomic_swap:true,memo_hash:body.memo_hash,memos:body.drgdisc3_memos});
      commitments.push(bytes(stmt.cm_out0),bytes(stmt.cm_out1),bytes(stmt.cm_out2));
      const proceeds = await deposit(desc,status.assets.wsol,20000000n,randomBytes(24));
      return {tx_signature,order_id:stmt.cm_out0,settlement_route:"atomic_flash_swap",sold_amount:"10000000",
        buy_delivered:"20000000",buy_proceeds_cm:proceeds.note_cm};
    }
    if (path === "/v1/relay/joinsplit") {
      const proof=body.joinsplit;
      const stmt=proof.statement;
      assert.equal(body.settlement_mode,"direct_l1");
      assert.equal(body.recipient,status.relayer_pubkey);
      assert.equal(body.public_withdraw_amount,"0");
      assert.equal(proof.vk_digest,status.direct_joinsplit_vk_digest);
      assert.equal(stmt.pool_root,snapshot().pool_root);
      assert.equal(stmt.pool_scope,status.pool_scope);
      assert.equal(body.poi_mode,"Both");
      for (const index of [0,1]) {
        const poi = body.association_proofs[index];
        assert.equal(poi.statement.poi_link_commit, stmt["poi_link_commit"+index]);
        assert.equal(poi.statement.clean_assoc_root,snapshot().clean_assoc_root);
        assert.equal(poi.statement.bad_gap_root,gap.root);
        assert.equal(poi.profile,"Qrom128");
      }
      acceptPair(body);
      assert.ok(!spent.includes(stmt.nf0) && !spent.includes(stmt.nf1));
      const first = commitments.length;
      commitments.push(bytes(stmt.cm_out0),bytes(stmt.cm_out1));
      pairs.push({first_leaf_index:String(first),cm_out0:stmt.cm_out0,cm_out1:stmt.cm_out1,memo_hash:body.memo_hash,memos:body.drgdisc3_memos});
      spent.push(stmt.nf0,stmt.nf1);
      return {tx_signature,poi_verified:true,settlement_mode:body.settlement_mode,output_tree:"pool5_l1",
        out0_leaf_index:String(first),out1_leaf_index:String(first+1),output_tree_root:snapshot().pool_root,
        public_withdraw_amount:body.public_withdraw_amount};
    }
    throw new Error("Unexpected request " + path);
  }
  return {status,handle,deposits,poolAccount};
}
