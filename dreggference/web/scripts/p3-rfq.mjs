// Playwright functions run inside independent wallet contexts. The test
// initializer models a pre-authenticated private channel between the peers.
export async function issue({ side, secret, session, expiry, owners, address, receive, deposit }) {
  const { issueInvoice, quoteChannel } = await import("/src/evm-quote-box.ts");
  const { bytesToHex, hexToBytes, randomBytes } = await import("/src/encoding.ts");
  const { readEvmSnapshot } = await import("/src/evm-snapshot.ts");
  const { vault, ownerRoot } = window.fixture;
  const asset = hexToBytes(deposit.asset,32);
  const funded = { ownerRoot, amount:deposit.amount, salt:hexToBytes(deposit.salt,24) };
  const invoice = await vault.evmCommitment(asset, funded);
  const s = await readEvmSnapshot({request:window.snapshotRpc},vault,address,0n,{invoice});
  if(s.state !== "verified" || owners[side] !== bytesToHex(ownerRoot)) throw Error("Missing wallet funding");
  const context = { scope:s.poolScope, session:hexToBytes(session,32), expiry, issuer:side,
    owners:owners.map(o=>hexToBytes(o,32)) };
  const key = new Uint8Array(secret);
  const channel = await quoteChannel(key);
  key.fill(0);
  const terms = {asset:hexToBytes(receive.asset,32), amount:receive.amount};
  const { note, frame } = await issueInvoice(channel, context, terms);
  window.fixture.privateQuote = {context,channel,asset,funded,s,receive:{asset:terms.asset,note},
    changeSalt:randomBytes(24)};
  return bytesToHex(frame);
}

export async function accept({ frame, amount }) {
  const { acceptInvoice, quoteChannel } = await import("/src/evm-quote-box.ts");
  const { bytesToHex, hexToBytes, randomBytes } = await import("/src/encoding.ts");
  const { evmQuoteCapsule } = await import("/src/evm-rfq.ts");
  const { privateQuote, vault, ownerRoot } = window.fixture;
  const { context, channel, asset, funded, s, receive, changeSalt } = privateQuote;
  const side = context.issuer;
  const peer = {...context,issuer:1-side};
  const terms = {asset,amount};
  const data = hexToBytes(frame,52);
  const corrupted=data.slice(); corrupted[13]^=1;
  for (const [k,c,t,v] of [
    [channel,peer,terms,corrupted], [channel,context,terms,data],
    [channel,{...peer,expiry:peer.expiry+1n},terms,data],
    [channel,{...peer,scope:randomBytes(32)},terms,data],
    [channel,{...peer,session:randomBytes(32)},terms,data],
    [channel,{...peer,owners:peer.owners.slice().reverse()},terms,data],
    [channel,peer,{asset,amount:amount+1n},data],
    [channel,peer,{asset:receive.asset,amount},data],
    [await quoteChannel(randomBytes(32)),peer,terms,data],
  ]) {
    try { await acceptInvoice(k,c,t,v); } catch (e) {
      if(e.name==="OperationError") continue;
      throw e;
    }
    throw Error("Unexpected invoice acceptance");
  }
  const pay = await acceptInvoice(channel,peer,terms,data);
  const change = {ownerRoot,amount:funded.amount-amount,salt:changeSalt};
  const empty = () => ({ownerRoot,amount:0n,salt:randomBytes(24)});
  const spend = { asset, poolScope:s.poolScope, root:s.root, memoHash:new Uint8Array(32),
    inputs:[{index:s.indices[0],path:s.paths[0],note:funded},
      {index:0,path:s.paths[1],note:empty(),dummy:true}],
    outputs:[pay,change,empty()], recipient:new Uint8Array(20),withdrawal:0n };
  window.fixture.plan = {side,expiry:context.expiry,spend,receive};
  delete window.fixture.privateQuote;
  // Each owner retains two encrypted records, independent of the channel.
  const self = await vault.descriptor();
  const seal = async (asset,note) => {
    const sealed = await vault.sealEvmMemo(s.poolScope,asset,[note,empty(),empty()],[self,self,self]);
    return {sealed:bytesToHex(sealed),scope:bytesToHex(s.poolScope),
      expected:bytesToHex(await vault.evmCommitment(asset,note))};
  };
  return { preview:bytesToHex(evmQuoteCapsule(await vault.previewEvm(spend))),
    incoming:await seal(receive.asset,receive.note), change:await seal(asset,change) };
}
