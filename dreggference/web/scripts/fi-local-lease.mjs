// A separate PUBLIC payment after a wallet withdrawal on disposable Anvil.
// Exercise the buyer's real opening, recovery and refund code. No worker,
// vouchers or model. Only the caller's injected loopback RPC can transact.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { copyFileSync, mkdirSync, mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { build } from "esbuild";
import { PAYEE } from "./offer-fixture.mjs";
import { esbuildSite } from "./site-deployment.ts";

const web = fileURLToPath(new URL("../", import.meta.url));
const hex = bytes => "0x" + Buffer.from(bytes).toString("hex");
const word = x => BigInt(x).toString(16).padStart(64, "0");
const fee = tx => BigInt(tx.gasUsed) * BigInt(tx.effectiveGasPrice);

// Same source path and settings as eth-deploy's escrow build. The creation code, and the
// immutable byte ranges of the deployed code, sorted.
function escrowBuild() {
  const cwd = mkdtempSync(join(tmpdir(), "fi-local-lease-"));
  try {
    mkdirSync(join(cwd, "src"));
    copyFileSync(join(web, "../evm/script/InferenceLease.sol"), join(cwd, "src/Experiment.sol"));
    execFileSync("forge", ["build", "--root", cwd, "--offline", "-j2", "--use", "0.8.30",
      "--via-ir", "--optimize", "--optimizer-runs", "10000", "--evm-version", "cancun", "--silent"], { cwd });
    const out = JSON.parse(readFileSync(join(cwd, "out/Experiment.sol/InferenceLease.json")));
    const immutables = Object.values(out.deployedBytecode.immutableReferences ?? {}).flat()
      .map(({ start, length }) => [start, length]).sort((a, b) => a[0] - b[0]);
    return { init: out.bytecode.object, immutables };
  } finally {
    rmSync(cwd, { recursive: true, force: true });
  }
}
async function checkChain(rpc) {
  assert.equal(await rpc("eth_chainId"),"0x7a69");
  assert.match(await rpc("web3_clientVersion"),/^anvil/i);
}

export async function installLease({rpc,mined}) {
  await checkChain(rpc);
  const [from,worker]=await rpc("eth_accounts");
  const deploy=data=>rpc("eth_sendTransaction",{from,data,gas:"0x1000000"}).then(mined);
  const {service}=JSON.parse(readFileSync(join(web,"src/flows/eth-service-pins.json")));
  const p12=(await deploy(hex(readFileSync(join(web,"../evm/artifacts/Zku1SemVmVerifier.init.bin"))))).contractAddress;
  const {init,immutables}=escrowBuild();
  // The escrow's workerOwner is the payee a verified offer names; the fixture operator's here.
  const r=await deploy(init+word(p12)+word(worker)+PAYEE+
    service.model_sha256+word(service.unit_price));
  const escrow=r.contractAddress;
  // The escrow code every operator's escrow has: its runtime with the immutables zeroed.
  const runtime=Buffer.from((await rpc("eth_getCode",escrow,"latest")).slice(2),"hex");
  for(const [start,length] of immutables)runtime.fill(0,start,start+length);
  const escrow_code={masked_hash:hex(keccak_256(runtime)),immutables};
  Object.assign(service,{chain_id:31337,network:"ethereum-anvil",p12});
  delete service.early_ticks;
  return {pins:{service,escrow_code},operator:{pool:escrow,worker,worker_owner:PAYEE},
    manifest:{chainId:31337,escrow,p12,escrowCode:{maskedRuntimeHash:escrow_code.masked_hash,immutables},
      operators:[{escrow,worker,workerOwner:"0x"+PAYEE,weiPerTick:service.unit_price}],
      deploymentBlock:Number(r.blockNumber),deploymentHash:r.blockHash}};
}

// This additional entry is confined to the temporary rehearsal directory.
// Reuse the actual browser payment module and sealed IndexedDB storage. The
// fixture supplies a separate ephemeral storage secret and, in place of a
// verified worker offer, the escrow, worker and payee such an offer would name.
export async function localBuyer(pins,outDir,operator) {
  await build({
    stdin:{contents:`
      import {ethPayment,ethStatus} from "./src/buyer/eth-payment";
      import {paymentStorage} from "./src/buyer/payment-storage";
      const secret=crypto.getRandomValues(new Uint8Array(32));
      const storage=await paymentStorage(secret);
      secret.fill(0);
      const orderId=crypto.randomUUID();
      const read=()=>ethStatus(storage,orderId,0,AbortSignal.timeout(30000));
      export async function open(address) {
        const fund=ethPayment({provider:window.ethereum,address},storage,()=>true,undefined,${JSON.stringify({...pins.service,...operator})});
        const {grant,prefix,signature}=await fund({orderId,offset:0,count:1,signal:AbortSignal.timeout(30000)});
        grant.fill(0); prefix.fill(0);
        const {tx,channel,lease,remainder,refund}=await read();
        if (signature!==tx || refund) throw Error("Unexpected lease state");
        return {tx,channel,payer:lease.payer,expiry:lease.expiry,paidTicks:lease.paidTicks,
          ticks:lease.maxTicks,deposit:String(remainder)};
      }
      export async function refund() {
        const tx=await (await read()).refund();
        const status=await read();
        if (!status.lease.closed || !status.lease.refunded || status.refundTx!==tx ||
            status.lease.paidTicks!==0) throw Error("Expected unused lease refund");
        return tx;
      }
    `,resolveDir:web},platform:"browser",bundle:true,format:"esm",outfile:join(outDir,"demo-lease.js"),
    plugins:[{name:"local-lease",setup(b){
      b.onLoad({filter:/\/eth-service-pins\.json$/},()=>({contents:JSON.stringify(pins),loader:"json"}));
    }},esbuildSite(process.env.VITE_DREGG_NETWORK||"devnet",async file=>readFileSync(file),web)],
  });
}

export async function fundLocalLease({rpc,mined,receipt,before,payer,amount,bob,pins}) {
  await checkChain(rpc);
  const balance=async address=>BigInt(await rpc("eth_getBalance",address,"latest"));
  const credited=await balance(payer);
  assert.equal(credited+fee(receipt)-before,amount);
  const escrow=pins.service.pool,ticks=pins.service.ticks_per_token;
  const reserve=BigInt(pins.service.unit_price)*BigInt(ticks);
  assert(amount>=reserve && credited>=amount);
  // Separate explicit EIP-1193 authorization for each escrow transaction.
  bob.wallet.lease={escrow,value:reserve};
  const opened=await bob.page.evaluate(async address=>(await import("/demo-lease.js")).open(address),payer);
  assert.equal(opened.payer,payer);
  assert.equal(opened.ticks,ticks);
  assert.equal(opened.paidTicks,0);
  assert.equal(BigInt(opened.deposit),reserve);
  const buy=await mined(opened.tx);
  assert.equal(await balance(escrow),reserve);
  const debited=await balance(payer);
  assert.equal(credited-debited-fee(buy),reserve);
  assert(debited>=amount-reserve);
  await rpc("evm_setNextBlockTimestamp",opened.expiry);
  await rpc("evm_mine");
  bob.wallet.lease={escrow,value:0n};
  const refundTx=await bob.page.evaluate(async ()=>(await import("/demo-lease.js")).refund());
  const returned=await mined(refundTx);
  assert.equal(await balance(escrow),0n);
  assert.equal(await balance(payer)+fee(returned)-debited,reserve);
  const event=hex(keccak_256(Buffer.from("Refunded(bytes32,uint256)")));
  assert(returned.logs.some(l=>l.address===escrow && l.topics[0]===event &&
    l.topics[1]===opened.channel && BigInt(l.data)===reserve));
  return {...opened,escrow,refundTx,refundedWei:String(reserve),feeWei:String(fee(buy)+fee(returned))};
}
