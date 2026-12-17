import { labTools } from "./lab-tools";
import { flows } from "./flows/records";
import { cases } from "./flows/recovery";

export type Destination = { label:string; note:string; path:string; kind:string; icon:string; terms?:string };
const entry=(kind:string,icon:string)=>(path:string,label:string,note:string,terms=""):Destination=>
  ({label,note,path,kind,icon,terms});
const image=entry("Image","image"),page=entry("Tool","workshop");
const wallet=entry("Wallet","wallet"), compute=entry("Compute","compute");
const log=entry("Activity","activity"), explorer=entry("Explorer","explorer");
const runs=flows.flatMap(flow=>flow.runs.map(run=>({
  kind:"Recorded run", icon:"runs",label:flow.title+" · "+run.name,note:run.outcome,
  path:"protocol/"+flow.id+"/"+run.id, terms:[flow.platform,flow.method,flow.id,...flow.actors].join(" ")
})));
export const counts=[labTools.length,runs.length,cases.length];
export const destinations:Destination[]=[
  ...labTools.map(t=>page("lab/"+t.path,t.label,t.description,t.group+" "+t.path+(t.path==="exchange"?" private swap bilateral RFQ":""))),
  image("image/inference","Bonsai · Layer selector","Follow a token through 24 layers and 96 projections.","compute neural network"),
  image("image/inference/simd","CPU · SIMD","Change eight inputs and follow 64 columns of Bonsai weights.","parallel scan processor"),
  image("image/inference/gpu","WebGPU checks","Trace a thread through the buyer’s private checks.","shader parallel GPU"),
  image("image/inference/copper","Patch bay","Follow live object links through copper traces or cables.","relations buchla"),
  image("image/history","Payment sequencer","Replay 32 calls and compare the resulting proofs.","sheetpan recursion"),
  image("image/browser","Browser settlement","Trace the Solana payment for a confidential token.","payword compute"),
  image("image/transfer","Private transfer","Read the statement, proof and receipt for a Solana payment."),
  image("image/swap","Funded swap","Follow order funding and the final swap in the pool.","solana trade"),
  image("image/sepolia","Sepolia payment","Trace an ETH deposit, transfer, publication and both exits.","ethereum"),
  image("image/pool","Live pool","Inspect the deployed Solana pool and recent operations."),
  wallet("wallet","Solana wallet","Open your Devnet portfolio and scan notes."),
  wallet("receive","Receive a payment","Copy your Solana receiving descriptor."),
  wallet("send","Send a payment","Send a private note on Solana Devnet."),
  wallet("exit","Withdraw to a Solana wallet","Prove a withdrawal from Pool5 to a public Devnet address.","exit unshield payout"),
  wallet("swap","Swap tokens","Exchange test assets on Solana Devnet.","trade"),
  wallet("faucet","Devnet faucet","Fund a test balance."),
  wallet("recover","Recover a wallet payment","Check saved sends and orders on Solana.","pending lost"),
  wallet("sepolia","Ethereum wallet · Sepolia (experimental)","Send test ETH as encrypted notes. Gas payments are public.","shielded deposit receive withdraw publish root"),
  compute("buy","Bonsai · Solana Devnet","Buy confidential inference with test SOL.","AI browser"),
  compute("buy/native","Bonsai · Native R1","Open a local encrypted order or verify a signed receipt.","D12 worker payment refund GPU voucher 96 projections"),
  compute("buy/ethereum","Bonsai · Ethereum Sepolia","Buy confidential inference. Your test ETH payment is public.","AI browser unshielded billing"),
  log("activity","Solana transactions","Browse recent Devnet operations and fees."),
  log("activity/receipts","Check a receipt","Check signed replay or Native R1 receipts on this device.","calltree payment evidence offline R1 encrypted receipt"),
  log("activity/ethereum","Sepolia transactions","Browse vault and inference escrow receipts.","ETH Ethereum"),
  explorer("explorer","Solana explorer","Read transaction evidence and replay captured proofs."),
  explorer("ethereum","Ethereum explorer","Compare verification gas and calldata.","Sepolia EVM"),
  page("lab","All tools","Run an experiment in the Workshop.","Lab"),
  page("protocol/interchain/sol-eth-paid/finality/mainnet","Chain finality","Verify an Ethereum transfer, a test escrow or two frozen Solana banks in this browser.","Fulu Votor committee consensus receipt"),
  entry("Workshop","runs")("protocol","Recorded runs","Search and check the measured results of earlier experiments.","research"),
  entry("Workshop","recover")("protocol/recover","Recovery cases","Browse interruptions and recovery by participant.","research"),
  ...runs,
  ...cases.map(([role,flow,run,label,note])=>entry("Recovery · "+role,"recover")(
    "protocol/recover/"+flow+"/"+run,label,note,"recovery "+role+" "+flow)),
];
