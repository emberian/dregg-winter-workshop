# Worker HTTP admission and recovery

## Chat and matrix billing

Workers that charge for matrix queries reject `/v1/chat/vrf_commit` and `/v1/chat/completions` by default. Chat carries no escrow or signed query authorization. To keep offering chat alongside paid matrix queries, pass `--allow-unbilled-chat` to `serve` or call `WorkerHttpServer::set_unbilled_chat_enabled(true)`. This explicitly offers chat for free. Setting `--fee 0` makes both paths free. Attaching a model with `--stapled-gguf` alone does not enable free service on a paid worker.

One chat operation can run per worker at a time. Busy requests receive 503 before consuming the VRF sequence. Keep the same commitment for such a retry. The verified client pays one local tick only after checking the entire answer. This local meter does not debit a worker escrow. Use [funded inference](funded-inference.md) for Pool5 settlement.

The verified HTTP client generates one private delivery ID per invocation and retries a transport failure once with the identical serialized request. The worker may redeliver its most recent opted-in response up to 32 MiB for 30 seconds, with lazy eviction on a later request. Keep this request private. A different body, a plain request without the ID, eviction or a restart cannot recover the result. A consumed draw remains consumed. A 409 is not permission to charge or report successful delivery.

## Pool opens

Before submitting, retain the original `PoolOpenTabRequest` securely. Its `recovery_tab()` derives the escrow address from the delegation. Retain the payer's binding of that address to its final Ed448 query key as well. After an uncertain submission or interrupted registration, use `HttpWorkerClient::recover_pool_open` with the same request and signed binding. This uses `POST /v1/tab/register`. It neither submits another spend nor asks the worker to forget a prior bill.

Check the original signature and escrow on the intended chain. A missing account is inconclusive. Recovery requires the confirmed escrow to still be open, eligible for service and payable to that worker. Recovering service does not rebuild the anonymous pool's local deposit history. Clients must retain their recovery information independently of the worker.

A nonconfirming processed signature returns a confirmation timeout with its original signature for reconciliation. The polling interval is bounded, though a single RPC can itself take additional time. A timeout alone never authorizes a new signature.
