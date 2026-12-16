# Which actor can consume a Catena answer?

The [Powercall example](../../panzk/crates/panzk-zkvm/examples/powercall_evidence.rs)
replays class 5, instance 2 of the [funded upgrade](funded-upgrade.md).
The actor requested the pinned Catena group delta on 18 words. Its two
pending calls had identical arguments but reserved different versions of
selector 2. The second answer arrived before its handler was installed.
After installation the actor wrote the verified result into its designated
memory cell. Both the direct host and the Powercall path reproduced the
original 2,072-byte delivered Bushel checkpoint exactly. No asset moved
in this turn. The bounty belongs to the earlier upgrade.

**The same public statement can answer the wrong call.** We took the
45,868-byte DRGTEV01 receipt from the original parked image and generated
a second valid proof for the actual sibling. They had identical
`statement_digest()` and `output_digest()`. Projecting either one onto the
requested form gave the same 48-byte bus value. The sibling failed
[proof verification](../../panzk/crates/panzk-zkvm/src/agent_continuation.rs)
under that form's digest. A port populated by just hashing the public
statement would have missed this difference.

## What crosses the boundary

1. At suspension the receiver retains the two 64-bit target identifiers,
   the 50-byte pending form digest and a 32-byte context. These fields
   total 98 bytes before framing. The context commits to the deployment
   and [handler message](../../panzk/crates/panzk-zkvm/src/bushel_host/agent/live.rs),
   which includes the form and exact method descriptor. The same selector
   with the old circuit gives a different context. A separate 32-byte
   test owner MAC authorizes a resume with no additional action.
2. A local issuer verifies the detached proof against its own pinned
   Catena kernel, the requested inputs and the full form digest. It
   registers one `IssuerHook` under the kernel and context. The public
   port uses `PWRPORT1`, a digest of the kernel statement and output,
   and the context in the salt field. No hiding is intended. Proof
   randomness and retry time cannot create another slot.
3. The original parked host and detached packet go out of scope. The
   receiver restores the independently pinned installed host. It reads
   the current handler and parked answer, reconstructs the expected
   context and port, and consumes that port on a staged portal. Ordinary
   `resume_parked_agent` rechecks the proof and enforces the live
   handler, expiry and owner authorization. The receiver checks the
   resulting memory write, both roots and empty asset deltas before
   committing both in-memory copies.

A changed output, trailing bytes, wrong method, missing port, substituted
port, unavailable handler, expired call and altered MAC all failed. Separate
CLI checks refused a corrupted checkpoint and reversed stage pins. A
failed resume left the port available. A retry on the delivered host
found no pending call. A controller restoring the *valid old* installed
host found the shared port already consumed and left the host unchanged.

## Cost and trust

A local warm run used three fresh producer processes followed by one
example process. The example used scoped rustc compilation against warm
libraries, two DSIG threads and two code generation units. Single timings
include local scheduling noise.

| Operation | Time |
|---|---:|
| Read, authenticate and restore parked image | 7.03 ms |
| Decode, independently check and register detached answer | 2.27 ms |
| Read, authenticate and restore installed image | 2.57 ms |
| Direct delivery on a copy of the installed host | 1.05 ms |
| Delivery with staged portal and actor checks | 1.11 ms |

Both delivery measurements exclude registration, restoration and test
controls. Direct delivery is sufficient when a single host controls its
own history. The extra work buys a decision shared by controllers that
use the same portal. The producer stored one proof alongside 2,874 and
5,204 bytes for the parked and installed images. Both restores still
require the proof. The port supplies neither proof availability nor a
recursive certificate.

The supervisor pins authenticate the full expanded images. The example
projects only the Bushel snapshots and accepts their historical clock
and class installation. It has no upgrade authority and does not check
the intervening payment or latch. Public fixture MAC keys, test clocks
and a private in-memory portal are local assumptions. Copying or losing
the portal also copies or loses its replay protection. Staging clones
does not provide a durable commit. A live service needs authenticated
current heads and a recovery protocol for the actor and portal together.

## Reproduce

Use the warm full-feature library test binary and certificate directory
from [the original rehearsal](funded-upgrade.md#reproduce) as
`TEST_BINARY` and `CERTS`. Set `EXAMPLE` to the built `powercall_evidence`
binary (the full-feature `panzk-zkvm` example). Run from the workspace root. The script saves each supervisor
head as it is issued and uses the existing storage reader to expand the
matching image. The private temporary directory retains the test run.

```sh
set -eu
export DSIG_THREADS=2 RAYON_NUM_THREADS=2
work=$(mktemp -d)
for stage in 1 2 3
do
  scripts/check-funded-upgrade "$TEST_BINARY" --certs "$CERTS" \
    --restart "$work/store" --through "$stage"
  cp "$work/store/head" "$work/head$stage"
done
python3 - "$work" "$EXAMPLE" <<'PY'
from pathlib import Path
from runpy import run_path
import subprocess, sys

work = Path(sys.argv[1])
read = run_path("scripts/check-funded-upgrade")["read_image"]
pins = []
for stage in (1, 2, 3):
    head = (work / f"head{stage}").read_bytes()
    assert len(head) == 33 and head[0] == stage
    pin = head[1:]
    image = read(work / "store/images", pin)
    (work / pin.hex()).write_bytes(image)
    pins.append(pin.hex())
subprocess.run([sys.argv[2], work, *pins], check=True)
PY
```
