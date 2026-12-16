"""Local recipient bridge. The recipient sends its invoice directly to the billing
signer before funding. A successful fill publishes the invoice.
Chrome's virtual authenticator is ephemeral and simulates user verification.
"""
from contextlib import ExitStack, contextmanager
from pathlib import Path
import subprocess


@contextmanager
def Recipient(scope, program, amount, *, legacy_agave=False):
    web = Path(__file__).resolve().parents[1] / "web"
    cmd = ["node", "scripts/solana-rows.mjs", "claim", scope, program, str(amount)]
    if legacy_agave:
        cmd[2] = "claim-legacy-agave"
    with ExitStack() as stack:
        wallet = _Wallet(cmd, web, stack)
        try:
            yield wallet
            wallet.browser.stdin.close()
            if wallet.browser.wait(timeout=30):
                raise RuntimeError("recipient browser failed")
        finally:
            if wallet.browser and wallet.browser.poll() is None:
                wallet.browser.kill()


class _Wallet:
    def __init__(self, cmd, web, stack):
        self.cmd = cmd
        self.web = web
        self.stack = stack
        self.browser = None

    def _answer(self, request=None, marker=None):
        if request is not None:
            print(request, file=self.browser.stdin, flush=True)
        for line in self.browser.stdout:
            if line.startswith("!") and line.endswith("\n"):
                return line[1:-1]
            if line.startswith("?") and marker:
                print(marker(line.strip()), file=self.browser.stdin, flush=True)
            else:
                raise RuntimeError("unknown wallet response")
        raise RuntimeError("missing wallet response")

    def issue(self, issuer):
        # The controller already sent the public billing request. Give the
        # wallet a one-way pipe to the same signer for the private response.
        if self.browser is not None:
            raise RuntimeError("already issued")
        issuer.stdin.flush()
        fd = issuer.stdin.fileno()
        self.browser = self.stack.enter_context(subprocess.Popen(
            [*self.cmd, str(fd)], cwd=self.web, text=True, pass_fds=(fd,),
            stdin=subprocess.PIPE, stdout=subprocess.PIPE,
        ))
        descriptor = bytes.fromhex(self._answer())
        if len(descriptor) != 1728:
            raise RuntimeError("missing recipient descriptor")
        return descriptor

    def prepare(self, bank, send, message):
        def marker(query):
            send(bank, query)
            return message(bank, "spent")

        message(bank, "destination")
        recipient, onward = self._answer("destination").split()
        send(bank, recipient, onward)
        send(bank, bytes.fromhex(self._answer(message(bank, "withdraw"), marker)))
        return recipient, onward

    def withdraw(self, bank, send, message, *, interrupted=False):
        def marker(query):
            send(bank, query)
            return message(bank, "spent")

        self.prepare(bank, send, message)
        if interrupted:
            message(bank, "cleaned")
            if self._answer("recovered-unspent", marker) != "unspent":
                raise RuntimeError("lost access after partial upload")
            send(bank, "done")
            return
        send(bank, bytes.fromhex(self._answer(message(bank, "onward"))))
        message(bank, "withdrawn")
        if self._answer("spent", marker) != "unavailable":
            raise RuntimeError("spent note still spendable")
        send(bank, "done")
