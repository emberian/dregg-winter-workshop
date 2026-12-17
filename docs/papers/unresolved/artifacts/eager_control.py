"""Run with python3 -B eager_control.py. Requires NumPy and cryptography with HPKE.

Reproduce the public-prefix sensitivity check beside the 32-call FIFO fixture.
The only change to the eager scan is skipping slots publicly known to be vacant.
The original differential checks run on both schedules.
"""
import csv
from pathlib import Path
import sys
from unittest.mock import patch

import numpy as np

HERE = Path(__file__).resolve().parent
for parent in HERE.parents:
    for base in (parent / "evidence", parent):
        source = base / "docs/notes/epoch-mpc"
        if (source / "deferred.py").is_file():
            break
    else:
        continue
    break
else:
    raise FileNotFoundError("Expected docs/notes/epoch-mpc in the repository or archive evidence")
sys.path.insert(0, str(source))
import deferred


class AdmittedBook(deferred.Book):
    def close(self, mpc):
        # Entry times are public. This fixture fills contiguous slots without exits.
        end = 4096 + 128 * (self.history.n + 1)
        assert np.all(self.born[:end] >= 0) and np.all(self.born[end:] < 0)
        born, residual = self.born, self.residual
        self.born, self.residual = born[:end], residual[..., :end]
        try:
            return super().close(mpc)
        finally:
            # The views preserve in-place updates. Future slots are needed at entry.
            self.born, self.residual = born, residual


def main():
    if not __debug__:
        raise RuntimeError("The benchmark requires assertions")
    with (HERE / "measurements.csv").open(newline="") as stream:
        recorded = {(r["case"], r["metric"]): int(r["value"]) for r in csv.DictReader(stream)
                    if r["experiment"] == "allocation" and r["unit"] == "bytes"}
    print("history,padded_bytes,admitted_bytes,deferred_bytes")
    for scenario in ("flat", "mixed", "ramp"):
        args = (8192, 1808, 256, 32, scenario, 73)
        baseline = deferred.measure(*args)
        with patch.object(deferred, "Book", AdmittedBook):
            control = deferred.measure(*args)
        for result in (baseline, control):
            assert result["online_B"] + result["terminal_B"] == recorded[scenario, "deferred_online"]
        assert baseline["eager_online_B"] == recorded[scenario, "eager_online"]
        assert control["eager_online_B"] == recorded[scenario, "eager_admitted"]
        assert control["eager_offline_B"] == recorded[scenario, "admitted_dealer"]
        assert baseline["eager_offline_B"] == recorded[scenario, "eager_dealer"]
        for result in (baseline, control):
            assert result["offline_B"] + result["terminal_offline_B"] == recorded[scenario, "deferred_dealer"]
        print(scenario, baseline["eager_online_B"], control["eager_online_B"],
              control["online_B"] + control["terminal_B"], sep=",")


if __name__ == "__main__":
    main()
