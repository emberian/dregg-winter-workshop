"""Repeat the two-close scale runs. One logical venue in one Linux process.

Examples: python3 -B scale.py 100000 1000000
Allow about 20 GiB available memory for the largest run and minutes of CPU.
The peak RSS has a per-process high water mark, so isolate each size.
"""
import argparse
import json
import resource
import subprocess
import sys
from time import perf_counter

from check_positions import check, synthetic


def run(n):
    start = perf_counter()
    result = check(256, synthetic(n, 256))
    result["wall_s"] = round(perf_counter() - start, 3)
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    result["peak_rss_kib"] = rss // 1024 if sys.platform == "darwin" else rss
    print(json.dumps(result), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sizes", type=int, nargs="+")
    sizes = parser.parse_args().sizes
    if not __debug__:
        parser.error("assertions required for oracle checks")
    for n in sizes:
        if n < 1 or n > 1_000_000:
            parser.error("sizes must be between one and one million tickets")
        if len(sizes) == 1:
            run(n)
        else:
            subprocess.run([sys.executable, "-B", __file__, str(n)], check=True)
