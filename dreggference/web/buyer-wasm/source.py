"""Checked source selection for the browser buyer's build scripts."""
from pathlib import Path
import sys

node, out = map(Path, sys.argv[1:])


def source(name):
    # include! sees ordinary module items rather than a new file.
    return (node / f"{name}.rs").read_text().replace("//!", "//")


def emit(name, data):
    (out / f"{name}.rs").write_text(data)


def index(text, anchor):
    if text.count(anchor) != 1:
        raise ValueError(f"expected one native source anchor {anchor!r}")
    return text.index(anchor)


def until(text, end):
    return text[:index(text, end)]


def section(text, start, end):
    lo, hi = index(text, start), index(text, end)
    if lo >= hi:
        raise ValueError(f"moved native source boundary {end!r}")
    return text[lo:hi]


def item(text, start):
    """A top-level braced Rust item, ending with an unindented brace."""
    lo = index(text, start)
    return text[lo:text.index("\n}\n", lo) + 3]


def edit(text, old, new=""):
    index(text, old)
    return text.replace(old, new)


def splice(text, start, end, replacement=""):
    return edit(text, section(text, start, end), replacement)
