"""Workshop fixture import for the operator's conditional-release implementation."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "dreggference/web/ops"))
import conditional_release as implementation
from conditional_release import *  # Reuse production authority, custody and request rules.
