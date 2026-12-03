#!/usr/bin/env python3
"""Research-only source proofs, using the pinned Core verification implementation."""
import runpy
from pathlib import Path
runpy.run_path(str(Path(__file__).with_name('run-literature-proof-tests.py')), run_name='__main__')
