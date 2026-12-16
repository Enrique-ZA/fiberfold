#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
PY="${PYTHON:-python3}"
$PY scripts/make_figures.py
$PY scripts/prepare_manuscript.py
$PY scripts/build_rxiv.py
