#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lean --version
lake --version
lake build
lake env lean -s65536 Audit.lean
