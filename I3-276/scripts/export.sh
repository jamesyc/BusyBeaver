#!/usr/bin/env bash
set -euo pipefail
exec bash "$(dirname "$0")/../../Turing/export.sh" I3-276 "$@"
