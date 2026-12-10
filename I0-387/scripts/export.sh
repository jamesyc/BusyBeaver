#!/usr/bin/env bash
set -euo pipefail
exec bash "$(dirname "$0")/../../Turing/export.sh" I0-387 "$@"
