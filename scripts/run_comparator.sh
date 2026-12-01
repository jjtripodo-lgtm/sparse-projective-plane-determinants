#!/usr/bin/env bash
# Run the toolchain's own `lake comparator` on comparator.json, registering the
# two independent kernels bundled with the toolchain. Requires bubblewrap
# (bwrap), elan/lake, python3 and network access for the Mathlib cache.
# A pass here is a local check. It is not a Palomar registration.
set -euo pipefail
cd "$(dirname "$0")/.."
prefix=$(lean --print-prefix)
config=$(mktemp)
trap 'rm -f "$config"' EXIT
python3 - "$config" "$prefix" <<'PY'
import json, sys
config = json.load(open('comparator.json'))
config['external_kernels'] = {'nanoda': [sys.argv[2] + '/bin/nanoda_bin'],
                              'con-ron': [sys.argv[2] + '/bin/con-ron']}
json.dump(config, open(sys.argv[1], 'w'), indent=2)
PY
lake exe cache get
lake comparator --config "$config"
