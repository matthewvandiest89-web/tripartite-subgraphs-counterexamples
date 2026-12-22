#!/bin/bash
# All exact checks, side by side (seconds). Needs gcc and Python 3 with the packages in requirements.txt.
cd "$(dirname "$0")/checks" || exit 1
T=$(mktemp -d); fail=0; declare -A P
gcc -O3 -o "$T/enumerate" enumerate.c || exit 1
"$T/enumerate" > "$T/enumerate.log" 2>&1 & P[enumerate]=$!
for f in subset_dp clebsch_local_max spectral135 higman_sims audit_small; do python3 $f.py > "$T/$f.log" 2>&1 & P[$f]=$!; done
python3 dual172.py ../certificate/dual.json > "$T/dual172.log" 2>&1 & P[dual172]=$!
python3 witness182.py ../certificate/witnesses > "$T/witness182.log" 2>&1 & P[witness182]=$!
python3 audit_hs.py .. > "$T/audit_hs.log" 2>&1 & P[audit_hs]=$!
(cd ../certificate && python3 verify.py) > "$T/verify.log" 2>&1 & P[verify]=$!
for f in "${!P[@]}"; do
  if wait ${P[$f]}; then r=ok; else r=FAILED; fail=1; tail -3 "$T/$f.log"; fi
  cmp -s "$T/$f.log" $f.log && r="$r, output identical to the stored log"; echo "$f: $r"
done
exit $fail
