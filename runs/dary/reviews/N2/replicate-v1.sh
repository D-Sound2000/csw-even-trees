#!/bin/sh
set -eu
d=runs/dary/reviews/N2
for sample in "$d"/replicate-v1/*.in
do
    stem=${sample%.in}
    if test -f "$stem.v1.exit"; then continue; fi
    printf '%s\n' "$stem"
done | xargs -n1 -P3 sh -c '
 stem=$1
 python3 execute.py runs/dary/reviews/N2/tower-check-v1.py --run-dir runs/dary --seconds 15 --steps 2000000 < "$stem.in" > "$stem.v1.out" 2> "$stem.v1.err"
 echo $? > "$stem.v1.exit"
' sh
