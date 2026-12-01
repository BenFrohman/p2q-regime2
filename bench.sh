#!/bin/bash
for f in B/int_5 B/nat_5 B/int_50 B/nat_50 B/nat_300 B/int_300; do
  echo "== $f"; /usr/bin/time -f "%e s, %M KB" timeout 600 lean $f.lean 2>&1 | tail -3
done
