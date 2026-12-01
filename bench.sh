#!/bin/bash
for f in B/one_1_1 B/one_1_4216 B/one_44_1 B/one_44_4216 B/one_22_2249 B/m1_all; do
  echo "== $f"; /usr/bin/time -f "%e s, %M KB" timeout 900 lean $f.lean 2>&1 | tail -5
done
