#!/usr/bin/env python3
# Cycle 1030 corroboration exercise for
# (OGF-PM2-19H3) and (OGF-PM2-19H1)
# (cycle1030/theory/H3_H1_PROOF.md secs.5(g), 6).
#
# Part A (tuple level): the 19H3 identity
# 3R = 4^k + 2 * 4^{z_f}, the cap 3/4, and the
# equality characterisation (equality iff
# m_red = 1 and z_f = k - 1) are exercised on
# ALL ordered tuples over Z/3 of lengths 0..6
# (1,093 tuples), subset-sum counts computed by
# direct enumeration.
#
# Part B (realised level): on the filed Cycle
# 1027 rows at l = 19 (cycle1027/ogfpm2/
# ogfpm2_rows.json; exceptional primes only),
# an independent path -- discrete logs base 2
# mod 19 constructed by repeated multiplication,
# subset sums over Z/18 from the filed residues
# -- recomputes R, m, ratio for every row and
# compares against the filed values; then, on
# the (19, 3) class (filed h in {1, 3},
# cross-checked against all logs in {0, 6, 12}),
# the identity and cap are exercised on every
# realised pattern, with the equality
# characterisation; and on the (19, {1}) class
# (filed h = 1), R = 4^k, m = 18, ratio = 1/2
# are checked on every row.
#
# Exact arithmetic only: integers and
# fractions.Fraction throughout. No float is
# constructed anywhere. All ranges are the
# full filed ranges (asserted, not sampled).
# This script decides nothing about any prime;
# it exercises two pattern-level proofs against
# the filed record.

import json
from fractions import Fraction
from math import gcd
from itertools import product as cart

fails = []


def check(cond, msg):
    if not cond:
        fails.append(msg)


# ---------------- Part A: tuples over Z/3 ----

def subset_counts_mod(f, mod):
    d = [0] * mod
    k = len(f)
    for mask in range(1 << k):
        s = 0
        for i in range(k):
            if (mask >> i) & 1:
                s = (s + f[i]) % mod
        d[s] += 1
    return d


tuple_count = 0
tuple_eq_cases = 0
for k in range(0, 7):
    for f in cart(range(3), repeat=k):
        tuple_count += 1
        d = subset_counts_mod(f, 3)
        R = sum(x * x for x in d)
        z = sum(1 for x in f if x == 0)
        check(3 * R == 4 ** k + 2 * 4 ** z,
              "tuple identity fail f=%s" % (f,))
        g = 3
        for x in f:
            g = gcd(g, x)
        m_red = g
        ratio = Fraction(3 * R, 2 * m_red * 4 ** k)
        check(ratio <= Fraction(3, 4),
              "tuple cap fail f=%s" % (f,))
        is_eq = (ratio == Fraction(3, 4))
        char = (m_red == 1 and z == k - 1)
        check(is_eq == char,
              "tuple equality char fail f=%s" % (f,))
        if is_eq:
            tuple_eq_cases += 1
        if m_red == 3:
            check(all(x == 0 for x in f),
                  "m_red=3 with nonzero entry f=%s" % (f,))
            check(ratio == Fraction(1, 2),
                  "m_red=3 ratio fail f=%s" % (f,))

check(tuple_count == 1093,
      "tuple count %d != 1093" % tuple_count)

# ---------------- Part B: filed rows at 19 ---

rows = json.load(open("cycle1027/ogfpm2/ogfpm2_rows.json"))
rows19 = [r for r in rows if r["l"] == 19]
check(len(rows19) == 3054,
      "rows at l=19: %d != 3054" % len(rows19))

# Discrete log table base 2 mod 19, by repeated
# multiplication; assert 2 is a primitive root.
logtab = {}
v = 1
for e in range(18):
    logtab[v] = e
    v = (v * 2) % 19
check(len(logtab) == 18, "base 2 not primitive mod 19")
check(logtab[1] == 0 and logtab[7] == 6 and logtab[11] == 12,
      "order-3 subgroup log values wrong")

disagreements = 0
class3 = []
class1 = []
class3_at_cap = 0
for r in rows19:
    res = r["residues"]
    k = r["k"]
    check(len(res) == k, "residue count != k at n=%d" % r["n"])
    es = [logtab[x] for x in res]
    c = subset_counts_mod(es, 18)
    R = sum(x * x for x in c)
    g = 18
    for x in es:
        g = gcd(g, x)
    m = g
    ratio = Fraction(18 * R, 2 * m * 4 ** k)
    if not (R == r["R"] and m == r["m"]
            and ratio == Fraction(r["ratio"])):
        disagreements += 1
    in3 = all(x % 6 == 0 for x in es)
    check(in3 == (r["h"] in (1, 3)),
          "class membership mismatch at n=%d" % r["n"])
    if in3:
        f = [x // 6 for x in es]
        zf = sum(1 for x in f if x == 0)
        check(3 * R == 4 ** k + 2 * 4 ** zf,
              "19H3 identity fail at n=%d" % r["n"])
        check(ratio <= Fraction(3, 4),
              "19H3 cap fail at n=%d" % r["n"])
        s1 = (sum(1 for x in f if x != 0) == 1)
        check((ratio == Fraction(3, 4)) == s1,
              "19H3 equality char fail at n=%d" % r["n"])
        if ratio == Fraction(3, 4):
            class3_at_cap += 1
        class3.append(r["n"])
    if r["h"] == 1:
        check(all(x == 1 for x in res),
              "h=1 row with residue != 1 at n=%d" % r["n"])
        check(R == 4 ** k and m == 18
              and ratio == Fraction(1, 2),
              "19H1 fail at n=%d" % r["n"])
        class1.append(r["n"])

check(disagreements == 0,
      "filed-value disagreements: %d" % disagreements)
check(len(class3) == 199,
      "(19,3) class size %d != 199" % len(class3))
check(class3_at_cap == 90,
      "(19,3) at cap %d != 90" % class3_at_cap)
check(len(class1) == 34,
      "(19,{1}) class size %d != 34" % len(class1))

summary = {
    "tuples_exercised": tuple_count,
    "tuple_equality_cases": tuple_eq_cases,
    "rows_at_19": len(rows19),
    "filed_value_disagreements": disagreements,
    "class_19_3_size": len(class3),
    "class_19_3_at_ratio_3_4": class3_at_cap,
    "class_19_3_below_cap": len(class3) - class3_at_cap,
    "class_19_1_size": len(class1),
    "failures": fails,
}
with open("cycle1030/h3check/h3_results.json", "w") as fh:
    json.dump(summary, fh, indent=1)
print(json.dumps(summary, indent=1))
print("TOTAL FAILURES:", len(fails))
