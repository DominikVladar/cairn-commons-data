#!/usr/bin/env python3
"""
Cycle 1026, (OGF-PM1) deciding census. Registered in
cycle1026/ogf/PREREG.md (frozen 2026-11-29T04:47Z, SHA-256
32e71b0bb97fef03b0c7e19297fc2f3f3e14039ddcaff2c88a453228fb1557a1)
BEFORE this script was written. Exact integer/Fraction
arithmetic only. Deterministic; progress checkpoint per
block of 2,000 tested primes to an fsynced JSON; output
written atomically.
"""
import csv, json, os, sys
from fractions import Fraction
from math import gcd

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                   "ogf_results.json")
PROG = OUT + ".progress"
CSV_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                        "..", "..", "wild6", "data",
                        "b5_data_reached.csv")
LS_MAIN = [11, 19, 23, 31]
L_CONTROL = 7
SIEVE_MAX = 400000


def sieve_spf(limit):
    spf = list(range(limit + 1))
    for i in range(2, int(limit ** 0.5) + 1):
        if spf[i] == i:
            step = i
            start = i * i
            for j in range(start, limit + 1, step):
                if spf[j] == j:
                    spf[j] = i
    return spf


def factorize(K, spf):
    """Return (distinct primes list, exponents list)."""
    qs, exps = [], []
    while K > 1:
        p = spf[K]
        c = 0
        while K % p == 0:
            K //= p
            c += 1
        qs.append(p)
        exps.append(c)
    return qs, exps


def primitive_root(l):
    """Smallest primitive root mod l, by order testing."""
    phi = l - 1
    # factorize phi by trial division (phi <= 30 here)
    facs = []
    t = phi
    d = 2
    while d * d <= t:
        if t % d == 0:
            facs.append(d)
            while t % d == 0:
                t //= d
        d += 1
    if t > 1:
        facs.append(t)
    for g in range(2, l):
        ok = True
        for p in facs:
            if pow(g, phi // p, l) == 1:
                ok = False
                break
        if ok:
            return g
    raise AssertionError("no primitive root")


def log_table(l, g):
    tab = {}
    v = 1
    for e in range(l - 1):
        tab[v] = e
        v = (v * g) % l
    return tab


def legendre(a, l):
    v = pow(a % l, (l - 1) // 2, l)
    if v == 1:
        return 1
    if v == l - 1:
        return -1
    return 0


def subset_counts_sums(logs, mod):
    c = [0] * mod
    c[0] = 1
    for e in logs:
        nc = list(c)
        for s in range(mod):
            if c[s]:
                nc[(s + e) % mod] += c[s]
        c = nc
    return c


def subset_counts_products(residues, l):
    c = {1: 1}
    for r in residues:
        nc = dict(c)
        for gval, cnt in c.items():
            key = (gval * r) % l
            nc[key] = nc.get(key, 0) + cnt
        c = nc
    return c


def subgroup_order(residues, l):
    H = {1}
    frontier = {1}
    for r in residues:
        new = set()
        for h in list(H):
            v = (h * r) % l
            if v not in H:
                new.add(v)
        # closure under r and under previous generators is
        # completed by iterating multiplication by all
        # residues until stable (group is tiny, l <= 31)
        changed = True
        H |= new
        while changed:
            changed = False
            for h in list(H):
                for rr in residues:
                    v = (h * rr) % l
                    if v not in H:
                        H.add(v)
                        changed = True
    return len(H)


def synthetic_control():
    """(C3): the proof's sec.3 parity count on abstract
    sign patterns, prime-free, exact integers."""
    bad = []
    for l in LS_MAIN:
        half = (l - 1) // 2
        for k in range(1, 9):
            for j in range(1, k + 1):
                # ALL sign patterns with this (k, j), as
                # registered in the PREREG (C3).
                patterns = []
                from itertools import combinations
                for J in combinations(range(k), j):
                    logs = [half if i in J else 0
                            for i in range(k)]
                    patterns.append(logs)
                for logs in patterns:
                    c = subset_counts_sums(logs, l - 1)
                    R = sum(v * v for v in c)
                    m = l - 1
                    for e in logs:
                        m = gcd(m, e)
                    ok = (c[0] == 2 ** (k - 1)
                          and c[half] == 2 ** (k - 1)
                          and sum(c) == 2 ** k
                          and all(c[g] == 0 for g in range(l - 1)
                                  if g not in (0, half))
                          and R * 2 == 4 ** k
                          and m == half)
                    if not ok:
                        bad.append((l, k, j, logs))
    return bad


def main():
    bad_c3 = synthetic_control()
    spf = sieve_spf(SIEVE_MAX)
    primes = []
    exceptional = set()
    with open(CSV_PATH, newline="") as fh:
        for row in csv.DictReader(fh):
            n = int(row["n"])
            primes.append(n)
            if int(row["first_good_p"]) == 0:
                exceptional.add(n)
    primes.sort()

    all_ls = LS_MAIN + [L_CONTROL]
    prim = {l: primitive_root(l) for l in all_ls}
    logtab = {l: log_table(l, prim[l]) for l in all_ls}

    per_l = {}
    for l in all_ls:
        per_l[l] = {"leg_neg": 0, "members": [],
                    "member_ratios": set(),
                    "overlap_exceptional": [],
                    "path_disagreements": 0,
                    "recon_failures": 0}
    alarm_l_divides_K = []
    tested = 0
    for n in primes:
        tested += 1
        for l in all_ls:
            K = (n + l) // 4
            qs, exps = factorize(K, spf)
            rec = 1
            for q, a in zip(qs, exps):
                rec *= q ** a
            if rec != K:
                per_l[l]["recon_failures"] += 1
            if K % l == 0:
                alarm_l_divides_K.append((n, l))
            leg = legendre(n, l)
            residues = [q % l for q in qs]
            logs = [logtab[l][r] for r in residues]
            k = len(qs)
            cA = subset_counts_sums(logs, l - 1)
            R_A = sum(v * v for v in cA)
            m_A = l - 1
            for e in logs:
                m_A = gcd(m_A, e)
            cB = subset_counts_products(residues, l)
            R_B = sum(v * v for v in cB.values())
            m_B = (l - 1) // subgroup_order(residues, l)
            if R_A != R_B or m_A != m_B:
                per_l[l]["path_disagreements"] += 1
            if leg == -1:
                per_l[l]["leg_neg"] += 1
                if all(r in (1, l - 1) for r in residues):
                    ratio = Fraction((l - 1) * R_A,
                                     2 * m_A * 4 ** k)
                    j = sum(1 for r in residues if r == l - 1)
                    per_l[l]["members"].append(
                        {"n": n, "k": k, "j": j,
                         "ratio": str(ratio)})
                    per_l[l]["member_ratios"].add(str(ratio))
                    if n in exceptional:
                        per_l[l]["overlap_exceptional"].append(n)
        if tested % 2000 == 0:
            with open(PROG, "w") as fh:
                json.dump({"tested": tested, "last_n": n}, fh)
                fh.flush()
                os.fsync(fh.fileno())

    out = {
        "population": len(primes),
        "exceptional": len(exceptional),
        "c3_synthetic_failures": [list(x) for x in bad_c3],
        "alarm_l_divides_K": alarm_l_divides_K,
        "primitive_roots": {str(l): prim[l] for l in all_ls},
        "per_l": {},
    }
    for l in all_ls:
        d = per_l[l]
        out["per_l"][str(l)] = {
            "leg_neg_count": d["leg_neg"],
            "member_count": len(d["members"]),
            "members": d["members"],
            "member_ratios": sorted(d["member_ratios"]),
            "overlap_exceptional": d["overlap_exceptional"],
            "path_disagreements": d["path_disagreements"],
            "recon_failures": d["recon_failures"],
        }
    tmp = OUT + ".tmp"
    with open(tmp, "w") as fh:
        json.dump(out, fh, indent=1)
        fh.flush()
        os.fsync(fh.fileno())
    os.replace(tmp, OUT)
    if os.path.exists(PROG):
        os.remove(PROG)
    print(json.dumps({l: {"leg_neg": out["per_l"][l]["leg_neg_count"],
                          "members": out["per_l"][l]["member_count"],
                          "ratios": out["per_l"][l]["member_ratios"],
                          "overlap": out["per_l"][l]["overlap_exceptional"],
                          "path_dis": out["per_l"][l]["path_disagreements"],
                          "recon_fail": out["per_l"][l]["recon_failures"]}
                      for l in out["per_l"]}, indent=1))
    print("population", out["population"], "exceptional",
          out["exceptional"], "C3 failures",
          len(out["c3_synthetic_failures"]), "l|K alarms",
          len(out["alarm_l_divides_K"]))


if __name__ == "__main__":
    main()
