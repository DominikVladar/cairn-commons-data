#!/usr/bin/env python3
"""
Cycle 1022, (N7+-QR) deciding computation. Registered in
cycle1022/n7qr/PREREG.md (frozen 2026-11-29T02:34Z, SHA-256
1b705b1e9418925b1ec7e15da60bfa57352f074918ffcb06365742cee09aaaee)
BEFORE this script was written. Exact integer/Fraction
arithmetic only. Deterministic; progress checkpoint per block
of 2,000 tested primes to an fsynced JSON; output written
atomically.
"""
import csv, json, os, sys
from fractions import Fraction
from math import gcd

X = 1521937
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                   "n7qr_results.json")
PROG = OUT + ".progress"
CSV_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                        "..", "..", "wild6", "data",
                        "b5_data_reached.csv")

# discrete log base 3 mod 7: 3^0..3^5 = 1,3,2,6,4,5
LOG7 = {1: 0, 3: 1, 2: 2, 6: 3, 4: 4, 5: 5}
QR7 = {1, 2, 4}
NR7 = {3, 5, 6}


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


def distinct_factors(n, spf):
    out = []
    while n > 1:
        p = spf[n]
        out.append(p)
        while n % p == 0:
            n //= p
    return out


def pattern_stats(n, spf):
    """Return (k, R, m, ratio, has_nr_factor) for prime n at p=7."""
    K = (n + 7) // 4
    qs = distinct_factors(K, spf)
    es = [LOG7[q % 7] for q in qs]
    k = len(qs)
    # subset-product counts over (Z/7)x via subset sums mod 6
    c = [0] * 6
    c[0] = 1
    for e in es:
        nc = list(c)
        for s in range(6):
            nc[(s + e) % 6] += c[s]
        c = nc
    R = sum(v * v for v in c)
    m = 6
    for e in es:
        m = gcd(m, e)
    ratio = Fraction(3 * R, m * 4 ** k)
    has_nr = any(e % 2 == 1 for e in es)
    return k, R, m, ratio, has_nr


def blank():
    return {"count": 0, "k_dist": {}, "max_ratio": None,
            "n_ratio_gt_3_4": 0, "n_ratio_ge_1": 0,
            "max_R_over_4km1": None, "exceptional": 0}


def upd(b, k, R, ratio, is_exc):
    b["count"] += 1
    b["k_dist"][k] = b["k_dist"].get(k, 0) + 1
    if b["max_ratio"] is None or ratio > b["max_ratio"]:
        b["max_ratio"] = ratio
    if ratio > Fraction(3, 4):
        b["n_ratio_gt_3_4"] += 1
    if ratio >= 1:
        b["n_ratio_ge_1"] += 1
    v = Fraction(R, 4 ** (k - 1))
    if b["max_R_over_4km1"] is None or v > b["max_R_over_4km1"]:
        b["max_R_over_4km1"] = v
    if is_exc:
        b["exceptional"] += 1


def main():
    spf = sieve_spf(X)
    # exceptional set + cross-check data from the filed B5 CSV
    csv_rows = {}
    with open(CSV_PATH, newline="") as fh:
        for row in csv.DictReader(fh):
            csv_rows[int(row["n"])] = row
    exceptional = {n for n, r in csv_rows.items()
                   if int(r["first_good_p"]) == 0}

    neg = blank()          # (n/7) = -1 half (control)
    neg_per_k = {}         # k -> [count, max R/(m*4^k)]
    pos_nr = blank()       # +1, NR-factor class
    pos_qr = blank()       # +1, all-QR class
    tested = 0
    c3_viol = []
    block = 0
    for n in range(73, X + 1):
        if spf[n] != n or n % 24 != 1:
            continue
        tested += 1
        r7 = n % 7
        assert r7 != 0
        k, R, m, ratio, has_nr = pattern_stats(n, spf)
        is_exc = n in exceptional
        if r7 in NR7:
            upd(neg, k, R, ratio, is_exc)
            e = neg_per_k.setdefault(k, [0, None])
            e[0] += 1
            v = Fraction(R, m * 4 ** k)
            if e[1] is None or v > e[1]:
                e[1] = v
            # (C3) CSV best_ratio must be <= my p=7 ratio, with
            # equality whenever best_ratio_p == 7
            row = csv_rows[n]
            br = Fraction(int(row["best_ratio_num"]),
                          int(row["best_ratio_den"]))
            if br > ratio:
                c3_viol.append((n, "best_ratio>p7ratio"))
            elif int(row["best_ratio_p"]) == 7 and br != ratio:
                c3_viol.append((n, "best_ratio_p=7 but unequal"))
        elif has_nr:
            upd(pos_nr, k, R, ratio, is_exc)
        else:
            upd(pos_qr, k, R, ratio, is_exc)
        block += 1
        if block % 2000 == 0:
            with open(PROG, "w") as fh:
                json.dump({"tested": tested, "last_n": n}, fh)
                fh.flush()
                os.fsync(fh.fileno())

    def ser(b):
        return {"count": b["count"],
                "k_dist": {str(k): v for k, v in
                           sorted(b["k_dist"].items())},
                "max_ratio": str(b["max_ratio"]),
                "n_ratio_gt_3_4": b["n_ratio_gt_3_4"],
                "n_ratio_ge_1": b["n_ratio_ge_1"],
                "max_R_over_4km1": str(b["max_R_over_4km1"]),
                "exceptional": b["exceptional"]}

    out = {
        "X": X,
        "tested": tested,
        "csv_rows": len(csv_rows),
        "csv_exceptional": len(exceptional),
        "neg_half": ser(neg),
        "neg_per_k": {str(k): [v[0], str(v[1])] for k, v in
                      sorted(neg_per_k.items())},
        "pos_NR_factor": ser(pos_nr),
        "pos_all_QR": ser(pos_qr),
        "c3_violations": c3_viol[:20],
        "c3_violation_count": len(c3_viol),
    }
    tmp = OUT + ".tmp"
    with open(tmp, "w") as fh:
        json.dump(out, fh, indent=1)
        fh.flush()
        os.fsync(fh.fileno())
    os.replace(tmp, OUT)
    if os.path.exists(PROG):
        os.remove(PROG)
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
