#!/usr/bin/env python3
"""
Cycle 1023, target 2(a): all-QR ratio-cap characterisation
measurement. Registered in cycle1023/allqr/PREREG.md
(frozen 2026-11-29T04:29Z, SHA-256
2532cf07434a965d63dc73c239ad72c3550296f803e8aaa589990012b21c19e6)
BEFORE this script was written. Extends the filed Cycle 1022
engine (cycle1022/n7qr/n7qr.py): identical sieve,
distinct-factor extraction, subset-sum R, m, ratio; adds the
per-prime z = #{i : e_i = 0} and the all-QR joint
tabulations of PREREG sec.3. Exact integer/Fraction
arithmetic only. Deterministic; progress checkpoint per
2,000 tested primes to an fsynced JSON; output written
atomically.
"""
import csv, json, os
from fractions import Fraction
from math import gcd

X = 1521937
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                   "allqr_results.json")
PROG = OUT + ".progress"
CSV_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                        "..", "..", "wild6", "data",
                        "b5_data_reached.csv")

# discrete log base 3 mod 7: 3^0..3^5 = 1,3,2,6,4,5
LOG7 = {1: 0, 3: 1, 2: 2, 6: 3, 4: 4, 5: 5}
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
    """Return (k, R, m, ratio, has_nr_factor, z) for prime n
    at p=7. Identical to Cycle 1022's pattern_stats, plus z."""
    K = (n + 7) // 4
    qs = distinct_factors(K, spf)
    es = [LOG7[q % 7] for q in qs]
    k = len(qs)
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
    z = sum(1 for e in es if e == 0)
    return k, R, m, ratio, has_nr, z


def main():
    spf = sieve_spf(X)
    csv_rows = {}
    with open(CSV_PATH, newline="") as fh:
        for row in csv.DictReader(fh):
            csv_rows[int(row["n"])] = row
    exceptional = {n for n, r in csv_rows.items()
                   if int(r["first_good_p"]) == 0}

    tested = 0
    neg_count = 0
    nr_count = 0
    # all-QR accumulators
    qr_count = 0
    qr_kdist = {}
    qr_max_ratio = None
    qr_n_gt = 0
    qr_n_ge1 = 0
    qr_max_Rnorm = None
    qr_exc = 0
    m_dist = {}            # M1: m -> count
    rnorm_dist = {}        # M2: str(R/4^{k-1}) -> count
    z_dist = {}            # M3: z -> count
    kz_dist = {}           # M3: "k,z" -> count
    kmz_dist = {}          # M5: "k,m,z" -> count
    ratio_dist = {}        # M6: str(ratio) -> count
    cap_by_kmz = {}        # M6: "k,m,z" -> count at ratio 3/4
    ident_viol = 0         # M4: 3R != 4^k + 2*4^z count
    ident_first = []       # first violations (n, k, R, z)
    block = 0
    for n in range(73, X + 1):
        if spf[n] != n or n % 24 != 1:
            continue
        tested += 1
        r7 = n % 7
        assert r7 != 0
        k, R, m, ratio, has_nr, z = pattern_stats(n, spf)
        if r7 in NR7:
            neg_count += 1
        elif has_nr:
            nr_count += 1
        else:
            qr_count += 1
            qr_kdist[k] = qr_kdist.get(k, 0) + 1
            if qr_max_ratio is None or ratio > qr_max_ratio:
                qr_max_ratio = ratio
            if ratio > Fraction(3, 4):
                qr_n_gt += 1
            if ratio >= 1:
                qr_n_ge1 += 1
            rnorm = Fraction(R, 4 ** (k - 1))
            if qr_max_Rnorm is None or rnorm > qr_max_Rnorm:
                qr_max_Rnorm = rnorm
            if n in exceptional:
                qr_exc += 1
            m_dist[m] = m_dist.get(m, 0) + 1
            rnorm_dist[str(rnorm)] = rnorm_dist.get(str(rnorm), 0) + 1
            z_dist[z] = z_dist.get(z, 0) + 1
            kz = f"{k},{z}"
            kz_dist[kz] = kz_dist.get(kz, 0) + 1
            kmz = f"{k},{m},{z}"
            kmz_dist[kmz] = kmz_dist.get(kmz, 0) + 1
            ratio_dist[str(ratio)] = ratio_dist.get(str(ratio), 0) + 1
            if ratio == Fraction(3, 4):
                cap_by_kmz[kmz] = cap_by_kmz.get(kmz, 0) + 1
            if 3 * R != 4 ** k + 2 * 4 ** z:
                ident_viol += 1
                if len(ident_first) < 20:
                    ident_first.append([n, k, R, z])
        block += 1
        if block % 2000 == 0:
            with open(PROG, "w") as fh:
                json.dump({"tested": tested, "last_n": n}, fh)
                fh.flush()
                os.fsync(fh.fileno())

    # M7: implied-ratio check against M5/M6 (only if M4 clean);
    # and E3/E4 scored tabulations.
    m7_mismatch = None
    if ident_viol == 0:
        m7_mismatch = 0
        implied = {}
        for kmz, cnt in kmz_dist.items():
            k, m, z = (int(v) for v in kmz.split(","))
            r = Fraction(4 ** k + 2 * 4 ** z, m * 4 ** k)
            implied[str(r)] = implied.get(str(r), 0) + cnt
        if implied != ratio_dist:
            m7_mismatch = 1
    # E3: primes with (m,z) = (2,k-1) vs primes at ratio 3/4
    n_m2_zkm1 = sum(cnt for kmz, cnt in kmz_dist.items()
                    if int(kmz.split(",")[1]) == 2
                    and int(kmz.split(",")[2])
                    == int(kmz.split(",")[0]) - 1)
    n_cap = ratio_dist.get("3/4", 0)
    # largest ratio strictly below 3/4
    below = [Fraction(s) for s in ratio_dist
             if Fraction(s) < Fraction(3, 4)]
    max_below = str(max(below)) if below else None

    out = {
        "X": X,
        "tested": tested,
        "controls": {
            "neg_count": neg_count,
            "nr_factor_count": nr_count,
            "allqr_count": qr_count,
            "allqr_k_dist": {str(k): v for k, v in
                             sorted(qr_kdist.items())},
            "allqr_max_ratio": str(qr_max_ratio),
            "allqr_n_ratio_gt_3_4": qr_n_gt,
            "allqr_n_ratio_ge_1": qr_n_ge1,
            "allqr_max_R_over_4km1": str(qr_max_Rnorm),
            "allqr_exceptional": qr_exc,
        },
        "M1_m_dist": {str(m): v for m, v in sorted(m_dist.items())},
        "M2_Rnorm_dist": rnorm_dist,
        "M3_z_dist": {str(z): v for z, v in sorted(z_dist.items())},
        "M3_kz_dist": kz_dist,
        "M4_identity_violations": ident_viol,
        "M4_first_violations": ident_first,
        "M5_kmz_dist": kmz_dist,
        "M6_ratio_dist": ratio_dist,
        "M6_cap_count": n_cap,
        "M6_cap_by_kmz": cap_by_kmz,
        "M6_max_ratio_below_3_4": max_below,
        "M7_implied_ratio_mismatch": m7_mismatch,
        "E3_n_m2_z_eq_kminus1": n_m2_zkm1,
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
