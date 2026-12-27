# (N7+-QR) — proof step: Cycle 37's argument under the weakened
# NR-factor hypothesis, written in full

status: see sec.6 (status is assigned there, after the Rule 2
scan of sec.5; the body below is the proof itself)
provenance: cycle 1022 coordinator, (N7+-QR) line; the argument
is Cycle 37's PROOF_ATTEMPT.md re-run with its ingredient (I2)
replaced by the NR-factor hypothesis, per cycle1021/theory/
N7PLUS_SCOPING.md sec.4
recompute: n/a (proof; its finite content — the Z/6 subgroup
list, the a-table, the two case bounds — is checkable by hand
and is additionally exercised by the deciding computation
registered in cycle1022/n7qr/PREREG.md)

## 0. Statement

(N7+-QR), clause 1. Let n be a prime, n = 1 (mod 24), with
(n/7) = +1. Let K_7 = (n+7)/4 and let q_1, ..., q_k be the
DISTINCT prime factors of K_7. If at least one q_i is a
non-residue mod 7, then the p = 7 pattern ratio satisfies

    PhiS/(2m) <= 3/4,

where the pattern quantities are the framework's (lens1/
CYCLE2_LEMMA.md secs.0, 3): R = sum_g c_g^2 over subset-product
counts of the residues q_i mod 7 in (Z/7)x, PhiS = 6R/4^k,
m = [G : H], H = <q_i mod 7> <= (Z/7)x, G = (Z/7)x.

(N7+-QR), clause 2 (mechanism form). If instead every q_i is
a residue mod 7 (the all-QR class, possible only when
(n/7) = +1), then the t = 3 killing step of the proof below
is unavailable, and the bound R <= 4^{k-1} is false in
general for all-even log multisets (sec.4).

Scope fence, restated: this is a PATTERN-LEVEL statement.
For (n/7) = +1 primes, shift 7 is not an admissible NR shift
(scoping F1), so clause 1 certifies nothing about n itself;
it is exact cartography of where the Cycle 37 cap mechanism
does and does not reach. (N7-T) is neither used nor extended.

## 1. Standing ingredients, re-derived for the +1 setting

(J1) 2 | K_7. n = 1 (mod 24) => n = 1 (mod 8) => 8 | n+7 =>
     2 | K_7. So the prime 2 is one of the q_i; its residue
     mod 7 is 2. (Cycle 4 FINDINGS step (a); uses only
     n = 1 (mod 24).)
(J2) 7 does not divide K_7. If 7 | K_7 then 7 | 4K_7 = n+7,
     so 7 | n; n prime gives n = 7, contradicting
     n = 1 (mod 24). Hence no q_i has residue 0 mod 7; all
     residues lie in (Z/7)x. (This replaces Cycle 37's (I3),
     whose proof cited (n/7) = -1; the present proof does
     not.)
(J3) HYPOTHESIS (NR-factor): some distinct prime factor q_j
     has (q_j/7) = -1. Since (2/7) = +1, q_j != 2, so j != a
     (the index of the prime 2 in (J1)), and k >= 2.

Notation: g = 3 is a primitive root mod 7 (3^0..3^5 =
1,3,2,6,4,5). Write r_i = q_i mod 7 = g^{e_i}, e_i in Z/6:
residues (1,3,2,6,4,5) <-> e = (0,1,2,3,4,5). QR iff e even;
NR iff e odd; -1 = 6 = g^3, so log(-1) = 3; residue 2 iff
e = 2. By (J1) some index a has e_a = 2; by (J3) some index
j != a has e_j odd.

## 2. Lemma 1 — -1 in H, and m = 1

Claim. -1 in H, and in fact H = G, m = 1.

Proof. H corresponds to H_log = <e_1, ..., e_k> <= (Z/6, +),
and -1 in H iff 3 in H_log. The subgroups of Z/6 are exactly
{0}, {0,3}, {0,2,4}, Z/6 (a subgroup is d*Z/6 for d | 6).
{Z/6}'s subgroups {0} and {0,2,4} contain only even elements,
so neither contains the odd e_j; hence H_log in {{0,3}, Z/6};
both contain 3, so 3 in H_log and -1 = g^3 in H. With (J1)
also present, H_log contains e_a = 2, which {0,3} does not;
so H_log = Z/6, H = G, m = [G:H] = 1. (Equivalently
m = gcd(e_1, ..., e_k, 6) divides gcd(2, odd, 6) = 1.) QED

Remark. This is Cycle 37's Lemma 1 and its strengthening
verbatim in structure; the only input is the odd log from
(J3). No use of (n/7) anywhere.

## 3. Lemmas 2 and 3 — the two identities (hypothesis-free)

Lemma 2 (signed-sum formula, any k).
R = sum over eps in {-1,0,1}^k with eps.e = 0 (mod 6) of
2^{z(eps)}, z(eps) = #{i : eps_i = 0}.
Proof. R = sum_g c_g^2 counts pairs (S,T) of subsets of
{1..k} with prod_S r_i = prod_T r_i. Map (S,T) to eps,
eps_i = 1_S(i) - 1_T(i); the product ratio is g^{eps.e}, so
the pair is counted iff eps.e = 0 (mod 6). The fibre over a
fixed eps has exactly 2^{z(eps)} elements: at eps_i = +-1
membership is forced; at eps_i = 0 there are two choices
(in both, or in neither). QED (Cycle 4's argument; nothing
in it uses k = 3 or any Legendre condition.)

Lemma 3 (roots-of-unity filter). With A_t := prod_i a(t*e_i)
and a(u) = 2 + zeta^u + zeta^{-u}, zeta = e^{2 pi i /6}:
6R = sum_{t=0}^5 A_t, and a = (4,3,1,0,1,3) on u = 0..5, so
every A_t is a non-negative integer.
Proof. The indicator of eps.e = 0 (mod 6) is
(1/6) sum_t zeta^{t(eps.e)}; insert into Lemma 2, interchange
the finite sums, and the inner sum over eps factorises over
coordinates with s(u) := sum_{eps in {-1,0,1}} 2^{[eps=0]}
zeta^{eps u} = 2 + zeta^u + zeta^{-u} = a(u). The values:
zeta^u + zeta^{-u} = 2cos(2 pi u/6) is 2, 1, -1, -2 for
u = 0, +-1, +-2, 3, giving a = (4,3,1,0,1,3) >= 0. QED

## 4. Theorem — the bound, and where it dies without (J3)

Theorem (clause 1). Under (J1)-(J3), R <= 4^{k-1}, hence
PhiS/(2m) = 3R/(m * 4^k) <= 3/4 (using m = 1, Lemma 1).

Proof. Pair the filter terms: a(-u) = a(u), so A_5 = A_1 and
A_4 = A_2. The t = 3 term vanishes: t*e_j = 3 e_j = 3
(mod 6) for the NR index j (e_j odd), and a(3) = 0, so
A_3 = 0 — this is the unique place the odd log enters the
bound. Lemma 3 gives

    6R = 4^k + 2A_1 + 2A_2        (A_0 = 4^k).

Bound A_1 + A_2 using the distinguished indices a (e_a = 2)
and j (e_j odd); every other factor satisfies a(.) <= 4.
- t = 1: factor at a is a(2) = 1; factor at j is a(e_j) = 3
  if e_j in {1,5}, and 0 if e_j = 3.
- t = 2: factor at a is a(4) = 1; factor at j is a(2 e_j) =
  1 if e_j in {1,5} (2e_j = +-2 mod 6), and a(0) = 4 if
  e_j = 3 (2e_j = 0 mod 6).
Case e_j = 3: A_1 = 0 and A_2 <= 1 * 4 * 4^{k-2} = 4^{k-1}.
Case e_j in {1,5}: A_1 <= 1 * 3 * 4^{k-2} = 3 * 4^{k-2} and
A_2 <= 1 * 1 * 4^{k-2} = 4^{k-2}.
In both cases A_1 + A_2 <= 4^{k-1} (the second case needs
k >= 2, supplied by (J3)). Therefore
6R <= 4^k + 2 * 4^{k-1} = (3/2) 4^k, i.e. R <= 4^{k-1}. QED

Clause 2 (mechanism). Drop (J3): suppose every e_i is even.
Then for t = 3, t*e_i = 3 e_i = 0 (mod 6) for every i, so
A_3 = 4^k, not 0: the killing step above is exactly the step
that fails. And the conclusion itself is false in general
for all-even log multisets: the multiset e = (2,2) (residues
(2,2) mod 7) has subset products 1, 2, 2, 4, so
c_1 = 1, c_2 = 2, c_4 = 1 and R = 1 + 4 + 1 = 6 > 4 =
4^{k-1}. (Whether realised primes attain such failures, and
what the ratio — as opposed to R — does in the all-QR class,
is measured, not proved, by the deciding computation of
cycle1022/n7qr/PREREG.md; note for orientation that in the
all-QR class m = gcd(e_1, ..., e_k, 6) >= 2 always, so the
ratio 3R/(m 4^k) is a genuinely separate question from the
R-bound.) Finally, the all-QR class is possible only when
(n/7) = +1: (K_7/7) = (n/7) (since n = 4K_7 - 7 = 4K_7
(mod 7) and (4/7) = +1), and (K_7/7) = prod_i (q_i/7)^{a_i}
(a_i the exponent of q_i in K_7); if every (q_i/7) = +1
then (n/7) = +1. So the split of sec.0 is exactly the split
of the +1 half by the NR-factor condition. QED

## 5. Rule 2 hidden-assumption scan of this proof

(a) Distinctness: the pattern is over DISTINCT prime factors
    of K_7 — this is the framework's definition (CYCLE2
    LEMMA sec.0, and Cycle 37's fidelity line), and both the
    proof and the registered computation use distinct
    factors. No step silently uses exponents a_i except the
    final paragraph of sec.4, where (K_7/7) =
    prod (q_i/7)^{a_i} is used only to show the all-QR class
    forces (n/7) = +1 — correct with exponents present.
(b) The identity PhiS = (p-1) R / 4^k at p = 7, i.e.
    PhiS = 6R/4^k, and ratio = PhiS/(2m): CYCLE2_LEMMA
    secs.0, 3, as re-read by Cycle 37's checker.
(c) m = gcd(e_1, ..., e_k, 6): m = [G:H] with H_log the
    subgroup generated by the e_i; the subgroup generated by
    elements of Z/6 is (gcd of the elements and 6) * Z/6, of
    index gcd(e_1, ..., e_k, 6). Used in Lemma 1 only as a
    cross-check; the proof's route is the subgroup list.
(d) k >= 2 is used exactly once (the e_j in {1,5} case,
    where 4^{k-2} must be a non-negative power); supplied by
    (J3) + (J1). At k = 2 the bounds read A_1 <= 3, A_2 <= 1,
    A_1 + A_2 <= 4 = 4^{k-1}: consistent.
(e) No admissibility, budget-lemma, or (146) step is taken:
    the corollary form of Cycle 37 (via its ingredient (I4))
    is deliberately NOT asserted here, because shift 7 is
    inadmissible for +1 primes. The conclusion is the ratio
    bound and nothing downstream of it.
(f) The primitive root: 3 is primitive mod 7 (its powers are
    1,3,2,6,4,5 — all of (Z/7)x); the log table and the
    parity correspondence (QR iff e even) depend only on
    primitivity.

## 6. Status

Clause 1: the proof above is complete as written — every
step is either re-derived in sec.1 or carried from Cycle
37's Rule-1-signed proof with the hypothesis check of
secs.1-2 (the only ingredient of the original that touched
(n/7) was (I2), replaced by (J3), and (I3), replaced by
(J2)). Status: PROVEN at its filed category (pattern-level
ratio bound), pending the coordinator's Rule 1 fidelity
sign-off in cycle1022/FINDINGS.md, which is given there by
the coordinator as checker with the standing same-author
limitation (the coordinator authored this weakening).
Clause 2: PROVEN as a mechanism statement (the t = 3 term
is 4^k, not 0, in the all-QR class, and the R-bound has the
explicit all-even counterexample e = (2,2), R = 6 > 4).
No claim about realised primes, ratios >= 1, or
exceptionality is made by this file; those belong to the
registered computation.

fidelity: signed in cycle1022/FINDINGS.md by the cycle 1022
coordinator (checker), definitions at lens1/CYCLE2_LEMMA.md
secs.0, 3; cycle37/n7/PROOF_ATTEMPT.md (the signed original);
cycle1021/theory/N7PLUS_SCOPING.md sec.4 (the filed
statement)
