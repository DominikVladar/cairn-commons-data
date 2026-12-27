# The all-QR identity and cap at shift 7 — proof of the
# candidate lemma scoped in Cycle 1023 (target 13)

status: see sec.5 (status is assigned there, after the
Rule 2 scan of sec.4; the body below is the proof itself)
provenance: cycle 1024 coordinator; the candidate lemma is
cycle1023/theory/ALLQR_CAP_SCOPING.md sec.2; the filter
device is Lemma 3 of cycle1022/theory/N7QR_PROOF.md (itself
Cycle 37's), run here one modulus down; definitions at
lens1/CYCLE2_LEMMA.md secs.0, 3
recompute: n/a (proof; its finite content — the Z/3 a-table
and the halving identification — is hand-checkable, is
exercised exhaustively on all all-even tuples of length
<= 6 in sec.4(g), and is corroborated on realised primes
by Cycle 1023's registered measurement, cited in sec.5,
not re-run)

## 0. Statement

LEMMA (all-QR identity and cap). Let e = (e_1, ..., e_k),
k >= 1, be a multiset of EVEN elements of Z/6 — the log
shape (discrete log base 3, a primitive root mod 7) of a
pattern at shift 7 all of whose residues are quadratic
residues mod 7. Let c_g = #{S subseteq {1..k} :
sum_{i in S} e_i = g (mod 6)} be the subset-sum counts
(these are the framework's subset-product counts of
CYCLE2_LEMMA sec.0 transported by the log isomorphism
(Z/7)x -> (Z/6, +)), R = sum_g c_g^2, m = gcd(e_1, ...,
e_k, 6) (so m = [G : H] for the pattern, CYCLE2_LEMMA
sec.0), and z = #{i : e_i = 0}. Then

    3R = 4^k + 2 * 4^z.

Consequently the pattern ratio of the framework
(ratio = PhiS/(2m) with PhiS = 6R/4^k at p = 7,
CYCLE2_LEMMA sec.3) is

    ratio = 3R / (m * 4^k) = (1 + 2 * 4^{z-k}) / m <= 3/4,

with equality iff m = 2 and z = k - 1.

Scope fence, restated: this is a PATTERN-LEVEL statement
about log multisets. Shift 7 is budget-INADMISSIBLE for
(n/7) = +1 primes (cycle1021/theory/N7PLUS_SCOPING.md
(F1)), so the lemma certifies nothing about any prime n,
decides nothing about +1 exceptionality, and does not
discharge (N7+-REMAIN). What it decides is exactly the
named sub-question attached to (N7+-REMAIN) in Cycle
1022: whether the p = 7 ratio cap 3/4 holds for all-QR
K_7 in general — affirmatively, at pattern level.

## 1. Step 1 — halving the logs

Write f_i = e_i / 2 in Z/3 (each e_i in {0, 2, 4}, so
f_i in {0, 1, 2} is well defined), and let
d_j = #{S subseteq {1..k} : sum_{i in S} f_i = j (mod 3)}
be the subset-sum counts of the halved multiset over Z/3.

Claim. c_{2j} = d_j for j in Z/3, and c_g = 0 for g odd.

Proof. For any subset S, sum_{i in S} e_i is an even
integer, so its class mod 6 is even: c_g = 0 for g odd.
As integers sum_{i in S} e_i = 2 * sum_{i in S} f_i, and
for integers a, j: 2a = 2j (mod 6) iff a = j (mod 3).
Hence sum_{i in S} e_i = 2j (mod 6) iff
sum_{i in S} f_i = j (mod 3), and counting subsets gives
c_{2j} = d_j. QED

Therefore

    R = sum_{g in Z/6} c_g^2 = sum_{j in Z/3} d_j^2.   (1)

This identification is against the framework definition
of the pattern: the pattern of a prime at shift 7 is
built from the DISTINCT prime factors of K_7 and their
residues in (Z/7)x (CYCLE2_LEMMA sec.0); the log base 3
is an isomorphism (Z/7)x -> (Z/6, +) carrying subset
products to subset sums, so the c_g here are exactly the
framework's c_g in log coordinates. No distinctness of
the e_i is used anywhere in this proof: the lemma holds
for arbitrary multisets of even residues, patterns being
the special case. (Checked per the Cycle 1023 scoping
sec.3 fidelity risk (a).)

## 2. Step 2 — the Z/3 roots-of-unity filter

Lemma (filter identity). With omega = e^{2 pi i / 3} and
a_3(u) := 2 + omega^u + omega^{-u} for u in Z/3,

    3 * sum_j d_j^2 = sum_{t in Z/3} prod_i a_3(t * f_i).

Proof. sum_j d_j^2 counts pairs (S, T) of subsets with
sum_S f = sum_T f (mod 3) (the same pair-counting as
Lemma 2 of cycle1022/theory/N7QR_PROOF.md). The
indicator of x = 0 (mod 3) is (1/3) sum_{t in Z/3}
omega^{t x}; insert it with x = sum_S f - sum_T f,
interchange the finite sums, and the inner sum over
(S, T) factorises over coordinates i with per-coordinate
factor sum_{eps in {-1, 0, 1}} 2^{[eps = 0]}
omega^{eps * t * f_i} = 2 + omega^{t f_i} +
omega^{-t f_i} = a_3(t * f_i). QED

The a_3-table: a_3(0) = 4; a_3(+/-1) = 2 + 2cos(2 pi/3)
= 2 - 1 = 1. So a_3 = (4, 1, 1) on Z/3, non-negative
integers. Also a_3(-u) = a_3(u) (the defining expression
is symmetric in omega^u, omega^{-u}).

## 3. Step 3 — the identity, then the cap

Evaluate the filter sum term by term.

t = 0: prod_i a_3(0) = 4^k.
t = 1: prod_i a_3(f_i) = 4^{#{i : f_i = 0}} *
       1^{#{i : f_i != 0}} = 4^z, since f_i = 0 iff
       e_i = 0.
t = 2 = -1 (mod 3): prod_i a_3(-f_i) = prod_i a_3(f_i)
       = 4^z, by the symmetry a_3(-u) = a_3(u).

Hence 3 * sum_j d_j^2 = 4^k + 2 * 4^z, and with (1),

    3R = 4^k + 2 * 4^z.                                (2)

This proves the identity for an arbitrary all-even log
multiset. Note what did NOT enter: no realised index,
no prime, no hypothesis on n. In particular the
realised fact (J1) of cycle1022/theory/N7QR_PROOF.md
(the prime 2 always divides K_7 for n = 1 (mod 24)) is
not imported into the statement or the proof — per the
Cycle 1023 scoping sec.3 fidelity risk (b). Its role is
confined to the realised corollary at the end of this
section.

The cap. By definition z <= k (z counts a subcollection
of the indices), and m = gcd(e_1, ..., e_k, 6) is an
even divisor of 6 (every e_i is even), so m in {2, 6}.
From (2),

    ratio = 3R / (m * 4^k)
          = (4^k + 2 * 4^z) / (m * 4^k)
          = (1 + 2 * 4^{z-k}) / m.                     (3)

Case m = 6: 4^{z-k} <= 1 (as z <= k), so
ratio <= (1 + 2)/6 = 1/2 < 3/4.
Case m = 2: if z = k then every e_i = 0, so
m = gcd(0, ..., 0, 6) = 6, contradicting m = 2; hence
z <= k - 1 and ratio <= (1 + 2 * 4^{-1}) / 2
= (1 + 1/2)/2 = 3/4.
So ratio <= 3/4 in all cases. Equality: in the m = 6
case ratio <= 1/2 < 3/4, so equality needs m = 2; with
m = 2, (3) is strictly increasing in z, and
ratio = 3/4 iff 4^{z-k} = 1/4 iff z = k - 1. Hence
equality iff m = 2 and z = k - 1. QED

Realised corollary (NOT part of the abstract lemma).
For a realised all-QR prime (n = 1 (mod 24),
(n/7) = +1, every distinct prime factor of K_7 a
residue mod 7), the (J1) index — the prime 2 in K_7,
with log e = 2 — is present, so m divides gcd(2, 6)
= 2 while every log even gives m >= 2: m = 2; and the
same index has e != 0, so z <= k - 1 directly. The
realised ratio is therefore (1 + 2 * 4^{z-k}) / 2
<= 3/4, taking the values 3/4, 9/16, 33/64, 129/256,
... at z - k = -1, -2, -3, -4, ... — matching Cycle
1023's measured distribution value for value
(829 / 2,000 / 632 / 20 primes at the first four
values, with the gap in (9/16, 3/4) now explained:
for m = 2 the ratio is a strictly increasing function
of z alone, and z <= k - 1 caps it at 3/4 with the
next value down at 9/16).

## 4. Rule 2 hidden-assumption scan of this proof

(a) Pattern definition: the pattern is over DISTINCT
    prime factors of K_7 (CYCLE2_LEMMA sec.0). The
    proof uses no distinctness — it is proved for
    arbitrary all-even multisets, of which patterns
    are instances. No step silently uses the exponents
    of the q_i in K_7.
(b) The identity PhiS = (p-1) R / 4^k at p = 7, i.e.
    PhiS = 6R/4^k, and ratio = PhiS/(2m): CYCLE2_LEMMA
    secs.0, 3, as re-read by Cycle 37's and Cycle
    1022's checkers.
(c) m = gcd(e_1, ..., e_k, 6): m = [G : H] with H_log
    the subgroup of (Z/6, +) generated by the e_i; that
    subgroup is (gcd of the e_i and 6) * Z/6, of index
    gcd(e_1, ..., e_k, 6). Same identification as
    cycle1022/theory/N7QR_PROOF.md sec.5(c). In the
    m = 2 case of sec.3, the step "z = k forces
    m = 6" uses gcd(0, ..., 0, 6) = 6, the same
    convention.
(d) The halving identification c_{2j} = d_j is proved
    in sec.1 from the definition of the c_g as
    subset-product counts (via the log isomorphism),
    not from a paraphrase — the fidelity check the
    Cycle 1023 scoping sec.3(a) required, against
    lens1/CYCLE2_LEMMA.md secs.0, 3.
(e) No realised index is imported into the abstract
    statement or proof: the cap's case split derives
    z <= k - 1 from m = 2 abstractly (sec.3). The (J1)
    index appears only in the realised corollary,
    labelled as such (scoping sec.3(b)).
(f) k >= 1 is assumed in the statement (a pattern has
    k = omega(K_7) >= 1, as K_7 > 1 for every prime
    n = 1 (mod 24)). The empty multiset would give
    R = 1, z = 0, 3R = 3 = 4^0 + 2 * 4^0, so the
    identity extends to k = 0 under the convention
    of (c); nothing in the pilot turns on it.
(g) Finite-content exercise: the identity (2), the
    cap, and the equality characterisation were
    additionally exercised exhaustively, in exact
    integer/Fraction arithmetic, on all 1,093 ordered
    all-even tuples (e_i in {0, 2, 4}) of lengths
    0..6 at cycle open: 0 failures, 42 equality cases
    (all with m = 2, z = k - 1, as characterised).
    This is a check of the proof's algebra, not a
    substitute for it, and not a re-run of Cycle
    1023's measurement.
(h) No admissibility, budget-lemma, or downstream
    step is taken: the conclusion is the ratio cap at
    pattern level and nothing downstream of it
    (sec.0 scope fence).

## 5. Status

The proof above is complete as written: the identity
is derived for an arbitrary all-even log multiset from
the framework definitions, by the halved-log Z/3
roots-of-unity filter (secs.1-2), the term evaluation
(sec.3), and the abstract m-case split (sec.3) — no
step is a sketch and no hypothesis beyond all-evenness
is used. Status: PROVEN at its filed category
(pattern-level identity and ratio cap), pending the
coordinator's Rule 1 fidelity sign-off in
cycle1024/FINDINGS.md, which is given there by the
coordinator as checker with the standing same-author
limitation (the coordinator authored this proof; the
underlying filter device is Cycle 37's / Cycle 1022's,
signed there). The lemma decides the named sub-question
of (N7+-REMAIN) — whether the p = 7 ratio cap 3/4
holds for all-QR K_7 in general — affirmatively, at
pattern level only. It does not discharge
(N7+-REMAIN): shift 7 remains budget-inadmissible for
+1 primes, 1,445 of Cycle 1023's 3,481 measured all-QR
primes are lemma-exceptional, and a certificate for
all-QR primes at an admissible shift or by another
mechanism remains (N7+-REMAIN)'s open ask.
Corroboration of record (cited, not re-run): Cycle
1023's PREREG-frozen measurement — identity exact on
all 3,481 all-QR primes <= 1,521,937, 0 violations;
m = 2 throughout; ratio values exactly 3/4, 9/16,
33/64, 129/256 with the gap in (9/16, 3/4) — every
feature now derived, not merely measured.

fidelity: signed in cycle1024/FINDINGS.md by the cycle
1024 coordinator (checker), definitions at lens1/
CYCLE2_LEMMA.md secs.0, 3; cycle1023/theory/
ALLQR_CAP_SCOPING.md sec.2 (the candidate statement);
cycle1022/theory/N7QR_PROOF.md secs.3-4 (the filter
device and the clause-2 mechanism this lemma answers)
