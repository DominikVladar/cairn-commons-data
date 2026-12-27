# The (19, |H_0| = 3) identity and cap, and the
# (19, {1}) constant ratio — proofs of
# (OGF-PM2-19H3) and (OGF-PM2-19H1), the two
# class-(b) targets named in Cycle 1029

status: see sec.6 (status is assigned there, after
the Rule 2 scan of sec.5; the body below is the
proof itself)
provenance: cycle 1030 coordinator; the candidate
statements are cycle1029/theory/
SMALL_SUBGROUP_SCOPING.md sec.2 ((19, 3) and
(19, {1}) entries) and sec.3; the transplant
template is cycle1024/theory/ALLQR_CAP_PROOF.md
secs.1-3, run here on the REDUCED filter at
(l, m_0, h) = (19, 6, 3) in place of the halving
at shift 7; definitions at lens1/CYCLE2_LEMMA.md
secs.0, 3 and cycle1027/ogfpm2/PREREG.md sec.1
(the reduced filter)
recompute: n/a (proof; its finite content — the
Z/3 a-table and the reduction identification —
is hand-checkable, is exercised exhaustively on
all reduced tuples of length <= 6 over Z/3 in
sec.5(g), and is corroborated on realised primes
by the exact-arithmetic exercise of
cycle1030/h3check/h3_check.py on the filed
Cycle 1027 rows, reported in sec.6)

## 0. Statements

Framework objects at shift 19 (lens1/
CYCLE2_LEMMA.md secs.0, 3; cycle1027/ogfpm2/
PREREG.md sec.1): a pattern is the multiset of
logs e = (e_1, ..., e_k), k >= 1, of the
DISTINCT prime factors of K_19 = (n + 19)/4 in
Z/18, under a discrete log base a primitive root
mod 19 (the filed computations use the smallest
primitive root, 2); c_g = #{S subseteq {1..k} :
sum_{i in S} e_i = g (mod 18)}; R = sum_g c_g^2;
m = gcd(e_1, ..., e_k, 18); PhiS = 18 R / 4^k;
ratio = PhiS / (2m) = 18 R / (2 m 4^k).

The unique subgroup H_0 of order 3 in (Z/19)x is
{1, 7, 11} (7^2 = 49 = 11 (mod 19), 7^3 = 1);
its log set in Z/18 is 6 * Z/18 = {0, 6, 12}
(under base 2: 2^6 = 64 = 7, 2^12 = 11 (mod 19)).

LEMMA (19H3 — the (19, |H_0| = 3) identity and
cap). Let e = (e_1, ..., e_k), k >= 1, be a
multiset of elements of 6 * Z/18 = {0, 6, 12} —
the log shape of a pattern at shift 19 all of
whose residues lie in H_0. Write f_i = e_i / 6
in Z/3 (well defined by sec.1), z_f = #{i :
f_i = 0}, m_red = gcd(f_1, ..., f_k, 3), so
m = 6 * m_red with m_red in {1, 3} (sec.3).
Then

    3R = 4^k + 2 * 4^{z_f}.

Consequently the pattern ratio is

    ratio = (1 + 2 * 4^{z_f - k}) / (2 * m_red)
          <= 3/4,

with equality iff m_red = 1 and z_f = k - 1,
i.e. iff the reduced multiset (f_1, ..., f_k)
has exactly one nonzero entry — an s = 1
reduced shape, s := k - z_f = #{i : f_i != 0}.
In the remaining case m_red = 3 the ratio is
exactly 1/2.

LEMMA (19H1 — the (19, {1}) constant ratio).
Let e = (0, ..., 0), k >= 1 — the log shape of
a pattern at shift 19 all of whose residues are
1 (mod 19). Then c_0 = 2^k, c_g = 0 for g != 0,
R = 4^k, m = 18, and ratio = 1/2, for every k.

Scope fence, restated: these are PATTERN-LEVEL
statements about log multisets. Every realised
member of either class has (n/19) = +1 (Cycle
1027's measurement: the covered primes of both
instances are on the +1 side, and the (P4)
structural check filed there covers the -1
side), shift 19 is not budget-admissible for
such primes, so the lemmas certify nothing
about any prime n, decide nothing about +1
exceptionality, and do not touch
(N7+-REMAIN). What they decide is exactly the
two cap questions left open by Cycle 1029's
classification of the (OGF-PM2) family.

## 1. Step 1 — the reduction identification

The subset 6 * Z/18 = {0, 6, 12} of Z/18 is a
subgroup, and division by 6 is the isomorphism
6 * Z/18 -> Z/3: for a, b in 6 * Z/18,
a = 6j (mod 18) iff a/6 = j (mod 3), and
(a + b)/6 = a/6 + b/6 under this identification
(it is a group isomorphism).

Let d_j = #{S subseteq {1..k} : sum_{i in S}
f_i = j (mod 3)} be the subset-sum counts of
the reduced multiset over Z/3.

Claim. c_{6j} = d_j for j in Z/3, and c_g = 0
for g not in 6 * Z/18.

Proof. For any subset S, sum_{i in S} e_i lies
in 6 * Z/18 (a sum of elements of a subgroup),
so c_g = 0 off 6 * Z/18. By the isomorphism,
sum_{i in S} e_i = 6j (mod 18) iff
sum_{i in S} f_i = j (mod 3), and counting
subsets gives c_{6j} = d_j. QED

Therefore

    R = sum_{g in Z/18} c_g^2
      = sum_{j in Z/3} d_j^2.                   (1)

This is the reduced filter of cycle1027/
ogfpm2/PREREG.md sec.1 at (m_0, h) = (6, 3),
and it replaces the halving identification
c_{2j} = d_j of cycle1024/theory/
ALLQR_CAP_PROOF.md sec.1: there the subgroup
was 2 * Z/6 (index 2, quotient Z/3); here it is
6 * Z/18 (index 6, quotient Z/3). The quotient
— and hence everything from sec.2 on — is the
same. No distinctness of the e_i is used: the
lemma holds for arbitrary multisets with
entries in {0, 6, 12}, patterns being the
special case, exactly as in Cycle 1024.

## 2. Step 2 — the Z/3 roots-of-unity filter

Lemma (filter identity). With omega = e^{2 pi
i / 3} and a_3(u) := 2 + omega^u + omega^{-u}
for u in Z/3,

    3 * sum_j d_j^2 = sum_{t in Z/3}
                      prod_i a_3(t * f_i).

Proof. sum_j d_j^2 counts pairs (S, T) of
subsets with sum_S f = sum_T f (mod 3) (the
same pair-counting as Lemma 2 of
cycle1022/theory/N7QR_PROOF.md). The indicator
of x = 0 (mod 3) is (1/3) sum_{t in Z/3}
omega^{t x}; insert it with x = sum_S f -
sum_T f, interchange the finite sums, and the
inner sum over (S, T) factorises over
coordinates i with per-coordinate factor
sum_{eps in {-1, 0, 1}} 2^{[eps = 0]}
omega^{eps * t * f_i} = 2 + omega^{t f_i} +
omega^{-t f_i} = a_3(t * f_i). QED

The a_3-table: a_3(0) = 4; a_3(+/-1) =
2 + 2cos(2 pi/3) = 2 - 1 = 1. So a_3 = (4, 1, 1)
on Z/3, non-negative integers — the Cycle 1024
table verbatim, as Cycle 1029's scoping
recorded. Also a_3(-u) = a_3(u).

## 3. Step 3 — the identity, then the cap

Evaluate the filter sum term by term.

t = 0: prod_i a_3(0) = 4^k.
t = 1: prod_i a_3(f_i) = 4^{#{i : f_i = 0}} *
       1^{#{i : f_i != 0}} = 4^{z_f}, since
       a_3(u) = 4 iff u = 0.
t = 2 = -1 (mod 3): prod_i a_3(-f_i) =
       prod_i a_3(f_i) = 4^{z_f}, by the
       symmetry a_3(-u) = a_3(u).

Hence 3 * sum_j d_j^2 = 4^k + 2 * 4^{z_f}, and
with (1),

    3R = 4^k + 2 * 4^{z_f}.                     (2)

No realised index, prime, or hypothesis on n
has entered: the identity holds for an
arbitrary multiset with entries in {0, 6, 12}.

The index. m = gcd(e_1, ..., e_k, 18) =
gcd(6 f_1, ..., 6 f_k, 18) =
6 * gcd(f_1, ..., f_k, 3) = 6 * m_red, and
m_red in {1, 3} since it divides 3. (The
identification m = m_0 * m_red with m_0 = 6 is
PREREG sec.1's, re-derived here from the
definition of m.)

The cap. From (2),

    ratio = 18 R / (2 m 4^k)
          = 3R / (2 * m_red * 4^k)
          = (1 + 2 * 4^{z_f - k}) / (2 * m_red).
                                                (3)

Case m_red = 3: every f_i = 0 in Z/3 (m_red = 3
iff 3 | f_i for all i, and f_i in Z/3), so
z_f = k and ratio = (1 + 2) / 6 = 1/2 < 3/4.
Case m_red = 1: if z_f = k then every f_i = 0,
so m_red = gcd(0, ..., 0, 3) = 3, contradicting
m_red = 1; hence z_f <= k - 1 and
ratio <= (1 + 2 * 4^{-1}) / 2 = (1 + 1/2)/2
= 3/4.
So ratio <= 3/4 in all cases. Equality: the
m_red = 3 case gives 1/2 < 3/4, so equality
needs m_red = 1; with m_red = 1, (3) is
strictly increasing in z_f, and ratio = 3/4
iff 4^{z_f - k} = 1/4 iff z_f = k - 1 iff
exactly one f_i is nonzero — the s = 1 reduced
shape, s := k - z_f. Both nonzero values
u in {1, 2} occur (gcd(u, 3) = 1 either way,
so m_red = 1 is automatic for an s = 1 shape,
agreeing with Cycle 1029 sec.1's s = 1 test at
h = 3: ratio h/4 = 3/4). Hence equality iff
the reduced multiset is an s = 1 shape. QED

Realised corollary (NOT part of the abstract
lemma). For a realised prime of the class
(n = 1 (mod 24), (n/19) = +1, every distinct
prime factor of K_19 in H_0), the ratio is
(1 + 2 * 4^{z_f - k}) / (2 * m_red) <= 3/4,
taking the value 3/4 exactly on the s = 1
patterns. Cycle 1029's verification recorded
90 exceptional primes in the filed Cycle 1027
rows at exactly 3/4 for this instance; sec.6
reports this cycle's independent exercise of
the identity and cap on every realised pattern
of the class in those rows. No (J1)-type
realised index is used or needed: unlike
shift 7, no prime is forced into K_19 for
n = 1 (mod 24) (K_19 is odd there, since
n + 19 = 4 (mod 8)), and the abstract case
split derives z_f <= k - 1 from m_red = 1
without one, exactly as Cycle 1024 sec.3
derived z <= k - 1 from m = 2.

## 4. (OGF-PM2-19H1) — the one-value count

Let e = (0, ..., 0), k >= 1: every distinct
prime factor of K_19 is = 1 (mod 19). Every
subset sum is 0, so c_0 = 2^k and c_g = 0 for
g != 0; hence R = c_0^2 = 4^k. And
m = gcd(0, ..., 0, 18) = 18. Therefore

    ratio = 18 * 4^k / (2 * 18 * 4^k) = 1/2

for every k: the ratio is constant 1/2 on the
class, which is the candidate cap, attained
everywhere. In reduced-filter terms this is
the degenerate quotient Z/1: d_0 = 2^k is the
only subset count and R = d_0^2. QED

This count is also the j = 0 subcase left open
by Cycle 1029's class-(c) decision for
(19, {+-1}): the patterns of that class with
no factor = -1 (mod 19) are exactly the
patterns of this section, at ratio 1/2,
completing the "ratio identically 1/2 on the
whole (19, {+-1}) class" statement at the
level of an executed proof step rather than a
scoping citation.

## 5. Rule 2 hidden-assumption scan of these
## proofs

(a) Pattern definition: the pattern is over
    DISTINCT prime factors of K_19
    (CYCLE2_LEMMA sec.0). Neither proof uses
    distinctness — both are proved for
    arbitrary multisets (19H1's for the
    constant multiset), of which patterns are
    instances. No step uses the exponents of
    the q_i in K_19.
(b) The framework identities PhiS = (l-1) R /
    4^k at l = 19, i.e. PhiS = 18 R / 4^k, and
    ratio = PhiS / (2m), m = gcd(e_1, ...,
    e_k, 18): CYCLE2_LEMMA secs.0, 3, as
    pinned by cycle1027/ogfpm2/PREREG.md sec.1
    and re-read by Cycles 1027-1029.
(c) The subgroup and its log set: H_0 =
    {1, 7, 11} is the unique order-3 subgroup
    of the cyclic group (Z/19)x; its log set
    is 6 * Z/18 under ANY primitive-root base
    (the subgroup of Z/18 of order 3 is
    unique). The realised corollary's base-2
    values (2^6 = 7, 2^12 = 11 (mod 19)) are
    arithmetic, verified again in the sec.6
    exercise, which constructs the log table
    by repeated multiplication and asserts it
    is a bijection. The abstract lemma does
    not depend on the base: a change of
    primitive root acts on Z/3 by a unit,
    permuting the roles of f = 1 and f = 2,
    and the identity and cap are symmetric in
    them (a_3(1) = a_3(2) = 1; z_f and m_red
    are base-independent).
(d) The reduction identification c_{6j} = d_j
    is proved in sec.1 from the definition of
    the c_g as subset-product counts (via the
    log isomorphism), not from a paraphrase —
    the fidelity check the Cycle 1029 scoping
    required, against PREREG sec.1's reduced
    filter.
(e) No realised index is imported into either
    abstract statement or proof: the cap's
    case split derives z_f <= k - 1 from
    m_red = 1 abstractly (sec.3). The realised
    corollary is labelled as such.
(f) k >= 1 is assumed in both statements (a
    pattern has k = omega(K_19) >= 1, as
    K_19 > 1 for every prime n = 1 (mod 24)).
    The empty multiset would give R = 1,
    z_f = 0, m_red = 3, 3R = 3 = 4^0 + 2 * 4^0,
    ratio 1/2, so the 19H3 identity extends to
    k = 0 under the convention of (c); nothing
    in the pilot turns on it. (19H1 at k = 0
    would give ratio 1/2 by the same
    convention.)
(g) Finite-content exercise: the identity
    (2), the cap, and the equality
    characterisation were additionally
    exercised exhaustively, in exact
    integer/Fraction arithmetic, on all 1,093
    ordered tuples (f_i in Z/3) of lengths
    0..6, and both lemmas on every realised
    pattern of their classes in the filed
    Cycle 1027 rows at l = 19 (the exercise:
    cycle1030/h3check/h3_check.py; results in
    sec.6). This is a check of the proofs'
    algebra, not a substitute for them, and
    not a re-run of Cycle 1027's measurement.
(h) No admissibility, budget-lemma, or
    downstream step is taken: the conclusions
    are the ratio cap (19H3) and the constant
    ratio (19H1) at pattern level and nothing
    downstream of them (sec.0 scope fence).

## 6. Status

The proofs above are complete as written:
(19H3)'s identity is derived for an arbitrary
multiset with entries in 6 * Z/18 from the
framework definitions, by the reduction
identification (sec.1), the Z/3 roots-of-unity
filter (sec.2), the term evaluation and the
abstract m_red-case split (sec.3) — the
ALLQR_CAP_PROOF secs.1-3 transplant charged by
Cycle 1029, with halving replaced by the
c_{6j} = d_j identification and the case split
on m_red in {1, 3}; (19H1) is the one-value
count of sec.4. No step is a sketch and no
hypothesis beyond class membership is used.
Status: (OGF-PM2-19H3) and (OGF-PM2-19H1)
PROVEN at their filed category (pattern-level
identity and ratio cap; pattern-level constant
ratio), pending the coordinator's Rule 1
fidelity sign-off in cycle1030/FINDINGS.md,
which is given there by the coordinator as
checker with the standing same-author
limitation (the coordinator authored these
proofs; the filter device is Cycle 37's /
Cycle 1022's, signed there, and the transplant
template is Cycle 1024's, signed there).

Corroboration of record (this cycle's
exercise, cycle1030/h3check/h3_check.py,
exact arithmetic throughout; Rule 2 scan
filed with the script): (i) tuple level — the
identity (2), the cap, and the equality
characterisation hold on all 1,093 ordered
tuples over Z/3 of lengths 0..6, 0 failures;
the m_red = 3 tuples are exactly the all-zero
tuples, each at ratio 1/2. (ii) realised
level — on the filed Cycle 1027 rows at
l = 19 (3,054 exceptional primes), an
independent path (subset sums over Z/18 from
the filed residues, log base 2 constructed by
repeated multiplication) reproduces the filed
R, m, and ratio on every row, 0 disagreements;
the (19, 3) class in the rows is exactly the
199 covered primes of the Cycle 1027 table
(every class member has ratio <= 3/4 < 1, so
class and coverage coincide), the identity
(2) and the cap hold on all 199 realised
patterns, 0 failures, with exactly 90 at
ratio 3/4 — every one an s = 1 reduced shape,
as characterised — and the remaining 109 at
ratio < 3/4; the (19, {1}) class is exactly
the 34 covered primes, each with R = 4^k,
m = 18, ratio exactly 1/2, 0 failures.

Family closure. With (OGF-PM2-19H3) and
(OGF-PM2-19H1) proved, EVERY cap question of
the (OGF-PM2) family is decided: the four QR
instances' caps PROVEN FALSE in Cycle 1028
((11, QR) by the Z/5 identity's s = 1 value
5/4; (23, QR), (19, QR), (31, QR) by the same
s = 1 count); three smaller instances' caps
PROVEN FALSE in Cycle 1029 by the general
s = 1 test ((19, |H_0| = 6) at 3/2,
(31, |H_0| = 10) at 5/2, (31, |H_0| = 5) at
5/4); (19, {+-1}) decided affirmatively by
(OGF-PM1) in Cycle 1029 (ratio identically
1/2, its j = 0 subcase now executed as
(OGF-PM2-19H1) in sec.4); and the two
class-(b) instances proved here —
(19, |H_0| = 3) with cap 3/4 and the identity
(2), (19, {1}) with constant ratio 1/2. The
(OGF-PM2) family's cap questions are ALL
DECIDED. Scope fence unchanged throughout:
every verdict is pattern-level; no instance's
cap, proved or disproved, certifies any prime,
and the family's ask — a certificate for
exceptional primes at an admissible shift or
by another mechanism — remains with
(N7+-REMAIN), which is OPEN and untouched by
this cycle.

fidelity: signed in cycle1030/FINDINGS.md by
the cycle 1030 coordinator (checker),
definitions at lens1/CYCLE2_LEMMA.md secs.0, 3;
cycle1027/ogfpm2/PREREG.md sec.1 (the reduced
filter); cycle1029/theory/
SMALL_SUBGROUP_SCOPING.md sec.2 (the candidate
statements); cycle1024/theory/ALLQR_CAP_PROOF.md
secs.1-3 (the transplant template);
cycle1028/theory/QR11_PROOF.md sec.6 (the s = 1
count the equality characterisation agrees
with)
