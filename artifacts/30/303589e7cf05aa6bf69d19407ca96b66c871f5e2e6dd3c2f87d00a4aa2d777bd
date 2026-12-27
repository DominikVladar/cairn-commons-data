# The (OGF-PM2-QR11) question — the Z/5 identity,
# the exact ratio classification, and the cap verdict:
# the cap < 1 for the all-QR class at shift 11 is
# FALSE (sharp class cap 5/4, attained exactly on the
# s = 1 shape); the cap 15/16 holds exactly on the
# s >= 2 subclass and is sharp there

status: see sec.7 (status is assigned there, after the
Rule 2 scan of sec.6; the body below is the proof
itself)
provenance: cycle 1028 coordinator; the charged target
is CHECKPOINT.md "Cycle 1028 targets" item 14,
promoted by the Cycle 1027 measurement
(cycle1027/ogfpm2/PREREG.md; cycle1027/FINDINGS.md
sec.2); the proof step is the reduced filter after
halving, of the Cycle 1024 type
(cycle1024/theory/ALLQR_CAP_PROOF.md), run here at
l = 11 with NO constant a-value shortcut (sec.2);
definitions at lens1/CYCLE2_LEMMA.md secs.0, 3, as
pinned in cycle1027/ogfpm2/PREREG.md sec.1
recompute: python3 cycle1028/qr11/qr11_check.py
(finite exercise of the identity and the
classification — sec.5; a check of the proof's
algebra and of the realised distribution, not a
substitute for the proof)

## 0. Statement

Fix the shift l = 11. Logs are in Z/10 under the
discrete log base 2 (the smallest primitive root
mod 11), so a residue q in (Z/11)x is a quadratic
residue mod 11 iff its log e is even
(QR(11) = {1, 3, 4, 5, 9} has logs {0, 8, 2, 4, 6}).

CLASS: a pattern at shift 11 — a multiset
e = (e_1, ..., e_k), k >= 1, of logs of the DISTINCT
prime factors of K_11, per CYCLE2_LEMMA sec.0 — is
in the class iff every e_i is EVEN (every distinct
prime factor of K_11 is a residue mod 11). The
abstract theorems below are proved for arbitrary
all-even multisets in Z/10, of which patterns are
instances; no distinctness is used.

Framework quantities (CYCLE2_LEMMA secs.0, 3;
PREREG sec.1): c_g = #{S subseteq {1..k} :
sum_{i in S} e_i = g (mod 10)}, R = sum_g c_g^2,
m = gcd(e_1, ..., e_k, 10), PhiS = 10 R / 4^k,
ratio = PhiS / (2m) = 5R / (m * 4^k).

Halved data: f_i = e_i / 2 in Z/5; z = #{i : f_i = 0};
n_1 = #{i : f_i in {+1, -1}} (f_i in {1, 4});
n_2 = #{i : f_i in {+2, -2}} (f_i in {2, 3});
d = n_1 - n_2; s = k - z = n_1 + n_2.
Let alpha = (3 + sqrt(5)) / 2 and
L_j = alpha^j + alpha^{-j} for j in Z (so
L_{-j} = L_j; alpha^{-1} = (3 - sqrt(5)) / 2, and
alpha is a root of x^2 - 3x + 1 = 0).

THEOREM 1 (identity). For every all-even multiset
at shift 11,

    5R = 4^k + 2 * 4^z * L_d.

THEOREM 2 (classification and cap verdict). With
the notation above:

(i) m in {2, 10}; m = 10 iff z = k (iff s = 0),
    and then ratio = 1/2.
(ii) If m = 2 (so s >= 1):
    ratio = (1 + 2 * 4^{-s} * L_d) / 2, where
    |d| <= s and d = s (mod 2).
(iii) ratio = 5/4 iff s = 1. In particular the
    cap "ratio < 1 for the class in general" is
    FALSE; the sharp cap for the class is 5/4,
    attained by every s = 1 pattern, e.g.
    e = (2), e = (0, 2), e = (0, ..., 0, 2).
(iv) If s >= 2 (and m = 2): ratio <= 15/16, with
    equality iff s = 2 and |d| = 2. So 15/16 is
    the sharp cap of the s >= 2 subclass, and is
    NOT a cap for the class.

Scope fence, restated: these are PATTERN-LEVEL
statements about log multisets. Shift 11 is not
budget-admissible for (n/11) = +1 primes (every
prime in the class has (n/11) = +1, since
(n/11) = (K_11/11) is a product of residues), so
nothing here certifies, decides, or makes good any
prime; the theorems decide the pattern-level ratio
question charged in item 14, and nothing downstream
of it. The measured 15/16 of Cycle 1027 was the max
over the covered subset, coverage being DEFINED by
ratio < 1; sec.5 records what the range itself
contains.

## 1. Step 1 — halving the logs

Write f_i = e_i / 2 in Z/5 (each e_i in
{0, 2, 4, 6, 8}, so f_i in {0, 1, 2, 3, 4} is well
defined), and let d_j = #{S : sum_{i in S} f_i = j
(mod 5)} be the subset-sum counts of the halved
multiset over Z/5.

Claim. c_{2j} = d_j for j in Z/5, and c_g = 0 for
g odd.

Proof. For any subset S, sum_{i in S} e_i is an
even integer, so its class mod 10 is even:
c_g = 0 for g odd. As integers
sum_{i in S} e_i = 2 * sum_{i in S} f_i, and for
integers a, j: 2a = 2j (mod 10) iff a = j (mod 5).
Hence sum_{i in S} e_i = 2j (mod 10) iff
sum_{i in S} f_i = j (mod 5), and counting subsets
gives c_{2j} = d_j. QED

Therefore

    R = sum_{g in Z/10} c_g^2
      = sum_{j in Z/5} d_j^2.                     (1)

This is the Cycle 1024 halving identification one
modulus up: the subset products of an all-QR
pattern lie in QR(11), whose log image is
2 * Z/10 = the even classes, identified with Z/5
by halving. The identification is against the
framework definition (CYCLE2_LEMMA sec.0: the
pattern is built from the distinct prime factors
of K_11 and their residues; the log base 2 is an
isomorphism (Z/11)x -> (Z/10, +) carrying subset
products to subset sums).

## 2. Step 2 — the Z/5 roots-of-unity filter;
## the a-table is NOT constant

Lemma (filter identity). With zeta = e^{2 pi i / 5}
and a(u) := 2 + zeta^u + zeta^{-u} for u in Z/5,

    5 * sum_j d_j^2 = sum_{t in Z/5} prod_i a(t f_i).

Proof. sum_j d_j^2 counts pairs (S, T) of subsets
with sum_S f = sum_T f (mod 5) (the same
pair-counting as Lemma 2 of
cycle1022/theory/N7QR_PROOF.md and sec.2 of the
Cycle 1024 proof). The indicator of x = 0 (mod 5)
is (1/5) sum_{t in Z/5} zeta^{t x}; insert it with
x = sum_S f - sum_T f, interchange the finite
sums, and the inner sum over (S, T) factorises
over coordinates i with per-coordinate factor
sum_{eps in {-1, 0, 1}} 2^{[eps = 0]}
zeta^{eps * t * f_i} = 2 + zeta^{t f_i} +
zeta^{-t f_i} = a(t f_i). QED

The a-table on Z/5: a(0) = 4;
a(+/-1) = 2 + 2 cos(2 pi/5) = (3 + sqrt(5)) / 2
= alpha ≈ 2.618; a(+/-2) = 2 + 2 cos(4 pi/5)
= (3 - sqrt(5)) / 2 = alpha^{-1} ≈ 0.382.
Also a(-u) = a(u) (the defining expression is
symmetric in zeta^u, zeta^{-u}).

CONTRAST WITH l = 7 (the named obstruction to the
shortcut): at l = 7 the halved filter lives on
Z/3 and a_3 = (4, 1, 1) — the nonzero values are
both 1, so every non-trivial filter term collapsed
to a power of 4 and the identity closed in
integers with no free parameter. At l = 11 the
nonzero values are alpha and alpha^{-1}, NOT 1
and not integers: the t = +/-1 and t = +/-2 terms
do not collapse to powers of 4, and the identity
below keeps an exact record of the imbalance
between the two halved-log types. This is the
step at which the Cycle 1024 argument, transplanted
verbatim, stops producing a cap: see sec.4(iii).

Two exact facts used below:
(a) alpha * alpha^{-1} = 1, i.e. a(+/-2) =
    a(+/-1)^{-1} (product ((3)^2 - 5) / 4 = 1).
(b) Doubling permutes the types: for f in Z/5,
    2f in {+1, -1} iff f in {+2, -2}, and
    2f in {+2, -2} iff f in {+1, -1}
    (2*1 = 2, 2*4 = 3, 2*2 = 4, 2*3 = 1 mod 5);
    2f = 0 iff f = 0.

## 3. Step 3 — the identity

Evaluate the filter sum term by term, pairing
t with -t (equal by a(-u) = a(u)):

t = 0: prod_i a(0) = 4^k.
t = +/-1: prod_i a(f_i) = 4^z * alpha^{n_1} *
    (alpha^{-1})^{n_2} = 4^z * alpha^{n_1 - n_2}
    = 4^z * alpha^d, using the a-table and fact
    (a): a(f_i) is 4 if f_i = 0, alpha if
    f_i in {+1, -1}, alpha^{-1} if f_i in {+2, -2}.
t = +/-2: prod_i a(2 f_i) = 4^z * alpha^{n_2} *
    (alpha^{-1})^{n_1} = 4^z * alpha^{-d}, by
    fact (b): doubling swaps the two types, so
    the exponents n_1, n_2 interchange.

Hence, with (1),

    5R = 4^k + 2 * 4^z * (alpha^d + alpha^{-d})
       = 4^k + 2 * 4^z * L_d.                    (2)

L_j is an integer for every j: alpha and
alpha^{-1} are the two roots of x^2 - 3x + 1 = 0,
so L_j satisfies L_0 = 2, L_1 = 3,
L_{j+1} = 3 L_j - L_{j-1}: 2, 3, 7, 18, 47, 123,
... The identity (2) is therefore an identity in
Z, as it must be. This proves Theorem 1. Note
what did NOT enter: no realised index, no prime,
no hypothesis on n beyond the class definition.
Unlike Cycle 1024, the proof produces an identity
with a genuine free parameter d (the type
imbalance), not a two-term closed form: at l = 7,
d could not exist because Z/3 has a single
nonzero type.

## 4. Step 4 — the classification, and the cap
## verdict

m = gcd(e_1, ..., e_k, 10) is even (every e_i is
even), so m in {2, 10}; m = 10 iff every e_i = 0
in Z/10 iff z = k iff s = 0. In that case
R = (2^k)^2 = 4^k (the single subset sum 0 with
count 2^k) and ratio = 5 * 4^k / (10 * 4^k) = 1/2.
This is (i).

Let m = 2; then s >= 1 (s = 0 forces m = 10).
From (2),

    ratio = 5R / (2 * 4^k)
          = (1 + 2 * 4^{z-k} * L_d) / 2
          = (1 + 2 * 4^{-s} * L_d) / 2.          (3)

|d| <= s and d = s (mod 2) are immediate from
d = n_1 - n_2, s = n_1 + n_2. This is (ii).

Two monotonicity facts about L (alpha > 1):
(L-inc) L_j is strictly increasing in |j|:
    L_{j+1} - L_j = (alpha - 1)(alpha^j -
    alpha^{-j-1}) > 0 for j >= 0.
(L-dec) 2 L_s / 4^s is strictly decreasing in s:
    L_{s+1} < 4 L_s termwise, since alpha < 4 and
    alpha^{-s-1} < 4 alpha^{-s}. Its values at
    s = 1, 2, 3 are 3/2, 7/8, 9/16.

Now (3) with L_d <= L_s (by |d| <= s and (L-inc))
gives ratio <= (1 + 2 * 4^{-s} L_s) / 2, and:

s = 1: then |d| = 1 forced, L_d = 3, and
    ratio = (1 + 2 * (1/4) * 3) / 2 = 5/4
    EXACTLY, for every s = 1 pattern.
s = 2: ratio <= (1 + 7/8) / 2 = 15/16, with
    equality iff L_d = L_2 = 7 iff |d| = 2.
s >= 3: ratio < (1 + 7/8) / 2 = 15/16 by (L-dec)
    (the bound (1 + 2 * 4^{-s} L_s) / 2 is already
    < 15/16 and strictly decreasing).

Conversely ratio = 5/4 forces m = 2 (m = 10 gives
1/2) and 2 * 4^{-s} L_d = 3/2, which by (L-dec)
and |d| <= s holds only at s = 1. This proves
(iii) and (iv): the sharp cap for the class is
5/4, attained exactly on the s = 1 shape — exactly
one distinct prime factor of K_11 not congruent
to 1 (mod 11), that factor's halved log nonzero
(which at l = 11 forces m = 2, since every nonzero
element of Z/5 has gcd(2u, 10) = 2) — and 15/16
is the sharp cap of the s >= 2 subclass. QED

THE NAMED OBSTRUCTION, isolated: the cap fails
exactly where the halved pattern is concentrated
in a single non-1 factor. At l = 7 the same
concentration is harmless because a_3(+/-1) = 1
makes the concentrated term 4^{k-1} * 1, and the
prefactor arithmetic (m >= 2 against 3R) absorbs
it; at l = 11 the concentrated term carries the
factor alpha^{±1} ≈ 2.618 > 1, the identity
records it as L_1 = 3 instead of 1, and
(1 + 3/2) / 2 = 5/4 > 1. The failure is
structural, not a gap in the argument: the
identity is exact and the counterexamples are
exhibited patterns.

## 5. Realised corollaries and corroboration
## (NOT part of the abstract theorems)

Realised forcing at l = 11. For every prime
n = 1 (mod 24) in the population: 3 | K_11
(n + 11 = 4 K_11 with n = 1 (mod 3), and
gcd(3, 4) = 1), and the prime 3 has residue
3 (mod 11), log 8, halved log 4 — nonzero. Hence
every realised pattern at l = 11 has s >= 1,
m = 10 never occurs for a realised prime, and a
realised prime is in the class with s = 1 iff 3
is the ONLY distinct prime factor of K_11 not
congruent to 1 (mod 11). (Also 2 does not divide
K_11: n = 1 (mod 8) gives v_2(n + 11) = 2. There
is no forced-2 index at l = 11, unlike l = 7.)

Corroboration of record (cycle1028/qr11/
qr11_check.py, Rule 2 scan at qr11_scan.txt;
results at qr11_results.json):
(a) Finite exercise: the identity (2), the
    equivalence ratio = 5/4 iff s = 1, and the
    s >= 2 cap 15/16 were exercised in exact
    arithmetic on all 19,531 ordered all-even
    tuples of lengths 0..6 in Z/10: 0 failures;
    max ratio overall 5/4; max ratio over
    s >= 2 exactly 15/16.
(b) Realised primes: the identity holds on all
    3,947 all-QR patterns at l = 11 over the B5
    population (0 failures), with R computed by
    two independent paths (subset products mod 11;
    halved-log subset sums over Z/5) in agreement
    on every prime (0 disagreements) and
    factorisation reconstructed on every prime
    (0 failures). The realised ratio takes exactly
    the eight values the formula (3) allows at
    s <= 4: 5/4 (478 primes), 15/16 (1,018),
    5/8 (1,161), 35/64 (1,075), 25/32 (116),
    135/256 (53), 65/128 (45), 175/256 (1);
    realised s values: 1 (478), 2 (2,179),
    3 (1,191), 4 (99); s = 0 never occurs, as the
    forcing above requires.
(c) The exceptional subset, and the 15/16
    question answered exactly: 1,363 exceptional
    primes are in the class — matching Cycle
    1027's filed count of exceptional primes whose
    own subgroup is exactly QR(11), an independent
    cross-check of both cycles' arithmetic — of
    whom 1,174 have ratio < 1 (exactly Cycle
    1027's (11, QR) coverage, max 15/16, attained
    on the s >= 2 subclass) and 189 have s = 1
    and ratio exactly 5/4 (first: 2377, 2473,
    7393, 9601, 14281, 15073, 15313, 18481,
    19273, 26161). So 15/16 was NOT a proved cap
    and NOT a range artefact in the sense of
    missing data: the registered range itself
    contains class members at 5/4, in the
    exceptional set itself; 15/16 was the max
    over the covered subset, and coverage was
    defined by ratio < 1. The sharp statements
    are Theorem 2(iii)-(iv).

## 6. The same obstruction at the other index-2
## instances (anatomy for the queue)

The cap question for (l, QR) at l in {19, 23, 31}
dies by the same shape, and the proof needs no
filter: let l be any admissible shift, the class
= all K_l factor residues in QR(l), halved logs
f_i in Z/h, h = (l-1)/2. Take a pattern with
exactly one distinct factor of halved log u != 0
and all others of halved log 0 (s = 1). Its subset
sums over Z/h take exactly two values, 0 and u,
each with count 2^{k-1}, so R = 2 * 4^{k-1} =
4^k / 2 regardless of u; m = gcd(2u, l-1); at
u = 1, m = gcd(2, l-1) = 2 and

    ratio = (l-1) * (4^k / 2) / (2 * 2 * 4^k)
          = (l-1) / 8,

which is 9/4, 11/4, 15/4 at l = 19, 23, 31 —
all > 1 (and 5/4 at l = 11, matching sec.4).
Hence the cap < 1 is FALSE at pattern level for
every index-2 (QR) instance of (OGF-PM2), not
only QR11. What survives at those l is exactly
what survives at 11: an exact-identity question
(whose Z/h filter has (h-1)/2 nonzero type pairs
and no collapse for h > 3) and caps on subclasses
excluding the s = 1 shape — neither is charged
or claimed here. The smaller-subgroup instances
of the Cycle 1027 table ((19, |H_0| = 6),
(19, 3), (31, 10), (31, 5), (19, {+-1}),
(19, {1})) are NOT touched by this obstruction
(their classes force larger m or smaller R by
their own shapes) and are not decided here.

## 7. Rule 2 hidden-assumption scan of this proof

(a) Pattern definition: the pattern is over
    DISTINCT prime factors of K_11 (CYCLE2_LEMMA
    sec.0). The proof uses no distinctness — it is
    proved for arbitrary all-even multisets, of
    which patterns are instances. No step uses the
    exponents of the q_i in K_11.
(b) The identities PhiS = (l-1) R / 4^k at
    l = 11, i.e. PhiS = 10 R / 4^k, and
    ratio = PhiS / (2m): CYCLE2_LEMMA secs.0, 3,
    as pinned verbatim in cycle1027/ogfpm2/
    PREREG.md sec.1 and re-read by this cycle's
    checker.
(c) m = gcd(e_1, ..., e_k, 10): m = [G : H] with
    H_log the subgroup of (Z/10, +) generated by
    the e_i, of index gcd(e_1, ..., e_k, 10). Same
    identification as cycle1022/theory/
    N7QR_PROOF.md sec.5(c) and the Cycle 1024
    proof sec.4(c). In sec.4(i), "z = k forces
    m = 10" uses gcd(0, ..., 0, 10) = 10, the same
    convention.
(d) The halving identification c_{2j} = d_j is
    proved in sec.1 from the definition of the
    c_g as subset-product counts (via the log
    isomorphism), not from a paraphrase.
(e) The a-table values are exact: cos(2 pi/5) =
    (sqrt(5) - 1)/4 and cos(4 pi/5) =
    -(sqrt(5) + 1)/4 are the standard exact
    values; alpha + alpha^{-1} = 3 and
    alpha * alpha^{-1} = 1 follow from
    alpha = (3 + sqrt(5))/2 by rationalising.
    No decimal approximation is used in any step;
    the decimals in sec.2 are commentary only.
(f) The parity constraint d = s (mod 2) is
    recorded in Theorem 2(ii) but is NOT used in
    the cap verdict: (iii) and (iv) use only
    |d| <= s. (At s = 1 the parity forces
    |d| = 1 anyway.)
(g) No realised index is imported into the
    abstract statement or proof: the forcing
    "3 | K_11" appears only in sec.5, labelled as
    a realised corollary. The abstract s = 1
    counterexamples of sec.4(iii) are log
    multisets; whether each is realised by a
    prime is a separate question, answered for
    the range in sec.5(b)-(c) (they are realised,
    478 times in the population, 189 of them by
    exceptional primes).
(h) k >= 1 is assumed in the statement (a pattern
    has k = omega(K_11) >= 1, as K_11 > 1 for
    every prime n = 1 (mod 24)). The empty
    multiset would give R = 1, z = 0, d = 0,
    5R = 5 = 4^0 + 2 * 4^0 * L_0, so the identity
    extends to k = 0 under the convention of (c);
    nothing in the pilot turns on it.
(i) Finite-content exercise: sec.5(a)-(b). The
    exercise checks the proof's algebra and the
    realised distribution; it is not a substitute
    for the proof and not a re-run of Cycle 1027's
    measurement (whose two headline numbers it
    reproduces exactly as cross-checks, by an
    independent script).
(j) No admissibility, budget-lemma, or downstream
    step is taken: the conclusion is the
    pattern-level ratio classification and the
    cap verdict, and nothing downstream of them
    (sec.0 scope fence).

## 8. Status

The proof above is complete as written: the
identity (2) is derived for an arbitrary all-even
log multiset from the framework definitions, by
the halved-log Z/5 roots-of-unity filter
(secs.1-2) and the exact term evaluation (sec.3);
the classification and the cap verdict follow by
the abstract m-case split and the two
monotonicity facts (sec.4) — no step is a sketch
and no hypothesis beyond all-evenness is used.
Status: (OGF-PM2-QR11) DECIDED —
  * the Z/5 identity and the exact ratio
    classification are PROVEN at their filed
    category (pattern level), pending the
    coordinator's Rule 1 fidelity sign-off in
    cycle1028/FINDINGS.md, given there by the
    coordinator as checker with the standing
    same-author limitation;
  * the charged cap question — whether a cap
    < 1 holds for the class in general — is
    DECIDED NEGATIVELY (PROVEN false): the sharp
    class cap is 5/4, attained exactly on the
    s = 1 shape; the measured 15/16 is the sharp
    cap of the s >= 2 subclass and was the max
    over Cycle 1027's ratio-<1 covered subset.
  * by sec.6, the cap < 1 is likewise PROVEN
    false for the remaining index-2 instances
    (23, QR), (19, QR), (31, QR); they do not
    queue as proof targets.
The result decides nothing about any prime and
does not touch (N7+-REMAIN)-type admissibility
at l = 11. Corroboration of record: sec.5.

fidelity: signed in cycle1028/FINDINGS.md by the
cycle 1028 coordinator (checker), definitions at
lens1/CYCLE2_LEMMA.md secs.0, 3;
cycle1027/ogfpm2/PREREG.md sec.1 (the formal
ratio and the reduced filter, pinned);
cycle1024/theory/ALLQR_CAP_PROOF.md secs.0-5
(the proof template this cycle transplants and
whose shortcut failure it names)
