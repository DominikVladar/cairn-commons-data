# The six smaller-subgroup (OGF-PM2) instances —
# scoping: the Cycle 1028 s = 1 obstruction applied
# instance by instance. Three instances are killed
# by the s = 1 shape (cap < 1 FALSE, at ratios
# 3/2, 5/2, 5/4); (19, |H_0| = 3) survives with the
# Cycle 1024 (4, 1, 1) a-table and candidate cap
# 3/4; (19, {+-1}) is decided by (OGF-PM1);
# (19, {1}) survives degenerately with candidate
# cap 1/2. No proof executed; no new census.

status: COMPUTED (scoping, per the Cycle 1025
scoping precedent; the class-(a) falsifications
below are complete statement-level counts of the
QR11_PROOF.md sec.6 type — the argument form
Cycle 1028 carries as PROVEN — and the sec.4
verification on the filed Cycle 1027 rows is
CHECKED-grade; the class-(b) candidate caps are
scoped, NOT proved)
provenance: cycle 1029 coordinator, scoping
(parent-assigned target 2); sources read at source
this cycle: CHECKPOINT.md "Cycle 1028 synthesis" +
"Cycle 1029 targets"; cycle1028/FINDINGS.md;
cycle1028/theory/QR11_PROOF.md (full, esp. sec.6);
cycle1027/FINDINGS.md; cycle1027/ogfpm2/PREREG.md
sec.1 (definitions pinned);
cycle1026/theory/OGF_PM1_PROOF.md (full);
cycle1025/theory/OGF_SCOPING.md sec.3 (the
(OGF-PM2) statement shape and cap inequality);
cycle1024/theory/ALLQR_CAP_PROOF.md secs.0-5
(the Z/3 template); lens1/CYCLE2_LEMMA.md
secs.0, 3 (framework definitions)
recompute: python3 cycle1029/scopecheck/scope_check.py
(verifies the filed Cycle 1027 rows against every
formula used below; it computes nothing new about
any prime)

## 0. Setup — the instance, the reduced filter,
## the cap question

An (OGF-PM2) instance is a pair (l, H_0), l an
admissible shift, H_0 a proper subgroup of the
cyclic group (Z/l)x — hence H_0 is uniquely
determined by its order h = |H_0|. Write
m_0 = [G : H_0] = (l-1)/h (the index; the Cycle
1027 table's "index" column). The instance's
pattern class: patterns at l (multisets of logs
of the DISTINCT prime factors of K_l,
CYCLE2_LEMMA sec.0) with every residue in H_0,
i.e. every log e_i in m_0 * Z/(l-1). Reduced logs:
f_i = e_i / m_0 in Z/h. The pattern's own
m = gcd(e_1, ..., e_k, l-1) = m_0 * m_red with
m_red = gcd(f_1, ..., f_k, h) (PREREG sec.1:
the index of the pattern's own subgroup is m,
and H_0(n, l)'s order is (l-1)/m). The reduced
filter (PREREG sec.1, Cycle 1024 type):
R = sum_{j in Z/h} d_j^2, d_j the subset-sum
counts of the f_i over Z/h. The cap question
(OGF_SCOPING sec.3, verbatim in content):

    ((l-1)/8) * (R / 4^{k-1}) / m  <  1
    on the reduced filter,

i.e. ratio = PhiS/(2m) = (l-1) R / (2 m 4^k) < 1
for every pattern of the class. (The sign
condition (n/l) = -1 in the PM2 statement shape
belongs to the budget lemma's goodness
conclusion, not to this ratio: Cycle 1028
decided QR11 under exactly this reading — every
prime of that class has (n/11) = +1 — and Cycle
1027's coverage was measured on the +1 side
throughout. The cap question scoped here is the
ratio inequality, nothing downstream of it.)

The six instances carried unpromoted from the
Cycle 1027 table (coverage / max covered ratio
in parentheses): (19, 6) (223, 3/4);
(19, 3) (199, 3/4); (31, 10) (141, 15/16);
(31, 5) (120, 15/16); (19, {+-1}) = (19, 2)
(37, 1/2); (19, {1}) = (19, 1) (34, 1/2).

## 1. The s = 1 test (general form of
## QR11_PROOF.md sec.6)

Fix an instance (l, H_0), h = |H_0|, index m_0.
The s = 1 shape: a pattern whose reduced
multiset is (u, 0, ..., 0), u != 0 in Z/h,
k >= 1 arbitrary — exactly one distinct factor
off the identity of H_0, at reduced log u; all
other distinct factors = 1 (mod l).

Two-value count (no filter): the subset sums of
the f_i over Z/h take exactly the two values
0 and u, each with count 2^{k-1} (a subset's sum
is u iff it contains the special index). Hence

    R = 2 * (2^{k-1})^2 = 4^k / 2,
    independent of u and of h.

The pattern's own index: m = m_0 * gcd(u, h)
(gcd over the multiset (0, ..., 0, u) with h).
Therefore

    ratio = ((l-1)/8) * (R / 4^{k-1}) / m
          = (l-1) / (4 * m_0 * gcd(u, h)).

The maximum over u != 0 is at gcd(u, h) = 1 —
in particular at u = 1, the smallest nonzero
reduced log, which is a generator of Z/h —
giving

    ratio_max(s = 1) = (l-1) / (4 m_0) = h / 4.

Two consequences. (1) The s = 1 shape kills the
cap < 1 for the instance iff h >= 4 (h = 4 would
attain ratio exactly 1; no h = 4 instance is
among the six). (2) When gcd(u, h) = 1 the
shape's residues generate H_0 itself, so the
shape is a member of the instance class in the
strongest sense: its own smallest subgroup
H_0(n, l) is exactly H_0, not a proper
sub-subgroup. The ratio is k-independent, so the
shape is exhibited for every k >= 1 at once;
the minimal exhibit is k = 1, the single log
e = (m_0, in Z/(l-1)).

Cross-checks of the formula against the two
solved quotients: at (11, QR) (h = 5, m_0 = 2)
it gives 5/4 — QR11_PROOF sec.4(iii)'s value;
at (l, QR) in general (h = (l-1)/2, m_0 = 2) it
gives (l-1)/8 — sec.6's value. The count is the
same one; only (l, m_0, h) change.

## 2. The six instances

### (19, |H_0| = 6), index 3 — class (a): cap FALSE

h = 6, m_0 = 3, quotient Z/6. s = 1 shape at
u = 1: reduced multiset (1, 0, ..., 0) in Z/6,
full logs (3, 0, ..., 0) in Z/18 (one distinct
factor of K_19 at the residue of log 3 — a
generator of H_0 — the rest = 1 (mod 19)).
m = 3 * gcd(1, 6) = 3; R = 4^k / 2;
ratio = 18 / (4 * 3) = 3/2 >= 1, for every
k >= 1. The cap < 1 is FALSE for this class;
the sharp cap is at least 3/2 (no exact class
cap is claimed — the instance closes on the
falsification). The instance CLOSES.
Realisation (sec.4): the killing shape is not
merely abstract — 75 exceptional primes in the
filed rows sit at exactly this shape and ratio
3/2. The measured max covered ratio 3/4 is the
coverage selection effect of Cycle 1028 sec.5(c)
(coverage was defined by ratio < 1), not a
class cap.

### (31, |H_0| = 10), index 3 — class (a): cap FALSE

h = 10, m_0 = 3, quotient Z/10. s = 1 shape at
u = 1: reduced (1, 0, ..., 0) in Z/10, full logs
(3, 0, ..., 0) in Z/30. m = 3 * gcd(1, 10) = 3;
R = 4^k / 2; ratio = 30 / (4 * 3) = 5/2 >= 1,
every k >= 1. Cap < 1 FALSE; instance CLOSES.
Realisation: NO exceptional prime in the filed
rows realises the generator shape at this
instance (0 pairs at ratio 5/2; sec.4) — the
falsification is pattern-level, exactly as
QR11_PROOF sec.4(iii)'s abstract exhibits were
pattern-level before its sec.5 realisation
record; realisation among non-exceptional
population primes is not in the filed rows and
was not checked (no census is run by a
scoping). The verdict does not depend on it.

### (31, |H_0| = 5), index 6 — class (a): cap FALSE

h = 5, m_0 = 6, quotient Z/5. s = 1 shape at
u = 1: reduced (1, 0, ..., 0) in Z/5, full logs
(6, 0, ..., 0) in Z/30. m = 6 * gcd(1, 5) = 6;
R = 4^k / 2; ratio = 30 / (4 * 6) = 5/4 >= 1,
every k >= 1. Cap < 1 FALSE; instance CLOSES.
Consistency with the solved Z/5 theory: the
quotient is QR11's; the reduced identity there
(5R = 4^k + 2 * 4^{z_f} * L_d, QR11_PROOF
sec.3) at s = 1 (|d| = 1, L_1 = 3) gives
ratio = (1 + 2 * 4^{-1} * 3) / 2 = 5/4 in this
instance's scaling (l-1)/(2m) = 30/12 — the
two computations agree, as they must.
Realisation: 28 exceptional primes in the filed
rows sit at exactly this shape and ratio 5/4.

### (19, |H_0| = 3), index 6 — class (b): survives;
### the Cycle 1024 situation, candidate cap 3/4

h = 3, m_0 = 6, quotient Z/3. s = 1 test over
the full u-range: u in {1, 2}, gcd(u, 3) = 1
either way, m = 6, ratio = 18 / (4 * 6) = 3/4
< 1 — the s = 1 shape does NOT kill the cap;
it ATTAINS 3/4 (realised by 90 exceptional
primes in the filed rows, sec.4 — the measured
max covered ratio 3/4 is this shape's value).

The reduced-filter a-table on Z/3, stated
exactly: with omega = e^{2 pi i / 3} and
a(u) = 2 + omega^u + omega^{-u},

    a(0) = 4;   a(+1) = a(-1) = 2 + 2 cos(2 pi/3)
    = 2 - 1 = 1;   a = (4, 1, 1) on Z/3 —

the Cycle 1024 table verbatim (ALLQR_CAP_PROOF
sec.2). This is the live case the target charged
to check for: a small quotient whose nonzero
a-values are both 1, so the filter collapses to
powers of 4 with no free parameter (contrast
Z/5 at QR11: a = (4, alpha, alpha^{-1})).

Candidate cap: 3/4. Candidate derivation (the
proof step named below must establish it; it is
scoped here, not proved): the Z/3 filter on the
reduced logs gives the identity
3R = 4^k + 2 * 4^{z_f}, z_f = #{i : f_i = 0}
(t = 0 term 4^k; t = +-1 terms 4^{z_f} each,
since a(f) = 4 iff f = 0 and 1 otherwise);
m = 6 * m_red with m_red in {1, 3}: m_red = 3
forces every f_i = 0, R = 4^k, ratio 1/2;
m_red = 1 forces z_f <= k - 1 and
ratio = 18R / (12 * 4^k) = (1 + 2 * 4^{z_f - k}) / 2
<= 3/4, with equality iff z_f = k - 1, i.e. iff
the reduced multiset is an s = 1 shape. So the
candidate cap is 3/4, attained exactly on the
s = 1 shapes.

Proof step that would decide it (Cycle 1030
proof target, named (OGF-PM2-19H3)): transplant
ALLQR_CAP_PROOF secs.1-3 to the reduced filter
at (l, m_0, h) = (19, 6, 3) — the halving
identification of Cycle 1024 sec.1 is replaced
by the reduced-filter identification
c_{6j} = d_j (PREREG sec.1 form: subset sums of
the e_i lie in 6 * Z/18 and c_{6j} counts the
f-subset sums over Z/3); the Z/3 filter and its
a-table are identical; the cap's case split is
on m_red in {1, 3} in place of m in {2, 6};
the equality characterisation (s = 1 shapes)
is part of the target. Scope fence as filed:
pattern level only; a proved cap certifies no
prime.

### (19, {+-1}) = (19, |H_0| = 2), index 9 —
### class (c): decided by (OGF-PM1)

The class relationship, stated exactly. The
instance's PATTERN class — all distinct-factor
residues of K_19 in {+-1} (mod 19), i.e. full
logs in {0, 9} subset Z/18, reduced logs in
Z/2 — coincides exactly with (OGF-PM1)'s
pattern class at l = 19 (OGF_PM1_PROOF sec.1:
e_i in {0, (l-1)/2}). PM1's PRIME-level class
is the subcollection with (n/19) = -1; that
sign hypothesis is used in PM1 only at its
sec.2, to DERIVE j >= 1 (j = #{i : e_i = 9}).
PM1's ratio computation (its secs.3-4) takes
j >= 1 as its sole input and gives, for every
such pattern regardless of sign: c_0 = c_9 =
2^{k-1}, R = 4^k / 2, m = gcd(0, 9, 18) = 9,
ratio exactly 1/2. The remaining patterns of
the instance class, j = 0, are exactly the
(19, {1}) class below: R = 4^k, m = 18,
ratio 1/2 by the one-value count. Hence the
ratio is identically 1/2 on the WHOLE instance
class — cap 1/2, attained everywhere — and the
instance's cap question is DECIDED, by PM1's
proof (j >= 1) plus the degenerate count
(j = 0). (The s = 1 test agrees: u = 1 in Z/2
gives ratio h/4 = 1/2 < 1; the obstruction
never applied here.)

What does NOT transfer: PM1's conclusion "n is
good at 19" (the budget lemma's (146) at l,
under its (n/l) = -1 setup). The instance's
measured members are all on the (n/19) = +1
side (Cycle 1027 table: 37 covered, split
37/0), where PM1's goodness conclusion does
not apply — Cycle 1027 FINDINGS sec.2's own
reading. The ratio transfers; the goodness
does not. This instance is closed as decided;
it is not a Cycle 1030 target.

### (19, {1}) = (19, |H_0| = 1), index 18 —
### class (b): survives degenerately,
### candidate cap 1/2

h = 1, m_0 = 18, quotient Z/1 (the trivial
group). No nonzero reduced log exists, so no
s = 1 shape exists in the class: the
obstruction is vacuous here, not merely
survived. The reduced-filter a-table is the
single entry a(0) = 4. Candidate cap: 1/2 —
indeed the ratio is CONSTANT on the class:
every e_i = 0, so c_0 = 2^k is the only subset
count, R = 4^k, m = 18, and
ratio = 18 * 4^k / (2 * 18 * 4^k) = 1/2 for
every pattern. Proof step that would decide it
(Cycle 1030 proof target, named
(OGF-PM2-19H1)): the one-value subset count
just stated — the degenerate case of the
reduced filter (R = d_0^2 over Z/1,
d_0 = 2^k); a one-paragraph direct count, no
filter identity needed. It is also the j = 0
subcase of the (19, {+-1}) class above, so the
two targets share this count. Pattern level
only; certifies no prime.

## 3. Summary of the classification

  instance      h  m_0  class  verdict
  (19, 6)       6   3    (a)    cap < 1 FALSE (s = 1 at 3/2);
                                CLOSED
  (31, 10)     10   3    (a)    cap < 1 FALSE (s = 1 at 5/2);
                                CLOSED
  (31, 5)       5   6    (a)    cap < 1 FALSE (s = 1 at 5/4);
                                CLOSED
  (19, 3)       3   6    (b)    a = (4, 1, 1) on Z/3;
                                candidate cap 3/4, attained
                                exactly on s = 1 shapes;
                                target (OGF-PM2-19H3)
  (19, {+-1})   2   9    (c)    decided by (OGF-PM1):
                                ratio = 1/2 identically;
                                CLOSED as decided
  (19, {1})     1  18    (b)    quotient Z/1; ratio constant
                                1/2; target (OGF-PM2-19H1)

Headline: among the six, the s = 1 obstruction
kills exactly the instances with h >= 4 — the
same boundary as the general formula ratio =
h/4 predicts — and the unique surviving
non-degenerate instance, (19, 3), is precisely
the one whose quotient is Z/3, the Cycle 1024
modulus. The (OGF-PM2) family's remaining open
cap questions are the two class-(b) targets;
every other instance of the Cycle 1027 table
is now decided (the four QR instances in
Cycle 1028, (19, {+-1}) by PM1, the three
class-(a) instances here).

## 4. Verification on the filed Cycle 1027 rows
## (CHECKED-grade; exact arithmetic; no new data)

Script: cycle1029/scopecheck/scope_check.py
(Rule 2 scan: scope_check_scan.txt — no float
on any path; every division is Fraction-exact
or integer floor division; the only range is
the filed row count, asserted). It reads ONLY
cycle1027/ogfpm2/ogfpm2_rows.json (12,216
(exceptional prime, l) pairs) and checks:

(i) The framework formula: the filed ratio
string of every one of the 12,216 rows equals
(l-1) * R / (2 * m * 4^k) recomputed in
Fractions — 0 disagreements.
(ii) The sec.1 s = 1 formula: on every
(row, instance) pair whose reduced multiset
has exactly one nonzero reduced log u
(311 such pairs across the six instances):
2R = 4^k, m = m_0 * gcd(u, h), and
ratio = (l-1) / (4 * m_0 * gcd(u, h)) —
0 failures. Generator-shape realisations
(gcd(u, h) = 1, ratio exactly h/4) among the
exceptional primes: (19, 6): 75 pairs at 3/2;
(31, 5): 28 pairs at 5/4; (31, 10): 0 pairs
(the falsification there is pattern-level
only, as sec.2 states); (19, 3): 90 pairs at
3/4 (cap-attaining, on the covered side);
(19, 2) and (19, 1): no s = 1 content
(the former's s = 1 ratio is its class value
1/2; the latter has no nonzero reduced log).
(iii) The six coverage lines of the Cycle
1027 table, recomputed from the rows
(in-class = every residue in H_0; covered =
ratio < 1): 223 @ max 3/4; 199 @ max 3/4;
141 @ max 15/16; 120 @ max 15/16; 37 @ max
1/2; 34 @ max 1/2 — all match the filed
table exactly.
(iv) The two l = 19 small classes on the
rows: ratio exactly 1/2 on all 37 in-class
exceptional pairs of (19, {+-1}); ratio
exactly 1/2 with R = 4^k and m = 18 on all
34 in-class exceptional pairs of (19, {1}).

These checks verify the scoping's arithmetic
against the filed record; they are not a
census and decide nothing about any prime
beyond what Cycle 1027 filed.

## 5. Rule 2 hidden-assumption scan of this
## scoping

(a) Uniqueness of H_0 by order: (Z/l)x is
cyclic for prime l, so "the subgroup of order
h" names one subgroup; the Cycle 1027 table's
instance names are unambiguous. Used in sec.0
and in the rows check (in-class iff the
pair's own subgroup order divides h).
(b) The cap question's reading: the filed PM2
inequality over the pattern class
{residues in H_0}, with no sign hypothesis on
(n/l) — the reading Cycle 1028 applied to
QR11 and Cycle 1027 measured under; named in
sec.0 so the scope is explicit, not silent.
(c) The s = 1 shape is an abstract pattern
(multiset of logs); no realised index, prime,
or census datum is imported into the
falsifications — realisation is reported
separately in sec.4 and no (a) verdict
depends on it (cf. QR11_PROOF sec.7(g)).
(d) The u-range: sec.1 maximises over ALL
nonzero u in Z/h (ratio decreasing in
gcd(u, h)); testing u = 1 alone would show a
kill but could not show survival — for the
surviving instances the full range is what
sec.2 reports (h = 3: both u give 3/4;
h = 2: u = 1 gives 1/2; h = 1: no u).
(e) The shape's m is the pattern's OWN
gcd-based index m_0 * gcd(u, h), not the
instance index m_0 alone; the distinction is
exactly what the rows check (ii) verifies.
(f) k >= 1 throughout (a pattern has
k = omega(K_l) >= 1); the ratio of the s = 1
shape is k-independent, so no large-k or
small-k case is hidden.
(g) No admissibility, budget-lemma, or
goodness step is taken anywhere: every
verdict is about the ratio inequality at
pattern level (sec.0 scope fence).

## 6. Verdict

**The six smaller-subgroup instances are
classified.** (a) (19, 6), (31, 10), (31, 5):
the cap < 1 is FALSE at pattern level by the
s = 1 shape (ratios 3/2, 5/2, 5/4) — these
instances CLOSE, by complete statement-level
counts of the QR11 sec.6 type. (c) (19, {+-1}):
DECIDED by (OGF-PM1) — ratio identically 1/2
on the class (PM1's count for j >= 1, the
one-value count for j = 0); PM1's goodness
conclusion does not transfer to the class's
+1-side members. (b) (19, 3): NOT killed by
s = 1; quotient Z/3 with a-table (4, 1, 1);
candidate cap 3/4 attained exactly on the
s = 1 shapes; proof target (OGF-PM2-19H3)
named for Cycle 1030. (b) (19, {1}): NOT
killed (no s = 1 shape exists); quotient Z/1;
candidate cap 1/2, the ratio constant; proof
target (OGF-PM2-19H1) named for Cycle 1030.
With this, every instance of the Cycle 1027
table is decided except the two class-(b)
targets. Nothing here certifies any prime;
(N7+-REMAIN) is untouched.

fidelity: signed in cycle1029/FINDINGS.md by
the cycle 1029 coordinator (checker),
definitions at lens1/CYCLE2_LEMMA.md secs.0, 3;
cycle1027/ogfpm2/PREREG.md sec.1;
cycle1025/theory/OGF_SCOPING.md sec.3;
cycle1028/theory/QR11_PROOF.md sec.6;
cycle1026/theory/OGF_PM1_PROOF.md secs.0-4;
cycle1024/theory/ALLQR_CAP_PROOF.md secs.0-3
