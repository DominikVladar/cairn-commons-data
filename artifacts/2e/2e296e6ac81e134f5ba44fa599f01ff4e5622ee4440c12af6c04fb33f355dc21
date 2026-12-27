# (OGF-PM1) — the +-1 forced-m class at every admissible
# shift: proof of the target scoped in Cycle 1025
# (cycle1025/theory/OGF_SCOPING.md sec.3)

status: see sec.6 (status is assigned there, after the
Rule 2 scan of sec.5; the body below is the proof itself)
provenance: cycle 1026 coordinator; the candidate
statement is cycle1025/theory/OGF_SCOPING.md sec.3
(OGF-PM1); definitions at lens1/CYCLE2_LEMMA.md secs.0, 3
(the framework setup and the Parseval budget lemma);
the counting is a two-value parity count of the type
used in cycle1024/theory/ALLQR_CAP_PROOF.md sec.1, one
modulus simpler — no filter is used anywhere
recompute: n/a (proof; its finite counting algebra is
exercised independently by the synthetic control (C3)
of the deciding census, cycle1026/ogf/PREREG.md, and
its realised content is corroborated by that census,
cited in sec.6, not re-run here)

## 0. Statement

Definitions (lens1/CYCLE2_LEMMA.md secs.0, 3). The
population is the primes n = 1 (mod 24). An admissible
shift is a prime l = 3 (mod 4). At a shift l with
(n/l) = -1: K_l = (n+l)/4; q_1, ..., q_k the DISTINCT
prime factors of K_l (k = omega(K_l) >= 1, as K_l > 1);
G = (Z/l)x, cyclic of order l-1; g a primitive root
mod l; e_i = log_g q_i in Z/(l-1) the logs of the
pattern; c_g = #{S subseteq {1..k} : prod_{i in S} q_i
= g in G} the subset-product counts (transported by the
log isomorphism to subset-sum counts of the e_i);
H = <q_1, ..., q_k> <= G; m = [G : H]
= gcd(e_1, ..., e_k, l-1); R = sum_g c_g^2;
PhiS = (l-1) R / 4^k; budget ratio = PhiS / (2m).
Budget lemma (CYCLE2_LEMMA sec.3): (L1) -1 in H and
(L2) PhiS < 2m imply Hypothesis T's inequality (146)
at l. "n is good at l" means (146) holds at l via the
budget lemma; the budget lemma's range clause
l <= (ln n)^6 is carried as a hypothesis of the
statement (it is vacuous for l <= 31 in this
population, since (ln 73)^6 > 6000 > 31, and is
needed as stated for larger l).

(OGF-PM1). Let l be an admissible shift and n in the
population with (n/l) = -1 and l <= (ln n)^6. Suppose
every distinct prime factor of K_l is = +-1 (mod l).
Then:
  (i)   at least one q_i is = -1 (mod l);
  (ii)  m = (l-1)/2;
  (iii) R = 4^k / 2 exactly;
  (iv)  -1 in H, and PhiS = m exactly, so the budget
        ratio PhiS/(2m) = 1/2 < 1;
hence (L1) and (L2) hold and n is good at l, with
budget ratio exactly 1/2, at EVERY admissible l.

Scope fence, restated: the class is thin (all factors
of K_l confined to two residue classes mod l); no
density or coverage claim is made or implied. At
l = 7 the class is a sub-shape of (N7-T)/(N7+-QR)
territory (logs {0, 3}, ratio 1/2 <= 3/4); no conflict
arises and neither result is used here.

## 1. Step 0 — the logs take two values

q_i = 1 (mod l) iff e_i = 0. q_i = -1 (mod l) iff
e_i = (l-1)/2: g^{(l-1)/2} = -1 (mod l) (the unique
element of order 2 in the cyclic group G), and log_g
is an isomorphism, so -1 has the unique log (l-1)/2.
The hypothesis therefore gives

    e_i in {0, (l-1)/2}   for every i.            (1)

The two values are distinct in Z/(l-1): (l-1)/2 is
nonzero mod (l-1) because l >= 3 gives l-1 >= 2 and
0 < (l-1)/2 < l-1.

## 2. Step 1 — a -1 factor exists (clause (i))

4 K_l = n + l = n (mod l), so (4 K_l / l) = (n/l).
(4/l) = +1 (4 is a square in G), hence
(K_l/l) = (n/l) = -1. But also
(K_l/l) = prod_i (q_i/l)^{a_i}, where a_i >= 1 is the
exponent of q_i in K_l. For q_i = 1 (mod l),
(q_i/l) = +1. For q_i = -1 (mod l),
(q_i/l) = (-1/l) = -1, because l = 3 (mod 4).
Therefore

    -1 = (K_l/l) = (-1)^{sum_{i : q_i = -1 (mod l)} a_i},

so the exponent sum over the -1 indices is odd, in
particular >= 1, and the set
J = {i : e_i = (l-1)/2} is nonempty. Write j = |J|
>= 1. This proves (i) — the "-1 factor" clause of
the scoped statement is a consequence of its other
hypotheses, not an extra assumption.

## 3. Step 2 — the subset sums (parity count)

For S subseteq {1..k}, the subset sum
sum_{i in S} e_i (mod (l-1)) equals
(l-1)/2 * |S cap J| (mod (l-1)) by (1), and
2 * (l-1)/2 = l-1 = 0 (mod (l-1)), so the sum is 0
if |S cap J| is even and (l-1)/2 if |S cap J| is
odd. Hence, in log coordinates (which transport the
subset-product counts c_g exactly),

    c_0 = #{S : |S cap J| even},
    c_{(l-1)/2} = #{S : |S cap J| odd},
    c_g = 0 for every other g.

Count: #{S : |S cap J| = t} = C(j, t) * 2^{k-j}
(choose the intersection inside J, choose the rest
freely outside J). Summing over even t and using
sum_{t even} C(j, t) = 2^{j-1} — valid because
j >= 1 (Step 1) — gives

    c_0 = 2^{k-j} * 2^{j-1} = 2^{k-1},

and the same count over odd t gives
c_{(l-1)/2} = 2^{k-1}.

## 4. Step 3 — R, m, and the ratio (clauses (ii)-(iv))

R = sum_g c_g^2 = c_0^2 + c_{(l-1)/2}^2
  = 2 * (2^{k-1})^2 = 2 * 4^{k-1} = 4^k / 2,
exactly (the last equality is integral: 4^k is even
for k >= 1, and k >= 1 holds because K_l > 1). This
is (iii).

m = gcd(e_1, ..., e_k, l-1). By (1) the e_i take
only the values 0 and (l-1)/2, and (l-1)/2 is
attained (Step 1), so
m = gcd(0, (l-1)/2, l-1) = gcd((l-1)/2, l-1)
  = (l-1)/2,
since (l-1)/2 divides l-1. This is (ii).

(L1): -1 in H iff (l-1)/2 in H_log (the log image of
H). H_log is the subgroup generated by the e_i, and
(l-1)/2 is itself one of the e_i (Step 1), so
(l-1)/2 in H_log. (L1) holds.

PhiS = (l-1) R / 4^k = (l-1) * (1/2) = (l-1)/2 = m.
Hence PhiS = m < 2m (as m >= 1), which is (L2), and
the budget ratio is

    PhiS / (2m) = 1/2

exactly, independently of l: the prefactor (l-1)/8
that caps the general route at l >= 11 (OGF_SCOPING
sec.2(a)) is cancelled by the maximal forced value
m = (l-1)/2 — the second WILD-61 decider shape,
8 m_0 = 4(l-1) > 2(l-1) = (l-1) * (max R/4^{k-1})
with max R/4^{k-1} = 2 on this class. By the budget
lemma, (146) holds at l: n is good at l. QED

Remark (l = 3). The argument is uniform in l; at
l = 3 it reads: logs in Z/2, every residue is +-1
(mod 3), m = 1 = (l-1)/2, PhiS = 1 = m, ratio 1/2.
Nothing in the pilot turns on l = 3 separately; the
deciding census is at l in {11, 19, 23, 31}.

## 5. Rule 2 hidden-assumption scan of this proof

(a) Distinctness: the pattern is over DISTINCT prime
    factors (CYCLE2_LEMMA sec.0) and the proof's
    counting is over the k distinct factors only.
    The exponents a_i of K_l enter exactly once, in
    Step 1, where they belong: the Legendre symbol
    (K_l/l) sees exponents, the pattern does not.
    No step conflates the two.
(b) The identification m = gcd(e_1, ..., e_k, l-1)
    = [G : H]: H_log is the subgroup of Z/(l-1)
    generated by the e_i, namely
    gcd(e_1, ..., e_k, l-1) * Z/(l-1), of index
    gcd(e_1, ..., e_k, l-1). Same identification as
    cycle1022/theory/N7QR_PROOF.md sec.5(c) and
    cycle1024/theory/ALLQR_CAP_PROOF.md sec.4(c).
(c) (4/l) = +1 and (-1/l) = -1 are used explicitly
    in Step 1; the second is exactly where
    l = 3 (mod 4) — admissibility — enters the
    proof. For l = 1 (mod 4) the statement is not
    scoped (such l are not shifts in the framework).
(d) j >= 1 is DERIVED in Step 1, not assumed; the
    parity identity sum_{t even} C(j, t) = 2^{j-1}
    requires j >= 1 and is applied only after the
    derivation.
(e) k >= 1 from K_l > 1: K_l = (n+l)/4 >= (73+3)/4
    > 1 for every prime in the population.
(f) No roots-of-unity filter is used or imported:
    the count of sec.3 is direct. The filter
    machinery of Cycles 37/1022/1024 is not a
    hypothesis of any step.
(g) The conclusion "n is good at l" is exactly the
    budget lemma's conclusion (146) at l under its
    hypotheses. (n/l) = -1 is a hypothesis of the
    statement (and of CYCLE2_LEMMA sec.0's setup,
    where it forces the vanishing character factor);
    the range clause l <= (ln n)^6 is carried as a
    hypothesis of the statement, not silently
    dropped (OGF_SCOPING sec.3 carries it the same
    way).
(h) No realised index, prime, or census datum is
    imported into the statement or the proof; the
    deciding census of cycle1026/ogf/PREREG.md is
    corroboration and falsifier-watch, filed
    separately.

## 6. Status

The proof above is complete as written: the
two-value log shape (sec.1), the derived existence
of a -1 factor (sec.2), the parity count (sec.3),
and the exact evaluation R = 4^k/2, m = (l-1)/2,
PhiS = m, ratio 1/2 (sec.4) — no step is a sketch
and no hypothesis beyond the statement's is used.
Status: PROVEN at its filed category (a
statement-level budget-lemma result: the named
+-1 class is good at its shift with ratio exactly
1/2, at every admissible l), pending the
coordinator's Rule 1 fidelity sign-off in
cycle1026/FINDINGS.md, which is given there by the
coordinator as checker with the standing same-author
limitation (the coordinator authored this proof; the
framework definitions and the budget lemma are
CYCLE2_LEMMA's, proved and signed there in earlier
cycles). Corroboration of record (registered
separately, not part of the proof): the deciding
census of cycle1026/ogf/PREREG.md at
l in {11, 19, 23, 31} over the B5 population
<= 1,521,937 — every class member's independently
recomputed ratio exactly 1/2 and zero overlap with
the exceptional set, as that census reports; its
synthetic control (C3) exercises sec.3's counting
algebra on abstract sign patterns directly.

fidelity: signed in cycle1026/FINDINGS.md by the
cycle 1026 coordinator (checker), definitions at
lens1/CYCLE2_LEMMA.md secs.0, 3;
cycle1025/theory/OGF_SCOPING.md sec.3 (the candidate
statement, matched verbatim in content)
