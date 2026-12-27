# NOVELTY AUDIT — (N7+-QR) clause 1 and the all-QR identity-and-cap lemma

status: COMPUTED (audit record; the verdicts are search verdicts at
the stated limits, not proofs of absence)
provenance: novelty-audit agent (non-coordinator; CHECKPOINT.md and
FRONTIER.md untouched), 2026-11-28. Audited objects read in full:
cycle1022/theory/N7QR_PROOF.md (Statement A),
cycle1024/theory/ALLQR_CAP_PROOF.md (Statement B).
recompute: n/a (search audit; the searches are itemised in §1 so
they can be re-run: greps over sources/dahan2608.txt and
sources/dahan2611.txt with the term lists in §1.1, tree greps in
§1.2, web queries verbatim in §1.3)

Rule 6 order followed: primary source text first, pilot corpus
second, open web third. Gaps are stated in §4, not omitted.

## 0. The audited statements (as filed)

**Statement A — (N7+-QR) clause 1** (`cycle1022/theory/
N7QR_PROOF.md` §0): for a prime n ≡ 1 (mod 24) with (n/7) = +1,
if K₇ = (n+7)/4 has a distinct prime factor whose discrete log
mod 7 (base 3) is odd (an NR factor), then the p=7 pattern ratio
ΦS/(2m) ≤ 3/4, where ΦS = (p−1)R/4^k = 6R/4^k, R = Σ_g c_g² over
subset-product counts, m = [G : H] (framework definitions:
`lens1/CYCLE2_LEMMA.md` §§0, 3). The proof re-runs Cycle 37's
(N7-T) argument with ingredient (I2) replaced by the NR-factor
hypothesis (J3) and (I3) by (J2); the key steps are m = 1 (an odd
log plus the forced log 2 generate Z/6) and the Z/6 roots-of-unity
filter bound A₁ + A₂ ≤ 4^{k−1}, giving R ≤ 4^{k−1}.

**Statement B — all-QR identity-and-cap lemma** (`cycle1024/
theory/ALLQR_CAP_PROOF.md` §0): for any multiset of even elements
of Z/6 (the all-QR log patterns at shift 7), with R = Σ_g c_g²,
k the multiset size, z = #{i : e_i = 0}, m = gcd(e_1,…,e_k, 6):

    3R = 4^k + 2·4^z,

hence ratio = (1 + 2·4^{z−k})/m ≤ 3/4, equality iff m = 2 and
z = k − 1. The proof halves the logs (f_i = e_i/2 ∈ Z/3,
c_{2j} = d_j) and runs the roots-of-unity filter over Z/3 with
a₃ = (4,1,1).

Framework provenance, stated once: ΦS, R = Σ_g c_g², and the ratio
ΦS/(2m) are the **pilot's own quantities**, built in
`lens1/CYCLE2_LEMMA.md` (§§0, 3) on Dahan Paper II's Thm 9.4
setup (the measure μ_p, eq. (128): φ(p)·μ̃_p(−1) = 1 + Even_p −
Odd_p; Hypothesis T's (146) ⟺ margin > 0 in this transcription).
Dahan's papers do **not** define ΦS or the ratio; Dahan's own
"R" — R_c(K) in eq. (129) — is a different object (the divisor-
encounter count #{(d,e) : d, e | K, d + e ≡ 0 (mod c)}). This
distinction is load-bearing for both verdicts: a Dahan statement
about μ̃_p(−1) > 0 or about R_c(K) is not a statement about
ΦS/(2m).

## 1. Rule 6 novelty record — texts actually read

### 1.1 Primary texts (first)

**Dahan Paper II** — "Composite witness sieves, Kneser–
Plancherel containers, and the exponent 5/7 for the Erdős–Straus
conjecture", arXiv:2611.08717v1. Local full text
`sources/dahan2611.txt` (pdftotext extraction, 8,402 lines).
Read in full for this audit:
- §2.4 "Sylow equivalence at prime shifts" (extraction lines
  895–1030): the §2.4 introduction, **Theorem 2.9(a), (b), (c)
  with proof**, Theorem 2.10(a)–(c) with proof.
- §9.2: Theorem 9.4 statement and proof (lines 5560–5900),
  including eqs. (127), (128), (129), (130)–(132) and the
  "extremal polarization cone" passage.
- §9.3–9.4: Theorem 9.6(a)–(d) (lines 6260–6700), including
  eqs. (147)–(155), the Parseval parity identity (154), and the
  sufficient-conditions passage with the per-shift bullets
  (lines 6632–6645).
- §9.5: Theorem 9.14(b) and Remark 9.15 (lines 7270–7420).
Complete term searches over the whole extraction, every hit read
in context: "K7" — 6 hits (lines 925, 944, 969–974, 6636–6637);
"mod 7" — 7 hits (lines 944, 949, 969, 971, 973–974, 6635,
6637); "3/4" — 10 hits (lines 360, 2778, 2945, 2948, 2986,
3386, 6515, 6524, 7307, 8134); "Plancherel / polarization /
(128) / spectral" hit list. **The "K7" and "mod 7" hit lists are
the complete set of p=7-specific passages in Paper II**; all
were read.

**Dahan Paper I** — "Sieve dimension and search depth for the
Erdős–Straus conjecture, n ≡ 1 (mod 24)", arXiv:2608.24035v2.
Local full text `sources/dahan2608.txt` (4,230 lines). Read in
full for this audit:
- Abstract (the c=7 obstruction in one paragraph).
- §4.2 region: Proposition 4.14, **Theorem 4.15 with proof**
  (the all-QR blind set at c=7: count ≍ N(log N)^{−3/2}, every
  such n has (n/7) = +1, both branches obstructed; principal
  form f(U,V) = U² + UV + 2V² of discriminant −7), Proposition
  4.16, Corollary 4.17 (lines 2180–2400).
- §6 item (12), "The blind set of Theorem 4.15" (lines
  4005–4045): direct counts of all-QR K₇ primes to 10⁷
  (39 / 308 / 2,382 / 18,732).
Term searches: "K7 / c = 7 / involution / mod 7" hit lists;
"subset" — 4 hits, none a subset-product count. Relied on, and
re-confirmed against the hits above, Cycle 37's full-text term
log (`cycle37/novelty/search_log_paperI.txt`): **margin 0 hits;
budget 0; Hypothesis T 0; "(146)" 0; spectral 0; "discrete log"
0; "SieveBeta" 0.** Paper I contains none of the ΦS/R/ratio
vocabulary — it predates the (146) machinery, which is Paper II
§9's.

### 1.2 Pilot corpus (second)

Read in full: `publication/P7_NOVELTY_SEARCH.md` (the Cycle 12
gate); `cycle36/novelty/AUDIT.md`; `cycle37/novelty/
GAP_CLOSURE.md`; `lens1/CYCLE2_LEMMA.md` §§0–3 (framework
definitions and the pilot's Parseval-budget lemma);
`lens1/CYCLE4_FINDINGS.md` (the p=7 classification);
`cycle37/n7/FINDINGS.md` §§1–2 (the (N7-T) extraction and proof:
(L1) Z/6 closure, (L2) sharp bound R ≤ 4^{k−1}).
Read at the cited passages: `lens1/CYCLE12_FINDINGS.md` (the
per-shift sup-ratio table, line 556, and context);
`cycle1021/theory/N7PLUS_SCOPING.md` (the (F1)–(F4) anatomy, via
the Cycle 1021/1022 filings); `cycle1023/theory/
ALLQR_CAP_SCOPING.md` §2 (the candidate statement of B).
Tree greps (whole pilot tree, *.md):
- "129/256" / "33/64" (B's realised ratio values): hits **only**
  in CHECKPOINT.md lines 307651+ — i.e. only in the Cycle
  1022–1024 synthesis sections themselves. No earlier pilot file
  states B's ratio values.
- "NR-factor / NR factor": pre-Cycle-1021 hits in
  lens1/CYCLE5, CYCLE12, CYCLE22/23 (β-prime line) and
  wild/CYCLE11–13 files — generic uses of the phrase; the
  "3/4 / ratio" grep over CYCLE5_FINDINGS and
  wild/CYCLE11_FINDINGS returned no hits, and CYCLE12's ratio
  material is its per-shift table (below). None states A.

### 1.3 Open web (third)

Four `browser.search` queries, run 2026-11-28:
1. "Erdos-Straus Dahan shift 7 (n+7)/4 non-residue prime factor
   spectral margin budget" — top hits: Dahan Paper I (arXiv /
   Zenodo), Ionascu–Wilson 2010. Nothing on a ratio bound.
2. "subset product counts energy identity roots of unity filter
   quadratic residues mod 7 Erdos-Straus" — hits: Ionascu–
   Wilson, a 2021 INTEGERS note, the 2025 verification paper
   (Salez-filter line), reference pages. No subset-product
   energy identity.
3. ""Erdos-Straus" Dahan "Hypothesis T" transversal spectral
   positivity shift 7" — hits: Dahan Papers I and II themselves,
   and the BLLM Zenodo bundle (explicit Vaughan constant
   c₁ > 0.67916; Dahan sieve constants 0.065/0.0943; a Type II
   sieve-sum asymptotic). Constants and bounds only; no shift-7
   pattern statement.
4. ""sum of squares" subset sums cyclic group of order 6
   identity "4^k" character sum energy" — no relevant hit.
Search limits, stated exactly: open web and arXiv only, via a
general web search engine; **no MathSciNet, no zbMATH**; no
MathOverflow / Math StackExchange internal search; the BLLM and
Trybushnyi full texts were not re-read line-by-line (their
objects — explicit exceptional-set constants, a 3/4-exponent
bound — are different categories from both audited statements,
as established in the Cycle 36/37 audits).

## 2. Statement A — evidence trail and verdict

**What the primary text contains (near-misses, named):**

1. **Paper II, Thm 2.9(b) (§2.4)** — at c = 7 (n > 7), both
   branches of the divisor criterion fail **iff every prime
   factor of K₇ is ≡ 1, 2, or 4 (mod 7)**. Contrapositive: if
   K₇ has an NR prime factor, shift c = 7 **succeeds** on both
   branches. This holds for **every** prime n ≡ 1 (mod 24),
   with no condition on (n/7) — in scope it is *stronger* than
   A's hypothesis class. Thm 2.9(c) is the (n/7) = −1 corollary.
2. **Paper II, §9.4(d) bullet (line 6635)** — "at p = 7
   (U₀ = 2), D(2) mod 7 = {4, 1, 2} = G⁺₇, so ω_{Q−}(K₇) ≥ 1
   forces −1 mod 7 ∈ D(K₇)". By Thm 9.4 (§9.2: μ̃_c(g) > 0 iff
   g ∈ D(rad K_c)), this gives **μ̃₇(−1) > 0, i.e. margin(n,7)
   > 0**, whenever K₇ has an NR prime factor — again for all n,
   including (n/7) = +1. This is the positivity (qualitative)
   form of A's content, and it is Dahan's. (This is also the
   passage the Cycle 12 P7 gate used for the (n/7) = −1 case.)
3. **Paper I, Thm 4.8 / Thm 4.15** — the complementary side:
   the all-QR class is exactly where both branches are
   obstructed. Qualitative; no spectral quantity.

**What the primary text does not contain:** any bound on the
pilot's ΦS or on the ratio ΦS/(2m), at p = 7 or at any shift.
Every "3/4" in Paper II was read in context: line 360 (a
sifting density), lines 2778–3386 (container estimates),
**lines 6515/6524 and 7307 — the factor bound |(1+χ(q))/2|² ≤
3/4 for Re χ(q) ≤ 1/2, giving the character-value decay
|μ̂_p(χ)| ≲ 2·(3/4)^{R_p(χ)} and the sufficient condition
((p−3)/2)·2(3/4)^R < 1 for μ̃_p(−1) > 0** — a bound on
individual character values, summed crudely; it is not a bound
on the total spectral mass ΦS = Σ_χ μ̂̃_p(χ), and it is never
evaluated at p = 7. Line 8134 is a probability remark.

**Trivial-corollary test (required by the tasking):** A does
**not** follow trivially from any located primary result.
Thm 2.9(b) and the §9.4(d) bullet conclude success / μ̃₇(−1) >
0 — a *single* character-sum positivity. A concludes
Σ_g c_g² ≤ 4^{k−1} (at m = 1), a bound on the *whole*
subset-product distribution. Passing from the former to the
latter requires the full Z/6 filter evaluation with the
a-table (4,3,1,0,1,3), the t = 3 killing, the joint
A₁ + A₂ ≤ 4^{k−1} bound using two distinguished indices, and
the subgroup step m = 1 — i.e. essentially the whole of
Cycle 37's (L2) argument (~1 page of exact finite Fourier
analysis), re-run under the weakened hypothesis. That is a
real derivation, not a corollary step. (Conversely, A does
imply the §9.4(d) positivity at p = 7 for its class, via the
pilot's Cycle 2 budget lemma: ratio ≤ 3/4 < 1 with −1 ∈ H
gives margin ≥ 2m − ΦS > 0.)

**Pilot corpus:** A is not a restatement of a filed known
result. Its parent, (N7-T)'s ratio bound R ≤ 4^{k−1} for
(n/7) = −1 primes, is the pilot's own Cycle 37 result
(`cycle37/n7/PROOF_ATTEMPT.md`, (L2)); Cycle 4's lemma is the
k ≤ 3, (n/7) = −1 case; Cycle 12's sup-ratio table records
sup ΦS/(2m) = 3/4 at p = 7 for **genuine** configurations at
k ≤ 3 (genuine = NR-containing, the −1-side class). No corpus
file before Cycle 1021 states the ratio bound for the
(n/7) = +1, NR-factor class at general k.

**Verdict — Statement A: NOT-FOUND-IN-SEARCH-WITH-LIMITS.**
With the binding qualification the parent must carry into any
outward wording: A's *qualitative shadow* — NR factor of K₇ ⇒
shift 7 succeeds, and μ̃₇(−1) > 0 — **is** in the primary text
(Paper II Thm 2.9(b) contrapositive; §9.4(d) bullet), for all
(n/7) signs. What was not found anywhere is the quantitative
ratio cap ΦS/(2m) ≤ 3/4 in the pilot's ΦS normalisation.
Claiming "the NR-factor condition at shift 7" itself as new
would repeat the Cycle 12 error; claiming the ratio bound is
the only defensible novelty scope, at the limits in §4.

## 3. Statement B — evidence trail and verdict

**What the primary text contains (near-misses, named):**

1. **Paper I, Thm 4.15 + §6 item (12)** — the all-QR class is
   characterised and counted: K₇ = 4f(U,V) with f the
   principal form of discriminant −7; every prime factor of
   K₇ a residue mod 7 forces (n/7) = +1 and obstructs both
   branches; the class has ≍ N(log N)^{−3/2} primes, counted
   directly to 10⁷. This is about *which primes* are in the
   class and *that* the divisor criterion fails there. It
   computes no subset-product count, no R, no energy.
2. **Paper II, Thm 2.9(b)** — the same class as the failure
   side of the iff. Qualitative.
3. **Paper II, eq. (129) (Thm 9.4(a))** — an exact identity,
   but for the encounter count R_c(K) = #{(d,e) : d,e | K,
   d + e ≡ 0 (mod c)}, a different object from R = Σ_g c_g².
   **Paper II, eq. (154) (§9.4(d))** — the Parseval parity
   identity splitting Σ_χ |μ̂_p(χ)|² by character parity in
   terms of μ̃_p(1) and μ̃_p(−1); μ̃_p(1) is bounded below
   (≥ |supp μ_p|^{−1}) but **never evaluated in closed form**
   at any shift, and not at p = 7 for all-QR patterns.
   Σ_g c_g² = 4^k·μ̃₇(1), so B's identity is exactly such an
   evaluation; it is not in the text.
4. **No Z/3 or halved-log argument exists in either paper.**
   Paper II's p=7 character machinery works on the full Z/6
   log group (eq. (128) and the §9.4 analysis); the reduction
   of the all-even case to subset sums over Z/3 (the QR
   subgroup {1,2,4} ≅ Z/3) is performed nowhere. Paper I has
   no character-sum pattern analysis at all (§1.1).

**Trivial-corollary test:** B does not follow trivially from
any located primary result. The only exact identities in the
primary text at this terrain are (128), (129), (154); none
evaluates Σ_g c_g², and specialising them to all-even patterns
still leaves the Z/3 filter evaluation — the content of B's
proof — entirely undone. Derivation length from the nearest
primary material (Thm 9.4's setup): the full halving
identification plus the Z/3 filter computation, i.e. the
proof as filed (~2 pages with its Rule 2 scan). Not a
corollary step.

**Pilot corpus:** B is not a restatement of a filed known
result — but the corpus holds **agreeing finite data**, which
must be on the record: Cycle 4's enumeration
(`lens1/CYCLE4_FINDINGS.md`, machine enumeration) lists the
all-QR triples containing residue 2 with R ≥ 22 —
{1,1,2}:32, {1,2,2}:24, {1,2,4}:24, {2,2,2}:22, {2,2,4}:22,
{2,4,4}:22 — and the R = 6 pairs (2,2), (2,4). B's identity
reproduces every one of these values exactly (e.g. {1,2,4}:
logs (0,2,4), z = 1, 3R = 64 + 8 = 72, R = 24; {1,1,2}:
z = 2, 3R = 64 + 32 = 96, R = 32). Cycle 4 stated **no closed
form** for these values and no all-QR ratio cap; its lemma
covers only the (n/7) = −1 genuine case, where all-QR
patterns cannot occur (its Step (b)). The first closed-form
statement in the corpus is Cycle 1023's candidate
(`cycle1023/theory/ALLQR_CAP_SCOPING.md` §2), proved in
Cycle 1024. So internally B is a closed form *for data the
pilot has held since Cycle 4*, at k ≤ 3 — the identity and
the all-k cap are the new content, not the values.

**Verdict — Statement B: NOT-FOUND-IN-SEARCH-WITH-LIMITS.**
No near-miss in the primary text reaches the statement: the
class is Dahan's (Paper I Thm 4.15; Paper II Thm 2.9(b)), the
identity and the cap are not stated, implied, or trivially
derivable from anything located, in either paper, the corpus,
or the web layer — at the limits in §4.

## 4. Limits (stated, not omitted)

(a) Both Dahan papers were searched over their pdftotext
extractions. Formula-dense passages could in principle hide a
remark that term search missed. Mitigation, stated exactly:
the complete "K7" and "mod 7" hit lists in Paper II are short
(6 and 7 hits) and every hit was read in full context, as were
§2.4, §9.2, §9.4, §9.5 entire; Paper I's c=7 material (§4.2,
§6(12)) was read entire. A p=7 pattern result would have to
live in one of those passages to exist in either paper.
(b) Vaughan 1970 was **not** re-read in the original (body
paywalled; Cycle 37 closed its citation and scope: an
asymptotic exceptional-set count bound, 1970 — it predates
the ΦS framework by 56 years and contains neither audited
object's definitions; the category argument is Cycle 37's
§2.3, carried here, not re-derived).
(c) No MathSciNet / zbMATH search; no MathOverflow / MSE
internal search; the web layer is the four targeted searches
of §1.3. Database coverage was not obtained and is not
claimed.
(d) The wider Erdős–Straus literature beyond Dahan (Xu,
Lopez, Trybushnyi, BLLM full texts) was not re-read
line-by-line for this audit; their objects are established
(Cycle 36/37 audits + §1.3) to be different categories
(fixed-slice failure lists, congruence systems, exponent
bounds, explicit constants), none of which defines ΦS or a
subset-product energy at p = 7.
(e) This audit covers Statements A and B exactly as filed in
§0. It does not audit (N7-T) itself, (N7+-REMAIN), or any
other pilot result.

## 5. Verdicts, collected

- **Statement A — (N7+-QR) clause 1 (ratio ≤ 3/4 for
  (n/7) = +1 primes whose K₇ has an NR factor):**
  **NOT-FOUND-IN-SEARCH-WITH-LIMITS** — with the §2
  qualification: the qualitative NR-factor ⇒ success /
  μ̃₇(−1) > 0 content is FOUND-IN-PRIMARY (Dahan Paper II,
  Thm 2.9(b) and §9.4(d), extraction lines 944 and 6635–6637)
  and must never be claimed as new; the quantitative ratio
  cap was not found in any text read.
- **Statement B — the all-QR identity 3R = 4^k + 2·4^z and
  its cap:** **NOT-FOUND-IN-SEARCH-WITH-LIMITS** — the
  all-QR class itself is Dahan's (Paper I Thm 4.15; Paper II
  Thm 2.9(b)); the identity and cap were not found in any
  text read, and are not trivial corollaries of any located
  result (§3). Internally, the identity's k ≤ 3 values were
  already in the pilot's Cycle 4 enumeration data, without a
  closed form (§3).

fidelity: signed by the novelty-audit agent (non-author
checker for both audited results), definitions at
cycle1022/theory/N7QR_PROOF.md §0, cycle1024/theory/
ALLQR_CAP_PROOF.md §0, lens1/CYCLE2_LEMMA.md §§0, 3;
primary texts at sources/dahan2611.txt (Paper II,
arXiv:2611.08717v1) and sources/dahan2608.txt (Paper I,
arXiv:2608.24035v2), sections as itemised in §1.1.
