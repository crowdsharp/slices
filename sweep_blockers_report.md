# CrowdSharp sweep blockers

## Live catalog sweep, 2026-12-04 (50 constants)

34 solved and verified, 16 skipped. The live sort preserves catalog order within each hardness rank. [CrowdSharp live catalog](https://crowdsharp.org/api/constants)

### b23-erdos-straus-prime-reduction (H01)

- category: `TOO_HARD_FOR_BUDGET`
- exact_blocker: The cached builds reached the wall-clock cap before Lean verified the rational transport step: a solution at p must become a solution at p*k by multiplying each of its three denominators by k.
- reusable_unlock: None identified in this batch.
- [Locked spec](https://crowdsharp.org/challenges/spec_b23_erdos_straus_prime_reduction.lean)

### b21-prime-zeta-p3-width (H02)

- category: `SPEC_ISSUE`
- exact_blocker: The interval endpoints have type ℝ, so taking both endpoints equal to the exact expression proves W = 0 without a numerical enclosure. The locked predicate needs rational endpoints to enforce the stated certificate.
- reusable_unlock: `b21-prime-zeta-p2-width`, `b21-levy-constant-width`, `catalan-constant-g-width`
- [Locked spec](https://crowdsharp.org/challenges/spec_b21_prime_zeta_p3_width.lean)

### b22-abundant-smallest-odd-945 (H02)

- category: `TOO_HARD_FOR_BUDGET`
- exact_blocker: The minimum requires `∀ m < 945, Odd m → (∑ d ∈ m.divisors, d) ≤ 2*m`. This was a preflight skip because the straightforward candidate enumerates hundreds of divisor sums and a compact exact sigma certificate was unavailable.
- reusable_unlock: None identified in this batch.
- [Locked spec](https://crowdsharp.org/challenges/spec_b22_abundant_smallest_odd_945.lean)

### b22-divisor-elementary-sqrt (H02)

- category: `MISSING_STRUCTURAL_LEMMA`
- exact_blocker: Needed a cardinal bound pairing each d ∈ n.divisors above Nat.sqrt n with n / d below Nat.sqrt n, using positive n and recovering d from n / d. Mathlib exposes divisor membership and card_divisors_le_self, which do not supply this split bound.
- reusable_unlock: None identified in this batch.
- [Locked spec](https://crowdsharp.org/challenges/spec_b22_divisor_elementary_sqrt.lean)

### b22-totient-elementary-sqrt-lower (H02)

- category: `MISSING_STRUCTURAL_LEMMA`
- exact_blocker: Needed the multiplicative estimate ∀ n : ℕ, 1 ≤ n → n ≤ 2 * n.totient ^ 2. The prime-power argument must account for the single exceptional factor at p = 2.
- reusable_unlock: None identified in this batch.
- [Locked spec](https://crowdsharp.org/challenges/spec_b22_totient_elementary_sqrt_lower.lean)

### b23-van-der-waerden-w3-2-9 (H02)

- category: `TOO_HARD_FOR_BUDGET`
- exact_blocker: A bounded certificate needs `∀ c : Fin 9 → Bool, ∃ a d, 1 ≤ a ∧ 1 ≤ d ∧ a+2*d ≤ 9 ∧` the three colors agree. This was a preflight skip for lack of a symmetry-reduced certificate for the 512 colorings.
- reusable_unlock: None identified in this batch.
- [Locked spec](https://crowdsharp.org/challenges/spec_b23_van_der_waerden_w3_2_9.lean)

### b24-beal-fermat-catalan-10-solutions (H02)

- category: `SPEC_ISSUE`
- exact_blocker: The Finset counts exponent tuples rather than distinct identities. The same identity 1^x + 2^3 = 3^2 gives infinitely many distinct admissible tuples once x ≥ 7, making the maximization unbounded.
- reusable_unlock: None identified in this batch.
- [Locked spec](https://crowdsharp.org/challenges/spec_b24_beal_fermat_catalan_10_solutions.lean)

### bertrand-nagura-ratio (H02)

- category: `MISSING_UPSTREAM_CONSTANT`
- exact_blocker: Needed a formal Nagura interval theorem `∀ x : ℝ, 25 ≤ x → ∃ p : ℕ, p.Prime ∧ x ≤ p ∧ (p : ℝ) ≤ 6/5*x`. Mathlib 4.19.0 provides Bertrand’s factor-two interval; the sharper all-real interval is the numerical input here.
- reusable_unlock: `b21-nagura-bertrand-6-5`
- [Locked spec](https://crowdsharp.org/challenges/spec_bertrand_nagura_ratio.lean)

### b16-explicit-prime-sq-inv-tail (H03)

- category: `MISSING_UPSTREAM_CONSTANT`
- exact_blocker: The desired C = 105/100 bound needs a verified sharp upper estimate for prime counts and effective partial summation down to x = 2. A bound by the full integer tail drops the required logarithmic factor.
- reusable_unlock: `b21-prime-zeta-p2-width`, `b21-prime-zeta-p3-width`
- [Locked spec](https://crowdsharp.org/challenges/spec_b16_explicit_prime_sq_inv_tail.lean)

### b21-elementary-dirichlet-inf-primes-4k3 (H03)

- category: `MISSING_STRUCTURAL_LEMMA`
- exact_blocker: Needed `∀ n : ℕ, n % 4 = 3 → ∃ p, p.Prime ∧ p ∣ n ∧ p % 4 = 3`, then the finite product excludes p ≤ P. `Nat.exists_prime_and_dvd` alone does not control the residue of the returned divisor.
- reusable_unlock: None identified in this batch.
- [Locked spec](https://crowdsharp.org/challenges/spec_b21_elementary_dirichlet_inf_primes_4k3.lean)

### b21-levy-constant-width (H03)

- category: `SPEC_ISSUE`
- exact_blocker: The interval endpoints have type ℝ, so taking both endpoints equal to the exact expression proves W = 0 without a numerical enclosure. The locked predicate needs rational endpoints to enforce the stated certificate.
- reusable_unlock: `b21-prime-zeta-p3-width`, `b21-prime-zeta-p2-width`, `catalan-constant-g-width`
- [Locked spec](https://crowdsharp.org/challenges/spec_b21_levy_constant_width.lean)

### b21-prime-zeta-p2-width (H03)

- category: `SPEC_ISSUE`
- exact_blocker: The interval endpoints have type ℝ, so taking both endpoints equal to the exact expression proves W = 0 without a numerical enclosure. The locked predicate needs rational endpoints to enforce the stated certificate.
- reusable_unlock: `b21-prime-zeta-p3-width`, `b21-levy-constant-width`, `catalan-constant-g-width`
- [Locked spec](https://crowdsharp.org/challenges/spec_b21_prime_zeta_p2_width.lean)

### b22-even-perfect-euclid-euler (H03)

- category: `MISSING_MATHLIB_LEMMA`
- exact_blocker: The pinned Mathlib has Nat.perfect_iff_sum_divisors_eq_two_mul but no checked Euclid–Euler equivalence taking Even n and Nat.Perfect n to the Mersenne-prime representation (and conversely). That structural classification is the locked goal.
- reusable_unlock: `Even-perfect-number counting sublemma for b22-perfect-count-hornfek-wirsing`
- [Locked spec](https://crowdsharp.org/challenges/spec_b22_even_perfect_euclid_euler.lean)

### b23-thin-basis-cassels-lower-2 (H03)

- category: `MISSING_STRUCTURAL_LEMMA`
- exact_blocker: A bound on unordered pair sums gives N+1 ≤ A.card*(A.card+1)/2. The locked finite inequality at the literature constant needs a strengthened capacity bound for initial intervals, including the small-cardinality cases.
- reusable_unlock: `Finite initial-interval capacity sublemma for b23-thin-basis-moser-1464`
- [Locked spec](https://crowdsharp.org/challenges/spec_b23_thin_basis_cassels_lower_2.lean)

### catalan-constant-g-width (H03)

- category: `SPEC_ISSUE`
- exact_blocker: The interval endpoints have type ℝ, so taking both endpoints equal to the exact expression proves W = 0 without a numerical enclosure. The locked predicate needs rational endpoints to enforce the stated certificate.
- reusable_unlock: `b21-prime-zeta-p3-width`, `b21-prime-zeta-p2-width`, `b21-levy-constant-width`
- [Locked spec](https://crowdsharp.org/challenges/spec_catalan_constant_g_width.lean)

### b12-psi-minus-theta-cube-root (H04)

- category: `MISSING_MATHLIB_LEMMA`
- exact_blocker: Needed a certified Chebyshev prime-power tail estimate separating the square contribution `≤ Real.sqrt x` and bounding the remaining powers by `(14262/10000) * x^(1/3)` for every real x ≥ 1. The existing coarse bound on the whole difference has no such separation.
- reusable_unlock: None identified in this batch.
- [Locked spec](https://crowdsharp.org/challenges/spec_b12_psi_minus_theta_cube_root.lean)
