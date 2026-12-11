/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0272_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0272_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0272-agrawal-cyclotomic-primality-conject`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0272-agrawal-cyclotomic-primality-conject/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
  CrowdSharp Wildcard Donor `weighted-product-and-difference-telescopes` (verified_donor, reused 6x)
  Summary: Weighted product and second-difference sums over arbitrary natural ranges
  Origin : lemma `lemma-w11-s0c-0095-dirichlet-divisor` by @albenweeks
-/
/- @donor: weighted-product-and-difference-telescopes | Weighted product and second-difference sums over arbitrary natural ranges -/
section CrowdSharpDonor

theorem crowdsharp_weighted_product_telescope (N : ℕ) (A B : ℕ → ℝ) (a b : ℝ) :
    (∑ j ∈ Finset.range N, (a * ((A (j + 1) - A j) * B (j + 1) +
      A j * (B (j + 1) - B j)) + b * (A (j + 1) - A j))) =
    a * (A N * B N - A 0 * B 0) + b * (A N - A 0) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem crowdsharp_weighted_second_difference_telescope (N : ℕ) (f : ℕ → ℝ) (a b : ℝ) :
    (∑ j ∈ Finset.range N, (a * (f (j + 2) - 2 * f (j + 1) + f j) +
      b * (f (j + 1) - f j))) =
    a * ((f (N + 1) - f N) - (f 1 - f 0)) + b * (f N - f 0) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

example :
    (∑ j ∈ Finset.range 2, ((3 : ℝ) * ((j + 2 : ℕ) - 2 * ((j + 1 : ℕ) : ℝ) + j) +
      5 * (((j + 1 : ℕ) : ℝ) - j))) = 3 * ((3 - 2) - (1 - 0)) + 5 * (2 - 0) := by
  simpa only [show (2 : ℕ) + 1 = 3 from rfl, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using
    crowdsharp_weighted_second_difference_telescope 2 (fun n => (n : ℝ)) 3 5

end CrowdSharpDonor
/- @end_donor -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0272-agrawal-cyclotomic-primality-conject`) feeding `summit-agrawal-cyclotomic-primality-conjecture` (Agrawal's Cyclotomic Primality Conjecture ((X − 1)^n ≡ X^n − 1 (mod n, X^r − 1) Characterizes Primes)):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (27, 8)) -/
def w12_s0d_0272_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((27 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (8 : ℝ) * (f (j + 1) - f j))) =
      (27 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (8 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0272_spec := by
  intro N f
  exact crowdsharp_weighted_second_difference_telescope N f 27 8

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
