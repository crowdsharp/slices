/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b21-oppermann-rh-gap-criterion/ (exclude .lake/) -/

import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

namespace SharpBounds

/-- Airtight Mathlib-bound spec: if every prime gap satisfies `p_{k+1} - p_k < C * √p_k`
    for `p_k ≥ 11` (`C = 1`), then every interval `(n², n² + n)` and `(n² + n, (n+1)²)`
    contains a prime for `n ≥ 4` (Oppermann's conjecture). -/
def B21OppermannRhGapCriterionBound (C : ℝ) : Prop :=
  C = 1 ∧
  ((∀ k : ℕ, 11 ≤ Nat.nth Nat.Prime k →
      (Nat.nth Nat.Prime (k + 1) : ℝ) - (Nat.nth Nat.Prime k : ℝ) <
        C * Real.sqrt (Nat.nth Nat.Prime k : ℝ)) →
   ∀ n : ℕ, 4 ≤ n →
     (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n ^ 2 + n) ∧
     (∃ q : ℕ, q.Prime ∧ n ^ 2 + n < q ∧ q < (n + 1) ^ 2))

end SharpBounds

private theorem primeBetweenOfSqrtGap
    (hgap : ∀ k : ℕ, 11 ≤ Nat.nth Nat.Prime k →
      (Nat.nth Nat.Prime (k + 1) : ℝ) - (Nat.nth Nat.Prime k : ℝ) <
        Real.sqrt (Nat.nth Nat.Prime k : ℝ))
    {a b : ℕ} (ha : 11 ≤ a) (hwidth : Real.sqrt (a : ℝ) ≤ (b : ℝ) - a) :
    ∃ q : ℕ, q.Prime ∧ a < q ∧ q < b := by
  classical
  have hex : ∃ j : ℕ, a < Nat.nth Nat.Prime j := ⟨a, by
    have h := Nat.add_two_le_nth_prime a
    omega⟩
  let j := Nat.find hex
  have hq : a < Nat.nth Nat.Prime j := Nat.find_spec hex
  have hj : 4 < j := by
    by_contra! h
    have hm := (Nat.nth_le_nth Nat.infinite_setOf_prime).mpr h
    rw [Nat.nth_prime_four_eq_eleven] at hm
    exact (not_le_of_gt hq) (hm.trans ha)
  let k := j - 1
  have hkj : k + 1 = j := by dsimp [k]; omega
  have hp : Nat.nth Nat.Prime k ≤ a := le_of_not_gt
    (Nat.find_min hex (show k < j by dsimp [k]; omega))
  have hp11 : 11 ≤ Nat.nth Nat.Prime k := by
    rw [← Nat.nth_prime_four_eq_eleven]
    exact (Nat.nth_le_nth Nat.infinite_setOf_prime).mpr (by dsimp [k]; omega)
  have hpR : (Nat.nth Nat.Prime k : ℝ) ≤ a := by exact_mod_cast hp
  have hh := hgap k hp11
  rw [hkj] at hh
  have hs := Real.sqrt_le_sqrt hpR
  refine ⟨Nat.nth Nat.Prime j, Nat.prime_nth_prime _, hq, ?_⟩
  exact_mod_cast (show (Nat.nth Nat.Prime j : ℝ) < b by linarith only [hh, hs, hwidth, hpR])

theorem SharpBounds.target_bound : SharpBounds.B21OppermannRhGapCriterionBound (1 : ℝ) := by
  refine ⟨rfl, ?_⟩
  intro hg n hn
  have hg' (k : ℕ) (hk : 11 ≤ Nat.nth Nat.Prime k) :
      (Nat.nth Nat.Prime (k + 1) : ℝ) - (Nat.nth Nat.Prime k : ℝ) <
        Real.sqrt (Nat.nth Nat.Prime k : ℝ) := by
    simpa only [one_mul] using hg k hk
  have hn2 : 16 ≤ n ^ 2 := by simpa [pow_two] using Nat.mul_le_mul hn hn
  constructor
  · apply primeBetweenOfSqrtGap hg' (by omega : 11 ≤ n ^ 2)
    push_cast
    rw [Real.sqrt_sq (Nat.cast_nonneg n)]
    linarith
  · apply primeBetweenOfSqrtGap hg' (by omega : 11 ≤ n ^ 2 + n)
    push_cast
    have hs : Real.sqrt ((n : ℝ)^2 + n) ≤ (n : ℝ) + 1 := by
      have hh : (n : ℝ)^2 + n ≤ ((n : ℝ) + 1)^2 := by
        nlinarith only [Nat.cast_nonneg (α := ℝ) n]
      simpa only [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)] using Real.sqrt_le_sqrt hh
    linarith

#print axioms SharpBounds.target_bound
