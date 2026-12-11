/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-cramer-rao-fisher-information-bound`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-cramer-rao-fisher-information-bound/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Cramér–Rao Information Inequality (Var_θ(T) ≥ (g'(θ))² / I(θ)) (`summit-cramer-rao-fisher-information-bound`):
    Harald Cramér (1946) & C. Radhakrishna Rao (Bull. Calcutta Math. Soc. 1945) proved that under regularity (zero score expectation E_θ[S] = 0 and Cov_θ(T, S) = g'(θ) where S = ∂_θ log p_θ(X)), EVERY estimator T with E_θ[T] = g(θ) has variance Var_θ(T) ≥ (g'(θ))² / E_θ[S²] = (g'(θ))² / I(θ)!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-cramer-rao-fisher-information-bound/`. -/
def target_conjecture : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (p dp T : Ω → ℝ),
    (∀ x : Ω, 0 < p x) →
    (∑ x : Ω, p x = 1) →
    (∑ x : Ω, dp x = 0) →
    let mu : ℝ := ∑ x : Ω, T x * p x
    let gPrime : ℝ := ∑ x : Ω, T x * dp x
    let varT : ℝ := ∑ x : Ω, (T x - mu) ^ 2 * p x
    let fisherI : ℝ := ∑ x : Ω, ((dp x / p x) ^ 2) * p x
    gPrime ^ 2 ≤ varT * fisherI

theorem target_theorem : target_conjecture := by
  intro Ω _ p dp T hp _ hdp
  let mu : ℝ := ∑ x, T x * p x
  let z (x : Ω) := (T x - mu) * dp x
  let a (x : Ω) := (T x - mu) ^ 2 * p x
  let b (x : Ω) := (dp x / p x) ^ 2 * p x
  have hz : ∑ x, z x = ∑ x, T x * dp x := by
    simp only [z, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hdp, mul_zero, sub_zero]
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) Finset.univ
    (fun x _ => show 0 ≤ a x from mul_nonneg (sq_nonneg _) (hp x).le)
    (fun x _ => show 0 ≤ b x from mul_nonneg (sq_nonneg _) (hp x).le)
    (fun x _ => show (z x) ^ 2 ≤ a x * b x from le_of_eq (by
      dsimp only [z, a, b]
      field_simp [(hp x).ne'] <;> ring))
  rw [hz] at h
  exact h

end SharpBounds

#print axioms SharpBounds.target_theorem
