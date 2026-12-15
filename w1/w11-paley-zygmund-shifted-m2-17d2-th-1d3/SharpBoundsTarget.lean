import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-paley-zygmund-shifted-m2-17d2-th-1d3` — Probability · Shifted Paley–Zygmund Anti-Concentration):
    Shifted Paley–Zygmund Anti-Concentration Floor (θ = 1/3, Second Moment M₂ = 17/2).
    Petrov's (2007) exact shifted Paley–Zygmund lower bound (1−θ)²/(M₂−2θ+θ²) = 8/143 at θ = 1/3, M₂ = 17/2, strictly improving classical Paley–Zygmund (1−θ)²/M₂ = 8/153. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = 1 →
    (∑ i : Fin n, w i * (x i) ^ 2) ≤ ((17 : ℝ) / (2 : ℝ)) →
    C ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin n => ((1 : ℝ) / (3 : ℝ)) < x i), w i)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (8/143 : ℝ) := by
  intro n w x hw hn hmean hmoment
  have term (i : Fin n) :
      (49/2 : ℝ) * (w i * x i) - w i * (x i)^2 - (145/18 : ℝ) * w i ≤
        if (1/3 : ℝ) < x i then (20449/144 : ℝ) * w i else 0 := by
    split_ifs with hi
    · have hs := mul_nonneg (hw i) (sq_nonneg (x i - (49/4 : ℝ)))
      nlinarith only [hs]
    · have hs := mul_nonneg (hw i) (sq_nonneg (x i - (1/3 : ℝ)))
      have ht := mul_nonneg (hw i) (sub_nonneg.mpr (le_of_not_gt hi))
      nlinarith only [hs, ht]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => term i)
  rw [← Finset.sum_filter] at hs
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hn, hmean, mul_one] at hs
  nlinarith only [hs, hmoment]

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ (8/143 : ℝ) := by
  let w : Fin 2 → ℝ := ![135/143, 8/143]
  let x : Fin 2 → ℝ := ![1/3, 49/4]
  have hh := h 2 w x (by intro i; fin_cases i <;> norm_num [w])
    (by norm_num [w, Fin.sum_univ_two]) (by norm_num [w, x, Fin.sum_univ_two])
    (by norm_num [w, x, Fin.sum_univ_two])
  norm_num [Finset.sum_filter, Fin.sum_univ_two, w, x] at hh
  exact hh

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
