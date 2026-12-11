import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Every Goldfeld Local Prime Factor Is Strictly Positive (2√p < p + 1 for All p ≥ 2) (`lemma-goldfeld-local-euler-factor-positive`):
    Proves by (√p − 1)² > 0 that 1 − 2√p/(p + 1) > 0 for every prime p ≥ 2, keeping Goldfeld's product strictly positive. -/
def lemma_goldfeld_local_euler_factor_positive_spec : Prop :=
  ∀ (p : ℕ), 2 ≤ p → 2 * Real.sqrt (p : ℝ) < (p : ℝ) + 1

theorem target_lemma : lemma_goldfeld_local_euler_factor_positive_spec := by
  intro p hp
  have hr : (2:ℝ) ≤ p := by exact_mod_cast hp
  have h : Real.sqrt (p : ℝ) < ((p:ℝ)+1)/2 :=
    (Real.sqrt_lt' (by positivity)).2 (by nlinarith only [hr,sq_nonneg ((p:ℝ)-2)])
  linarith only [h]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
