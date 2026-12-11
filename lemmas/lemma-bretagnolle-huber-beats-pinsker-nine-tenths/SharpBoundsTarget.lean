import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- High-TV Crossover Lemma (−ln(1 − (9/10)²) = ln(100/19) > 81/50 = 2 (9/10)²) (`lemma-bretagnolle-huber-beats-pinsker-nine-tenths`): Demonstrates explicitly at total variation δ = 9/10 that Bretagnolle–Huber's bound ln(100/19) ≈ 1.66073 strictly dominates Pinsker's quadratic bound 2(9/10)² = 1.62. -/
def lemma_bretagnolle_huber_beats_pinsker_nine_tenths_spec : Prop :=
  (81 : ℝ) / 50 < Real.log (100 / 19)

theorem target_lemma : lemma_bretagnolle_huber_beats_pinsker_nine_tenths_spec := by
  have h := Real.sum_range_le_log_div (x := (81 : ℝ) / 119) (by norm_num) (by norm_num) 20
  have hratio : (1 + (81 : ℝ) / 119) / (1 - (81 : ℝ) / 119) = 100 / 19 := by norm_num
  rw [hratio] at h
  norm_num [Finset.sum_range_succ] at h
  unfold lemma_bretagnolle_huber_beats_pinsker_nine_tenths_spec
  linarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
