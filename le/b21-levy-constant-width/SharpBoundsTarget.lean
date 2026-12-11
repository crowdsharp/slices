import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B21LevyConstantWidthBound (W : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B21LevyConstantWidthBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/le/b21-levy-constant-width/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Lévy's constant `π² / (12 * log 2)` lies in a certified
    rational interval `[lo, hi]` (`lo, hi : ℚ`) of width `(hi : ℝ) - (lo : ℝ) ≤ W`. -/
def B21LevyConstantWidthBound (W : ℝ) : Prop :=
  ∃ (lo hi : ℚ),
    (lo : ℝ) ≤ Real.pi ^ 2 / (12 * Real.log 2) ∧
    Real.pi ^ 2 / (12 * Real.log 2) ≤ (hi : ℝ) ∧
    (hi : ℝ) - (lo : ℝ) ≤ W

private theorem log_bracket_of_series (q l u : ℝ) (hq : 1 ≤ q)
    (hlo : l ≤ 2*∑ j ∈ Finset.range 16, ((q-1)/(q+1))^(2*j+1)/(2*j+1))
    (hhi : 2*((∑ j ∈ Finset.range 16, ((q-1)/(q+1))^(2*j+1)/(2*j+1)) +
      ((q-1)/(q+1))^33/(1-((q-1)/(q+1))^2)) ≤ u) :
    l ≤ Real.log q ∧ Real.log q ≤ u := by
  let z := (q-1)/(q+1)
  have hden : 0 < q+1 := by linarith
  have h0 : 0 ≤ z := div_nonneg (by linarith) hden.le
  have h1 : z < 1 := (div_lt_iff₀ hden).2 (by linarith)
  have heq : (1+z)/(1-z) = q := by
    have hj : 1-z ≠ 0 := by linarith
    apply (div_eq_iff hj).2
    dsimp only [z]
    field_simp [hden.ne']
    ring
  have hl := Real.sum_range_le_log_div h0 h1 16
  have hu := Real.log_div_le_sum_range_add h0 h1 16
  rw [heq] at hl hu
  constructor <;> linarith only [hl, hu, hlo, hhi]

private theorem log_two_bounds : (0.693147180559945 : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ (0.693147180559946 : ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem target_bound : B21LevyConstantWidthBound (1/1000000000000) := by
  have hden : 0 < 12 * Real.log 2 := by linarith only [log_two_bounds.1]
  have hπl : (3.14159265358979323846 : ℝ)^2 ≤ Real.pi^2 :=
    pow_le_pow_left₀ (by norm_num) Real.pi_gt_d20.le 2
  have hπu : Real.pi^2 ≤ (3.14159265358979323847 : ℝ)^2 :=
    pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2
  refine ⟨1.186569110415,1.186569110416, ?_, ?_, by norm_num⟩
  · apply (le_div_iff₀ hden).2
    norm_num
    linarith only [hπl,log_two_bounds.2]
  · apply (div_le_iff₀ hden).2
    norm_num
    linarith only [hπu,log_two_bounds.1]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
