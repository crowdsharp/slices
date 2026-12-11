import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bs/b81-bsc-capacity-p14/ (exclude .lake/) -/


namespace SharpBounds

/-- Shannon BSC capacity at `p = 1/4`: `1 + (1/4)*(log (1/4) / log 2) + (3/4)*(log (3/4) / log 2) ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let cap : ℝ := 1 + (1 / 4) * (Real.log (1 / 4) / Real.log 2) + (3 / 4) * (Real.log (3 / 4) / Real.log 2)
  (∑ j ∈ Finset.range 16, (1 : ℕ)) = 16 ∧
  (C ≤ cap)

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

private theorem logThree_scaled : (405465108108/1000000000000:ℝ) ≤ Real.log (3/2) ∧
    Real.log (3/2) ≤ (405465108109/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logThree : (1098612288666/1000000000000:ℝ) ≤ Real.log (3/1) ∧
    Real.log (3/1) ≤ (1098612288671/1000000000000:ℝ) := by
  rw [show (3/1:ℝ) = 2^1*(3/2) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logThree_scaled.1,log_two_bounds.1]
  · linarith only [logThree_scaled.2,log_two_bounds.2]

private theorem capacityQuarter :
    (0.18872187553:ℝ) ≤
      1 + ((1/4:ℝ)*Real.log (1/4)+(3/4:ℝ)*Real.log (3/4))/Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have h1 : Real.log (1/4 : ℝ) = -(2 * Real.log 2) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, h4, zero_sub]
  have h3 : Real.log (3/4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), h4]
  rw [h1,h3]
  have hlow : (0.18872187553-1:ℝ) ≤
      ((1/4:ℝ)*-(2*Real.log 2)+(3/4:ℝ)*(Real.log 3-2*Real.log 2))/Real.log 2 := by
    apply (le_div_iff₀ hlog).2
    have hl := logThree.1
    rw [div_one] at hl
    linarith only [hl,log_two_bounds.2]
  linarith only [hlow]

theorem target_bound : target_pred (0.18872187553) := by
  refine ⟨by simp,?_⟩
  simpa only [mul_div_assoc,add_div,add_assoc] using capacityQuarter

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
