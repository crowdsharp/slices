import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bs/b58-bsc-capacity-p-tenth/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Binary Symmetric Channel Capacity `C_BSC(p) = 1 - H_2(p) ≥ C` at `p = 1/10`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let p : ℝ := (1 : ℝ) / 10
  (∑ j ∈ Finset.range 27, (1 : ℕ)) = 27 ∧
  (C ≤ 1 + (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2)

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

private theorem log_two_checked : (138629436111989/200000000000000) ≤ Real.log 2 ∧ Real.log 2 ≤ (346573590279973/500000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_supp_checked : (223143551314209/1000000000000000) ≤ Real.log (5/4) ∧ Real.log (5/4) ≤ (22314355131421/100000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_inv_complement_checked : (52680257828913/500000000000000) ≤ Real.log (10/9) ∧ Real.log (10/9) ≤ (105360515657827/1000000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem target_bound : target_pred (53100440641/100000000000) := by
  dsimp only [target_pred]
  refine ⟨by norm_num,?_⟩
  have hden : 0 < Real.log 2 := by linarith only [log_two_checked.1]
  have hscale : Real.log (8:ℝ) = 3*Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
    norm_num
  have hp : Real.log ((1:ℝ)/10) = -(3*Real.log 2+Real.log (5/4)) := by
    rw [one_div,Real.log_inv,← hscale,← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hn : Real.log (1-(1:ℝ)/10) = -Real.log (10/9) := by
    rw [show (1:ℝ)-1/10 = ((10/9):ℝ)⁻¹ by norm_num,Real.log_inv]
  have hL : (53100440641/100000000000)-1 ≤ (((1:ℝ)/10)*Real.log ((1:ℝ)/10)+
      (1-(1:ℝ)/10)*Real.log (1-(1:ℝ)/10))/Real.log 2 := by
    apply (le_div_iff₀ hden).2
    rw [hp,hn]
    linarith only [log_two_checked.1,log_two_checked.2,log_supp_checked.2,log_inv_complement_checked.2]
  linarith only [hL]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
