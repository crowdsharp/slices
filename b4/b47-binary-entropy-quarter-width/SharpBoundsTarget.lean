module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bi/b47-binary-entropy-quarter-width/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: rational enclosure of width `≤ C` around the binary entropy
    `H₂(1/4) = 2 - (3 / 4) * (Real.log 3 / Real.log 2) ≈ 0.811278124459`. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧
  ∃ q : ℚ, |(2 - (3 / 4 : ℝ) * (Real.log 3 / Real.log 2)) - (q : ℝ)| ≤ C

theorem target_bound : target_pred (1 / 1000) := by
  unfold target_pred
  refine ⟨by norm_num,811278124459/10^12,?_⟩

  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2L := Real.sum_range_le_log_div (show (0:ℝ) ≤ 1/3 by norm_num) (show (1/3:ℝ)<1 by norm_num) 32
  have h2U := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ 1/3 by norm_num) (show (1/3:ℝ)<1 by norm_num) 32
  have h3L := Real.sum_range_le_log_div (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ)<1 by norm_num) 32
  have h3U := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ)<1 by norm_num) 32
  rw [show (1+1/3)/(1-1/3:ℝ) = 2 by norm_num] at h2L h2U
  rw [show (1+1/2)/(1-1/2:ℝ) = 3 by norm_num] at h3L h3U
  norm_num [Finset.sum_range_succ] at h2L h2U h3L h3U
  have hl : (1584962500721156/10^15:ℝ) ≤ Real.log 3 / Real.log 2 :=
    (le_div_iff₀ lp).mpr (by linarith only [h2U,h3L])
  have hu : Real.log 3 / Real.log 2 ≤ (1584962500721157/10^15:ℝ) :=
    (div_le_iff₀ lp).mpr (by linarith only [h2L,h3U])

  norm_num
  apply abs_le.mpr
  constructor <;> linarith only [hl,hu]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
