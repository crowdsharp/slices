/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w6/w6-schur-cubic-abc-coeff/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Sharp Schur Degree-3 Coefficient in a³ + b³ + c³ + C · abc ≥ ∑_{sym} a²b (C = 3) (`w6-schur-cubic-abc-coeff`):
    Smallest constant C = 3 making a³ + b³ + c³ + C abc ≥ ∑_{sym} a²b hold on ℝ_{≥0}³ (attained at a = b = c = 1). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c →
    a ^ 2 * b + a ^ 2 * c + b ^ 2 * a + b ^ 2 * c + c ^ 2 * a + c ^ 2 * b ≤
      a ^ 3 + b ^ 3 + c ^ 3 + C * a * b * c

private theorem ordered_schur (a b c : ℝ) (hc : 0≤c) (hcb : c≤b) (hba : b≤a) :
    0 ≤ (a-b)*(a*(a-c)-b*(b-c)) + c*(a-c)*(b-c) := by
  have hca := hcb.trans hba
  have h : a*(a-c)-b*(b-c) = (a-b)*(a+b-c) := by ring
  rw [h]
  have hsum : 0 ≤ a+b-c := by linarith only [hc,hcb,hba]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hba) (mul_nonneg (sub_nonneg.mpr hba) hsum))
    (mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hca)) (sub_nonneg.mpr hcb))

private theorem schur_nonnegative (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    0 ≤ a*(a-b)*(a-c) + b*(b-c)*(b-a) + c*(c-a)*(c-b) := by
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · nlinarith only [ordered_schur c b a ha hab hbc]
    · by_cases hac : a ≤ c
      · nlinarith only [ordered_schur b c a ha hac (le_of_not_ge hbc)]
      · nlinarith only [ordered_schur b a c hc (le_of_not_ge hac) hab]
  · by_cases hac : a ≤ c
    · nlinarith only [ordered_schur c a b hb (le_of_not_ge hab) hac]
    · by_cases hbc : b ≤ c
      · nlinarith only [ordered_schur a c b hb hbc (le_of_not_ge hac)]
      · nlinarith only [ordered_schur a b c hc (le_of_not_ge hbc) (le_of_not_ge hab)]

theorem target_bound : target_pred (3) := by
  refine ⟨by norm_num, fun a b c ha hb hc => ?_⟩
  nlinarith only [schur_nonnegative a b c ha hb hc]

end SharpBounds

#print axioms SharpBounds.target_bound
