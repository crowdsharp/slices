import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/le/b74-lebesgue-const-cheb-n2/ (exclude .lake/) -/


namespace SharpBounds

/-- Lebesgue constant for 2 Chebyshev nodes `±1/√2` on `[-1, 1]`: `|L₀(x)| + |L₁(x)| ≤ C` (`√2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
    |(x + 1 / Real.sqrt 2) / Real.sqrt 2| + |(x - 1 / Real.sqrt 2) / Real.sqrt 2| ≤ C

theorem target_bound : target_pred (14142135623731/10000000000000) := by
  intro x hl hu
  let r := Real.sqrt 2
  let s := (1:ℝ)/r
  have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hrs : r^2=2 := Real.sq_sqrt (by norm_num)
  have hr1 : 1≤r := Real.le_sqrt_of_sq_le (by norm_num)
  have h0 : 0 ≤ s := div_nonneg (by norm_num) hr.le
  have h1 : s≤1 := (div_le_iff₀ hr).2 (by simpa only [one_mul] using hr1)
  change |(x+s)/r|+|(x-s)/r| ≤ _
  rw [abs_div,abs_div,abs_of_nonneg hr.le,← add_div]
  have hb : |x+s|+|x-s| ≤ 2 := by
    rcases le_total 0 (x+s) with h|h <;> rcases le_total 0 (x-s) with h'|h'
    · rw [abs_of_nonneg h,abs_of_nonneg h']; linarith only [hu]
    · rw [abs_of_nonneg h,abs_of_nonpos h']; linarith only [h1]
    · rw [abs_of_nonpos h,abs_of_nonneg h']; linarith only [h0]
    · rw [abs_of_nonpos h,abs_of_nonpos h']; linarith only [hl]
  have he : 2/r=r := (div_eq_iff hr.ne').2 (by nlinarith only [hrs])
  refine (div_le_div_of_nonneg_right hb hr.le).trans ?_
  rw [he]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
