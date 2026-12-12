import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Hellinger vs. Total Variation Equivalence Frontier (c₁, c₂) -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  0 < c1 ∧ 0 < c2 ∧ ∀ p q : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
    let H2 := (Real.sqrt p - Real.sqrt q) ^ 2 + (Real.sqrt (1 - p) - Real.sqrt (1 - q)) ^ 2
    (p - q) ^ 2 ≤ c1 * H2 ∧ H2 ≤ c2 * |p - q|

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

private theorem root_diff_sq_le_abs {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (Real.sqrt p - Real.sqrt q)^2 ≤ |p - q| := by
  have hpp := Real.sq_sqrt hp
  have hqq := Real.sq_sqrt hq
  rcases le_total q p with h | h
  · have h' := Real.sqrt_le_sqrt h
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [hpp,hqq,mul_nonneg (Real.sqrt_nonneg q) (sub_nonneg.mpr h')]
  · have h' := Real.sqrt_le_sqrt h
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [hpp,hqq,mul_nonneg (Real.sqrt_nonneg p) (sub_nonneg.mpr h')]

theorem target_point : pareto_pred (1:ℝ) (2:ℝ) := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro p q hp hp' hq hq'
  dsimp only
  let a := Real.sqrt p
  let b := Real.sqrt q
  let c := Real.sqrt (1-p)
  let d := Real.sqrt (1-q)
  have ha : a^2 = p := Real.sq_sqrt hp
  have hb : b^2 = q := Real.sq_sqrt hq
  have hc : c^2 = 1-p := Real.sq_sqrt (sub_nonneg.mpr hp')
  have hd : d^2 = 1-q := Real.sq_sqrt (sub_nonneg.mpr hq')
  constructor
  · change (p-q)^2 ≤ 1*((a-b)^2+(c-d)^2)
    have hsum : (a+b)^2+(c+d)^2 ≤ 4 := by
      nlinarith only [ha,hb,hc,hd,sq_nonneg (a-b),sq_nonneg (c-d)]
    have hprod := mul_le_mul_of_nonneg_left hsum
      (add_nonneg (sq_nonneg (a-b)) (sq_nonneg (c-d)))
    have hcs : ((a^2-b^2)-(c^2-d^2))^2 ≤ ((a-b)^2+(c-d)^2)*((a+b)^2+(c+d)^2) := by
      calc
        _ = ((a-b)^2+(c-d)^2)*((a+b)^2+(c+d)^2) -
              ((a-b)*(c+d)+(c-d)*(a+b))^2 := by ring
        _ ≤ _ := sub_le_self _ (sq_nonneg _)
    rw [ha,hb,hc,hd] at hcs
    linarith only [hcs.trans hprod]
  · change (a-b)^2+(c-d)^2 ≤ 2*|p-q|
    have h := root_diff_sq_le_abs (sub_nonneg.mpr hp') (sub_nonneg.mpr hq')
    rw [show (1-p)-(1-q) = -(p-q) by ring, abs_neg] at h
    linarith only [root_diff_sq_le_abs hp hq,h]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
