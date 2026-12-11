import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Discrete Wirtinger inequality on `C_6`: for mean-zero `∑ x_i = 0`, Dirichlet energy `≥ C * ∑ x_i^2` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x0 x1 x2 x3 x4 x5 : ℝ, x0 + x1 + x2 + x3 + x4 + x5 = 0 →
    C * (x0^2 + x1^2 + x2^2 + x3^2 + x4^2 + x5^2) ≤
      (x1-x0)^2 + (x2-x1)^2 + (x3-x2)^2 + (x4-x3)^2 + (x5-x4)^2 + (x0-x5)^2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1 : ℝ) := by
  intro x0 x1 x2 x3 x4 x5 h
  let u := x0+x3
  let v := x1+x4
  let w := x2+x5
  have hzero : (u+v+w)^2=0 := by
    have hs : u+v+w=0 := by dsimp [u,v,w]; linarith
    simp [hs]
  have hsos : 0 ≤ u^2+v^2+w^2+((x0-x3)-(x1-x4)+(x2-x5))^2/2 :=
    add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
      (div_nonneg (sq_nonneg _) (by norm_num))
  dsimp [u,v,w] at hsos hzero
  nlinarith only [hsos,hzero]
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
