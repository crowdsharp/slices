import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Classical RK4 real stability interval `[-C, 0]`: `∀ z ∈ [-C, 0], |1 + z + z^2/2 + z^3/6 + z^4/24| ≤ 1` (`C ≈ 2.78529`). -/
def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ z : ℝ, -C ≤ z → z ≤ 0 →
    |1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24| ≤ 1

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (278529356/100000000 : ℝ) := by
  refine ⟨by norm_num,?_⟩
  intro z hlo hhi
  let u := -z
  let c := (278529356/100000000:ℝ)
  have hu : 0≤u := by dsimp [u]; linarith
  have huc : u≤c := by dsimp [u,c]; linarith
  have hremainder : 0 ≤ u^2+(c-4)*u+(c^2-4*c+12) := by
    dsimp [c]
    nlinarith only [sq_nonneg (u+((278529356/100000000:ℝ)-4)/2)]
  have hproduct := mul_nonneg (sub_nonneg.mpr huc) hremainder
  have hq : u^3-4*u^2+12*u-24 ≤ 0 := by
    have hc : c^3-4*c^2+12*c-24 ≤ 0 := by norm_num [c]
    nlinarith only [hproduct,hc]
  have hup := mul_nonpos_of_nonneg_of_nonpos hu hq
  have hlo' := sq_nonneg (u^2-2*u)
  have hlo'' := sq_nonneg (u-3/2)
  apply abs_le.mpr
  dsimp [u] at hup hlo' hlo''
  exact ⟨by nlinarith only [hlo',hlo''],by nlinarith only [hup]⟩
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
