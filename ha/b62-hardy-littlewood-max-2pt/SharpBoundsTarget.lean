import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- 2-point discrete Hardy–Littlewood maximal L² bound (`C = 5/4`, benchmark `2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    (max a ((a + b) / 2)) ^ 2 + (max b ((a + b) / 2)) ^ 2 ≤ C * (a ^ 2 + b ^ 2)

end SharpBounds

namespace SharpBounds
private theorem larger_and_mean (x y : ℝ) :
    x^2 + ((x+y)/2)^2 ≤ (130901699437495/100000000000000:ℝ)*(x^2+y^2) := by
  let u := (130901699437495/100000000000000:ℝ)-5/4
  let v := (130901699437495/100000000000000:ℝ)-1/4
  have hu : 0<u := by norm_num [u]
  have hd : 0≤u*v-1/16 := by norm_num [u,v]
  refine le_of_mul_le_mul_left ?_ hu
  have hs := sq_nonneg (u*x-y/4)
  have hp := mul_nonneg hd (sq_nonneg y)
  dsimp [u,v] at hs hp ⊢
  nlinarith only [hs,hp]

theorem target_bound : target_pred (130901699437495/100000000000000 : ℝ) := by
  refine ⟨by norm_num,?_⟩
  intro a b ha hb
  rcases le_total a b with hab|hba
  · rw [max_eq_right (by linarith : a≤(a+b)/2),max_eq_left (by linarith : (a+b)/2≤b)]
    simpa only [add_comm] using larger_and_mean b a
  · rw [max_eq_left (by linarith : (a+b)/2≤a),max_eq_right (by linarith : b≤(a+b)/2)]
    exact larger_and_mean a b
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
