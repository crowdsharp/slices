import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Markov Brothers' inequality for quadratics on `[-1, 1]`: if `|a*x^2 + b*x + c| ≤ M` on `[-1, 1]` then `|2*a*x + b| ≤ C * M` (`C = 4`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b c M x : ℝ, 0 ≤ M → -1 ≤ x → x ≤ 1 →
    (∀ t : ℝ, -1 ≤ t → t ≤ 1 → |a * t ^ 2 + b * t + c| ≤ M) →
    |2 * a * x + b| ≤ C * M

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (4 : ℝ) := by
  refine ⟨by norm_num,?_⟩
  intro a b c M x hM hxmin hxmax hf
  have hm := abs_le.mp (hf (-1) (by norm_num) (by norm_num))
  have hz := abs_le.mp (hf 0 (by norm_num) (by norm_num))
  have hp := abs_le.mp (hf 1 (by norm_num) (by norm_num))
  norm_num at hm hz hp
  obtain ⟨hm₁,hm₂⟩ := hm
  obtain ⟨hz₁,hz₂⟩ := hz
  obtain ⟨hp₁,hp₂⟩ := hp
  have hu : |2*a+b| ≤ 4*M := abs_le.mpr
    ⟨by linarith only [hm₁,hm₂,hz₁,hz₂,hp₁,hp₂],by linarith only [hm₁,hm₂,hz₁,hz₂,hp₁,hp₂]⟩
  have hv : |-2*a+b| ≤ 4*M := abs_le.mpr
    ⟨by linarith only [hm₁,hm₂,hz₁,hz₂,hp₁,hp₂],by linarith only [hm₁,hm₂,hz₁,hz₂,hp₁,hp₂]⟩
  let U := (1+x)/2
  let V := (1-x)/2
  have hU : 0≤U := by dsimp [U]; linarith
  have hV : 0≤V := by dsimp [V]; linarith
  rw [show 2*a*x+b=U*(2*a+b)+V*(-2*a+b) by dsimp [U,V]; ring]
  calc
    _ ≤ U*|2*a+b|+V*|-2*a+b| := by
      simpa only [abs_mul,abs_of_nonneg hU,abs_of_nonneg hV] using
        abs_add_le (U*(2*a+b)) (V*(-2*a+b))
    _ ≤ U*(4*M)+V*(4*M) :=
      add_le_add (mul_le_mul_of_nonneg_left hu hU) (mul_le_mul_of_nonneg_left hv hV)
    _ = _ := by dsimp [U,V]; ring
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
