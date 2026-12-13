import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0632-w12-binary-kl-asymmetric`) feeding `summit-w12-binary-kl-asymmetric` (Asymmetric Binary KL Divergence D_KL(p ‖ 1/4) Summit):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (31, 16)) -/
def w11_s0c_0632_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((31 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((16 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((31 : ℝ) * a₁ i) ^ 2 / ((16 : ℝ) * b₁ i) + ((31 : ℝ) * a₂ i) ^ 2 / ((16 : ℝ) * b₂ i)))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w11_s0c_0632_spec := by
  intro n al ar bl br hb
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hbl, hbr⟩ := hb i
  rw [mul_add (31 : ℝ), mul_add (16 : ℝ)]
  let a : ℝ := 31 * al i
  let c : ℝ := 31 * ar i
  let b : ℝ := 16 * bl i
  let d : ℝ := 16 * br i
  change (a+c)^2/(b+d) ≤ a^2/b+c^2/d
  have hB : 0 < b := by dsimp [b]; positivity
  have hD : 0 < d := by dsimp [d]; positivity
  have hS := add_pos hB hD
  have he : a^2/b+c^2/d-(a+c)^2/(b+d) = (a*d-c*b)^2/(b*d*(b+d)) := by
    field_simp [hB.ne', hD.ne', hS.ne']
    <;> ring
  apply sub_nonneg.mp
  rw [he]
  positivity
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
