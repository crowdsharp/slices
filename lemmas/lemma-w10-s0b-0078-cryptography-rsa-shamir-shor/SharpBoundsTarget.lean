import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0078-cryptography-rsa-shamir-shor`) feeding `summit-cryptography-rsa-shamir-shor` (Public-Key Cryptography & Secret Sharing Summit (RSA, Diffie–Hellman, Shamir & Shor)):
    Weighted Symmetric Triangular-to-Quadratic Likelihood Identity (Parameters (38, 3)) -/
def w10_s0b_0078_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ 0 ≤ v i) →
    (∑ i : Fin n, ((38 : ℝ) * u i - (3 : ℝ) * v i) ^ 2) ≤
      (∑ i : Fin n, ((38 : ℝ) * u i + (3 : ℝ) * v i) * |(38 : ℝ) * u i - (3 : ℝ) * v i|)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w10_s0b_0078_spec := by
  intro n u v huv
  apply Finset.sum_le_sum
  intro i _
  let a := (38 : ℝ) * u i
  let b := (3 : ℝ) * v i
  have ha : 0 ≤ a := mul_nonneg (by norm_num) (huv i).1
  have hb : 0 ≤ b := mul_nonneg (by norm_num) (huv i).2
  have hab : |a-b| ≤ a+b := abs_le.mpr ⟨by linarith only [ha],by linarith only [hb]⟩
  change (a-b)^2 ≤ (a+b)*|a-b|
  rw [← sq_abs (a-b), pow_two]
  exact mul_le_mul_of_nonneg_right hab (abs_nonneg _)
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
