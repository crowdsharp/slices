import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0245-cryptography-rsa-shamir-shor`) feeding `summit-cryptography-rsa-shamir-shor` (Public-Key Cryptography & Secret Sharing Summit (RSA, Diffie–Hellman, Shamir & Shor)):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (31, 7)) -/
def w11_s0c_0245_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((31 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((7 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((31 : ℝ) * a₁ i) ^ 2 / ((7 : ℝ) * b₁ i) + ((31 : ℝ) * a₂ i) ^ 2 / ((7 : ℝ) * b₂ i)))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w11_s0c_0245_spec := by
  intro n a₁ a₂ b₁ b₂ hb
  have pool (a b s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
      (a+b)^2/(s+t) ≤ a^2/s+b^2/t := by
    have hn := div_nonneg (sq_nonneg (a*t-b*s))
      (mul_nonneg (mul_nonneg hs.le ht.le) (add_nonneg hs.le ht.le))
    have he : (a*t-b*s)^2/(s*t*(s+t)) = a^2/s+b^2/t-(a+b)^2/(s+t) := by
      field_simp [hs.ne',ht.ne',(add_pos hs ht).ne'] <;> ring
    linarith only [he,hn]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_add (31 : ℝ), mul_add (7 : ℝ)]
  exact pool _ _ _ _ (mul_pos (by norm_num) (hb i).1) (mul_pos (by norm_num) (hb i).2)
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
