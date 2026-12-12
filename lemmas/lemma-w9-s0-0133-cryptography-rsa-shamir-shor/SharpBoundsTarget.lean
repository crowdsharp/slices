import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0133-cryptography-rsa-shamir-shor`) feeding `summit-cryptography-rsa-shamir-shor` (Public-Key Cryptography & Secret Sharing Summit (RSA, Diffie–Hellman, Shamir & Shor)):
    Finite-Alphabet Weighted χ²-Divergence Non-Negativity & Variance Identity (Scale α = 23/5) -/
def w9_s0_0133_spec : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < q i) →
    (∑ i : Fin n, p i) = (∑ i : Fin n, q i) →
    0 ≤ (∑ i : Fin n, ((23 : ℝ) * (p i - q i)) ^ 2 / ((5 : ℝ) * q i))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w9_s0_0133_spec := by
  intro n p q hq _
  exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hq i).le)
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
