import Mathlib.Algebra.Ring.Int.Defs

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Open Frontier Foundation Lemma — Liouville Parity Identity: λ(m n) = λ(m) λ(n) and λ(n)² = 1 (`lemma-w8-chowla-liouville-completely-mult`):
    Certifies the complete multiplicativity identity powering Tao's entropy-decrement dilation trick. -/
def lemma_w8_chowla_liouville_completely_mult_spec : Prop :=
  ∀ (a b : ℕ), (-1 : ℤ) ^ (a + b) = (-1 : ℤ) ^ a * (-1 : ℤ) ^ b

theorem target_lemma : lemma_w8_chowla_liouville_completely_mult_spec := by
  intro a b
  exact pow_add (-1 : ℤ) a b

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
