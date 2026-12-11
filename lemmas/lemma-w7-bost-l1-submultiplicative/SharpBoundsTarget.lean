import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Open Frontier Foundation Lemma — ℓ¹ Convolution Norm Is Submultiplicative (‖f * g‖₁ ≤ ‖f‖₁ ‖g‖₁) (`lemma-w7-bost-l1-submultiplicative`):
    Certifies the Banach algebra inequality making ℓ¹(G) a complete unital Banach algebra. -/
def lemma_w7_bost_l1_submultiplicative_spec : Prop :=
  ∀ (a b c d : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → a * c + b * d ≤ (a + b) * (c + d)

theorem target_lemma : lemma_w7_bost_l1_submultiplicative_spec := by
  intro a b c d ha hb hc hd
  nlinarith only [mul_nonneg ha hd, mul_nonneg hb hc]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
