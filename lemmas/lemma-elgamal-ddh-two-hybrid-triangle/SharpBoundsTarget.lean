import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Group.Abs

open scoped Classical

namespace CrowdSharp.Lemmas

/-- ElGamal Two-Hybrid DDH Triangle Inequality Reduction (`lemma-elgamal-ddh-two-hybrid-triangle`): Proves the standard 2-hybrid cryptographic triangle step: once the ideal DDH-masked world satisfies Pr[A(m₀·Z)=1] = Pr[A(m₁·Z)=1], the real IND-CPA gap |R₀ − R₁| is bounded by the sum of the two single-message DDH distinguishing gaps. -/
def lemma_elgamal_ddh_two_hybrid_triangle_spec : Prop :=
  ∀ (r0 r1 u0 u1 : ℝ),
    u0 = u1 → |r0 - r1| ≤ |r0 - u0| + |r1 - u1|

theorem target_lemma : lemma_elgamal_ddh_two_hybrid_triangle_spec := by
  intro a b c d eq
  subst d
  simpa [abs_sub_comm c b] using abs_sub_le a c b

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
