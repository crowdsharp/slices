import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Translation & Dilation Invariance of 3-AP-Free Sets in ℕ (`lemma-roth-3ap-translation-invariant`):
    Proves that affine maps x ↦ d x + t (d ≥ 1) preserve the 3-AP-free property, underpinning density-increment steps. -/
def lemma_roth_3ap_translation_invariant_spec : Prop :=
  ∀ (A : Finset ℕ) (d t : ℕ), 1 ≤ d →
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b) →
    ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, (d * a + t) + (d * c + t) = 2 * (d * b + t) → a = b

theorem target_lemma : lemma_roth_3ap_translation_invariant_spec := by
  intro A d t hd h a ha b hb c hc e
  have eq : d*(a+c)=d*(2*b) := by
    have h1 : (d*a+t)+(d*c+t)=d*(a+c)+2*t := by ring
    have h2 : 2*(d*b+t)=d*(2*b)+2*t := by ring
    omega
  exact h a ha b hb c hc (Nat.eq_of_mul_eq_mul_left (by omega) eq)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
