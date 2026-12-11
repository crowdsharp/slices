import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Finite-Group One-Time-Pad Perfect Secrecy Bijection (∑_{z ∈ G} f(m₀ · z) = ∑_{z ∈ G} f(m₁ · z)) (`lemma-finite-group-onetime-pad-invariance`): Proves Shannon perfect secrecy of the multiplicative one-time pad on any finite group G: masking any message m ∈ G by a uniform group element z ∈ G produces the exact uniform distribution on G, yielding zero distinguishing advantage against unbounded adversaries. -/
def lemma_finite_group_onetime_pad_invariance_spec : Prop :=
  ∀ {G : Type} [Fintype G] [Group G] (f : G → ℝ) (m0 m1 : G),
    Finset.univ.sum (fun z : G => f (m0 * z)) =
    Finset.univ.sum (fun z : G => f (m1 * z))

theorem target_lemma : lemma_finite_group_onetime_pad_invariance_spec := by
  intro G _ _ f a b
  exact (Equiv.sum_comp (Equiv.mulLeft a) f).trans (Equiv.sum_comp (Equiv.mulLeft b) f).symm

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
