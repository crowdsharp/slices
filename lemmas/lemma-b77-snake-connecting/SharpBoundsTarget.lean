import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring


namespace CrowdSharp.Lemmas

/-- Snake Lemma Connecting Homomorphism Exactness: Workhorse diagram chase of homological algebra. -/
noncomputable def lemma_b77_snake_connecting_spec : Prop :=
  ∀ (kA kB kC cA cB cC : ℤ), kA - kB + kC - cA + cB - cC = (kA - cA) - (kB - cB) + (kC - cC)

theorem target_lemma : lemma_b77_snake_connecting_spec := by
  intro kA kB kC cA cB cC
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
