import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Reed Conjecture Exact Equality on C₅ (Δ = 2, ω = 2 ⇒ χ(C₅) = 3 = ⌈(2 + 1 + 2)/2⌉) (`lemma-reed-c5-chvatal-sharpness-witness`): On the odd 5-cycle C₅, Δ = 2 and ω = 2 give Reed's ceiling ⌈5/2⌉ = 3, and odd parity forbids any 2-coloring — certifying why the ceiling rounding ⌈(Δ + 1 + ω)/2⌉ cannot be lowered even by 1! -/
def lemma_reed_c5_chvatal_sharpness_witness_spec : Prop :=
  let c5 : Fin 5 → Fin 5 → Bool := fun u v =>
    ((u.val + 1) % 5 == v.val) || ((v.val + 1) % 5 == u.val)
  (¬ ∃ c : Fin 5 → Fin 2, ∀ u v : Fin 5, c5 u v = true → c u ≠ c v) ∧
  (∃ c : Fin 5 → Fin 3, ∀ u v : Fin 5, c5 u v = true → c u ≠ c v)

theorem target_lemma : lemma_reed_c5_chvatal_sharpness_witness_spec := by
  constructor
  · decide
  · exact ⟨![0,1,0,1,2],by decide⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
