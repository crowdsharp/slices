import Mathlib.Algebra.Group.Int.Units

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Rank-1 Andrews–Curtis Completeness (ℤ Normal Generation Forces Exponent k ∈ {+1, −1}) (`lemma-andrews-curtis-rank1-exact-resolution`): In rank n = 1, FreeGroup (Fin 1) ≅ ℤ has trivial quotient ℤ / kℤ iff k = ±1, which reduces to +1 in at most 1 relator inversion. -/
def lemma_andrews_curtis_rank1_exact_resolution_spec : Prop :=
  ∀ k : ℤ, (∃ m : ℤ, m * k = 1) ↔ (k = 1 ∨ k = -1)

theorem target_lemma : lemma_andrews_curtis_rank1_exact_resolution_spec := by
  intro k
  constructor
  · rintro ⟨m, hm⟩
    exact Int.eq_one_or_neg_one_of_mul_eq_one ((mul_comm k m).trans hm)
  · rintro (rfl | rfl)
    · exact ⟨1,rfl⟩
    · exact ⟨-1,rfl⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
