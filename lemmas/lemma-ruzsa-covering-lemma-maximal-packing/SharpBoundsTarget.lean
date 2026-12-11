import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.Tactic.Positivity
open scoped Classical
namespace CrowdSharp.Lemmas
def lemma_ruzsa_covering_lemma_maximal_packing_spec : Prop :=
  ∀ (A B : Finset ℤ),
    B.Nonempty →
    ∃ T : Finset ℤ, T ⊆ A ∧
      T.card * B.card ≤ ((A.product B).image (fun p => p.1 + p.2)).card ∧
      ∀ a ∈ A, ∃ t ∈ T, ∃ b₁ ∈ B, ∃ b₂ ∈ B, a = t + b₁ - b₂
open scoped Pointwise
theorem target_lemma : lemma_ruzsa_covering_lemma_maximal_packing_spec := by
  intro A B hB
  have hp : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  let K := ((A + B).card : ℝ) / B.card
  have hK : ((A+B).card : ℝ) ≤ K * B.card := by
    exact (div_mul_cancel₀ _ (ne_of_gt hp)).symm.le
  obtain ⟨T,hTA,hTK,hcov⟩ := Finset.ruzsa_covering_add hB hK
  refine ⟨T,hTA,?_,?_⟩
  · change T.card * B.card ≤ (A+B).card
    exact_mod_cast (le_div_iff₀ hp).1 hTK
  · intro a ha
    obtain ⟨t,ht,z,hz,ha'⟩ := Finset.mem_add.1 (hcov ha)
    obtain ⟨b₁,h₁,b₂,h₂,hz'⟩ := Finset.mem_sub.1 hz
    exact ⟨t,ht,b₁,h₁,b₂,h₂,by omega⟩
#print axioms target_lemma
end CrowdSharp.Lemmas
