import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod

open scoped Classical

namespace CrowdSharp.Lemmas

/-- No-Three-in-Line Horizontal Row Pigeonhole Upper Bound (|S| ≤ 2N on Every N × N Grid) (`lemma-no-three-in-line-row-pigeonhole-2n`): At most 2 points of S can lie in each of the N horizontal rows without creating a collinear triple, establishing |S| ≤ 2N. -/
def lemma_no_three_in_line_row_pigeonhole_2n_spec : Prop :=
  ∀ (N : ℕ) (S : Finset (Fin N × Fin N)),
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      a ≠ b → b ≠ c → a ≠ c →
      ((b.1.val : ℤ) - (a.1.val : ℤ)) * ((c.2.val : ℤ) - (a.2.val : ℤ)) ≠
      ((c.1.val : ℤ) - (a.1.val : ℤ)) * ((b.2.val : ℤ) - (a.2.val : ℤ))) →
    S.card ≤ 2 * N

theorem target_lemma : lemma_no_three_in_line_row_pigeonhole_2n_spec := by
  intro N S h
  have hf (r : Fin N) : (S.filter (fun a => a.1 = r)).card ≤ 2 := by
    by_contra! hx
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp hx
    obtain ⟨ha,har⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,hbr⟩ := Finset.mem_filter.mp hb
    obtain ⟨hc,hcr⟩ := Finset.mem_filter.mp hc
    exact h a ha b hb c hc hab hbc hac (by simp [har,hbr,hcr])
  simpa using Finset.card_le_mul_card_image_of_maps_to
    (s := S) (t := Finset.univ) (f := Prod.fst) (fun _ _ => Finset.mem_univ _) 2 (fun r _ => hf r)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
