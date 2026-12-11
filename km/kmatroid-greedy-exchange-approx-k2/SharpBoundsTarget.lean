import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Maximal Common Independent Set Greedy Worst-Case Approximation Ratio for k = 2 Matroids (OPT / |I_max| ≤ C = 2) (`kmatroid-greedy-exchange-approx-k2`):
    Exact worst-case ratio C = 2 between maximum and inclusion-maximal common independent sets in 2-partition matroids. -/
def KmatroidGreedyExchangeApproxK2Bound (C : ℝ) : Prop :=
  ∀ (m n : ℕ) (M J : Finset (Fin m × Fin n)),
    M.Nonempty →
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) →
    (∀ f₁ ∈ J, ∀ f₂ ∈ J, f₁ ≠ f₂ → f₁.1 ≠ f₂.1 ∧ f₁.2 ≠ f₂.2) →
    (∀ f ∈ J, ∃ e ∈ M, e.1 = f.1 ∨ e.2 = f.2) →
    (J.card : ℝ) ≤ C * (M.card : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : KmatroidGreedyExchangeApproxK2Bound (2) := by
  classical
  intro m n M J _ _ hJ cover
  let A := J.filter fun f => f.1 ∈ M.image Prod.fst
  let B := J.filter fun f => f.1 ∉ M.image Prod.fst
  have ha : A.card ≤ (M.image Prod.fst).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · exact fun f hf => (Finset.mem_filter.mp hf).2
    · intro f hf g hg he
      by_contra h
      exact (hJ f (Finset.mem_filter.mp hf).1 g (Finset.mem_filter.mp hg).1 h).1 he
  have hb : B.card ≤ (M.image Prod.snd).card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro f hf
      obtain ⟨e, he, hr | hc⟩ := cover f (Finset.mem_filter.mp hf).1
      · exact ((Finset.mem_filter.mp hf).2 (Finset.mem_image.mpr ⟨e, he, hr⟩)).elim
      · exact Finset.mem_image.mpr ⟨e, he, hc⟩
    · intro f hf g hg he
      by_contra h
      exact (hJ f (Finset.mem_filter.mp hf).1 g (Finset.mem_filter.mp hg).1 h).2 he
  have h₁ : A.card ≤ M.card := ha.trans Finset.card_image_le
  have h₂ : B.card ≤ M.card := hb.trans Finset.card_image_le
  have h : A.card + B.card = J.card := Finset.card_filter_add_card_filter_not _
  exact_mod_cast (show J.card ≤ 2 * M.card by omega)
end SharpBounds

#print axioms SharpBounds.target_bound
