import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SetFamily.LYM


namespace CrowdSharp.Lemmas

/-- LYM Permutation Chain-Counting Lemma: Implies Sperner's theorem by double-counting maximal chains in B_n. -/
noncomputable def lemma_b75_lym_chain_counting_spec : Prop :=
  ∀ (n : ℕ) (A : Finset (Finset (Fin n))), (∀ X ∈ A, ∀ Y ∈ A, X ⊆ Y → X = Y) → (∑ X ∈ A, (1 : ℝ) / (Nat.choose n X.card : ℝ)) ≤ 1

theorem target_lemma : lemma_b75_lym_chain_counting_spec := by
  intro n A h
  have ha : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n))) :=
    fun x hx y hy hne hxy => hne (h x hx y hy hxy)
  simpa only [one_div,Fintype.card_fin] using
    (Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℝ) ha)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
