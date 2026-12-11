import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — 3-Step Monotone Submodular Greedy Approximation Ratio (`submod-greedy-k3-ratio`):
    Exact 3-step greedy approximation factor 1 − (2/3)³ = 19/27 for monotone submodular maximization. -/
def SubmodGreedyK3RatioBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (f : Finset (Fin n) → ℝ) (e₁ e₂ e₃ : Fin n),
    f ∅ = 0 →
    (∀ A B : Finset (Fin n), A ⊆ B → f A ≤ f B) →
    (∀ (A B : Finset (Fin n)) (e : Fin n), e ∉ B → A ⊆ B → f (insert e B) - f B ≤ f (insert e A) - f A) →
    (∀ x : Fin n, f {x} ≤ f {e₁}) →
    (∀ x : Fin n, f (insert x {e₁}) ≤ f (insert e₂ {e₁})) →
    (∀ x : Fin n, f (insert x (insert e₂ {e₁})) ≤ f (insert e₃ (insert e₂ {e₁}))) →
    ∀ T : Finset (Fin n), T.card ≤ 3 → C * f T ≤ f (insert e₃ (insert e₂ {e₁}))

end SharpBounds

namespace SharpBounds


/-- Monotone Submodular Marginal-Gain Deficit Inequality (`lemma-submod-marginal-deficit`): Standalone submodular telescope lemma bounding f(T) − f(S) by the sum of singleton marginal gains over T \ S. -/
def lemma_submod_marginal_deficit_spec : Prop :=
  ∀ (n : ℕ) (f : Finset (Fin n) → ℝ),
    (∀ A B : Finset (Fin n), A ⊆ B → f A ≤ f B) →
    (∀ (A B : Finset (Fin n)) (e : Fin n), e ∉ B → A ⊆ B → f (insert e B) - f B ≤ f (insert e A) - f A) →
    ∀ S T : Finset (Fin n), f T - f S ≤ ∑ e ∈ T \ S, (f (insert e S) - f S)

private theorem marginal : lemma_submod_marginal_deficit_spec := by
  intro n f mono sub S T
  classical
  have grow (U : Finset (Fin n)) : f (S ∪ U) - f S ≤ ∑ e ∈ U \ S,(f (insert e S)-f S) := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert e U he ih =>
      by_cases hs : e ∈ S
      · simpa [Finset.union_insert,Finset.insert_eq_of_mem (Finset.mem_union_left U hs),Finset.insert_sdiff_of_mem U hs] using ih
      · have hm := sub S (S ∪ U) e (by simp [hs,he]) Finset.subset_union_left
        rw [Finset.union_insert,Finset.insert_sdiff_of_notMem _ hs,Finset.sum_insert (by simp [he])]
        linarith
  exact (sub_le_sub_right (mono T (S∪T) Finset.subset_union_right) _).trans (grow T)


private theorem greedyStep {n k : ℕ} {f : Finset (Fin n) → ℝ} {S T : Finset (Fin n)} (e : Fin n)
    (mono : ∀ A B : Finset (Fin n), A ⊆ B → f A ≤ f B)
    (sub : ∀ (A B : Finset (Fin n)) (e : Fin n),e ∉ B → A ⊆ B → f (insert e B)-f B ≤ f (insert e A)-f A)
    (best : ∀ x,f (insert x S) ≤ f (insert e S)) (ht : T.card ≤ k) :
    f T - f S ≤ k*(f (insert e S)-f S) := by
  classical
  have hp : 0 ≤ f (insert e S)-f S := sub_nonneg.mpr (mono _ _ (Finset.subset_insert _ _))
  have hcard : (T \ S).card ≤ k := (Finset.card_le_card Finset.sdiff_subset).trans ht
  calc
    _ ≤ _ := marginal n f mono sub S T
    _ ≤ ∑ _x ∈ T \ S,(f (insert e S)-f S) := Finset.sum_le_sum (fun x _ => sub_le_sub_right (best x) _)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hp

theorem target_bound : SubmodGreedyK3RatioBound (19/27) := by
  intro n f e₁ e₂ e₃ hz hm hs h₁ h₂ h₃ T hT
  have hfirst := greedyStep (S:=∅) e₁ hm hs (by simpa using h₁) hT
  simp only [hz,sub_zero,Finset.insert_empty] at hfirst
  have hsecond := greedyStep (S:={e₁}) e₂ hm hs h₂ hT
  have hthird := greedyStep (S:=insert e₂ {e₁}) e₃ hm hs h₃ hT
  norm_num at *
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
