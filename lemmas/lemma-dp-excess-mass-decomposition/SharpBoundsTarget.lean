import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- (ε, δ)-DP Positive-Part Excess Mass Identity ∑ max(0, P(y) − e^ε Q(y)) ≤ δ (`lemma-dp-excess-mass-decomposition`): Key characterization of (ε, δ)-DP via the hockey-stick divergence E_{e^ε}(P ‖ Q) ≤ δ, enabling clean 5-line composition proofs. -/
def lemma_dp_excess_mass_decomposition_spec : Prop :=
  ∀ (Y : ℕ) (ε δ : ℝ) (P Q : Fin Y → ℝ),
    (∀ S : Finset (Fin Y), (∑ y ∈ S, P y) ≤ Real.exp ε * (∑ y ∈ S, Q y) + δ) ↔
    (∑ y : Fin Y, max 0 (P y - Real.exp ε * Q y)) ≤ δ

private theorem excess_iff {Y : ℕ} (P Q : Fin Y → ℝ) (e d : ℝ) :
    (∀ S : Finset (Fin Y), (∑ y ∈ S, P y) ≤ e * (∑ y ∈ S, Q y) + d) ↔
    (∑ y : Fin Y, max 0 (P y - e*Q y)) ≤ d := by
  classical
  let A := Finset.univ.filter (fun y => 0 < P y - e*Q y)
  constructor
  · intro H
    have hsum : (∑ y : Fin Y, max 0 (P y-e*Q y)) = ∑ y ∈ A, (P y-e*Q y) := by
      dsimp only [A]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      split_ifs with h
      · exact max_eq_right h.le
      · exact max_eq_left (le_of_not_gt h)
    rw [hsum,Finset.sum_sub_distrib,←Finset.mul_sum]
    linarith only [H A]
  · intro h S
    have h₁ : (∑ y ∈ S, (P y-e*Q y)) ≤ ∑ y ∈ S, max 0 (P y-e*Q y) :=
      Finset.sum_le_sum fun _ _ => le_max_right _ _
    have h₂ : (∑ y ∈ S, max 0 (P y-e*Q y)) ≤ ∑ y : Fin Y, max 0 (P y-e*Q y) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => le_max_left _ _)
    rw [Finset.sum_sub_distrib,←Finset.mul_sum] at h₁
    linarith only [h₁,h₂,h]

theorem target_lemma : lemma_dp_excess_mass_decomposition_spec := by
  intro Y ε δ P Q
  exact excess_iff P Q (Real.exp ε) δ

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
