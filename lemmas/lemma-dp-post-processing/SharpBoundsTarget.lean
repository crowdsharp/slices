import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Differential Privacy Randomized Post-Processing Immunity (`lemma-dp-post-processing`): Standalone post-processing lemma proving no downstream Markov kernel K can degrade (ε, δ)-differential privacy. -/
def lemma_dp_post_processing_spec : Prop :=
  ∀ (Y Z : ℕ) (ε δ : ℝ) (P Q : Fin Y → ℝ) (K : Fin Y → Fin Z → ℝ),
    0 ≤ ε → 0 ≤ δ →
    (∀ y : Fin Y, 0 ≤ P y ∧ 0 ≤ Q y) →
    (∑ y : Fin Y, P y = 1) →
    (∀ (y : Fin Y) (z : Fin Z), 0 ≤ K y z) →
    (∀ y : Fin Y, ∑ z : Fin Z, K y z = 1) →
    (∀ S : Finset (Fin Y), (∑ y ∈ S, P y) ≤ Real.exp ε * (∑ y ∈ S, Q y) + δ) →
    ∀ T : Finset (Fin Z),
      (∑ z ∈ T, ∑ y : Fin Y, P y * K y z) ≤
        Real.exp ε * (∑ z ∈ T, ∑ y : Fin Y, Q y * K y z) + δ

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

theorem target_lemma : lemma_dp_post_processing_spec := by
  intro Y Z ε δ P Q K _ _ _ _ hK hrow hDP T
  let w y := ∑ z ∈ T, K y z
  have hw y : 0 ≤ w y := Finset.sum_nonneg fun z _ => hK y z
  have h1 y : w y ≤ 1 := by
    rw [←hrow y]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => hK y z)
  have transform (f : Fin Y → ℝ) :
      (∑ z ∈ T, ∑ y : Fin Y, f y * K y z) = ∑ y : Fin Y, f y * w y := by
    rw [Finset.sum_comm]
    simp only [w,Finset.mul_sum]
  have hmass := (excess_iff P Q (Real.exp ε) δ).1 hDP
  have hpoint y : (P y-Real.exp ε*Q y)*w y ≤ max 0 (P y-Real.exp ε*Q y) := by
    rcases le_total 0 (P y - Real.exp ε*Q y) with hp | hn
    · rw [max_eq_right hp]
      exact mul_le_of_le_one_right hp (h1 y)
    · rw [max_eq_left hn]
      exact mul_nonpos_of_nonpos_of_nonneg hn (hw y)
  have hsum := (Finset.sum_le_sum (s:=Finset.univ) fun y _ => hpoint y).trans hmass
  simp_rw [sub_mul,mul_assoc] at hsum
  rw [Finset.sum_sub_distrib,←Finset.mul_sum] at hsum
  rw [transform,transform]
  linarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
