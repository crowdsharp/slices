/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b23-mantel-turan-additive-sumfree/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
namespace SharpBounds

/-- Airtight Mathlib-bound spec: every sum-free subset `A ⊆ {1,…,N}` satisfies
    `|A| ≤ C · (N + 1)` (exact optimal `C = 1/2`, i.e., `|A| ≤ ⌈N/2⌉`). -/
def B23MantelTuranAdditiveSumfreeBound (C : ℝ) : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ),
    (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) →
    (∀ a ∈ A, ∀ b ∈ A, a + b ∉ A) →
    (A.card : ℝ) ≤ C * ((N : ℝ) + 1)

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B23MantelTuranAdditiveSumfreeBound (1/2 : ℝ) := by
  classical
  intro N A hA hfree
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
    positivity
  let m := A.max' hne
  let B := A.image (fun a => m - a)
  have hm : m ∈ A := Finset.max'_mem _ _
  have hf (a : ℕ) (ha : a ∈ A) : a ≤ m := Finset.le_max' _ _ ha
  have hc : B.card = A.card := Finset.card_image_of_injOn (by
    intro a ha b hb h
    have h1 := hf a ha
    have h2 := hf b hb
    change m - a = m - b at h
    omega)
  have hd : Disjoint A B := Finset.disjoint_left.mpr (by
    intro b hb hb'
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hb'
    have hma := hf a ha
    have hsum : a + b = m := by omega
    exact hfree a ha b hb (hsum ▸ hm))
  have hsub : A ∪ B ⊆ Finset.range (N + 1) := by
    intro b hb
    apply Finset.mem_range.mpr
    rcases Finset.mem_union.mp hb with ha | hb'
    · have := (hA b ha).2
      omega
    · obtain ⟨a, _, he⟩ := Finset.mem_image.mp hb'
      have := (hA m hm).2
      omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, hc, Finset.card_range] at hcard
  have hreal : (A.card : ℝ) + (A.card : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hcard
  linarith

#print axioms SharpBounds.target_bound
