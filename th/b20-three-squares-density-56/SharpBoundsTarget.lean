/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b20-three-squares-density-56/ (or sharded slices/th/b20-three-squares-density-56/; exclude .lake/) -/

import Mathlib

open scoped Classical


namespace SharpBounds

/-- Airtight Mathlib-bound spec: natural density of integers expressible as a sum of three
    squares (`n ≠ 4^a(8b + 7)`) is `≥ c` (exact optimal `c = 5/6`). -/
def B20ThreeSquaresDensity56Bound (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let ok := ((Finset.Icc 1 N).filter (fun n => ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7))).card
    c - ε ≤ (ok : ℝ) / (N : ℝ)

end SharpBounds

namespace SharpBounds
open scoped Classical

private def excluded (n : ℕ) := ∃ a b : ℕ, n = 4^a*(8*b+7)
private noncomputable def bad (N : ℕ) := (Finset.Icc 1 N).filter excluded

private theorem bad_count (N : ℕ) : 6*(bad N).card ≤ N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hN : N = 0
    · subst N
      simp [bad]
    have hsmall := ih (N / 4) (by omega)
    let small := (bad (N/4)).image (4 * ·)
    let odd := (Finset.range ((N+1)/8)).image (fun b => 8*b+7)
    have hsub : bad N ⊆ small ∪ odd := by
      intro n hn
      obtain ⟨hnI,a,b,he⟩ := Finset.mem_filter.mp hn
      obtain ⟨_,hnN⟩ := Finset.mem_Icc.mp hnI
      cases a with
      | zero =>
        simp only [pow_zero, one_mul] at he
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨b, Finset.mem_range.mpr (by omega), he.symm⟩)
      | succ a =>
        let m := 4^a*(8*b+7)
        have hn' : n = 4*m := by rw [he, pow_succ]; dsimp [m]; ring
        have hm : 0 < m := by dsimp [m]; positivity
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, by omega⟩, a, b, rfl⟩, hn'.symm⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hs : small.card ≤ (bad (N/4)).card := Finset.card_image_le
    have ho : odd.card ≤ (N+1)/8 := (Finset.card_image_le).trans_eq (Finset.card_range _)
    omega

theorem target_bound : B20ThreeSquaresDensity56Bound (5/6) := by
  intro ε hε
  refine ⟨1, ?_⟩
  intro N hN
  have hb := bad_count N
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 N) excluded
  rw [Nat.card_Icc] at hc
  change 6 * ((Finset.Icc 1 N).filter excluded).card ≤ N at hb
  have hgood : 5*N ≤ 6*((Finset.Icc 1 N).filter (fun n => ¬excluded n)).card := by omega
  change 5/6 - ε ≤ (((Finset.Icc 1 N).filter (fun n => ¬excluded n)).card : ℝ) / N
  have hpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply le_trans (by linarith : (5:ℝ)/6 - ε ≤ 5/6)
  apply (le_div_iff₀ hpos).2
  have hg : (5:ℝ)*N ≤ 6*(((Finset.Icc 1 N).filter (fun n => ¬excluded n)).card : ℝ) := by exact_mod_cast hgood
  linarith

end SharpBounds
#print axioms SharpBounds.target_bound
