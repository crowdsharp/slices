import ErdosTuranApDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace ErdosTuranApDag.TailDeletionDivergenceInvarianceAdapter
open Specs

theorem tail_deletion_div_ap_ok : TailDeletionDivergenceInvarianceAdapterSpec := by
  classical
  intro A N₀ hA
  let reciprocal (n : ℕ) : ℝ := 1 / (n : ℝ)
  let B : Set ℕ := {n | n ∈ A ∧ N₀ < n}
  have hB : HasDivergentReciprocals B := by
    intro M
    obtain ⟨N, hN⟩ := hA (M + ∑ n ∈ Finset.Icc 1 N₀, reciprocal n)
    let s := (Finset.Icc 1 N).filter fun n => n ∈ A
    let p (n : ℕ) := N₀ < n
    have hsplit : (∑ n ∈ s.filter p, reciprocal n) +
        (∑ n ∈ s.filter (fun n => ¬ p n), reciprocal n) =
        ∑ n ∈ s, reciprocal n := Finset.sum_filter_add_sum_filter_not s p reciprocal
    have hprefix : s.filter (fun n => ¬ p n) ⊆ Finset.Icc 1 N₀ := by
      intro n hn
      obtain ⟨hns, hn₀⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hns).1).1,
        Nat.le_of_not_lt hn₀⟩
    have hsmall : (∑ n ∈ s.filter (fun n => ¬ p n), reciprocal n) ≤
        ∑ n ∈ Finset.Icc 1 N₀, reciprocal n :=
      Finset.sum_le_sum_of_subset_of_nonneg hprefix (fun n _ _ => div_nonneg zero_le_one (Nat.cast_nonneg n))
    change M + _ ≤ ∑ n ∈ s, reciprocal n at hN
    refine ⟨N, ?_⟩
    calc
      M ≤ ∑ n ∈ s.filter p, reciprocal n := by linarith
      _ = _ := by
        apply Finset.sum_congr
        · ext n
          simp only [s, p, B, Finset.mem_filter, Set.mem_ofPred_eq, and_assoc]
        · intro n _
          rfl
  refine ⟨hB, ?_⟩
  change ∃ n, n ∈ B
  by_contra hnone
  have hb (n : ℕ) : n ∉ B := fun hn => hnone ⟨n, hn⟩
  obtain ⟨N, hN⟩ := hB 1
  simp [hb] at hN
  exact (not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)) hN

#print axioms tail_deletion_div_ap_ok
end ErdosTuranApDag.TailDeletionDivergenceInvarianceAdapter
