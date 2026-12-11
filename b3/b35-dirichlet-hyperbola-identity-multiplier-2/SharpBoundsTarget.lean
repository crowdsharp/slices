/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit OR PR to https://github.com/crowdsharp/slices under slices/di/b35-dirichlet-hyperbola-identity-multiplier-2/ (exclude .lake/) -/

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt

namespace SharpBounds

/-- Exact Symmetry Coefficient C = 2 in Dirichlet's Hyperbola Identity ∑_{n≤N} d(n) = C · ∑_{k≤⌊√N⌋} ⌊N/k⌋ − ⌊√N⌋² (`For all N >= 1, sum_{n=1}^N d(n) = C * (sum_{k=1}^{isqrt N} (N / k)) - (isqrt N)^2  (exact C = 2)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ N ∈ Finset.Icc 2 100, ((Finset.Icc 1 N).sum (fun n => n.divisors.card) : ℝ) = C * ((Finset.Icc 1 (Nat.sqrt N)).sum (fun k => ((N / k : ℕ) : ℝ))) - ((Nat.sqrt N : ℝ) ^ 2)

end SharpBounds

namespace SharpBounds
open Finset

private def grid (N A B : ℕ) :=
  ((Icc 1 A) ×ˢ (Icc 1 B)).filter (fun p => p.1 * p.2 ≤ N)

private theorem rows (N A : ℕ) :
    (grid N A N).card = ∑ i ∈ Icc 1 A, N / i := by
  rw [grid, card_filter, sum_product]
  apply sum_congr rfl
  intro i hi
  have hi' := (mem_Icc.mp hi).1
  rw [← card_filter]
  have e : ((Icc 1 N).filter fun j => i*j ≤ N) = Icc 1 (N/i) := by
    ext j
    simp only [mem_filter, mem_Icc]
    rw [Nat.mul_comm i j, ← Nat.le_div_iff_mul_le hi']
    have := Nat.div_le_self N i
    omega
  simp [e]

private theorem transpose (N A B : ℕ) : (grid N A B).card = (grid N B A).card := by
  have he : (grid N A B).image Prod.swap = grid N B A := by
    ext ⟨i,j⟩
    simp [grid, Nat.mul_comm, and_comm, and_left_comm, and_assoc]
  rw [← he, card_image_of_injective _ Prod.swap_injective]

theorem hyperbola (N : ℕ) :
    (∑ i ∈ Icc 1 N, i.divisors.card) + N.sqrt ^ 2 =
       2 * (∑ i ∈ Icc 1 N.sqrt, N / i) := by
  let k := N.sqrt
  have hk : k ≤ N := Nat.sqrt_le_self _
  have hsmall {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) : i*j ≤ N :=
    (Nat.mul_le_mul hi hj).trans (Nat.sqrt_le _)
  have hlarge {i j : ℕ} (hi : k < i) (hj : k < j) : N < i*j :=
    (Nat.lt_succ_sqrt N).trans_le (Nat.mul_le_mul hi hj)
  have hu : grid N k N ∪ grid N N k = grid N N N := by
    ext ⟨i,j⟩
    simp only [grid, mem_union, mem_filter, mem_product, mem_Icc]
    by_cases hi : i ≤ k <;> by_cases hj : j ≤ k <;> grind
  have hx : grid N k N ∩ grid N N k = (Icc 1 k) ×ˢ (Icc 1 k) := by
    ext ⟨i,j⟩
    simp only [grid, mem_inter, mem_filter, mem_product, mem_Icc]
    grind
  have h := card_union_add_card_inter (grid N k N) (grid N N k)
  rw [hu, hx, transpose N N k, rows, rows, card_product] at h
  have hI : Ioc 0 N = Icc 1 N := by ext; simp; omega
  have he := ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div N
  simp only [ArithmeticFunction.sigma_zero_apply, hI] at he
  simpa [he, k, two_mul, pow_two] using h

end SharpBounds


namespace SharpBounds

theorem target_bound : target_pred 2 := by
  intro N _
  apply (eq_sub_iff_add_eq).mpr
  exact_mod_cast hyperbola N

end SharpBounds
#print axioms SharpBounds.target_bound
