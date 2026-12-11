import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Radon's Theorem in `ℝ^2`:
    there exists `m ≤ C` (exact `4`) such that any `m` points in `ℝ^2` have a nontrivial
    zero-sum affine dependence (intersecting convex hulls). -/
def target_pred (C : ℝ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ C ∧
    ∀ P : Fin m → Fin 2 → ℝ,
      ∃ α : Fin m → ℝ, (∃ i, α i ≠ 0) ∧ (∑ i : Fin m, α i) = 0 ∧
        ∀ k : Fin 2, (∑ i : Fin m, α i * P i k) = 0

end SharpBounds

namespace SharpBounds

private theorem affine_relation {d : ℕ} (P : Fin (d+2) → Fin d → ℝ) :
    ∃ a : Fin (d+2) → ℝ, (∃ i, a i ≠ 0) ∧ (∑ i : Fin (d+2), a i) = 0 ∧
      ∀ k : Fin d, (∑ i : Fin (d+2), a i * P i k) = 0 := by
  let Q (i : Fin (d+2)) : Fin (d+1) → ℝ := Fin.cons 1 (P i)
  have h : ¬LinearIndependent ℝ Q := by
    intro hh
    have hcard := LinearIndependent.fintype_card_le_finrank hh
    rw [Fintype.card_fin, Module.finrank_fin_fun] at hcard
    omega
  obtain ⟨a,hs,ha⟩ := Fintype.not_linearIndependent_iff.mp h
  refine ⟨a,ha,?_,?_⟩
  · have h0 := congrFun hs (0 : Fin (d+1))
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Q,Fin.cons_zero,
      mul_one,Pi.zero_apply] using h0
  · intro k
    have hk := congrFun hs k.succ
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Q,Fin.cons_succ,Pi.zero_apply] using hk

theorem target_bound : target_pred (4) := by
  refine ⟨4, by decide, by norm_num,?_⟩
  exact fun P => affine_relation P

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
