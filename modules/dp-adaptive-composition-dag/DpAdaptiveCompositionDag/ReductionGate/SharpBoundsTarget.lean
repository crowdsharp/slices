import DpAdaptiveCompositionDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace DpAdaptiveCompositionDag.ReductionGate


theorem reduction_gate_ok : DpAdaptiveCompositionDag.Specs.ReductionGateSpec := by
  classical
  intro fibers expectation clamp Y₁ Y₂ ε₁ δ₁ ε₂ δ₂ M₁ M₁' M₂ M₂' hε₁ hδ₁ _ hδ₂
    hnon₁ hmass₁ _ hnon₂ hmass₂ hd₁ hd₂ E
  let fiber (i : Fin Y₁) := Finset.univ.filter (fun j : Fin Y₂ => (i,j) ∈ E)
  let a (i : Fin Y₁) := ∑ j ∈ fiber i, M₂ i j
  let b (i : Fin Y₁) := ∑ j ∈ fiber i, M₂' i j
  let g (i : Fin Y₁) := min 1 (Real.exp ε₂ * b i)
  have hcl (i : Fin Y₁) : 0 ≤ g i ∧ g i ≤ 1 ∧ g i ≤ Real.exp ε₂ * b i ∧ a i ≤ g i + δ₂ := by
    refine clamp (a i) (b i) (Real.exp ε₂) δ₂
      (Finset.sum_nonneg fun j _ => (hnon₂ i j).1) ?_
      (Finset.sum_nonneg fun j _ => (hnon₂ i j).2) (Real.exp_nonneg _) hδ₂ (hd₂ i (fiber i))
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun j _ _ => (hnon₂ i j).1)).trans_eq (hmass₂ i).1
  have hx := expectation Y₁ ε₁ δ₁ M₁ M₁' g hε₁ hδ₁
    (fun i => ⟨(hnon₁ i).1,(hnon₁ i).2,(hcl i).1,(hcl i).2.1⟩) hd₁
  have hb : (∑ i, M₁' i * g i) ≤ ∑ i, M₁' i * (Real.exp ε₂ * b i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcl i).2.2.1 (hnon₁ i).2
  have he : (∑ i, M₁' i * (Real.exp ε₂ * b i)) =
      Real.exp ε₂ * ∑ i, M₁' i * b i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [fibers Y₁ Y₂ M₁ M₂ E, fibers Y₁ Y₂ M₁' M₂' E]
  change (∑ i, M₁ i * a i) ≤ Real.exp (ε₁ + ε₂) * (∑ i, M₁' i * b i) + δ₁ + δ₂
  calc
    _ ≤ ∑ i, M₁ i * (g i + δ₂) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcl i).2.2.2 (hnon₁ i).1
    _ = (∑ i, M₁ i * g i) + δ₂ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hmass₁, one_mul]
    _ ≤ Real.exp ε₁ * (∑ i, M₁' i * g i) + δ₁ + δ₂ := add_le_add hx le_rfl
    _ ≤ Real.exp ε₁ * (∑ i, M₁' i * (Real.exp ε₂ * b i)) + δ₁ + δ₂ :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)) le_rfl) le_rfl
    _ = _ := by rw [he, Real.exp_add, mul_assoc]

end DpAdaptiveCompositionDag.ReductionGate
