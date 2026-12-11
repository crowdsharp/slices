import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Birkhoff Polytope Carathéodory Frontier: Dimension n vs. Max Permutations (n-1)² + 1 -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 2 ≤ y ∧ ∃ (n : ℕ), 2 ≤ n ∧ x ≤ (n : ℝ) ∧ (((n - 1) ^ 2 + 1 : ℕ) : ℝ) ≤ y ∧ ∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ A i j) → (∀ i, (∑ j, A i j) = 1) → (∀ j, (∑ i, A i j) = 1) → ∃ (m : ℕ) (w : Fin m → ℝ) (P : Fin m → Equiv.Perm (Fin n)), m ≤ (n - 1) ^ 2 + 1 ∧ (∀ k, 0 ≤ w k) ∧ (∑ k, w k) = 1 ∧ ∀ i j, A i j = ∑ k, w k * (if P k i = j then 1 else 0)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

private def restrictMatrix (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun A i j := A i.castSucc j.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem matrix_ext_of_restrict {n : ℕ}
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hrow : ∀ i, ∑ j, A i j = ∑ j, B i j)
    (hcol : ∀ j, ∑ i, A i j = ∑ i, B i j)
    (h : restrictMatrix n A = restrictMatrix n B) : A = B := by
  have hij (i j : Fin n) : A i.castSucc j.castSucc = B i.castSucc j.castSucc :=
    congrFun (congrFun h i) j
  have hi (i : Fin n) : A i.castSucc (Fin.last n) = B i.castSucc (Fin.last n) := by
    have hr := hrow i.castSucc
    simp only [Fin.sum_univ_castSucc] at hr
    rw [Finset.sum_congr rfl (fun j _ => hij i j)] at hr
    exact add_left_cancel hr
  have hj (j : Fin n) : A (Fin.last n) j.castSucc = B (Fin.last n) j.castSucc := by
    have hc := hcol j.castSucc
    simp only [Fin.sum_univ_castSucc] at hc
    rw [Finset.sum_congr rfl (fun i _ => hij i j)] at hc
    exact add_left_cancel hc
  have hlast : A (Fin.last n) (Fin.last n) = B (Fin.last n) (Fin.last n) := by
    have hr := hrow (Fin.last n)
    simp only [Fin.sum_univ_castSucc] at hr
    rw [Finset.sum_congr rfl (fun j _ => hj j)] at hr
    exact add_left_cancel hr
  ext i j
  exact Fin.lastCases (Fin.lastCases hlast hj j)
    (fun i => Fin.lastCases (hi i) (hij i) j) i

private theorem sparse (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (h0 : ∀ i j, 0 ≤ A i j) (hr : ∀ i, ∑ j, A i j = 1)
    (hc : ∀ j, ∑ i, A i j = 1) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (P : Fin m → Equiv.Perm (Fin (n + 1))),
      m ≤ n ^ 2 + 1 ∧ (∀ k, 0 ≤ w k) ∧ (∑ k, w k) = 1 ∧
        ∀ i j, A i j = ∑ k, w k * (if P k i = j then 1 else 0) := by
  classical
  have hA : A ∈ doublyStochastic ℝ (Fin (n + 1)) :=
    mem_doublyStochastic_iff_sum.mpr ⟨h0, hr, hc⟩
  have hmem : restrictMatrix n A ∈ convexHull ℝ
      (Set.range (fun P : Equiv.Perm (Fin (n + 1)) => restrictMatrix n (P.permMatrix ℝ))) := by
    have hset : Set.range (fun P : Equiv.Perm (Fin (n + 1)) =>
        restrictMatrix n (P.permMatrix ℝ)) =
        restrictMatrix n '' {P.permMatrix ℝ | P : Equiv.Perm (Fin (n + 1))} := by
      ext X
      constructor
      · rintro ⟨P, rfl⟩
        exact ⟨P.permMatrix ℝ, ⟨P, rfl⟩, rfl⟩
      · rintro ⟨M, ⟨P, rfl⟩, rfl⟩
        exact ⟨P, rfl⟩
    rw [hset, ← LinearMap.image_convexHull, ← doublyStochastic_eq_convexHull_permMatrix]
    exact ⟨A, hA, rfl⟩
  obtain ⟨ι, hι, z, w, hz, hInd, hw0, hw1, hcomb⟩ := eq_pos_convex_span_of_mem_convexHull hmem
  letI : Fintype ι := hι
  have hwP (k : ι) : ∃ P : Equiv.Perm (Fin (n + 1)),
      restrictMatrix n (P.permMatrix ℝ) = z k := hz ⟨k, rfl⟩
  choose P hP using hwP
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := ∑ k, w k • (P k).permMatrix ℝ
  have hrB (i : Fin (n + 1)) : ∑ j, B i j = 1 := by
    simp only [B, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_row_of_mem_doublyStochastic
      permMatrix_mem_doublyStochastic, mul_one]
    exact hw1
  have hcB (j : Fin (n + 1)) : ∑ i, B i j = 1 := by
    simp only [B, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_col_of_mem_doublyStochastic
      permMatrix_mem_doublyStochastic, mul_one]
    exact hw1
  have hAB : A = B := by
    apply matrix_ext_of_restrict (fun i => (hr i).trans (hrB i).symm)
      (fun j => (hc j).trans (hcB j).symm)
    symm
    simpa only [B, map_sum, map_smul, hP] using hcomb
  have hn : Fintype.card ι ≤ n ^ 2 + 1 := by
    have hs := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    simpa [Module.finrank_matrix, pow_two] using
      hInd.card_le_finrank_succ.trans (Nat.add_le_add_right hs 1)
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, w ∘ e, P ∘ e, hn, fun i => (hw0 (e i)).le, ?_, ?_⟩
  · simpa only [Function.comp_apply, e.sum_comp] using hw1
  · intro i j
    rw [hAB]
    simp only [B, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Function.comp_apply]
    rw [e.sum_comp (fun k => w k * (if P k i = j then 1 else 0))]
    congr with k
    simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply]

theorem target_point : pareto_pred (3) (5) := by
  refine ⟨by norm_num, by norm_num, 3, by decide, le_rfl, by norm_num, ?_⟩
  intro A h0 hr hc
  exact sparse 2 A h0 hr hc

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
