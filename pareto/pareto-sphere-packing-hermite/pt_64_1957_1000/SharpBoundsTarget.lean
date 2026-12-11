import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-sphere-packing-hermite`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Sphere Packing Frontier: Dimension d vs. Hermite Constant γ_d -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 1 ≤ y ∧ ∃ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) (μ : ℝ), 2 ≤ d ∧ x ≤ (d : ℝ) ∧ 0 < μ ∧ B.det ≠ 0 ∧ y ^ d * (B.det) ^ 2 ≤ μ ^ d ∧ ∀ z : Fin d → ℤ, z ≠ 0 → μ ≤ ∑ i : Fin d, (∑ j : Fin d, B i j * (z j : ℝ)) ^ 2

private def evenLattice (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => if i = j then (if i = Fin.last n then 2 else 1)
    else if i = Fin.last n then -1 else 0

private theorem evenLattice_det (n : ℕ) : (evenLattice n).det = 2 := by
  have triangular : (evenLattice n).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have hi : i ≠ Fin.last n :=
      Fin.lt_last_iff_ne_last.mp (lt_of_lt_of_le hij (Fin.le_last _))
    simp only [evenLattice, ne_of_lt hij, hi, if_false]
  rw [Matrix.det_of_isLowerTriangular _ triangular, Fin.prod_univ_castSucc]
  have diagonal (i : Fin n) : evenLattice n i.castSucc i.castSucc = 1 := by
    simp only [evenLattice, Fin.castSucc_ne_last, if_false, ↓reduceIte]
  have lastDiagonal : evenLattice n (Fin.last n) (Fin.last n) = 2 := by
    simp only [evenLattice, ↓reduceIte]
  simp only [diagonal, lastDiagonal, Finset.prod_const_one, one_mul]

private theorem evenLattice_shortest {n : ℕ} (z : Fin (n + 1) → ℤ) (hz : z ≠ 0) :
    (2 : ℝ) ≤ ∑ i : Fin (n + 1), (∑ j, evenLattice n i j * (z j : ℝ)) ^ 2 := by
  let w (i : Fin (n + 1)) : ℤ :=
    if i = Fin.last n then 2 * z i - ∑ j : Fin n, z j.castSucc else z i
  have hfront (i : Fin n) : w i.castSucc = z i.castSucc := by
    simp only [w, Fin.castSucc_ne_last, if_false]
  have hlast : w (Fin.last n) = 2 * z (Fin.last n) - ∑ j : Fin n, z j.castSucc := by
    simp only [w, if_pos rfl]
  have hw : ∃ i, w i ≠ 0 := by
    by_contra! hh
    apply hz
    have hzfront (i : Fin n) : z i.castSucc = 0 := (hfront i).symm.trans (hh _)
    funext i
    refine Fin.lastCases ?_ hzfront i
    have hl := hh (Fin.last n)
    rw [hlast] at hl
    simp only [hzfront, Finset.sum_const_zero, sub_zero] at hl
    exact (mul_eq_zero.mp hl).resolve_left (by norm_num)
  have hwSum : Even (∑ i, w i) := by
    refine ⟨z (Fin.last n), ?_⟩
    rw [Fin.sum_univ_castSucc, hlast]
    simp only [hfront]
    ring
  have hev (a : ℤ) : Even (a^2 - a) := by
    rcases Int.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨2*k^2-k, ?_⟩
      rw [hk]
      ring
    · refine ⟨2*k^2+k, ?_⟩
      rw [hk]
      ring
  have hSumDiff (s : Finset (Fin (n + 1))) : Even (∑ i ∈ s, ((w i)^2 - w i)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact ⟨0, rfl⟩
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hev _).add ih
  have hwSq : Even (∑ i, (w i)^2) := by
    simpa only [Finset.sum_sub_distrib, sub_add_cancel] using (hSumDiff Finset.univ).add hwSum
  obtain ⟨i, hi⟩ := hw
  have hp : 0 < ∑ j, (w j)^2 :=
    (sq_pos_iff.mpr hi).trans_le (Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i))
  have hlo : (2 : ℤ) ≤ ∑ j, (w j)^2 := by
    rcases hwSq with ⟨k, hk⟩
    omega
  have hm (i) : (∑ j, evenLattice n i j * (z j : ℝ)) = (w i : ℝ) := by
    by_cases hx : i = Fin.last n
    · subst i
      rw [Fin.sum_univ_castSucc, hlast]
      simp only [evenLattice, (Fin.castSucc_ne_last _).symm, if_pos rfl, if_false,
        ↓reduceIte, neg_one_mul, Finset.sum_neg_distrib, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_sum]
      ring
    · simp only [evenLattice, hx, if_false, w, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [hm]
  exact_mod_cast hlo

theorem target_point : pareto_pred (64) (1957/1000) := by
  refine ⟨by norm_num, by norm_num, 64, evenLattice 63, 2, by norm_num, le_rfl, by norm_num, ?_, ?_, ?_⟩
  · rw [evenLattice_det]
    norm_num
  · rw [evenLattice_det]
    norm_num
  · exact evenLattice_shortest

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
