import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-maxdet-binary-dim`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Max ±1 Determinant Efficiency: Dimension n vs. |det A| / n^(n/2) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 0 < y ∧ y ≤ 1 ∧ ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), 2 ≤ n ∧ x ≤ (n : ℝ) ∧ (∀ i j, A i j = 1 ∨ A i j = -1) ∧ y * (n : ℝ) ^ ((n : ℝ) / 2) ≤ |A.det|

private theorem hadamardDouble (m : ℕ) (A : Matrix (Fin (2*m)) (Fin (2*m)) ℝ)
    (hA : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hdet : |A.det| = (↑(2*m) : ℝ)^m) :
    ∃ B : Matrix (Fin (2*(2*m))) (Fin (2*(2*m))) ℝ,
      (∀ i j, B i j = 1 ∨ B i j = -1) ∧ |B.det| = (↑(2*(2*m)) : ℝ)^(2*m) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
  have hH : ∀ i j, H i j = 1 ∨ H i j = -1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [H]
  have hHd : |H.det| = 2 := by norm_num [H, Matrix.det_fin_two_of]
  let e : Fin 2 × Fin (2*m) ≃ Fin (2*(2*m)) := finProdFinEquiv
  let B := Matrix.reindex e e (Matrix.kronecker H A)
  refine ⟨B, fun i j => ?_, ?_⟩
  · change H (e.symm i).1 (e.symm j).1 * A (e.symm i).2 (e.symm j).2 = 1 ∨
      H (e.symm i).1 (e.symm j).1 * A (e.symm i).2 (e.symm j).2 = -1
    rcases hH (e.symm i).1 (e.symm j).1 with h | h <;>
      rcases hA (e.symm i).2 (e.symm j).2 with k | k <;> norm_num [h, k]
  · rw [show B.det = (Matrix.kronecker H A).det from Matrix.det_reindex_self ..,
      show (Matrix.kronecker H A).det = _ from Matrix.det_kronecker H A, abs_mul, abs_pow, abs_pow, Fintype.card_fin, Fintype.card_fin, hHd, hdet]
    simp only [← pow_mul, mul_comm m 2, Nat.cast_mul, Nat.cast_ofNat, mul_pow]

private theorem hadamardOrder (m : ℕ) (hm : ∃ k : ℕ, m = 2^k) :
    ∃ A : Matrix (Fin (2*m)) (Fin (2*m)) ℝ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ |A.det| = (↑(2*m) : ℝ)^m := by
  obtain ⟨k, rfl⟩ := hm
  induction k with
  | zero =>
    refine ⟨!![1, 1; 1, -1], ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num
    · rw [Matrix.det_fin_two]
      norm_num
  | succ k ih =>
    obtain ⟨A,hA,hd⟩ := ih
    rw [pow_succ, mul_comm (2^k) 2]
    exact hadamardDouble _ A hA hd

theorem target_point : pareto_pred (1024) (1) := by
  refine ⟨by norm_num, by norm_num, le_rfl, 1024, ?_⟩
  obtain ⟨A, hA, hdet⟩ := hadamardOrder (2 ^ (9 : ℕ)) ⟨9, rfl⟩
  refine ⟨A, by decide, by norm_num, hA, ?_⟩
  rw [one_mul]
  have hexp : ((1024 : ℝ) / 2) = ((512 : ℕ) : ℝ) := by norm_num
  change (1024 : ℝ) ^ ((1024 : ℝ) / 2) ≤ |A.det|
  rw [hexp, Real.rpow_natCast]
  exact le_of_eq hdet.symm

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
