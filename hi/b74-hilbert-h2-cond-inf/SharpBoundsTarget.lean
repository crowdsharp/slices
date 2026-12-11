import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/hi/b74-hilbert-h2-cond-inf/ (exclude .lake/) -/


namespace SharpBounds

/-- Infinity-norm condition number `‖H₂‖_∞ * ‖H₂⁻¹‖_∞ = (3/2) * 18 = 27 ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun i j => 1 / ((i.val + j.val + 1 : ℕ) : ℝ))
  let Hinv : Matrix (Fin 2) (Fin 2) ℝ := ![![4, -6], ![-6, 12]]
  H * Hinv = 1 ∧
  (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 => ∑ j : Fin 2, |H i j|)) *
  (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 => ∑ j : Fin 2, |Hinv i j|)) ≤ C

theorem target_bound : target_pred (27) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun i j => 1/(i.val+j.val+1:ℕ))
  let J : Matrix (Fin 2) (Fin 2) ℝ := ![![4,-6],![-6,12]]
  let G : Matrix (Fin 2) (Fin 2) ℝ := !![1,1/2;1/2,1/3]
  change H*J=1 ∧ (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 => ∑ j : Fin 2, |H i j|)) *
    (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 => ∑ j : Fin 2, |J i j|)) ≤ 27
  have hG : H = G := by
    rw [Matrix.eta_fin_two H]
    norm_num [H,G,Matrix.of_apply]
  rw [hG]
  constructor
  · change (!![1,1/2;1/2,1/3] : Matrix (Fin 2) (Fin 2) ℝ) * !![4,-6;-6,12] = 1
    norm_num [Matrix.mul_fin_two]
    exact Matrix.one_fin_two.symm
  · have hg : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 => ∑ j : Fin 2, |G i j|) ≤ 3/2 := by
      apply Finset.sup'_le _ _
      intro i _
      fin_cases i <;> norm_num [G,Fin.sum_univ_two,
        abs_of_nonneg (show (0:ℝ) ≤ 1/2 by norm_num),
        abs_of_nonneg (show (0:ℝ) ≤ 1/3 by norm_num)]
    have hj : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 => ∑ j : Fin 2, |J i j|) ≤ 18 := by
      apply Finset.sup'_le _ _
      intro i _
      fin_cases i <;> norm_num [J,Fin.sum_univ_two]
    have hj₀ : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 => ∑ j : Fin 2, |J i j|) :=
      le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.le_sup' (fun i : Fin 2 => ∑ j : Fin 2, |J i j|) (Finset.mem_univ (0:Fin 2)))
    exact (mul_le_mul hg hj hj₀ (by norm_num)).trans (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
