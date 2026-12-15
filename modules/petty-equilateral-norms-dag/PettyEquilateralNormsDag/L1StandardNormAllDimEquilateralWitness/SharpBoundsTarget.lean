import PettyEquilateralNormsDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace PettyEquilateralNormsDag.L1StandardNormAllDimEquilateralWitness
open scoped BigOperators

private theorem centeredWitness (d : ℕ) :
    ∃ pts : Fin (d + 2) → Fin (d + 1) → ℝ,
      (∀ i, (∑ k, |pts i k|) = 1 / 2) ∧
      (∀ i j, i ≠ j → (∑ k, |pts i k - pts j k|) = 1) := by
  induction d with
  | zero =>
    refine ⟨fun i _ => if i = 0 then -(1 / 2) else 1 / 2, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [Fin.sum_univ_one]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_one] at *
  | succ d ih =>
    obtain ⟨pts, hnorm, hdist⟩ := ih
    let q : Fin (d + 3) → Fin (d + 2) → ℝ :=
      Fin.cases (Fin.cases (1 / 2) (fun _ => 0))
        (fun i => Fin.cases 0 (pts i))
    refine ⟨q, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [q, Fin.sum_univ_succ]
      · simpa [q, Fin.sum_univ_succ] using hnorm j
    · intro i j hij
      revert hij
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_) j
        simp [q, Fin.sum_univ_succ, abs_neg, hnorm]
        norm_num
      · refine Fin.cases (fun _ => ?_) (fun j h => ?_) j
        · simp [q, Fin.sum_univ_succ, hnorm]
          norm_num
        · have hne : i ≠ j := fun e => h (congrArg Fin.succ e)
          simpa [q, Fin.sum_univ_succ] using hdist i j hne

theorem l1_norm_all_d_equilat_ok : Specs.L1StandardNormAllDimEquilateralWitnessSpec := by
  intro d hd
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨pts, _, h⟩ := centeredWitness d
    exact ⟨pts, h⟩

#print axioms l1_norm_all_d_equilat_ok
end PettyEquilateralNormsDag.L1StandardNormAllDimEquilateralWitness
