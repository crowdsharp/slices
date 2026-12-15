import AlonJaegerTarsiDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

open scoped Classical

namespace AlonJaegerTarsiDag.UpperTriangularAllNAlonJaegerTarsiEliminator

open scoped BigOperators

private theorem triangular_solution {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p)
    (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod p))
    (htri : ∀ i j, j < i → M i j = 0) (hdiag : ∀ i, M i i ≠ 0) :
    Specs.HasNowhereZeroInOut p n M := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    let tail : Matrix (Fin n) (Fin n) (ZMod p) := fun i j => M i.succ j.succ
    obtain ⟨x, hx, hMx⟩ := ih tail
      (fun i j hij => htri i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)) (fun i => hdiag i.succ)
    let leftover := ∑ j : Fin n, M 0 j.succ * x j
    have h₂ : (2 : ZMod p) ≠ 0 := by
      intro h
      have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp h
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hdiv
      omega
    have first : ∃ x₀ : ZMod p, x₀ ≠ 0 ∧ M 0 0 * x₀ + leftover ≠ 0 := by
      by_cases h : M 0 0 * 1 + leftover = 0
      · refine ⟨2, h₂, fun h' => hdiag 0 ?_⟩
        linear_combination h' - h
      · exact ⟨1, one_ne_zero, h⟩
    obtain ⟨x₀, hx₀, hrow₀⟩ := first
    refine ⟨Fin.cons x₀ x, ?_, ?_⟩
    · intro i
      exact Fin.cases hx₀ (fun j => hx j) i
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, leftover] using hrow₀
      · have hM0 : M j.succ 0 = 0 := htri _ _ (by
          change (0 : Fin (n + 1)).val < j.succ.val
          simpa only [Fin.val_zero, Fin.val_succ] using Nat.zero_lt_succ j.val)
        simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hM0, zero_mul, zero_add,
          tail] using hMx j
theorem upper_triangular_ajt_ok : AlonJaegerTarsiDag.Specs.UpperTriangularAllNAlonJaegerTarsiEliminatorSpec := by
  intro p n _ M hp _ htri hdiag
  exact triangular_solution hp n M htri hdiag

end AlonJaegerTarsiDag.UpperTriangularAllNAlonJaegerTarsiEliminator
