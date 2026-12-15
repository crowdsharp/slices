import MaysTheoremDag.Specs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic
namespace MaysTheoremDag.BalancedTieZeroWitness
open MaysTheoremDag.Specs

private theorem ternary {n : ℕ} {v : Fin n → ℤ} (hv : IsTernaryProfile v) (i : Fin n) :
    v i = -1 ∨ v i = 0 ∨ v i = 1 := by
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hv i

private theorem voteSum {n : ℕ} {v : Fin n → ℤ} (hv : IsTernaryProfile v) :
    (∑ i : Fin n, v i) = (posCount v : ℤ) - (negCount v : ℤ) := by
  calc
    _ = ∑ i : Fin n, ((if v i = 1 then (1 : ℤ) else 0) -
        (if v i = -1 then (1 : ℤ) else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases ternary hv i with hi | hi | hi <;> simp [hi]
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      simp [posCount, negCount]

theorem balanced_tie_zero_ok : BalancedTieZeroWitnessSpec := by
  intro n f anonymous neutral v hv hsum
  let negv : Fin n → ℤ := fun i => -v i
  let fiber := fun (w : Fin n → ℤ) (a : ℤ) => Finset.univ.filter (fun i => w i = a)
  have balanced : posCount v = negCount v := by have := voteSum hv; omega
  have counts (a : ℤ) : (fiber negv a).card = (fiber v a).card := by
    by_cases ha : a = 1
    · subst a
      have h : fiber negv 1 = fiber v (-1) := by
        ext i
        simp only [fiber, negv, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      exact (congrArg Finset.card h).trans balanced.symm
    · by_cases hb : a = -1
      · subst a
        have h : fiber negv (-1) = fiber v 1 := by
          ext i
          simp only [fiber, negv, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        exact (congrArg Finset.card h).trans balanced
      · congr 1
        ext i
        simp only [fiber, negv, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases ternary hv i with hi | hi | hi <;> omega
  have convertFiber (w : Fin n → ℤ) (a : ℤ) :
      {i // w i = a} ≃ (fiber w a : Type) :=
    Equiv.subtypeEquivProp (funext (fun i => propext (by simp [fiber])))
  let equiv (a : ℤ) : {i // negv i = a} ≃ {i // v i = a} :=
    (convertFiber negv a).trans ((Finset.equivOfCardEq (counts a)).trans (convertFiber v a).symm)
  let σ : Equiv.Perm (Fin n) := Equiv.ofFiberEquiv equiv
  have hperm : negv = v ∘ σ := by
    funext i
    exact (Equiv.ofFiberEquiv_map equiv i).symm
  have ha := anonymous v σ hv
  rw [← hperm] at ha
  have hn := neutral v hv
  change f negv = -(f v) at hn
  omega
#print axioms balanced_tie_zero_ok
end MaysTheoremDag.BalancedTieZeroWitness
