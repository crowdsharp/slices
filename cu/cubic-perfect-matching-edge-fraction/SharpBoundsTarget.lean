import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Cubic Graph Perfect-Matching Edge Coverage Fraction (|M| / |E| = C for Every Perfect Matching M) (`cubic-perfect-matching-edge-fraction`):
    Exact fraction C = 1/3 of edges covered by each perfect matching in a cubic graph. -/
def CubicPerfectMatchingEdgeFractionBound (C : ℝ) : Prop :=
  ∀ (n m : ℕ) (u v : Fin m → Fin n) (M : Fin m → Bool),
    2 ≤ n → 1 ≤ m →
    (∀ e : Fin m, u e ≠ v e) →
    (∀ x : Fin n, ((Finset.univ.filter (fun e : Fin m => u e = x ∨ v e = x)).card) = 3) →
    (∀ x : Fin n, ((Finset.univ.filter (fun e : Fin m => M e = true ∧ (u e = x ∨ v e = x))).card) = 1) →
    C * (m : ℝ) ≤ ((Finset.univ.filter (fun e : Fin m => M e = true)).card : ℝ)

end SharpBounds

namespace SharpBounds
private theorem incidence {n m : ℕ} (u v : Fin m → Fin n) (diff : ∀ e,u e ≠ v e)
    (P : Fin m → Prop) [DecidablePred P] :
    (∑ x : Fin n,(Finset.univ.filter (fun e => P e ∧ (u e=x ∨ v e=x))).card) =
      2 * (Finset.univ.filter P).card := by
  classical
  calc
    _ = ∑ x : Fin n, ∑ e : Fin m, if P e ∧ (u e=x ∨ v e=x) then 1 else 0 := by simp [Finset.sum_boole]
    _ = ∑ e : Fin m, ∑ x : Fin n, if P e ∧ (u e=x ∨ v e=x) then 1 else 0 := Finset.sum_comm
    _ = ∑ e : Fin m, if P e then 2 else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : P e
      · simp only [h,true_and,ite_true]
        rw [Finset.sum_boole]
        have hf : Finset.univ.filter (fun x => u e=x ∨ v e=x) = {u e,v e} := by ext; simp [eq_comm]
        simp [hf,diff e]
      · simp [h]
    _ = 2 * (Finset.univ.filter P).card := by
      rw [← Finset.sum_filter]
      simp [Nat.mul_comm]

theorem target_bound : CubicPerfectMatchingEdgeFractionBound (1/3) := by
  intro n m u v M hn hm diff deg mat
  have tot := incidence u v diff (fun _ => True)
  simp [deg] at tot
  have sel := incidence u v diff (fun e => M e = true)
  simp [mat] at sel
  have eqn : m = 3*(Finset.univ.filter (fun e => M e=true)).card := by omega
  have realEq := congrArg (fun a : ℕ => (a:ℝ)) eqn
  push_cast at realEq
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
