import BergeFulkerson6matchingsDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open scoped Classical

namespace BergeFulkerson6matchingsDag.CubicHandshakingTwoMEqualsThreeNWitness


theorem cubic_handshaking_2m_3n_ok : BergeFulkerson6matchingsDag.Specs.CubicHandshakingTwoMEqualsThreeNWitnessSpec := by
  intro n m u v hne hdeg
  let inc (x : Fin n) (e : Fin m) : ℕ := if u e = x ∨ v e = x then 1 else 0
  have hr (x : Fin n) : (∑ e, inc x e) = 3 := by
    rw [← hdeg x]
    simp only [inc]
    rw [← Finset.sum_filter]
    simp
  have hc (e : Fin m) : (∑ x, inc x e) = 2 := by
    have he (x : Fin n) : inc x e = (if u e = x then 1 else 0) + (if v e = x then 1 else 0) := by
      by_cases hu : u e = x <;> by_cases hv : v e = x
      · exact (hne e (hu.trans hv.symm)).elim
      all_goals simp [inc, hu, hv]
    simp_rw [he]
    simp [Finset.sum_add_distrib]
  calc
    2 * m = ∑ _e : Fin m, 2 := by simp [Nat.mul_comm]
    _ = ∑ e : Fin m, ∑ x : Fin n, inc x e := Finset.sum_congr rfl (fun e _ => (hc e).symm)
    _ = ∑ x : Fin n, ∑ e : Fin m, inc x e := Finset.sum_comm
    _ = ∑ _x : Fin n, 3 := Finset.sum_congr rfl (fun x _ => hr x)
    _ = 3 * n := by simp [Nat.mul_comm]

end BergeFulkerson6matchingsDag.CubicHandshakingTwoMEqualsThreeNWitness
