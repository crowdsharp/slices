import PinskerKlTvDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace PinskerKlTvDag.ScheffePositiveExcessTvIdentityAdapter


theorem scheffe_tv_identity_ok : PinskerKlTvDag.Specs.ScheffePositiveExcessTvIdentityAdapterSpec := by
  classical
  intro n P Q hP hQ
  dsimp only
  have h (i : Fin n) :
      |P i - Q i| + (P i - Q i) = 2 * (if Q i ≤ P i then P i - Q i else 0) := by
    by_cases hi : Q i ≤ P i
    · rw [ite_eq_left hi, abs_of_nonneg (sub_nonneg.mpr hi)]
      ring
    · rw [ite_eq_right hi, abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hi))]
      ring
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun i _ => h i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hP, hQ, sub_self, add_zero,
    ← Finset.mul_sum, ← Finset.sum_filter] at hsum
  linarith only [hsum]

end PinskerKlTvDag.ScheffePositiveExcessTvIdentityAdapter
