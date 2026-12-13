import PinskerKlTvDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace PinskerKlTvDag.ReductionGate


theorem reduction_gate_ok : PinskerKlTvDag.Specs.ReductionGateSpec := by
  classical
  intro scheffe binary coarse n P Q hpos hP hQ
  let A := Finset.univ.filter (fun i : Fin n => Q i ≤ P i)
  let p := ∑ i ∈ A, P i
  let q := ∑ i ∈ A, Q i
  have hparts : (1 / 2 : ℝ) * ∑ i : Fin n, |P i - Q i| = p - q := scheffe n P Q hP hQ
  have hp0 : 0 ≤ p := Finset.sum_nonneg (fun i _ => (hpos i).1)
  have hp1 : p ≤ 1 := by
    rw [← hP]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => (hpos i).1)
  have hq1 : q ≤ 1 := by
    rw [← hQ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => (hpos i).2.le)
  have hdiff : 0 ≤ p - q := by rw [← hparts]; positivity
  have hkl : 0 ≤ ∑ i : Fin n, P i * Real.log (P i / Q i) := by
    simpa [PinskerKlTvDag.Specs.PartitionLogSumKlCoarseningWitnessSpec] using
      (coarse n P Q ∅ hpos hP hQ (by simp))
  rw [hparts]
  by_cases hzero : q = 0
  · have hA : A = ∅ := by
      by_contra hn
      have hne := Finset.nonempty_iff_ne_empty.mpr hn
      have hqpos : 0 < q := Finset.sum_pos (fun i _ => (hpos i).2) hne
      exact hqpos.ne' hzero
    have hp : p = 0 := by simp [p, hA]
    rw [hp, hzero, sub_self, zero_pow (by decide)]
    positivity
  by_cases hone : q = 1
  · have hp : p = 1 := by linarith
    rw [hp, hone, sub_self, zero_pow (by decide)]
    positivity
  have hqpos : 0 < q := lt_of_le_of_ne
    (Finset.sum_nonneg (fun i _ => (hpos i).2.le)) (Ne.symm hzero)
  have hq' : q < 1 := lt_of_le_of_ne hq1 hone
  exact (binary p q hp0 hp1 hqpos hq').trans
    (mul_le_mul_of_nonneg_left (coarse n P Q A hpos hP hQ hq') (by norm_num))

end PinskerKlTvDag.ReductionGate
