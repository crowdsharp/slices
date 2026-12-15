import PinskerKlTvDag.Specs
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace PinskerKlTvDag.PartitionLogSumKlCoarseningWitness

private theorem logSum {α : Type} (s : Finset α) (P Q : α → ℝ)
    (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 < Q i) :
    (∑ i ∈ s, P i) * Real.log ((∑ i ∈ s, P i) / (∑ i ∈ s, Q i)) ≤
      ∑ i ∈ s, P i * Real.log (P i / Q i) := by
  by_cases hs : s.Nonempty
  · let p := ∑ i ∈ s, P i
    let q := ∑ i ∈ s, Q i
    have hq : 0 < q := Finset.sum_pos (fun i _ => hQ i) hs
    have hqsum : ∑ i ∈ s, Q i / q = 1 := by
      rw [← Finset.sum_div]
      exact div_self hq.ne'
    have hm : (∑ i ∈ s, (Q i / q) * (P i / Q i)) = p / q := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl ?_
      intro i _
      field_simp [hq.ne', (hQ i).ne']
    have hj := Real.convexOn_mul_log.map_sum_le (t := s) (p := fun i => P i / Q i)
      (w := fun i => Q i / q) (fun i _ => div_nonneg (hQ i).le hq.le) hqsum
      (fun i _ => div_nonneg (hP i) (hQ i).le)
    simp only [smul_eq_mul, hm] at hj
    change p * Real.log (p / q) ≤ _
    calc
      _ = q * (p / q * Real.log (p / q)) := by field_simp [hq.ne']
      _ ≤ q * (∑ i ∈ s, (Q i / q) * (P i / Q i * Real.log (P i / Q i))) :=
        mul_le_mul_of_nonneg_left hj hq.le
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        field_simp [hq.ne', (hQ i).ne']
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

theorem partition_log_sum_kl_ok : Specs.PartitionLogSumKlCoarseningWitnessSpec := by
  classical
  intro n P Q A h hp hq _ _ _
  have hA := logSum A P Q (fun i => (h i).1) (fun i => (h i).2)
  have hAc := logSum (Finset.univ \ A) P Q (fun i => (h i).1) (fun i => (h i).2)
  have hPc : (∑ i ∈ Finset.univ \ A, P i) = 1 - ∑ i ∈ A, P i :=
    eq_sub_of_add_eq ((Finset.sum_sdiff (f := P) (Finset.subset_univ A)).trans hp)
  have hQc : (∑ i ∈ Finset.univ \ A, Q i) = 1 - ∑ i ∈ A, Q i :=
    eq_sub_of_add_eq ((Finset.sum_sdiff (f := Q) (Finset.subset_univ A)).trans hq)
  rw [hPc, hQc] at hAc
  calc
    _ ≤ (∑ i ∈ A, P i * Real.log (P i / Q i)) +
      ∑ i ∈ Finset.univ \ A, P i * Real.log (P i / Q i) := add_le_add hA hAc
    _ = _ := by rw [add_comm, Finset.sum_sdiff (Finset.subset_univ A)]

#print axioms partition_log_sum_kl_ok
end PinskerKlTvDag.PartitionLogSumKlCoarseningWitness
