import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Córdoba Cauchy–Schwarz L² Tube-Union Volume Inequality ((∑ |T_i|)² ≤ |⋃ T_i| · ∑_{i,j} |T_i ∩ T_j|) (`lemma-cordoba-cauchy-schwarz-tube-union-volume`): Proves Córdoba's L² Kakeya multiplicity inequality on arbitrary finite set families {T_i} via pointwise multiplicity m(x) = ∑_i 1_{x ∈ T_i}, Cauchy–Schwarz on supp(m) = ⋃ T_i, and double-counting ∑_x m(x)² = ∑_{i,j} |T_i ∩ T_j|. -/
def lemma_cordoba_cauchy_schwarz_tube_union_volume_spec : Prop :=
  ∀ {α : Type} [DecidableEq α] {m : ℕ} (T : Fin m → Finset α),
    ((∑ i : Fin m, (T i).card : ℕ) : ℝ) ^ 2 ≤
      (((Finset.univ.biUnion T).card : ℕ) : ℝ) *
      ((∑ i : Fin m, ∑ j : Fin m, (T i ∩ T j).card : ℕ) : ℝ)

theorem target_lemma : lemma_cordoba_cauchy_schwarz_tube_union_volume_spec := by
  intro α _ m T
  let U := Finset.univ.biUnion T
  let indicator (i : Fin m) (x : α) : ℝ := if x ∈ T i then 1 else 0
  let weight (x : α) : ℝ := ∑ i, indicator i x
  have sub (i : Fin m) : T i ⊆ U :=
    Finset.subset_biUnion_of_mem T (Finset.mem_univ i)
  have count (S : Finset α) (hS : S ⊆ U) :
      (∑ x ∈ U, if x ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
    have hf : U.filter (fun x => x ∈ S) = S := by
      ext x
      exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨hS h,h⟩⟩
    rw [← Finset.sum_filter, hf]
    simp
  have firstMoment : (∑ x ∈ U, weight x) = ∑ i, ((T i).card : ℝ) := by
    simp only [weight]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => count (T i) (sub i))
  have secondMoment : (∑ x ∈ U, (weight x)^2) =
      ∑ i, ∑ j, ((T i ∩ T j).card : ℝ) := by
    calc
      _ = ∑ x ∈ U, ∑ i, ∑ j, indicator i x * indicator j x := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [weight, pow_two, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, ∑ x ∈ U, indicator i x * indicator j x := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        calc
          _ = ∑ x ∈ U, if x ∈ T i ∩ T j then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro x _
            by_cases hi : x ∈ T i <;> by_cases hj : x ∈ T j <;>
              simp [indicator, Finset.mem_inter, hi, hj]
          _ = _ := count _ (Finset.inter_subset_left.trans (sub i))
  simp only [Nat.cast_sum]
  rw [← firstMoment, ← secondMoment]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq U weight (fun _ => (1 : ℝ))
  simpa [U, mul_comm] using cs

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
