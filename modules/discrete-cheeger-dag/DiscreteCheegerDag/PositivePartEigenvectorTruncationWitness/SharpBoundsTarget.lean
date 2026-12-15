/- The positive-part energy estimate is adapted from CrowdSharp verified record #5121,
   credited to albenweeks. -/
import DiscreteCheegerDag.Specs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace DiscreteCheegerDag.PositivePartEigenvectorTruncationWitness

private theorem edgeSwap {n : ℕ} (A : Fin n → Fin n → Bool) (sym : ∀ u v,A u v=A v u)
    (F : Fin n → Fin n → ℝ) :
    (∑ u,∑ v,if A u v=true then F v u else 0) = ∑ u,∑ v,if A u v=true then F u v else 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [sym j i]))

private theorem degSum {n d : ℕ} (A : Fin n → Fin n → Bool)
    (deg : ∀ u,(Finset.univ.filter (fun v => A u v=true)).card=d) (f : Fin n → ℝ) :
    (∑ u,∑ v,if A u v=true then f u else 0) = (d:ℝ)*∑ u,f u := by
  simp only [← Finset.sum_filter,Finset.sum_const,deg,nsmul_eq_mul,Finset.mul_sum]

private theorem positivePartEnergy :
  (∀ (n d : ℕ) (adj : Fin n → Fin n → Bool) (f : Fin n → ℝ) (μ₂ : ℝ),
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = d) →
    (∀ u : Fin n, (d : ℝ) * f u - (∑ v : Fin n, if adj u v = true then f v else 0) = μ₂ * f u) →
    let g : Fin n → ℝ := fun u => max (f u) 0
    ((1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, (if adj u v = true then (g u - g v) ^ 2 else 0)) ≤
      μ₂ * (∑ u : Fin n, (g u) ^ 2)) := by
  classical
  intro n d A f m sym deg eig
  let g (u : Fin n) := max (f u) 0
  change (1/2:ℝ)*(∑ u,∑ v,if A u v=true then (g u-g v)^2 else 0) ≤ m*∑ u,g u^2
  have edge (u v : Fin n) : (g u-g v)^2 ≤ (f u-f v)*(g u-g v) := by
    dsimp [g]
    rcases le_total (f u) 0 with hu|hu <;> rcases le_total (f v) 0 with hv|hv <;>
      simp [max_eq_left,max_eq_right, *] <;> first | nlinarith | nlinarith [mul_nonpos_of_nonpos_of_nonneg hu hv] | nlinarith [mul_nonpos_of_nonneg_of_nonpos hu hv]
  let t (u v : Fin n) := (f u-f v)*g u
  have calcE : (∑ u,∑ v,if A u v=true then (g u-g v)^2 else 0) ≤
      (∑ u,∑ v,if A u v=true then t u v else 0)+(∑ u,∑ v,if A u v=true then t v u else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro u _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v _
    cases h : A u v <;> simp [t] <;> nlinarith [edge u v]
  have one (u : Fin n) : (∑ v,if A u v=true then t u v else 0) = m*g u^2 := by
    have conv (v : Fin n) : (if A u v=true then t u v else 0) =
        ((if A u v=true then f u else 0)-(if A u v=true then f v else 0))*g u := by cases h : A u v <;> simp [t]
    simp_rw [conv]
    rw [← Finset.sum_mul,Finset.sum_sub_distrib]
    rw [← Finset.sum_filter,Finset.sum_const,deg,nsmul_eq_mul,eig]
    dsimp [g]
    rcases le_total (f u) 0 with hu|hu <;> simp [max_eq_left,max_eq_right, *] <;> ring
  rw [edgeSwap A sym t] at calcE
  simp_rw [one] at calcE
  rw [← Finset.mul_sum] at calcE
  linarith


private theorem nonemptyPositive {n : ℕ} (f : Fin n → ℝ)
    (hsum : ∑ i, f i = 0) (hnz : ∃ i, f i ≠ 0) :
    (Finset.univ.filter (fun i => 0 < f i)).Nonempty := by
  classical
  by_contra hempty
  have hn (i : Fin n) : f i ≤ 0 := by
    apply le_of_not_gt
    intro hi
    exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hs : (∑ i, -f i) = 0 := by rw [Finset.sum_neg_distrib, hsum, neg_zero]
  obtain ⟨i, hi⟩ := hnz
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => neg_nonneg.mpr (hn i))).mp hs i (Finset.mem_univ i)
  exact hi (neg_eq_zero.mp h)

theorem pos_part_eigvec_ok : Specs.PositivePartEigenvectorTruncationWitnessSpec := by
  classical
  intro n d A f m _ _ _ _ hsym hdeg hsum hnz heig
  have finish (v : Fin n → ℝ) (hvSum : ∑ i, v i = 0) (hvNz : ∃ i, v i ≠ 0)
      (hvsize : 2 * (Finset.univ.filter (fun i => 0 < v i)).card ≤ n)
      (hvEig : ∀ u, (d : ℝ) * v u - ∑ j, (if A u j = true then v j else 0) = m * v u) :
      ∃ g : Fin n → ℝ, (∀ u, 0 ≤ g u) ∧
        1 ≤ (Finset.univ.filter (fun u => 0 < g u)).card ∧
        2 * (Finset.univ.filter (fun u => 0 < g u)).card ≤ n ∧
        ((1 / 2 : ℝ) * ∑ u, ∑ j, if A u j = true then (g u - g j) ^ 2 else 0) ≤
          m * ∑ u, g u ^ 2 := by
    refine ⟨fun u => max (v u) 0, fun u => le_max_right _ _, ?_, ?_, ?_⟩
    · simpa [lt_max_iff] using (nonemptyPositive v hvSum hvNz).card_pos
    · simpa [lt_max_iff] using hvsize
    · exact positivePartEnergy n d A v m hsym hdeg hvEig
  let P := Finset.univ.filter (fun i => 0 < f i)
  let N := Finset.univ.filter (fun i => 0 < -f i)
  by_cases hP : 2 * P.card ≤ n
  · exact finish f hsum hnz hP heig
  · have hdisj : Disjoint P N := by
      rw [Finset.disjoint_left]
      intro i hi hj
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      linarith
    have hcard : P.card + N.card ≤ n := by
      rw [← Finset.card_union_of_disjoint hdisj]
      simpa using (Finset.card_le_card (Finset.subset_univ (P ∪ N)))
    have hNegSum : (∑ i, -f i) = 0 := by rw [Finset.sum_neg_distrib, hsum, neg_zero]
    have hNegNz : ∃ i, -f i ≠ 0 := by
      obtain ⟨i, hi⟩ := hnz
      exact ⟨i, neg_ne_zero.mpr hi⟩
    have hNegEig (u : Fin n) :
        (d : ℝ) * (-f u) - ∑ j, (if A u j = true then -f j else 0) = m * (-f u) := by
      have hpoint (j : Fin n) : (if A u j = true then -f j else 0) =
          -(if A u j = true then f j else 0) := by cases A u j <;> simp
      simp_rw [hpoint, Finset.sum_neg_distrib]
      linarith only [heig u]
    exact finish (fun i => -f i) hNegSum hNegNz (show 2 * N.card ≤ n by omega) hNegEig

end DiscreteCheegerDag.PositivePartEigenvectorTruncationWitness

#print axioms DiscreteCheegerDag.PositivePartEigenvectorTruncationWitness.pos_part_eigvec_ok
