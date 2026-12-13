import BrouwerLaplacianSumDag.Specs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

namespace BrouwerLaplacianSumDag.SingleVectorKOneBrouwerLaplacianEliminator

open BrouwerLaplacianSumDag.Specs

private noncomputable def edgeVector {n : ℕ} (p : Fin n × Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single p.1 1 - EuclideanSpace.single p.2 1

private theorem edge_inner_abs {n : ℕ} {p q : Fin n × Fin n}
    (hp : p.1 < p.2) (hq : q.1 < q.2) :
    |inner ℝ (edgeVector p) (edgeVector q)| ≤ if p = q then 2 else 1 := by
  simp only [edgeVector, inner_sub_left, inner_sub_right, EuclideanSpace.inner_single_left]
  by_cases h : p = q
  · subst q
    norm_num [hp.ne, hp.ne.symm]
  rw [if_neg h]
  by_cases h₁ : p.1 = q.1 <;> by_cases h₂ : p.1 = q.2 <;>
    by_cases h₃ : p.2 = q.1 <;> by_cases h₄ : p.2 = q.2
  all_goals first
    | exact False.elim (h (Prod.ext h₁ h₄))
    | exact False.elim (hp.ne (h₁.trans h₃.symm))
    | exact False.elim (hp.ne (h₂.trans h₄.symm))
    | exact False.elim (hq.ne (h₁.symm.trans h₂))
    | exact False.elim (hq.ne (h₃.symm.trans h₄))
    | exact False.elim (lt_asymm hp (by simpa only [← h₂, ← h₃] using hq))
    | norm_num [h₁, h₂, h₃, h₄, hp.ne, hq.ne, eq_comm]

private theorem ordered_edge_energy {n : ℕ} (s : Finset (Fin n × Fin n))
    (hs : ∀ p ∈ s, p.1 < p.2) (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ ^ 2 = 1) :
    (∑ p ∈ s, (x p.1 - x p.2) ^ 2) ≤ (s.card : ℝ) + 1 := by
  classical
  let z (p : Fin n × Fin n) := x p.1 - x p.2
  let T := ∑ p ∈ s, z p ^ 2
  let y := ∑ p ∈ s, z p • edgeVector p
  have hInner : inner ℝ x y = T := by
    simp [y, T, inner_sum, real_inner_smul_right, edgeVector, inner_sub_right,
      EuclideanSpace.inner_single_right, z, pow_two]
  have hExpand :
      ‖y‖ ^ 2 = ∑ p ∈ s, ∑ q ∈ s, z p * z q * inner ℝ (edgeVector p) (edgeVector q) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [y, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [real_inner_comm (edgeVector p) (edgeVector q)]
  let w (p q : Fin n × Fin n) : ℝ := if p = q then 2 else 1
  have hW (p : Fin n × Fin n) (hp : p ∈ s) : ∑ q ∈ s, w p q = (s.card : ℝ) + 1 := by
    have he (q : Fin n × Fin n) : w p q = 1 + if q = p then 1 else 0 := by
      by_cases h : q = p
      · subst q
        norm_num [w]
      · simp [w, h, Ne.symm h]
    simp [he, Finset.sum_add_distrib, hp]
  have hPair (p) (hp : p ∈ s) (q) (hq : q ∈ s) :
      z p * z q * inner ℝ (edgeVector p) (edgeVector q) ≤
        w p q * (z p ^ 2 + z q ^ 2) / 2 := by
    have hprod : |z p| * |z q| ≤ (z p ^ 2 + z q ^ 2) / 2 := by
      nlinarith [sq_nonneg (|z p| - |z q|), sq_abs (z p), sq_abs (z q)]
    have hw : 0 ≤ w p q := by unfold w; split <;> norm_num
    calc
      _ ≤ |z p * z q * inner ℝ (edgeVector p) (edgeVector q)| := le_abs_self _
      _ = (|z p| * |z q|) * |inner ℝ (edgeVector p) (edgeVector q)| := by simp [abs_mul]
      _ ≤ (|z p| * |z q|) * w p q :=
        mul_le_mul_of_nonneg_left (edge_inner_abs (hs p hp) (hs q hq)) (by positivity)
      _ ≤ _ := by
        rw [mul_comm (|z p| * |z q|), mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hprod hw
  have hSumL : (∑ p ∈ s, ∑ q ∈ s, w p q * z p ^ 2) = ((s.card : ℝ) + 1) * T := by
    simp_rw [← Finset.sum_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp => by rw [hW p hp]
  have hSumR : (∑ p ∈ s, ∑ q ∈ s, w p q * z q ^ 2) = ((s.card : ℝ) + 1) * T := by
    rw [Finset.sum_comm, ← hSumL]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      unfold w
      by_cases h : p = q <;> simp [h, eq_comm]
  have hY : ‖y‖ ^ 2 ≤ ((s.card : ℝ) + 1) * T := calc
    _ ≤ ∑ p ∈ s, ∑ q ∈ s, w p q * (z p ^ 2 + z q ^ 2) / 2 :=
      hExpand ▸ Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hPair p hp q hq
    _ = _ := by
      simp_rw [mul_add, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [hSumL, hSumR]
      ring
  have hCS := real_inner_mul_inner_self_le x y
  rw [hInner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx, one_mul] at hCS
  have hSq : T * T ≤ ((s.card : ℝ) + 1) * T := hCS.trans hY
  by_cases hpos : 0 < T
  · exact le_of_mul_le_mul_right hSq hpos
  · exact (not_lt.mp hpos).trans (by positivity)

theorem k1_brouwer_laplacian_ok : SingleVectorKOneBrouwerLaplacianEliminatorSpec := by
  classical
  intro n _ G _ u hu
  let s := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2)
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (u 0)
  have hx : ‖x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [x, pow_two] using hu 0 0
  have h := ordered_edge_energy s (fun _ hp => (Finset.mem_filter.mp hp).2.1) x hx
  simpa [s, x, Fin.sum_univ_one] using h

#print axioms k1_brouwer_laplacian_ok

end BrouwerLaplacianSumDag.SingleVectorKOneBrouwerLaplacianEliminator
