import BrouwerLaplacianSumDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace BrouwerLaplacianSumDag.SingleVectorKOneBrouwerLaplacianEliminator

open scoped BigOperators

private def incidence {n : ℕ} (e : Fin n × Fin n) (i : Fin n) : ℝ :=
  (if i = e.1 then 1 else 0) - (if i = e.2 then 1 else 0)

private theorem incidence_dot {n : ℕ} (e : Fin n × Fin n) (x : Fin n → ℝ) :
    (∑ i : Fin n, incidence e i * x i) = x e.1 - x e.2 := by
  simp [incidence, sub_mul, Finset.sum_sub_distrib, ite_mul]

private theorem incidence_pair_bound {n : ℕ} (e f : Fin n × Fin n)
    (he : e.1 < e.2) (hf : f.1 < f.2) (hne : e ≠ f) :
    |(∑ i : Fin n, incidence e i * incidence f i)| ≤ 1 := by
  rw [incidence_dot]
  have hdiag : ¬ (e.1 = f.1 ∧ e.2 = f.2) := fun h => hne (Prod.ext h.1 h.2)
  have hrev : ¬ (e.1 = f.2 ∧ e.2 = f.1) := by
    rintro ⟨h₁, h₂⟩
    exact (ne_of_lt he) (le_antisymm he.le (by simpa [h₁, h₂] using hf.le))
  unfold incidence
  split_ifs <;> simp_all

private theorem incidence_pair_self {n : ℕ} (e : Fin n × Fin n) (he : e.1 ≠ e.2) :
    (∑ i : Fin n, incidence e i * incidence e i) = 2 := by
  rw [incidence_dot]
  norm_num [incidence, he, Ne.symm he]

private theorem pair_energy {n : ℕ} (e f : Fin n × Fin n) (he : e.1 < e.2)
    (hf : f.1 < f.2) (d : (Fin n × Fin n) → ℝ) :
    d e * d f * (∑ i : Fin n, incidence e i * incidence f i) ≤
      |d e| * |d f| + if e = f then (d e)^2 else 0 := by
  by_cases h : e = f
  · subst f
    rw [incidence_pair_self e (ne_of_lt he)]
    simp only [eq_self, ite_true]
    nlinarith only [sq_abs (d e)]
  · rw [ite_eq_right h, add_zero]
    calc
      _ ≤ |d e * d f * (∑ i : Fin n, incidence e i * incidence f i)| := le_abs_self _
      _ = |d e| * |d f| * |(∑ i : Fin n, incidence e i * incidence f i)| := by simp only [abs_mul]
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (incidence_pair_bound e f he hf h)

private theorem energy_le {n : ℕ} (E : Finset (Fin n × Fin n)) (x : Fin n → ℝ)
    (hE : ∀ e ∈ E, e.1 < e.2) (hx : ∑ i : Fin n, (x i)^2 = 1) :
    (∑ e ∈ E, (x e.1 - x e.2)^2) ≤ (E.card : ℝ) + 1 := by
  classical
  let d (e : Fin n × Fin n) := x e.1 - x e.2
  let S : ℝ := ∑ e ∈ E, (d e)^2
  let y (i : Fin n) := ∑ e ∈ E, d e * incidence e i
  have hdot : (∑ i : Fin n, x i * y i) = S := by
    simp only [y]
    simp_rw [Finset.mul_sum, mul_left_comm (x _)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.mul_sum]
    simp_rw [mul_comm (x _), incidence_dot]
    exact (pow_two (d e)).symm
  have hexpand : (∑ i : Fin n, (y i)^2) =
      ∑ e ∈ E, ∑ f ∈ E, d e * d f * (∑ i : Fin n, incidence e i * incidence f i) := by
    calc
      _ = ∑ i : Fin n, ∑ e ∈ E, ∑ f ∈ E, d e * d f * (incidence e i * incidence f i) := by
        simp only [y, pow_two]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun e _ => ?_
        refine Finset.sum_congr rfl fun f _ => ?_
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
  have hsum : (∑ e ∈ E, ∑ f ∈ E, (|d e| * |d f| + (if e = f then (d e)^2 else 0))) =
      (∑ e ∈ E, |d e|)^2 + S := by
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun e he => by simp [he]
  have hs₁ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  rw [hdot, hx, one_mul, hexpand] at hs₁
  have hs₂ : (∑ e ∈ E, |d e|)^2 ≤ (E.card : ℝ) * S := by
    simpa [S, sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ)) (fun e => |d e|)
  have hs₃ := hs₁.trans (Finset.sum_le_sum fun e he =>
    Finset.sum_le_sum fun f hf => pair_energy e f (hE e he) (hE f hf) d)
  rw [hsum] at hs₃
  have hineq : S * S ≤ ((E.card : ℝ) + 1) * S := by nlinarith only [hs₂, hs₃]
  change S ≤ (E.card : ℝ) + 1
  by_cases hs : 0 < S
  · exact le_of_mul_le_mul_right hineq hs
  · have hc : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
    linarith only [le_of_not_gt hs, hc]

theorem k1_brouwer_laplacian_ok : BrouwerLaplacianSumDag.Specs.SingleVectorKOneBrouwerLaplacianEliminatorSpec := by
  intro n _ G _ u hu
  let E := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2)
  have hu₀ : (∑ i : Fin n, (u 0 i)^2) = 1 := by simpa [pow_two] using hu 0 0
  have he : ∀ e ∈ E, e.1 < e.2 := fun e he => (Finset.mem_filter.mp he).2.1
  simpa [E] using energy_le E (u 0) he hu₀

end BrouwerLaplacianSumDag.SingleVectorKOneBrouwerLaplacianEliminator
