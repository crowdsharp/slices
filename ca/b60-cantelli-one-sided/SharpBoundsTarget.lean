import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section

open Classical

namespace SharpBounds

/-- Cantelli's one-sided inequality on finite uniform spaces (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (X : Fin n → ℝ) (t : ℝ), 0 < n → 0 < t →
    let μ : ℝ := (∑ i : Fin n, X i) / (n : ℝ)
    let v : ℝ := (∑ i : Fin n, (X i - μ) ^ 2) / (n : ℝ)
    ((Finset.univ.filter (fun i : Fin n => t ≤ X i - μ)).card : ℝ) / (n : ℝ) ≤ C * (v / (v + t ^ 2))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro n X t hn ht
  classical
  let m : ℝ := (∑ i, X i) / n
  let Y : Fin n → ℝ := fun i => X i-m
  let V : ℝ := (∑ i, Y i ^ 2) / n
  let L : ℝ := V/t
  let S := Finset.univ.filter (fun i => t ≤ Y i)
  change (S.card : ℝ) / n ≤ 1 * (V/(V+t^2))
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hL : 0 ≤ L := div_nonneg hV ht.le
  have hv : ∑ i, Y i^2 = V * (n:ℝ) := (div_mul_cancel₀ _ hn₀.ne').symm
  have hzero : ∑ i, Y i = 0 := by
    simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [m]
    field_simp <;> ring
  have hsquares : ∑ i, (Y i+L)^2 = (n:ℝ)*(V+L^2) := by
    have h (i : Fin n) : (Y i+L)^2 = Y i^2 + (2*L)*Y i + L^2 := by ring
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, hv, hzero, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hbound : (S.card:ℝ)*(t+L)^2 ≤ (n:ℝ)*(V+L^2) := by
    rw [← hsquares]
    calc
      _ = ∑ i ∈ S, (t+L)^2 := by simp
      _ ≤ ∑ i ∈ S, (Y i+L)^2 := by
        apply Finset.sum_le_sum
        intro i hi
        have him : t ≤ Y i := (Finset.mem_filter.mp hi).2
        exact pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ => sq_nonneg _
  have hcount : (S.card:ℝ) * (V+t^2) ≤ (n:ℝ)*V := by
    dsimp [L] at hbound
    field_simp at hbound
    nlinarith only [hbound]
  have hden : 0 < V+t^2 := by positivity
  rw [one_mul]
  exact (div_le_div_iff₀ hn₀ hden).2 (by simpa only [mul_comm (n:ℝ) V] using hcount)

end SharpBounds

end

#print axioms SharpBounds.target_bound
