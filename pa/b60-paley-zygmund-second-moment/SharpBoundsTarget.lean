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

/-- Paley–Zygmund inequality on finite uniform spaces (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (X : Fin n → ℝ) (θ : ℝ), 0 < n → 0 ≤ θ → θ ≤ 1 → (∀ i, 0 ≤ X i) →
    let m1 : ℝ := (∑ i : Fin n, X i) / (n : ℝ)
    let m2 : ℝ := (∑ i : Fin n, (X i) ^ 2) / (n : ℝ)
    0 < m2 →
    C * (1 - θ) ^ 2 * (m1 ^ 2 / m2) ≤
      ((Finset.univ.filter (fun i : Fin n => θ * m1 < X i)).card : ℝ) / (n : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1 : ℝ) := by
  intro n X θ hn hθ hθ' hx
  classical
  let a : ℝ := ∑ i, X i
  let b : ℝ := ∑ i, X i ^ 2
  let c : ℝ := θ * (a/n)
  let S := Finset.univ.filter (fun i => c < X i)
  let T := Finset.univ.filter (fun i => ¬ c < X i)
  change 0 < b/n → 1*(1-θ)^2*((a/n)^2/(b/n)) ≤ (S.card:ℝ)/n
  intro hb
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha : 0 ≤ a := Finset.sum_nonneg (fun i _ => hx i)
  have hb₀ : 0 < b := (div_pos_iff_of_pos_right hn₀).1 hb
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hind : (T.card : ℝ) ≤ (n:ℝ) := by
    exact_mod_cast (show T.card ≤ n by simpa using Finset.card_le_card (Finset.subset_univ T))
  have hsmall : (∑ i ∈ T, X i) ≤ θ*a := by
    calc
      _ ≤ ∑ i ∈ T, c := Finset.sum_le_sum (fun i hi => le_of_not_gt (Finset.mem_filter.mp hi).2)
      _ = (T.card:ℝ)*c := by simp
      _ ≤ (n:ℝ)*c := mul_le_mul_of_nonneg_right hind hc
      _ = _ := by dsimp [c]; field_simp <;> ring
  have hsplit : (∑ i ∈ S, X i) + (∑ i ∈ T, X i) = a := by
    dsimp [S, T, a]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hcompare : (1-θ)*a ≤ ∑ i ∈ S, X i := by
    nlinarith only [hsmall, hsplit]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S X (fun _ => (1:ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
  have hbS : ∑ i ∈ S, X i ^ 2 ≤ b :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ => sq_nonneg _
  have hpower : ((1-θ)*a)^2 ≤ (S.card:ℝ)*b := by
    calc
      _ ≤ (∑ i ∈ S, X i)^2 := pow_le_pow_left₀ (by positivity) hcompare _
      _ ≤ _ := hcs.trans (by simpa [mul_comm] using
        mul_le_mul_of_nonneg_right hbS (by positivity : 0 ≤ (S.card:ℝ)))
  calc
    _ = ((1-θ)*a)^2 / ((n:ℝ)*b) := by
      field_simp [hn₀.ne', hb₀.ne']
    _ ≤ _ := by
      apply (div_le_div_iff₀ (mul_pos hn₀ hb₀) hn₀).2
      nlinarith only [mul_le_mul_of_nonneg_right hpower hn₀.le]

end SharpBounds

end

#print axioms SharpBounds.target_bound
