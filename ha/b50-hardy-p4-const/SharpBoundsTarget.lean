import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Discrete Hardy's Inequality (`p = 4`):
    for every `n : ℕ` and nonnegative `a : Fin n → ℝ`,
    `∑ k, ((∑ j ≤ k, a j) / (k + 1))^4 ≤ C · ∑ k, (a k)^4`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ a i) →
    (∑ k : Fin n, ((∑ j : Fin n, if j.1 ≤ k.1 then a j else 0) / ((k.1 : ℝ) + 1)) ^ 4) ≤
      C * ∑ k : Fin n, (a k) ^ 4

end SharpBounds

namespace SharpBounds

private noncomputable def average (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range k,a j)/(k:ℝ)

private theorem averageNonneg (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (k : ℕ) :
    0 ≤ average a k :=
  div_nonneg (Finset.sum_nonneg fun j _ => ha j) (Nat.cast_nonneg _)

private theorem averageScaled (a : ℕ → ℝ) (k : ℕ) :
    (k:ℝ)*average a k = ∑ j ∈ Finset.range k,a j := by
  cases k with
  | zero => simp
  | succ k =>
    unfold average
    exact mul_div_cancel₀ _ (by positivity)

private theorem averageRec (a : ℕ → ℝ) (k : ℕ) :
    ((k:ℝ)+1)*average a (k+1) = (k:ℝ)*average a k+a k := by
  rw [← Nat.cast_succ, averageScaled, Finset.sum_range_succ, averageScaled]

private theorem averageFin (a : ℕ → ℝ) {n : ℕ} (k : Fin n) :
    (∑ j : Fin n, if j.val ≤ k.val then a j.val else 0)/((k.val:ℝ)+1) =
      average a (k.val+1) := by
  unfold average
  rw [Nat.cast_succ,
    Fin.sum_univ_eq_sum_range (fun j : ℕ => if j ≤ k.val then a j else 0),
    ← Finset.sum_filter]
  have he : (Finset.range n).filter (fun j => j ≤ k.val) = Finset.range (k.val+1) := by
    ext j
    simp only [Finset.mem_range,Finset.mem_filter]
    have hk := k.isLt
    omega
  rw [he]

private theorem powerTangent {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ v^4-u^4-4*u^3*(v-u) := by
  rw [show v^4-u^4-4*u^3*(v-u) = (v-u)^2*(v^2+2*u*v+3*u^2) by ring]
  positivity

private theorem averageStep (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (k : ℕ) :
    average a (k+1)^4 + (4/3:ℝ)*((k:ℝ)+1)*average a (k+1)^4 ≤
      (256/81:ℝ)*a k^4 + (4/3:ℝ)*(k:ℝ)*average a k^4 := by
  let u := average a (k+1)
  let v := average a k
  have hu : 0 ≤ u := averageNonneg a ha _
  have hv : 0 ≤ v := averageNonneg a ha _
  have hA : 0 ≤ (4/3:ℝ)*a k := mul_nonneg (by norm_num) (ha k)
  have hg := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (powerTangent hu hv)
  have hy := powerTangent hu hA
  have hr : ((k:ℝ)+1)*u = (k:ℝ)*v+a k := averageRec a k
  have hh : (k:ℝ)*(4*u^3*(v-u)) = 4*u^3*(u-a k) := by
    linear_combination -(4*u^3)*hr
  change u^4+(4/3:ℝ)*((k:ℝ)+1)*u^4 ≤ (256/81:ℝ)*a k^4+(4/3:ℝ)*(k:ℝ)*v^4
  nlinarith only [hg,hy,hh]

private theorem averageSum (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (n : ℕ) :
    (∑ k ∈ Finset.range n, average a (k+1)^4) + (4/3:ℝ)*(n:ℝ)*average a n^4 ≤
      (256/81:ℝ)*(∑ k ∈ Finset.range n,a k^4) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    simp only [Finset.sum_range_succ,Nat.cast_succ]
    linarith only [ih,averageStep a ha n]

private theorem hardyFin {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ k : Fin n, ((∑ j : Fin n, if j.val ≤ k.val then a j else 0)/((k.val:ℝ)+1))^4) ≤
      (256/81:ℝ)*(∑ k : Fin n, a k^4) := by
  let b (j : ℕ) := if h : j<n then a ⟨j,h⟩ else 0
  have hb (j : ℕ) : 0 ≤ b j := by
    unfold b
    split
    · exact ha _
    · exact le_rfl
  have he (i : Fin n) : b i.val = a i := by simp [b,i.isLt]
  have hsum := averageSum b hb n
  have hpos : 0 ≤ (4/3:ℝ)*(n:ℝ)*average b n^4 := by
    have := averageNonneg b hb n
    positivity
  have hh := le_trans (le_add_of_nonneg_right hpos) hsum
  rw [← Fin.sum_univ_eq_sum_range (fun k => average b (k+1)^4),
    ← Fin.sum_univ_eq_sum_range (fun k => b k^4)] at hh
  simp only [← averageFin,he] at hh
  exact hh

theorem target_bound : target_pred (256/81) := fun _ => hardyFin

end SharpBounds

#print axioms SharpBounds.target_bound
