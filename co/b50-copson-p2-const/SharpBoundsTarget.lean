import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Discrete Copson's Inequality (`p = 2`):
    `∑ k, (∑ j ≥ k, a j / (j + 1))² ≤ C · ∑ k, (a k)²`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ a i) →
    (∑ k : Fin n, (∑ j : Fin n, if k.1 ≤ j.1 then a j / ((j.1 : ℝ) + 1) else 0) ^ 2) ≤
      C * ∑ k : Fin n, (a k) ^ 2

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
    0 ≤ v^2-u^2-2*u^1*(v-u) := by
  rw [show v^2-u^2-2*u^1*(v-u) = (v-u)^2*(1) by ring]
  positivity

private theorem averageStep (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (k : ℕ) :
    average a (k+1)^2 + (2:ℝ)*((k:ℝ)+1)*average a (k+1)^2 ≤
      (4:ℝ)*a k^2 + (2:ℝ)*(k:ℝ)*average a k^2 := by
  let u := average a (k+1)
  let v := average a k
  have hu : 0 ≤ u := averageNonneg a ha _
  have hv : 0 ≤ v := averageNonneg a ha _
  have hA : 0 ≤ (2:ℝ)*a k := mul_nonneg (by norm_num) (ha k)
  have hg := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (powerTangent hu hv)
  have hy := powerTangent hu hA
  have hr : ((k:ℝ)+1)*u = (k:ℝ)*v+a k := averageRec a k
  have hh : (k:ℝ)*(2*u^1*(v-u)) = 2*u^1*(u-a k) := by
    linear_combination -(2*u^1)*hr
  change u^2+(2:ℝ)*((k:ℝ)+1)*u^2 ≤ (4:ℝ)*a k^2+(2:ℝ)*(k:ℝ)*v^2
  nlinarith only [hg,hy,hh]

private theorem averageSum (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (n : ℕ) :
    (∑ k ∈ Finset.range n, average a (k+1)^2) + (2:ℝ)*(n:ℝ)*average a n^2 ≤
      (4:ℝ)*(∑ k ∈ Finset.range n,a k^2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    simp only [Finset.sum_range_succ,Nat.cast_succ]
    linarith only [ih,averageStep a ha n]

private theorem hardyFin {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ k : Fin n, ((∑ j : Fin n, if j.val ≤ k.val then a j else 0)/((k.val:ℝ)+1))^2) ≤
      (4:ℝ)*(∑ k : Fin n, a k^2) := by
  let b (j : ℕ) := if h : j<n then a ⟨j,h⟩ else 0
  have hb (j : ℕ) : 0 ≤ b j := by
    unfold b
    split
    · exact ha _
    · exact le_rfl
  have he (i : Fin n) : b i.val = a i := by simp [b,i.isLt]
  have hsum := averageSum b hb n
  have hpos : 0 ≤ (2:ℝ)*(n:ℝ)*average b n^2 := by
    have := averageNonneg b hb n
    positivity
  have hh := le_trans (le_add_of_nonneg_right hpos) hsum
  rw [← Fin.sum_univ_eq_sum_range (fun k => average b (k+1)^2),
    ← Fin.sum_univ_eq_sum_range (fun k => b k^2)] at hh
  simp only [← averageFin,he] at hh
  exact hh

theorem target_bound : target_pred (4) := by
  intro n a ha
  let b (i : Fin n) := ∑ j : Fin n, if i.val ≤ j.val then a j / ((j.val:ℝ)+1) else 0
  let c (j : Fin n) := (∑ i : Fin n, if i.val ≤ j.val then b i else 0)/((j.val:ℝ)+1)
  change (∑ i : Fin n,b i^2) ≤ 4*(∑ i : Fin n,a i^2)
  have hb (i : Fin n) : 0 ≤ b i := by
    apply Finset.sum_nonneg
    intro j _
    split
    · have := ha j
      positivity
    · exact le_rfl
  have hc : (∑ i : Fin n,c i^2) ≤ 4*∑ i : Fin n,b i^2 := hardyFin b hb
  have he : (∑ i : Fin n,b i^2) = ∑ j : Fin n,a j*c j := by
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n, b i *
          (if i.val ≤ j.val then a j / ((j.val:ℝ)+1) else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.mul_sum, ← pow_two]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        change _ = a j*c j
        unfold c
        rw [Finset.sum_div, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        split <;> simp_all <;> ring
  have hh : (∑ j : Fin n,a j*c j) ≤ ∑ j : Fin n,(2*a j^2+c j^2/8) := by
    apply Finset.sum_le_sum
    intro j hj
    nlinarith only [sq_nonneg (4*a j-c j)]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div] at hh
  linarith only [he,hc,hh]

end SharpBounds

#print axioms SharpBounds.target_bound
