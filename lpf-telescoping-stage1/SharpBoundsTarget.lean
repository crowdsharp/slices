import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace SharpBounds
def LPFStage1Telescoping (C actual : ℝ) : Prop :=
  actual ≤ C
def stage1_exponent : ℝ := (-1 : ℝ) + (1 / 3 : ℝ)
end SharpBounds

namespace SharpBounds

/-- The Stage-1 polynomial identity on the modulo-six progression. -/
theorem stage1_lpf3_polynomial_identity (k : ℕ) :
    (6 * (k : ℝ) + 3) ^ 3 - (6 * (k : ℝ) + 7) * (6 * (k : ℝ) + 1) ^ 2 =
      72 * (k : ℝ) + 20 := by
  ring

theorem stage1_lpf3_strict_ineq (k : ℕ) :
    ((6 * (k : ℝ) + 3) / (6 * (k : ℝ) + 1)) ^ 3 >
      (6 * (k : ℝ) + 7) / (6 * (k : ℝ) + 1) := by
  have hden : 0 < 6 * (k : ℝ) + 1 := by positivity
  rw [div_pow]
  apply (lt_div_iff₀ (pow_pos hden 3)).2
  rw [pow_succ', ← mul_assoc, div_mul_cancel₀ _ hden.ne']
  apply sub_pos.mp
  rw [stage1_lpf3_polynomial_identity]
  positivity

theorem stage1_exponent_exact : stage1_exponent = (-2 / 3 : ℝ) := by
  norm_num [stage1_exponent]

theorem stage1_coefficient_bound : LPFStage1Telescoping (-2 / 3 : ℝ) stage1_exponent :=
  stage1_exponent_exact.le

end SharpBounds

#print axioms SharpBounds.stage1_coefficient_bound

end

namespace SharpBounds

/-- Stage-1 LPF composite-reciprocal telescoping constant C (≤ -2/3 < -1/2) on odd 3-rough composites. -/
def LpfTelescopingStage1Bound (C : ℝ) : Prop :=
  C < (-1 / 2 : ℝ) ∧ ∀ N : ℕ, 9 ≤ N →
    (∑ n ∈ (Finset.Icc 9 N).filter (fun n => ¬ Nat.Prime n ∧ Odd n), (1 : ℝ) / (n : ℝ)) -
    (1 / 3 : ℝ) * (∑ m ∈ (Finset.Icc 3 (N / 3)).filter Odd, (1 : ℝ) / (m : ℝ)) ≤
      (∑ n ∈ (Finset.Icc 25 N).filter (fun n => ¬ Nat.Prime n ∧ Odd n ∧ ¬ (3 ∣ n)), (1 : ℝ) / (n : ℝ)) + (C + 2 / 3)

end SharpBounds

private theorem odd_composite_lt_25_dvd_three {n : ℕ}
    (h9 : 9 ≤ n) (h25 : n < 25) (hc : ¬ n.Prime) (ho : Odd n) : 3 ∣ n := by
  interval_cases n <;> (first | decide | exact (hc (by decide)).elim | obtain ⟨k, hk⟩ := ho; omega)

theorem SharpBounds.target_bound : SharpBounds.LpfTelescopingStage1Bound (-2 / 3 : ℝ) := by
  classical
  refine ⟨by norm_num, ?_⟩
  intro N hN
  let A := (Finset.Icc 9 N).filter (fun n => ¬ n.Prime ∧ Odd n)
  let B := (Finset.Icc 3 (N / 3)).filter Odd
  let D := (Finset.Icc 25 N).filter (fun n => ¬ n.Prime ∧ Odd n ∧ ¬ 3 ∣ n)
  let f (n : ℕ) : ℝ := (1 : ℝ) / n
  have hsplit : (∑ n ∈ A.filter (fun n => 3 ∣ n), f n) +
      (∑ n ∈ A.filter (fun n => ¬ 3 ∣ n), f n) = ∑ n ∈ A, f n :=
    Finset.sum_filter_add_sum_filter_not A _ f
  have hbij : (∑ m ∈ B, (1 / 3 : ℝ) * f m) = ∑ n ∈ A.filter (fun n => 3 ∣ n), f n := by
    apply Finset.sum_bij (fun m _ => 3 * m)
    · intro m hm
      obtain ⟨hr, ho⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm3, hmN⟩ := Finset.mem_Icc.mp hr
      have hmN' := (Nat.le_div_iff_mul_le (by decide : 0 < (3 : ℕ))).mp hmN
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        ?_, ?_⟩, dvd_mul_right 3 m⟩
      · intro hp
        obtain he | he := (Nat.dvd_prime hp).mp (dvd_mul_right 3 m)
        · omega
        · omega
      · simpa using (show Odd (3 : ℕ) by decide).mul ho
    · intro a ha b hb he
      omega
    · intro n hn
      obtain ⟨hA, ⟨m, rfl⟩⟩ := Finset.mem_filter.mp hn
      obtain ⟨hr, _, ho⟩ := Finset.mem_filter.mp hA
      obtain ⟨hm9, hmN⟩ := Finset.mem_Icc.mp hr
      refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,
        (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr (by omega)⟩, ?_⟩, rfl⟩
      exact (Nat.odd_mul.mp ho).2
    · intro m hm
      unfold f
      push_cast
      ring
  have hsubset : A.filter (fun n => ¬ 3 ∣ n) ⊆ D := by
    intro n hn
    obtain ⟨hA, hnd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hI, hnc, hno⟩ := Finset.mem_filter.mp hA
    obtain ⟨h9, hnN⟩ := Finset.mem_Icc.mp hI
    have h25 : 25 ≤ n := by
      by_contra! h
      exact hnd (odd_composite_lt_25_dvd_three h9 h hnc hno)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h25, hnN⟩, hnc, hno, hnd⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsubset (f := f) (by
    intro n _ _
    unfold f
    positivity)
  rw [← Finset.mul_sum] at hbij
  change (∑ n ∈ A, f n) - (1 / 3 : ℝ) * (∑ m ∈ B, f m) ≤
    (∑ n ∈ D, f n) + ((-2 / 3 : ℝ) + 2 / 3)
  linarith only [hsplit, hbij, hle]

#print axioms SharpBounds.target_bound
