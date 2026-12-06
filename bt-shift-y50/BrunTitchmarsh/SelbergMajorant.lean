import BrunTitchmarsh.Wheel
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp

/-!
Finite Selberg majorant and the full L1-squared remainder.
The ambient set is arbitrary. Arithmetic distribution estimates are explicit
hypotheses, to be supplied by the wheel-interval counting theorem.
-/
namespace BrunTitchmarsh
open Finset

noncomputable def divisorWeight (D : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ D, if d ∣ n then w d else 0

def siftedSet (A D : Finset ℕ) : Finset ℕ :=
  A.filter (fun n => ∀ d ∈ D, d ∣ n → d = 1)

def multipleCount (A : Finset ℕ) (d : ℕ) : ℕ := (A.filter (fun n => d ∣ n)).card

noncomputable def selbergEnergy (D : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ D, w d * w e / (Nat.lcm d e : ℝ)

noncomputable def weightL1 (D : Finset ℕ) (w : ℕ → ℝ) : ℝ := ∑ d ∈ D, |w d|

theorem divisorWeight_eq_one_on_sifted {A D : Finset ℕ} {w : ℕ → ℝ}
    (h1 : 1 ∈ D) (hw : w 1 = 1) {n : ℕ} (hn : n ∈ siftedSet A D) :
    divisorWeight D w n = 1 := by
  obtain ⟨_, hn⟩ := mem_filter.mp hn
  unfold divisorWeight
  rw [sum_eq_single 1]
  · simp [hw]
  · intro d hd hd1
    have hnot : ¬d ∣ n := fun h => hd1 (hn d hd h)
    simp [hnot]
  · exact fun h => False.elim (h h1)

theorem sifted_card_le_weight_square {A D : Finset ℕ} {w : ℕ → ℝ}
    (h1 : 1 ∈ D) (hw : w 1 = 1) :
    ((siftedSet A D).card : ℝ) ≤ ∑ n ∈ A, (divisorWeight D w n) ^ 2 := by
  have he : ((siftedSet A D).card : ℝ) =
      ∑ n ∈ siftedSet A D, (divisorWeight D w n) ^ 2 := by
    simp only [Finset.card_eq_sum_ones]
    push_cast
    apply sum_congr rfl
    intro n hn
    rw [divisorWeight_eq_one_on_sifted h1 hw hn]
    norm_num
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

theorem divisorWeight_square (D : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) :
    (divisorWeight D w n) ^ 2 =
      ∑ d ∈ D, ∑ e ∈ D, if Nat.lcm d e ∣ n then w d * w e else 0 := by
  unfold divisorWeight
  rw [pow_two, sum_mul]
  apply sum_congr rfl
  intro d _
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  simp only [Nat.lcm_dvd_iff]
  by_cases hd : d ∣ n <;> by_cases he : e ∣ n <;> simp [hd, he]

theorem weight_square_sum_eq (A D : Finset ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ A, (divisorWeight D w n) ^ 2) =
      ∑ d ∈ D, ∑ e ∈ D, w d * w e * multipleCount A (Nat.lcm d e) := by
  simp_rw [divisorWeight_square]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp only [multipleCount, ← sum_boole, mul_sum]
  apply sum_congr rfl
  intro n _
  split_ifs <;> simp

theorem selberg_majorant {A D : Finset ℕ} {w : ℕ → ℝ}
    (h1 : 1 ∈ D) (hw : w 1 = 1) :
    ((siftedSet A D).card : ℝ) ≤
      ∑ d ∈ D, ∑ e ∈ D, w d * w e * multipleCount A (Nat.lcm d e) := by
  rw [← weight_square_sum_eq]
  exact sifted_card_le_weight_square h1 hw

theorem weightL1_nonneg (D : Finset ℕ) (w : ℕ → ℝ) : 0 ≤ weightL1 D w :=
  sum_nonneg (fun _ _ => abs_nonneg _)

theorem weightL1_square (D : Finset ℕ) (w : ℕ → ℝ) :
    (weightL1 D w) ^ 2 = ∑ d ∈ D, ∑ e ∈ D, |w d| * |w e| := by
  simp only [weightL1, pow_two, sum_mul, mul_sum, mul_comm]

theorem selberg_remainder_bound {D : Finset ℕ} {w : ℕ → ℝ}
    {R : ℕ → ℕ → ℝ} {ρ : ℝ}
    (hR : ∀ d ∈ D, ∀ e ∈ D, |R d e| ≤ ρ) :
    |∑ d ∈ D, ∑ e ∈ D, w d * w e * R d e| ≤ ρ * (weightL1 D w) ^ 2 := by
  calc
    _ ≤ ∑ d ∈ D, |∑ e ∈ D, w d * w e * R d e| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, |w d * w e * R d e| :=
      sum_le_sum (fun d _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, |w d| * |w e| * ρ := by
      apply sum_le_sum
      intro d hd
      apply sum_le_sum
      intro e he
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hR d hd e he) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = ρ * (weightL1 D w) ^ 2 := by
      rw [weightL1_square]
      simp only [mul_sum]
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro e _
      ring

/-- The finite single-board inequality, before optimizing the weights. -/
theorem finite_selberg_bound {A D : Finset ℕ} {w : ℕ → ℝ} {X ρ : ℝ}
    (h1 : 1 ∈ D) (hw : w 1 = 1)
    (hcount : ∀ d ∈ D, ∀ e ∈ D,
      |(multipleCount A (Nat.lcm d e) : ℝ) - X / (Nat.lcm d e : ℝ)| ≤ ρ) :
    ((siftedSet A D).card : ℝ) ≤ X * selbergEnergy D w + ρ * (weightL1 D w) ^ 2 := by
  let R := fun d e => (multipleCount A (Nat.lcm d e) : ℝ) - X / (Nat.lcm d e : ℝ)
  have hR := selberg_remainder_bound (w := w) (R := R) hcount
  have he : (∑ d ∈ D, ∑ e ∈ D, w d * w e * multipleCount A (Nat.lcm d e)) =
      X * selbergEnergy D w + ∑ d ∈ D, ∑ e ∈ D, w d * w e * R d e := by
    simp only [selbergEnergy, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro e _
    dsimp [R]
    ring
  have hmain := selberg_majorant (A := A) h1 hw
  rw [he] at hmain
  exact hmain.trans (add_le_add le_rfl ((le_abs_self _).trans hR))

end BrunTitchmarsh
