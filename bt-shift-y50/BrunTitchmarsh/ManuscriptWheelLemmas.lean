import BrunTitchmarsh.IntegerWheelEnvelope
import BrunTitchmarsh.WheelDiscrepancyTable

/-! Direct manuscript interfaces for Lemmas 3.1(1) and 3.2 and the table correction. -/
namespace BrunTitchmarsh

theorem latticeError_palindrome {Q N : ℕ} (hQ : 2 ≤ Q) (hN : N < Q) :
    realError Q (Q-1-N : ℕ) = density Q - realError Q N := by
  rw [realError_nat (by omega), realError_nat (by omega), scaledError_palindrome hQ hN]
  unfold density
  push_cast
  ring

theorem latticeError_min_attained {Q : ℕ} (hQ : 2 ≤ Q) :
    ∃ n < Q, realError Q n = density Q - wheelRhoReal Q / 2 := by
  obtain ⟨n, hn, he⟩ := minScaledPrefix_attained hQ
  refine ⟨n, hn, ?_⟩
  rw [realError_nat (by omega), he, wheelRhoReal_eq hQ]
  unfold density
  push_cast
  ring

theorem latticeError_min_le {Q : ℕ} (hQ : 2 ≤ Q) (n : ℕ) :
    density Q - wheelRhoReal Q / 2 ≤ realError Q n := by
  rw [realError_nat (by omega), wheelRhoReal_eq hQ]
  have h : (mass Q : ℝ) - (maxScaledPrefix Q : ℝ) ≤ (scaledError Q n : ℝ) := by
    exact_mod_cast scaledError_lower_of_palindrome hQ n
  have hq : (0 : ℝ) < Q := by positivity
  have hb := (div_le_div_iff_of_pos_right hq).mpr h
  unfold density
  convert hb using 1
  ring

theorem latticeError_min_isLeast {Q : ℕ} (hQ : 2 ≤ Q) :
    IsLeast {v : ℝ | ∃ n : ℕ, v = realError Q n} (density Q - wheelRhoReal Q / 2) := by
  obtain ⟨n, _, he⟩ := latticeError_min_attained hQ
  refine ⟨⟨n,he.symm⟩, ?_⟩
  rintro v ⟨n,rfl⟩
  exact latticeError_min_le hQ n

theorem latticeError_max_isGreatest {Q : ℕ} (hQ : 2 ≤ Q) :
    IsGreatest {v : ℝ | ∃ n : ℕ, v = realError Q n} (wheelRhoReal Q / 2) := by
  obtain ⟨n, _, he⟩ := realError_upper_attained hQ
  refine ⟨⟨n,he.symm⟩, ?_⟩
  rintro v ⟨n,rfl⟩
  exact (realError_sharp_bounds hQ (by positivity : (0 : ℝ) ≤ n)).2

theorem manuscript_exact_wheel_envelope {Q : ℕ} (hQ : 0 < Q) (a : ℤ) (n : ℕ) :
    intBlock Q a n = (n / Q : ℕ) * (Q.totient : ℤ) + block Q (a % Q).toNat (n % Q) ∧
    intBlock Q a n ≤ (upperEnvelope Q n : ℤ) ∧
    upperEnvelope Q n = (n / Q) * Q.totient + upperEnvelope Q (n % Q) ∧
    IsGreatest {z : ℤ | ∃ b : ℤ, z = intBlock Q b n} (upperEnvelope Q n : ℤ) :=
  ⟨intBlock_div_mod hQ a n, intBlock_le_upperEnvelope hQ a n,
    upperEnvelope_div_mod hQ n, intBlock_isGreatest hQ n⟩

theorem manuscript_palindrome_and_discrepancy {Q : ℕ} (hQ : 2 ≤ Q) :
    (∀ N < Q, realError Q (Q-1-N : ℕ) = density Q - realError Q N) ∧
    IsGreatest {v : ℝ | ∃ a < Q, ∃ n < Q, v = |latticeBlockError Q a n|} (wheelRhoOne Q) ∧
    IsLeast {v : ℝ | ∃ n : ℕ, v = realError Q n} (density Q - wheelRhoReal Q / 2) ∧
    IsGreatest {v : ℝ | ∃ n : ℕ, v = realError Q n} (wheelRhoReal Q / 2) ∧
    (∀ X : ℝ, 0 ≤ X → -wheelRhoReal Q / 2 < realError Q X ∧ realError Q X ≤ wheelRhoReal Q / 2) ∧
    (∀ α β : ℝ, 0 ≤ α → 0 ≤ β → |intervalError Q α β| < wheelRhoReal Q) ∧
    IsLeast {B : ℝ | ∀ α β : ℝ, 0 ≤ α → α ≤ β → |intervalError Q α β| < B} (wheelRhoReal Q) :=
  ⟨fun _ hn => latticeError_palindrome hQ hn, wheelRhoOne_isGreatest hQ,
    latticeError_min_isLeast hQ, latticeError_max_isGreatest hQ,
    fun _ hx => realError_sharp_bounds hQ hx,
    fun _ _ ha hb => intervalError_sharp_abs_lt hQ ha hb, intervalError_rho_isLeast hQ⟩

theorem manuscript_table70_correction :
    density 70 ≠ (8 / 35 : ℝ) ∧ wheelRhoOne 70 ≠ (16 / 7 : ℝ) ∧
      wheelRhoReal 70 = (88 / 35 : ℝ) := by
  rw [discrepancyTable_70.1, discrepancyTable_70.2.1, discrepancyTable_70.2.2]
  norm_num

theorem intervalError_one_abs_lt {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    |intervalError 1 α β| < 1 := by
  have hc : ∀ X : ℝ, realCount 1 X = (⌊X⌋₊ : ℝ) := by
    intro X
    simp [realCount, prefixCount, unitIndicator]
  have ha := Nat.floor_le hα
  have hb := Nat.floor_le hβ
  have ha' := Nat.lt_floor_add_one α
  have hb' := Nat.lt_floor_add_one β
  simp only [intervalError, hc, discrepancyTable_one.1, one_mul, abs_lt]
  constructor <;> linarith

theorem intervalError_sharp_abs_lt_pos {Q : ℕ} (hQ : 0 < Q) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) : |intervalError Q α β| < wheelRhoReal Q := by
  by_cases h : Q = 1
  · subst Q
    rw [discrepancyTable_one.2.2]
    exact intervalError_one_abs_lt hα hβ
  · exact intervalError_sharp_abs_lt (by omega) hα hβ

end BrunTitchmarsh
