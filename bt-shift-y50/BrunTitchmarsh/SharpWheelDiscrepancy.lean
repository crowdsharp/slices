import BrunTitchmarsh.WheelExtrema
import BrunTitchmarsh.JWheelConstant

/-! The manuscript's finite discrepancy maximum and strict real bounds for every wheel. -/
namespace BrunTitchmarsh

noncomputable def wheelRhoOne (Q : ℕ) : ℝ := (maxScaledBlockError Q : ℝ) / Q

noncomputable def wheelRhoReal (Q : ℕ) : ℝ := wheelRhoOne Q + density Q

noncomputable def latticeBlockError (Q a n : ℕ) : ℝ :=
  (block Q a n : ℝ) - density Q * n

theorem latticeBlockError_scaled {Q : ℕ} (hQ : 0 < Q) (a n : ℕ) :
    latticeBlockError Q a n = (scaledBlockError Q a n : ℝ) / Q := by
  unfold latticeBlockError scaledBlockError density
  push_cast
  field_simp <;> ring

theorem wheelRhoOne_eq {Q : ℕ} (hQ : 2 ≤ Q) :
    wheelRhoOne Q = (2 * (maxScaledPrefix Q : ℝ) - (mass Q : ℝ)) / Q := by
  have h : (maxScaledBlockError Q : ℝ) =
      2 * (maxScaledPrefix Q : ℝ) - (mass Q : ℝ) := by
    exact_mod_cast maxScaledBlockError_eq hQ
  exact congrArg (fun r : ℝ => r / Q) h

theorem wheelRhoReal_eq {Q : ℕ} (hQ : 2 ≤ Q) :
    wheelRhoReal Q = 2 * (maxScaledPrefix Q : ℝ) / Q := by
  rw [wheelRhoReal, wheelRhoOne_eq hQ, density]
  ring

theorem latticeBlockError_abs_le {Q : ℕ} (hQ : 2 ≤ Q) (a n : ℕ) :
    |latticeBlockError Q a n| ≤ wheelRhoOne Q := by
  have hq : (0 : ℝ) < Q := by positivity
  rw [latticeBlockError_scaled (by omega), abs_div, abs_of_pos hq, wheelRhoOne_eq hQ]
  apply (div_le_div_iff_of_pos_right hq).mpr
  exact_mod_cast scaledBlockError_abs_le hQ a n

theorem wheelRhoOne_attained {Q : ℕ} (hQ : 2 ≤ Q) :
    ∃ a < Q, ∃ n < Q, latticeBlockError Q a n = wheelRhoOne Q := by
  obtain ⟨a, ha, n, hn, he⟩ := scaledBlockError_max_attained hQ
  refine ⟨a, ha, n, hn, ?_⟩
  rw [latticeBlockError_scaled (by omega), he, wheelRhoOne_eq hQ]
  push_cast
  rfl

theorem wheelRhoOne_nonneg (Q : ℕ) : 0 ≤ wheelRhoOne Q := by
  unfold wheelRhoOne
  positivity

theorem wheelRhoOne_isGreatest {Q : ℕ} (hQ : 2 ≤ Q) :
    IsGreatest {v : ℝ | ∃ a < Q, ∃ n < Q, v = |latticeBlockError Q a n|}
      (wheelRhoOne Q) := by
  obtain ⟨a, ha, n, hn, he⟩ := wheelRhoOne_attained hQ
  refine ⟨⟨a, ha, n, hn, ?_⟩, ?_⟩
  · rw [he, abs_of_nonneg (wheelRhoOne_nonneg Q)]
  · rintro v ⟨b, _, k, _, rfl⟩
    exact latticeBlockError_abs_le hQ b k

theorem wheelRhoReal_pos {Q : ℕ} (hQ : 0 < Q) : 0 < wheelRhoReal Q :=
  add_pos_of_nonneg_of_pos (wheelRhoOne_nonneg Q) (density_pos hQ)

theorem scaledError_exact_bounds {Q : ℕ} (hQ : 2 ≤ Q) :
    ∀ r : Fin Q, mass Q - (maxScaledPrefix Q : ℤ) ≤ scaledError Q r ∧
      scaledError Q r ≤ (maxScaledPrefix Q : ℤ) := by
  intro r
  exact ⟨scaledError_lower_of_palindrome hQ r, scaledError_le_max (by omega) r⟩

theorem realError_sharp_bounds {Q : ℕ} (hQ : 2 ≤ Q) {X : ℝ} (hX : 0 ≤ X) :
    -(wheelRhoReal Q) / 2 < realError Q X ∧ realError Q X ≤ wheelRhoReal Q / 2 := by
  have h := realError_bounds (by omega : 0 < Q) (mass_pos (by omega))
    (scaledError_exact_bounds hQ) hX
  rw [wheelRhoReal_eq hQ]
  constructor
  · convert h.1 using 1
    push_cast
    ring
  · convert h.2 using 1
    push_cast
    ring

theorem intervalError_sharp_abs_lt {Q : ℕ} (hQ : 2 ≤ Q) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) : |intervalError Q α β| < wheelRhoReal Q := by
  have h := intervalError_abs_lt (by omega : 0 < Q) (mass_pos (by omega))
    (scaledError_exact_bounds hQ) hα hβ
  rw [wheelRhoReal_eq hQ]
  convert h using 1
  push_cast
  ring

theorem realError_nat {Q : ℕ} (hQ : 0 < Q) (n : ℕ) :
    realError Q n = (scaledError Q n : ℝ) / Q := by
  have h := realError_scaled Q hQ (n : ℝ)
  simp only [Nat.floor_natCast, sub_self, mul_zero, sub_zero] at h
  apply (eq_div_iff (by positivity : (Q : ℝ) ≠ 0)).mpr
  linarith

theorem realError_upper_attained {Q : ℕ} (hQ : 2 ≤ Q) :
    ∃ n < Q, realError Q n = wheelRhoReal Q / 2 := by
  obtain ⟨n, hn, he⟩ := maxScaledPrefix_attained (by omega : 0 < Q)
  refine ⟨n, hn, ?_⟩
  rw [realError_nat (by omega), he, wheelRhoReal_eq hQ]
  push_cast
  ring

end BrunTitchmarsh
