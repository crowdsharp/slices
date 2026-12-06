import BrunTitchmarsh.SharpSquarefreeEnvelope

/-! Exact endpoint certificates control a floor-based count between jumps. -/
namespace BrunTitchmarsh
open Finset

theorem abs_le_mul_sqrt_of_sq_le {z κ x : ℝ} (hκ : 0 ≤ κ) (hx : 0 ≤ x)
    (h : z ^ 2 ≤ κ ^ 2 * x) : |z| ≤ κ * Real.sqrt x := by
  apply le_of_sq_le_sq _ (mul_nonneg hκ (Real.sqrt_nonneg x))
  simpa only [sq_abs, mul_pow, Real.sq_sqrt hx] using h

/-- The square of the error minus κ²x is convex on each constant-count cell. -/
theorem sqrt_error_between_endpoints {c A κ a x : ℝ} (hκ : 0 ≤ κ) (hx : 0 ≤ x)
    (hlo : a ≤ x) (hhi : x ≤ a + 1)
    (hl : (c - A * a) ^ 2 ≤ κ ^ 2 * a)
    (hu : (c - A * (a + 1)) ^ 2 ≤ κ ^ 2 * (a + 1)) :
    |c - A * x| ≤ κ * Real.sqrt x := by
  apply abs_le_mul_sqrt_of_sq_le hκ hx
  have h1 : (a + 1 - x) * ((c - A * a) ^ 2 - κ ^ 2 * a) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h2 : (x - a) * ((c - A * (a + 1)) ^ 2 - κ ^ 2 * (a + 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h3 : 0 ≤ A ^ 2 * (a + 1 - x) * (x - a) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)
  have hid : (c - A * x) ^ 2 - κ ^ 2 * x =
      (a + 1 - x) * ((c - A * a) ^ 2 - κ ^ 2 * a) +
      (x - a) * ((c - A * (a + 1)) ^ 2 - κ ^ 2 * (a + 1)) -
      A ^ 2 * (a + 1 - x) * (x - a) := by ring
  linarith

/-- Squared endpoint inequalities for finitely many cells imply the real bound. -/
theorem squarefreeCount_error_of_jump_certificate {M L : ℕ} {A κ : ℝ}
    (hκ : 0 ≤ κ)
    (hc : ∀ n : ℕ, 1 ≤ n → n < L →
      (((sieveSupport M n).card : ℝ) - A * n) ^ 2 ≤ κ ^ 2 * n ∧
      (((sieveSupport M n).card : ℝ) - A * (n + 1)) ^ 2 ≤ κ ^ 2 * (n + 1))
    {X : ℝ} (hX : 1 ≤ X) (hXL : X < L) :
    |squarefreeCount M X - A * X| ≤ κ * Real.sqrt X := by
  have hn1 : 1 ≤ ⌊X⌋₊ := (Nat.one_le_floor_iff _).mpr hX
  have hnL : ⌊X⌋₊ < L := (Nat.floor_lt (by linarith)).mpr hXL
  have h := hc ⌊X⌋₊ hn1 hnL
  exact sqrt_error_between_endpoints hκ (by linarith) (Nat.floor_le (by linarith))
    (Nat.lt_floor_add_one X).le h.1 h.2

/-- A coefficient varying between rational endpoints can be certified at just
those endpoints; the error coefficient here is the sharp candidate 1-A. -/
theorem squared_error_coefficient_interpolation {c n A l u : ℝ}
    (hn : 1 ≤ n) (hl : l ≤ A) (hu : A ≤ u) (hlu : l < u)
    (hleft : (c - l * n) ^ 2 ≤ (1 - l) ^ 2 * n)
    (hright : (c - u * n) ^ 2 ≤ (1 - u) ^ 2 * n) :
    (c - A * n) ^ 2 ≤ (1 - A) ^ 2 * n := by
  have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) (sub_nonpos.mpr hleft)
  have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) (sub_nonpos.mpr hright)
  have hn0 : 0 ≤ n := by linarith
  have hn1 : 0 ≤ n - 1 := by linarith
  have hua : 0 ≤ u - A := sub_nonneg.mpr hu
  have hal : 0 ≤ A - l := sub_nonneg.mpr hl
  have hul : 0 ≤ u - l := sub_nonneg.mpr hlu.le
  have h3 : 0 ≤ n * (n - 1) * (u - A) * (A - l) * (u - l) := by positivity
  have hid : (u - l) * ((c - A * n) ^ 2 - (1 - A) ^ 2 * n) =
      (u - A) * ((c - l * n) ^ 2 - (1 - l) ^ 2 * n) +
      (A - l) * ((c - u * n) ^ 2 - (1 - u) ^ 2 * n) -
      n * (n - 1) * (u - A) * (A - l) * (u - l) := by ring
  have : (u - l) * ((c - A * n) ^ 2 - (1 - A) ^ 2 * n) ≤ 0 := by linarith
  have hpos : 0 < u - l := sub_pos.mpr hlu
  exact sub_nonpos.mp ((mul_le_mul_iff_right₀ hpos).mp (by simpa only [mul_zero] using this))

end BrunTitchmarsh
