import JacobsthalFormal.IntervalSoundness

namespace JacobsthalFormal
open JacobsthalLean
open scoped BigOperators

noncomputable def expPolynomial16 (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 17, u ^ k / (Nat.factorial k : ℝ)

/-- The exact real Taylor remainder needed by the unsigned interval exponential.
    The error is at most one unit at the implementation's 10^18 scale. -/
theorem expPolynomial16_bounds {u : ℝ} (hu : 0 ≤ u) (hu20 : u ≤ 1 / 20) :
    expPolynomial16 u ≤ Real.exp u ∧
      Real.exp u ≤ expPolynomial16 u + 1 / (ivScale : ℝ) := by
  refine ⟨Real.sum_le_exp_of_nonneg hu 17, ?_⟩
  have he := Real.exp_bound' hu (show u ≤ 1 by linarith) (show 0 < 17 by decide)
  have hr : u ^ 17 * (17 + 1 : ℝ) / ((Nat.factorial 17 : ℝ) * 17) ≤
      1 / (ivScale : ℝ) := by
    calc
      u ^ 17 * (17 + 1 : ℝ) / ((Nat.factorial 17 : ℝ) * 17) ≤
          (1 / 20 : ℝ) ^ 17 * (17 + 1) / ((Nat.factorial 17 : ℝ) * 17) := by
        gcongr
      _ ≤ 1 / (ivScale : ℝ) := by norm_num [ivScale, Nat.factorial]
  exact he.trans (add_le_add_left hr _)

/-- The actual two-unit upper padding is sufficient once the Taylor-loop
    enclosure is established. No floating-point estimate is used. -/
theorem encloses_exp_padding {u : ℝ} {tot : NIV} (hu : 0 ≤ u) (hu20 : u ≤ 1 / 20)
    (ht : Encloses tot (expPolynomial16 u)) :
    Encloses ⟨tot.lo, tot.hi + 2⟩ (Real.exp u) := by
  have he := expPolynomial16_bounds hu hu20
  have hp := scale_pos
  have hd : (1 / (ivScale : ℝ)) * ivScale = 1 := div_mul_cancel₀ 1 hp.ne'
  dsimp [Encloses] at ht ⊢
  push_cast
  constructor <;> nlinarith [he.1, he.2, ht.1, ht.2]

theorem encloses_min {a b : NIV} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (NIV.minIv a b) (min x y) := by
  have hp := scale_pos
  have hlo : (min a.lo b.lo : ℕ) ≤ a.lo := Nat.min_le_left _ _
  have hlo' : (min a.lo b.lo : ℕ) ≤ b.lo := Nat.min_le_right _ _
  have h1 : ((min a.lo b.lo : ℕ) : ℝ) ≤ x * ivScale :=
    (show ((min a.lo b.lo : ℕ) : ℝ) ≤ (a.lo : ℝ) by exact_mod_cast hlo).trans ha.1
  have h2 : ((min a.lo b.lo : ℕ) : ℝ) ≤ y * ivScale :=
    (show ((min a.lo b.lo : ℕ) : ℝ) ≤ (b.lo : ℝ) by exact_mod_cast hlo').trans hb.1
  have h3 : min x y * ivScale ≤ (a.hi : ℝ) :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le).trans ha.2
  have h4 : min x y * ivScale ≤ (b.hi : ℝ) :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le).trans hb.2
  have h5 : ((min a.lo b.lo : ℕ) : ℝ) ≤ min x y * ivScale := by
    rw [min_mul_of_nonneg _ _ hp.le]
    exact le_min h1 h2
  have h6 : min x y * ivScale ≤ ((min a.hi b.hi : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    exact le_min h3 h4
  simpa only [Encloses, NIV.minIv, Nat.min_def] using And.intro h5 h6

end JacobsthalFormal
