import Pass41IntervalArithmetic

namespace TwinBrunSieve.Certificate42

/-- Integer corner inequalities lift to real products at a positive common scale. -/
theorem scaled_corner_bounds {a b c d m M S : ℤ} (hS : 0 < S)
    (hl : m ≤ a*c ∧ m ≤ a*d ∧ m ≤ b*c ∧ m ≤ b*d)
    (hu : a*c ≤ M ∧ a*d ≤ M ∧ b*c ≤ M ∧ b*d ≤ M) :
    ((m : ℝ)/((S : ℝ)*(S : ℝ)) ≤ (a : ℝ)/S*((c : ℝ)/S) ∧
     (m : ℝ)/((S : ℝ)*(S : ℝ)) ≤ (a : ℝ)/S*((d : ℝ)/S) ∧
     (m : ℝ)/((S : ℝ)*(S : ℝ)) ≤ (b : ℝ)/S*((c : ℝ)/S) ∧
     (m : ℝ)/((S : ℝ)*(S : ℝ)) ≤ (b : ℝ)/S*((d : ℝ)/S)) ∧
    ((a : ℝ)/S*((c : ℝ)/S) ≤ (M : ℝ)/((S : ℝ)*(S : ℝ)) ∧
     (a : ℝ)/S*((d : ℝ)/S) ≤ (M : ℝ)/((S : ℝ)*(S : ℝ)) ∧
     (b : ℝ)/S*((c : ℝ)/S) ≤ (M : ℝ)/((S : ℝ)*(S : ℝ)) ∧
     (b : ℝ)/S*((d : ℝ)/S) ≤ (M : ℝ)/((S : ℝ)*(S : ℝ))) := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hd : 0 ≤ (S : ℝ)*(S : ℝ) := mul_nonneg hs.le hs.le
  have lower (u v : ℤ) (h : m ≤ u*v) :
      (m : ℝ)/((S : ℝ)*(S : ℝ)) ≤ (u : ℝ)/S*((v : ℝ)/S) := by
    rw [div_mul_div_comm]
    apply div_le_div_of_nonneg_right _ hd
    exact_mod_cast h
  have upper (u v : ℤ) (h : u*v ≤ M) :
      (u : ℝ)/S*((v : ℝ)/S) ≤ (M : ℝ)/((S : ℝ)*(S : ℝ)) := by
    rw [div_mul_div_comm]
    apply div_le_div_of_nonneg_right _ hd
    exact_mod_cast h
  exact ⟨⟨lower a c hl.1,lower a d hl.2.1,lower b c hl.2.2.1,lower b d hl.2.2.2⟩,
    ⟨upper a c hu.1,upper a d hu.2.1,upper b c hu.2.2.1,upper b d hu.2.2.2⟩⟩

/-- Rounded interval multiplication is sound for signed integer endpoints.
The product is rescaled by floor and ceiling division, exactly as in the generator. -/
theorem rounded_product_bounds {a b c d m M S : ℤ} {x y : ℝ} (hS : 0 < S)
    (hx : (a : ℝ)/S ≤ x ∧ x ≤ (b : ℝ)/S)
    (hy : (c : ℝ)/S ≤ y ∧ y ≤ (d : ℝ)/S)
    (hl : m ≤ a*c ∧ m ≤ a*d ∧ m ≤ b*c ∧ m ≤ b*d)
    (hu : a*c ≤ M ∧ a*d ≤ M ∧ b*c ≤ M ∧ b*d ≤ M) :
    ((m/S : ℤ) : ℝ)/S ≤ x*y ∧ x*y ≤ ((-((-M)/S) : ℤ) : ℝ)/S := by
  have corners := scaled_corner_bounds hS hl hu
  have product := Certificate41.mul_four_corners hx hy corners.1 corners.2
  exact Certificate41.scaled_rounding hS (by exact_mod_cast hS) product

/-- The concrete minimum/maximum of all four integer products satisfy the corner conditions. -/
theorem product_corner_extrema (a b c d : ℤ) :
    (min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ a*c ∧
     min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ a*d ∧
     min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ b*c ∧
     min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ b*d) ∧
    (a*c ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) ∧
     a*d ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) ∧
     b*c ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) ∧
     b*d ≤ max (max (a*c) (a*d)) (max (b*c) (b*d))) := by
  constructor
  · exact ⟨(min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  · exact ⟨(le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩

/-- No separate product-extrema premises remain for the actual min/max rule. -/
theorem rounded_product_minmax {a b c d S : ℤ} {x y : ℝ} (hS : 0 < S)
    (hx : (a : ℝ)/S ≤ x ∧ x ≤ (b : ℝ)/S)
    (hy : (c : ℝ)/S ≤ y ∧ y ≤ (d : ℝ)/S) :
    (((min (min (a*c) (a*d)) (min (b*c) (b*d)))/S : ℤ) : ℝ)/S ≤ x*y ∧
      x*y ≤ ((-((-(max (max (a*c) (a*d)) (max (b*c) (b*d))))/S) : ℤ) : ℝ)/S := by
  have hc := product_corner_extrema a b c d
  exact rounded_product_bounds hS hx hy hc.1 hc.2

example {x y : ℝ} (hx : -13/10 ≤ x ∧ x ≤ 7/10)
    (hy : -5/10 ≤ y ∧ y ≤ 11/10) : -3/2 ≤ x*y ∧ x*y ≤ 4/5 := by
  have h := rounded_product_minmax (a := -13) (b := 7) (c := -5) (d := 11)
    (S := 10) (x := x) (y := y) (by norm_num)
    (by norm_num at *; exact hx) (by norm_num at *; exact hy)
  norm_num at h
  simpa only [neg_div] using h

example {x y : ℝ} (hx : -13/10 ≤ x ∧ x ≤ -11/10)
    (hy : 3/10 ≤ y ∧ y ≤ 7/10) : -1 ≤ x*y ∧ x*y ≤ -3/10 := by
  have h := rounded_product_minmax (a := -13) (b := -11) (c := 3) (d := 7)
    (S := 10) (x := x) (y := y) (by norm_num)
    (by norm_num at *; exact hx) (by norm_num at *; exact hy)
  norm_num at h
  simpa only [neg_div] using h

end TwinBrunSieve.Certificate42

