import BrunTitchmarsh.SharpGlobalBounds

/-- The all-interval Brun–Titchmarsh bound at the sharp denominator shift. -/
theorem bt_shift_all_y_sharp {x y : ℝ} (hx : 0 ≤ x) (hy : 1 < y) :
    (Nat.primeCounting ⌊x + y⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) <
      2 * y / (Real.log y + (5 / 2 - Real.log 5)) := by
  simpa only [BrunTitchmarsh.globalSharpConstant] using
    BrunTitchmarsh.primeCounting_sub_global_sharp hx hy

#print axioms bt_shift_all_y_sharp
