import Pass95.FiniteBridge

/-! Exact rational arithmetic for the corrected C₂ = 110 table.
The component bounds are data. Their analytic justification is a separate obligation. -/
namespace Subcubic.Pass95

structure WindowTerms where
  k₂ : ℚ
  lowerSieve : ℚ
  upperSelberg : ℚ
  remainder : ℚ
  squareLoss : ℚ
  weight : ℚ
  reportedNet : ℚ
  reportedMultiplicity : ℚ

def windowTerms : Fin 8 → WindowTerms
  | 0 => ⟨51/25, 19612496923/10000000000, 19103646227/10000000000, 17364039/1000000000, 34134007/10000000000,
   9599999999/10000000000, 301076299/10000000000, 602152598/9599999999⟩
  | 1 => ⟨51/25, 19960216667/10000000000, 3887816703/2000000000, 29501437/2000000000, 1676337/625000000,
   9599999999/10000000000, 13872183/400000000, 693609150/9599999999⟩
  | 2 => ⟨51/25, 5158477763/2500000000, 20195739079/10000000000, 23656091/2000000000, 1837501/1000000000,
   9599999999/10000000000, 75379127/2500000000, 603033016/9599999999⟩
  | 3 => ⟨101/50, 21407767367/10000000000, 2610804033/1250000000, 51597221/2000000000, 2518397/2500000000,
   9799999999/10000000000, 25327541/1000000000, 506550820/9799999999⟩
  | 4 => ⟨99/50, 22298575489/10000000000, 171137321/78125000, 3603207/400000000, 3611993/10000000000,
   10199999999/10000000000, 299306233/10000000000, 598612466/10199999999⟩
  | 5 => ⟨99/50, 11408092121/5000000000, 560525687/250000000, 21514911/10000000000, 115521/2500000000,
   10199999999/10000000000, 373179767/10000000000, 746359534/10199999999⟩
  | 6 => ⟨99/50, 11464950623/5000000000, 11298344521/5000000000, 4619019/5000000000, 114633/2500000000,
   10199999999/10000000000, 161757817/5000000000, 647031268/10199999999⟩
  | 7 => ⟨99/50, 2295922897/1000000000, 22711243557/10000000000, 959/10000000000, 114633/2500000000,
   10199999999/10000000000, 123762961/5000000000, 70721692/1457142857⟩

def WindowTerms.net (w : WindowTerms) : ℚ :=
  w.lowerSieve - w.upperSelberg - w.remainder - w.squareLoss

def WindowTerms.multiplicity (w : WindowTerms) : ℚ := 2 * w.net / w.weight

theorem window_arithmetic : ∀ i : Fin 8,
    let w := windowTerms i
    let rawWeight := 3 - w.k₂ * (1 + 1 / 10^14)
    w.weight ≤ rawWeight ∧ rawWeight < w.weight + 1 / 10^10 ∧
      0 < w.weight ∧ 0 < w.net ∧ w.net = w.reportedNet ∧
      w.multiplicity = w.reportedMultiplicity := by
  decide +kernel

theorem minimum_at_W8 : ∀ i : Fin 8,
    (windowTerms 7).multiplicity ≤ (windowTerms i).multiplicity := by
  decide +kernel

theorem W8_exact :
    (windowTerms 7).multiplicity = 70721692/1457142857 ∧
      (48534/1000000 : ℚ) < 70721692/1457142857 := by
  decide +kernel

/-- Adjacent windows share their endpoints. W8 has no upper cutoff. -/
def inWindow (i : Fin 8) (X : ℝ) : Prop :=
  match i with
  | 0 => windowStart ≤ X ∧ X ≤ 10^40
  | 1 => 10^40 ≤ X ∧ X ≤ 10^43
  | 2 => 10^43 ≤ X ∧ X ≤ 10^48
  | 3 => 10^48 ≤ X ∧ X ≤ 10^57
  | 4 => 10^57 ≤ X ∧ X ≤ 10^110
  | 5 => 10^110 ≤ X ∧ X ≤ 10^260
  | 6 => 10^260 ≤ X ∧ X ≤ 10^750
  | 7 => 10^750 ≤ X

theorem windows_cover {X : ℝ} (hX : windowStart ≤ X) : ∃ i, inWindow i X := by
  by_cases h0 : X ≤ 10^40
  · exact ⟨0, hX, h0⟩
  by_cases h1 : X ≤ 10^43
  · exact ⟨1, le_of_not_ge h0, h1⟩
  by_cases h2 : X ≤ 10^48
  · exact ⟨2, le_of_not_ge h1, h2⟩
  by_cases h3 : X ≤ 10^57
  · exact ⟨3, le_of_not_ge h2, h3⟩
  by_cases h4 : X ≤ 10^110
  · exact ⟨4, le_of_not_ge h3, h4⟩
  by_cases h5 : X ≤ 10^260
  · exact ⟨5, le_of_not_ge h4, h5⟩
  by_cases h6 : X ≤ 10^750
  · exact ⟨6, le_of_not_ge h5, h6⟩
  exact ⟨7, le_of_not_ge h6⟩

/-- Use any proved, normalized multiplicity estimate for the relevant window.
The analytic proof must supply the window inequalities for the chosen quantity M. -/
theorem uniform_floor_of_window_bounds {X M : ℝ} (hX : windowStart ≤ X)
    (bounds : ∀ i, inWindow i X → ((windowTerms i).multiplicity : ℝ) ≤ M) :
    (48534/1000000 : ℝ) < M := by
  obtain ⟨i, hi⟩ := windows_cover hX
  have hmin := minimum_at_W8 i
  rw [W8_exact.1] at hmin
  have hrat := W8_exact.2.trans_le hmin
  have hreal : (48534/1000000 : ℝ) < ((windowTerms i).multiplicity : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hrat
  exact hreal.trans_le (bounds i hi)

end Subcubic.Pass95
