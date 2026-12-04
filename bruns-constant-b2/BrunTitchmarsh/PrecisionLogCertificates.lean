import BrunTitchmarsh.LogUpperCertificate

/-! Exact 12-term, power-of-two-reduced logarithm witnesses. No floating-point input. -/
set_option Elab.async false
namespace BrunTitchmarsh
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

structure PrecisionLogRow where
  n : ℕ
  k : ℕ
  lower : ℕ
  upper : ℕ

def precisionLogRows : Array PrecisionLogRow := #[
  ⟨2, 1, 693147180559, 693147180560⟩,
  ⟨3, 1, 1098612288664, 1098612288669⟩,
  ⟨4, 2, 1386294361118, 1386294361120⟩,
  ⟨5, 2, 1609437912429, 1609437912435⟩,
  ⟨7, 2, 1945910149049, 1945910149056⟩,
  ⟨9, 3, 2197224577331, 2197224577337⟩,
  ⟨10, 3, 2302585092988, 2302585092995⟩,
  ⟨11, 3, 2397895272791, 2397895272799⟩,
  ⟨12, 3, 2484906649782, 2484906649789⟩,
  ⟨13, 3, 2564949357453, 2564949357462⟩,
  ⟨14, 3, 2639057329608, 2639057329616⟩,
  ⟨25, 4, 3218875824859, 3218875824869⟩,
  ⟨26, 4, 3258096538012, 3258096538022⟩,
  ⟨49, 5, 3891820298101, 3891820298111⟩,
  ⟨50, 5, 3912023005418, 3912023005429⟩,
  ⟨98, 6, 4584967478660, 4584967478671⟩,
  ⟨121, 6, 4795790545585, 4795790545598⟩,
  ⟨122, 6, 4804021044722, 4804021044735⟩,
  ⟨159, 7, 5068904202210, 5068904202221⟩,
  ⟨169, 7, 5129898714915, 5129898714924⟩,
  ⟨170, 7, 5135798437041, 5135798437051⟩,
  ⟨583, 9, 6368187186339, 6368187186351⟩,
  ⟨970, 9, 6877296071483, 6877296071499⟩,
  ⟨2522, 11, 7832807516511, 7832807516526⟩,
  ⟨3551, 11, 8174984532928, 8174984532944⟩
]

def PrecisionLogRow.Valid (r : PrecisionLogRow) : Prop :=
  2^r.k ≤ r.n ∧ r.lower ≤ logNatLower r.n r.k ∧
    logNatUpper r.n r.k 12 ≤ (r.upper : ℚ)/1000000000000

instance precisionLogRowDecidable (r : PrecisionLogRow) : Decidable r.Valid := by
  unfold PrecisionLogRow.Valid
  infer_instance

theorem precisionLogRows_valid : ∀ i : Fin precisionLogRows.size, precisionLogRows[i].Valid := by
  decide +kernel

theorem precisionLogRow_sound {r : PrecisionLogRow} (h : r.Valid) :
    (r.lower : ℝ)/1000000000000 ≤ Real.log r.n ∧
      Real.log r.n ≤ (r.upper : ℝ)/1000000000000 := by
  have hl := logNatLower_sound h.1
  have hn : (r.lower : ℝ) ≤ logNatLower r.n r.k := by exact_mod_cast h.2.1
  have hu := logNatUpper_certificate h.1 h.2.2
  constructor
  · exact (div_le_div_of_nonneg_right hn (by norm_num)).trans hl
  · simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using hu

theorem precisionLogRows_sound (i : Fin precisionLogRows.size) :
    (precisionLogRows[i].lower : ℝ)/1000000000000 ≤ Real.log precisionLogRows[i].n ∧
      Real.log precisionLogRows[i].n ≤ (precisionLogRows[i].upper : ℝ)/1000000000000 :=
  precisionLogRow_sound (precisionLogRows_valid i)

end BrunTitchmarsh
