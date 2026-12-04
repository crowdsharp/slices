import Subcubic.ExtendedSieveForms
import Subcubic.PublishedPrimeSetSieve

namespace Subcubic.Pass105
open Oppermann

/-- Only lower envelopes on the two relevant sieve ranges are needed. -/
structure LowerEnvelope (γ : ℝ) (f : ℝ → ℝ) : Prop where
  initial : ∀ s, 2 ≤ s → s ≤ 4 → 2*Real.exp γ*Real.log (s-1)/s ≤ f s
  extended : ∀ s, 4 ≤ s → s ≤ 6 → 2*Real.exp γ*extendedSievef s ≤ f s

noncomputable def lowerProfile (γ : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  if 2 ≤ s ∧ s ≤ 4 then 2*Real.exp γ*Real.log (s-1)/s
  else if 4 ≤ s ∧ s ≤ 6 then 2*Real.exp γ*extendedSievef s else f s

noncomputable def upperProfile (γ s : ℝ) : ℝ :=
  if s ≤ 3 then 2*Real.exp γ/s else 2*Real.exp γ*extendedSieveF s

theorem profile_forms (γ : ℝ) (f : ℝ → ℝ) :
    PublishedExtendedSieveForms γ (upperProfile γ) (lowerProfile γ f) := by
  constructor
  · intro s _ hs
    simp [upperProfile,hs]
  · intro s hlo hhi
    by_cases h : s ≤ 3
    · obtain rfl : s = 3 := le_antisymm h hlo
      simpa [upperProfile] using (upper_formula_join γ).symm
    · simp [upperProfile,h]
  · intro s hlo hhi
    simp [lowerProfile,hlo,hhi]
  · intro s hlo hhi
    by_cases h : s ≤ 4
    · obtain rfl : s = 4 := le_antisymm h hlo
      norm_num [lowerProfile, ← lower_formula_join]
    · simp [lowerProfile,h,hlo,hhi]

theorem lower_profile_sieve {γ : ℝ} {f C₂ : ℝ → ℝ}
    (hs : PublishedPrimeSetLowerInput f C₂) (he : LowerEnvelope γ f) :
    PublishedPrimeSetLowerInput (lowerProfile γ f) C₂ := by
  have hle (s : ℝ) : lowerProfile γ f s ≤ f s := by
    unfold lowerProfile
    split_ifs with h j
    · exact he.initial s h.1 h.2
    · exact he.extended s j.1 j.2
    · exact le_rfl
  intro P B Q z D ε hB hpos hQ hz hD hε heps hadm
  apply lt_of_le_of_lt _ (hs P B Q z D ε hB hpos hQ hz hD hε heps hadm)
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (sub_le_sub_right (hle _) _)
    (mul_nonneg (Nat.cast_nonneg _) (primeSetDensity_pos P z).le)) _

end Subcubic.Pass105
