import Subcubic.Wheel210Counts
import Mathlib.Tactic.FieldSimp

/-! Real endpoints and strict interval errors, including the right-continuous jumps. -/
namespace Subcubic.Wheel210

noncomputable def density (Q : ℕ) : ℝ := (mass Q : ℝ) / Q

/-- N_Q(X), counting positive integers up to the natural floor of X. -/
noncomputable def realCount (Q : ℕ) (X : ℝ) : ℝ := (prefixCount Q ⌊X⌋₊ : ℝ)

noncomputable def realError (Q : ℕ) (X : ℝ) : ℝ := realCount Q X - density Q * X

noncomputable def intervalError (Q : ℕ) (α β : ℝ) : ℝ :=
  realCount Q β - realCount Q α - density Q * (β - α)

theorem intervalError_eq_sub (Q : ℕ) (α β : ℝ) :
    intervalError Q α β = realError Q β - realError Q α := by
  unfold intervalError realError
  ring

theorem density_eq_totient (Q : ℕ) : density Q = (Q.totient : ℝ) / Q := by
  simp [density, mass_eq_totient]

theorem realError_scaled (Q : ℕ) (hQ : 0 < Q) (X : ℝ) :
    (Q : ℝ) * realError Q X =
      (scaledError Q ⌊X⌋₊ : ℝ) - (mass Q : ℝ) * (X - (⌊X⌋₊ : ℝ)) := by
  have hq : (Q : ℝ) ≠ 0 := by positivity
  unfold realError realCount density scaledError
  push_cast
  field_simp
  ring

/-- A finite residue certificate lifts to *all* real endpoints. The lower bound
is strict because X - floor X < 1; this is needed for the manuscript's strict
interval discrepancy rather than just a weak triangle-inequality bound. -/
theorem realError_bounds {Q : ℕ} (hQ : 0 < Q) (hm : 0 < mass Q) {lo hi : ℤ}
    (hc : ∀ r : Fin Q, lo ≤ scaledError Q r ∧ scaledError Q r ≤ hi)
    {X : ℝ} (hX : 0 ≤ X) :
    ((lo - mass Q : ℤ) : ℝ) / Q < realError Q X ∧
      realError Q X ≤ (hi : ℝ) / Q := by
  have hb := scaledError_bounds_of_finite hQ hc ⌊X⌋₊
  have hlo : (lo : ℝ) ≤ (scaledError Q ⌊X⌋₊ : ℝ) := by exact_mod_cast hb.1
  have hhi : (scaledError Q ⌊X⌋₊ : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hb.2
  have hfrac0 : 0 ≤ X - (⌊X⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le hX)
  have hfrac1 : X - (⌊X⌋₊ : ℝ) < 1 := by linarith [Nat.lt_floor_add_one X]
  have hm' : (0 : ℝ) < (mass Q : ℝ) := by exact_mod_cast hm
  have hq : (0 : ℝ) < Q := by positivity
  have hs := realError_scaled Q hQ X
  constructor
  · apply (div_lt_iff₀ hq).mpr
    push_cast
    nlinarith
  · apply (le_div_iff₀ hq).mpr
    nlinarith

theorem intervalError_abs_lt {Q : ℕ} (hQ : 0 < Q) (hm : 0 < mass Q) {lo hi : ℤ}
    (hc : ∀ r : Fin Q, lo ≤ scaledError Q r ∧ scaledError Q r ≤ hi)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    |intervalError Q α β| < ((hi - lo + mass Q : ℤ) : ℝ) / Q := by
  have ha := realError_bounds hQ hm hc hα
  have hb := realError_bounds hQ hm hc hβ
  rw [intervalError_eq_sub, abs_lt]
  have hd : ((hi - lo + mass Q : ℤ) : ℝ) / Q =
      (hi : ℝ) / Q - ((lo - mass Q : ℤ) : ℝ) / Q := by
    push_cast
    ring
  rw [hd]
  constructor <;> linarith

end Subcubic.Wheel210
