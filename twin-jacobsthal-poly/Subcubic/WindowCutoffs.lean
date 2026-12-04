import Subcubic.WindowParameters

/-! Uniform cutoff geometry for the linear/linear/Selberg partition.
The cutoff belongs to Regime III, so no prime is omitted at equality. -/
namespace Subcubic
open Oppermann

noncomputable def windowLinearPrimes (w : SieveWindow) (X : ℝ) : Finset ℕ :=
  primeWindow (X^w.b₀) (X^w.bSp)

noncomputable def windowSelbergPrimes (w : SieveWindow) (X : ℝ) : Finset ℕ :=
  primeWindow (X^w.bSp) (X^w.bEnd)

theorem window_prime_exponent_bounds {w : SieveWindow} (hw : WindowAdmissible w)
    {X p : ℝ} (hX : w.N ≤ X) (hp : X^w.b₀ ≤ p) (hpy : p < X^w.bEnd) :
    w.b₀ ≤ Real.log p/Real.log X ∧ Real.log p/Real.log X < w.bEnd := by
  have hx := window_base_gt_one hw hX
  have hxp : 0 < X := by linarith
  have hpp : 0 < p := (Real.rpow_pos_of_pos hxp _).trans_le hp
  constructor
  · apply (le_div_iff₀ (Real.log_pos hx)).mpr
    simpa only [Real.log_rpow hxp] using Real.log_le_log (Real.rpow_pos_of_pos hxp _) hp
  · apply (div_lt_iff₀ (Real.log_pos hx)).mpr
    simpa only [Real.log_rpow hxp] using Real.log_lt_log hpp hpy

theorem window_reduced_log_ratio {w : SieveWindow} (hw : WindowAdmissible w)
    {X p : ℝ} (hX : w.N ≤ X) (hp : 0 < p) :
    Real.log (X^w.τ/p)/Real.log (X^w.b₀) =
      (w.τ-Real.log p/Real.log X)*w.k₁ := by
  have hx := window_base_gt_one hw hX
  have hxp : 0 < X := by linarith
  rw [Real.log_div (Real.rpow_pos_of_pos hxp _).ne' hp.ne',
    Real.log_rpow hxp, Real.log_rpow hxp]
  dsimp [SieveWindow.b₀]
  field_simp [(Real.log_pos hx).ne',hw.k₁_pos.ne']

theorem window_linear_ratio_bounds {w : SieveWindow} (hw : WindowAdmissible w)
    {X p : ℝ} (hX : w.N ≤ X) (hp : X^w.b₀ ≤ p) (hps : p < X^w.bSp) :
    (199/100 : ℝ) < Real.log (X^w.τ/p)/Real.log (X^w.b₀) ∧
    Real.log (X^w.τ/p)/Real.log (X^w.b₀) ≤ w.s-1 := by
  have hx := window_base_gt_one hw hX
  have hxp : 0 < X := by linarith
  have hpp := (Real.rpow_pos_of_pos hxp _).trans_le hp
  have hb := window_prime_exponent_bounds hw hX hp
    (hps.trans (Real.rpow_lt_rpow_of_exponent_lt hx hw.split_lt_end))
  have hbs : Real.log p/Real.log X < w.bSp := by
    apply (div_lt_iff₀ (Real.log_pos hx)).mpr
    simpa only [Real.log_rpow hxp] using Real.log_lt_log hpp hps
  rw [window_reduced_log_ratio hw hX hpp]
  have ht : w.τ*w.k₁=w.s := div_mul_cancel₀ _ hw.k₁_pos.ne'
  have hb0 : w.b₀*w.k₁=1 := one_div_mul_cancel hw.k₁_pos.ne'
  have hsp : w.bSp*w.k₁=w.s-199/100 := by
    dsimp [SieveWindow.bSp, SieveWindow.τ]
    field_simp [hw.k₁_pos.ne']
    <;> ring
  have hleft := mul_lt_mul_of_pos_right hbs hw.k₁_pos
  have hright := mul_le_mul_of_nonneg_right hb.1 hw.k₁_pos.le
  constructor <;> nlinarith only [ht,hb0,hsp,hleft,hright]

theorem window_linear_level {w : SieveWindow} (hw : WindowAdmissible w)
    {X p : ℝ} (hX : w.N ≤ X) (hp : X^w.b₀ ≤ p) (hps : p < X^w.bSp) :
    X^w.b₀ ≤ X^w.τ/p := by
  have hx := window_base_gt_one hw hX
  have hxp : 0 < X := by linarith
  have hpp := (Real.rpow_pos_of_pos hxp _).trans_le hp
  have hz : 1 < X^w.b₀ := Real.one_lt_rpow hx (window_boundaries_positive hw).1
  have h := (window_linear_ratio_bounds hw hX hp hps).1
  have hm := (lt_div_iff₀ (Real.log_pos hz)).mp h
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hxp _)
    (div_pos (Real.rpow_pos_of_pos hxp _) hpp)).mp
  nlinarith only [hm,Real.log_pos hz]

theorem window_selberg_cutoff_lt_z {w : SieveWindow} (hw : WindowAdmissible w)
    {X p : ℝ} (hX : w.N ≤ X) (hp : X^w.bSp ≤ p) :
    Real.sqrt (X^w.τ/p) < X^w.b₀ := by
  have hx := window_base_gt_one hw hX
  have hxp : 0 < X := by linarith
  have hsp := Real.rpow_pos_of_pos hxp w.bSp
  have hpp := hsp.trans_le hp
  have hquot := div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hxp w.τ).le hsp hp
  rw [← Real.rpow_sub hxp] at hquot
  have hexp : w.τ-w.bSp < w.b₀*2 := by
    dsimp [SieveWindow.bSp,SieveWindow.b₀]
    have h := div_lt_div_of_pos_right (show (199/100 : ℝ)<2 by norm_num) hw.k₁_pos
    convert h using 1 <;> ring
  have hsquare : X^(w.b₀*2)=(X^w.b₀)^2 := by
    rw [Real.rpow_mul hxp.le, Real.rpow_two]
  have hlt := hquot.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hx hexp)
  rw [hsquare] at hlt
  exact (Real.sqrt_lt' (Real.rpow_pos_of_pos hxp _)).mpr hlt

theorem window_reduced_level_lower {w : SieveWindow} (hw : WindowAdmissible w)
    {X p : ℝ} (hX : w.N ≤ X) (hp : 0 < p) (hpy : p < X^w.bEnd) :
    w.N^(w.τ-w.bEnd) < X^w.τ/p := by
  have hx := window_base_gt_one hw hX
  have hxp : 0 < X := by linarith
  have hn : 0 ≤ w.N := by linarith [hw.base_large]
  calc
    _ ≤ X^(w.τ-w.bEnd) := Real.rpow_le_rpow hn hX (sub_pos.mpr hw.end_lt_tau).le
    _ = X^w.τ/X^w.bEnd := Real.rpow_sub hxp _ _
    _ < _ := div_lt_div_of_pos_left (Real.rpow_pos_of_pos hxp _) hp hpy

theorem window_linear_primes_subset {w : SieveWindow} (hw : WindowAdmissible w)
    {X : ℝ} (hX : w.N ≤ X) :
    windowLinearPrimes w X ⊆ primeWindow (X^w.b₀) (X^w.bEnd) :=
  primeWindow_mono_upper (Real.rpow_le_rpow_of_exponent_le
    (window_base_gt_one hw hX).le hw.split_lt_end.le)

theorem window_selberg_primes_eq_sdiff {w : SieveWindow} (hw : WindowAdmissible w)
    {X : ℝ} (hX : w.N ≤ X) :
    primeWindow (X^w.b₀) (X^w.bEnd) \ windowLinearPrimes w X = windowSelbergPrimes w X := by
  have h0 := Real.rpow_lt_rpow_of_exponent_lt (window_base_gt_one hw hX)
    (hw.first_lt_three.trans hw.three_lt_split)
  ext p
  simp only [Finset.mem_sdiff,windowLinearPrimes,windowSelbergPrimes,mem_primeWindow]
  constructor
  · rintro ⟨⟨hpp,hp,hpy⟩,hn⟩
    exact ⟨hpp,le_of_not_gt (fun h => hn ⟨hpp,hp,h⟩),hpy⟩
  · rintro ⟨hpp,hp,hpy⟩
    exact ⟨⟨hpp,h0.le.trans hp,hpy⟩,fun h => (not_lt_of_ge hp) h.2.2⟩

end Subcubic
