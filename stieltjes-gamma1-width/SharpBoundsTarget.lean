import StieltjesGamma1Analytic
import StieltjesGamma1Numerics

namespace SharpBounds
def StieltjesGamma1Width (gamma1 : ℝ) (W : ℝ) : Prop :=
  ∃ a b : ℝ, a ≤ gamma1 ∧ gamma1 ≤ b ∧ b - a ≤ W
end SharpBounds

open JacobsthalFormal JacobsthalLean
open scoped BigOperators
set_option autoImplicit false


private theorem rpow_1024_three_halves : (1024 : ℝ) ^ (3 / 2 : ℝ) = 32768 := by
  have h32 : (1024 : ℝ) = (32 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h32, ← Real.rpow_natCast (32 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 32)]
  norm_num


/-- Certified enclosure `-0.072842 < γ_1 < -0.072790` for the first
Stieltjes constant from `G_1024''(1)`. -/
theorem stieltjes_gamma1_enclosure :
    -(72842 / 1000000 : ℝ) < stieltjesGamma1 ∧
      stieltjesGamma1 < -(72790 / 1000000 : ℝ) := by
  have hb0 : Encloses stieltjesBlk0_512Iv
      (∑ k ∈ Finset.range 512, Real.log (k + 1 : ℝ) / (k + 1 : ℝ)) := by
    simpa only [Nat.zero_add, Nat.cast_zero, zero_add] using stieltjesBlockEval_sound stieltjesBlk0_512_checked
  have hb1 := stieltjesBlockEval_sound stieltjesBlk1_513_checked
  have hp : Encloses (NIV.add stieltjesBlk0_512Iv stieltjesBlk1_513Iv)
      (∑ k ∈ Finset.range 1025, Real.log (k + 1 : ℝ) / (k + 1 : ℝ)) := by
    have hsplit : (1025 : ℕ) = 512 + 513 := rfl
    rw [hsplit, Finset.sum_range_add]
    convert encloses_add hb0 hb1 using 2
    apply Finset.sum_congr rfl
    intro k _; push_cast <;> ring
  have hs := stieltjesSub1025_checked
  unfold stieltjesSub1025Eval at hs
  simp only [Option.bind_eq_bind, Option.bind_eq_some'] at hs
  obtain ⟨l, hl, sq, hsq, tr, htr, ho⟩ := hs
  have ho_eq : NIV.add sq tr = stieltjesSub1025Iv := Option.some.inj ho
  have hl' := encloses_sharpLogPosNat hl
  have hsq' := encloses_div (encloses_mul hl' hl') (encloses_ofNat 2) hsq
  have htr' := encloses_div hl' (encloses_ofNat 2050) htr
  have hsub := encloses_add hsq' htr'
  rw [ho_eq] at hsub
  norm_num only [Nat.cast_ofNat] at hp hsub
  have hp_lo := hp.1
  have hp_hi := hp.2
  have hs_lo := hsub.1
  have hs_hi := hsub.2
  change (23959982250549639154 : ℝ) ≤
    (∑ n ∈ Finset.range 1025, Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) * 1000000000000000000 at hp_lo
  change (∑ n ∈ Finset.range 1025, Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) * 1000000000000000000 ≤
    (23959982250549642414 : ℝ) at hp_hi
  change (24032798566582386060 : ℝ) ≤
    ((Real.log 1025 * Real.log 1025) / 2 + Real.log 1025 / 2050) * 1000000000000000000 at hs_lo
  change ((Real.log 1025 * Real.log 1025) / 2 + Real.log 1025 / 2050) * 1000000000000000000 ≤
    (24032798566582390576 : ℝ) at hs_hi
  have hmid_eq : stieltjesGamma1Mid 1025 =
      (∑ n ∈ Finset.range 1025, Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) -
        ((Real.log 1025 * Real.log 1025) / 2 + Real.log 1025 / 2050) := by
    unfold stieltjesGamma1Mid stieltjesGamma1Seq
    simp only [Nat.cast_ofNat, pow_two, show (2 : ℝ) * 1025 = 2050 by norm_num]
    ring
  have herr := abs_le.mp (stieltjesGamma1_mid_error (N := 1024) (by norm_num))
  simp only [Nat.cast_ofNat] at herr
  rw [rpow_1024_three_halves] at herr
  norm_num only [Nat.cast_ofNat] at herr
  constructor <;> linarith

/-- The first Stieltjes constant lies in an interval of width 0.000052. -/
theorem stieltjes_gamma1_width :
    SharpBounds.StieltjesGamma1Width JacobsthalFormal.stieltjesGamma1 (52 / 1000000 : ℝ) := by
  obtain ⟨lower, upper⟩ := stieltjes_gamma1_enclosure
  refine ⟨-(72842 / 1000000 : ℝ), -(72790 / 1000000 : ℝ), lower.le, upper.le, ?_⟩
  norm_num

#print axioms stieltjes_gamma1_enclosure
#print axioms stieltjes_gamma1_width
