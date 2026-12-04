import Subcubic.Wheel210DenominatorLower
import Subcubic.Wheel210HarmonicCertificate

namespace Subcubic.Pass102
open Wheel210
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private theorem prefix20 : scaledResiduePrefix 1000000000 210 20 = 2488956238 := by
  unfold scaledResiduePrefix scaledResidueBlock
  rw [unitResidues210_eq]
  decide +kernel

private theorem prefix25 : scaledResiduePrefix 1000000000 210 25 = 2539960440 := by
  have h20 : scaledResidueBlock 1000000000 210 20 = 11152036 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h21 : scaledResidueBlock 1000000000 210 21 = 10633138 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h22 : scaledResidueBlock 1000000000 210 22 = 10160395 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h23 : scaledResidueBlock 1000000000 210 23 = 9727903 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h24 : scaledResidueBlock 1000000000 210 24 = 9330730 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have prev := prefix20
  unfold scaledResiduePrefix at prev ⊢
  rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [prev,h20,h21,h22,h23,h24]

private theorem prefix30 : scaledResiduePrefix 1000000000 210 30 = 2581633859 := by
  have h25 : scaledResidueBlock 1000000000 210 25 = 8964719 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h26 : scaledResidueBlock 1000000000 210 26 = 8626347 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h27 : scaledResidueBlock 1000000000 210 27 = 8312588 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h28 : scaledResidueBlock 1000000000 210 28 = 8020857 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h29 : scaledResidueBlock 1000000000 210 29 = 7748908 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have prev := prefix25
  unfold scaledResiduePrefix at prev ⊢
  rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [prev,h25,h26,h27,h28,h29]

private theorem prefix35 : scaledResiduePrefix 1000000000 210 35 = 2616868202 := by
  have h30 : scaledResidueBlock 1000000000 210 30 = 7494795 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h31 : scaledResidueBlock 1000000000 210 31 = 7256826 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h32 : scaledResidueBlock 1000000000 210 32 = 7033504 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h33 : scaledResidueBlock 1000000000 210 33 = 6823512 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h34 : scaledResidueBlock 1000000000 210 34 = 6625706 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have prev := prefix30
  unfold scaledResiduePrefix at prev ⊢
  rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [prev,h30,h31,h32,h33,h34]

private theorem prefix40 : scaledResiduePrefix 1000000000 210 40 = 2647389564 := by
  have h35 : scaledResidueBlock 1000000000 210 35 = 6439036 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h36 : scaledResidueBlock 1000000000 210 36 = 6262603 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h37 : scaledResidueBlock 1000000000 210 37 = 6095580 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h38 : scaledResidueBlock 1000000000 210 38 = 5937236 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h39 : scaledResidueBlock 1000000000 210 39 = 5786907 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have prev := prefix35
  unfold scaledResiduePrefix at prev ⊢
  rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [prev,h35,h36,h37,h38,h39]

private theorem prefix45 : scaledResiduePrefix 1000000000 210 45 = 2674311301 := by
  have h40 : scaledResidueBlock 1000000000 210 40 = 5644003 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h41 : scaledResidueBlock 1000000000 210 41 = 5507995 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h42 : scaledResidueBlock 1000000000 210 42 = 5378377 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h43 : scaledResidueBlock 1000000000 210 43 = 5254730 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h44 : scaledResidueBlock 1000000000 210 44 = 5136632 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have prev := prefix40
  unfold scaledResiduePrefix at prev ⊢
  rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [prev,h40,h41,h42,h43,h44]

private theorem prefix50 : scaledResiduePrefix 1000000000 210 50 = 2698393590 := by
  have h45 : scaledResidueBlock 1000000000 210 45 = 5023725 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h46 : scaledResidueBlock 1000000000 210 46 = 4915680 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h47 : scaledResidueBlock 1000000000 210 47 = 4812185 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h48 : scaledResidueBlock 1000000000 210 48 = 4712958 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h49 : scaledResidueBlock 1000000000 210 49 = 4617741 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have prev := prefix45
  unfold scaledResiduePrefix at prev ⊢
  rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [prev,h45,h46,h47,h48,h49]

private theorem prefix55 : scaledResiduePrefix 1000000000 210 55 = 2720178656 := by
  have h50 : scaledResidueBlock 1000000000 210 50 = 4526293 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h51 : scaledResidueBlock 1000000000 210 51 = 4438395 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h52 : scaledResidueBlock 1000000000 210 52 = 4353849 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h53 : scaledResidueBlock 1000000000 210 53 = 4272466 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h54 : scaledResidueBlock 1000000000 210 54 = 4194063 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have prev := prefix50
  unfold scaledResiduePrefix at prev ⊢
  rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [prev,h50,h51,h52,h53,h54]

private theorem prefix60 : scaledResiduePrefix 1000000000 210 60 = 2740066865 := by
  have h55 : scaledResidueBlock 1000000000 210 55 = 4118495 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h56 : scaledResidueBlock 1000000000 210 56 = 4045600 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h57 : scaledResidueBlock 1000000000 210 57 = 3975233 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h58 : scaledResidueBlock 1000000000 210 58 = 3907278 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h59 : scaledResidueBlock 1000000000 210 59 = 3841603 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have prev := prefix55
  unfold scaledResiduePrefix at prev ⊢
  rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [prev,h55,h56,h57,h58,h59]

private theorem prefix65 : scaledResiduePrefix 1000000000 210 65 = 2758362223 := by
  have h60 : scaledResidueBlock 1000000000 210 60 = 3778104 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h61 : scaledResidueBlock 1000000000 210 61 = 3716667 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h62 : scaledResidueBlock 1000000000 210 62 = 3657197 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h63 : scaledResidueBlock 1000000000 210 63 = 3599601 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h64 : scaledResidueBlock 1000000000 210 64 = 3543789 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have prev := prefix60
  unfold scaledResiduePrefix at prev ⊢
  rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [prev,h60,h61,h62,h63,h64]

private theorem prefix70 : scaledResiduePrefix 1000000000 210 70 = 2775301067 := by
  have h65 : scaledResidueBlock 1000000000 210 65 = 3489687 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h66 : scaledResidueBlock 1000000000 210 66 = 3437204 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h67 : scaledResidueBlock 1000000000 210 67 = 3386279 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h68 : scaledResidueBlock 1000000000 210 68 = 3336845 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h69 : scaledResidueBlock 1000000000 210 69 = 3288829 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have prev := prefix65
  unfold scaledResiduePrefix at prev ⊢
  rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [prev,h65,h66,h67,h68,h69]

private theorem prefix75 : scaledResiduePrefix 1000000000 210 75 = 2791070745 := by
  have h70 : scaledResidueBlock 1000000000 210 70 = 3242180 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h71 : scaledResidueBlock 1000000000 210 71 = 3196830 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h72 : scaledResidueBlock 1000000000 210 72 = 3152734 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h73 : scaledResidueBlock 1000000000 210 73 = 3109840 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h74 : scaledResidueBlock 1000000000 210 74 = 3068094 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have prev := prefix70
  unfold scaledResiduePrefix at prev ⊢
  rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [prev,h70,h71,h72,h73,h74]

private theorem prefix77 : scaledResiduePrefix 1000000000 210 77 = 2797086091 := by
  have h75 : scaledResidueBlock 1000000000 210 75 = 3027462 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have h76 : scaledResidueBlock 1000000000 210 76 = 2987884 := by
    rw [scaledResidueBlock,unitResidues210_eq]; decide +kernel
  have prev := prefix75
  unfold scaledResiduePrefix at prev ⊢
  rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]; rw [prev,h75,h76]

/-- A longer finite harmonic prefix sharpens the intercept for the unconditioned wheel. -/
theorem denominator_2533 {W z : ℝ} (hW : 10^6≤W) (hz : W<z) :
    Real.log W+2533/1000 < (35/8:ℝ)*selbergDenominator W z := by
  have hw : 0<W := by linarith
  have ht := coprimeHarmonic_real_tail (Q := 210) (m := 77)
    (by norm_num) hw (by norm_num; linarith only [hW])
  rw [unitResidues210_card] at ht
  norm_num only [Nat.cast_ofNat,Nat.reduceMul,Nat.reduceAdd] at ht
  norm_num at ht
  rw [Real.log_div hw.ne' (by norm_num)] at ht
  have hb := scaledResiduePrefix_lower 1000000000 210 77 (by decide)
  rw [prefix77] at hb
  have hlog := Real.log_le_log (by norm_num : (0:ℝ)<16380) (by norm_num : (16380:ℝ)≤2^14)
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  rw [selbergDenominator_eq_full_of_lt hw.le hz]
  have hj := coprimeHarmonic_le_fullSelbergDenominator hw.le
  linarith only [ht,hb,hlog,Oppermann.Window2.log_two_bounds.2,hj]

end Subcubic.Pass102
