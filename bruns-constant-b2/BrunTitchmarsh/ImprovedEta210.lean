import BrunTitchmarsh.AcceleratedGamma
import BrunTitchmarsh.Wheel
import Mathlib.Data.Int.GCD
import BrunTitchmarsh.RealDiscrepancy
import BrunTitchmarsh.JWheelConstant
import BrunTitchmarsh.Wheel210
import BrunTitchmarsh.Wheel30030
import BrunTitchmarsh.WheelSieve
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination
import BrunTitchmarsh.OptimalWeights
import BrunTitchmarsh.SelbergEta
import Mathlib.Data.Nat.Squarefree
import BrunTitchmarsh.PrimeCounting
import BrunTitchmarsh.PrimeSieve
import BrunTitchmarsh.RealLevelSieve
import BrunTitchmarsh.Asymptotic210Parameters
import BrunTitchmarsh.OriginTransfer
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import BrunTitchmarsh.UniversalWheelEnvelope

/-! The imported Oppermann gamma enclosure strengthens numerical eta and
asymptotic certificates without changing any prior finite-range theorem. -/
namespace BrunTitchmarsh
open Filter Topology

theorem selbergEta_210_improved_lower :
    (2644763933085 / 1000000000000 : ℝ) < selbergEta 210 := by
  have hg := euler_gamma_enclosure.1
  have hp := prime_log_sum_lower
  have hw := wheelLogFloor_sum_sound 210
  rw [wheelLogFloor_210] at hw
  norm_num only [Nat.cast_ofNat] at hw
  unfold selbergEta
  linarith

theorem jSum_210_improved_lower {X : ℝ} (hX : 1 ≤ X) :
    (8 / 35 : ℝ) * (Real.log X + 2644763933085 / 1000000000000) -
      (87 / 20 : ℝ) / Real.sqrt X < jSum 210 X := by
  have h := jSum_210_eta_lower hX
  have he := selbergEta_210_improved_lower
  linarith

theorem jSum_210_improved_normalized_lower {X : ℝ} (hX : 1 ≤ X) :
    Real.log X + 2644763933085 / 1000000000000 - (609 / 32 : ℝ) / Real.sqrt X <
      (35 / 8 : ℝ) * jSum 210 X := by
  have h := jSum_210_improved_lower hX
  simp only [div_eq_mul_inv] at h ⊢
  linarith

end BrunTitchmarsh
