import TwinBrunSieve.TwinPrimeIntervals
import BrunTitchmarsh.SmallPrimeEnvelope
import BrunTitchmarsh.SmallLengthCertificates
import BrunTitchmarsh.SharpGlobalBounds
import BrunTitchmarsh.OriginTransfer
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import BrunTitchmarsh.LogUpperCertificate
import BrunTitchmarsh.ImprovedEta210
import BrunTitchmarsh.LargeRangeApplications
import BrunTitchmarsh.GlobalStrongBounds
import JacobsthalFormal.PrimeTailBTInputsV231
import JacobsthalFormal.PrimeTailBTComparisonV231
import JacobsthalFormal.PrimeTailNearBoundV230
import JacobsthalFormal.FastSharpLogV226
import BrunTitchmarsh.SieveWeights
import BrunTitchmarsh.RealLevelSieve
import BrunTitchmarsh.Wheel
import Mathlib.Data.Int.GCD
import BrunTitchmarsh.RealDiscrepancy
import BrunTitchmarsh.JWheelConstant
import BrunTitchmarsh.Wheel210
import BrunTitchmarsh.Wheel30030
import BrunTitchmarsh.WheelSieve
import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.Primorial
import BrunTitchmarsh.WheelAsymptoticParameters
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination
import BrunTitchmarsh.OptimalWeights
import BrunTitchmarsh.SelbergEta
import Mathlib.Data.Nat.Squarefree
import BrunTitchmarsh.PrimeCounting
import BrunTitchmarsh.PrimeSieve
import BrunTitchmarsh.Asymptotic210Parameters
import BrunTitchmarsh.UniversalWheelEnvelope
import Mathlib.Data.Real.Pi.Bounds
import BrunTitchmarsh.Squarefree210
import BrunTitchmarsh.PrecisionLogCertificates
import BrunTitchmarsh.AnalyticWindowFramework
import BrunTitchmarsh.Table4Enclosures47
import CoordinatorV44Count114
import Count110
import Count104
import Count107
import Count109
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace TwinBrunSieve.Certificate114AllScale
set_option autoImplicit false

open Certificate114Counts Certificate111Quarter Certificate112Counts

theorem negative_power_of_root_lower {y a : ℝ} {n : ℕ} (hy : 0 < y)
    (ha : 0 < a) (hn : n ≠ 0) (hpow : a^n ≤ y) :
    y^(-(1/(n:ℝ))) ≤ 1/a := by
  have hroot : a ≤ y^(1/(n:ℝ)) := by
    apply le_of_pow_le_pow_left₀ (n:=n) hn (Real.rpow_nonneg hy.le _)
    rw [← Real.rpow_mul_natCast hy.le]
    have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    rw [one_div_mul_cancel hnR,Real.rpow_one]
    exact hpow
  rw [Real.rpow_neg hy.le]
  simpa only [one_div] using one_div_le_one_div_of_le ha hroot

end TwinBrunSieve.Certificate114AllScale
