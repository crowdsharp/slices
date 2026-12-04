import Goldbach.Rung0PowerData
import Goldbach.SourceSquareRoot

/-! First half-decade source endpoint, mathematical power enclosures,
and the exact link from the computed D endpoint to the existing DP inputs. -/
set_option Elab.async false
set_option maxRecDepth 10000
namespace Goldbach
namespace SourcePower
namespace Rung0
open FixedPoint Logarithm RankinSeries

def upperEndpoint : Interval :=
  mulCode (10^15) (exact (10^15) 1000000) (sqrtInterval (10^15) (exact (10^15) 10))

def zFixed : ℤ := max (5*10^15) zCandidate.lo
def DFixed : ℤ := DCandidate.lo
def uFixed : ℤ := uCandidate.hi

theorem sqrtTen_output : sqrtInterval (10^15) (exact (10^15) 10) =
    ⟨3162277660168379,3162277660168380⟩ := by
  have h : floorSqrt 10000000000000000000000000000000 = 3162277660168379 :=
    floorSqrt_eq_of_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [sqrtInterval]
  norm_num only [exact]
  simp only [ceilSqrt,h]
  norm_num

theorem upperEndpoint_output : upperEndpoint =
    ⟨3162277660168379000000,3162277660168380000000⟩ := by
  rw [upperEndpoint,sqrtTen_output]
  decide +kernel

theorem upperBase_eq_endpoint_high : upperBase = point upperEndpoint.hi := by
  rw [upperEndpoint_output]
  rfl

theorem upperEndpoint_sound : Contains (10^15) upperEndpoint (1000000*Real.sqrt 10) := by
  exact mulCode_sound (by norm_num : (0 : ℤ) < 10^15) (exact_sound (10^15) 1000000)
    (sqrtInterval_sound (by norm_num : (0 : ℤ) < 10^15)
      (by norm_num [exact] : (0 : ℤ) ≤ (exact (10^15) 10).lo) (exact_sound (10^15) 10))

theorem z_power_sound : Contains (10^15) zCandidate ((1000000 : ℝ)^(10/63 : ℝ)) :=
  powerInterval_sound z_checks (exact_sound (10^15) 1000000)
    (rational_sound (10^15) 10 (by norm_num : (0 : ℤ) < 63))

theorem D_power_sound : Contains (10^15) DCandidate ((1000000 : ℝ)^(88/100 : ℝ)) :=
  powerInterval_sound D_checks (exact_sound (10^15) 1000000)
    (rational_sound (10^15) 88 (by norm_num : (0 : ℤ) < 100))

theorem u_power_sound : Contains (10^15) uCandidate
    ((3162277660168380000000/(10^15 : ℝ))^(49/100 : ℝ)) := by
  simpa only [upperBase] using point_rational_power_sound 3162277660168380000000 49 100
    (by norm_num) u_checks

theorem fixed_endpoints : zFixed = 8961505019465947 ∧
    DFixed = 190546071796324677946 ∧ uFixed = 1531087461682032434 := by
  rw [zFixed,DFixed,uFixed,z_output,D_output,u_output]
  norm_num

theorem Dnum_eq_source : (LogGridDP.Rung0.Dnum : ℤ) = DFixed := by
  rw [fixed_endpoints.2.1]
  norm_num [LogGridDP.Rung0.Dnum]

theorem first_source_levels :
    LogGridDP.level DFixed.toNat (10^15) 5 = 195 ∧
    LogGridDP.level DFixed.toNat (10^15) 7 = 164 ∧
    LogGridDP.globalLevel DFixed.toNat (10^15) = 195 := by
  rw [← Dnum_eq_source]
  simpa using LogGridDP.Rung0.first_levels

theorem z_ceiling : ceilDiv zFixed (10^15) = 9 := by
  rw [fixed_endpoints.1]
  decide +kernel

theorem source_core_coverage {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    p < (ceilDiv zFixed (10^15)).toNat ↔ p ∈ LogGridDP.Rung0.primes := by
  rw [z_ceiling]
  constructor
  · intro h
    have hu : p ≤ 8 := by norm_num at h; omega
    interval_cases p <;> norm_num [LogGridDP.Rung0.primes] at hp ⊢
  · intro h
    have hh : p=5 ∨ p=7 := by simpa [LogGridDP.Rung0.primes] using h
    rcases hh with rfl | rfl <;> norm_num

theorem source_u_bounds : (1 : ℝ) < (uFixed : ℝ)/(10^15 : ℝ) ∧
    (uFixed : ℝ)/(10^15 : ℝ) ≤ 1600 := by
  rw [fixed_endpoints.2.2]
  norm_num

theorem source_log_u_bounds : 0 < Real.log ((uFixed : ℝ)/(10^15 : ℝ)) ∧
    Real.log ((uFixed : ℝ)/(10^15 : ℝ)) ≤ Real.log 1600 := by
  exact ⟨Real.log_pos source_u_bounds.1,
    Real.log_le_log (lt_trans (by norm_num) source_u_bounds.1) source_u_bounds.2⟩

end Rung0
end SourcePower
end Goldbach
