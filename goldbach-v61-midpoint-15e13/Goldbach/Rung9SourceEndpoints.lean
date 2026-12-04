import Goldbach.Rung9PowerData

/-! Selected tenth-stage endpoints, complete small-prime support, and
window lower bound. Powers use the source's rounded point inputs. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung9
open FixedPoint Logarithm RankinSeries ArithmeticSupports SelbergCounting

def primes : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]

def zFixed : ℤ := max (5*10^15) zCandidate.lo
def DFixed : ℤ := DCandidate.lo
def uFixed : ℤ := uCandidate.hi
def sourceBottom : ℝ := (31622776601683790000000000 : ℝ)/10^15
def sourceTop : ℝ := (100000000000000000000000000 : ℝ)/10^15
def sourceA : ℝ := Real.log ((uFixed : ℝ)/(10^15 : ℝ))
def xMinCode : Interval := divCode (10^15)
  (sub lowerBase (exact (10^15) 26)) (exact (10^15) 12)

theorem primes_valid : ∀ p ∈ primes.toFinset, p.Prime ∧ 5≤p := by decide +kernel

theorem primes_nodup : primes.Nodup := by decide +kernel

theorem source_point_inputs : lowerBase = point (stageLower 9).lo ∧
    upperBase = point (stageUpper 9).hi := by
  change lowerBase = point (halfDecade (2*10+1)).lo ∧
    upperBase = point (halfDecade (2*11)).hi
  rw [halfDecade_odd,halfDecade_even,Rung0.sqrtTen_output]
  decide +kernel

theorem z_power_sound : Contains (10^15) zCandidate (sourceBottom^(10/64 : ℝ)) := by
  simpa only [zCandidate,lowerBase,zExponent,sourceBottom,Int.cast_ofNat] using
    point_rational_power_sound 31622776601683790000000000 10 64 (by norm_num) z_checks

theorem D_power_sound : Contains (10^15) DCandidate (sourceBottom^(82/100 : ℝ)) := by
  simpa only [DCandidate,lowerBase,DExponent,sourceBottom,Int.cast_ofNat] using
    point_rational_power_sound 31622776601683790000000000 82 100 (by norm_num) D_checks

theorem u_power_sound : Contains (10^15) uCandidate (sourceTop^(49/100 : ℝ)) := by
  have h := point_rational_power_sound 100000000000000000000000000 49 100 (by norm_num) u_checks
  norm_num only [Int.cast_ofNat] at h
  norm_num [sourceTop,uCandidate] at h ⊢
  exact h

theorem fixed_endpoints : zFixed = 43714448126110888 ∧
    DFixed = 407380277804112184861190 ∧ uFixed = 245470891568503222938 := by
  rw [zFixed,DFixed,uFixed,z_output,D_output,u_output]
  norm_num

theorem z_ceiling : ceilDiv zFixed (10^15) = 44 := by
  rw [fixed_endpoints.1]
  decide +kernel

theorem source_core_coverage {p : ℕ} (hp : p.Prime) (h5 : 5≤p) :
    p < (ceilDiv zFixed (10^15)).toNat ↔ p ∈ primes := by
  rw [z_ceiling]
  constructor
  · intro h
    have hu : p≤43 := by norm_num at h; omega
    interval_cases p <;> norm_num [primes] at hp ⊢
  · intro h
    have hh : p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 := by simpa [primes] using h
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem source_u_bounds : (1 : ℝ)<(uFixed : ℝ)/(10^15 : ℝ) ∧
    (uFixed : ℝ)/(10^15 : ℝ)≤246000 := by
  rw [fixed_endpoints.2.2]
  norm_num

theorem sourceA_positive : 0<sourceA := Real.log_pos source_u_bounds.1

theorem sourceA_le_log246000 : sourceA≤Real.log 246000 :=
  Real.log_le_log (lt_trans (by norm_num) source_u_bounds.1) source_u_bounds.2

theorem xMin_output : xMinCode = ⟨2635231381306982500000000,2635231381306982500000000⟩ := by
  decide +kernel

theorem xMin_sound : Contains (10^15) xMinCode ((sourceBottom-26)/12) := by
  have hx : Contains (10^15) lowerBase sourceBottom := by
    simpa only [lowerBase,sourceBottom,Int.cast_pow,Int.cast_ofNat] using
      point_sound (by norm_num : (0 : ℤ)<10^15) 31622776601683790000000000
  exact divCode_sound (by norm_num : (0 : ℤ)<10^15)
    (Or.inl (by norm_num [exact])) (sub_sound hx (exact_sound (10^15) 26))
    (exact_sound (10^15) 12)

theorem xMin_positive : 0<xMinCode.lo := by rw [xMin_output]; norm_num

theorem source_wheel_lengths {N : ℕ} (hN : sourceBottom≤(N : ℝ)) :
    2635231381≤evenLength N ∧ 2635231381≤oddLength N := by
  have he := evenLength_common_lower N
  have ho := oddLength_real_lower N
  have hx : (2635231381 : ℝ)≤(sourceBottom-26)/12 := by norm_num [sourceBottom]
  constructor
  · exact_mod_cast (show (2635231381 : ℝ)≤evenLength N by linarith)
  · exact_mod_cast (show (2635231381 : ℝ)≤oddLength N by linarith)

end Rung9
end SourcePower
end Goldbach
