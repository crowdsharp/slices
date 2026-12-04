import Goldbach.SourceHalfDecades
import Goldbach.SourceLogKernel

/-! Exact tenth-stage source power computations from rounded point inputs. -/
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
namespace Goldbach
namespace SourcePower
namespace Rung9
open FixedPoint Logarithm RankinSeries

def lowerBase : Interval := point 31622776601683790000000000
def upperBase : Interval := point 100000000000000000000000000
def zExponent : Interval := rational (10^15) 10 64
def DExponent : Interval := rational (10^15) 82 100
def uExponent : Interval := rational (10^15) 49 100
def zCandidate : Interval := powerInterval lowerBase zExponent
def DCandidate : Interval := powerInterval lowerBase DExponent
def uCandidate : Interval := powerInterval upperBase uExponent

theorem lowerBase_log : lnInterval lowerBase = ⟨24177143476437479,24177143476437480⟩ := by
  rw [lowerBase,lnInterval_point_eq_lnRat]
  change lnRat 31622776601683790000000000 1000000000000000 = _
  have hn : (31622776601683790000000000 : ℕ).size = 85 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  have hd : (1000000000000000 : ℕ).size = 50 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  rw [← rationalLogKernel_eq hn hd]
  simp only [rationalLogKernel,logTwo_eq]
  decide +kernel

theorem upperBase_log : lnInterval upperBase = ⟨25328436022934502,25328436022934503⟩ := by
  rw [upperBase,lnInterval_point_eq_lnRat]
  change lnRat 100000000000000000000000000 1000000000000000 = _
  have hn : (100000000000000000000000000 : ℕ).size = 87 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  have hd : (1000000000000000 : ℕ).size = 50 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  rw [← rationalLogKernel_eq hn hd]
  simp only [rationalLogKernel,logTwo_eq]
  decide +kernel

theorem z_input : powerInput lowerBase zExponent = ⟨3777678668193356,3777678668193357⟩ := by
  rw [powerInput,lowerBase_log]
  decide +kernel

theorem z_checks : PowerChecks lowerBase zExponent := by
  constructor
  · norm_num [lowerBase,point]
  · rw [z_input]
    norm_num [Corner.ExpBounds]

theorem z_output : zCandidate = ⟨43714448126110888,43714448126110932⟩ := by
  rw [zCandidate,powerInterval,z_input,Corner.expValue,logTwo_eq]
  decide +kernel

theorem D_input : powerInput lowerBase DExponent = ⟨19825257650678732,19825257650678734⟩ := by
  rw [powerInput,lowerBase_log]
  decide +kernel

theorem D_checks : PowerChecks lowerBase DExponent := by
  constructor
  · norm_num [lowerBase,point]
  · rw [D_input]
    norm_num [Corner.ExpBounds]

theorem D_output : DCandidate = ⟨407380277804112184861190,407380277804112999622436⟩ := by
  rw [DCandidate,powerInterval,D_input,Corner.expValue,logTwo_eq]
  decide +kernel

theorem u_input : powerInput upperBase uExponent = ⟨12410933651237905,12410933651237907⟩ := by
  rw [powerInput,upperBase_log]
  decide +kernel

theorem u_checks : PowerChecks upperBase uExponent := by
  constructor
  · norm_num [upperBase,point]
  · rw [u_input]
    norm_num [Corner.ExpBounds]

theorem u_output : uCandidate = ⟨245470891568502731995,245470891568503222938⟩ := by
  rw [uCandidate,powerInterval,u_input,Corner.expValue,logTwo_eq]
  decide +kernel

end Rung9
end SourcePower
end Goldbach
