import Goldbach.SourceHalfDecades
import Goldbach.SourceLogKernel

/-! Exact sixth-stage source power computations from rounded point inputs. -/
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
namespace Goldbach
namespace SourcePower
namespace Rung5
open FixedPoint Logarithm RankinSeries

def lowerBase : Interval := point 316227766016837900000000
def upperBase : Interval := point 1000000000000000000000000
def zExponent : Interval := rational (10^15) 10 60
def DExponent : Interval := rational (10^15) 78 100
def uExponent : Interval := rational (10^15) 49 100
def zCandidate : Interval := powerInterval lowerBase zExponent
def DCandidate : Interval := powerInterval lowerBase DExponent
def uCandidate : Interval := powerInterval upperBase uExponent

theorem lowerBase_log : lnInterval lowerBase = ⟨19571973290449388,19571973290449389⟩ := by
  rw [lowerBase,lnInterval_point_eq_lnRat]
  change lnRat 316227766016837900000000 1000000000000000 = _
  have hn : (316227766016837900000000 : ℕ).size = 79 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  have hd : (1000000000000000 : ℕ).size = 50 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  rw [← rationalLogKernel_eq hn hd]
  simp only [rationalLogKernel,logTwo_eq]
  decide +kernel

theorem upperBase_log : lnInterval upperBase = ⟨20723265836946411,20723265836946412⟩ := by
  rw [upperBase,lnInterval_point_eq_lnRat]
  change lnRat 1000000000000000000000000 1000000000000000 = _
  have hn : (1000000000000000000000000 : ℕ).size = 80 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  have hd : (1000000000000000 : ℕ).size = 50 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  rw [← rationalLogKernel_eq hn hd]
  simp only [rationalLogKernel,logTwo_eq]
  decide +kernel

theorem z_input : powerInput lowerBase zExponent = ⟨3261995548408218,3261995548408239⟩ := by
  rw [powerInput,lowerBase_log]
  decide +kernel

theorem z_checks : PowerChecks lowerBase zExponent := by
  constructor
  · norm_num [lowerBase,point]
  · rw [z_input]
    norm_num [Corner.ExpBounds]

theorem z_output : zCandidate = ⟨26101572156825018,26101572156825567⟩ := by
  rw [zCandidate,powerInterval,z_input,Corner.expValue,logTwo_eq]
  decide +kernel

theorem D_input : powerInput lowerBase DExponent = ⟨15266139166550522,15266139166550524⟩ := by
  rw [powerInput,lowerBase_log]
  decide +kernel

theorem D_checks : PowerChecks lowerBase DExponent := by
  constructor
  · norm_num [lowerBase,point]
  · rw [D_input]
    norm_num [Corner.ExpBounds]

theorem D_output : DCandidate = ⟨4265795188015922804645,4265795188015931336242⟩ := by
  rw [DCandidate,powerInterval,D_input,Corner.expValue,logTwo_eq]
  decide +kernel

theorem u_input : powerInput upperBase uExponent = ⟨10154400260103741,10154400260103742⟩ := by
  rw [powerInput,upperBase_log]
  decide +kernel

theorem u_checks : PowerChecks upperBase uExponent := by
  constructor
  · norm_num [upperBase,point]
  · rw [u_input]
    norm_num [Corner.ExpBounds]

theorem u_output : uCandidate = ⟨25703957827688626015,25703957827688651720⟩ := by
  rw [uCandidate,powerInterval,u_input,Corner.expValue,logTwo_eq]
  decide +kernel

end Rung5
end SourcePower
end Goldbach
