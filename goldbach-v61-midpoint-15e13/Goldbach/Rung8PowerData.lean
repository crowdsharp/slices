import Goldbach.SourceHalfDecades
import Goldbach.SourceLogKernel

/-! Exact ninth-stage source power computations from rounded point inputs. -/
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
namespace Goldbach
namespace SourcePower
namespace Rung8
open FixedPoint Logarithm RankinSeries

def lowerBase : Interval := point 10000000000000000000000000
def upperBase : Interval := point 31622776601683800000000000
def zExponent : Interval := rational (10^15) 10 64
def DExponent : Interval := rational (10^15) 82 100
def uExponent : Interval := rational (10^15) 49 100
def zCandidate : Interval := powerInterval lowerBase zExponent
def DCandidate : Interval := powerInterval lowerBase DExponent
def uCandidate : Interval := powerInterval upperBase uExponent

theorem lowerBase_log : lnInterval lowerBase = ⟨23025850929940456,23025850929940457⟩ := by
  rw [lowerBase,lnInterval_point_eq_lnRat]
  change lnRat 10000000000000000000000000 1000000000000000 = _
  have hn : (10000000000000000000000000 : ℕ).size = 84 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  have hd : (1000000000000000 : ℕ).size = 50 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  rw [← rationalLogKernel_eq hn hd]
  simp only [rationalLogKernel,logTwo_eq]
  decide +kernel

theorem upperBase_log : lnInterval upperBase = ⟨24177143476437479,24177143476437480⟩ := by
  rw [upperBase,lnInterval_point_eq_lnRat]
  change lnRat 31622776601683800000000000 1000000000000000 = _
  have hn : (31622776601683800000000000 : ℕ).size = 85 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  have hd : (1000000000000000 : ℕ).size = 50 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  rw [← rationalLogKernel_eq hn hd]
  simp only [rationalLogKernel,logTwo_eq]
  decide +kernel

theorem z_input : powerInput lowerBase zExponent = ⟨3597789207803196,3597789207803197⟩ := by
  rw [powerInput,lowerBase_log]
  decide +kernel

theorem z_checks : PowerChecks lowerBase zExponent := by
  constructor
  · norm_num [lowerBase,point]
  · rw [z_input]
    norm_num [Corner.ExpBounds]

theorem z_output : zCandidate = ⟨36517412725483756,36517412725483794⟩ := by
  rw [zCandidate,powerInterval,z_input,Corner.expValue,logTwo_eq]
  decide +kernel

theorem D_input : powerInput lowerBase DExponent = ⟨18881197762551173,18881197762551175⟩ := by
  rw [powerInput,lowerBase_log]
  decide +kernel

theorem D_checks : PowerChecks lowerBase DExponent := by
  constructor
  · norm_num [lowerBase,point]
  · rw [D_input]
    norm_num [Corner.ExpBounds]

theorem D_output : DCandidate = ⟨158489319246111093519069,158489319246111410497956⟩ := by
  rw [DCandidate,powerInterval,D_input,Corner.expValue,logTwo_eq]
  decide +kernel

theorem u_input : powerInput upperBase uExponent = ⟨11846800303454364,11846800303454366⟩ := by
  rw [powerInput,upperBase_log]
  decide +kernel

theorem u_checks : PowerChecks upperBase uExponent := by
  constructor
  · norm_num [upperBase,point]
  · rw [u_input]
    norm_num [Corner.ExpBounds]

theorem u_output : uCandidate = ⟨139636836105593614643,139636836105593893917⟩ := by
  rw [uCandidate,powerInterval,u_input,Corner.expValue,logTwo_eq]
  decide +kernel

end Rung8
end SourcePower
end Goldbach
