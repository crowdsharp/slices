import Goldbach.SourceHalfDecades
import Goldbach.SourceLogKernel

/-! Second DP stage: exact power inputs and outputs, using the downward
lower boundary and upward upper boundary of the frozen source. -/
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
namespace Goldbach
namespace SourcePower
namespace Rung1
open FixedPoint Logarithm RankinSeries

def lowerBase : Interval := point 3162277660168379000000
def upperBase : Interval := point 10000000000000000000000
def zExponent : Interval := rational (10^15) 10 63
def DExponent : Interval := rational (10^15) 88 100
def uExponent : Interval := rational (10^15) 49 100
def zCandidate : Interval := powerInterval lowerBase zExponent
def DCandidate : Interval := powerInterval lowerBase DExponent
def uCandidate : Interval := powerInterval upperBase uExponent

theorem lowerBase_log : lnInterval lowerBase = ⟨14966803104461296,14966803104461297⟩ := by
  rw [lowerBase,lnInterval_point_eq_lnRat]
  change lnRat 3162277660168379000000 1000000000000000 = _
  have hn : (3162277660168379000000 : ℕ).size = 72 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  have hd : (1000000000000000 : ℕ).size = 50 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  rw [← rationalLogKernel_eq hn hd]
  simp only [rationalLogKernel,logTwo_eq]
  decide +kernel

theorem upperBase_log : lnInterval upperBase = ⟨16118095650958319,16118095650958320⟩ := by
  rw [upperBase,lnInterval_point_eq_lnRat]
  change lnRat 10000000000000000000000 1000000000000000 = _
  have hn : (10000000000000000000000 : ℕ).size = 74 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  have hd : (1000000000000000 : ℕ).size = 50 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  rw [← rationalLogKernel_eq hn hd]
  simp only [rationalLogKernel,logTwo_eq]
  decide +kernel

theorem z_input : powerInput lowerBase zExponent = ⟨2375683032454163,2375683032454179⟩ := by
  rw [powerInput,lowerBase_log]
  decide +kernel

theorem z_checks : PowerChecks lowerBase zExponent := by
  constructor
  · norm_num [lowerBase,point]
  · rw [z_input]
    norm_num [Corner.ExpBounds]

theorem z_output : zCandidate = ⟨10758358985421668,10758358985421841⟩ := by
  rw [zCandidate,powerInterval,z_input,Corner.expValue,logTwo_eq]
  decide +kernel

theorem D_input : powerInput lowerBase DExponent = ⟨13170786731925940,13170786731925942⟩ := by
  rw [powerInput,lowerBase_log]
  decide +kernel

theorem D_checks : PowerChecks lowerBase DExponent := by
  constructor
  · norm_num [lowerBase,point]
  · rw [D_input]
    norm_num [Corner.ExpBounds]

theorem D_output : DCandidate = ⟨524807460249771908510,524807460249772958127⟩ := by
  rw [DCandidate,powerInterval,D_input,Corner.expValue,logTwo_eq]
  decide +kernel

theorem u_input : powerInput upperBase uExponent = ⟨7897866868969576,7897866868969577⟩ := by
  rw [powerInput,upperBase_log]
  decide +kernel

theorem u_checks : PowerChecks upperBase uExponent := by
  constructor
  · norm_num [upperBase,point]
  · rw [u_input]
    norm_num [Corner.ExpBounds]

theorem u_output : uCandidate = ⟨2691534803926913843,2691534803926916536⟩ := by
  rw [uCandidate,powerInterval,u_input,Corner.expValue,logTwo_eq]
  decide +kernel

end Rung1
end SourcePower
end Goldbach
