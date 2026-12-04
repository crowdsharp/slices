import Goldbach.SourceLogKernel

/-! Exact first-rung power inputs and outputs of the frozen revision-4 model. -/
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
namespace Goldbach
namespace SourcePower
namespace Rung0
open FixedPoint Logarithm RankinSeries

def lowerBase : Interval := exact (10^15) 1000000
def upperBase : Interval := point 3162277660168380000000

def zExponent : Interval := rational (10^15) 10 63
def DExponent : Interval := rational (10^15) 88 100
def uExponent : Interval := rational (10^15) 49 100

def zCandidate : Interval := powerInterval lowerBase zExponent
def DCandidate : Interval := powerInterval lowerBase DExponent
def uCandidate : Interval := powerInterval upperBase uExponent

theorem lowerBase_log : lnInterval lowerBase = ⟨13815510557964274,13815510557964275⟩ := by
  change lnInterval (point 1000000000000000000000) = _
  rw [lnInterval_point_eq_lnRat]
  change lnRat 1000000000000000000000 1000000000000000 = _
  have hn : (1000000000000000000000 : ℕ).size = 70 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  have hd : (1000000000000000 : ℕ).size = 50 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  rw [← rationalLogKernel_eq hn hd]
  simp only [rationalLogKernel,logTwo_eq]
  decide +kernel

theorem upperBase_log : lnInterval upperBase = ⟨14966803104461297,14966803104461298⟩ := by
  rw [upperBase,lnInterval_point_eq_lnRat]
  change lnRat 3162277660168380000000 1000000000000000 = _
  have hn : (3162277660168380000000 : ℕ).size = 72 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  have hd : (1000000000000000 : ℕ).size = 50 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  rw [← rationalLogKernel_eq hn hd]
  simp only [rationalLogKernel,logTwo_eq]
  decide +kernel

theorem z_input : powerInput lowerBase zExponent = ⟨2192938183803842,2192938183803857⟩ := by
  rw [powerInput,lowerBase_log]
  decide +kernel

theorem D_input : powerInput lowerBase DExponent = ⟨12157649291008561,12157649291008562⟩ := by
  rw [powerInput,lowerBase_log]
  decide +kernel

theorem u_input : powerInput upperBase uExponent = ⟨7333733521186035,7333733521186037⟩ := by
  rw [powerInput,upperBase_log]
  decide +kernel

theorem z_checks : PowerChecks lowerBase zExponent := by
  constructor
  · norm_num [lowerBase,exact]
  · rw [z_input]
    norm_num [Corner.ExpBounds]

theorem D_checks : PowerChecks lowerBase DExponent := by
  constructor
  · norm_num [lowerBase,exact]
  · rw [D_input]
    norm_num [Corner.ExpBounds]

theorem u_checks : PowerChecks upperBase uExponent := by
  constructor
  · norm_num [upperBase,point]
  · rw [u_input]
    norm_num [Corner.ExpBounds]

theorem z_output : zCandidate = ⟨8961505019465947,8961505019466082⟩ := by
  rw [zCandidate,powerInterval,z_input,Corner.expValue,logTwo_eq]
  decide +kernel

theorem D_output : DCandidate = ⟨190546071796324677946,190546071796324868493⟩ := by
  rw [DCandidate,powerInterval,D_input,Corner.expValue,logTwo_eq]
  decide +kernel

theorem u_output : uCandidate = ⟨1531087461682029370,1531087461682032434⟩ := by
  rw [uCandidate,powerInterval,u_input,Corner.expValue,logTwo_eq]
  decide +kernel

end Rung0
end SourcePower
end Goldbach
