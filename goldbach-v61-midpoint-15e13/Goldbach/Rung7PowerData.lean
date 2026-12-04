import Goldbach.SourceHalfDecades
import Goldbach.SourceLogKernel

/-! Exact eighth-stage source power computations from rounded point inputs. -/
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
namespace Goldbach
namespace SourcePower
namespace Rung7
open FixedPoint Logarithm RankinSeries

def lowerBase : Interval := point 3162277660168379000000000
def upperBase : Interval := point 10000000000000000000000000
def zExponent : Interval := rational (10^15) 10 64
def DExponent : Interval := rational (10^15) 82 100
def uExponent : Interval := rational (10^15) 49 100
def zCandidate : Interval := powerInterval lowerBase zExponent
def DCandidate : Interval := powerInterval lowerBase DExponent
def uCandidate : Interval := powerInterval upperBase uExponent

theorem lowerBase_log : lnInterval lowerBase = ⟨21874558383443433,21874558383443434⟩ := by
  rw [lowerBase,lnInterval_point_eq_lnRat]
  change lnRat 3162277660168379000000000 1000000000000000 = _
  have hn : (3162277660168379000000000 : ℕ).size = 82 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  have hd : (1000000000000000 : ℕ).size = 50 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  rw [← rationalLogKernel_eq hn hd]
  simp only [rationalLogKernel,logTwo_eq]
  decide +kernel

theorem upperBase_log : lnInterval upperBase = ⟨23025850929940456,23025850929940457⟩ := by
  rw [upperBase,lnInterval_point_eq_lnRat]
  change lnRat 10000000000000000000000000 1000000000000000 = _
  have hn : (10000000000000000000000000 : ℕ).size = 84 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  have hd : (1000000000000000 : ℕ).size = 50 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  rw [← rationalLogKernel_eq hn hd]
  simp only [rationalLogKernel,logTwo_eq]
  decide +kernel

theorem z_input : powerInput lowerBase zExponent = ⟨3417899747413036,3417899747413037⟩ := by
  rw [powerInput,lowerBase_log]
  decide +kernel

theorem z_checks : PowerChecks lowerBase zExponent := by
  constructor
  · norm_num [lowerBase,point]
  · rw [z_input]
    norm_num [Corner.ExpBounds]

theorem z_output : zCandidate = ⟨30505278902670238,30505278902670269⟩ := by
  rw [zCandidate,powerInterval,z_input,Corner.expValue,logTwo_eq]
  decide +kernel

theorem D_input : powerInput lowerBase DExponent = ⟨17937137874423615,17937137874423616⟩ := by
  rw [powerInput,lowerBase_log]
  decide +kernel

theorem D_checks : PowerChecks lowerBase DExponent := by
  constructor
  · norm_num [lowerBase,point]
  · rw [D_input]
    norm_num [Corner.ExpBounds]

theorem D_output : DCandidate = ⟨61659500186148162464100,61659500186148224123695⟩ := by
  rw [DCandidate,powerInterval,D_input,Corner.expValue,logTwo_eq]
  decide +kernel

theorem u_input : powerInput upperBase uExponent = ⟨11282666955670823,11282666955670824⟩ := by
  rw [powerInput,upperBase_log]
  decide +kernel

theorem u_checks : PowerChecks upperBase uExponent := by
  constructor
  · norm_num [upperBase,point]
  · rw [u_input]
    norm_num [Corner.ExpBounds]

theorem u_output : uCandidate = ⟨79432823472428082554,79432823472428161988⟩ := by
  rw [uCandidate,powerInterval,u_input,Corner.expValue,logTwo_eq]
  decide +kernel

end Rung7
end SourcePower
end Goldbach
