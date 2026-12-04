import Subcubic.WindowFirstPrimeBounds

/-! Generated exact rational inequalities; Lean checks each table row. -/
set_option maxHeartbeats 2000000
namespace Subcubic

noncomputable def tableFirstErrorCoefficient (i : Fin 10) : ℝ :=
  match i.val with
  | 0 => 11485985650/10^6
  | 1 => 11737518294/10^6
  | 2 => 13455389436/10^6
  | 3 => 13495080850/10^6
  | 4 => 12434816880/10^6
  | 5 => 11195420362/10^6
  | 6 => 11725792082/10^6
  | 7 => 13468468323/10^6
  | 8 => 12309341100/10^6
  | _ => 11740407579/10^6

theorem tableFirstErrorCoefficient_positive (i : Fin 10) :
    0 < tableFirstErrorCoefficient i := by
  fin_cases i <;> norm_num [tableFirstErrorCoefficient]

theorem tableFirstErrorCoefficient_valid (i : Fin 10) :
    10/((tableWindow i).b₀)^3*windowFirstEndpointUpper (tableWindow i) ≤
      tableFirstErrorCoefficient i := by
  fin_cases i <;>
    norm_num [tableFirstErrorCoefficient,windowFirstEndpointUpper,tableWindow,
      SieveWindow.b₀,SieveWindow.τ,sievePrimitiveUpper,Oppermann.betaWeight]

end Subcubic
