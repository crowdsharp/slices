import Pass88Complete
import Pass90H6Final

namespace TwinBrunSieve.Certificate90
open Certificate76 Certificate88

noncomputable def localErrorSup (Q : ℝ) : ℝ :=
  sSup ((fun u : ℝ => |actualSieveError u|) '' Set.Icc 1 Q)

theorem abel_supremum_bound {Q θ : ℝ} (hQ : 1≤Q) (hθ : 0<θ) (hθ2 : θ<2) :
    |weightedFiveRoughJ θ Q-weightedSieveMain θ Q| ≤
      min (350*Q^(-(2/5:ℝ))*(linearWeight θ 1+weightedErrorMoment θ)) (localErrorSup Q) ∧
    localErrorSup Q ≤ 944463/10^6 := by
  let V := (fun u : ℝ => |actualSieveError u|) '' Set.Icc 1 Q
  have h1 : |actualSieveError 1|∈V := ⟨1,⟨le_rfl,hQ⟩,rfl⟩
  have hU : ∀ v∈V, v ≤ 944463/10^6 := by
    rintro _ ⟨u,hu,rfl⟩
    exact uniform_twin_remainder hu.1
  have hb : BddAbove V := ⟨_, hU⟩
  have hlo : 0 ≤ localErrorSup Q := (abs_nonneg _).trans (le_csSup hb h1)
  have hl (u : ℝ) (hu : u∈Set.Icc 1 Q) : |actualSieveError u| ≤ localErrorSup Q :=
    le_csSup hb (show |actualSieveError u|∈V from ⟨u,hu,rfl⟩)
  exact ⟨le_min (weightedFiveRoughJ_sharp_error_bound (by norm_num) (fun _ hu => Certificate90H6.uniform_decay hu) hθ hθ2 hQ)
    (uniform_abel_error hQ hθ hθ2 hlo hl), csSup_le ⟨_, h1⟩ hU⟩

end TwinBrunSieve.Certificate90
