import TwinJacobsthal.Pass103Enclosure
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace TwinJacobsthal.Pass104
open Set Pass103
noncomputable section

def momentShape (x : ℝ) := 2*x^2*Real.log x-3*x^2+4*x-1

/-- Closed formula on the first interval with nonzero delay. -/
theorem model_first_interval (C : ℝ) {x : ℝ} (hx : 1≤x) (hx' : x≤2) :
    model C x = C*(x^2-momentShape x) := by
  let F := fun u : ℝ => C*(4-2*Real.log u-4/u+1/u^2)
  have df (u : ℝ) (hu : 0<u) : HasDerivAt F (-2*C*(u-1)^2/u^3) u := by
    have h := (((((hasDerivAt_const u (4:ℝ)).sub ((Real.hasDerivAt_log hu.ne').const_mul 2)).sub
      ((hasDerivAt_const u (4:ℝ)).div (hasDerivAt_id u) hu.ne')).add
      ((hasDerivAt_const u (1:ℝ)).div ((hasDerivAt_id u).pow 2) (pow_ne_zero _ hu.ne'))).const_mul C)
    convert h using 1
    dsimp
    field_simp
    <;> ring
  have he : state C 4 x = F x := by
    have hstart : state C 4 1 = F 1 := by rw [state_initial _ _ le_rfl]; simp [F]
    rcases eq_or_lt_of_le hx with rfl|h
    · exact hstart
    let f := fun t => state C 4 t-F t
    obtain ⟨v,hv,H⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) h
      ((state_cont _ _).continuousOn.sub (fun t ht => (df t (by linarith [ht.1])).continuousAt.continuousWithinAt))
      (fun t ht => by
        have hder := state_deriv (C:=C) (u:=t) ⟨ht.1,by linarith [ht.2]⟩
        have heq : model C (t-1)=C*(t-1)^2 := by rw [model,state_initial _ _ (by linarith [ht.2])]
        rw [heq] at hder
        convert hder.sub (df t (by linarith [ht.1])) using 1
        ring)
    have H' := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp H
    dsimp [f] at H'
    linarith
  rw [model,he]
  dsimp [F,momentShape]
  field_simp [show x≠0 by linarith]
  <;> ring

end
end TwinJacobsthal.Pass104
