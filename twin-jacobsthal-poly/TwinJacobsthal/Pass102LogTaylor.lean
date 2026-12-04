import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TwinJacobsthal.Pass102.DPMesh

/-- The cubic Taylor polynomial majorizes the logarithm on the entire nonnegative half-line. -/
theorem log_cubic_majorant {x : ℝ} (hx : 0≤x) :
    Real.log (1+x) ≤ x-x^2/2+x^3/3 := by
  let f := fun t : ℝ => t-t^2/2+t^3/3-Real.log (1+t)
  have hd (t : ℝ) (ht : 0≤t) : HasDerivAt f (1-t+t^2-1/(1+t)) t := by
    have hl := ((hasDerivAt_id t).const_add 1).log (by change 1+t≠0; linarith)
    have h := ((((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2)).add
      (((hasDerivAt_id t).pow 3).div_const 3)).sub hl)
    convert h using 1 <;> simp [f,id_eq] <;> ring
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0≤t := interior_subset ht
      rw [(hd t ht').deriv]
      have hpos : 0<1+t := by linarith
      apply sub_nonneg.mpr
      apply (div_le_iff₀ hpos).mpr
      nlinarith only [pow_nonneg ht' 3]
  have h := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simpa [f,sub_nonneg] using h

end TwinJacobsthal.Pass102.DPMesh
