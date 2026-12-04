import TwinBrunSieve.KernelLogDerivatives

namespace TwinBrunSieve
open Filter
open scoped Topology

noncomputable def logEulerAtom (A L s : ℝ) : ℝ := Real.log (1+A*Real.exp (-L*s))
noncomputable def logEulerAtomSlope (A L s : ℝ) : ℝ :=
  -L*(A*Real.exp (-L*s))/(1+A*Real.exp (-L*s))

theorem eulerAtom_inner_hasDerivAt (A L s : ℝ) :
    HasDerivAt (fun t : ℝ => A*Real.exp (-L*t)) (-L*(A*Real.exp (-L*s))) s := by
  have h := (((hasDerivAt_id s).const_mul (-L)).exp).const_mul A
  convert h using 1
  simp only [id_eq]
  ring

theorem logEulerAtom_hasDerivAt (A L s : ℝ) (hn : 1+A*Real.exp (-L*s) ≠ 0) :
    HasDerivAt (logEulerAtom A L) (logEulerAtomSlope A L s) s :=
  ((eulerAtom_inner_hasDerivAt A L s).const_add 1).log hn

theorem logEulerAtomSlope_hasDerivAt (A L s : ℝ) (hn : 1+A*Real.exp (-L*s) ≠ 0) :
    HasDerivAt (logEulerAtomSlope A L)
      (L^2*(A*Real.exp (-L*s))/(1+A*Real.exp (-L*s))^2) s := by
  have h := ((eulerAtom_inner_hasDerivAt A L s).const_mul (-L)).div
    ((eulerAtom_inner_hasDerivAt A L s).const_add 1) hn
  convert h using 1
  dsimp only [logEulerAtomSlope]
  ring

end TwinBrunSieve
