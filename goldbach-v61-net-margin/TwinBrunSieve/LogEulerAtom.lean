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

theorem logEulerAtom_second_hasDerivAt (A L s : ℝ) (hn : 1+A*Real.exp (-L*s) ≠ 0) :
    HasDerivAt (deriv (logEulerAtom A L))
      (L^2*(A*Real.exp (-L*s))/(1+A*Real.exp (-L*s))^2) s := by
  apply (logEulerAtomSlope_hasDerivAt A L s hn).congr_of_eventuallyEq
  have hc := ((eulerAtom_inner_hasDerivAt A L s).const_add 1).continuousAt
  filter_upwards [hc.eventually_ne hn] with t ht
  exact (logEulerAtom_hasDerivAt A L t ht).deriv

theorem logEulerAtom_deriv_zero (A L : ℝ) (hn : 1+A ≠ 0) :
    deriv (logEulerAtom A L) 0 = -L*A/(1+A) := by
  have h := (logEulerAtom_hasDerivAt A L 0 (by simpa using hn)).deriv
  simpa [logEulerAtomSlope] using h

theorem logEulerAtom_second_deriv_zero (A L : ℝ) (hn : 1+A ≠ 0) :
    deriv (deriv (logEulerAtom A L)) 0 = L^2*A/(1+A)^2 := by
  simpa using (logEulerAtom_second_hasDerivAt A L 0 (by simpa using hn)).deriv

end TwinBrunSieve
