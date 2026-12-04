import JacobsthalFormal.MangoldtPrimeTransferV224
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import JacobsthalFormal.SupportAbelIdentityV215
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.EulerProduct.Basic
import JacobsthalFormal.PrimePowerCorrectionV28
import JacobsthalFormal.PrimePowerUpperCertificateV215
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import JacobsthalFormal.PrimeThetaRealV216

/-! An unconditional limit and quantitative tail for the actual weighted
prime remainder. Identification with the separately series-defined weighted
Mertens constant remains a distinct obligation. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory intervalIntegral Filter Set
open scoped Topology BigOperators
noncomputable section

theorem primeThetaSummatory_eq_cumulative (t : ℝ) :
    primeThetaSummatory t = supportCumulative primeThetaWeight t := by
  rw [primeThetaWeight_cumulative]
  rfl

end
end JacobsthalFormal
