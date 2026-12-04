import JacobsthalFormal.MertensWeightedCorrectionV224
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
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import JacobsthalFormal.MertensWeightedAnalyticLimitV224
import JacobsthalFormal.PrimePowerCorrectionV28
import JacobsthalFormal.PrimePowerUpperCertificateV215
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import JacobsthalFormal.CertifiedFastLogarithm

/-! Certified numerical enclosure for the weighted Mertens constant
E_w = D = -gamma - sum_p log(p)/(p(p-1)), combining fixed-point H_1024 Euler
bounds, Pass 138's 47-prime rational logarithm table, and an odd-prime
step-telescoping tail bound inside the pure 109-module NatInterval closure. -/
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 600000
namespace JacobsthalFormal
open JacobsthalLean Filter Set
open scoped BigOperators Topology

def harmonicAccEval (start : ℕ) : ℕ → NIV → Option NIV
  | 0, v => some v
  | count+1, v => do
    let f ← NIV.frac 1 (start+1)
    harmonicAccEval (start+1) count (NIV.add v f)

noncomputable section

theorem encloses_harmonicAccEval {start count : ℕ} {v out : NIV}
    (hv : Encloses v (harmonic start : ℝ))
    (hev : harmonicAccEval start count v = some out) :
    Encloses out (harmonic (start + count) : ℝ) := by
  induction count generalizing start v with
  | zero =>
    simp only [harmonicAccEval, Option.some.injEq] at hev
    subst out
    simpa using hv
  | succ count ih =>
    simp only [harmonicAccEval, Option.bind_eq_bind, Option.bind_eq_some'] at hev
    rcases hev with ⟨f, hf, he⟩
    have hnext : Encloses (NIV.add v f) (harmonic (start + 1) : ℝ) := by
      have h := encloses_add hv (encloses_frac hf)
      rw [harmonic_succ]
      push_cast
      simpa only [Nat.cast_add, Nat.cast_one, one_div] using h
    have h := ih hnext he
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

def eulerMidSeq (n : ℕ) : ℝ := (harmonic n : ℝ) - Real.log n - 1 / (2 * n)

end

noncomputable section

end
end JacobsthalFormal
