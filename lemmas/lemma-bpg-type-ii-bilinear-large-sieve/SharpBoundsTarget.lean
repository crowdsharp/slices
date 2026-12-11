import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.Periodic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Monoid.NatCast
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.InvLog
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Basic.Real.Basic
import Mathlib.Computability.Reduce
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FinEnum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Indexes
import Mathlib.Data.Multiset.Interval
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.GCD.Prime
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sign
import Mathlib.Data.Set.Subsingleton
import Mathlib.Data.ZMod.Units
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.Init
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Util.Qq
namespace SharpBounds
def BpgZhangToPolymath8bGap (C : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ((Nat.nth Nat.Prime (n + 1) : ℝ) - (Nat.nth Nat.Prime n : ℝ)) ≤ C
end SharpBounds
namespace SharpBounds
def Polymath8bUncondGapBound (H : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ((Nat.nth Nat.Prime (n + 1) : ℝ) - (Nat.nth Nat.Prime n : ℝ)) ≤ H
end SharpBounds
namespace SharpBounds.Summits
def target_conjecture : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ((Nat.nth Nat.Prime (n + 1) : ℝ) - (Nat.nth Nat.Prime n : ℝ)) ≤ 246
end SharpBounds.Summits
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
section ImportedBV1
namespace BoundedGaps.Maynard
open scoped BigOperators
def coprimeResidues (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (Nat.Coprime · q)
theorem coprimeResidues_nonempty {q : ℕ} (hq : 0 < q) :
    (coprimeResidues q).Nonempty := by
  by_cases hq1 : q = 1
  · subst q
    simp [coprimeResidues]
  · have hq0 : q ≠ 0 := Nat.ne_of_gt hq
    have h1q : 1 < q :=
      Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hq0, hq1⟩
    refine ⟨1, ?_⟩
    simp [coprimeResidues, h1q]
def primeCountUpTo (x q a : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter
    (fun n => n.Prime ∧ n % q = a % q)).card
def primeCountTotal (x : ℕ) : ℕ :=
  Nat.primeCounting x
noncomputable def progressionDiscrepancy (x q a : ℕ) : ℝ :=
  |(primeCountUpTo x q a : ℝ) -
    (primeCountTotal x : ℝ) / (Nat.totient q : ℝ)|
noncomputable def maxProgressionDiscrepancy (x q : ℕ) : ℝ :=
  if hq : 0 < q then
    (coprimeResidues q).sup' (coprimeResidues_nonempty hq)
      (progressionDiscrepancy x q)
  else 0
noncomputable def modulusCutoff (θ : ℝ) (x : ℕ) : ℕ :=
  ⌊Real.rpow (x : ℝ) θ⌋₊
def hasPrimeLevel (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧
      ∀ x : ℕ, X₀ ≤ x →
        (∑ q ∈ Finset.Icc 1 (modulusCutoff θ x),
          maxProgressionDiscrepancy x q) ≤
          C * (x : ℝ) / Real.rpow (Real.log (x : ℝ)) A
def bombieriVinogradov : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 / 2 → hasPrimeLevel θ
end BoundedGaps.Maynard
end ImportedBV1
section ImportedBV2
namespace BoundedGaps.Maynard
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable def chebyshevProgressionSum (x q a : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x with n % q = a % q,
    ArithmeticFunction.vonMangoldt n
noncomputable def weightedProgressionDiscrepancy (x q a : ℕ) : ℝ :=
  |chebyshevProgressionSum x q a -
    (x : ℝ) / (Nat.totient q : ℝ)|
noncomputable def maxWeightedProgressionDiscrepancy (x q : ℕ) : ℝ :=
  if hq : 0 < q then
    (coprimeResidues q).sup' (coprimeResidues_nonempty hq)
      (weightedProgressionDiscrepancy x q)
  else 0
theorem weightedEndpointRange_nonempty {x : ℕ} (hx : 2 ≤ x) :
    (Finset.Icc 2 x).Nonempty :=
  ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
noncomputable def maxWeightedProgressionDiscrepancyUpTo
    (x q : ℕ) : ℝ :=
  if hx : 2 ≤ x then
    (Finset.Icc 2 x).sup' (weightedEndpointRange_nonempty hx)
      (fun y => maxWeightedProgressionDiscrepancy y q)
  else 0
def hasWeightedBombieriVinogradovWindow : Prop :=
  ∀ A : ℝ, 0 < A →
    ∃ B : ℕ, A + 4 < (B : ℝ) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
      ∀ x : ℕ, X₀ ≤ x → ∀ Q : ℕ, 1 ≤ Q →
        (Q : ℝ) ≤ Real.sqrt (x : ℝ) /
          (Real.log (x : ℝ)) ^ B →
          (∑ q ∈ Finset.Icc 1 Q,
            maxWeightedProgressionDiscrepancyUpTo x q) ≤
            C * (x : ℝ) /
              Real.rpow (Real.log (x : ℝ)) A
theorem chebyshevProgressionSum_eq_of_mod_eq
    {x q a b : ℕ} (h : a % q = b % q) :
    chebyshevProgressionSum x q a = chebyshevProgressionSum x q b := by
  simp only [chebyshevProgressionSum]
  congr 1
  ext n
  simp [h]
theorem chebyshevProgressionSum_one_zero (x : ℕ) :
    chebyshevProgressionSum x 1 0 = Chebyshev.psi (x : ℝ) := by
  rw [chebyshevProgressionSum, Chebyshev.psi, Nat.floor_natCast]
  have hfilter :
      (Finset.Icc 1 x).filter (fun n => n % 1 = 0 % 1) = Finset.Icc 1 x := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mod_one]
    tauto
  have hinterval : Finset.Icc 1 x = Finset.Ioc 0 x := by
    simpa using Finset.Icc_succ_left_eq_Ioc 0 x
  rw [hfilter, hinterval]
theorem maxWeightedProgressionDiscrepancyUpTo_eq_sup_residues
    {x q : ℕ} (hx : 2 ≤ x) (hq : 0 < q) :
    maxWeightedProgressionDiscrepancyUpTo x q =
      (coprimeResidues q).sup' (coprimeResidues_nonempty hq) (fun a =>
        (Finset.Icc 2 x).sup' (weightedEndpointRange_nonempty hx) (fun y =>
          weightedProgressionDiscrepancy y q a)) := by
  rw [maxWeightedProgressionDiscrepancyUpTo, dif_pos hx]
  simp_rw [maxWeightedProgressionDiscrepancy, dif_pos hq]
  exact Finset.sup'_comm (weightedEndpointRange_nonempty hx)
    (coprimeResidues_nonempty hq)
    (fun y a => weightedProgressionDiscrepancy y q a)
end BoundedGaps.Maynard
end ImportedBV2
section ImportedBV3
namespace BoundedGaps.Maynard
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable def twistedChebyshevSum
    (x q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 x,
    χ n * (ArithmeticFunction.vonMangoldt n : ℂ)
noncomputable def characterOrthogonalityKernel (q a n : ℕ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ q,
    χ (a : ZMod q)⁻¹ * χ (n : ZMod q)
theorem characterOrthogonalityKernel_eq_of_coprime
    {q a n : ℕ} [NeZero q] (ha : Nat.Coprime a q) :
    characterOrthogonalityKernel q a n =
      if (a : ZMod q) = (n : ZMod q) then (q.totient : ℂ) else 0 := by
  unfold characterOrthogonalityKernel
  have hunit : IsUnit (a : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    exact ha
  simpa using
    (DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit (n : ZMod q))
theorem characterOrthogonalityKernel_eq_mod_of_coprime
    {q a n : ℕ} [NeZero q] (ha : Nat.Coprime a q) :
    characterOrthogonalityKernel q a n =
      if a % q = n % q then (q.totient : ℂ) else 0 := by
  rw [characterOrthogonalityKernel_eq_of_coprime ha]
  congr 1
  simpa using (ZMod.natCast_eq_natCast_iff' a n q)
theorem inv_totient_mul_characterOrthogonalityKernel
    {q a n : ℕ} [NeZero q] (ha : Nat.Coprime a q) :
    (q.totient : ℂ)⁻¹ * characterOrthogonalityKernel q a n =
      if a % q = n % q then 1 else 0 := by
  rw [characterOrthogonalityKernel_eq_mod_of_coprime ha]
  split_ifs
  · rw [inv_mul_cancel₀]
    norm_num [Nat.totient_pos.mpr q.pos_of_neZero, NeZero.ne q]
  · simp
theorem chebyshevProgressionSum_complex_eq_character_average
    {x q a : ℕ} [NeZero q] (ha : Nat.Coprime a q) :
    (chebyshevProgressionSum x q a : ℂ) =
      (q.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          χ (a : ZMod q)⁻¹ * twistedChebyshevSum x q χ := by
  simp only [chebyshevProgressionSum, twistedChebyshevSum, Complex.ofReal_sum]
  rw [Finset.mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  simp only [← mul_assoc]
  rw [← Finset.sum_mul]
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  change (if n % q = a % q then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) =
    ((q.totient : ℂ)⁻¹ * characterOrthogonalityKernel q a n) *
      (ArithmeticFunction.vonMangoldt n : ℂ)
  rw [inv_totient_mul_characterOrthogonalityKernel ha]
  by_cases h : n % q = a % q
  · have h' : a % q = n % q := h.symm
    rw [if_pos h, if_pos h']
    simp
  · have h' : ¬a % q = n % q := fun h'' => h h''.symm
    rw [if_neg h, if_neg h']
    simp
end BoundedGaps.Maynard
end ImportedBV3
section ImportedBV4
namespace BoundedGaps.Maynard
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable def coprimeTwistedChebyshevSum
    (x q r : ℕ) (χ : DirichletCharacter ℂ r) : ℂ :=
  ∑ n ∈ Finset.Icc 1 x with Nat.Coprime n q,
    χ n * (ArithmeticFunction.vonMangoldt n : ℂ)
theorem dirichletCharacter_eq_primitiveCharacter_of_coprime
    {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ}
    (hn : Nat.Coprime n q) :
    χ n = χ.primitiveCharacter n := by
  have hi : IsCoprime (n : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hn
  have h := χ.primitiveCharacter_apply_of_isCoprime hi
  simpa using h.symm
theorem twistedChebyshevSum_eq_coprime_add_nonCoprime
    (x q r : ℕ) (χ : DirichletCharacter ℂ r) :
    twistedChebyshevSum x r χ =
      coprimeTwistedChebyshevSum x q r χ +
        ∑ n ∈ Finset.Icc 1 x with ¬Nat.Coprime n q,
          χ n * (ArithmeticFunction.vonMangoldt n : ℂ) := by
  rw [twistedChebyshevSum, coprimeTwistedChebyshevSum]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
theorem nonCoprimeTwistedChebyshevSum_eq_zero
    (x q : ℕ) (χ : DirichletCharacter ℂ q) :
    (∑ n ∈ Finset.Icc 1 x with ¬Nat.Coprime n q,
      χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  have hn_not_coprime : ¬Nat.Coprime n q := (Finset.mem_filter.mp hn).2
  have hn_nonunit : ¬IsUnit (n : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    exact hn_not_coprime
  rw [MulChar.map_nonunit χ hn_nonunit, zero_mul]
theorem twistedChebyshevSum_eq_coprime
    (x q : ℕ) (χ : DirichletCharacter ℂ q) :
    twistedChebyshevSum x q χ = coprimeTwistedChebyshevSum x q q χ := by
  rw [twistedChebyshevSum_eq_coprime_add_nonCoprime,
    nonCoprimeTwistedChebyshevSum_eq_zero, add_zero]
theorem coprimeTwistedChebyshevSum_eq_primitive
    {x q : ℕ} (χ : DirichletCharacter ℂ q) :
    coprimeTwistedChebyshevSum x q q χ =
      coprimeTwistedChebyshevSum x q χ.conductor χ.primitiveCharacter := by
  unfold coprimeTwistedChebyshevSum
  apply Finset.sum_congr rfl
  intro n hn
  have hn_coprime : Nat.Coprime n q := (Finset.mem_filter.mp hn).2
  rw [dirichletCharacter_eq_primitiveCharacter_of_coprime χ hn_coprime]
theorem primitiveTwistedChebyshevSum_eq_add_correction
    (x q : ℕ) (χ : DirichletCharacter ℂ q) :
    twistedChebyshevSum x χ.conductor χ.primitiveCharacter =
      twistedChebyshevSum x q χ +
        ∑ n ∈ Finset.Icc 1 x with ¬Nat.Coprime n q,
          χ.primitiveCharacter n *
            (ArithmeticFunction.vonMangoldt n : ℂ) := by
  rw [twistedChebyshevSum_eq_coprime_add_nonCoprime]
  rw [← coprimeTwistedChebyshevSum_eq_primitive χ]
  rw [← twistedChebyshevSum_eq_coprime]
end BoundedGaps.Maynard
end ImportedBV4
section ImportedBV5
namespace BoundedGaps.Maynard
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable def primePowerCorrectionSum
    (x q r : ℕ) (χ : DirichletCharacter ℂ r) : ℂ :=
  ∑ n ∈ Finset.Icc 1 x with IsPrimePow n ∧ ¬Nat.Coprime n q,
    χ n * (Real.log (n.minFac : ℝ) : ℂ)
theorem nonCoprimeTwistedChebyshevSum_eq_primePowerCorrectionSum
    (x q r : ℕ) (χ : DirichletCharacter ℂ r) :
    (∑ n ∈ Finset.Icc 1 x with ¬Nat.Coprime n q,
      χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) =
      primePowerCorrectionSum x q r χ := by
  unfold primePowerCorrectionSum
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hpp : IsPrimePow n
  · simp only [ArithmeticFunction.vonMangoldt_apply, if_pos hpp]
    by_cases hcop : Nat.Coprime n q
    · simp [hcop, hpp]
    · simp [hcop, hpp]
  · simp only [ArithmeticFunction.vonMangoldt_apply, if_neg hpp]
    simp [hpp]
theorem minFac_dvd_of_isPrimePow_not_coprime
    {n q : ℕ} (hn : IsPrimePow n) (hnot : ¬Nat.Coprime n q) :
    n.minFac ∣ q := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hn
  have hnotp : ¬Nat.Coprime p q := by
    intro hcp
    apply hnot
    exact (Nat.coprime_pow_left_iff hk p q).2 hcp
  have hpdvd : p ∣ q := by
    by_contra hpdvd
    exact hnotp (hp.coprime_iff_not_dvd.mpr hpdvd)
  rw [hp.pow_minFac hk.ne']
  exact hpdvd
theorem not_coprime_iff_minFac_dvd_of_isPrimePow
    {n q : ℕ} (hn : IsPrimePow n) :
    ¬Nat.Coprime n q ↔ n.minFac ∣ q := by
  constructor
  · exact minFac_dvd_of_isPrimePow_not_coprime hn
  · intro hdiv hcop
    have hmin_coprime : Nat.Coprime n.minFac q :=
      hcop.coprime_dvd_left (Nat.minFac_dvd n)
    exact (Nat.minFac_prime hn.ne_one).coprime_iff_not_dvd.mp hmin_coprime hdiv
theorem primitiveTwistedChebyshevSum_eq_add_primePowerCorrection
    (x q : ℕ) (χ : DirichletCharacter ℂ q) :
    twistedChebyshevSum x χ.conductor χ.primitiveCharacter =
      twistedChebyshevSum x q χ +
        primePowerCorrectionSum x q χ.conductor χ.primitiveCharacter := by
  rw [primitiveTwistedChebyshevSum_eq_add_correction]
  rw [nonCoprimeTwistedChebyshevSum_eq_primePowerCorrectionSum]
end BoundedGaps.Maynard
end ImportedBV5
section ImportedBV6
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable def primePowerCorrectionMass (x q : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x with IsPrimePow n ∧ ¬Nat.Coprime n q,
    Real.log (n.minFac : ℝ)
def primePowerCorrectionPairs (x q : ℕ) : Finset (ℕ × ℕ) :=
  (q.primeFactors ×ˢ Finset.Icc 1 x).filter fun pk => pk.1 ^ pk.2 ≤ x
theorem primePowerCorrectionMass_eq_pair_sum
    {x q : ℕ} (hq : q ≠ 0) :
    primePowerCorrectionMass x q =
      ∑ pk ∈ primePowerCorrectionPairs x q,
        Real.log (pk.1 : ℝ) := by
  rw [primePowerCorrectionMass, primePowerCorrectionPairs]
  apply Finset.sum_bij
      (fun n _ => (n.minFac, n.factorization n.minFac))
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnx, hpp, hncop⟩
    have hnx_bounds : 1 ≤ n ∧ n ≤ x := Finset.mem_Icc.mp hnx
    have hp : Nat.Prime n.minFac := Nat.minFac_prime hpp.ne_one
    have hk : 0 < n.factorization n.minFac := by
      rw [pos_iff_ne_zero]
      intro hkzero
      apply hpp.ne_one
      simpa [hkzero] using hpp.minFac_pow_factorization_eq.symm
    have hpow := hpp.minFac_pow_factorization_eq
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨Nat.mem_primeFactors.mpr
        ⟨hp, minFac_dvd_of_isPrimePow_not_coprime hpp hncop, hq⟩,
      Finset.mem_Icc.mpr
        ⟨hk, (Nat.lt_pow_self hp.one_lt).le.trans
          (hpow.trans_le hnx_bounds.2)⟩⟩,
      hpow.trans_le hnx_bounds.2⟩
  · intro n₁ hn₁ n₂ hn₂ hpair
    have hpp₁ : IsPrimePow n₁ := (Finset.mem_filter.mp hn₁).2.1
    have hpp₂ : IsPrimePow n₂ := (Finset.mem_filter.mp hn₂).2.1
    have hpow₁ := hpp₁.minFac_pow_factorization_eq
    have hpow₂ := hpp₂.minFac_pow_factorization_eq
    calc
      n₁ = n₁.minFac ^ n₁.factorization n₁.minFac := hpow₁.symm
      _ = n₂.minFac ^ n₂.factorization n₂.minFac :=
        congrArg (fun z : ℕ × ℕ => z.1 ^ z.2) hpair
      _ = n₂ := hpow₂
  · rintro ⟨p, k⟩ hpk
    rcases Finset.mem_filter.mp hpk with ⟨hprod, hpow⟩
    rcases Finset.mem_product.mp hprod with ⟨hpq, hkx⟩
    have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hpq
    have hpdvd : p ∣ q := Nat.dvd_of_mem_primeFactors hpq
    have hk : 0 < k := (Finset.mem_Icc.mp hkx).1
    have hpp : IsPrimePow (p ^ k) :=
      (isPrimePow_nat_iff (p ^ k)).mpr ⟨p, k, hp, hk, rfl⟩
    have hncop : ¬Nat.Coprime (p ^ k) q := by
      rw [not_coprime_iff_minFac_dvd_of_isPrimePow hpp,
        hp.pow_minFac hk.ne']
      exact hpdvd
    have hone : 1 ≤ p ^ k := one_le_pow₀ hp.one_le
    have hnmem : p ^ k ∈
        (Finset.Icc 1 x).filter
          (fun n => IsPrimePow n ∧ ¬Nat.Coprime n q) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hone, hpow⟩, hpp, hncop⟩
    refine ⟨p ^ k, hnmem, ?_⟩
    simp [hp.pow_minFac hk.ne', hp.factorization_pow]
  · intro n hn
    rfl
theorem sum_prime_powers_log_le_log
    {x p : ℕ} (hx : 2 ≤ x) (hp : Nat.Prime p) :
    (∑ k ∈ Finset.Icc 1 x with p ^ k ≤ x,
      Real.log (p : ℝ)) ≤ Real.log (x : ℝ) := by
  have hx0 : x ≠ 0 := by omega
  have hfilter :
      (Finset.Icc 1 x).filter (fun k => p ^ k ≤ x) =
        Finset.Icc 1 (p.log x) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, _⟩, hpow⟩
      exact ⟨hk1, Nat.le_log_of_pow_le hp.one_lt hpow⟩
    · rintro ⟨hk1, hklog⟩
      have hpow : p ^ k ≤ x :=
        (Nat.le_log_iff_pow_le hp.one_lt hx0).mp hklog
      have hkx : k ≤ x :=
        (Nat.lt_pow_self hp.one_lt).le.trans hpow
      exact ⟨⟨hk1, hkx⟩, hpow⟩
  rw [hfilter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hlogp : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast hp.one_lt)
  have hnatlog : (p.log x : ℝ) ≤ Real.log (x : ℝ) / Real.log (p : ℝ) := by
    simpa [Real.logb] using Real.natLog_le_logb x p
  have hmul := mul_le_mul_of_nonneg_right hnatlog hlogp.le
  field_simp [hlogp.ne'] at hmul
  simpa [Nat.cast_ofNat] using hmul
theorem primePowerCorrectionMass_le_log_mul_card_primeFactors
    {x q : ℕ} (hx : 2 ≤ x) (hq : 1 ≤ q) :
    primePowerCorrectionMass x q ≤
      Real.log (x : ℝ) * (q.primeFactors.card : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  rw [primePowerCorrectionMass_eq_pair_sum hq0]
  calc
    (∑ pk ∈ primePowerCorrectionPairs x q,
        Real.log (pk.1 : ℝ)) =
        ∑ p ∈ q.primeFactors,
          ∑ k ∈ Finset.Icc 1 x with p ^ k ≤ x,
            Real.log (p : ℝ) := by
      simp only [primePowerCorrectionPairs, Finset.sum_filter,
        Finset.sum_product]
    _ ≤ ∑ p ∈ q.primeFactors, Real.log (x : ℝ) := by
      apply Finset.sum_le_sum
      intro p hpq
      exact sum_prime_powers_log_le_log hx
        (Nat.prime_of_mem_primeFactors hpq)
    _ = Real.log (x : ℝ) * (q.primeFactors.card : ℝ) := by
      simp [Finset.sum_const, mul_comm]
theorem card_primeFactors_le_two_mul_log
    {q : ℕ} (hq : 1 ≤ q) :
    (q.primeFactors.card : ℝ) ≤ 2 * Real.log (q : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  have htwo_prod : 2 ^ q.primeFactors.card ≤
      ∏ p ∈ q.primeFactors, p := by
    apply Finset.pow_card_le_prod
    intro p hpq
    exact (Nat.prime_of_mem_primeFactors hpq).two_le
  have hprod_q : (∏ p ∈ q.primeFactors, p) ≤ q :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
  have hpow_q : 2 ^ q.primeFactors.card ≤ q := htwo_prod.trans hprod_q
  have hlog_le : Real.log ((2 ^ q.primeFactors.card : ℕ) : ℝ) ≤
      Real.log (q : ℝ) := by
    apply Real.log_le_log
    · positivity
    · exact_mod_cast hpow_q
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog_le
  have hhalf_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    exact h
  have hcard_half : (q.primeFactors.card : ℝ) * (1 / 2) ≤
      (q.primeFactors.card : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hhalf_log_two (by positivity)
  nlinarith
theorem norm_primePowerCorrectionSum_le_mass
    (x q r : ℕ) (χ : DirichletCharacter ℂ r) :
    ‖primePowerCorrectionSum x q r χ‖ ≤
      primePowerCorrectionMass x q := by
  unfold primePowerCorrectionSum primePowerCorrectionMass
  calc
    ‖∑ n ∈ Finset.Icc 1 x with IsPrimePow n ∧ ¬Nat.Coprime n q,
        χ n * (Real.log (n.minFac : ℝ) : ℂ)‖ ≤
        ∑ n ∈ Finset.Icc 1 x with IsPrimePow n ∧ ¬Nat.Coprime n q,
          ‖χ n * (Real.log (n.minFac : ℝ) : ℂ)‖ := by
      apply norm_sum_le
    _ ≤ ∑ n ∈ Finset.Icc 1 x with IsPrimePow n ∧ ¬Nat.Coprime n q,
        Real.log (n.minFac : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul]
      have hχ : ‖χ (n : ZMod r)‖ ≤ 1 :=
        DirichletCharacter.norm_le_one χ (n : ZMod r)
      have hlog : 0 ≤ Real.log (n.minFac : ℝ) :=
        Real.log_natCast_nonneg _
      have hnormlog : ‖(Real.log (n.minFac : ℝ) : ℂ)‖ =
          Real.log (n.minFac : ℝ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
      rw [hnormlog]
      simpa using (mul_le_mul_of_nonneg_right hχ hlog)
theorem norm_primePowerCorrectionSum_le_log_mul_sq
    {x q r : ℕ} (χ : DirichletCharacter ℂ r)
    (hx : 2 ≤ x) (hq : 1 ≤ q) :
    ‖primePowerCorrectionSum x q r χ‖ ≤
      (Real.log ((q * x : ℕ) : ℝ)) ^ 2 := by
  have hlogx : 0 ≤ Real.log (x : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  have hcard := card_primeFactors_le_two_mul_log hq
  have hcard_mul :
      Real.log (x : ℝ) * (q.primeFactors.card : ℝ) ≤
        Real.log (x : ℝ) * (2 * Real.log (q : ℝ)) :=
    mul_le_mul_of_nonneg_left hcard hlogx
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hx0 : (x : ℝ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
  calc
    ‖primePowerCorrectionSum x q r χ‖ ≤
        primePowerCorrectionMass x q :=
      norm_primePowerCorrectionSum_le_mass x q r χ
    _ ≤ Real.log (x : ℝ) * (q.primeFactors.card : ℝ) :=
      primePowerCorrectionMass_le_log_mul_card_primeFactors hx hq
    _ ≤ Real.log (x : ℝ) * (2 * Real.log (q : ℝ)) := hcard_mul
    _ ≤ (Real.log (q : ℝ) + Real.log (x : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (Real.log (q : ℝ) - Real.log (x : ℝ))]
    _ = (Real.log ((q * x : ℕ) : ℝ)) ^ 2 := by
      rw [Nat.cast_mul, Real.log_mul hq0 hx0]
theorem norm_primitiveTwistedChebyshevSum_sub_le_log_mul_sq
    {x q : ℕ} (χ : DirichletCharacter ℂ q)
    (hx : 2 ≤ x) (hq : 1 ≤ q) :
    ‖twistedChebyshevSum x χ.conductor χ.primitiveCharacter -
        twistedChebyshevSum x q χ‖ ≤
      (Real.log ((q * x : ℕ) : ℝ)) ^ 2 := by
  rw [primitiveTwistedChebyshevSum_eq_add_primePowerCorrection]
  simpa using
    norm_primePowerCorrectionSum_le_log_mul_sq χ.primitiveCharacter hx hq
end BoundedGaps.Maynard
end ImportedBV6
section ImportedBV7
namespace BoundedGaps.Maynard
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable def centeredTwistedChebyshevSum
    (x q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  letI : DecidableEq (DirichletCharacter ℂ q) := Classical.decEq _
  twistedChebyshevSum x q χ -
    if χ = 1 then (Chebyshev.psi (x : ℝ) : ℂ) else 0
theorem centeredTwistedChebyshevSum_one (x : ℕ) :
    centeredTwistedChebyshevSum x 1
      (1 : DirichletCharacter ℂ 1) = 0 := by
  rw [centeredTwistedChebyshevSum, if_pos rfl, sub_eq_zero]
  rw [twistedChebyshevSum, Chebyshev.psi, Nat.floor_natCast]
  have hinterval : Finset.Icc 1 x = Finset.Ioc 0 x := by
    simpa using Finset.Icc_succ_left_eq_Ioc 0 x
  rw [hinterval]
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hu : IsUnit (n : ZMod 1) := by
    exact ⟨1, Subsingleton.elim _ _⟩
  rw [MulChar.one_apply hu]
  simp
theorem primitiveCharacter_eq_one_iff
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter = 1 ↔ χ = 1 := by
  constructor
  · intro h
    have hchange := χ.changeLevel_primitiveCharacter
    rw [h, DirichletCharacter.changeLevel_one] at hchange
    exact hchange.symm
  · rintro rfl
    exact DirichletCharacter.primitiveCharacter_one
theorem centeredPrimitive_sub_centered_eq
    {x q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    centeredTwistedChebyshevSum x χ.conductor χ.primitiveCharacter -
        centeredTwistedChebyshevSum x q χ =
      twistedChebyshevSum x χ.conductor χ.primitiveCharacter -
        twistedChebyshevSum x q χ := by
  classical
  rw [centeredTwistedChebyshevSum, centeredTwistedChebyshevSum]
  rw [if_congr (primitiveCharacter_eq_one_iff χ) rfl]
  ring_nf
  rfl
theorem chebyshevProgressionSum_sub_global_eq_centered_character_average
    {x q a : ℕ} [NeZero q] (ha : Nat.Coprime a q) :
    ((chebyshevProgressionSum x q a -
        Chebyshev.psi (x : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          χ (a : ZMod q)⁻¹ * centeredTwistedChebyshevSum x q χ := by
  classical
  have hraw := chebyshevProgressionSum_complex_eq_character_average
    (x := x) (q := q) (a := a) ha
  have hone_inv : (1 : DirichletCharacter ℂ q) (a : ZMod q)⁻¹ = 1 := by
    have hunit : IsUnit (a : ZMod q) := by
      rw [ZMod.isUnit_iff_coprime]
      exact ha
    rcases hunit with ⟨u, hu⟩
    rw [← hu]
    rw [ZMod.inv_coe_unit]
    exact MulChar.one_apply_coe (R' := ℂ) (u⁻¹)
  simp_rw [centeredTwistedChebyshevSum]
  simp only [Complex.ofReal_sub, Complex.ofReal_div, hraw]
  rw [Finset.mul_sum]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  have hsum :
      (∑ χ : DirichletCharacter ℂ q,
        χ (a : ZMod q)⁻¹ *
          (if χ = 1 then (Chebyshev.psi (x : ℝ) : ℂ) else 0)) =
        (Chebyshev.psi (x : ℝ) : ℂ) := by
    simp [hone_inv]
  rw [hsum]
  rw [← Finset.mul_sum]
  push_cast
  ring
theorem abs_chebyshevProgressionSum_sub_global_le_centered_average
    {x q a : ℕ} [NeZero q] (ha : Nat.Coprime a q) :
    |chebyshevProgressionSum x q a -
        Chebyshev.psi (x : ℝ) / (q.totient : ℝ)| ≤
      (q.totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          ‖centeredTwistedChebyshevSum x q χ‖ := by
  have hphi : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hunit : IsUnit (a : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    exact ha
  rcases hunit with ⟨u, hu⟩
  have hχnorm (χ : DirichletCharacter ℂ q) :
      ‖χ (a : ZMod q)⁻¹‖ = 1 := by
    rw [← hu, ZMod.inv_coe_unit]
    exact χ.unit_norm_eq_one (u⁻¹)
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  change ‖((chebyshevProgressionSum x q a -
      Chebyshev.psi (x : ℝ) / (q.totient : ℝ) : ℝ) : ℂ)‖ ≤ _
  rw [chebyshevProgressionSum_sub_global_eq_centered_character_average ha]
  rw [norm_mul]
  have hinvnorm : ‖(q.totient : ℂ)⁻¹‖ = (q.totient : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  rw [hinvnorm]
  apply mul_le_mul_of_nonneg_left
  · calc
      ‖∑ χ : DirichletCharacter ℂ q,
          χ (a : ZMod q)⁻¹ * centeredTwistedChebyshevSum x q χ‖ ≤
          ∑ χ : DirichletCharacter ℂ q,
            ‖χ (a : ZMod q)⁻¹ * centeredTwistedChebyshevSum x q χ‖ := by
        apply norm_sum_le
      _ = ∑ χ : DirichletCharacter ℂ q,
          ‖centeredTwistedChebyshevSum x q χ‖ := by
        apply Finset.sum_congr rfl
        intro χ hχ
        rw [norm_mul, hχnorm, one_mul]
  · positivity
theorem norm_centeredTwistedChebyshevSum_le_log_sq_add_primitive
    {x q : ℕ} (χ : DirichletCharacter ℂ q)
    (hx : 2 ≤ x) (hq : 1 ≤ q) :
    ‖centeredTwistedChebyshevSum x q χ‖ ≤
      (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
        ‖centeredTwistedChebyshevSum
          x χ.conductor χ.primitiveCharacter‖ := by
  have hq0 : q ≠ 0 := by omega
  letI : NeZero q := ⟨hq0⟩
  have hdiff := centeredPrimitive_sub_centered_eq (x := x) χ
  have hraw := norm_primitiveTwistedChebyshevSum_sub_le_log_mul_sq χ hx hq
  have hcenter :
      ‖centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter -
            centeredTwistedChebyshevSum x q χ‖ ≤
        (Real.log ((q * x : ℕ) : ℝ)) ^ 2 := by
    rw [hdiff]
    exact hraw
  calc
    ‖centeredTwistedChebyshevSum x q χ‖ =
        ‖centeredTwistedChebyshevSum
            x χ.conductor χ.primitiveCharacter -
          (centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter -
            centeredTwistedChebyshevSum x q χ)‖ := by
      congr 1
      ring
    _ ≤ ‖centeredTwistedChebyshevSum
            x χ.conductor χ.primitiveCharacter‖ +
        ‖centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter -
            centeredTwistedChebyshevSum x q χ‖ := norm_sub_le _ _
    _ ≤ ‖centeredTwistedChebyshevSum
            x χ.conductor χ.primitiveCharacter‖ +
        (Real.log ((q * x : ℕ) : ℝ)) ^ 2 := by
      simpa [add_comm] using
        (add_le_add_left hcenter
          ‖centeredTwistedChebyshevSum
            x χ.conductor χ.primitiveCharacter‖)
    _ = (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
        ‖centeredTwistedChebyshevSum
          x χ.conductor χ.primitiveCharacter‖ := by ring
theorem inv_totient_mul_sum_norm_centered_le_log_sq_add_primitive
    {x q : ℕ} (hx : 2 ≤ x) (hq : 1 ≤ q) :
    (q.totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          ‖centeredTwistedChebyshevSum x q χ‖ ≤
      (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
        (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            ‖centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter‖ := by
  have hq0 : q ≠ 0 := by omega
  letI : NeZero q := ⟨hq0⟩
  have hpoint : ∀ χ : DirichletCharacter ℂ q,
      ‖centeredTwistedChebyshevSum x q χ‖ ≤
        (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
          ‖centeredTwistedChebyshevSum
            x χ.conductor χ.primitiveCharacter‖ := by
    intro χ
    exact norm_centeredTwistedChebyshevSum_le_log_sq_add_primitive χ hx hq
  have hsum :
      ∑ χ : DirichletCharacter ℂ q,
          ‖centeredTwistedChebyshevSum x q χ‖ ≤
        (q.totient : ℝ) * (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
          ∑ χ : DirichletCharacter ℂ q,
            ‖centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter‖ := by
    calc
      ∑ χ : DirichletCharacter ℂ q,
          ‖centeredTwistedChebyshevSum x q χ‖ ≤
          ∑ χ : DirichletCharacter ℂ q,
            ((Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
              ‖centeredTwistedChebyshevSum
                x χ.conductor χ.primitiveCharacter‖) := by
        apply Finset.sum_le_sum
        intro χ hχ
        exact hpoint χ
      _ = (q.totient : ℝ) * (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
          ∑ χ : DirichletCharacter ℂ q,
            ‖centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter‖ := by
        rw [Finset.sum_add_distrib]
        have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
          rw [← Nat.card_eq_fintype_card]
          exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
        simp [hcard, Finset.sum_const, nsmul_eq_mul]
  have hphi : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq0)
  have hmul := mul_le_mul_of_nonneg_left hsum
    (inv_nonneg.mpr hphi.le)
  calc
    (q.totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          ‖centeredTwistedChebyshevSum x q χ‖ ≤
      (q.totient : ℝ)⁻¹ *
        ((q.totient : ℝ) * (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
          ∑ χ : DirichletCharacter ℂ q,
            ‖centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter‖) := hmul
    _ = (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
        (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            ‖centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter‖ := by
      field_simp [hphi.ne']
theorem abs_chebyshevProgressionSum_sub_global_le_log_sq_add_primitive_average
    {x q a : ℕ} (hx : 2 ≤ x) (hq : 1 ≤ q)
    (ha : Nat.Coprime a q) :
    |chebyshevProgressionSum x q a -
        Chebyshev.psi (x : ℝ) / (q.totient : ℝ)| ≤
      (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
        (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            ‖centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter‖ := by
  have hq0 : q ≠ 0 := by omega
  letI : NeZero q := ⟨hq0⟩
  exact (abs_chebyshevProgressionSum_sub_global_le_centered_average ha).trans
    (inv_totient_mul_sum_norm_centered_le_log_sq_add_primitive hx hq)
end BoundedGaps.Maynard
end ImportedBV7
section ImportedBV8
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
abbrev primitiveCharacters (d : ℕ) :=
  {ψ : DirichletCharacter ℂ d // ψ.IsPrimitive}
abbrev charactersOfConductor (q d : ℕ) :=
  {χ : DirichletCharacter ℂ q // χ.conductor = d}
noncomputable instance primitiveCharactersFintype (d : ℕ) :
    Fintype (primitiveCharacters d) := Fintype.ofFinite _
noncomputable instance charactersOfConductorFintype (q d : ℕ) :
    Fintype (charactersOfConductor q d) := Fintype.ofFinite _
theorem card_primitiveCharacters_le_totient
    {q : ℕ} (hq : 0 < q) :
    Fintype.card (primitiveCharacters q) ≤ q.totient := by
  letI : NeZero q := ⟨hq.ne'⟩
  calc
    Fintype.card (primitiveCharacters q) ≤
        Fintype.card (DirichletCharacter ℂ q) :=
      Fintype.card_subtype_le _
    _ = Nat.card (DirichletCharacter ℂ q) :=
      Nat.card_eq_fintype_card.symm
    _ = q.totient :=
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
noncomputable def primitiveCharactersEquivConductorFiber
    {q d : ℕ} (hq : 0 < q) (hd : d ∣ q) :
    primitiveCharacters d ≃ charactersOfConductor q d := by
  letI : NeZero q := ⟨by omega⟩
  let f : primitiveCharacters d → charactersOfConductor q d := fun ψ ↦
    ⟨DirichletCharacter.changeLevel hd ψ.1, by
      rw [DirichletCharacter.conductor_changeLevel ψ.1 hd]
      exact (DirichletCharacter.isPrimitive_def ψ.1).mp ψ.2⟩
  have hf_injective : Function.Injective f := by
    intro ψ ψ' h
    apply Subtype.ext
    apply DirichletCharacter.changeLevel_injective hd
    exact congrArg Subtype.val h
  have hf_surjective : Function.Surjective f := by
    intro χ
    rcases χ with ⟨χ, hχ⟩
    subst d
    refine ⟨⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩, ?_⟩
    apply Subtype.ext
    exact χ.changeLevel_primitiveCharacter
  exact Equiv.ofBijective f ⟨hf_injective, hf_surjective⟩
theorem sum_characters_of_conductor_eq_sum_primitive
    {q d : ℕ} (hq : 0 < q) (hd : d ∣ q)
    {M : Type*} [AddCommMonoid M]
    (F : DirichletCharacter ℂ q → M) :
    (∑ χ : charactersOfConductor q d, F χ.1) =
      ∑ ψ : primitiveCharacters d,
        F (DirichletCharacter.changeLevel hd ψ.1) := by
  letI : NeZero q := ⟨by omega⟩
  apply Fintype.sum_equiv (primitiveCharactersEquivConductorFiber hq hd).symm
      (fun χ : charactersOfConductor q d ↦ F χ.1)
      (fun ψ : primitiveCharacters d ↦
        F (DirichletCharacter.changeLevel hd ψ.1))
  intro χ
  have hχ := (primitiveCharactersEquivConductorFiber hq hd).apply_symm_apply χ
  exact (congrArg (fun z : charactersOfConductor q d ↦ F z.1) hχ).symm
noncomputable def conductorDivisor {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) : q.divisors :=
  ⟨χ.conductor, Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, by omega⟩⟩
noncomputable def conductorFiberEquiv {q : ℕ} (hq : 0 < q)
    (d : q.divisors) :
    {χ : DirichletCharacter ℂ q // conductorDivisor hq χ = d} ≃
      charactersOfConductor q d.1 where
  toFun χ := ⟨χ.1, congrArg Subtype.val χ.2⟩
  invFun χ := ⟨χ.1, Subtype.ext χ.2⟩
  left_inv χ := by
    apply Subtype.ext
    rfl
  right_inv χ := by
    apply Subtype.ext
    rfl
theorem sum_characters_eq_sum_conductor_fibers
    {q : ℕ} (hq : 0 < q)
    {M : Type*} [AddCommMonoid M]
    (F : DirichletCharacter ℂ q → M) :
    (∑ χ : DirichletCharacter ℂ q, F χ) =
      ∑ d : q.divisors,
        ∑ χ : charactersOfConductor q d.1, F χ.1 := by
  let g := conductorDivisor hq
  have hfiber := Fintype.sum_fiberwise g F
  rw [← hfiber]
  apply Fintype.sum_congr
  intro d
  exact Fintype.sum_equiv (conductorFiberEquiv hq d)
    (fun χ : {χ : DirichletCharacter ℂ q // g χ = d} ↦ F χ.1)
    (fun χ : charactersOfConductor q d.1 ↦ F χ.1)
    (fun χ ↦ rfl)
theorem sum_characters_eq_sum_divisor_primitive
    {q : ℕ} (hq : 0 < q)
    {M : Type*} [AddCommMonoid M]
    (F : DirichletCharacter ℂ q → M) :
    (∑ χ : DirichletCharacter ℂ q, F χ) =
      ∑ d : q.divisors,
        ∑ ψ : primitiveCharacters d.1,
          F (DirichletCharacter.changeLevel
            (Nat.dvd_of_mem_divisors d.2) ψ.1) := by
  rw [sum_characters_eq_sum_conductor_fibers hq F]
  apply Fintype.sum_congr
  intro d
  exact sum_characters_of_conductor_eq_sum_primitive hq
    (Nat.dvd_of_mem_divisors d.2) F
theorem card_conductor_fiber_eq_card_primitive
    {q d : ℕ} (hq : 0 < q) (hd : d ∣ q) :
    Fintype.card (charactersOfConductor q d) =
      Fintype.card (primitiveCharacters d) := by
  exact Fintype.card_congr (primitiveCharactersEquivConductorFiber hq hd).symm
theorem card_characters_eq_sum_primitive_cards
    {q : ℕ} (hq : 0 < q) :
    Fintype.card (DirichletCharacter ℂ q) =
      ∑ d : q.divisors, Fintype.card (primitiveCharacters d.1) := by
  have h := sum_characters_eq_sum_divisor_primitive
    (M := ℕ) hq (fun _ ↦ 1)
  simpa using h
theorem totient_eq_sum_primitive_cards
    {q : ℕ} (hq : 0 < q) :
    q.totient =
      ∑ d : q.divisors, Fintype.card (primitiveCharacters d.1) := by
  letI : NeZero q := ⟨by omega⟩
  calc
    q.totient = Nat.card (DirichletCharacter ℂ q) :=
      (DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q).symm
    _ = Fintype.card (DirichletCharacter ℂ q) := Nat.card_eq_fintype_card
    _ = ∑ d : q.divisors, Fintype.card (primitiveCharacters d.1) :=
      card_characters_eq_sum_primitive_cards hq
end
end BoundedGaps.Maynard
end ImportedBV8
section ImportedBV9
namespace BoundedGaps.Maynard
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable section
noncomputable def primitiveCenteredEndpointMaximum
    (x d : ℕ) (ψ : primitiveCharacters d) : ℝ :=
  if hx : 2 ≤ x then
    (Finset.Icc 2 x).sup' (weightedEndpointRange_nonempty hx)
      (fun y ↦ ‖centeredTwistedChebyshevSum y d ψ.1‖)
  else 0
noncomputable def inducingPrimitiveCenteredEndpointMaximum
    (x q : ℕ) (χ : DirichletCharacter ℂ q) : ℝ :=
  primitiveCenteredEndpointMaximum x χ.conductor
    ⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩
theorem centeredProgressionEndpointMaximum_le_log_sq_add_primitive
    {x q a : ℕ} (hx : 2 ≤ x) (hq : 1 ≤ q)
    (ha : Nat.Coprime a q) :
    (Finset.Icc 2 x).sup' (weightedEndpointRange_nonempty hx) (fun y ↦
      |chebyshevProgressionSum y q a -
        Chebyshev.psi (y : ℝ) / (q.totient : ℝ)|) ≤
      (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
        (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            inducingPrimitiveCenteredEndpointMaximum x q χ := by
  have hq0 : q ≠ 0 := by omega
  letI : NeZero q := ⟨hq0⟩
  apply Finset.sup'_le (weightedEndpointRange_nonempty hx)
  intro y hy
  have hyBounds : 2 ≤ y ∧ y ≤ x := Finset.mem_Icc.mp hy
  have hqyPos : 0 < q * y := Nat.mul_pos (by omega) (by omega)
  have hqyOne : 1 ≤ q * y := Nat.one_le_iff_ne_zero.mpr hqyPos.ne'
  have hlogNonneg : 0 ≤ Real.log ((q * y : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast hqyOne
  have hlogLe :
      Real.log ((q * y : ℕ) : ℝ) ≤
        Real.log ((q * x : ℕ) : ℝ) := by
    apply Real.log_le_log
    · exact_mod_cast hqyPos
    · exact_mod_cast Nat.mul_le_mul_left q hyBounds.2
  have hlogSq :
      (Real.log ((q * y : ℕ) : ℝ)) ^ 2 ≤
        (Real.log ((q * x : ℕ) : ℝ)) ^ 2 :=
    (sq_le_sq₀ hlogNonneg (hlogNonneg.trans hlogLe)).2 hlogLe
  have hprimitive (χ : DirichletCharacter ℂ q) :
      ‖centeredTwistedChebyshevSum
          y χ.conductor χ.primitiveCharacter‖ ≤
        inducingPrimitiveCenteredEndpointMaximum x q χ := by
    unfold inducingPrimitiveCenteredEndpointMaximum
      primitiveCenteredEndpointMaximum
    rw [dif_pos hx]
    simpa only using (Finset.le_sup'
      (fun z ↦ ‖centeredTwistedChebyshevSum
        z χ.conductor χ.primitiveCharacter‖) hy)
  have hsum :
      (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            ‖centeredTwistedChebyshevSum
              y χ.conductor χ.primitiveCharacter‖ ≤
        (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            inducingPrimitiveCenteredEndpointMaximum x q χ := by
    apply mul_le_mul_of_nonneg_left
    · apply Finset.sum_le_sum
      intro χ hχ
      exact hprimitive χ
    · positivity
  exact
    (abs_chebyshevProgressionSum_sub_global_le_log_sq_add_primitive_average
      hyBounds.1 hq ha).trans (add_le_add hlogSq hsum)
theorem centeredProgressionResidueEndpointMaximum_le_log_sq_add_primitive
    {x q : ℕ} (hx : 2 ≤ x) (hq : 1 ≤ q) :
    (Finset.Icc 2 x).sup' (weightedEndpointRange_nonempty hx) (fun y ↦
      (coprimeResidues q).sup'
          (coprimeResidues_nonempty (by omega)) (fun a ↦
        |chebyshevProgressionSum y q a -
          Chebyshev.psi (y : ℝ) / (q.totient : ℝ)|)) ≤
      (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
        (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            inducingPrimitiveCenteredEndpointMaximum x q χ := by
  apply Finset.sup'_le (weightedEndpointRange_nonempty hx)
  intro y hy
  apply Finset.sup'_le (coprimeResidues_nonempty (by omega))
  intro a ha
  have haCoprime : Nat.Coprime a q := by
    unfold coprimeResidues at ha
    exact (Finset.mem_filter.mp ha).2
  exact (Finset.le_sup'
      (fun z ↦ |chebyshevProgressionSum z q a -
        Chebyshev.psi (z : ℝ) / (q.totient : ℝ)|) hy).trans
    (centeredProgressionEndpointMaximum_le_log_sq_add_primitive
      hx hq haCoprime)
theorem primitiveCenteredEndpointMaximum_one
    (x : ℕ) (ψ : primitiveCharacters 1) :
    primitiveCenteredEndpointMaximum x 1 ψ = 0 := by
  classical
  unfold primitiveCenteredEndpointMaximum
  split_ifs with hx
  · rw [Finset.sup'_eq_of_forall]
    intro y hy
    rw [show (ψ.1 : DirichletCharacter ℂ 1) = 1 by
      exact DirichletCharacter.level_one ψ.1]
    simp [centeredTwistedChebyshevSum_one]
  · rfl
theorem sum_primitiveCenteredEndpointMaximum_one (x : ℕ) :
    (∑ ψ : primitiveCharacters 1,
      primitiveCenteredEndpointMaximum x 1 ψ) = 0 := by
  apply Fintype.sum_eq_zero
  intro ψ
  exact primitiveCenteredEndpointMaximum_one x ψ
theorem primitiveCharacter_apply_eq_of_isPrimitive
    {d : ℕ} (ψ : primitiveCharacters d) (a : ℤ) :
    ψ.1.primitiveCharacter a = ψ.1 a := by
  by_cases hcop : IsCoprime a d
  · simpa using ψ.1.primitiveCharacter_apply_of_isCoprime hcop
  · have hcon : ψ.1.conductor = d :=
      (DirichletCharacter.isPrimitive_def ψ.1).mp ψ.2
    have hcop' : ¬IsCoprime a ψ.1.conductor := by
      simpa [hcon] using hcop
    have hzero1 : ψ.1.primitiveCharacter a = 0 :=
      (DirichletCharacter.apply_eq_zero_iff _ _).2 hcop'
    have hzero2 : ψ.1 a = 0 :=
      (DirichletCharacter.apply_eq_zero_iff _ _).2 hcop
    rw [hzero1, hzero2]
theorem centeredTwistedChebyshevSum_changeLevel_primitive
    {y q d : ℕ} (hq : 0 < q) (hd : d ∣ q)
    (ψ : primitiveCharacters d) :
    centeredTwistedChebyshevSum y
        (DirichletCharacter.changeLevel hd ψ.1).conductor
        (DirichletCharacter.changeLevel hd ψ.1).primitiveCharacter =
      centeredTwistedChebyshevSum y d ψ.1 := by
  letI : NeZero q := ⟨by omega⟩
  have hcon :
      (DirichletCharacter.changeLevel hd ψ.1).conductor = d := by
    rw [DirichletCharacter.conductor_changeLevel]
    exact (DirichletCharacter.isPrimitive_def ψ.1).mp ψ.2
  have hval (n : ℕ) :
      (DirichletCharacter.changeLevel hd ψ.1).primitiveCharacter n =
        ψ.1 n := by
    have h₁ := DirichletCharacter.primitiveCharacter_changeLevel_apply hd ψ.1
      (n : ℤ)
    have h₂ := primitiveCharacter_apply_eq_of_isPrimitive ψ (n : ℤ)
    simpa using h₁.trans h₂
  have hprincipal :
      ((DirichletCharacter.changeLevel hd ψ.1).primitiveCharacter = 1) ↔
        (ψ.1 = 1) := by
    rw [primitiveCharacter_eq_one_iff]
    exact DirichletCharacter.changeLevel_eq_one_iff hd
  unfold centeredTwistedChebyshevSum
  congr 1
  · unfold twistedChebyshevSum
    apply Finset.sum_congr rfl
    intro n hn
    rw [hval]
  · by_cases h :
        (DirichletCharacter.changeLevel hd ψ.1).primitiveCharacter = 1
    · rw [if_pos h, if_pos (hprincipal.mp h)]
    · rw [if_neg h, if_neg (fun hp ↦ h (hprincipal.mpr hp))]
theorem inducingPrimitiveCenteredEndpointMaximum_changeLevel
    {x q d : ℕ} (hq : 0 < q) (hd : d ∣ q)
    (ψ : primitiveCharacters d) :
    inducingPrimitiveCenteredEndpointMaximum x q
        (DirichletCharacter.changeLevel hd ψ.1) =
      primitiveCenteredEndpointMaximum x d ψ := by
  classical
  unfold inducingPrimitiveCenteredEndpointMaximum
    primitiveCenteredEndpointMaximum
  split_ifs with hx
  · apply Finset.sup'_congr (weightedEndpointRange_nonempty hx) rfl
    intro y hy
    rw [centeredTwistedChebyshevSum_changeLevel_primitive hq hd ψ]
  · rfl
theorem sum_inducingPrimitiveCenteredEndpointMaximum_eq_divisors
    {x q : ℕ} (hq : 0 < q) :
    (∑ χ : DirichletCharacter ℂ q,
      inducingPrimitiveCenteredEndpointMaximum x q χ) =
      ∑ d : q.divisors,
        ∑ ψ : primitiveCharacters d.1,
          primitiveCenteredEndpointMaximum x d.1 ψ := by
  rw [sum_characters_eq_sum_divisor_primitive hq]
  apply Fintype.sum_congr
  intro d
  apply Fintype.sum_congr
  intro ψ
  exact inducingPrimitiveCenteredEndpointMaximum_changeLevel hq
    (Nat.dvd_of_mem_divisors d.2) ψ
theorem sum_inducingPrimitiveCenteredEndpointMaximum_eq_divisors_ne_one
    {x q : ℕ} (hq : 0 < q) :
    (∑ χ : DirichletCharacter ℂ q,
      inducingPrimitiveCenteredEndpointMaximum x q χ) =
      ∑ d ∈ q.divisors with d ≠ 1,
        ∑ ψ : primitiveCharacters d,
          primitiveCenteredEndpointMaximum x d ψ := by
  rw [sum_inducingPrimitiveCenteredEndpointMaximum_eq_divisors hq]
  let G : ℕ → ℝ := fun d ↦
    ∑ ψ : primitiveCharacters d,
      primitiveCenteredEndpointMaximum x d ψ
  have hzero : ∀ d ∈ q.divisors, d = 1 → G d = 0 := by
    intro d hd h1
    subst d
    apply Fintype.sum_eq_zero
    intro ψ
    exact primitiveCenteredEndpointMaximum_one x ψ
  change (∑ d : q.divisors, G d.1) =
    ∑ d ∈ q.divisors with d ≠ 1, G d
  rw [← Finset.sum_subtype q.divisors (fun _ ↦ Iff.rfl) G]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases h : d ≠ 1
  · simp [h]
  · have h1 : d = 1 := by
      exact Classical.byContradiction (fun hn ↦ h hn)
    simp [h, hzero d hd h1]
end
end BoundedGaps.Maynard
end ImportedBV9
section ImportedBV10
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
def positiveFactorPairs (Q : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ioc 0 Q ×ˢ Finset.Ioc 0 Q).filter
    (fun p ↦ p.1 * p.2 ≤ Q)
theorem sum_positiveFactorPairs_filter_fst_eq_sum_multipliers
    {Q : ℕ} {M : Type*} [AddCommMonoid M]
    (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ → M) :
    (∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦ P p.1),
      f p.1 p.2) =
      ∑ d ∈ Finset.Ioc 0 Q with P d,
        ∑ k ∈ Finset.Ioc 0 (Q / d), f d k := by
  let S : Finset (ℕ × ℕ) :=
    (positiveFactorPairs Q).filter (fun p ↦ P p.1)
  let T : Finset ((d : ℕ) × ℕ) :=
    Finset.sigma ((Finset.Ioc 0 Q).filter P)
      (fun d ↦ Finset.Ioc 0 (Q / d))
  have hbij :
      (∑ p ∈ S, f p.1 p.2) =
        ∑ z ∈ T, f z.1 z.2 := by
    apply Finset.sum_bij (fun p _hp ↦ ⟨p.1, p.2⟩)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpairs, hP⟩
      rcases Finset.mem_filter.mp hpairs with ⟨hprodmem, hprod⟩
      rcases Finset.mem_product.mp hprodmem with ⟨hdmem, hkmem⟩
      have hdpos : 0 < p.1 := (Finset.mem_Ioc.mp hdmem).1
      have hkdiv : p.2 ≤ Q / p.1 := by
        apply (Nat.le_div_iff_mul_le hdpos).2
        simpa [Nat.mul_comm] using hprod
      exact Finset.mem_sigma.mpr ⟨
        Finset.mem_filter.mpr ⟨hdmem, hP⟩,
        Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hkmem).1, hkdiv⟩⟩
    · intro p _hp p' _hp' heq
      apply Prod.ext
      · exact congrArg Sigma.fst heq
      · exact congrArg Sigma.snd heq
    · intro z hz
      rcases z with ⟨d, k⟩
      rcases Finset.mem_sigma.mp hz with ⟨hdmemP, hkmem⟩
      rcases Finset.mem_filter.mp hdmemP with ⟨hdmem, hP⟩
      have hdpos : 0 < d := (Finset.mem_Ioc.mp hdmem).1
      have hkBounds := Finset.mem_Ioc.mp hkmem
      have hprod : d * k ≤ Q := by
        have h := (Nat.le_div_iff_mul_le hdpos).1 hkBounds.2
        simpa [Nat.mul_comm] using h
      have hkQ : k ≤ Q :=
        hkBounds.2.trans (Nat.div_le_self Q d)
      have hpairs : (d, k) ∈ positiveFactorPairs Q := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_product.mpr ⟨hdmem,
          Finset.mem_Ioc.mpr ⟨hkBounds.1, hkQ⟩⟩, hprod⟩
      exact ⟨(d, k), Finset.mem_filter.mpr ⟨hpairs, hP⟩, rfl⟩
    · intro p _hp
      rfl
  have hsum := Finset.sum_sigma'
    ((Finset.Ioc 0 Q).filter P)
    (fun d ↦ Finset.Ioc 0 (Q / d)) (fun d k ↦ f d k)
  simpa [S, T] using hbij.trans hsum.symm
theorem sum_divisorsAntidiagonal_up_to_eq_sum_positiveFactorPairs
    {Q : ℕ} {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) :
    (∑ q ∈ Finset.Ioc 0 Q,
      ∑ p ∈ q.divisorsAntidiagonal, f p.1 p.2) =
      ∑ p ∈ positiveFactorPairs Q, f p.1 p.2 := by
  let T : Finset ℕ := Finset.Ioc 0 Q
  let g : ℕ × ℕ → ℕ := fun p ↦ p.1 * p.2
  have hmaps : ∀ p ∈ positiveFactorPairs Q, g p ∈ T := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp, hprod⟩
    rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
    rw [Finset.mem_Ioc] at hp₁ hp₂
    exact Finset.mem_Ioc.mpr ⟨Nat.mul_pos hp₁.1 hp₂.1, hprod⟩
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := positiveFactorPairs Q) (t := T) hmaps
    (fun p ↦ f p.1 p.2)
  rw [← hfiber]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le (N := Q)]
  · apply Finset.sum_congr
    · ext p
      simp only [positiveFactorPairs, g, Finset.mem_filter]
      constructor
      · rintro ⟨hp, hprod⟩
        exact ⟨⟨hp, hprod.le.trans (Finset.mem_Ioc.mp hq).2⟩, hprod⟩
      · rintro ⟨⟨hp, _⟩, hprod⟩
        exact ⟨hp, hprod⟩
    · intro p _
      rfl
  · exact (Finset.mem_Ioc.mp hq).1.ne'
  · exact (Finset.mem_Ioc.mp hq).2
theorem sum_divisors_up_to_eq_sum_positiveFactorPairs
    {Q : ℕ} {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) :
    (∑ q ∈ Finset.Ioc 0 Q,
      ∑ d ∈ q.divisors, f q d) =
      ∑ p ∈ positiveFactorPairs Q,
        f (p.1 * p.2) p.1 := by
  calc
    (∑ q ∈ Finset.Ioc 0 Q, ∑ d ∈ q.divisors, f q d) =
        ∑ q ∈ Finset.Ioc 0 Q,
          ∑ p ∈ q.divisorsAntidiagonal,
            f (p.1 * p.2) p.1 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [← Nat.sum_divisorsAntidiagonal
        (f := fun d _k ↦ f q d)]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Nat.mem_divisorsAntidiagonal] at hp
      rw [hp.1]
    _ = _ :=
      sum_divisorsAntidiagonal_up_to_eq_sum_positiveFactorPairs
        (fun d k ↦ f (d * k) d)
theorem sum_primitive_conductors_up_to_eq_sum_positiveFactorPairs
    {Q : ℕ} {M : Type*} [AddCommMonoid M]
    (F : ∀ {q d : ℕ}, d ∣ q → primitiveCharacters d → M) :
    (∑ q ∈ Finset.Ioc 0 Q,
      ∑ d : q.divisors,
        ∑ ψ : primitiveCharacters d.1,
          F (Nat.dvd_of_mem_divisors d.2) ψ) =
      ∑ p ∈ positiveFactorPairs Q,
        ∑ ψ : primitiveCharacters p.1,
          F (Nat.dvd_mul_right p.1 p.2) ψ := by
  let f : ℕ → ℕ → M := fun q d ↦
    if h : d ∣ q then
      ∑ ψ : primitiveCharacters d, F h ψ
    else 0
  have hdiv :
      (∑ q ∈ Finset.Ioc 0 Q,
        ∑ d : q.divisors,
          ∑ ψ : primitiveCharacters d.1,
            F (Nat.dvd_of_mem_divisors d.2) ψ) =
        ∑ q ∈ Finset.Ioc 0 Q,
          ∑ d ∈ q.divisors, f q d := by
    apply Finset.sum_congr rfl
    intro q hq
    calc
      (∑ d : q.divisors,
          ∑ ψ : primitiveCharacters d.1,
            F (Nat.dvd_of_mem_divisors d.2) ψ) =
          ∑ d : q.divisors, f q d.1 := by
        apply Fintype.sum_congr
        intro d
        simp only [f, dif_pos (Nat.dvd_of_mem_divisors d.2)]
      _ = ∑ d ∈ q.divisors, f q d := by
        exact (Finset.sum_subtype q.divisors
          (fun _ ↦ Iff.rfl) (f q)).symm
  rw [hdiv, sum_divisors_up_to_eq_sum_positiveFactorPairs]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [f, dif_pos (Nat.dvd_mul_right p.1 p.2)]
theorem sum_primitive_conductors_up_to_filter_eq_sum_positiveFactorPairs
    {Q : ℕ} {M : Type*} [AddCommMonoid M]
    (P : ℕ → Prop) [DecidablePred P]
    (F : ∀ {q d : ℕ}, d ∣ q → primitiveCharacters d → M) :
    (∑ q ∈ Finset.Ioc 0 Q with P q,
      ∑ d : q.divisors,
        ∑ ψ : primitiveCharacters d.1,
          F (Nat.dvd_of_mem_divisors d.2) ψ) =
      ∑ p ∈ (positiveFactorPairs Q).filter
          (fun p ↦ P (p.1 * p.2)),
        ∑ ψ : primitiveCharacters p.1,
          F (Nat.dvd_mul_right p.1 p.2) ψ := by
  let G : ∀ {q d : ℕ}, d ∣ q → primitiveCharacters d → M :=
    fun {q _d} hd ψ ↦ if P q then F hd ψ else 0
  rw [Finset.sum_filter, Finset.sum_filter]
  calc
    (∑ q ∈ Finset.Ioc 0 Q,
        if P q then
          ∑ d : q.divisors,
            ∑ ψ : primitiveCharacters d.1,
              F (Nat.dvd_of_mem_divisors d.2) ψ
        else 0) =
        ∑ q ∈ Finset.Ioc 0 Q,
          ∑ d : q.divisors,
            ∑ ψ : primitiveCharacters d.1,
              G (Nat.dvd_of_mem_divisors d.2) ψ := by
      apply Finset.sum_congr rfl
      intro q hq
      by_cases hP : P q <;> simp [G, hP]
    _ = ∑ p ∈ positiveFactorPairs Q,
          ∑ ψ : primitiveCharacters p.1,
            G (Nat.dvd_mul_right p.1 p.2) ψ :=
      sum_primitive_conductors_up_to_eq_sum_positiveFactorPairs G
    _ = ∑ p ∈ positiveFactorPairs Q,
          if P (p.1 * p.2) then
            ∑ ψ : primitiveCharacters p.1,
              F (Nat.dvd_mul_right p.1 p.2) ψ
          else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      by_cases hP : P (p.1 * p.2) <;> simp [G, hP]
end
end BoundedGaps.Maynard
end ImportedBV10
section ImportedBV11
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
def roughModulusAbove (Q1 : ℝ) (q : ℕ) : Prop :=
  1 < q ∧ Q1 < (q.minFac : ℝ)
noncomputable local instance roughModulusAboveDecidable (Q1 : ℝ) :
    DecidablePred (roughModulusAbove Q1) :=
  Classical.decPred _
theorem roughModulusAbove_iff_minFac
    {Q1 : ℝ} {q : ℕ} (hQ1 : 1 ≤ Q1) (hq : 0 < q) :
    roughModulusAbove Q1 q ↔ Q1 < (q.minFac : ℝ) := by
  unfold roughModulusAbove
  constructor
  · exact And.right
  · intro hmin
    by_cases hq1 : q = 1
    · subst q
      simp [Nat.minFac_one] at hmin
      linarith
    · exact ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hq.ne', hq1⟩, hmin⟩
theorem sum_weightedInducingPrimitiveCenteredEndpointMaximum_eq_factorPairs
    (x Q : ℕ) (Q1 : ℝ) :
    (∑ q ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 q,
      (q.totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          inducingPrimitiveCenteredEndpointMaximum x q χ) =
      ∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦
          roughModulusAbove Q1 (p.1 * p.2) ∧ p.1 ≠ 1),
        ((p.1 * p.2).totient : ℝ)⁻¹ *
          ∑ ψ : primitiveCharacters p.1,
            primitiveCenteredEndpointMaximum x p.1 ψ := by
  classical
  let F : ∀ {q d : ℕ}, d ∣ q → primitiveCharacters d → ℝ :=
    fun {q d} _ ψ ↦
      (q.totient : ℝ)⁻¹ * primitiveCenteredEndpointMaximum x d ψ
  have hleft :
      (∑ q ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 q,
        (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            inducingPrimitiveCenteredEndpointMaximum x q χ) =
        ∑ q ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 q,
          ∑ d : q.divisors,
            ∑ ψ : primitiveCharacters d.1,
              F (Nat.dvd_of_mem_divisors d.2) ψ := by
    apply Finset.sum_congr rfl
    intro q hqmem
    have hqpos : 0 < q :=
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp hqmem).1).1
    rw [sum_inducingPrimitiveCenteredEndpointMaximum_eq_divisors hqpos]
    rw [Finset.mul_sum]
    apply Fintype.sum_congr
    intro d
    rw [Finset.mul_sum]
  have hreindex :
      (∑ q ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 q,
        ∑ d : q.divisors,
          ∑ ψ : primitiveCharacters d.1,
            F (Nat.dvd_of_mem_divisors d.2) ψ) =
        ∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦
            roughModulusAbove Q1 (p.1 * p.2)),
          ∑ ψ : primitiveCharacters p.1,
            F (Nat.dvd_mul_right p.1 p.2) ψ :=
    sum_primitive_conductors_up_to_filter_eq_sum_positiveFactorPairs
      (Q := Q) (roughModulusAbove Q1) F
  let G : ℕ × ℕ → ℝ := fun p ↦
    ((p.1 * p.2).totient : ℝ)⁻¹ *
      ∑ ψ : primitiveCharacters p.1,
        primitiveCenteredEndpointMaximum x p.1 ψ
  have hright :
      (∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦
          roughModulusAbove Q1 (p.1 * p.2)),
        ∑ ψ : primitiveCharacters p.1,
          F (Nat.dvd_mul_right p.1 p.2) ψ) =
        ∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦
          roughModulusAbove Q1 (p.1 * p.2)), G p := by
    apply Finset.sum_congr rfl
    intro p hp
    change (∑ ψ : primitiveCharacters p.1,
      ((p.1 * p.2).totient : ℝ)⁻¹ *
        primitiveCenteredEndpointMaximum x p.1 ψ) = G p
    unfold G
    rw [Finset.mul_sum]
  have hzero : ∀ p ∈ (positiveFactorPairs Q).filter (fun p ↦
      roughModulusAbove Q1 (p.1 * p.2)), p.1 = 1 → G p = 0 := by
    intro p hp hp1
    rcases p with ⟨d, k⟩
    simp only at hp1 ⊢
    subst d
    apply mul_eq_zero_of_right
    apply Fintype.sum_eq_zero
    intro ψ
    exact primitiveCenteredEndpointMaximum_one x ψ
  have hfilter :
      (∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦
          roughModulusAbove Q1 (p.1 * p.2) ∧ p.1 ≠ 1), G p) =
        ∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦
          roughModulusAbove Q1 (p.1 * p.2)), G p := by
    apply Finset.sum_subset
    · intro p hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
        (Finset.mem_filter.mp hp).2.1⟩
    · intro p hp hnot
      have hp1 : p.1 = 1 := by
        by_contra hpne
        exact hnot (Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hp).1,
            ⟨(Finset.mem_filter.mp hp).2, hpne⟩⟩)
      exact hzero p hp hp1
  exact hleft.trans (hreindex.trans (hright.trans hfilter.symm))
end
end BoundedGaps.Maynard
end ImportedBV11
section ImportedBV12
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
noncomputable def centeredProgressionDiscrepancy
    (x q a : ℕ) : ℝ :=
  |chebyshevProgressionSum x q a -
    Chebyshev.psi (x : ℝ) / (q.totient : ℝ)|
noncomputable def maxCenteredProgressionDiscrepancy
    (x q : ℕ) : ℝ :=
  if hq : 0 < q then
    (coprimeResidues q).sup' (coprimeResidues_nonempty hq)
      (centeredProgressionDiscrepancy x q)
  else 0
noncomputable def maxCenteredProgressionDiscrepancyUpTo
    (x q : ℕ) : ℝ :=
  if hx : 2 ≤ x then
    (Finset.Icc 2 x).sup' (weightedEndpointRange_nonempty hx)
      (fun y ↦ maxCenteredProgressionDiscrepancy y q)
  else 0
theorem maxCenteredProgressionDiscrepancyUpTo_eq_sup_endpoint_residues
    {x q : ℕ} (hx : 2 ≤ x) (hq : 0 < q) :
    maxCenteredProgressionDiscrepancyUpTo x q =
      (Finset.Icc 2 x).sup' (weightedEndpointRange_nonempty hx) (fun y ↦
        (coprimeResidues q).sup' (coprimeResidues_nonempty hq) (fun a ↦
          |chebyshevProgressionSum y q a -
            Chebyshev.psi (y : ℝ) / (q.totient : ℝ)|)) := by
  rw [maxCenteredProgressionDiscrepancyUpTo, dif_pos hx]
  first | rfl | simp_rw [maxCenteredProgressionDiscrepancy, dif_pos hq, centeredProgressionDiscrepancy]
theorem maxCenteredProgressionDiscrepancyUpTo_le_log_sq_add_primitive
    {x q : ℕ} (hx : 2 ≤ x) (hq : 1 ≤ q) :
    maxCenteredProgressionDiscrepancyUpTo x q ≤
      Real.log ((q * x : ℕ) : ℝ) ^ 2 +
        (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            inducingPrimitiveCenteredEndpointMaximum x q χ := by
  rw [maxCenteredProgressionDiscrepancyUpTo_eq_sup_endpoint_residues
    hx (by omega)]
  exact
    centeredProgressionResidueEndpointMaximum_le_log_sq_add_primitive hx hq
noncomputable local instance
    roughModulusAboveDecidableForCenteredProgressionCorrection
    (Q1 : ℝ) : DecidablePred (roughModulusAbove Q1) :=
  Classical.decPred _
private theorem bv12_sum_rough_log_sq_le
    (x Q : ℕ) (Q1 : ℝ) (hx : 2 ≤ x) :
    (∑ q ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 q,
      Real.log ((q * x : ℕ) : ℝ) ^ 2) ≤
      (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 := by
  let S := (Finset.Ioc 0 Q).filter (roughModulusAbove Q1)
  have hpoint : ∀ q ∈ S,
      Real.log ((q * x : ℕ) : ℝ) ^ 2 ≤
        Real.log ((Q * x : ℕ) : ℝ) ^ 2 := by
    intro q hqS
    have hqBounds := Finset.mem_Ioc.mp (Finset.mem_filter.mp hqS).1
    have hqxPos : 0 < q * x := Nat.mul_pos hqBounds.1 (by omega)
    have hlogNonneg : 0 ≤ Real.log ((q * x : ℕ) : ℝ) := by
      apply Real.log_nonneg
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hqxPos.ne')
    have hlogLe :
        Real.log ((q * x : ℕ) : ℝ) ≤
          Real.log ((Q * x : ℕ) : ℝ) := by
      apply Real.log_le_log
      · exact_mod_cast hqxPos
      · exact_mod_cast Nat.mul_le_mul_right x hqBounds.2
    exact (sq_le_sq₀ hlogNonneg (hlogNonneg.trans hlogLe)).2 hlogLe
  have hcard : S.card ≤ Q := by
    calc
      S.card ≤ (Finset.Ioc 0 Q).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = Q := by simp
  change (∑ q ∈ S, Real.log ((q * x : ℕ) : ℝ) ^ 2) ≤ _
  calc
    (∑ q ∈ S, Real.log ((q * x : ℕ) : ℝ) ^ 2) ≤
        ∑ _q ∈ S, Real.log ((Q * x : ℕ) : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      exact hpoint q hq
    _ = (S.card : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 := by
      simp [nsmul_eq_mul]
    _ ≤ (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast hcard
      · positivity
theorem sum_maxCenteredProgressionDiscrepancyUpTo_le_log_sq_add_inducing
    (x Q : ℕ) (Q1 : ℝ) (hx : 2 ≤ x) :
    (∑ q ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 q,
      maxCenteredProgressionDiscrepancyUpTo x q) ≤
      (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 +
        ∑ q ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 q,
          (q.totient : ℝ)⁻¹ *
            ∑ χ : DirichletCharacter ℂ q,
              inducingPrimitiveCenteredEndpointMaximum x q χ := by
  calc
    (∑ q ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 q,
        maxCenteredProgressionDiscrepancyUpTo x q) ≤
      ∑ q ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 q,
        (Real.log ((q * x : ℕ) : ℝ) ^ 2 +
          (q.totient : ℝ)⁻¹ *
            ∑ χ : DirichletCharacter ℂ q,
              inducingPrimitiveCenteredEndpointMaximum x q χ) := by
      apply Finset.sum_le_sum
      intro q hq
      exact maxCenteredProgressionDiscrepancyUpTo_le_log_sq_add_primitive
        hx (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
    _ = (∑ q ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 q,
          Real.log ((q * x : ℕ) : ℝ) ^ 2) +
        ∑ q ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 q,
          (q.totient : ℝ)⁻¹ *
            ∑ χ : DirichletCharacter ℂ q,
              inducingPrimitiveCenteredEndpointMaximum x q χ := by
      rw [Finset.sum_add_distrib]
    _ ≤ (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 +
        ∑ q ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 q,
          (q.totient : ℝ)⁻¹ *
            ∑ χ : DirichletCharacter ℂ q,
              inducingPrimitiveCenteredEndpointMaximum x q χ := by
      exact add_le_add (bv12_sum_rough_log_sq_le x Q Q1 hx) le_rfl
end
end BoundedGaps.Maynard
end ImportedBV12
section ImportedBV13
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
noncomputable def smallConductorCenteredMass
    (x Q R : ℕ) : ℝ :=
  ∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦
      p.1 ≠ 1 ∧ p.1 ≤ R),
    ((p.1 * p.2).totient : ℝ)⁻¹ *
      ∑ ψ : primitiveCharacters p.1,
        primitiveCenteredEndpointMaximum x p.1 ψ
noncomputable def largeConductorCenteredMass
    (x Q R : ℕ) : ℝ :=
  ∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦
      p.1 ≠ 1 ∧ R < p.1),
    ((p.1 * p.2).totient : ℝ)⁻¹ *
      ∑ ψ : primitiveCharacters p.1,
        primitiveCenteredEndpointMaximum x p.1 ψ
theorem sum_weightedInducingPrimitiveCenteredEndpointMaximum_eq_allFactorPairs
    (x Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q,
      (q.totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          inducingPrimitiveCenteredEndpointMaximum x q χ) =
      ∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦ p.1 ≠ 1),
        ((p.1 * p.2).totient : ℝ)⁻¹ *
          ∑ ψ : primitiveCharacters p.1,
            primitiveCenteredEndpointMaximum x p.1 ψ := by
  classical
  have hindex : Finset.Icc 1 Q = Finset.Ioc 0 Q := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  let F : ∀ {q d : ℕ}, d ∣ q → primitiveCharacters d → ℝ :=
    fun {q d} _ ψ ↦
      (q.totient : ℝ)⁻¹ * primitiveCenteredEndpointMaximum x d ψ
  let G : ℕ × ℕ → ℝ := fun p ↦
    ((p.1 * p.2).totient : ℝ)⁻¹ *
      ∑ ψ : primitiveCharacters p.1,
        primitiveCenteredEndpointMaximum x p.1 ψ
  have hleft :
      (∑ q ∈ Finset.Icc 1 Q,
        (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            inducingPrimitiveCenteredEndpointMaximum x q χ) =
        ∑ q ∈ Finset.Ioc 0 Q,
          ∑ d : q.divisors,
            ∑ ψ : primitiveCharacters d.1,
              F (Nat.dvd_of_mem_divisors d.2) ψ := by
    rw [hindex]
    apply Finset.sum_congr rfl
    intro q hq
    have hqpos : 0 < q := (Finset.mem_Ioc.mp hq).1
    rw [sum_inducingPrimitiveCenteredEndpointMaximum_eq_divisors hqpos]
    rw [Finset.mul_sum]
    apply Fintype.sum_congr
    intro d
    rw [Finset.mul_sum]
  have hreindex :
      (∑ q ∈ Finset.Ioc 0 Q,
        ∑ d : q.divisors,
          ∑ ψ : primitiveCharacters d.1,
            F (Nat.dvd_of_mem_divisors d.2) ψ) =
        ∑ p ∈ positiveFactorPairs Q,
          ∑ ψ : primitiveCharacters p.1,
            F (Nat.dvd_mul_right p.1 p.2) ψ :=
    sum_primitive_conductors_up_to_eq_sum_positiveFactorPairs F
  have hright :
      (∑ p ∈ positiveFactorPairs Q,
        ∑ ψ : primitiveCharacters p.1,
          F (Nat.dvd_mul_right p.1 p.2) ψ) =
        ∑ p ∈ positiveFactorPairs Q, G p := by
    apply Finset.sum_congr rfl
    intro p hp
    change (∑ ψ : primitiveCharacters p.1,
      ((p.1 * p.2).totient : ℝ)⁻¹ *
        primitiveCenteredEndpointMaximum x p.1 ψ) = G p
    unfold G
    rw [Finset.mul_sum]
  have hzero : ∀ p ∈ positiveFactorPairs Q, p.1 = 1 → G p = 0 := by
    intro p hp hp1
    rcases p with ⟨d, k⟩
    simp only at hp1 ⊢
    subst d
    apply mul_eq_zero_of_right
    exact sum_primitiveCenteredEndpointMaximum_one x
  have hfilter :
      (∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦ p.1 ≠ 1), G p) =
        ∑ p ∈ positiveFactorPairs Q, G p := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hnot
    have hp1 : p.1 = 1 := by
      by_contra hpne
      exact hnot (Finset.mem_filter.mpr ⟨hp, hpne⟩)
    exact hzero p hp hp1
  exact hleft.trans (hreindex.trans (hright.trans hfilter.symm))
theorem allModulusCenteredCharacterMass_eq_small_add_large
    (x Q R : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q,
      (q.totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          inducingPrimitiveCenteredEndpointMaximum x q χ) =
      smallConductorCenteredMass x Q R +
        largeConductorCenteredMass x Q R := by
  classical
  rw [sum_weightedInducingPrimitiveCenteredEndpointMaximum_eq_allFactorPairs]
  unfold smallConductorCenteredMass largeConductorCenteredMass
  simpa only [Finset.filter_filter, not_le] using
    (Finset.sum_filter_add_sum_filter_not
      ((positiveFactorPairs Q).filter (fun p ↦ p.1 ≠ 1))
      (fun p ↦ p.1 ≤ R)
      (fun p ↦ ((p.1 * p.2).totient : ℝ)⁻¹ *
        ∑ ψ : primitiveCharacters p.1,
          primitiveCenteredEndpointMaximum x p.1 ψ)).symm
private theorem bv13_sum_allModuli_log_sq_le
    (x Q : ℕ) (hx : 2 ≤ x) :
    (∑ q ∈ Finset.Icc 1 Q,
      Real.log ((q * x : ℕ) : ℝ) ^ 2) ≤
      (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 := by
  have hpoint : ∀ q ∈ Finset.Icc 1 Q,
      Real.log ((q * x : ℕ) : ℝ) ^ 2 ≤
        Real.log ((Q * x : ℕ) : ℝ) ^ 2 := by
    intro q hq
    have hqBounds := Finset.mem_Icc.mp hq
    have hqxPos : 0 < q * x := Nat.mul_pos (by omega) (by omega)
    have hlogNonneg : 0 ≤ Real.log ((q * x : ℕ) : ℝ) := by
      apply Real.log_nonneg
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hqxPos.ne')
    have hlogLe :
        Real.log ((q * x : ℕ) : ℝ) ≤
          Real.log ((Q * x : ℕ) : ℝ) := by
      apply Real.log_le_log
      · exact_mod_cast hqxPos
      · exact_mod_cast Nat.mul_le_mul_right x hqBounds.2
    exact (sq_le_sq₀ hlogNonneg (hlogNonneg.trans hlogLe)).2 hlogLe
  calc
    (∑ q ∈ Finset.Icc 1 Q,
        Real.log ((q * x : ℕ) : ℝ) ^ 2) ≤
        ∑ _q ∈ Finset.Icc 1 Q,
          Real.log ((Q * x : ℕ) : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      exact hpoint q hq
    _ = (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 := by
      simp [nsmul_eq_mul]
theorem
    sum_allModuli_maxCenteredProgressionDiscrepancyUpTo_le_log_sq_add_inducing
    (x Q : ℕ) (hx : 2 ≤ x) :
    (∑ q ∈ Finset.Icc 1 Q,
      maxCenteredProgressionDiscrepancyUpTo x q) ≤
      (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 +
        ∑ q ∈ Finset.Icc 1 Q,
          (q.totient : ℝ)⁻¹ *
            ∑ χ : DirichletCharacter ℂ q,
              inducingPrimitiveCenteredEndpointMaximum x q χ := by
  calc
    (∑ q ∈ Finset.Icc 1 Q,
        maxCenteredProgressionDiscrepancyUpTo x q) ≤
        ∑ q ∈ Finset.Icc 1 Q,
          (Real.log ((q * x : ℕ) : ℝ) ^ 2 +
            (q.totient : ℝ)⁻¹ *
              ∑ χ : DirichletCharacter ℂ q,
                inducingPrimitiveCenteredEndpointMaximum x q χ) := by
      apply Finset.sum_le_sum
      intro q hq
      exact maxCenteredProgressionDiscrepancyUpTo_le_log_sq_add_primitive
        hx (Finset.mem_Icc.mp hq).1
    _ = (∑ q ∈ Finset.Icc 1 Q,
          Real.log ((q * x : ℕ) : ℝ) ^ 2) +
        ∑ q ∈ Finset.Icc 1 Q,
          (q.totient : ℝ)⁻¹ *
            ∑ χ : DirichletCharacter ℂ q,
              inducingPrimitiveCenteredEndpointMaximum x q χ := by
      rw [Finset.sum_add_distrib]
    _ ≤ (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 +
        ∑ q ∈ Finset.Icc 1 Q,
          (q.totient : ℝ)⁻¹ *
            ∑ χ : DirichletCharacter ℂ q,
              inducingPrimitiveCenteredEndpointMaximum x q χ := by
      exact add_le_add (bv13_sum_allModuli_log_sq_le x Q hx) le_rfl
theorem
    sum_maxCenteredProgressionDiscrepancyUpTo_le_log_sq_add_small_add_large
    (x Q R : ℕ) (hx : 2 ≤ x) :
    (∑ q ∈ Finset.Icc 1 Q,
      maxCenteredProgressionDiscrepancyUpTo x q) ≤
      (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 +
        smallConductorCenteredMass x Q R +
          largeConductorCenteredMass x Q R := by
  calc
    (∑ q ∈ Finset.Icc 1 Q,
        maxCenteredProgressionDiscrepancyUpTo x q) ≤
        (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 +
          ∑ q ∈ Finset.Icc 1 Q,
            (q.totient : ℝ)⁻¹ *
              ∑ χ : DirichletCharacter ℂ q,
                inducingPrimitiveCenteredEndpointMaximum x q χ :=
      sum_allModuli_maxCenteredProgressionDiscrepancyUpTo_le_log_sq_add_inducing
        x Q hx
    _ = (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 +
        smallConductorCenteredMass x Q R +
          largeConductorCenteredMass x Q R := by
      rw [allModulusCenteredCharacterMass_eq_small_add_large]
      ring
end
end BoundedGaps.Maynard
end ImportedBV13
section ImportedBV14
namespace BoundedGaps.Maynard
noncomputable section
noncomputable def vaughanCubeRoot (x : ℕ) : ℝ :=
  Real.rpow (x : ℝ) (1 / 3 : ℝ)
noncomputable def vaughanSixthRoot (x : ℕ) : ℝ :=
  Real.rpow (x : ℝ) (1 / 6 : ℝ)
theorem vaughanCubeRoot_nonneg (x : ℕ) :
    0 ≤ vaughanCubeRoot x := by
  exact Real.rpow_nonneg (Nat.cast_nonneg x) _
theorem vaughanSixthRoot_nonneg (x : ℕ) :
    0 ≤ vaughanSixthRoot x := by
  exact Real.rpow_nonneg (Nat.cast_nonneg x) _
theorem vaughanCubeRoot_pos {x : ℕ} (hx : 1 ≤ x) :
    0 < vaughanCubeRoot x := by
  apply Real.rpow_pos_of_pos
  exact_mod_cast (Nat.zero_lt_of_lt hx)
theorem vaughanSixthRoot_pos {x : ℕ} (hx : 1 ≤ x) :
    0 < vaughanSixthRoot x := by
  apply Real.rpow_pos_of_pos
  exact_mod_cast (Nat.zero_lt_of_lt hx)
theorem one_le_vaughanCubeRoot {x : ℕ} (hx : 1 ≤ x) :
    1 ≤ vaughanCubeRoot x := by
  unfold vaughanCubeRoot
  apply Real.one_le_rpow
  · exact_mod_cast hx
  · norm_num
theorem one_le_vaughanSixthRoot {x : ℕ} (hx : 1 ≤ x) :
    1 ≤ vaughanSixthRoot x := by
  unfold vaughanSixthRoot
  apply Real.one_le_rpow
  · exact_mod_cast hx
  · norm_num
theorem vaughanSixthRoot_sq (x : ℕ) :
    vaughanSixthRoot x ^ 2 = vaughanCubeRoot x := by
  unfold vaughanSixthRoot vaughanCubeRoot
  calc
    Real.rpow (x : ℝ) (1 / 6 : ℝ) ^ 2 =
        Real.rpow (Real.rpow (x : ℝ) (1 / 6 : ℝ)) (2 : ℝ) :=
      (Real.rpow_natCast _ 2).symm
    _ = Real.rpow (x : ℝ) ((1 / 6 : ℝ) * 2) :=
      (Real.rpow_mul (Nat.cast_nonneg x) (1 / 6 : ℝ) 2).symm
    _ = Real.rpow (x : ℝ) (1 / 3 : ℝ) := by norm_num
theorem vaughanSixthRoot_cube (x : ℕ) :
    vaughanSixthRoot x ^ 3 = Real.sqrt (x : ℝ) := by
  unfold vaughanSixthRoot
  rw [Real.sqrt_eq_rpow]
  calc
    Real.rpow (x : ℝ) (1 / 6 : ℝ) ^ 3 =
        Real.rpow (Real.rpow (x : ℝ) (1 / 6 : ℝ)) (3 : ℝ) :=
      (Real.rpow_natCast _ 3).symm
    _ = Real.rpow (x : ℝ) ((1 / 6 : ℝ) * 3) :=
      (Real.rpow_mul (Nat.cast_nonneg x) (1 / 6 : ℝ) 3).symm
    _ = Real.rpow (x : ℝ) (1 / 2 : ℝ) := by norm_num
theorem vaughanSixthRoot_pow_six (x : ℕ) :
    vaughanSixthRoot x ^ 6 = (x : ℝ) := by
  unfold vaughanSixthRoot
  calc
    Real.rpow (x : ℝ) (1 / 6 : ℝ) ^ 6 =
        Real.rpow (Real.rpow (x : ℝ) (1 / 6 : ℝ)) (6 : ℝ) :=
      (Real.rpow_natCast _ 6).symm
    _ = Real.rpow (x : ℝ) ((1 / 6 : ℝ) * 6) :=
      (Real.rpow_mul (Nat.cast_nonneg x) (1 / 6 : ℝ) 6).symm
    _ = (x : ℝ) := by norm_num [Real.rpow_one]
theorem vaughanSixthRoot_pow_four (x : ℕ) :
    vaughanSixthRoot x ^ 4 = vaughanCubeRoot x ^ 2 := by
  rw [show vaughanSixthRoot x ^ 4 = (vaughanSixthRoot x ^ 2) ^ 2 by ring,
    vaughanSixthRoot_sq]
theorem vaughanSixthRoot_pow_five (x : ℕ) :
    vaughanSixthRoot x ^ 5 =
      Real.sqrt (x : ℝ) * vaughanCubeRoot x := by
  rw [show vaughanSixthRoot x ^ 5 =
      vaughanSixthRoot x ^ 3 * vaughanSixthRoot x ^ 2 by ring,
    vaughanSixthRoot_cube, vaughanSixthRoot_sq]
theorem vaughanCubeRoot_cube (x : ℕ) :
    vaughanCubeRoot x ^ 3 = (x : ℝ) := by
  rw [← vaughanSixthRoot_sq]
  calc
    (vaughanSixthRoot x ^ 2) ^ 3 = vaughanSixthRoot x ^ 6 := by ring
    _ = (x : ℝ) := vaughanSixthRoot_pow_six x
theorem vaughanCubeRoot_le_sqrt {x : ℕ} (hx : 1 ≤ x) :
    vaughanCubeRoot x ≤ Real.sqrt (x : ℝ) := by
  rw [← vaughanSixthRoot_sq, ← vaughanSixthRoot_cube]
  nlinarith [one_le_vaughanSixthRoot hx,
    sq_nonneg (vaughanSixthRoot x),
    sq_nonneg (vaughanSixthRoot x - 1)]
theorem sqrt_natCast_le_vaughanCubeRoot_sq {x : ℕ} (hx : 1 ≤ x) :
    Real.sqrt (x : ℝ) ≤ vaughanCubeRoot x ^ 2 := by
  rw [← vaughanSixthRoot_cube, ← vaughanSixthRoot_pow_four]
  have hr := one_le_vaughanSixthRoot hx
  nlinarith [sq_nonneg (vaughanSixthRoot x),
    sq_nonneg (vaughanSixthRoot x - 1)]
theorem one_le_vaughanPrimitiveMeanHighCutoff
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq : vaughanCubeRoot x ≤ q)
    (hqsqrt : q ≤ Real.sqrt (x : ℝ)) :
    1 ≤ vaughanCubeRoot x ^ 2 / q := by
  have hcpos : 0 < vaughanCubeRoot x := vaughanCubeRoot_pos (by omega)
  have hqpos : 0 < q := hcpos.trans_le hq
  rw [le_div_iff₀ hqpos, one_mul]
  exact hqsqrt.trans (sqrt_natCast_le_vaughanCubeRoot_sq (by omega))
noncomputable def vaughanPrimitiveMeanEquationOneOnePolynomial
    (x : ℕ) (q : ℝ) : ℝ :=
  4 * (x : ℝ) + 2 * Real.sqrt (x : ℝ) * q ^ 2 +
    6 * vaughanCubeRoot x ^ 2 * (q * Real.sqrt q) +
    5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) * q
theorem vaughanPrimitiveMeanEquationOneOnePolynomial_nonneg
    (x : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ vaughanPrimitiveMeanEquationOneOnePolynomial x q := by
  have hc := vaughanCubeRoot_nonneg x
  unfold vaughanPrimitiveMeanEquationOneOnePolynomial
  positivity
theorem vaughanPrimitiveMeanEquationOneOnePolynomial_mono
    (x : ℕ) {q r : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r) :
    vaughanPrimitiveMeanEquationOneOnePolynomial x q ≤
      vaughanPrimitiveMeanEquationOneOnePolynomial x r := by
  have hr : 0 ≤ r := hq.trans hqr
  have hsqrt : Real.sqrt q ≤ Real.sqrt r := Real.sqrt_le_sqrt hqr
  have hsq : q ^ 2 ≤ r ^ 2 := by nlinarith
  have hthreeHalves : q * Real.sqrt q ≤ r * Real.sqrt r :=
    mul_le_mul hqr hsqrt (Real.sqrt_nonneg q) hr
  have hc := vaughanCubeRoot_nonneg x
  unfold vaughanPrimitiveMeanEquationOneOnePolynomial
  gcongr
noncomputable def vaughanPrimitiveMeanEquationOneOneLogPower
    (x : ℕ) : ℝ :=
  Real.log (x : ℝ) ^ 3 * Real.sqrt (Real.log (x : ℝ))
theorem vaughanPrimitiveMeanEquationOneOneLogPower_nonneg (x : ℕ) :
    0 ≤ vaughanPrimitiveMeanEquationOneOneLogPower x := by
  unfold vaughanPrimitiveMeanEquationOneOneLogPower
  positivity
theorem one_le_log_natCast {x : ℕ} (hx : 4 ≤ x) :
    1 ≤ Real.log (x : ℝ) := by
  have hlogTwo : (1 / 2 : ℝ) < Real.log 2 :=
    (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9
  calc
    (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
    _ = Real.log 4 := Real.log_four_eq.symm
    _ ≤ Real.log (x : ℝ) := by
      apply Real.log_le_log (by norm_num)
      exact_mod_cast hx
theorem one_le_vaughanPrimitiveMeanEquationOneOneLogPower
    {x : ℕ} (hx : 4 ≤ x) :
    1 ≤ vaughanPrimitiveMeanEquationOneOneLogPower x := by
  have hlog := one_le_log_natCast hx
  unfold vaughanPrimitiveMeanEquationOneOneLogPower
  have hsqrt : 1 ≤ Real.sqrt (Real.log (x : ℝ)) :=
    Real.one_le_sqrt.mpr hlog
  have hcube : 1 ≤ Real.log (x : ℝ) ^ 3 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlog 3
  simpa only [one_mul] using
    mul_le_mul hcube hsqrt (by norm_num : (0 : ℝ) ≤ 1) (by linarith)
end
end BoundedGaps.Maynard
end ImportedBV14
section ImportedBV15
namespace BoundedGaps.Maynard
open MeasureTheory
open scoped Interval
noncomputable section
noncomputable def vaughanPrimitiveMeanAbelSharpPolynomial
    (x : ℕ) (Q1 Q : ℝ) : ℝ :=
  4 * (x : ℝ) / Q1 +
    4 * Real.sqrt (x : ℝ) * Q -
    2 * Real.sqrt (x : ℝ) * Q1 +
    18 * vaughanCubeRoot x ^ 2 * Real.sqrt Q -
    12 * vaughanCubeRoot x ^ 2 * Real.sqrt Q1 +
    5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) *
      (1 + Real.log (Q / Q1))
noncomputable def vaughanPrimitiveMeanAbelEnvelope
    (x : ℕ) (Q1 Q : ℝ) : ℝ :=
  4 * (x : ℝ) / Q1 +
    4 * Real.sqrt (x : ℝ) * Q +
    18 * vaughanCubeRoot x ^ 2 * Real.sqrt Q +
    5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) *
      Real.log (Real.exp 1 * Q / Q1)
private theorem bv15_zero_not_mem_uIcc {Q1 Q : ℝ}
    (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q) :
    (0 : ℝ) ∉ [[Q1, Q]] := by
  rw [Set.uIcc_of_le hQ]
  intro hzero
  linarith [hzero.1]
private theorem bv15_vaughanPrimitiveMeanPolynomial_div_sq_eq
    (x : ℕ) {t : ℝ} (ht : 0 < t) :
    vaughanPrimitiveMeanEquationOneOnePolynomial x t / t ^ 2 =
      (4 * (x : ℝ)) * t ^ (-2 : ℝ) +
        2 * Real.sqrt (x : ℝ) +
        (6 * vaughanCubeRoot x ^ 2) * t ^ (-(1 / 2) : ℝ) +
        (5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x)) * t⁻¹ := by
  rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg ht.le,
    Real.rpow_two, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  unfold vaughanPrimitiveMeanEquationOneOnePolynomial
  have htne : t ≠ 0 := ne_of_gt ht
  have hsqrtne : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.2 ht)
  field_simp
  ring_nf
  rw [Real.sq_sqrt ht.le]
  ring
theorem vaughanPrimitiveMeanPolynomial_div_sq_intervalIntegrable
    (x : ℕ) {Q1 Q : ℝ} (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q) :
    IntervalIntegrable
      (fun t ↦ vaughanPrimitiveMeanEquationOneOnePolynomial x t / t ^ 2)
      volume Q1 Q := by
  have hn : ContinuousOn (fun t : ℝ => vaughanPrimitiveMeanEquationOneOnePolynomial x t) (Set.uIcc Q1 Q) := by
    unfold vaughanPrimitiveMeanEquationOneOnePolynomial
    fun_prop
  have hd : ContinuousOn (fun t : ℝ => t ^ 2) (Set.uIcc Q1 Q) := by fun_prop
  apply (hn.div hd ?_).intervalIntegrable
  · intro t ht
    rw [Set.uIcc_of_le hQ] at ht
    have htpos : 0 < t := zero_lt_one.trans_le (hQ1.trans ht.1)
    exact pow_ne_zero 2 htpos.ne'
theorem integral_vaughanPrimitiveMeanPolynomial_div_sq
    (x : ℕ) {Q1 Q : ℝ} (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q) :
    (∫ t in Set.Ioc Q1 Q,
      vaughanPrimitiveMeanEquationOneOnePolynomial x t / t ^ 2) =
      4 * (x : ℝ) * (Q1⁻¹ - Q⁻¹) +
      2 * Real.sqrt (x : ℝ) * (Q - Q1) +
      12 * vaughanCubeRoot x ^ 2 *
        (Real.sqrt Q - Real.sqrt Q1) +
      5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) *
        Real.log (Q / Q1) := by
  have hQ1pos : 0 < Q1 := zero_lt_one.trans_le hQ1
  have hQpos : 0 < Q := hQ1pos.trans_le hQ
  have hzero : (0 : ℝ) ∉ [[Q1, Q]] := bv15_zero_not_mem_uIcc hQ1 hQ
  have hnegTwo : IntervalIntegrable (fun t : ℝ ↦ t ^ (-2 : ℝ)) volume Q1 Q :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hzero)
  have hnegHalf :
      IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2) : ℝ)) volume Q1 Q :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hinv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume Q1 Q :=
    intervalIntegral.intervalIntegrable_inv
      (fun t ht ↦ ne_of_mem_of_not_mem ht hzero) continuousOn_id
  have hfirst := hnegTwo.const_mul (4 * (x : ℝ))
  have hsecond : IntervalIntegrable
      (fun _ : ℝ ↦ 2 * Real.sqrt (x : ℝ)) volume Q1 Q :=
    intervalIntegrable_const
  have hthird := hnegHalf.const_mul (6 * vaughanCubeRoot x ^ 2)
  have hfourth := hinv.const_mul
    (5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x))
  have hnegTwoIntegral :
      (∫ t : ℝ in Q1..Q, t ^ (-2 : ℝ)) = Q1⁻¹ - Q⁻¹ := by
    rw [integral_rpow (Or.inr ⟨by norm_num, hzero⟩)]
    norm_num [Real.rpow_neg_one]
    ring
  have hnegHalfIntegral :
      (∫ t : ℝ in Q1..Q, t ^ (-(1 / 2) : ℝ)) =
        2 * (Real.sqrt Q - Real.sqrt Q1) := by
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    ring
  rw [← intervalIntegral.integral_of_le hQ]
  calc
    (∫ t : ℝ in Q1..Q,
        vaughanPrimitiveMeanEquationOneOnePolynomial x t / t ^ 2) =
        ∫ t : ℝ in Q1..Q,
          (4 * (x : ℝ)) * t ^ (-2 : ℝ) +
            2 * Real.sqrt (x : ℝ) +
            (6 * vaughanCubeRoot x ^ 2) * t ^ (-(1 / 2) : ℝ) +
            (5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x)) * t⁻¹ := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hQ] at ht
      exact bv15_vaughanPrimitiveMeanPolynomial_div_sq_eq x
        (zero_lt_one.trans_le (hQ1.trans ht.1))
    _ = 4 * (x : ℝ) * (Q1⁻¹ - Q⁻¹) +
        2 * Real.sqrt (x : ℝ) * (Q - Q1) +
        12 * vaughanCubeRoot x ^ 2 *
          (Real.sqrt Q - Real.sqrt Q1) +
        5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) *
          Real.log (Q / Q1) := by
      rw [intervalIntegral.integral_add ((hfirst.add hsecond).add hthird) hfourth,
        intervalIntegral.integral_add (hfirst.add hsecond) hthird,
        intervalIntegral.integral_add hfirst hsecond]
      simp only [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, hnegTwoIntegral, hnegHalfIntegral,
        integral_inv_of_pos hQ1pos hQpos, smul_eq_mul]
      ring
theorem inv_mul_polynomial_add_integral_eq_abelSharp
    (x : ℕ) {Q1 Q : ℝ} (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q) :
    Q⁻¹ * vaughanPrimitiveMeanEquationOneOnePolynomial x Q +
        ∫ t in Set.Ioc Q1 Q,
          vaughanPrimitiveMeanEquationOneOnePolynomial x t / t ^ 2 =
      vaughanPrimitiveMeanAbelSharpPolynomial x Q1 Q := by
  have hQ1pos : 0 < Q1 := zero_lt_one.trans_le hQ1
  have hQpos : 0 < Q := hQ1pos.trans_le hQ
  rw [integral_vaughanPrimitiveMeanPolynomial_div_sq x hQ1 hQ]
  unfold vaughanPrimitiveMeanEquationOneOnePolynomial
    vaughanPrimitiveMeanAbelSharpPolynomial
  field_simp [hQ1pos.ne', hQpos.ne']
  ring
private theorem bv15_abelEnvelope_log_eq
    {Q1 Q : ℝ} (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q) :
    Real.log (Real.exp 1 * Q / Q1) = 1 + Real.log (Q / Q1) := by
  have hQ1pos : 0 < Q1 := zero_lt_one.trans_le hQ1
  have hQpos : 0 < Q := hQ1pos.trans_le hQ
  rw [Real.log_div (mul_ne_zero (Real.exp_ne_zero 1) hQpos.ne') hQ1pos.ne',
    Real.log_mul (Real.exp_ne_zero 1) hQpos.ne', Real.log_exp,
    Real.log_div hQpos.ne' hQ1pos.ne']
  ring
theorem vaughanPrimitiveMeanAbelSharpPolynomial_le_envelope
    (x : ℕ) {Q1 Q : ℝ} (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q) :
    vaughanPrimitiveMeanAbelSharpPolynomial x Q1 Q ≤
      vaughanPrimitiveMeanAbelEnvelope x Q1 Q := by
  have hQ10 : 0 ≤ Q1 := zero_le_one.trans hQ1
  have hlowerSqrt :
      0 ≤ 2 * Real.sqrt (x : ℝ) * Q1 := by positivity
  have hlowerCube :
      0 ≤ 12 * vaughanCubeRoot x ^ 2 * Real.sqrt Q1 := by positivity
  unfold vaughanPrimitiveMeanAbelSharpPolynomial
    vaughanPrimitiveMeanAbelEnvelope
  rw [bv15_abelEnvelope_log_eq hQ1 hQ]
  linarith
theorem inv_mul_polynomial_add_integral_le_abelEnvelope
    (x : ℕ) {Q1 Q : ℝ} (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q) :
    Q⁻¹ * vaughanPrimitiveMeanEquationOneOnePolynomial x Q +
        ∫ t in Set.Ioc Q1 Q,
          vaughanPrimitiveMeanEquationOneOnePolynomial x t / t ^ 2 ≤
      vaughanPrimitiveMeanAbelEnvelope x Q1 Q := by
  rw [inv_mul_polynomial_add_integral_eq_abelSharp x hQ1 hQ]
  exact vaughanPrimitiveMeanAbelSharpPolynomial_le_envelope x hQ1 hQ
theorem vaughanPrimitiveMeanAbelEnvelope_nonneg
    (x : ℕ) {Q1 Q : ℝ} (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q) :
    0 ≤ vaughanPrimitiveMeanAbelEnvelope x Q1 Q := by
  have hQ1pos : 0 < Q1 := zero_lt_one.trans_le hQ1
  have hQ0 : 0 ≤ Q := (zero_lt_one.trans_le hQ1).le.trans hQ
  have hratio : 1 ≤ Q / Q1 := by
    rw [le_div_iff₀ hQ1pos]
    simpa only [one_mul] using hQ
  have hlogRatio : 0 ≤ Real.log (Q / Q1) := Real.log_nonneg hratio
  have hcube : 0 ≤ vaughanCubeRoot x := vaughanCubeRoot_nonneg x
  unfold vaughanPrimitiveMeanAbelEnvelope
  rw [bv15_abelEnvelope_log_eq hQ1 hQ]
  positivity
end
end BoundedGaps.Maynard
end ImportedBV15
section ImportedBV16
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
theorem one_div_nat_sq_le_two_mul_telescoping
    {m : ℕ} (hm : 0 < m) :
    (1 : ℝ) / (m : ℝ) ^ 2 ≤
      2 * ((1 : ℝ) / m - 1 / (m + 1)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmOneR : (1 : ℝ) ≤ m := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hm.ne')
  have hm1R : (0 : ℝ) < m + 1 := by positivity
  field_simp [ne_of_gt hmR, ne_of_gt hm1R]
  ring_nf
  nlinarith
theorem sum_Ico_one_div_nat_sq_le
    {D Q : ℕ} (hD : 0 < D) (hDQ : D ≤ Q) :
    (∑ m ∈ Finset.Ico D Q, (1 : ℝ) / (m : ℝ) ^ 2) ≤
      2 / (D : ℝ) := by
  calc
    (∑ m ∈ Finset.Ico D Q, (1 : ℝ) / (m : ℝ) ^ 2) ≤
        ∑ m ∈ Finset.Ico D Q,
          2 * ((1 : ℝ) / m - 1 / (m + 1)) := by
      apply Finset.sum_le_sum
      intro m hm
      exact one_div_nat_sq_le_two_mul_telescoping
        (lt_of_lt_of_le hD (Finset.mem_Ico.mp hm).1)
    _ = 2 * ((1 : ℝ) / D - 1 / Q) := by
      rw [← Finset.mul_sum]
      have htel := Finset.sum_Ico_sub (fun m : ℕ => -((1 : ℝ) / m)) hDQ
      simpa only [neg_sub_neg, Nat.cast_add, Nat.cast_one] using
        congrArg (fun x : ℝ => 2 * x) htel
    _ ≤ 2 / (D : ℝ) := by
      have hQnonneg : (0 : ℝ) ≤ 1 / Q := by positivity
      have hle : 2 * ((1 : ℝ) / D - 1 / Q) ≤ 2 * (1 / D) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ hQnonneg) (by norm_num)
      calc
        2 * ((1 : ℝ) / D - 1 / Q) ≤ 2 * (1 / D) := hle
        _ = 2 / (D : ℝ) := by ring
theorem squarefree_le_totient_mul_card_divisors
    {n : ℕ} (hn : Squarefree n) :
    n ≤ n.totient * n.divisors.card := by
  have hn0 : n ≠ 0 := hn.ne_zero
  have htot : n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul,
      Nat.prod_primeFactors_of_squarefree hn,
      Nat.div_self (Nat.pos_of_ne_zero hn0), one_mul]
  have hcard : n.divisors.card = ∏ p ∈ n.primeFactors, 2 := by
    rw [Nat.card_divisors hn0]
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_eq_one_of_squarefree hn
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
  calc
    n = ∏ p ∈ n.primeFactors, p :=
      (Nat.prod_primeFactors_of_squarefree hn).symm
    _ ≤ ∏ p ∈ n.primeFactors, ((p - 1) * 2) := by
      apply Finset.prod_le_prod
      intro p hp
      have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
    _ = (∏ p ∈ n.primeFactors, (p - 1)) *
        ∏ p ∈ n.primeFactors, 2 := by
      rw [Finset.prod_mul_distrib]
    _ = n.totient * n.divisors.card := by rw [htot, hcard]
theorem inv_totient_le_card_divisors_div
    {n : ℕ} (hn : Squarefree n) :
    (Nat.totient n : ℝ)⁻¹ ≤ (n.divisors.card : ℝ) / n := by
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn.ne_zero
  have hφpos : 0 < n.totient := Nat.totient_pos.mpr hnpos
  have hnat := squarefree_le_totient_mul_card_divisors hn
  have hreal : (n : ℝ) ≤ (n.totient : ℝ) * n.divisors.card := by
    exact_mod_cast hnat
  rw [inv_eq_one_div]
  rw [div_le_div_iff₀ (by exact_mod_cast hφpos) (by exact_mod_cast hnpos)]
  simpa [mul_comm] using hreal
def squarefreeInvNatTotientSum (Q : ℕ) : ℝ := by
  classical
  exact ∑ d ∈ Finset.Icc 1 Q,
    if Squarefree d then (1 : ℝ) / ((d : ℝ) * Nat.totient d) else 0
private def bv16_positiveProductPairsSq (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q)).filter
    (fun ab => ab.1 * ab.2 ≤ Q)
theorem sum_card_divisors_div_sq_eq_productPairSum (Q : ℕ) :
    (∑ n ∈ Finset.Icc 1 Q, (n.divisors.card : ℝ) / (n : ℝ) ^ 2) =
      ∑ ab ∈ bv16_positiveProductPairsSq Q,
        (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2) := by
  classical
  calc
    (∑ n ∈ Finset.Icc 1 Q,
        (n.divisors.card : ℝ) / (n : ℝ) ^ 2) =
        ∑ n ∈ Finset.Icc 1 Q, ∑ _d ∈ n.divisors,
          (1 : ℝ) / (n : ℝ) ^ 2 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    _ = ∑ x ∈ (Finset.Icc 1 Q).sigma (fun n => n.divisors),
        (1 : ℝ) / (x.1 : ℝ) ^ 2 := by
      rw [Finset.sum_sigma']
    _ = ∑ ab ∈ bv16_positiveProductPairsSq Q,
        (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2) := by
      refine Finset.sum_bij'
        (fun x _ => (x.2, x.1 / x.2))
        (fun ab _ => ⟨ab.1 * ab.2, ab.1⟩) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        have hmem := Finset.mem_sigma.mp hx
        have hn := Finset.mem_Icc.mp hmem.1
        have hdvd := (Nat.mem_divisors.mp hmem.2).1
        have hnPos : 0 < x.1 := zero_lt_one.trans_le hn.1
        have hdPos : 0 < x.2 := Nat.pos_of_dvd_of_pos hdvd hnPos
        have hdLe : x.2 ≤ x.1 := Nat.le_of_dvd hnPos hdvd
        have hqPos : 0 < x.1 / x.2 := Nat.div_pos hdLe hdPos
        simp only [bv16_positiveProductPairsSq, Finset.mem_filter,
          Finset.mem_product]
        exact ⟨⟨Finset.mem_Icc.mpr ⟨hdPos, hdLe.trans hn.2⟩,
          Finset.mem_Icc.mpr ⟨hqPos, (Nat.div_le_self _ _).trans hn.2⟩⟩,
          (Nat.mul_div_cancel' hdvd).trans_le hn.2⟩
      · intro ab hab
        simp only [bv16_positiveProductPairsSq, Finset.mem_filter,
          Finset.mem_product] at hab
        have haPos := (Finset.mem_Icc.mp hab.1.1).1
        have hbPos := (Finset.mem_Icc.mp hab.1.2).1
        apply Finset.mem_sigma.mpr
        exact ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos haPos hbPos, hab.2⟩,
          Nat.mem_divisors.mpr ⟨Nat.dvd_mul_right _ _,
            (Nat.mul_pos haPos hbPos).ne'⟩⟩
      · intro x hx
        have hmem := Finset.mem_sigma.mp hx
        apply Sigma.ext
        · exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hmem.2)
        · simp
      · intro ab hab
        simp only [bv16_positiveProductPairsSq, Finset.mem_filter,
          Finset.mem_product] at hab
        exact Prod.ext rfl (Nat.mul_div_cancel_left _
          (Finset.mem_Icc.mp hab.1.1).1)
      · intro x hx
        have hmem := Finset.mem_sigma.mp hx
        have hprod : (x.1 : ℝ) =
            (x.2 : ℝ) * (x.1 / x.2 : ℕ) := by
          exact_mod_cast (Nat.mul_div_cancel'
            (Nat.dvd_of_mem_divisors hmem.2)).symm
        rw [hprod]
        ring
theorem sum_card_divisors_div_sq_le_four (Q : ℕ) :
    (∑ n ∈ Finset.Icc 1 Q, (n.divisors.card : ℝ) / (n : ℝ) ^ 2) ≤ 4 := by
  rw [sum_card_divisors_div_sq_eq_productPairSum]
  calc
    (∑ ab ∈ bv16_positiveProductPairsSq Q,
        (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2)) ≤
        ∑ ab ∈ (Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q),
          (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro ab hab habNot
        positivity
    _ = (∑ a ∈ Finset.Icc 1 Q, (1 : ℝ) / (a : ℝ) ^ 2) ^ 2 := by
      rw [Finset.sum_product]
      calc
        (∑ a ∈ Finset.Icc 1 Q, ∑ b ∈ Finset.Icc 1 Q,
            (1 : ℝ) / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) =
            ∑ a ∈ Finset.Icc 1 Q,
              ((1 : ℝ) / (a : ℝ) ^ 2) *
                (∑ b ∈ Finset.Icc 1 Q, (1 : ℝ) / (b : ℝ) ^ 2) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b hb
          ring
        _ = (∑ a ∈ Finset.Icc 1 Q, (1 : ℝ) / (a : ℝ) ^ 2) ^ 2 := by
          rw [← Finset.sum_mul, pow_two]
    _ ≤ 4 := by
      have htail := sum_Ico_one_div_nat_sq_le (D := 1) (Q := Q + 1)
        Nat.zero_lt_one (by omega)
      have hsum : (∑ a ∈ Finset.Icc 1 Q,
          (1 : ℝ) / (a : ℝ) ^ 2) ≤ 2 := by
        have hinterval : Finset.Ico 1 (Q + 1) = Finset.Icc 1 Q := by
          ext x
          simp
        rw [hinterval] at htail
        norm_num at htail
        simpa only [one_div] using htail
      have hnonneg : 0 ≤ ∑ a ∈ Finset.Icc 1 Q,
          (1 : ℝ) / (a : ℝ) ^ 2 := by
        apply Finset.sum_nonneg
        intro a ha
        exact div_nonneg zero_le_one (sq_nonneg (a : ℝ))
      nlinarith
theorem squarefreeInvNatTotientSum_nonneg (Q : ℕ) :
    0 ≤ squarefreeInvNatTotientSum Q := by
  unfold squarefreeInvNatTotientSum
  apply Finset.sum_nonneg
  intro d hd
  by_cases hsq : Squarefree d
  · rw [if_pos hsq]
    exact div_nonneg zero_le_one
      (mul_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg d.totient))
  · rw [if_neg hsq]
theorem squarefreeInvNatTotientSum_le_four (Q : ℕ) :
    squarefreeInvNatTotientSum Q ≤ 4 := by
  unfold squarefreeInvNatTotientSum
  calc
    (∑ d ∈ Finset.Icc 1 Q,
        if Squarefree d then (1 : ℝ) / ((d : ℝ) * Nat.totient d) else 0) ≤
        ∑ d ∈ Finset.Icc 1 Q,
          (d.divisors.card : ℝ) / (d : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro d hd
      by_cases hsq : Squarefree d
      · rw [if_pos hsq]
        have hinv := inv_totient_le_card_divisors_div hsq
        have hdNonneg : (0 : ℝ) ≤ 1 / d := by positivity
        calc
          (1 : ℝ) / ((d : ℝ) * Nat.totient d) =
              (1 / (d : ℝ)) * (Nat.totient d : ℝ)⁻¹ := by ring
          _ ≤ (1 / (d : ℝ)) * ((d.divisors.card : ℝ) / d) :=
            mul_le_mul_of_nonneg_left hinv hdNonneg
          _ = (d.divisors.card : ℝ) / (d : ℝ) ^ 2 := by ring
      · rw [if_neg hsq]
        positivity
    _ ≤ 4 := sum_card_divisors_div_sq_le_four Q
end
end BoundedGaps.Maynard
end ImportedBV16
section ImportedBV17
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
theorem squarefree_div_totient_eq_sum_divisors_inv_totient
    {n : ℕ} (hn : Squarefree n) :
    (n : ℝ) / (Nat.totient n : ℝ) =
      ∑ a ∈ n.divisors, (Nat.totient a : ℝ)⁻¹ := by
  classical
  have hn0 : n ≠ 0 := hn.ne_zero
  have hterm : ∀ a ∈ n.divisors,
      (Nat.totient a : ℝ)⁻¹ =
        (Nat.totient (n / a) : ℝ) / (Nat.totient n : ℝ) := by
    intro a ha
    have hadvd : a ∣ n := Nat.dvd_of_mem_divisors ha
    have hmul : a * (n / a) = n := Nat.mul_div_cancel' hadvd
    have hcop : Nat.Coprime a (n / a) := by
      apply Nat.coprime_of_squarefree_mul
      rwa [hmul]
    have hphi : Nat.totient n =
        Nat.totient a * Nat.totient (n / a) := by
      calc
        Nat.totient n = Nat.totient (a * (n / a)) :=
          congrArg Nat.totient hmul.symm
        _ = Nat.totient a * Nat.totient (n / a) := Nat.totient_mul hcop
    have hapos : 0 < a := Nat.pos_of_mem_divisors ha
    have hqpos : 0 < n / a := Nat.div_pos
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hadvd) hapos
    have hphiA0 : (Nat.totient a : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Nat.totient_pos.mpr hapos))
    have hphiQ0 : (Nat.totient (n / a) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Nat.totient_pos.mpr hqpos))
    rw [hphi]
    push_cast
    field_simp
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_div]
  have hsum : (∑ a ∈ n.divisors,
      (Nat.totient (n / a) : ℝ)) = (n : ℝ) := by
    exact_mod_cast
      (Nat.sum_div_divisors n Nat.totient).trans (Nat.sum_totient n)
  rw [hsum]
private theorem bv17_radical_ratio {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / (n.totient : ℝ) =
      ((UniqueFactorizationMonoid.radical (M := ℕ) n : ℕ) : ℝ) /
        (Nat.totient
          (UniqueFactorizationMonoid.radical (M := ℕ) n) : ℝ) := by
  let r : ℕ := UniqueFactorizationMonoid.radical (M := ℕ) n
  have hr : 0 < r := Nat.radical_pos n
  have hphiNQ : (n.totient : ℚ) =
      (n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors n
  have hphiRQ : (r.totient : ℚ) =
      (r : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) := by
    rw [Nat.totient_eq_mul_prod_factors r]
    congr 2
    exact Nat.primeFactors_radical n
  have hphiN : (n.totient : ℝ) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa using congrArg (Rat.castHom ℝ) hphiNQ
  have hphiR : (r.totient : ℝ) =
      (r : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa using congrArg (Rat.castHom ℝ) hphiRQ
  have hphiN0 : (n.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hn).ne'
  have hphiR0 : (r.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hr).ne'
  apply (div_eq_div_iff hphiN0 hphiR0).2
  rw [hphiN, hphiR]
  ring
theorem inv_totient_eq_sum_squarefree_divisors
    {n : ℕ} (hn : 0 < n) :
    (Nat.totient n : ℝ)⁻¹ =
      ∑ d ∈ n.divisors.filter Squarefree,
        (1 : ℝ) / ((n : ℝ) * Nat.totient d) := by
  let r : ℕ := UniqueFactorizationMonoid.radical (M := ℕ) n
  have hr : 0 < r := Nat.radical_pos n
  have hratio := bv17_radical_ratio hn
  have hfilter : n.divisors.filter Squarefree = r.divisors := by
    ext d
    constructor
    · intro hd
      have hdf := Finset.mem_filter.mp hd
      have hdn := (Nat.mem_divisors.mp hdf.1).1
      have hdr : d ∣ r :=
        (UniqueFactorizationMonoid.dvd_radical_iff
          hdf.2.isRadical hn.ne').2 hdn
      exact Nat.mem_divisors.mpr ⟨hdr, (Nat.radical_pos n).ne'⟩
    · intro hd
      have hdr := (Nat.mem_divisors.mp hd).1
      have hsq : Squarefree d :=
        UniqueFactorizationMonoid.squarefree_radical.squarefree_of_dvd hdr
      have hdn : d ∣ n :=
        (UniqueFactorizationMonoid.dvd_radical_iff
          hsq.isRadical hn.ne').1 hdr
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hdn, hn.ne'⟩, hsq⟩
  have hsum := squarefree_div_totient_eq_sum_divisors_inv_totient
    (UniqueFactorizationMonoid.squarefree_radical (a := n))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    (Nat.totient n : ℝ)⁻¹ =
        (1 / (n : ℝ)) * ((n : ℝ) / Nat.totient n) := by field_simp
    _ = (1 / (n : ℝ)) * ((r : ℝ) / Nat.totient r) := by
      rw [show r = UniqueFactorizationMonoid.radical (M := ℕ) n by rfl]
      rw [hratio]
    _ = (1 / (n : ℝ)) *
        ∑ d ∈ r.divisors, (Nat.totient d : ℝ)⁻¹ := by rw [hsum]
    _ = ∑ d ∈ n.divisors.filter Squarefree,
        (1 : ℝ) / ((n : ℝ) * Nat.totient d) := by
      rw [hfilter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring
private def bv17_squarefreePositiveDivisors (K : ℕ) : Finset ℕ :=
  (Finset.Icc 1 K).filter Squarefree
def reciprocalTotientPrefix (K : ℕ) : ℝ := by
  classical
  exact ∑ k ∈ Finset.Ioc 0 K, (Nat.totient k : ℝ)⁻¹
theorem reciprocalTotientPrefix_le_coefficient_mul_harmonic (K : ℕ) :
    reciprocalTotientPrefix K ≤
      squarefreeInvNatTotientSum K * ((harmonic K : ℚ) : ℝ) := by
  classical
  let S : Finset (Σ _n : ℕ, ℕ) :=
    (Finset.Ioc 0 K).sigma (fun n => n.divisors.filter Squarefree)
  let f : (Σ _n : ℕ, ℕ) → ℕ × ℕ :=
    fun x => (x.2, x.1 / x.2)
  let A : Finset ℕ := bv17_squarefreePositiveDivisors K
  let B : Finset ℕ := Finset.Icc 1 K
  let g : ℕ × ℕ → ℝ := fun ab =>
    (1 : ℝ) / ((ab.1 : ℝ) * Nat.totient ab.1) * (1 / (ab.2 : ℝ))
  have hinj : Set.InjOn f S := by
    intro x hx y hy hxy
    have hxmem := Finset.mem_sigma.mp hx
    have hymem := Finset.mem_sigma.mp hy
    have hd : x.2 = y.2 := congrArg Prod.fst hxy
    have hprod : x.2 * (x.1 / x.2) = y.2 * (y.1 / y.2) :=
      congrArg (fun z : ℕ × ℕ => z.1 * z.2) hxy
    apply Sigma.ext
    · calc
        x.1 = x.2 * (x.1 / x.2) :=
          (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors
            (Finset.mem_filter.mp hxmem.2).1)).symm
        _ = y.2 * (y.1 / y.2) := hprod
        _ = y.1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors
          (Finset.mem_filter.mp hymem.2).1)
    · simp [hd]
  have himage : S.image f ⊆ A ×ˢ B := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hxmem := Finset.mem_sigma.mp hx
    have hn := Finset.mem_Ioc.mp hxmem.1
    have hdmem := Finset.mem_filter.mp hxmem.2
    have hdvd := Nat.dvd_of_mem_divisors hdmem.1
    have hnpos : 0 < x.1 := hn.1
    have hdpos : 0 < x.2 := Nat.pos_of_dvd_of_pos hdvd hnpos
    have hdle : x.2 ≤ x.1 := Nat.le_of_dvd hnpos hdvd
    have hmpos : 0 < x.1 / x.2 := Nat.div_pos hdle hdpos
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hdpos, hdle.trans hn.2⟩, hdmem.2⟩, ?_⟩
    exact Finset.mem_Icc.mpr
      ⟨hmpos, (Nat.div_le_self _ _).trans hn.2⟩
  calc
    reciprocalTotientPrefix K =
        ∑ n ∈ Finset.Ioc 0 K,
          ∑ d ∈ n.divisors.filter Squarefree,
            (1 : ℝ) / ((n : ℝ) * Nat.totient d) := by
      unfold reciprocalTotientPrefix
      apply Finset.sum_congr rfl
      intro n hn
      exact inv_totient_eq_sum_squarefree_divisors (Finset.mem_Ioc.mp hn).1
    _ = ∑ x ∈ S, (1 : ℝ) / ((x.1 : ℝ) * Nat.totient x.2) := by
      unfold S
      rw [Finset.sum_sigma']
    _ = ∑ x ∈ S, g (f x) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hxmem := Finset.mem_sigma.mp hx
      have hdvd := Nat.dvd_of_mem_divisors
        (Finset.mem_filter.mp hxmem.2).1
      have hprod : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' hdvd
      have hprodR : (x.1 : ℝ) =
          (x.2 : ℝ) * (x.1 / x.2 : ℕ) := by
        exact_mod_cast hprod.symm
      dsimp [g, f]
      rw [hprodR]
      ring
    _ = ∑ z ∈ S.image f, g z := by
      rw [Finset.sum_image]
      intro a ha b hb hab
      exact hinj ha hb hab
    _ ≤ ∑ z ∈ A ×ˢ B, g z := by
      apply Finset.sum_le_sum_of_subset_of_nonneg himage
      intro z hz hznot
      unfold g
      positivity
    _ = squarefreeInvNatTotientSum K * ((harmonic K : ℚ) : ℝ) := by
      unfold A B g bv17_squarefreePositiveDivisors
      rw [Finset.sum_product]
      calc
        (∑ d ∈ (Finset.Icc 1 K).filter Squarefree,
            ∑ m ∈ Finset.Icc 1 K,
              (1 : ℝ) / ((d : ℝ) * Nat.totient d) *
                (1 / (m : ℝ))) =
            ∑ d ∈ (Finset.Icc 1 K).filter Squarefree,
              ((1 : ℝ) / ((d : ℝ) * Nat.totient d)) *
                (∑ m ∈ Finset.Icc 1 K, (1 / (m : ℝ))) := by
          apply Finset.sum_congr rfl
          intro d hd
          rw [Finset.mul_sum]
        _ = (∑ d ∈ Finset.Icc 1 K,
              if Squarefree d then
                (1 : ℝ) / ((d : ℝ) * Nat.totient d) else 0) *
            (∑ m ∈ Finset.Icc 1 K, (1 / (m : ℝ))) := by
          rw [← Finset.sum_filter]
          rw [Finset.sum_mul]
        _ = squarefreeInvNatTotientSum K * ((harmonic K : ℚ) : ℝ) := by
          rw [show (∑ d ∈ Finset.Icc 1 K,
                if Squarefree d then
                  (1 : ℝ) / ((d : ℝ) * Nat.totient d) else 0) =
              squarefreeInvNatTotientSum K by rfl]
          rw [harmonic_eq_sum_Icc]
          norm_num [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
theorem reciprocalTotientPrefix_le_four_mul_harmonic (K : ℕ) :
    reciprocalTotientPrefix K ≤ 4 * ((harmonic K : ℚ) : ℝ) := by
  calc
    reciprocalTotientPrefix K ≤
        squarefreeInvNatTotientSum K * ((harmonic K : ℚ) : ℝ) :=
      reciprocalTotientPrefix_le_coefficient_mul_harmonic K
    _ ≤ 4 * ((harmonic K : ℚ) : ℝ) := by
      apply mul_le_mul_of_nonneg_right (squarefreeInvNatTotientSum_le_four K)
      rw [harmonic_eq_sum_Icc]
      norm_num [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      positivity
theorem reciprocalTotientPrefix_le_four_mul_one_add_log
    {K : ℕ} (hK : 0 < K) :
    reciprocalTotientPrefix K ≤ 4 * (1 + Real.log K) := by
  calc
    reciprocalTotientPrefix K ≤ 4 * ((harmonic K : ℚ) : ℝ) :=
      reciprocalTotientPrefix_le_four_mul_harmonic K
    _ ≤ 4 * (1 + Real.log K) := by
      apply mul_le_mul_of_nonneg_left
      · have hKreal : (0 : ℝ) < K := by exact_mod_cast hK
        simpa [ne_of_gt hKreal] using harmonic_le_one_add_log K
      · norm_num
end
end BoundedGaps.Maynard
end ImportedBV17
section ImportedBV18
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
noncomputable local instance roughModulusAboveDecidableForRelaxation
    (Q1 : ℝ) : DecidablePred (roughModulusAbove Q1) :=
  Classical.decPred _
theorem roughModulusAbove_of_dvd
    {Q1 : ℝ} {d q : ℕ} (hd : 1 < d) (hdq : d ∣ q)
    (hq : roughModulusAbove Q1 q) :
    roughModulusAbove Q1 d := by
  rcases hq with ⟨hqgt, hqmin⟩
  refine ⟨hd, hqmin.trans_le ?_⟩
  have hprime : Nat.Prime d.minFac := Nat.minFac_prime (by omega)
  have hdiv : d.minFac ∣ q := (Nat.minFac_dvd d).trans hdq
  exact_mod_cast Nat.minFac_le_of_dvd hprime.two_le hdiv
theorem sum_primitiveCenteredEndpointMaximum_nonneg (x d : ℕ) :
    0 ≤ ∑ ψ : primitiveCharacters d,
      primitiveCenteredEndpointMaximum x d ψ := by
  apply Finset.sum_nonneg
  intro ψ hψ
  unfold primitiveCenteredEndpointMaximum
  split_ifs with hx
  · exact (norm_nonneg _).trans (Finset.le_sup'
      (fun y ↦ ‖centeredTwistedChebyshevSum y d ψ.1‖)
      (weightedEndpointRange_nonempty hx).choose_spec)
  · rfl
theorem sum_productRough_factorPairs_le_sum_conductorRough_factorPairs
    (x Q : ℕ) (Q1 : ℝ) :
    (∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦
        roughModulusAbove Q1 (p.1 * p.2) ∧ p.1 ≠ 1),
      ((p.1 * p.2).totient : ℝ)⁻¹ *
        ∑ ψ : primitiveCharacters p.1,
          primitiveCenteredEndpointMaximum x p.1 ψ) ≤
      ∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦
          roughModulusAbove Q1 p.1),
        ((p.1 * p.2).totient : ℝ)⁻¹ *
          ∑ ψ : primitiveCharacters p.1,
            primitiveCenteredEndpointMaximum x p.1 ψ := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpairs, hrough, hdne⟩
    have hpairmem := Finset.mem_filter.mp hpairs
    have hprodmem := Finset.mem_product.mp hpairmem.1
    have hdpos : 0 < p.1 := (Finset.mem_Ioc.mp hprodmem.1).1
    have hdgt : 1 < p.1 :=
      Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hdpos.ne', hdne⟩
    exact Finset.mem_filter.mpr ⟨hpairs,
      roughModulusAbove_of_dvd hdgt (Nat.dvd_mul_right p.1 p.2) hrough⟩
  · intro p hp hnot
    apply mul_nonneg
    · exact inv_nonneg.mpr (by positivity)
    · exact sum_primitiveCenteredEndpointMaximum_nonneg x p.1
theorem sum_conductorRough_factorPairs_eq_sum_multipliers
    (x Q : ℕ) (Q1 : ℝ) :
    (∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦
        roughModulusAbove Q1 p.1),
      ((p.1 * p.2).totient : ℝ)⁻¹ *
        ∑ ψ : primitiveCharacters p.1,
          primitiveCenteredEndpointMaximum x p.1 ψ) =
      ∑ d ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 d,
        (∑ ψ : primitiveCharacters d,
          primitiveCenteredEndpointMaximum x d ψ) *
          ∑ k ∈ Finset.Ioc 0 (Q / d),
            ((d * k).totient : ℝ)⁻¹ := by
  let S : Finset (ℕ × ℕ) :=
    (positiveFactorPairs Q).filter (fun p ↦ roughModulusAbove Q1 p.1)
  let T : Finset ((d : ℕ) × ℕ) :=
    Finset.sigma ((Finset.Ioc 0 Q).filter (roughModulusAbove Q1))
      (fun d ↦ Finset.Ioc 0 (Q / d))
  let F : ℕ × ℕ → ℝ := fun p ↦
    ((p.1 * p.2).totient : ℝ)⁻¹ *
      ∑ ψ : primitiveCharacters p.1,
        primitiveCenteredEndpointMaximum x p.1 ψ
  have hbij :
      (∑ p ∈ S, F p) =
        ∑ z ∈ T, F (z.1, z.2) := by
    apply Finset.sum_bij (fun p hp ↦ ⟨p.1, p.2⟩)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpairs, hrough⟩
      rcases Finset.mem_filter.mp hpairs with ⟨hprodmem, hprod⟩
      rcases Finset.mem_product.mp hprodmem with ⟨hdmem, hkmem⟩
      have hdpos : 0 < p.1 := (Finset.mem_Ioc.mp hdmem).1
      have hkdiv : p.2 ≤ Q / p.1 := by
        apply (Nat.le_div_iff_mul_le hdpos).2
        simpa [Nat.mul_comm] using hprod
      exact Finset.mem_sigma.mpr ⟨
        Finset.mem_filter.mpr ⟨hdmem, hrough⟩,
        Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hkmem).1, hkdiv⟩⟩
    · intro p hp p' hp' heq
      apply Prod.ext
      · exact congrArg Sigma.fst heq
      · exact congrArg Sigma.snd heq
    · intro z hz
      rcases z with ⟨d, k⟩
      rcases Finset.mem_sigma.mp hz with ⟨hdmemRough, hkmem⟩
      have hdmem : d ∈ Finset.Ioc 0 Q :=
        (Finset.mem_filter.mp hdmemRough).1
      have hrough : roughModulusAbove Q1 d :=
        (Finset.mem_filter.mp hdmemRough).2
      have hdpos : 0 < d := (Finset.mem_Ioc.mp hdmem).1
      have hkpos : 0 < k := (Finset.mem_Ioc.mp hkmem).1
      have hprod : d * k ≤ Q := by
        have h := (Nat.le_div_iff_mul_le hdpos).1
          (Finset.mem_Ioc.mp hkmem).2
        simpa [Nat.mul_comm] using h
      have hkQ : k ≤ Q :=
        (Finset.mem_Ioc.mp hkmem).2.trans (Nat.div_le_self Q d)
      have hpairs : (d, k) ∈ positiveFactorPairs Q := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_product.mpr ⟨hdmem,
          Finset.mem_Ioc.mpr ⟨hkpos, hkQ⟩⟩, hprod⟩
      refine ⟨(d, k), Finset.mem_filter.mpr ⟨hpairs, hrough⟩, ?_⟩
      rfl
    · intro p hp
      rfl
  have hsum := Finset.sum_sigma'
    ((Finset.Ioc 0 Q).filter (roughModulusAbove Q1))
    (fun d ↦ Finset.Ioc 0 (Q / d)) (fun d k ↦ F (d, k))
  calc
    _ = ∑ d ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 d,
        ∑ k ∈ Finset.Ioc 0 (Q / d),
          ((d * k).totient : ℝ)⁻¹ *
            ∑ ψ : primitiveCharacters d,
              primitiveCenteredEndpointMaximum x d ψ := by
      simpa [S, T, F] using hbij.trans hsum.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [mul_comm]
theorem sum_productRough_factorPairs_le_sum_conductorRough_multipliers
    (x Q : ℕ) (Q1 : ℝ) :
    (∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦
        roughModulusAbove Q1 (p.1 * p.2) ∧ p.1 ≠ 1),
      ((p.1 * p.2).totient : ℝ)⁻¹ *
        ∑ ψ : primitiveCharacters p.1,
          primitiveCenteredEndpointMaximum x p.1 ψ) ≤
      ∑ d ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 d,
        (∑ ψ : primitiveCharacters d,
          primitiveCenteredEndpointMaximum x d ψ) *
          ∑ k ∈ Finset.Ioc 0 (Q / d),
            ((d * k).totient : ℝ)⁻¹ := by
  exact (sum_productRough_factorPairs_le_sum_conductorRough_factorPairs
    x Q Q1).trans_eq
      (sum_conductorRough_factorPairs_eq_sum_multipliers x Q Q1)
end
end BoundedGaps.Maynard
end ImportedBV18
section ImportedBV19
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
noncomputable local instance roughModulusAboveDecidableForTotientComparison
    (Q1 : ℝ) : DecidablePred (roughModulusAbove Q1) :=
  Classical.decPred _
theorem inv_totient_mul_le_mul_inv_totient
    {d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    ((d * k).totient : ℝ)⁻¹ ≤
      (d.totient : ℝ)⁻¹ * (k.totient : ℝ)⁻¹ := by
  have hdphi : 0 < (d.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr hd)
  have hkphi : 0 < (k.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr hk)
  have htotient :
      (d.totient : ℝ) * (k.totient : ℝ) ≤
        ((d * k).totient : ℝ) := by
    exact_mod_cast Nat.totient_super_multiplicative d k
  have hinv :
      ((d * k).totient : ℝ)⁻¹ ≤
        ((d.totient : ℝ) * (k.totient : ℝ))⁻¹ :=
    inv_anti₀ (mul_pos hdphi hkphi) htotient
  simpa only [mul_inv] using hinv
theorem sum_inv_totient_mul_le_inv_totient_mul_sum
    (Q d : ℕ) (hd : 0 < d) :
    (∑ k ∈ Finset.Ioc 0 (Q / d),
      ((d * k).totient : ℝ)⁻¹) ≤
      (d.totient : ℝ)⁻¹ *
        ∑ k ∈ Finset.Ioc 0 (Q / d),
          (k.totient : ℝ)⁻¹ := by
  calc
    _ ≤ ∑ k ∈ Finset.Ioc 0 (Q / d),
        (d.totient : ℝ)⁻¹ * (k.totient : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro k hk
      exact inv_totient_mul_le_mul_inv_totient hd
        (Finset.mem_Ioc.mp hk).1
    _ = _ := (Finset.mul_sum _ _ _).symm
theorem sum_conductorRough_multipliers_le_sum_factoredInvTotient
    (x Q : ℕ) (Q1 : ℝ) :
    (∑ d ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 d,
      (∑ ψ : primitiveCharacters d,
        primitiveCenteredEndpointMaximum x d ψ) *
        ∑ k ∈ Finset.Ioc 0 (Q / d),
          ((d * k).totient : ℝ)⁻¹) ≤
      ∑ d ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 d,
        (∑ ψ : primitiveCharacters d,
          primitiveCenteredEndpointMaximum x d ψ) *
          ((d.totient : ℝ)⁻¹ *
            ∑ k ∈ Finset.Ioc 0 (Q / d),
              (k.totient : ℝ)⁻¹) := by
  apply Finset.sum_le_sum
  intro d hdmem
  apply mul_le_mul_of_nonneg_left
  · exact sum_inv_totient_mul_le_inv_totient_mul_sum Q d
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp hdmem).1).1
  · exact sum_primitiveCenteredEndpointMaximum_nonneg x d
theorem sum_productRough_factorPairs_le_sum_factoredInvTotient
    (x Q : ℕ) (Q1 : ℝ) :
    (∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦
        roughModulusAbove Q1 (p.1 * p.2) ∧ p.1 ≠ 1),
      ((p.1 * p.2).totient : ℝ)⁻¹ *
        ∑ ψ : primitiveCharacters p.1,
          primitiveCenteredEndpointMaximum x p.1 ψ) ≤
      ∑ d ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 d,
        (∑ ψ : primitiveCharacters d,
          primitiveCenteredEndpointMaximum x d ψ) *
          ((d.totient : ℝ)⁻¹ *
            ∑ k ∈ Finset.Ioc 0 (Q / d),
              (k.totient : ℝ)⁻¹) := by
  exact (sum_productRough_factorPairs_le_sum_conductorRough_multipliers
    x Q Q1).trans
      (sum_conductorRough_multipliers_le_sum_factoredInvTotient x Q Q1)
end
end BoundedGaps.Maynard
end ImportedBV19
section ImportedBV20
noncomputable section
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable local instance roughModulusAboveDecidableForPrefixConsumer
    (Q1 : ℝ) : DecidablePred (roughModulusAbove Q1) :=
  Classical.decPred _
theorem sum_conductorRough_factoredInvTotient_le_logPrefix
    (x Q : ℕ) (Q1 : ℝ) :
    (∑ d ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 d,
      (∑ ψ : primitiveCharacters d,
        primitiveCenteredEndpointMaximum x d ψ) *
        ((d.totient : ℝ)⁻¹ *
          ∑ k ∈ Finset.Ioc 0 (Q / d),
            (k.totient : ℝ)⁻¹)) ≤
      ∑ d ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 d,
        (∑ ψ : primitiveCharacters d,
          primitiveCenteredEndpointMaximum x d ψ) *
          ((d.totient : ℝ)⁻¹ *
            (4 * (1 + Real.log ((Q / d : ℕ) : ℝ)))) := by
  apply Finset.sum_le_sum
  intro d hdmem
  have hdIoc := Finset.mem_filter.mp hdmem |>.1
  have hddata := Finset.mem_Ioc.mp hdIoc
  have hK : 0 < Q / d :=
    Nat.div_pos hddata.2 hddata.1
  have hprefix := reciprocalTotientPrefix_le_four_mul_one_add_log hK
  have hprefix' :
      (∑ k ∈ Finset.Ioc 0 (Q / d),
        (k.totient : ℝ)⁻¹) ≤
        4 * (1 + Real.log ((Q / d : ℕ) : ℝ)) := by
    simpa [reciprocalTotientPrefix] using hprefix
  apply mul_le_mul_of_nonneg_left
  · apply mul_le_mul_of_nonneg_left hprefix'
    positivity
  · exact sum_primitiveCenteredEndpointMaximum_nonneg x d
theorem sum_productRough_factorPairs_le_logPrefix
    (x Q : ℕ) (Q1 : ℝ) :
    (∑ p ∈ (positiveFactorPairs Q).filter (fun p =>
        roughModulusAbove Q1 (p.1 * p.2) ∧ p.1 ≠ 1),
      ((p.1 * p.2).totient : ℝ)⁻¹ *
        ∑ ψ : primitiveCharacters p.1,
          primitiveCenteredEndpointMaximum x p.1 ψ) ≤
      ∑ d ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 d,
        (∑ ψ : primitiveCharacters d,
          primitiveCenteredEndpointMaximum x d ψ) *
          ((d.totient : ℝ)⁻¹ *
            (4 * (1 + Real.log ((Q / d : ℕ) : ℝ)))) := by
  exact (sum_productRough_factorPairs_le_sum_factoredInvTotient
    x Q Q1).trans
      (sum_conductorRough_factoredInvTotient_le_logPrefix x Q Q1)
end BoundedGaps.Maynard
end
end ImportedBV20
section ImportedBV21
noncomputable section
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable local instance roughModulusAboveDecidableForLogRange
    (Q1 : ℝ) : DecidablePred (roughModulusAbove Q1) :=
  Classical.decPred _
theorem log_exp_mul_sqrt_lt_five_fourths_mul_log
    {x : ℝ} (hx : 4 ≤ x) :
    Real.log (Real.exp 1 * Real.sqrt x) <
      (5 / 4 : ℝ) * Real.log x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hlogFourLe : Real.log (4 : ℝ) ≤ Real.log x :=
    Real.log_le_log (by norm_num) hx
  have hlogTwo : (2 / 3 : ℝ) < Real.log 2 := by
    convert Real.lt_log_one_add_of_pos (x := (1 : ℝ)) (by norm_num) using 1 <;>
      norm_num
  have hlogFour : (4 / 3 : ℝ) < Real.log 4 := by
    calc
      (4 / 3 : ℝ) = 2 * (2 / 3) := by ring
      _ < 2 * Real.log 2 := by nlinarith
      _ = Real.log 4 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num,
          Real.log_mul (by norm_num) (by norm_num)]
        ring
  have hfour : (4 : ℝ) < 3 * Real.log x := by
    nlinarith
  rw [Real.log_mul (Real.exp_ne_zero 1) (Real.sqrt_pos.2 hx0).ne',
    Real.log_exp, Real.log_sqrt hx0.le]
  nlinarith
theorem four_mul_one_add_log_lt_five_mul_log_of_le_sqrt
    {x K : ℕ} (hx : 4 ≤ x) (hK : 0 < K)
    (hKsqrt : (K : ℝ) ≤ Real.sqrt (x : ℝ)) :
    4 * (1 + Real.log (K : ℝ)) <
      5 * Real.log (x : ℝ) := by
  have hx0 : (0 : ℝ) < x := by
    exact_mod_cast (show 0 < x by omega)
  have hsource := log_exp_mul_sqrt_lt_five_fourths_mul_log
    (show (4 : ℝ) ≤ x by exact_mod_cast hx)
  rw [Real.log_mul (Real.exp_ne_zero 1) (Real.sqrt_pos.2 hx0).ne',
    Real.log_exp, Real.log_sqrt hx0.le] at hsource
  have hK0 : (0 : ℝ) < K := by
    exact_mod_cast hK
  have hlogK : Real.log (K : ℝ) ≤ Real.log (Real.sqrt (x : ℝ)) :=
    Real.log_le_log hK0 hKsqrt
  rw [Real.log_sqrt hx0.le] at hlogK
  nlinarith
theorem four_mul_one_add_log_natDiv_lt_five_mul_log
    {x Q d : ℕ} (hx : 4 ≤ x) (hd : 0 < d) (hdQ : d ≤ Q)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    4 * (1 + Real.log ((Q / d : ℕ) : ℝ)) <
      5 * Real.log (x : ℝ) := by
  apply four_mul_one_add_log_lt_five_mul_log_of_le_sqrt hx
    (Nat.div_pos hdQ hd)
  have hdivQ : ((Q / d : ℕ) : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast Nat.div_le_self Q d
  exact hdivQ.trans hQsqrt
theorem sum_conductorRough_logPrefix_le_five_log
    (x Q : ℕ) (Q1 : ℝ) (hx : 4 ≤ x)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (∑ d ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 d,
      (∑ ψ : primitiveCharacters d,
        primitiveCenteredEndpointMaximum x d ψ) *
        ((d.totient : ℝ)⁻¹ *
          (4 * (1 + Real.log ((Q / d : ℕ) : ℝ))))) ≤
      (5 * Real.log (x : ℝ)) *
        ∑ d ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 d,
          (d.totient : ℝ)⁻¹ *
            ∑ ψ : primitiveCharacters d,
              primitiveCenteredEndpointMaximum x d ψ := by
  calc
    _ ≤ ∑ d ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 d,
        (∑ ψ : primitiveCharacters d,
          primitiveCenteredEndpointMaximum x d ψ) *
          ((d.totient : ℝ)⁻¹ * (5 * Real.log (x : ℝ))) := by
      apply Finset.sum_le_sum
      intro d hdmem
      have hdIoc := (Finset.mem_filter.mp hdmem).1
      have hdBounds := Finset.mem_Ioc.mp hdIoc
      have hlog := four_mul_one_add_log_natDiv_lt_five_mul_log
        hx hdBounds.1 hdBounds.2 hQsqrt
      apply mul_le_mul_of_nonneg_left
      · apply mul_le_mul_of_nonneg_left hlog.le
        positivity
      · exact sum_primitiveCenteredEndpointMaximum_nonneg x d
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring
theorem sum_productRough_factorPairs_le_five_log
    (x Q : ℕ) (Q1 : ℝ) (hx : 4 ≤ x)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦
        roughModulusAbove Q1 (p.1 * p.2) ∧ p.1 ≠ 1),
      ((p.1 * p.2).totient : ℝ)⁻¹ *
        ∑ ψ : primitiveCharacters p.1,
          primitiveCenteredEndpointMaximum x p.1 ψ) ≤
      (5 * Real.log (x : ℝ)) *
        ∑ d ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 d,
          (d.totient : ℝ)⁻¹ *
            ∑ ψ : primitiveCharacters d,
              primitiveCenteredEndpointMaximum x d ψ := by
  exact (sum_productRough_factorPairs_le_logPrefix x Q Q1).trans
    (sum_conductorRough_logPrefix_le_five_log x Q Q1 hx hQsqrt)
theorem sum_weightedInducingPrimitiveCenteredEndpointMaximum_le_five_log
    (x Q : ℕ) (Q1 : ℝ) (hx : 4 ≤ x)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (∑ q ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 q,
      (q.totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          inducingPrimitiveCenteredEndpointMaximum x q χ) ≤
      (5 * Real.log (x : ℝ)) *
        ∑ d ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 d,
          (d.totient : ℝ)⁻¹ *
            ∑ ψ : primitiveCharacters d,
              primitiveCenteredEndpointMaximum x d ψ := by
  rw [sum_weightedInducingPrimitiveCenteredEndpointMaximum_eq_factorPairs]
  exact sum_productRough_factorPairs_le_five_log x Q Q1 hx hQsqrt
end BoundedGaps.Maynard
end
end ImportedBV21
section ImportedBV22
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
noncomputable local instance roughModulusAboveDecidableForRawMaxima
    (Q1 : ℝ) : DecidablePred (roughModulusAbove Q1) :=
  Classical.decPred _
theorem primitiveCharacter_ne_one_of_one_lt
    {d : ℕ} (hd : 1 < d) (ψ : primitiveCharacters d) :
    ψ.1 ≠ (1 : DirichletCharacter ℂ d) := by
  letI : NeZero d := ⟨by omega⟩
  intro hψ
  have hconductorOne : ψ.1.conductor = 1 :=
    (DirichletCharacter.eq_one_iff_conductor_eq_one).mp hψ
  have hconductorLevel : ψ.1.conductor = d :=
    (DirichletCharacter.isPrimitive_def ψ.1).mp ψ.2
  omega
theorem centeredTwistedChebyshevSum_eq_twisted_of_primitive
    {y d : ℕ} (hd : 1 < d) (ψ : primitiveCharacters d) :
    centeredTwistedChebyshevSum y d ψ.1 =
      twistedChebyshevSum y d ψ.1 := by
  classical
  simp [centeredTwistedChebyshevSum,
    primitiveCharacter_ne_one_of_one_lt hd ψ]
noncomputable def primitiveRawEndpointMaximum
    (x d : ℕ) (ψ : primitiveCharacters d) : ℝ :=
  if hx : 2 ≤ x then
    (Finset.Icc 2 x).sup' (weightedEndpointRange_nonempty hx)
      (fun y ↦ ‖twistedChebyshevSum y d ψ.1‖)
  else 0
theorem primitiveRawEndpointMaximum_nonneg
    (x d : ℕ) (ψ : primitiveCharacters d) :
    0 ≤ primitiveRawEndpointMaximum x d ψ := by
  unfold primitiveRawEndpointMaximum
  split_ifs with hx
  · exact (norm_nonneg _).trans (Finset.le_sup'
      (fun y ↦ ‖twistedChebyshevSum y d ψ.1‖)
      (weightedEndpointRange_nonempty hx).choose_spec)
  · rfl
theorem sum_primitiveRawEndpointMaximum_nonneg (x d : ℕ) :
    0 ≤ ∑ ψ : primitiveCharacters d,
      primitiveRawEndpointMaximum x d ψ := by
  apply Finset.sum_nonneg
  intro ψ hψ
  exact primitiveRawEndpointMaximum_nonneg x d ψ
theorem primitiveCenteredEndpointMaximum_eq_raw
    (x : ℕ) {d : ℕ} (hd : 1 < d)
    (ψ : primitiveCharacters d) :
    primitiveCenteredEndpointMaximum x d ψ =
      primitiveRawEndpointMaximum x d ψ := by
  classical
  unfold primitiveCenteredEndpointMaximum primitiveRawEndpointMaximum
  split_ifs with hx
  · apply Finset.sup'_congr (weightedEndpointRange_nonempty hx) rfl
    intro y hy
    rw [centeredTwistedChebyshevSum_eq_twisted_of_primitive hd ψ]
  · rfl
theorem sum_primitiveCenteredEndpointMaximum_eq_raw
    (x : ℕ) {d : ℕ} (hd : 1 < d) :
    (∑ ψ : primitiveCharacters d,
      primitiveCenteredEndpointMaximum x d ψ) =
      ∑ ψ : primitiveCharacters d,
        primitiveRawEndpointMaximum x d ψ := by
  apply Fintype.sum_congr
  intro ψ
  exact primitiveCenteredEndpointMaximum_eq_raw x hd ψ
theorem sum_conductorRough_invTotient_primitiveCentered_eq_raw
    (x Q : ℕ) (Q1 : ℝ) :
    (∑ d ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 d,
      (d.totient : ℝ)⁻¹ *
        ∑ ψ : primitiveCharacters d,
          primitiveCenteredEndpointMaximum x d ψ) =
      ∑ d ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 d,
        (d.totient : ℝ)⁻¹ *
          ∑ ψ : primitiveCharacters d,
            primitiveRawEndpointMaximum x d ψ := by
  apply Finset.sum_congr rfl
  intro d hdmem
  have hrough : roughModulusAbove Q1 d :=
    (Finset.mem_filter.mp hdmem).2
  rw [sum_primitiveCenteredEndpointMaximum_eq_raw x hrough.1]
theorem sum_weightedInducingPrimitiveCenteredEndpointMaximum_le_five_log_raw
    (x Q : ℕ) (Q1 : ℝ) (hx : 4 ≤ x)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (∑ q ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 q,
      (q.totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          inducingPrimitiveCenteredEndpointMaximum x q χ) ≤
      (5 * Real.log (x : ℝ)) *
        ∑ d ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 d,
          (d.totient : ℝ)⁻¹ *
            ∑ ψ : primitiveCharacters d,
              primitiveRawEndpointMaximum x d ψ := by
  calc
    _ ≤ (5 * Real.log (x : ℝ)) *
        ∑ d ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 d,
          (d.totient : ℝ)⁻¹ *
            ∑ ψ : primitiveCharacters d,
              primitiveCenteredEndpointMaximum x d ψ :=
      sum_weightedInducingPrimitiveCenteredEndpointMaximum_le_five_log
        x Q Q1 hx hQsqrt
    _ = _ := by
      rw [sum_conductorRough_invTotient_primitiveCentered_eq_raw]
end
end BoundedGaps.Maynard
end ImportedBV22
section ImportedBV23
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
noncomputable local instance roughModulusAboveDecidableForMeanNormalization
    (Q1 : ℝ) : DecidablePred (roughModulusAbove Q1) :=
  Classical.decPred _
noncomputable local instance realCutoffDecidableForMeanNormalization
    (Q1 : ℝ) : DecidablePred (fun q : ℕ ↦ Q1 < (q : ℝ)) :=
  Classical.decPred _
noncomputable def primitiveRawMeanValueWeight (x q : ℕ) : ℝ :=
  ((q : ℝ) / (q.totient : ℝ)) *
    ∑ ψ : primitiveCharacters q,
      primitiveRawEndpointMaximum x q ψ
theorem primitiveRawMeanValueWeight_zero (x : ℕ) :
    primitiveRawMeanValueWeight x 0 = 0 := by
  simp [primitiveRawMeanValueWeight]
theorem primitiveRawMeanValueWeight_nonneg (x q : ℕ) :
    0 ≤ primitiveRawMeanValueWeight x q := by
  unfold primitiveRawMeanValueWeight
  apply mul_nonneg
  · positivity
  · exact sum_primitiveRawEndpointMaximum_nonneg x q
theorem roughModulusAbove_lt_level
    {Q1 : ℝ} {q : ℕ} (hq : roughModulusAbove Q1 q) :
    Q1 < (q : ℝ) := by
  have hqpos : 0 < q := lt_trans Nat.zero_lt_one hq.1
  exact hq.2.trans_le (by
    exact_mod_cast Nat.minFac_le hqpos)
theorem filter_realCutoff_eq_Ioc_natFloor (Q : ℕ) (Q1 : ℝ) :
    (Finset.Ioc 0 Q).filter (fun q : ℕ ↦ Q1 < (q : ℝ)) =
      Finset.Ioc ⌊Q1⌋₊ Q := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hqpos, hqQ⟩, hQ1q⟩
    exact ⟨(Nat.floor_lt' hqpos.ne').2 hQ1q, hqQ⟩
  · rintro ⟨hfloor, hqQ⟩
    have hqpos : 0 < q := by omega
    exact ⟨⟨hqpos, hqQ⟩, (Nat.floor_lt' hqpos.ne').1 hfloor⟩
theorem inv_totient_mul_sum_primitiveRawEndpointMaximum_eq_meanValueWeight_div
    {x q : ℕ} (hq : 0 < q) :
    (q.totient : ℝ)⁻¹ *
        (∑ ψ : primitiveCharacters q,
          primitiveRawEndpointMaximum x q ψ) =
      primitiveRawMeanValueWeight x q / (q : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := by
    exact_mod_cast hq.ne'
  have hphi0 : (q.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  unfold primitiveRawMeanValueWeight
  field_simp
theorem sum_interval_invTotient_primitiveRaw_eq_meanValueWeight_div
    (x Q : ℕ) (Q1 : ℝ) :
    (∑ q ∈ Finset.Ioc ⌊Q1⌋₊ Q,
      (q.totient : ℝ)⁻¹ *
        ∑ ψ : primitiveCharacters q,
          primitiveRawEndpointMaximum x q ψ) =
      ∑ q ∈ Finset.Ioc ⌊Q1⌋₊ Q,
        primitiveRawMeanValueWeight x q / (q : ℝ) := by
  apply Finset.sum_congr rfl
  intro q hqmem
  have hqpos : 0 < q :=
    (Nat.zero_le ⌊Q1⌋₊).trans_lt (Finset.mem_Ioc.mp hqmem).1
  exact inv_totient_mul_sum_primitiveRawEndpointMaximum_eq_meanValueWeight_div
    hqpos
theorem sum_conductorRough_invTotient_primitiveRaw_le_interval
    (x Q : ℕ) (Q1 : ℝ) :
    (∑ q ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 q,
      (q.totient : ℝ)⁻¹ *
        ∑ ψ : primitiveCharacters q,
          primitiveRawEndpointMaximum x q ψ) ≤
      ∑ q ∈ Finset.Ioc ⌊Q1⌋₊ Q,
        (q.totient : ℝ)⁻¹ *
          ∑ ψ : primitiveCharacters q,
            primitiveRawEndpointMaximum x q ψ := by
  rw [← filter_realCutoff_eq_Ioc_natFloor]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hqmem
    rcases Finset.mem_filter.mp hqmem with ⟨hqIoc, hrough⟩
    exact Finset.mem_filter.mpr ⟨hqIoc, roughModulusAbove_lt_level hrough⟩
  · intro q hqmem hqnot
    apply mul_nonneg
    · positivity
    · exact sum_primitiveRawEndpointMaximum_nonneg x q
theorem sum_conductorRough_invTotient_primitiveRaw_le_meanValueInterval
    (x Q : ℕ) (Q1 : ℝ) :
    (∑ q ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 q,
      (q.totient : ℝ)⁻¹ *
        ∑ ψ : primitiveCharacters q,
          primitiveRawEndpointMaximum x q ψ) ≤
      ∑ q ∈ Finset.Ioc ⌊Q1⌋₊ Q,
        primitiveRawMeanValueWeight x q / (q : ℝ) := by
  exact (sum_conductorRough_invTotient_primitiveRaw_le_interval
    x Q Q1).trans_eq
      (sum_interval_invTotient_primitiveRaw_eq_meanValueWeight_div x Q Q1)
theorem sum_weightedInducingPrimitiveCenteredEndpointMaximum_le_five_log_meanValueInterval
    (x Q : ℕ) (Q1 : ℝ) (hx : 4 ≤ x)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (∑ q ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 q,
      (q.totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          inducingPrimitiveCenteredEndpointMaximum x q χ) ≤
      (5 * Real.log (x : ℝ)) *
        ∑ q ∈ Finset.Ioc ⌊Q1⌋₊ Q,
          primitiveRawMeanValueWeight x q / (q : ℝ) := by
  apply (sum_weightedInducingPrimitiveCenteredEndpointMaximum_le_five_log_raw
    x Q Q1 hx hQsqrt).trans
  apply mul_le_mul_of_nonneg_left
  · exact sum_conductorRough_invTotient_primitiveRaw_le_meanValueInterval
      x Q Q1
  · apply mul_nonneg
    · norm_num
    · apply Real.log_nonneg
      exact_mod_cast (show 1 ≤ x by omega)
end
end BoundedGaps.Maynard
end ImportedBV23
section ImportedBV24
namespace BoundedGaps.Maynard
open scoped BigOperators
open MeasureTheory
noncomputable section
noncomputable local instance roughModulusAboveDecidableForAbel (Q1 : ℝ) :
    DecidablePred (roughModulusAbove Q1) :=
  Classical.decPred _
noncomputable def primitiveRawMeanValueCumulative (x : ℕ) (t : ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 0 ⌊t⌋₊, primitiveRawMeanValueWeight x q
theorem primitiveRawMeanValueCumulative_nonneg (x : ℕ) (t : ℝ) :
    0 ≤ primitiveRawMeanValueCumulative x t := by
  unfold primitiveRawMeanValueCumulative
  exact Finset.sum_nonneg fun q _ ↦ primitiveRawMeanValueWeight_nonneg x q
theorem primitiveRawMeanValueCumulative_nat (x Q : ℕ) :
    primitiveRawMeanValueCumulative x (Q : ℝ) =
      ∑ q ∈ Finset.Icc 0 Q, primitiveRawMeanValueWeight x q := by
  simp [primitiveRawMeanValueCumulative]
theorem sum_meanValueWeight_div_eq_rawPrimitiveAbel
    (x : ℕ) (Q1 Q : ℝ) (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q) :
    (∑ q ∈ Finset.Ioc ⌊Q1⌋₊ ⌊Q⌋₊,
      primitiveRawMeanValueWeight x q / (q : ℝ)) =
      Q⁻¹ * primitiveRawMeanValueCumulative x Q -
        Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 +
          ∫ t in Set.Ioc Q1 Q,
            primitiveRawMeanValueCumulative x t / t ^ 2 := by
  have hQ1pos : 0 < Q1 := zero_lt_one.trans_le hQ1
  have habel := sum_mul_eq_sub_sub_integral_mul
    (f := fun t : ℝ ↦ t⁻¹)
    (fun q ↦ primitiveRawMeanValueWeight x q)
    hQ1pos.le hQ
    (fun t ht ↦ differentiableAt_inv (ne_of_gt (hQ1pos.trans_le ht.1)))
    (by
      rw [show deriv (fun t : ℝ ↦ t⁻¹) = fun t ↦ -(t ^ 2)⁻¹ by
        funext t
        exact deriv_inv]
      exact (((continuousOn_id.pow 2).inv₀ (fun t ht ↦ by
        have htpos : 0 < t := hQ1pos.trans_le ht.1
        exact pow_ne_zero 2 htpos.ne')).neg).integrableOn_Icc)
  have habel' :
      (∑ q ∈ Finset.Ioc ⌊Q1⌋₊ ⌊Q⌋₊,
          (q : ℝ)⁻¹ * primitiveRawMeanValueWeight x q) =
        Q⁻¹ * primitiveRawMeanValueCumulative x Q -
          Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 -
            ∫ t in Set.Ioc Q1 Q,
              deriv (fun y : ℝ ↦ y⁻¹) t *
                primitiveRawMeanValueCumulative x t := by
    simpa [primitiveRawMeanValueCumulative] using habel
  have hleft :
      (∑ q ∈ Finset.Ioc ⌊Q1⌋₊ ⌊Q⌋₊,
          primitiveRawMeanValueWeight x q / (q : ℝ)) =
        ∑ q ∈ Finset.Ioc ⌊Q1⌋₊ ⌊Q⌋₊,
          (q : ℝ)⁻¹ * primitiveRawMeanValueWeight x q := by
    apply Finset.sum_congr rfl
    intro q _
    rw [div_eq_mul_inv, mul_comm]
  have hintegrand :
      (fun t : ℝ ↦
          deriv (fun y : ℝ ↦ y⁻¹) t *
            primitiveRawMeanValueCumulative x t) =
        fun t ↦ -(primitiveRawMeanValueCumulative x t / t ^ 2) := by
    funext t
    rw [deriv_inv]
    ring
  rw [hleft, habel', hintegrand, MeasureTheory.integral_neg]
  ring
theorem sum_meanValueWeight_div_eq_rawPrimitiveAbel_natUpper
    (x Q : ℕ) (Q1 : ℝ) (hQ1 : 1 ≤ Q1)
    (hQ : Q1 ≤ (Q : ℝ)) :
    (∑ q ∈ Finset.Ioc ⌊Q1⌋₊ Q,
      primitiveRawMeanValueWeight x q / (q : ℝ)) =
      (Q : ℝ)⁻¹ * primitiveRawMeanValueCumulative x Q -
        Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 +
          ∫ t in Set.Ioc Q1 (Q : ℝ),
            primitiveRawMeanValueCumulative x t / t ^ 2 := by
  simpa only [Nat.floor_natCast] using
    sum_meanValueWeight_div_eq_rawPrimitiveAbel
      x Q1 (Q : ℝ) hQ1 hQ
theorem sum_weightedInducingPrimitiveCenteredEndpointMaximum_le_five_log_abel
    (x Q : ℕ) (Q1 : ℝ) (hx : 4 ≤ x)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ))
    (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ (Q : ℝ)) :
    (∑ q ∈ Finset.Ioc 0 Q with roughModulusAbove Q1 q,
      (q.totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          inducingPrimitiveCenteredEndpointMaximum x q χ) ≤
      (5 * Real.log (x : ℝ)) *
        ((Q : ℝ)⁻¹ * primitiveRawMeanValueCumulative x Q -
          Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 +
            ∫ t in Set.Ioc Q1 (Q : ℝ),
              primitiveRawMeanValueCumulative x t / t ^ 2) := by
  rw [← sum_meanValueWeight_div_eq_rawPrimitiveAbel_natUpper
    x Q Q1 hQ1 hQ]
  exact
    sum_weightedInducingPrimitiveCenteredEndpointMaximum_le_five_log_meanValueInterval
      x Q Q1 hx hQsqrt
end
end BoundedGaps.Maynard
end ImportedBV24
section ImportedBV25
namespace BoundedGaps.Maynard
open scoped ArithmeticFunction ArithmeticFunction.Moebius
  ArithmeticFunction.zeta BigOperators
noncomputable section
noncomputable def arithmeticFunctionLowCutoff
    (U : ℝ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if (n : ℝ) ≤ U then f n else 0, by simp⟩
noncomputable def arithmeticFunctionHighCutoff
    (U : ℝ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  f - arithmeticFunctionLowCutoff U f
theorem arithmeticFunctionLowCutoff_apply_of_le
    {U : ℝ} {f : ArithmeticFunction ℝ} {n : ℕ}
    (hn : (n : ℝ) ≤ U) :
    arithmeticFunctionLowCutoff U f n = f n := by
  simp [arithmeticFunctionLowCutoff, hn]
theorem arithmeticFunctionLowCutoff_apply_of_lt
    {U : ℝ} {f : ArithmeticFunction ℝ} {n : ℕ}
    (hn : U < (n : ℝ)) :
    arithmeticFunctionLowCutoff U f n = 0 := by
  simp [arithmeticFunctionLowCutoff, not_le_of_gt hn]
theorem arithmeticFunctionHighCutoff_apply_of_le
    {U : ℝ} {f : ArithmeticFunction ℝ} {n : ℕ}
    (hn : (n : ℝ) ≤ U) :
    arithmeticFunctionHighCutoff U f n = 0 := by
  change f n - arithmeticFunctionLowCutoff U f n = 0
  rw [arithmeticFunctionLowCutoff_apply_of_le hn]
  ring
theorem arithmeticFunctionHighCutoff_apply_of_lt
    {U : ℝ} {f : ArithmeticFunction ℝ} {n : ℕ}
    (hn : U < (n : ℝ)) :
    arithmeticFunctionHighCutoff U f n = f n := by
  change f n - arithmeticFunctionLowCutoff U f n = f n
  rw [arithmeticFunctionLowCutoff_apply_of_lt hn]
  ring
theorem arithmeticFunctionLowCutoff_add_highCutoff
    (U : ℝ) (f : ArithmeticFunction ℝ) :
    arithmeticFunctionLowCutoff U f +
      arithmeticFunctionHighCutoff U f = f := by
  unfold arithmeticFunctionHighCutoff
  abel
theorem arithmeticFunctionLowCutoff_mul_zeta_apply
    (V : ℝ) (f : ArithmeticFunction ℝ) (k : ℕ) :
    (arithmeticFunctionLowCutoff V f *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k =
      ∑ d ∈ k.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ V), f d := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  simp only [arithmeticFunctionLowCutoff, ArithmeticFunction.coe_mk,
    Finset.sum_filter]
theorem moebiusLowCutoff_mul_zeta_apply_of_le
    {V : ℝ} {k : ℕ} (hk : (k : ℝ) ≤ V) :
    (arithmeticFunctionLowCutoff V
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k =
      (1 : ArithmeticFunction ℝ) k := by
  by_cases hk0 : k = 0
  · subst k
    simp [arithmeticFunctionLowCutoff]
  calc
    (arithmeticFunctionLowCutoff V
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k =
        ∑ d ∈ k.divisors,
          arithmeticFunctionLowCutoff V
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d :=
      ArithmeticFunction.coe_mul_zeta_apply
    _ = ∑ d ∈ k.divisors,
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d := by
      apply Finset.sum_congr rfl
      intro d hd
      apply arithmeticFunctionLowCutoff_apply_of_le
      exact (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0)
        (Nat.mem_divisors.mp hd).1)).trans hk
    _ = ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k :=
      ArithmeticFunction.coe_mul_zeta_apply.symm
    _ = (1 : ArithmeticFunction ℝ) k := by
      rw [ArithmeticFunction.coe_moebius_mul_coe_zeta]
theorem vaughanConvolutionIdentity (U V : ℝ) :
    arithmeticFunctionLowCutoff U ArithmeticFunction.vonMangoldt +
        arithmeticFunctionLowCutoff V
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
            ArithmeticFunction.log -
        arithmeticFunctionLowCutoff U ArithmeticFunction.vonMangoldt *
          arithmeticFunctionLowCutoff V
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
              (ArithmeticFunction.zeta : ArithmeticFunction ℝ) +
      (arithmeticFunctionHighCutoff U ArithmeticFunction.vonMangoldt -
        arithmeticFunctionHighCutoff U ArithmeticFunction.vonMangoldt *
          arithmeticFunctionLowCutoff V
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
              (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) =
      ArithmeticFunction.vonMangoldt := by
  rw [← ArithmeticFunction.vonMangoldt_mul_zeta]
  unfold arithmeticFunctionHighCutoff
  ring
end
end BoundedGaps.Maynard
end ImportedBV25
section ImportedBV26
namespace BoundedGaps.Maynard
open scoped ArithmeticFunction ArithmeticFunction.Moebius
  ArithmeticFunction.zeta BigOperators
noncomputable section
theorem one_sub_moebiusLowCutoff_mul_zeta_apply
    {V : ℝ} (hV : 1 ≤ V) (k : ℕ) :
    (((1 : ArithmeticFunction ℝ) -
        arithmeticFunctionLowCutoff V
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k =
      if V < (k : ℝ) then
        -∑ d ∈ k.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ V),
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d
      else 0) := by
  change (1 : ArithmeticFunction ℝ) k -
      (arithmeticFunctionLowCutoff V
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k = _
  by_cases hk : (k : ℝ) ≤ V
  · rw [moebiusLowCutoff_mul_zeta_apply_of_le hk]
    simp [not_lt_of_ge hk]
  · have hk' : V < (k : ℝ) := lt_of_not_ge hk
    have hk1 : k ≠ 1 := by
      intro hk1
      subst k
      norm_num at hk'
      exact (not_lt_of_ge hV) hk'
    rw [ArithmeticFunction.one_apply_ne hk1,
      arithmeticFunctionLowCutoff_mul_zeta_apply, zero_sub, if_pos hk']
theorem vaughanLambdaThree_apply
    {U V : ℝ} (_hU : 1 ≤ U) (_hV : 1 ≤ V) (n : ℕ) :
    (-(arithmeticFunctionLowCutoff U ArithmeticFunction.vonMangoldt *
        arithmeticFunctionLowCutoff V
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) n =
      -∑ tr ∈ n.divisorsAntidiagonal,
        ∑ md ∈ tr.1.divisorsAntidiagonal.filter
          (fun md : ℕ × ℕ ↦
            (md.1 : ℝ) ≤ U ∧ (md.2 : ℝ) ≤ V),
          ArithmeticFunction.vonMangoldt md.1 *
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) md.2 := by
  rw [ArithmeticFunction.neg_apply, ArithmeticFunction.mul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro tr htr
  have hmem := Nat.mem_divisorsAntidiagonal.mp htr
  have htr2 : tr.2 ≠ 0 := by
    apply right_ne_zero_of_mul
    rw [hmem.1]
    exact hmem.2
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
    if_neg htr2, Nat.cast_one, mul_one, ArithmeticFunction.mul_apply]
  simp only [Finset.sum_filter, arithmeticFunctionLowCutoff,
    ArithmeticFunction.coe_mk]
  apply Finset.sum_congr rfl
  intro md _hmd
  by_cases hm : (md.1 : ℝ) ≤ U
  · by_cases hd : (md.2 : ℝ) ≤ V
    · simp [hm, hd]
    · simp [hm, hd]
  · simp [hm]
theorem vaughanLambdaFour_apply
    {U V : ℝ} (_hU : 1 ≤ U) (hV : 1 ≤ V) (n : ℕ) :
    (arithmeticFunctionHighCutoff U ArithmeticFunction.vonMangoldt -
        arithmeticFunctionHighCutoff U ArithmeticFunction.vonMangoldt *
          arithmeticFunctionLowCutoff V
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n =
      -∑ mk ∈ n.divisorsAntidiagonal.filter
        (fun mk : ℕ × ℕ ↦
          U < (mk.1 : ℝ) ∧ V < (mk.2 : ℝ)),
        ArithmeticFunction.vonMangoldt mk.1 *
          ∑ d ∈ mk.2.divisors.filter
            (fun d : ℕ ↦ (d : ℝ) ≤ V),
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d := by
  let H := arithmeticFunctionHighCutoff U ArithmeticFunction.vonMangoldt
  let M := arithmeticFunctionLowCutoff V
    (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  let Z := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hrearrange : H - H * M * Z = H * (1 - M * Z) := by ring
  change (H - H * M * Z) n = _
  rw [hrearrange, ArithmeticFunction.mul_apply,
    ← Finset.sum_neg_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro mk _hmk
  change H mk.1 * ((1 : ArithmeticFunction ℝ) - M * Z) mk.2 = _
  rw [show ((1 : ArithmeticFunction ℝ) - M * Z) mk.2 =
      if V < (mk.2 : ℝ) then
        -∑ d ∈ mk.2.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ V),
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d
      else 0 by exact one_sub_moebiusLowCutoff_mul_zeta_apply hV mk.2]
  by_cases hm : U < (mk.1 : ℝ)
  · change arithmeticFunctionHighCutoff U
        ArithmeticFunction.vonMangoldt mk.1 * _ = _
    rw [arithmeticFunctionHighCutoff_apply_of_lt hm]
    by_cases hk : V < (mk.2 : ℝ)
    · simp [hm, hk]
    · simp [hm, hk]
  · have hmle : (mk.1 : ℝ) ≤ U := le_of_not_gt hm
    change arithmeticFunctionHighCutoff U
        ArithmeticFunction.vonMangoldt mk.1 * _ = _
    rw [arithmeticFunctionHighCutoff_apply_of_le hmle]
    simp [hm]
end
end BoundedGaps.Maynard
end ImportedBV26
section ImportedBV27
namespace BoundedGaps.Maynard
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable section
theorem vaughanLambdaTwo_apply (V : ℝ) (n : ℕ) :
    (arithmeticFunctionLowCutoff V
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        ArithmeticFunction.log) n =
      ∑ hd ∈ n.divisorsAntidiagonal.filter
        (fun hd : ℕ × ℕ ↦ (hd.2 : ℝ) ≤ V),
        (ArithmeticFunction.moebius hd.2 : ℝ) * Real.log hd.1 := by
  rw [show arithmeticFunctionLowCutoff V
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          ArithmeticFunction.log =
      ArithmeticFunction.log *
        arithmeticFunctionLowCutoff V
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) by
    rw [mul_comm], ArithmeticFunction.mul_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro hd _hhd
  by_cases hdV : (hd.2 : ℝ) ≤ V
  · simp [arithmeticFunctionLowCutoff, hdV, mul_comm]
  · simp [arithmeticFunctionLowCutoff, hdV]
noncomputable def vaughanTwistedSumOne
    (U : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 y).filter (fun n : ℕ ↦ (n : ℝ) ≤ U),
    χ n * (ArithmeticFunction.vonMangoldt n : ℂ)
noncomputable def vaughanTwistedSumTwo
    (V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 y,
    χ n *
      ((∑ hd ∈ n.divisorsAntidiagonal.filter
          (fun hd : ℕ × ℕ ↦ (hd.2 : ℝ) ≤ V),
          (ArithmeticFunction.moebius hd.2 : ℝ) * Real.log hd.1 : ℝ) : ℂ)
noncomputable def vaughanTwistedSumThree
    (U V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 y,
    χ n *
      ((-∑ tr ∈ n.divisorsAntidiagonal,
          ∑ md ∈ tr.1.divisorsAntidiagonal.filter
            (fun md : ℕ × ℕ ↦
              (md.1 : ℝ) ≤ U ∧ (md.2 : ℝ) ≤ V),
            ArithmeticFunction.vonMangoldt md.1 *
              (ArithmeticFunction.moebius : ArithmeticFunction ℝ) md.2 : ℝ) : ℂ)
noncomputable def vaughanTwistedSumFour
    (U V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 y,
    χ n *
      ((-∑ mk ∈ n.divisorsAntidiagonal.filter
          (fun mk : ℕ × ℕ ↦
            U < (mk.1 : ℝ) ∧ V < (mk.2 : ℝ)),
          ArithmeticFunction.vonMangoldt mk.1 *
            ∑ d ∈ mk.2.divisors.filter
              (fun d : ℕ ↦ (d : ℝ) ≤ V),
              (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d : ℝ) : ℂ)
theorem twistedChebyshevSum_eq_vaughanTwistedSums
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    twistedChebyshevSum y q χ =
      vaughanTwistedSumOne U y q χ +
      vaughanTwistedSumTwo V y q χ +
      vaughanTwistedSumThree U V y q χ +
      vaughanTwistedSumFour U V y q χ := by
  unfold twistedChebyshevSum vaughanTwistedSumOne
    vaughanTwistedSumTwo vaughanTwistedSumThree vaughanTwistedSumFour
  rw [Finset.sum_filter]
  simp_rw [← vaughanLambdaTwo_apply,
    ← vaughanLambdaThree_apply hU hV,
    ← vaughanLambdaFour_apply hU hV]
  have hS1 :
      (∑ n ∈ Finset.Icc 1 y,
        if (n : ℝ) ≤ U then
          χ n * (ArithmeticFunction.vonMangoldt n : ℂ)
        else 0) =
      ∑ n ∈ Finset.Icc 1 y,
        χ n *
          (arithmeticFunctionLowCutoff U
            ArithmeticFunction.vonMangoldt n : ℂ) := by
    apply Finset.sum_congr rfl
    intro n _hn
    by_cases hnU : (n : ℝ) ≤ U
    · rw [if_pos hnU, arithmeticFunctionLowCutoff_apply_of_le hnU]
    · rw [if_neg hnU,
        arithmeticFunctionLowCutoff_apply_of_lt (lt_of_not_ge hnU)]
      simp
  rw [hS1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _hn
  rw [← mul_add, ← mul_add, ← mul_add]
  congr 1
  rw [← Complex.ofReal_add, ← Complex.ofReal_add,
    ← Complex.ofReal_add]
  simpa only [sub_eq_add_neg, ArithmeticFunction.add_apply,
    ArithmeticFunction.neg_apply] using
    (congrArg (fun f : ArithmeticFunction ℝ ↦ (f n : ℂ))
      (vaughanConvolutionIdentity U V)).symm
end
end BoundedGaps.Maynard
end ImportedBV27
section ImportedBV28
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
def vaughanSecondTermIndices (V : ℝ) (y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 y).filter (fun d : ℕ ↦ (d : ℝ) ≤ V)
private def bv28_vaughanSecondTermFactorPairs (y : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ioc 0 y ×ˢ Finset.Ioc 0 y).filter
    (fun p ↦ p.1 * p.2 ≤ y)
private theorem bv28_sum_divisorsAntidiagonal_up_to_eq_sum_secondTermFactorPairs
    {y : ℕ} {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) :
    (∑ n ∈ Finset.Ioc 0 y,
      ∑ p ∈ n.divisorsAntidiagonal, f p.1 p.2) =
      ∑ p ∈ bv28_vaughanSecondTermFactorPairs y, f p.1 p.2 := by
  let T : Finset ℕ := Finset.Ioc 0 y
  let g : ℕ × ℕ → ℕ := fun p ↦ p.1 * p.2
  have hmaps : ∀ p ∈ bv28_vaughanSecondTermFactorPairs y, g p ∈ T := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp, hprod⟩
    rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
    rw [Finset.mem_Ioc] at hp₁ hp₂
    exact Finset.mem_Ioc.mpr ⟨Nat.mul_pos hp₁.1 hp₂.1, hprod⟩
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := bv28_vaughanSecondTermFactorPairs y) (t := T) hmaps
    (fun p ↦ f p.1 p.2)
  rw [← hfiber]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le (N := y)]
  · apply Finset.sum_congr
    · ext p
      simp only [bv28_vaughanSecondTermFactorPairs, g, Finset.mem_filter]
      constructor
      · rintro ⟨hp, hprod⟩
        exact ⟨⟨hp, hprod.le.trans (Finset.mem_Ioc.mp hn).2⟩, hprod⟩
      · rintro ⟨⟨hp, _⟩, hprod⟩
        exact ⟨hp, hprod⟩
    · intro p _
      rfl
  · exact (Finset.mem_Ioc.mp hn).1.ne'
  · exact (Finset.mem_Ioc.mp hn).2
private theorem bv28_mem_secondTermFactorPairs_filter_iff
    {V : ℝ} {y : ℕ} (p : ℕ × ℕ) :
    p ∈ (bv28_vaughanSecondTermFactorPairs y).filter
        (fun p ↦ (p.2 : ℝ) ≤ V) ↔
      p.2 ∈ vaughanSecondTermIndices V y ∧
        p.1 ∈ Finset.Icc 1 (y / p.2) := by
  constructor
  · intro hp
    rcases Finset.mem_filter.mp hp with ⟨hp, hpV⟩
    rcases Finset.mem_filter.mp hp with ⟨hp, hprod⟩
    rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
    rw [Finset.mem_Ioc] at hp₁ hp₂
    exact ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp₂.1, hp₂.2⟩, hpV⟩,
      Finset.mem_Icc.mpr ⟨hp₁.1,
        (Nat.le_div_iff_mul_le hp₂.1).mpr hprod⟩⟩
  · rintro ⟨hd, hh⟩
    rcases Finset.mem_filter.mp hd with ⟨hd, hdV⟩
    rw [Finset.mem_Icc] at hd hh
    have hprod : p.1 * p.2 ≤ y :=
      (Nat.le_div_iff_mul_le hd.1).mp hh.2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Ioc.mpr
              ⟨hh.1, hh.2.trans (Nat.div_le_self y p.2)⟩,
            Finset.mem_Ioc.mpr hd⟩,
          hprod⟩,
        hdV⟩
theorem vaughanTwistedSumTwo_eq_divisorLogSums
    (V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    vaughanTwistedSumTwo V y q χ =
      ∑ d ∈ vaughanSecondTermIndices V y,
        ((ArithmeticFunction.moebius d : ℝ) : ℂ) * χ d *
          ∑ h ∈ Finset.Icc 1 (y / d),
            χ h * (Real.log h : ℂ) := by
  unfold vaughanTwistedSumTwo
  rw [show Finset.Icc 1 y = Finset.Ioc 0 y by
    simpa using Finset.Icc_succ_left_eq_Ioc 0 y]
  simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  calc
    (∑ n ∈ Finset.Ioc 0 y,
        ∑ p ∈ n.divisorsAntidiagonal.filter
            (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ≤ V),
          χ n *
            (((ArithmeticFunction.moebius p.2 : ℝ) : ℂ) *
              (Real.log p.1 : ℂ))) =
        ∑ n ∈ Finset.Ioc 0 y,
          ∑ p ∈ n.divisorsAntidiagonal,
            if (p.2 : ℝ) ≤ V then
              χ (p.1 * p.2) *
                (((ArithmeticFunction.moebius p.2 : ℝ) : ℂ) *
                  (Real.log p.1 : ℂ))
            else 0 := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1]
      simp only [Nat.cast_mul]
    _ = ∑ p ∈ bv28_vaughanSecondTermFactorPairs y,
          if (p.2 : ℝ) ≤ V then
            χ (p.1 * p.2) *
              (((ArithmeticFunction.moebius p.2 : ℝ) : ℂ) *
                (Real.log p.1 : ℂ))
          else 0 :=
      bv28_sum_divisorsAntidiagonal_up_to_eq_sum_secondTermFactorPairs
        (fun h d ↦ if (d : ℝ) ≤ V then
          χ (h * d) *
            (((ArithmeticFunction.moebius d : ℝ) : ℂ) *
              (Real.log h : ℂ))
          else 0)
    _ = ∑ p ∈ (bv28_vaughanSecondTermFactorPairs y).filter
            (fun p ↦ (p.2 : ℝ) ≤ V),
          ((ArithmeticFunction.moebius p.2 : ℝ) : ℂ) * χ p.2 *
            (χ p.1 * (Real.log p.1 : ℂ)) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _hp
      by_cases hpV : (p.2 : ℝ) ≤ V
      · rw [if_pos hpV, if_pos hpV, map_mul]
        ring
      · rw [if_neg hpV, if_neg hpV]
    _ = ∑ d ∈ vaughanSecondTermIndices V y,
          ∑ h ∈ Finset.Icc 1 (y / d),
            ((ArithmeticFunction.moebius d : ℝ) : ℂ) * χ d *
              (χ h * (Real.log h : ℂ)) := by
      exact Finset.sum_finset_product_right'
        ((bv28_vaughanSecondTermFactorPairs y).filter
          (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ≤ V))
        (vaughanSecondTermIndices V y)
        (fun d ↦ Finset.Icc 1 (y / d))
        bv28_mem_secondTermFactorPairs_filter_iff
        (f := fun h d ↦
          ((ArithmeticFunction.moebius d : ℝ) : ℂ) * χ d *
            (χ h * (Real.log h : ℂ)))
theorem card_vaughanSecondTermIndices_le_cutoff
    {V : ℝ} (hV : 1 ≤ V) (y : ℕ) :
    ((vaughanSecondTermIndices V y).card : ℝ) ≤ V := by
  have hsubset : vaughanSecondTermIndices V y ⊆ Finset.Icc 1 ⌊V⌋₊ := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdy, hdV⟩
    exact Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hdy).1, Nat.le_floor hdV⟩
  have hcard := Finset.card_le_card hsubset
  calc
    ((vaughanSecondTermIndices V y).card : ℝ) ≤
        ((Finset.Icc 1 ⌊V⌋₊).card : ℝ) := by exact_mod_cast hcard
    _ = (⌊V⌋₊ : ℝ) := by simp [Nat.card_Icc]
    _ ≤ V := Nat.floor_le (zero_le_one.trans hV)
end
end BoundedGaps.Maynard
end ImportedBV28
section ImportedBV29
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
noncomputable def dirichletCharacterIntervalSum
    (a b q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ h ∈ Finset.Icc a b, χ h
noncomputable def dirichletCharacterSuffixMaximum
    (x b q : ℕ) (χ : DirichletCharacter ℂ q) : ℝ :=
  if hx : 1 ≤ x then
    (Finset.Icc 1 x).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
      (fun a ↦ ‖dirichletCharacterIntervalSum a b q χ‖)
  else 0
private theorem bv29_sum_log_sub_log_natPred_Icc (H : ℕ) :
    (∑ a ∈ Finset.Icc 2 H,
      (Real.log a - Real.log ((a - 1 : ℕ) : ℝ))) = Real.log H := by
  induction H with
  | zero => simp
  | succ H ih =>
      by_cases hH : 2 ≤ H + 1
      · rw [Finset.sum_Icc_succ_top hH, ih]
        have hpred : H + 1 - 1 = H := by omega
        rw [hpred]
        ring
      · have hzero : H = 0 := by omega
        subst H
        simp
theorem sum_character_mul_log_eq_sum_logIncrement_mul_suffixes
    (H q : ℕ) (χ : DirichletCharacter ℂ q) :
    (∑ h ∈ Finset.Icc 1 H, χ h * (Real.log h : ℂ)) =
      ∑ a ∈ Finset.Icc 2 H,
        ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          dirichletCharacterIntervalSum a H q χ := by
  have htail (a : ℕ) (ha : a ∈ Finset.Icc 2 H) :
      dirichletCharacterIntervalSum a H q χ =
        ∑ h ∈ Finset.Icc 1 H, if a ≤ h then χ h else 0 := by
    have hfinset :
        Finset.Icc a H =
          (Finset.Icc 1 H).filter (fun h : ℕ ↦ a ≤ h) := by
      have haBounds := Finset.mem_Icc.mp ha
      ext h
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    rw [dirichletCharacterIntervalSum, hfinset, Finset.sum_filter]
  symm
  calc
    (∑ a ∈ Finset.Icc 2 H,
        ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          dirichletCharacterIntervalSum a H q χ) =
        ∑ a ∈ Finset.Icc 2 H,
          ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            ∑ h ∈ Finset.Icc 1 H, if a ≤ h then χ h else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [htail a ha]
    _ = ∑ h ∈ Finset.Icc 1 H,
        ∑ a ∈ Finset.Icc 2 H,
          ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            (if a ≤ h then χ h else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ h ∈ Finset.Icc 1 H, χ h * (Real.log h : ℂ) := by
      apply Finset.sum_congr rfl
      intro h hh
      have hfilter :
          (Finset.Icc 2 H).filter (fun a : ℕ ↦ a ≤ h) =
            Finset.Icc 2 h := by
        have hhBounds := Finset.mem_Icc.mp hh
        ext a
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      have hsumCast :
          (∑ a ∈ Finset.Icc 2 h,
            ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ)) =
              (Real.log h : ℂ) :=
        by
          rw [← Complex.ofReal_sum]
          exact congrArg (fun r : ℝ ↦ (r : ℂ))
            (bv29_sum_log_sub_log_natPred_Icc h)
      calc
        (∑ a ∈ Finset.Icc 2 H,
            ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
              (if a ≤ h then χ h else 0)) =
            (∑ a ∈ Finset.Icc 2 H,
              if a ≤ h then
                ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ)
              else 0) * χ h := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _ha
          split_ifs <;> simp
        _ = (∑ a ∈ Finset.Icc 2 h,
              ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ)) * χ h := by
          rw [← Finset.sum_filter, hfilter]
        _ = χ h * (Real.log h : ℂ) := by
          rw [hsumCast]
          exact mul_comm _ _
theorem norm_dirichletCharacterIntervalSum_le_suffixMaximum
    {a x b q : ℕ} (ha : a ∈ Finset.Icc 1 x)
    (χ : DirichletCharacter ℂ q) :
    ‖dirichletCharacterIntervalSum a b q χ‖ ≤
      dirichletCharacterSuffixMaximum x b q χ := by
  unfold dirichletCharacterSuffixMaximum
  split_ifs with hx
  · exact Finset.le_sup' (fun c ↦ ‖dirichletCharacterIntervalSum c b q χ‖) ha
  · exact False.elim
      (hx ((Finset.mem_Icc.mp ha).1.trans (Finset.mem_Icc.mp ha).2))
theorem norm_sum_character_mul_log_le_log_mul_suffixMaximum
    {H x q : ℕ} (hH : H ≤ x) (hx : 1 ≤ x)
    (χ : DirichletCharacter ℂ q) :
    ‖∑ h ∈ Finset.Icc 1 H, χ h * (Real.log h : ℂ)‖ ≤
      Real.log x * dirichletCharacterSuffixMaximum x H q χ := by
  rw [sum_character_mul_log_eq_sum_logIncrement_mul_suffixes]
  have hmaxNonneg :
      0 ≤ dirichletCharacterSuffixMaximum x H q χ :=
    (norm_nonneg (dirichletCharacterIntervalSum 1 H q χ)).trans
      (norm_dirichletCharacterIntervalSum_le_suffixMaximum
        (Finset.mem_Icc.mpr ⟨le_rfl, hx⟩) χ)
  calc
    ‖∑ a ∈ Finset.Icc 2 H,
        ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          dirichletCharacterIntervalSum a H q χ‖ ≤
        ∑ a ∈ Finset.Icc 2 H,
          ‖((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            dirichletCharacterIntervalSum a H q χ‖ :=
      norm_sum_le _ _
    _ ≤ ∑ a ∈ Finset.Icc 2 H,
        (Real.log a - Real.log ((a - 1 : ℕ) : ℝ)) *
          dirichletCharacterSuffixMaximum x H q χ := by
      apply Finset.sum_le_sum
      intro a ha
      have haBounds := Finset.mem_Icc.mp ha
      have hpredPos : 0 < ((a - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < a - 1 by omega)
      have hpredLe : ((a - 1 : ℕ) : ℝ) ≤ (a : ℝ) := by
        exact_mod_cast Nat.sub_le a 1
      have hdelta :
          0 ≤ Real.log a - Real.log ((a - 1 : ℕ) : ℝ) :=
        sub_nonneg.mpr (Real.log_le_log hpredPos hpredLe)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdelta]
      gcongr
      exact norm_dirichletCharacterIntervalSum_le_suffixMaximum
        (Finset.mem_Icc.mpr ⟨by omega, haBounds.2.trans hH⟩) χ
    _ = Real.log H * dirichletCharacterSuffixMaximum x H q χ := by
      rw [← Finset.sum_mul, bv29_sum_log_sub_log_natPred_Icc]
    _ ≤ Real.log x * dirichletCharacterSuffixMaximum x H q χ := by
      by_cases hHzero : H = 0
      · subst H
        simp only [Nat.cast_zero, Real.log_zero, zero_mul]
        exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hx)) hmaxNonneg
      · apply mul_le_mul_of_nonneg_right _ hmaxNonneg
        exact Real.log_le_log
          (by exact_mod_cast (Nat.pos_of_ne_zero hHzero))
          (by exact_mod_cast hH)
theorem norm_vaughanTwistedSumTwo_le_log_mul_sum_suffixMaximum
    {V : ℝ} {y q : ℕ} (hy : 1 ≤ y)
    (χ : DirichletCharacter ℂ q) :
    ‖vaughanTwistedSumTwo V y q χ‖ ≤
      Real.log y *
        ∑ d ∈ vaughanSecondTermIndices V y,
          dirichletCharacterSuffixMaximum y (y / d) q χ := by
  rw [vaughanTwistedSumTwo_eq_divisorLogSums]
  calc
    ‖∑ d ∈ vaughanSecondTermIndices V y,
        ((ArithmeticFunction.moebius d : ℝ) : ℂ) * χ d *
          ∑ h ∈ Finset.Icc 1 (y / d),
            χ h * (Real.log h : ℂ)‖ ≤
        ∑ d ∈ vaughanSecondTermIndices V y,
          ‖((ArithmeticFunction.moebius d : ℝ) : ℂ) * χ d *
            ∑ h ∈ Finset.Icc 1 (y / d),
              χ h * (Real.log h : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ d ∈ vaughanSecondTermIndices V y,
        Real.log y *
          dirichletCharacterSuffixMaximum y (y / d) q χ := by
      apply Finset.sum_le_sum
      intro d hd
      have hmuInt := ArithmeticFunction.abs_moebius_le_one (n := d)
      have hmu : ‖((ArithmeticFunction.moebius d : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact_mod_cast hmuInt
      have hinner :=
        norm_sum_character_mul_log_le_log_mul_suffixMaximum
          (H := y / d) (x := y) (Nat.div_le_self y d) hy χ
      calc
        ‖((ArithmeticFunction.moebius d : ℝ) : ℂ) * χ d *
            ∑ h ∈ Finset.Icc 1 (y / d),
              χ h * (Real.log h : ℂ)‖ =
            ‖((ArithmeticFunction.moebius d : ℝ) : ℂ)‖ * ‖χ d‖ *
              ‖∑ h ∈ Finset.Icc 1 (y / d),
                χ h * (Real.log h : ℂ)‖ := by rw [norm_mul, norm_mul]
        _ ≤ 1 * 1 *
              ‖∑ h ∈ Finset.Icc 1 (y / d),
                χ h * (Real.log h : ℂ)‖ := by
            gcongr
            exact χ.norm_le_one d
        _ ≤ Real.log y *
              dirichletCharacterSuffixMaximum y (y / d) q χ := by
            simpa using hinner
    _ = Real.log y *
        ∑ d ∈ vaughanSecondTermIndices V y,
          dirichletCharacterSuffixMaximum y (y / d) q χ := by
      rw [Finset.mul_sum]
theorem norm_vaughanTwistedSumTwo_le_card_mul_of_intervalBound
    {V C : ℝ} {y q : ℕ} (hy : 1 ≤ y)
    (χ : DirichletCharacter ℂ q)
    (hinterval :
      ∀ d ∈ vaughanSecondTermIndices V y,
        ∀ a ∈ Finset.Icc 1 y,
          ‖dirichletCharacterIntervalSum a (y / d) q χ‖ ≤ C) :
    ‖vaughanTwistedSumTwo V y q χ‖ ≤
      Real.log y * ((vaughanSecondTermIndices V y).card : ℝ) * C := by
  have hlog : 0 ≤ Real.log y := Real.log_nonneg (by exact_mod_cast hy)
  have hmax (d : ℕ) (hd : d ∈ vaughanSecondTermIndices V y) :
      dirichletCharacterSuffixMaximum y (y / d) q χ ≤ C := by
    rw [dirichletCharacterSuffixMaximum, dif_pos hy]
    apply Finset.sup'_le
    intro a ha
    exact hinterval d hd a ha
  calc
    ‖vaughanTwistedSumTwo V y q χ‖ ≤
        Real.log y *
          ∑ d ∈ vaughanSecondTermIndices V y,
            dirichletCharacterSuffixMaximum y (y / d) q χ :=
      norm_vaughanTwistedSumTwo_le_log_mul_sum_suffixMaximum hy χ
    _ ≤ Real.log y *
        ∑ _d ∈ vaughanSecondTermIndices V y, C := by
      gcongr with d hd
      exact hmax d hd
    _ = Real.log y * ((vaughanSecondTermIndices V y).card : ℝ) * C := by
      simp [mul_assoc]
theorem norm_vaughanTwistedSumTwo_le_cutoff_mul_of_intervalBound
    {V C : ℝ} {y q : ℕ} (hV : 1 ≤ V) (hy : 1 ≤ y)
    (hC : 0 ≤ C) (χ : DirichletCharacter ℂ q)
    (hinterval :
      ∀ d ∈ vaughanSecondTermIndices V y,
        ∀ a ∈ Finset.Icc 1 y,
          ‖dirichletCharacterIntervalSum a (y / d) q χ‖ ≤ C) :
    ‖vaughanTwistedSumTwo V y q χ‖ ≤ V * Real.log y * C := by
  have hcard := norm_vaughanTwistedSumTwo_le_card_mul_of_intervalBound
    hy χ hinterval
  have hlog : 0 ≤ Real.log y := Real.log_nonneg (by exact_mod_cast hy)
  have hcardCut := card_vaughanSecondTermIndices_le_cutoff hV y
  calc
    ‖vaughanTwistedSumTwo V y q χ‖ ≤
        Real.log y * ((vaughanSecondTermIndices V y).card : ℝ) * C := hcard
    _ ≤ Real.log y * V * C := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcardCut hlog) hC
    _ = V * Real.log y * C := by ring
end
end BoundedGaps.Maynard
end ImportedBV29
section ImportedBV30
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
theorem sum_inv_vaughanSecondTermIndices_le_one_add_log
    {V : ℝ} (hV : 1 ≤ V) (y : ℕ) :
    (∑ d ∈ vaughanSecondTermIndices V y, ((d : ℝ))⁻¹) ≤
      1 + Real.log V := by
  have hsubset :
      vaughanSecondTermIndices V y ⊆ Finset.Icc 1 ⌊V⌋₊ := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdy, hdV⟩
    exact Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hdy).1, Nat.le_floor hdV⟩
  calc
    (∑ d ∈ vaughanSecondTermIndices V y, ((d : ℝ))⁻¹) ≤
        ∑ d ∈ Finset.Icc 1 ⌊V⌋₊, ((d : ℝ))⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro d _hd _hnot
      positivity
    _ = ((harmonic ⌊V⌋₊ : ℚ) : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ 1 + Real.log V := harmonic_floor_le_one_add_log V hV
private theorem bv30_norm_dirichletCharacterIntervalSum_level_one_le_upper
    {a b : ℕ} (ha : 1 ≤ a) (chi : DirichletCharacter ℂ 1) :
    ‖dirichletCharacterIntervalSum a b 1 chi‖ ≤ (b : ℝ) := by
  rw [dirichletCharacterIntervalSum]
  calc
    ‖∑ n ∈ Finset.Icc a b, chi n‖ ≤
        ∑ n ∈ Finset.Icc a b, ‖chi n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc a b, (1 : ℝ) := by
      gcongr with n _hn
      exact chi.norm_le_one n
    _ = ((Finset.Icc a b).card : ℝ) := by simp
    _ ≤ (b : ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (show b + 1 - a ≤ b by omega)
theorem norm_vaughanTwistedSumTwo_level_one_le_endpoint_mul_log_mul_one_add_log
    {V : ℝ} {y : ℕ} (hV : 1 ≤ V) (hy : 1 ≤ y)
    (chi : DirichletCharacter ℂ 1) :
    ‖vaughanTwistedSumTwo V y 1 chi‖ ≤
      (y : ℝ) * Real.log (y : ℝ) * (1 + Real.log V) := by
  have hlogy : 0 ≤ Real.log (y : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hy)
  have hsuffix (d : ℕ) (hd : d ∈ vaughanSecondTermIndices V y) :
      dirichletCharacterSuffixMaximum y (y / d) 1 chi ≤
        (y : ℝ) * ((d : ℝ))⁻¹ := by
    have hmax :
        dirichletCharacterSuffixMaximum y (y / d) 1 chi ≤
          ((y / d : ℕ) : ℝ) := by
      rw [dirichletCharacterSuffixMaximum, dif_pos hy]
      apply Finset.sup'_le
      intro a ha
      exact bv30_norm_dirichletCharacterIntervalSum_level_one_le_upper
        (Finset.mem_Icc.mp ha).1 chi
    calc
      dirichletCharacterSuffixMaximum y (y / d) 1 chi ≤
          ((y / d : ℕ) : ℝ) := hmax
      _ ≤ (y : ℝ) / (d : ℝ) := Nat.cast_div_le
      _ = (y : ℝ) * ((d : ℝ))⁻¹ := by rw [div_eq_mul_inv]
  calc
    ‖vaughanTwistedSumTwo V y 1 chi‖ ≤
        Real.log (y : ℝ) *
          ∑ d ∈ vaughanSecondTermIndices V y,
            dirichletCharacterSuffixMaximum y (y / d) 1 chi :=
      norm_vaughanTwistedSumTwo_le_log_mul_sum_suffixMaximum hy chi
    _ ≤ Real.log (y : ℝ) *
        ∑ d ∈ vaughanSecondTermIndices V y,
          (y : ℝ) * ((d : ℝ))⁻¹ := by
      gcongr with d hd
      exact hsuffix d hd
    _ = (y : ℝ) * Real.log (y : ℝ) *
        ∑ d ∈ vaughanSecondTermIndices V y, ((d : ℝ))⁻¹ := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ (y : ℝ) * Real.log (y : ℝ) * (1 + Real.log V) := by
      gcongr
      exact sum_inv_vaughanSecondTermIndices_le_one_add_log hV y
theorem norm_vaughanTwistedSumTwo_level_one_lt_endpoint_mul_log_sq
    {V : ℝ} {x y : ℕ}
    (hx : 4 ≤ x) (hV : 1 ≤ V) (hyx : y ≤ x)
    (chi : DirichletCharacter ℂ 1) :
    ‖vaughanTwistedSumTwo V y 1 chi‖ <
      (x : ℝ) * (Real.log ((x : ℝ) * V)) ^ 2 := by
  have hxpos : (0 : ℝ) < x := by
    exact_mod_cast (show 0 < x by omega)
  have hxone : (1 : ℝ) < x := by
    exact_mod_cast (show 1 < x by omega)
  have hVpos : (0 : ℝ) < V := zero_lt_one.trans_le hV
  have hlogV : 0 ≤ Real.log V := Real.log_nonneg hV
  have hlogTwo : (2 / 3 : ℝ) < Real.log 2 := by
    convert Real.lt_log_one_add_of_pos (x := (1 : ℝ)) (by norm_num) using 1 <;>
      norm_num
  have hlogFour : (4 / 3 : ℝ) < Real.log 4 := by
    calc
      (4 / 3 : ℝ) = 2 * (2 / 3) := by ring
      _ < 2 * Real.log 2 := by nlinarith
      _ = Real.log 4 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num,
          Real.log_mul (by norm_num) (by norm_num)]
        ring
  have hlogFourLe : Real.log (4 : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hx)
  have hlogx : 1 < Real.log (x : ℝ) := by linarith
  have hlogStrict :
      Real.log (x : ℝ) * (1 + Real.log V) <
        (Real.log ((x : ℝ) * V)) ^ 2 := by
    rw [Real.log_mul hxpos.ne' hVpos.ne']
    nlinarith [mul_pos (zero_lt_one.trans hlogx) (sub_pos.mpr hlogx),
      sq_nonneg (Real.log V)]
  by_cases hyzero : y = 0
  · subst y
    rw [vaughanTwistedSumTwo_eq_divisorLogSums]
    simp [vaughanSecondTermIndices]
    have hxle : (x : ℝ) ≤ (x : ℝ) * V := by nlinarith
    exact mul_pos hxpos
      (sq_pos_of_pos (Real.log_pos (hxone.trans_le hxle)))
  · have hy : 1 ≤ y := Nat.one_le_iff_ne_zero.mpr hyzero
    have hyReal : (y : ℝ) ≤ x := by exact_mod_cast hyx
    have hypos : (0 : ℝ) < y := by
      exact_mod_cast (show 0 < y by omega)
    have hlogy : 0 ≤ Real.log (y : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hy)
    have hlogyx : Real.log (y : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log hypos hyReal
    have hprefix :
        (y : ℝ) * Real.log (y : ℝ) * (1 + Real.log V) ≤
          (x : ℝ) * Real.log (x : ℝ) * (1 + Real.log V) := by
      have hylog :
          (y : ℝ) * Real.log (y : ℝ) ≤
            (x : ℝ) * Real.log (x : ℝ) :=
        mul_le_mul hyReal hlogyx hlogy (le_of_lt hxpos)
      exact mul_le_mul_of_nonneg_right hylog (by linarith)
    calc
      ‖vaughanTwistedSumTwo V y 1 chi‖ ≤
          (y : ℝ) * Real.log (y : ℝ) * (1 + Real.log V) :=
        norm_vaughanTwistedSumTwo_level_one_le_endpoint_mul_log_mul_one_add_log
          hV hy chi
      _ ≤ (x : ℝ) * Real.log (x : ℝ) * (1 + Real.log V) :=
        hprefix
      _ < (x : ℝ) * (Real.log ((x : ℝ) * V)) ^ 2 := by
        simpa only [mul_assoc] using mul_lt_mul_of_pos_left hlogStrict hxpos
end
end BoundedGaps.Maynard
end ImportedBV30
section ImportedBV31
namespace BoundedGaps.Maynard
open scoped BigOperators
open AddChar Finset
private theorem bv31_sum_star_mul_dft {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ k : ZMod q, star (ZMod.dft f k) * ZMod.dft f k) =
      (q : ℂ) * ∑ j : ZMod q, star (f j) * f j := by
  classical
  have hstar (x : ZMod q) :
      star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
    simpa only [Complex.star_def] using
      (AddChar.map_neg_eq_conj ZMod.stdAddChar x).symm
  simp only [ZMod.dft_apply, smul_eq_mul, star_sum, star_mul]
  simp_rw [hstar]
  simp only [neg_neg]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  have hsummand (i k : ZMod q) :
      star (f j) * ZMod.stdAddChar (j * k) *
          (ZMod.stdAddChar (-(i * k)) * f i) =
        (star (f j) * f i) * ZMod.stdAddChar (k * (j - i)) := by
    calc
      _ = (star (f j) * f i) *
          (ZMod.stdAddChar (j * k) * ZMod.stdAddChar (-(i * k))) := by ring
      _ = (star (f j) * f i) *
          ZMod.stdAddChar (j * k + -(i * k)) := by rw [map_add_eq_mul]
      _ = _ := by
        rw [show j * k + -(i * k) = k * (j - i) by ring]
  simp_rw [hsummand, ← Finset.mul_sum]
  simp_rw [AddChar.sum_mulShift (ψ := ZMod.stdAddChar) _
    (ZMod.isPrimitive_stdAddChar q)]
  simp only [sub_eq_zero, ZMod.card, Nat.cast_ite, Nat.cast_zero,
    mul_ite, mul_zero]
  simp [eq_comm]
  ring
theorem sum_norm_sq_dft {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ k : ZMod q, ‖ZMod.dft f k‖ ^ 2) =
      (q : ℝ) * ∑ j : ZMod q, ‖f j‖ ^ 2 := by
  have h := bv31_sum_star_mul_dft f
  rw [Complex.star_def] at h
  simp_rw [← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h
theorem sum_norm_sq_dirichletCharacter {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    (∑ j : ZMod q, ‖χ j‖ ^ 2) = (Nat.totient q : ℝ) := by
  classical
  calc
    (∑ j : ZMod q, ‖χ j‖ ^ 2) =
        ∑ j : ZMod q, if IsUnit j then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : IsUnit j
      · have hnorm : ‖χ j‖ = 1 := by
          rw [← hj.unit_spec]
          exact χ.unit_norm_eq_one hj.unit
        simp [hj, hnorm]
      · simp [hj, χ.map_nonunit hj]
    _ = (((Finset.univ : Finset (ZMod q)).filter IsUnit).card : ℝ) := by
      simp
    _ = ((Fintype.card (ZMod q)ˣ : ℕ) : ℝ) := by
      congr 1
      calc
        ((Finset.univ : Finset (ZMod q)).filter IsUnit).card =
            (Finset.univ.map ⟨((↑) : (ZMod q)ˣ → ZMod q),
              Units.val_injective⟩).card := by
          congr 1
          ext j
          simp [IsUnit]
        _ = Fintype.card (ZMod q)ˣ := by simp
    _ = (Nat.totient q : ℝ) := by rw [ZMod.card_units_eq_totient]
theorem norm_gaussSum_stdAddChar_of_isPrimitive {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt q := by
  have hmassNeg :
      (∑ k : ZMod q, ‖χ⁻¹ (-k)‖ ^ 2) = (Nat.totient q : ℝ) := by
    calc
      _ = ∑ k : ZMod q, ‖χ⁻¹ k‖ ^ 2 :=
        Equiv.sum_comp (Equiv.neg (ZMod q)) (fun k ↦ ‖χ⁻¹ k‖ ^ 2)
      _ = (Nat.totient q : ℝ) := sum_norm_sq_dirichletCharacter χ⁻¹
  have hparseval := sum_norm_sq_dft (f := fun j ↦ χ j)
  simp_rw [hχ.fourierTransform_eq_inv_mul_gaussSum, norm_mul, mul_pow] at hparseval
  rw [← Finset.sum_mul, hmassNeg,
    sum_norm_sq_dirichletCharacter χ] at hparseval
  have htotient : (Nat.totient q : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.totient_pos.mpr
      (Nat.pos_of_ne_zero (NeZero.ne q))))
  have hsquare : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (q : ℝ) := by
    apply mul_left_cancel₀ htotient
    calc
      (Nat.totient q : ℝ) * ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 =
          (q : ℝ) * Nat.totient q := hparseval
      _ = (Nat.totient q : ℝ) * q := by ring
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg q),
    norm_nonneg (gaussSum χ ZMod.stdAddChar), Real.sqrt_nonneg (q : ℝ)]
theorem primitive_fourier_expansion {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (n : ZMod q) :
    (∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (a * n)) =
      χ n * gaussSum χ⁻¹ ZMod.stdAddChar := by
  have hχinv : χ⁻¹.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
    exact hχ
  have hfourier := hχinv.fourierTransform_eq_inv_mul_gaussSum (-n)
  simpa only [ZMod.dft_apply, smul_eq_mul, mul_neg, neg_neg, inv_inv,
    mul_comm] using hfourier
theorem primitive_fourier_expansion_div {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (n : ZMod q) :
    χ n = (∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (a * n)) /
      gaussSum χ⁻¹ ZMod.stdAddChar := by
  have hχinv : χ⁻¹.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
    exact hχ
  have hnorm := norm_gaussSum_stdAddChar_of_isPrimitive χ⁻¹ hχinv
  have hgauss : gaussSum χ⁻¹ ZMod.stdAddChar ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hnorm
    have hqpos : (0 : ℝ) < q := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    nlinarith [Real.sqrt_pos.2 hqpos]
  rw [primitive_fourier_expansion χ hχ n,
    mul_div_cancel_right₀ _ hgauss]
end BoundedGaps.Maynard
end ImportedBV31
section ImportedBV32
namespace BoundedGaps.Maynard
open scoped BigOperators
open AddChar Finset
private theorem bv32_sum_Ioc_int_eq_sum_range_add_succ
    {A : Type*} [AddCommMonoid A] (f : ℤ → A) (M : ℤ) (N : ℕ) :
    (∑ m ∈ Finset.Ioc M (M + (N : ℤ)), f m) =
      ∑ n ∈ Finset.range N, f (M + (n + 1 : ℕ)) := by
  rw [Int.Ioc_eq_finset_map, Finset.sum_map]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply,
    addLeftEmbedding_apply]
  congr 1
  · simp
  · funext n
    congr 1
    push_cast
    ring
private theorem bv32_stdAddChar_mul_int_add_succ {q : ℕ} [NeZero q]
    (a : ZMod q) (M : ℤ) (n : ℕ) :
    ZMod.stdAddChar (a * ((M + ((n + 1 : ℕ) : ℤ) : ℤ) : ZMod q)) =
      ZMod.stdAddChar (a * ((M + 1 : ℤ) : ZMod q)) *
        ZMod.stdAddChar a ^ n := by
  rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul]
  congr 1
  push_cast
  simp only [nsmul_eq_mul]
  ring
private theorem bv32_stdAddChar_ne_one_of_ne_zero
    {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0) :
    ZMod.stdAddChar a ≠ 1 := by
  intro h
  apply ha
  apply ZMod.injective_stdAddChar
  simpa only [AddChar.map_zero_eq_one] using h
private theorem bv32_norm_stdAddChar_sub_one_eq_two_mul_abs_sin
    {q : ℕ} [NeZero q] (a : ZMod q) :
    ‖ZMod.stdAddChar a - 1‖ =
      2 * |Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ))| := by
  rw [← ZMod.natCast_zmod_val a]
  rw [show (a.val : ZMod q) = ((a.val : ℤ) : ZMod q) by simp,
    ZMod.stdAddChar_coe]
  simp only [Int.cast_natCast]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (q : ℂ) =
      Complex.I * ((2 * Real.pi * (a.val : ℝ) / (q : ℝ) : ℝ) : ℂ) by
        push_cast
        ring]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one]
  simp only [show (2 * Real.pi * (a.val : ℝ) / (q : ℝ)) / 2 =
    Real.pi * (a.val : ℝ) / (q : ℝ) by ring]
  rw [Real.norm_eq_abs, abs_mul]
  norm_num
theorem sum_stdAddChar_Ioc_eq_geometric
    {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0)
    (M : ℤ) (N : ℕ) :
    (∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
      ZMod.stdAddChar (a * (n : ZMod q))) =
      ZMod.stdAddChar (a * ((M + 1 : ℤ) : ZMod q)) *
        ((1 - ZMod.stdAddChar (a * (N : ZMod q))) /
          (1 - ZMod.stdAddChar a)) := by
  rw [bv32_sum_Ioc_int_eq_sum_range_add_succ]
  simp_rw [bv32_stdAddChar_mul_int_add_succ]
  rw [← Finset.mul_sum, geom_sum_eq (bv32_stdAddChar_ne_one_of_ne_zero ha)]
  have hpow : ZMod.stdAddChar (a * (N : ZMod q)) =
      ZMod.stdAddChar a ^ N := by
    rw [show a * (N : ZMod q) = N • a by ring,
      AddChar.map_nsmul_eq_pow]
  rw [hpow]
  congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv,
    show ZMod.stdAddChar a - 1 = -(1 - ZMod.stdAddChar a) by ring,
    inv_neg]
  ring
theorem norm_sum_stdAddChar_Ioc_le_inv_sin
    {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0)
    (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
      ZMod.stdAddChar (a * (n : ZMod q))‖ ≤
      (Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ)))⁻¹ := by
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have havalpos : (0 : ℝ) < a.val := by
    exact_mod_cast Nat.pos_of_ne_zero ((ZMod.val_ne_zero a).mpr ha)
  have hanglepos : 0 < Real.pi * (a.val : ℝ) / (q : ℝ) :=
    div_pos (mul_pos Real.pi_pos havalpos) hqpos
  have hanglelt : Real.pi * (a.val : ℝ) / (q : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hqpos]
    have havallt : (a.val : ℝ) < q := by exact_mod_cast a.val_lt
    nlinarith [Real.pi_pos]
  have hsin : 0 < Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi hanglepos hanglelt
  have hnum : ‖1 - ZMod.stdAddChar (a * (N : ZMod q))‖ ≤ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖ZMod.stdAddChar (a * (N : ZMod q))‖ :=
        norm_sub_le _ _
      _ = 2 := by rw [AddChar.norm_apply]; norm_num
  have hdenom : ‖1 - ZMod.stdAddChar a‖ =
      2 * Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ)) := by
    rw [show (1 : ℂ) - ZMod.stdAddChar a =
      -(ZMod.stdAddChar a - 1) by ring, norm_neg,
      bv32_norm_stdAddChar_sub_one_eq_two_mul_abs_sin,
      abs_of_pos hsin]
  rw [sum_stdAddChar_Ioc_eq_geometric ha, norm_mul,
    AddChar.norm_apply, one_mul, norm_div, hdenom]
  calc
    ‖1 - ZMod.stdAddChar (a * (N : ZMod q))‖ /
        (2 * Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ))) ≤
        2 / (2 * Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ))) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = (Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ)))⁻¹ := by
      field_simp
end BoundedGaps.Maynard
end ImportedBV32
section ImportedBV33
namespace BoundedGaps.Maynard
open scoped BigOperators
open AddChar Finset
private theorem bv33_sum_zmod_erase_zero_eq_sum_Ico_val
    {q : ℕ} [NeZero q]
    {A : Type*} [AddCommMonoid A] (f : ZMod q → A) :
    (∑ a ∈ Finset.univ.erase (0 : ZMod q), f a) =
      ∑ a ∈ Finset.Ico 1 q, f (a : ZMod q) := by
  classical
  apply Finset.sum_nbij (fun a : ZMod q => a.val)
  · intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    exact Finset.mem_Ico.mpr ⟨ZMod.val_pos.mpr ha0, a.val_lt⟩
  · exact (ZMod.val_injective q).injOn
  · intro b hb
    have hbmem := Finset.mem_Ico.mp hb
    refine ⟨(b : ZMod q), ?_, ?_⟩
    · apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_univ _⟩
      apply (ZMod.val_ne_zero _).mp
      rw [ZMod.val_cast_of_lt hbmem.2]
      exact Nat.ne_of_gt hbmem.1
    · exact ZMod.val_cast_of_lt hbmem.2
  · intro a ha
    rw [ZMod.natCast_zmod_val]
theorem sum_dirichletCharacter_Ioc_eq_fourier
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (hchi : chi.IsPrimitive) (M : ℤ) (N : ℕ) :
    (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)) =
      (∑ a : ZMod q, chi⁻¹ a *
        ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          ZMod.stdAddChar (a * (n : ZMod q))) /
        gaussSum chi⁻¹ ZMod.stdAddChar := by
  classical
  have hpoint (n : ℤ) :
      chi (n : ZMod q) =
        (∑ a : ZMod q,
          chi⁻¹ a * ZMod.stdAddChar (a * (n : ZMod q))) /
          gaussSum chi⁻¹ ZMod.stdAddChar := by
    exact primitive_fourier_expansion_div chi hchi (n : ZMod q)
  calc
    (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)) =
        ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          ((∑ a : ZMod q,
            chi⁻¹ a * ZMod.stdAddChar (a * (n : ZMod q))) /
            gaussSum chi⁻¹ ZMod.stdAddChar) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact hpoint n
    _ = (∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          ∑ a : ZMod q,
            chi⁻¹ a * ZMod.stdAddChar (a * (n : ZMod q))) /
          gaussSum chi⁻¹ ZMod.stdAddChar := by
      rw [Finset.sum_div]
    _ = (∑ a : ZMod q, ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          chi⁻¹ a * ZMod.stdAddChar (a * (n : ZMod q))) /
          gaussSum chi⁻¹ ZMod.stdAddChar := by
      congr 1
      rw [Finset.sum_comm]
    _ = (∑ a : ZMod q, chi⁻¹ a *
          ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
            ZMod.stdAddChar (a * (n : ZMod q))) /
          gaussSum chi⁻¹ ZMod.stdAddChar := by
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      rw [← Finset.mul_sum]
theorem sum_dirichletCharacter_Ioc_eq_fourier_erase_zero
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (M : ℤ) (N : ℕ) :
    (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)) =
      (∑ a ∈ Finset.univ.erase (0 : ZMod q), chi⁻¹ a *
        ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          ZMod.stdAddChar (a * (n : ZMod q))) /
        gaussSum chi⁻¹ ZMod.stdAddChar := by
  classical
  have hzero : chi⁻¹ (0 : ZMod q) = 0 :=
    DirichletCharacter.map_zero' chi⁻¹ (Nat.ne_of_gt hq)
  calc
    (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)) =
        (∑ a : ZMod q, chi⁻¹ a *
          ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
            ZMod.stdAddChar (a * (n : ZMod q))) /
          gaussSum chi⁻¹ ZMod.stdAddChar :=
      sum_dirichletCharacter_Ioc_eq_fourier chi hchi M N
    _ = (∑ a ∈ Finset.univ.erase (0 : ZMod q), chi⁻¹ a *
          ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
            ZMod.stdAddChar (a * (n : ZMod q))) /
          gaussSum chi⁻¹ ZMod.stdAddChar := by
      congr 1
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod q))]
      simp [hzero]
theorem sum_dirichletCharacter_Ioc_eq_nat_fourier
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (M : ℤ) (N : ℕ) :
    (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)) =
      (∑ a ∈ Finset.Ico 1 q, chi⁻¹ (a : ZMod q) *
        ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))) /
        gaussSum chi⁻¹ ZMod.stdAddChar := by
  classical
  calc
    (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)) =
        (∑ a ∈ Finset.univ.erase (0 : ZMod q), chi⁻¹ a *
          ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
            ZMod.stdAddChar (a * (n : ZMod q))) /
          gaussSum chi⁻¹ ZMod.stdAddChar :=
      sum_dirichletCharacter_Ioc_eq_fourier_erase_zero hq chi hchi M N
    _ = (∑ a ∈ Finset.Ico 1 q, chi⁻¹ (a : ZMod q) *
          ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
            ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))) /
          gaussSum chi⁻¹ ZMod.stdAddChar := by
      congr 1
      exact bv33_sum_zmod_erase_zero_eq_sum_Ico_val
        (f := fun a : ZMod q => chi⁻¹ a *
          ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
            ZMod.stdAddChar (a * (n : ZMod q)))
theorem norm_sum_dirichletCharacter_Ioc_le_reciprocalSineSum
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)‖ ≤
      (∑ a ∈ Finset.Ico 1 q,
        (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹) /
        Real.sqrt q := by
  classical
  have hchiInv : chi⁻¹.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
    exact hchi
  have hgaussNorm : ‖gaussSum chi⁻¹ ZMod.stdAddChar‖ = Real.sqrt q :=
    norm_gaussSum_stdAddChar_of_isPrimitive chi⁻¹ hchiInv
  have hnumerator :
      ‖∑ a ∈ Finset.Ico 1 q, chi⁻¹ (a : ZMod q) *
        ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))‖ ≤
        ∑ a ∈ Finset.Ico 1 q,
          (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ := by
    calc
      _ ≤ ∑ a ∈ Finset.Ico 1 q,
          ‖chi⁻¹ (a : ZMod q) *
            ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
              ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ a ∈ Finset.Ico 1 q,
          (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ := by
        apply Finset.sum_le_sum
        intro a ha
        have haIco := Finset.mem_Ico.mp ha
        have ha0 : (a : ZMod q) ≠ 0 := by
          apply (ZMod.val_ne_zero (a : ZMod q)).mp
          rw [ZMod.val_cast_of_lt haIco.2]
          exact Nat.ne_of_gt haIco.1
        have hinterval := norm_sum_stdAddChar_Ioc_le_inv_sin
          (q := q) (a := (a : ZMod q)) ha0 M N
        rw [ZMod.val_cast_of_lt haIco.2] at hinterval
        calc
          ‖chi⁻¹ (a : ZMod q) *
              ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
                ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))‖ =
              ‖chi⁻¹ (a : ZMod q)‖ *
                ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
                  ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))‖ :=
            norm_mul _ _
          _ ≤ 1 * (Real.sin
                (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ :=
            mul_le_mul (DirichletCharacter.norm_le_one chi⁻¹ (a : ZMod q))
              hinterval (norm_nonneg _) zero_le_one
          _ = (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ := one_mul _
  rw [sum_dirichletCharacter_Ioc_eq_nat_fourier hq chi hchi M N,
    norm_div, hgaussNorm]
  exact div_le_div_of_nonneg_right hnumerator (Real.sqrt_nonneg q)
end BoundedGaps.Maynard
end ImportedBV33
section ImportedBV34
namespace BoundedGaps.Maynard
open scoped BigOperators
open Finset
private theorem bv34_harmonic_cast_le_log_two_mul_add_one (n : ℕ) :
    (harmonic n : ℝ) ≤ Real.log (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [harmonic_succ]
      simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ]
      have hden : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
      have hlog := Real.le_log_one_add_of_nonneg
        (show (0 : ℝ) ≤ 2 / (2 * (n : ℝ) + 1) by positivity)
      have hincrement :
          ((n : ℝ) + 1)⁻¹ ≤
            Real.log (2 * ((n : ℝ) + 1) + 1) -
              Real.log (2 * (n : ℝ) + 1) := by
        rw [← Real.log_div (by positivity) hden.ne']
        convert hlog using 1 <;> field_simp <;> ring_nf
      linarith
private theorem bv34_harmonic_cast_lt_log_two_mul_add_one {n : ℕ} (hn : 0 < n) :
    (harmonic n : ℝ) < Real.log (2 * (n : ℝ) + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [harmonic_succ]
  simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ]
  have hbase := bv34_harmonic_cast_le_log_two_mul_add_one n
  have hden : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hlog := Real.lt_log_one_add_of_pos
    (show (0 : ℝ) < 2 / (2 * (n : ℝ) + 1) by positivity)
  have hincrement :
      ((n : ℝ) + 1)⁻¹ <
        Real.log (2 * ((n : ℝ) + 1) + 1) -
          Real.log (2 * (n : ℝ) + 1) := by
    rw [← Real.log_div (by positivity) hden.ne']
    convert hlog using 1 <;> field_simp <;> ring_nf
  linarith
private theorem bv34_harmonic_cast_pred_add_inv_two_mul_lt_log_two_mul
    {m : ℕ} (hm : 0 < m) :
    (harmonic (m - 1) : ℝ) + (((2 * m : ℕ) : ℝ))⁻¹ <
      Real.log (((2 * m : ℕ) : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ]
  have hbase := bv34_harmonic_cast_le_log_two_mul_add_one m
  have hden : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hx : (0 : ℝ) < (2 * (m : ℝ) + 1)⁻¹ := by positivity
  have hlog := Real.lt_log_one_add_of_pos hx
  have hincrement :
      (2 * ((m : ℝ) + 1))⁻¹ <
        Real.log (2 * ((m : ℝ) + 1)) -
          Real.log (2 * (m : ℝ) + 1) := by
    rw [← Real.log_div (by positivity) hden.ne']
    calc
      (2 * ((m : ℝ) + 1))⁻¹ <
          2 * (2 * (m : ℝ) + 1)⁻¹ /
            ((2 * (m : ℝ) + 1)⁻¹ + 2) := by
        field_simp
        linarith
      _ < Real.log (1 + (2 * (m : ℝ) + 1)⁻¹) := hlog
      _ = Real.log (2 * ((m : ℝ) + 1) / (2 * (m : ℝ) + 1)) := by
        congr 1
        field_simp
        ring
  linarith
private noncomputable def bv34_reciprocalSineTerm (q a : ℕ) : ℝ :=
  (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹
private theorem bv34_reciprocalSineTerm_le_div {q a : ℕ} (hq : 0 < q)
    (ha : 0 < a) (haq : 2 * a ≤ q) :
    bv34_reciprocalSineTerm q a ≤ (q : ℝ) / (2 * (a : ℝ)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hangle0 : 0 ≤ Real.pi * (a : ℝ) / (q : ℝ) := by positivity
  have hanglehalf : Real.pi * (a : ℝ) / (q : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hqR zero_lt_two]
    have haqR : (2 : ℝ) * (a : ℝ) ≤ q := by exact_mod_cast haq
    nlinarith [Real.pi_pos]
  have hjordan := Real.mul_le_sin hangle0 hanglehalf
  have hbase : 0 < 2 / Real.pi *
      (Real.pi * (a : ℝ) / (q : ℝ)) := by positivity
  have hinv := inv_anti₀ hbase hjordan
  calc
    bv34_reciprocalSineTerm q a =
        (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ := rfl
    _ ≤ (2 / Real.pi * (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ := hinv
    _ = (q : ℝ) / (2 * (a : ℝ)) := by field_simp
private theorem bv34_reciprocalSineTerm_sub {q a : ℕ} (hq : 0 < q) (ha : a ≤ q) :
    bv34_reciprocalSineTerm q (q - a) = bv34_reciprocalSineTerm q a := by
  rw [bv34_reciprocalSineTerm, bv34_reciprocalSineTerm, Nat.cast_sub ha]
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  rw [show Real.pi * ((q : ℝ) - (a : ℝ)) / (q : ℝ) =
      Real.pi - Real.pi * (a : ℝ) / (q : ℝ) by field_simp,
    Real.sin_pi_sub]
private theorem bv34_reciprocalSineTerm_two_mul_self {m : ℕ} (hm : 0 < m) :
    bv34_reciprocalSineTerm (2 * m) m = 1 := by
  rw [bv34_reciprocalSineTerm]
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  rw [show Real.pi * (m : ℝ) / ((2 * m : ℕ) : ℝ) = Real.pi / 2 by
      push_cast
      field_simp,
    Real.sin_pi_div_two, inv_one]
private theorem bv34_sum_Ico_inv_eq_harmonic (n : ℕ) :
    (∑ a ∈ Finset.Ico 1 (n + 1), ((a : ℝ))⁻¹) = (harmonic n : ℝ) := by
  rw [Finset.Ico_add_one_right_eq_Icc]
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
private theorem bv34_sum_reciprocalSine_Ico_le_half_mul_harmonic
    {q m : ℕ} (hq : 0 < q) (hmq : 2 * m ≤ q) :
    (∑ a ∈ Finset.Ico 1 (m + 1), bv34_reciprocalSineTerm q a) ≤
      (q : ℝ) / 2 * (harmonic m : ℝ) := by
  calc
    (∑ a ∈ Finset.Ico 1 (m + 1), bv34_reciprocalSineTerm q a) ≤
        ∑ a ∈ Finset.Ico 1 (m + 1), (q : ℝ) / (2 * (a : ℝ)) := by
      apply Finset.sum_le_sum
      intro a ha
      exact bv34_reciprocalSineTerm_le_div hq (Finset.mem_Ico.mp ha).1
        ((Nat.mul_le_mul_left 2
          (Nat.le_of_lt_succ (Finset.mem_Ico.mp ha).2)).trans hmq)
    _ = (q : ℝ) / 2 *
        ∑ a ∈ Finset.Ico 1 (m + 1), ((a : ℝ))⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      field_simp
    _ = (q : ℝ) / 2 * (harmonic m : ℝ) := by
      rw [bv34_sum_Ico_inv_eq_harmonic]
private theorem bv34_sum_reciprocalSine_odd_eq_two_mul (m : ℕ) :
    (∑ a ∈ Finset.Ico 1 (2 * m + 1), bv34_reciprocalSineTerm (2 * m + 1) a) =
      2 * ∑ a ∈ Finset.Ico 1 (m + 1), bv34_reciprocalSineTerm (2 * m + 1) a := by
  have hq : 0 < 2 * m + 1 := by omega
  have hreflect := Finset.sum_Ico_reflect
    (bv34_reciprocalSineTerm (2 * m + 1)) 1
    (m := m + 1) (n := 2 * m + 1) (by omega)
  have hb1 : 2 * m + 1 + 1 - (m + 1) = m + 1 := by omega
  have hb2 : 2 * m + 1 + 1 - 1 = 2 * m + 1 := by omega
  rw [hb1, hb2] at hreflect
  have hupper :
      (∑ a ∈ Finset.Ico (m + 1) (2 * m + 1),
        bv34_reciprocalSineTerm (2 * m + 1) a) =
        ∑ a ∈ Finset.Ico 1 (m + 1), bv34_reciprocalSineTerm (2 * m + 1) a := by
    rw [← hreflect]
    apply Finset.sum_congr rfl
    intro a ha
    apply bv34_reciprocalSineTerm_sub hq
    exact (Nat.le_of_lt_succ (Finset.mem_Ico.mp ha).2).trans (by omega)
  calc
    (∑ a ∈ Finset.Ico 1 (2 * m + 1), bv34_reciprocalSineTerm (2 * m + 1) a) =
        (∑ a ∈ Finset.Ico 1 (m + 1), bv34_reciprocalSineTerm (2 * m + 1) a) +
          ∑ a ∈ Finset.Ico (m + 1) (2 * m + 1),
            bv34_reciprocalSineTerm (2 * m + 1) a := by
      rw [Finset.sum_Ico_consecutive (bv34_reciprocalSineTerm (2 * m + 1))
        (by omega) (by omega)]
    _ = 2 * ∑ a ∈ Finset.Ico 1 (m + 1),
        bv34_reciprocalSineTerm (2 * m + 1) a := by rw [hupper]; ring
private theorem bv34_sum_reciprocalSine_even_eq_two_mul_add_one
    {m : ℕ} (hm : 0 < m) :
    (∑ a ∈ Finset.Ico 1 (2 * m), bv34_reciprocalSineTerm (2 * m) a) =
      2 * (∑ a ∈ Finset.Ico 1 m, bv34_reciprocalSineTerm (2 * m) a) + 1 := by
  have hq : 0 < 2 * m := Nat.mul_pos two_pos hm
  have hreflect := Finset.sum_Ico_reflect
    (bv34_reciprocalSineTerm (2 * m)) 1
    (m := m) (n := 2 * m) (by omega)
  have hb1 : 2 * m + 1 - m = m + 1 := by omega
  have hb2 : 2 * m + 1 - 1 = 2 * m := by omega
  rw [hb1, hb2] at hreflect
  have hupper :
      (∑ a ∈ Finset.Ico (m + 1) (2 * m), bv34_reciprocalSineTerm (2 * m) a) =
        ∑ a ∈ Finset.Ico 1 m, bv34_reciprocalSineTerm (2 * m) a := by
    rw [← hreflect]
    apply Finset.sum_congr rfl
    intro a ha
    apply bv34_reciprocalSineTerm_sub hq
    exact (Nat.le_of_lt (Finset.mem_Ico.mp ha).2).trans (by omega)
  have hrest :
      (∑ a ∈ Finset.Ico m (2 * m), bv34_reciprocalSineTerm (2 * m) a) =
        bv34_reciprocalSineTerm (2 * m) m +
          ∑ a ∈ Finset.Ico (m + 1) (2 * m), bv34_reciprocalSineTerm (2 * m) a := by
    calc
      _ = (∑ a ∈ Finset.Ico m (m + 1), bv34_reciprocalSineTerm (2 * m) a) +
          ∑ a ∈ Finset.Ico (m + 1) (2 * m), bv34_reciprocalSineTerm (2 * m) a := by
        rw [Finset.sum_Ico_consecutive (bv34_reciprocalSineTerm (2 * m))
          (by omega) (by omega)]
      _ = _ := by simp
  calc
    (∑ a ∈ Finset.Ico 1 (2 * m), bv34_reciprocalSineTerm (2 * m) a) =
        (∑ a ∈ Finset.Ico 1 m, bv34_reciprocalSineTerm (2 * m) a) +
          ∑ a ∈ Finset.Ico m (2 * m), bv34_reciprocalSineTerm (2 * m) a := by
      rw [Finset.sum_Ico_consecutive (bv34_reciprocalSineTerm (2 * m))
        (by omega) (by omega)]
    _ = 2 * (∑ a ∈ Finset.Ico 1 m, bv34_reciprocalSineTerm (2 * m) a) + 1 := by
      rw [hrest, hupper, bv34_reciprocalSineTerm_two_mul_self hm]
      ring
theorem sum_reciprocalSine_Ico_lt_mul_log {q : ℕ} (hq : 1 < q) :
    (∑ a ∈ Finset.Ico 1 q,
      (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹) <
      (q : ℝ) * Real.log (q : ℝ) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' q
  · have hm : 0 < m := by omega
    change (∑ a ∈ Finset.Ico 1 (2 * m), bv34_reciprocalSineTerm (2 * m) a) < _
    rw [bv34_sum_reciprocalSine_even_eq_two_mul_add_one hm]
    have hhalf := bv34_sum_reciprocalSine_Ico_le_half_mul_harmonic
      (q := 2 * m) (m := m - 1) (by omega) (by omega)
    have htop : m - 1 + 1 = m := Nat.sub_add_cancel hm
    rw [htop] at hhalf
    have hlog := bv34_harmonic_cast_pred_add_inv_two_mul_lt_log_two_mul hm
    calc
      2 * (∑ a ∈ Finset.Ico 1 m, bv34_reciprocalSineTerm (2 * m) a) + 1 ≤
          2 * (((2 * m : ℕ) : ℝ) / 2 * (harmonic (m - 1) : ℝ)) + 1 :=
        by
          simpa only [add_comm] using add_le_add_right
            (mul_le_mul_of_nonneg_left hhalf (show (0 : ℝ) ≤ 2 by norm_num)) 1
      _ = ((2 * m : ℕ) : ℝ) *
          ((harmonic (m - 1) : ℝ) + (((2 * m : ℕ) : ℝ))⁻¹) := by
        have htwoM : (((2 * m : ℕ) : ℝ)) ≠ 0 := by positivity
        field_simp
      _ < ((2 * m : ℕ) : ℝ) * Real.log (((2 * m : ℕ) : ℝ)) :=
        mul_lt_mul_of_pos_left hlog (by positivity)
  · have hm : 0 < m := by omega
    change (∑ a ∈ Finset.Ico 1 (2 * m + 1),
      bv34_reciprocalSineTerm (2 * m + 1) a) < _
    rw [bv34_sum_reciprocalSine_odd_eq_two_mul]
    have hhalf := bv34_sum_reciprocalSine_Ico_le_half_mul_harmonic
      (q := 2 * m + 1) (m := m) (by omega) (by omega)
    have hlog := bv34_harmonic_cast_lt_log_two_mul_add_one hm
    calc
      2 * (∑ a ∈ Finset.Ico 1 (m + 1), bv34_reciprocalSineTerm (2 * m + 1) a) ≤
          2 * (((2 * m + 1 : ℕ) : ℝ) / 2 * (harmonic m : ℝ)) :=
        mul_le_mul_of_nonneg_left hhalf (by norm_num)
      _ = ((2 * m + 1 : ℕ) : ℝ) * (harmonic m : ℝ) := by ring
      _ < ((2 * m + 1 : ℕ) : ℝ) * Real.log (((2 * m + 1 : ℕ) : ℝ)) := by
        apply mul_lt_mul_of_pos_left _ (by positivity)
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hlog
end BoundedGaps.Maynard
end ImportedBV34
section ImportedBV35
namespace BoundedGaps.Maynard
open scoped BigOperators
theorem norm_sum_dirichletCharacter_Ioc_lt_sqrt_mul_log
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)‖ <
      Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast Nat.zero_lt_of_lt hq
  have hsqrt : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.2 hqpos
  calc
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)‖ ≤
        (∑ a ∈ Finset.Ico 1 q,
          (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹) /
          Real.sqrt q :=
      norm_sum_dirichletCharacter_Ioc_le_reciprocalSineSum hq chi hchi M N
    _ < ((q : ℝ) * Real.log (q : ℝ)) / Real.sqrt q :=
      div_lt_div_of_pos_right (sum_reciprocalSine_Ico_lt_mul_log hq) hsqrt
    _ = Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
      apply (div_eq_iff hsqrt.ne').2
      calc
        (q : ℝ) * Real.log (q : ℝ) =
            (Real.sqrt (q : ℝ)) ^ 2 * Real.log (q : ℝ) := by
          rw [Real.sq_sqrt hqpos.le]
        _ = (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) *
            Real.sqrt (q : ℝ) := by ring
end BoundedGaps.Maynard
end ImportedBV35
section ImportedBV36
namespace BoundedGaps.Maynard
open scoped BigOperators
theorem norm_dirichletCharacterIntervalSum_lt_sqrt_mul_log
    {q : ℕ} (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (a b : ℕ) :
    ‖dirichletCharacterIntervalSum a b q chi‖ <
      Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
  letI : NeZero q := ⟨Nat.ne_zero_of_lt hq⟩
  have hboundPos :
      0 < Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
    exact mul_pos (Real.sqrt_pos.2 (by exact_mod_cast Nat.zero_lt_of_lt hq))
      (Real.log_pos (by exact_mod_cast hq))
  by_cases hab : a ≤ b
  · have hendpoint :
        (a : ℤ) - 1 + (((b - a) + 1 : ℕ) : ℤ) = (b : ℤ) := by
      rw [Nat.cast_add, Nat.cast_sub hab]
      push_cast
      ring
    have hfinset :
        (Finset.Icc a b).map (Nat.castEmbedding : ℕ ↪ ℤ) =
          Finset.Ioc ((a : ℤ) - 1) (b : ℤ) := by
      ext n
      simp only [Finset.mem_map, Nat.castEmbedding_apply, Finset.mem_Icc,
        Finset.mem_Ioc]
      constructor
      · rintro ⟨m, hm, rfl⟩
        constructor <;> omega
      · intro hn
        have hnnonneg : 0 ≤ n := by
          have : (a : ℤ) ≤ n := by omega
          exact (Int.natCast_nonneg a).trans this
        lift n to ℕ using hnnonneg with m
        refine ⟨m, ?_, rfl⟩
        constructor <;> omega
    rw [dirichletCharacterIntervalSum]
    calc
      ‖∑ n ∈ Finset.Icc a b, chi n‖ =
          ‖∑ n ∈ Finset.Ioc ((a : ℤ) - 1) (b : ℤ),
            chi (n : ZMod q)‖ := by
        rw [← hfinset, Finset.sum_map]
        simp
      _ = ‖∑ n ∈ Finset.Ioc ((a : ℤ) - 1)
            ((a : ℤ) - 1 + (((b - a) + 1 : ℕ) : ℤ)),
            chi (n : ZMod q)‖ := by rw [hendpoint]
      _ < Real.sqrt (q : ℝ) * Real.log (q : ℝ) :=
        norm_sum_dirichletCharacter_Ioc_lt_sqrt_mul_log hq chi hchi
          ((a : ℤ) - 1) ((b - a) + 1)
  · rw [dirichletCharacterIntervalSum, Finset.Icc_eq_empty (by omega),
      Finset.sum_empty, norm_zero]
    exact hboundPos
theorem norm_vaughanTwistedSumTwo_lt_sqrt_mul_cutoff_mul_log_sq
    {Q V : ℝ} {x y q : ℕ}
    (hx : 4 ≤ x) (hV : 1 ≤ V) (hyx : y ≤ x)
    (hq : 1 < q) (hqQ : (q : ℝ) ≤ Q)
    (hQsqrt : Q ≤ Real.sqrt (x : ℝ))
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive) :
    ‖vaughanTwistedSumTwo V y q chi‖ <
      Real.sqrt (q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
  letI : NeZero q := ⟨Nat.ne_zero_of_lt hq⟩
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast Nat.zero_lt_of_lt hq
  have hsqrtq : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.2 hqpos
  have hlogq : 0 < Real.log (q : ℝ) :=
    Real.log_pos (by exact_mod_cast hq)
  have hC : 0 ≤ Real.sqrt (q : ℝ) * Real.log (q : ℝ) :=
    (mul_pos hsqrtq hlogq).le
  have hxReal : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hsqrtxlt : Real.sqrt (x : ℝ) < (x : ℝ) :=
    Real.sqrt_lt_self_iff.mpr hxReal
  have hxle : (x : ℝ) ≤ (x : ℝ) * V := by
    nlinarith [show (0 : ℝ) < x by positivity]
  have hq_lt_xV : (q : ℝ) < (x : ℝ) * V :=
    (hqQ.trans hQsqrt).trans_lt (hsqrtxlt.trans_le hxle)
  have hxVpos : 0 < (x : ℝ) * V := by positivity
  have hlogq_lt : Real.log (q : ℝ) < Real.log ((x : ℝ) * V) :=
    Real.strictMonoOn_log hqpos hxVpos hq_lt_xV
  have hlogxVpos : 0 < Real.log ((x : ℝ) * V) := by
    exact Real.log_pos (hxReal.trans_le hxle)
  by_cases hyzero : y = 0
  · subst y
    rw [vaughanTwistedSumTwo_eq_divisorLogSums]
    simp [vaughanSecondTermIndices]
    positivity
  have hy : 1 ≤ y := Nat.one_le_iff_ne_zero.mpr hyzero
  have hbase := norm_vaughanTwistedSumTwo_le_cutoff_mul_of_intervalBound
    hV hy hC chi (fun _d _hd a _ha ↦
      (norm_dirichletCharacterIntervalSum_lt_sqrt_mul_log
        hq chi hchi a (y / _d)).le)
  have hy_le_xV : (y : ℝ) ≤ (x : ℝ) * V := by
    exact (by exact_mod_cast hyx : (y : ℝ) ≤ x) |>.trans hxle
  have hlogy_le : Real.log (y : ℝ) ≤ Real.log ((x : ℝ) * V) :=
    Real.log_le_log (by exact_mod_cast (show 0 < y by omega)) hy_le_xV
  have hlogs :
      Real.log (y : ℝ) * Real.log (q : ℝ) <
        (Real.log ((x : ℝ) * V)) ^ 2 := by
    calc
      Real.log (y : ℝ) * Real.log (q : ℝ) ≤
          Real.log ((x : ℝ) * V) * Real.log (q : ℝ) := by
        exact mul_le_mul_of_nonneg_right hlogy_le hlogq.le
      _ < Real.log ((x : ℝ) * V) * Real.log ((x : ℝ) * V) := by
        exact mul_lt_mul_of_pos_left hlogq_lt hlogxVpos
      _ = (Real.log ((x : ℝ) * V)) ^ 2 := by ring
  calc
    ‖vaughanTwistedSumTwo V y q chi‖ ≤
        V * Real.log (y : ℝ) *
          (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) := hbase
    _ = Real.sqrt (q : ℝ) * V *
        (Real.log (y : ℝ) * Real.log (q : ℝ)) := by ring
    _ < Real.sqrt (q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
      gcongr
end BoundedGaps.Maynard
end ImportedBV36
section ImportedBV37
namespace BoundedGaps.Maynard
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable section
theorem norm_vaughanTwistedSumOne_le_cutoffSum
    (U : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖vaughanTwistedSumOne U y q χ‖ ≤
      ∑ n ∈ (Finset.Icc 1 y).filter (fun n : ℕ ↦ (n : ℝ) ≤ U),
        ArithmeticFunction.vonMangoldt n := by
  unfold vaughanTwistedSumOne
  calc
    ‖∑ n ∈ (Finset.Icc 1 y).filter (fun n : ℕ ↦ (n : ℝ) ≤ U),
        χ n * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
        ∑ n ∈ (Finset.Icc 1 y).filter (fun n : ℕ ↦ (n : ℝ) ≤ U),
          ‖χ n * (ArithmeticFunction.vonMangoldt n : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ (Finset.Icc 1 y).filter (fun n : ℕ ↦ (n : ℝ) ≤ U),
        ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_le_sum
      intro n _hn
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
        (χ.norm_le_one n)
theorem vaughanTwistedSumOne_cutoffSum_le_psi (U : ℝ) (y : ℕ) :
    (∑ n ∈ (Finset.Icc 1 y).filter (fun n : ℕ ↦ (n : ℝ) ≤ U),
      ArithmeticFunction.vonMangoldt n) ≤ Chebyshev.psi U := by
  rw [Chebyshev.psi]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hnBounds := Finset.mem_Icc.mp hn'.1
    exact Finset.mem_Ioc.mpr
      ⟨Nat.zero_lt_one.trans_le hnBounds.1, Nat.le_floor hn'.2⟩
  · intro n _hn _hnnot
    exact ArithmeticFunction.vonMangoldt_nonneg
theorem norm_vaughanTwistedSumOne_le_psi
    (U : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖vaughanTwistedSumOne U y q χ‖ ≤ Chebyshev.psi U :=
  (norm_vaughanTwistedSumOne_le_cutoffSum U y q χ).trans
    (vaughanTwistedSumOne_cutoffSum_le_psi U y)
theorem norm_vaughanTwistedSumOne_le_log_four_add_four_mul
    {U : ℝ} (hU : 0 ≤ U) (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖vaughanTwistedSumOne U y q χ‖ ≤ (Real.log 4 + 4) * U :=
  (norm_vaughanTwistedSumOne_le_psi U y q χ).trans
    (Chebyshev.psi_le_const_mul_self hU)
noncomputable def vaughanTwistedSumOneEndpointMaximum
    (U : ℝ) (x q : ℕ) (χ : DirichletCharacter ℂ q) : ℝ :=
  if hx : 1 ≤ x then
    (Finset.Icc 1 x).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
      (fun y ↦ ‖vaughanTwistedSumOne U y q χ‖)
  else 0
theorem vaughanTwistedSumOneEndpointMaximum_le_psi
    (U : ℝ) (x q : ℕ) (χ : DirichletCharacter ℂ q) :
    vaughanTwistedSumOneEndpointMaximum U x q χ ≤ Chebyshev.psi U := by
  unfold vaughanTwistedSumOneEndpointMaximum
  split_ifs with hx
  · apply Finset.sup'_le
    intro y _hy
    exact norm_vaughanTwistedSumOne_le_psi U y q χ
  · exact Chebyshev.psi_nonneg U
theorem sum_weightedPrimitiveVaughanTwistedSumOneEndpointMaximum_le
    {U B : ℝ} (hB : Chebyshev.psi U ≤ B) (x Q : ℕ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ χ : primitiveCharacters q,
          vaughanTwistedSumOneEndpointMaximum U x q χ.1) ≤
      B * (Q : ℝ) ^ 2 := by
  have hBnonneg : 0 ≤ B := (Chebyshev.psi_nonneg U).trans hB
  calc
    (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ χ : primitiveCharacters q,
            vaughanTwistedSumOneEndpointMaximum U x q χ.1) ≤
        ∑ q ∈ Finset.Ioc 0 Q, (q : ℝ) * B := by
      apply Finset.sum_le_sum
      intro q hq
      have hqpos : 0 < q := (Finset.mem_Ioc.mp hq).1
      have hphi : 0 < (q.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hqpos
      have hmass :
          (∑ χ : primitiveCharacters q,
            vaughanTwistedSumOneEndpointMaximum U x q χ.1) ≤
            (q.totient : ℝ) * B := by
        calc
          (∑ χ : primitiveCharacters q,
              vaughanTwistedSumOneEndpointMaximum U x q χ.1) ≤
              ∑ _χ : primitiveCharacters q, B := by
            apply Finset.sum_le_sum
            intro χ _hχ
            exact (vaughanTwistedSumOneEndpointMaximum_le_psi
              U x q χ.1).trans hB
          _ = (Fintype.card (primitiveCharacters q) : ℝ) * B := by
            simp
          _ ≤ (q.totient : ℝ) * B := by
            gcongr
            exact_mod_cast card_primitiveCharacters_le_totient hqpos
      calc
        (q : ℝ) / (q.totient : ℝ) *
            (∑ χ : primitiveCharacters q,
              vaughanTwistedSumOneEndpointMaximum U x q χ.1) ≤
            (q : ℝ) / (q.totient : ℝ) *
              ((q.totient : ℝ) * B) := by
          gcongr
        _ = (q : ℝ) * B := by field_simp
    _ ≤ ∑ _q ∈ Finset.Ioc 0 Q, (Q : ℝ) * B := by
      apply Finset.sum_le_sum
      intro q hq
      gcongr
      exact_mod_cast (Finset.mem_Ioc.mp hq).2
    _ = B * (Q : ℝ) ^ 2 := by
      simp [Nat.card_Ioc]
      ring
theorem sum_weightedPrimitiveVaughanTwistedSumOneEndpointMaximum_le_log_four_add_four_mul
    {U : ℝ} (hU : 0 ≤ U) (x Q : ℕ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ χ : primitiveCharacters q,
          vaughanTwistedSumOneEndpointMaximum U x q χ.1) ≤
      (Real.log 4 + 4) * U * (Q : ℝ) ^ 2 :=
  sum_weightedPrimitiveVaughanTwistedSumOneEndpointMaximum_le
    (Chebyshev.psi_le_const_mul_self hU) x Q
end
end BoundedGaps.Maynard
end ImportedBV37
section ImportedBV38
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
private noncomputable def bv38_primitiveCharacterOne : primitiveCharacters 1 :=
  ⟨(1 : DirichletCharacter ℂ 1),
    DirichletCharacter.isPrimitive_one_level_one⟩
private noncomputable local instance bv38_primitiveCharactersOneUnique :
    Unique (primitiveCharacters 1) where
  default := bv38_primitiveCharacterOne
  uniq chi := by
    apply Subtype.ext
    exact DirichletCharacter.level_one chi.1
theorem card_primitiveCharacters_one :
    Fintype.card (primitiveCharacters 1) = 1 :=
  Fintype.card_unique
noncomputable def vaughanTwistedSumTwoEndpointMaximum
    (V : ℝ) (x q : ℕ) (chi : DirichletCharacter ℂ q) : ℝ :=
  if hx : 1 ≤ x then
    (Finset.Icc 1 x).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
      (fun y ↦ ‖vaughanTwistedSumTwo V y q chi‖)
  else 0
theorem vaughanTwistedSumTwoEndpointMaximum_level_one_lt_endpoint_mul_log_sq
    {V : ℝ} {x : ℕ} (hx : 4 ≤ x) (hV : 1 ≤ V)
    (chi : DirichletCharacter ℂ 1) :
    vaughanTwistedSumTwoEndpointMaximum V x 1 chi <
      (x : ℝ) * (Real.log ((x : ℝ) * V)) ^ 2 := by
  unfold vaughanTwistedSumTwoEndpointMaximum
  rw [dif_pos (by omega)]
  apply (Finset.sup'_lt_iff _).2
  intro y hy
  exact norm_vaughanTwistedSumTwo_level_one_lt_endpoint_mul_log_sq
    hx hV (Finset.mem_Icc.mp hy).2 chi
theorem vaughanTwistedSumTwoEndpointMaximum_lt_sqrt_mul_cutoff_mul_log_sq
    {Q V : ℝ} {x q : ℕ}
    (hx : 4 ≤ x) (hV : 1 ≤ V)
    (hq : 1 < q) (hqQ : (q : ℝ) ≤ Q)
    (hQsqrt : Q ≤ Real.sqrt (x : ℝ))
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive) :
    vaughanTwistedSumTwoEndpointMaximum V x q chi <
      Real.sqrt (q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
  unfold vaughanTwistedSumTwoEndpointMaximum
  rw [dif_pos (by omega)]
  apply (Finset.sup'_lt_iff _).2
  intro y hy
  exact norm_vaughanTwistedSumTwo_lt_sqrt_mul_cutoff_mul_log_sq
    hx hV (Finset.mem_Icc.mp hy).2 hq hqQ hQsqrt chi hchi
private theorem bv38_weightedPrimitiveVaughanTwistedSumTwoEndpointMaximum_le
    {V : ℝ} {x Q q : ℕ}
    (hx : 4 ≤ x) (hV : 1 ≤ V)
    (hq : 1 < q) (hqQ : q ≤ Q)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : primitiveCharacters q,
          vaughanTwistedSumTwoEndpointMaximum V x q chi.1 ≤
      (q : ℝ) * Real.sqrt (q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
  have hqpos : 0 < q := Nat.zero_lt_of_lt hq
  have hphi : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hqpos
  have hboundNonneg :
      0 ≤ Real.sqrt (q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
    positivity
  have hmass :
      (∑ chi : primitiveCharacters q,
          vaughanTwistedSumTwoEndpointMaximum V x q chi.1) ≤
        (q.totient : ℝ) *
          (Real.sqrt (q : ℝ) * V *
            (Real.log ((x : ℝ) * V)) ^ 2) := by
    calc
      (∑ chi : primitiveCharacters q,
          vaughanTwistedSumTwoEndpointMaximum V x q chi.1) ≤
          ∑ _chi : primitiveCharacters q,
            Real.sqrt (q : ℝ) * V *
              (Real.log ((x : ℝ) * V)) ^ 2 := by
        apply Finset.sum_le_sum
        intro chi _hchi
        exact (vaughanTwistedSumTwoEndpointMaximum_lt_sqrt_mul_cutoff_mul_log_sq
          hx hV hq (by exact_mod_cast hqQ) hQsqrt chi.1 chi.2).le
      _ = (Fintype.card (primitiveCharacters q) : ℝ) *
          (Real.sqrt (q : ℝ) * V *
            (Real.log ((x : ℝ) * V)) ^ 2) := by
        simp
      _ ≤ (q.totient : ℝ) *
          (Real.sqrt (q : ℝ) * V *
            (Real.log ((x : ℝ) * V)) ^ 2) := by
        gcongr
        exact_mod_cast card_primitiveCharacters_le_totient hqpos
  calc
    (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : primitiveCharacters q,
          vaughanTwistedSumTwoEndpointMaximum V x q chi.1 ≤
      (q : ℝ) / (q.totient : ℝ) *
        ((q.totient : ℝ) *
          (Real.sqrt (q : ℝ) * V *
            (Real.log ((x : ℝ) * V)) ^ 2)) := by
      gcongr
    _ = (q : ℝ) * Real.sqrt (q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
      field_simp
private theorem bv38_sum_weightedPrimitiveVaughanTwistedSumTwoEndpointMaximum_rest_le
    {V : ℝ} {x Q : ℕ}
    (hx : 4 ≤ x) (hV : 1 ≤ V)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (∑ q ∈ Finset.Ioc 1 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : primitiveCharacters q,
          vaughanTwistedSumTwoEndpointMaximum V x q chi.1) ≤
      (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
  have hVsqrtNonneg :
      0 ≤ Real.sqrt (Q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
    positivity
  calc
    (∑ q ∈ Finset.Ioc 1 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanTwistedSumTwoEndpointMaximum V x q chi.1) ≤
        ∑ q ∈ Finset.Ioc 1 Q,
          (q : ℝ) * Real.sqrt (q : ℝ) * V *
            (Real.log ((x : ℝ) * V)) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      exact bv38_weightedPrimitiveVaughanTwistedSumTwoEndpointMaximum_le
        hx hV (Finset.mem_Ioc.mp hq).1 (Finset.mem_Ioc.mp hq).2 hQsqrt
    _ ≤ ∑ _q ∈ Finset.Ioc 1 Q,
        (Q : ℝ) * Real.sqrt (Q : ℝ) * V *
          (Real.log ((x : ℝ) * V)) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      have hqQ : (q : ℝ) ≤ Q := by
        exact_mod_cast (Finset.mem_Ioc.mp hq).2
      have hsqrt : Real.sqrt (q : ℝ) ≤ Real.sqrt (Q : ℝ) :=
        Real.sqrt_le_sqrt hqQ
      gcongr
    _ ≤ (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        (Finset.Ioc 1 Q).card *
            ((Q : ℝ) * Real.sqrt (Q : ℝ) * V *
              (Real.log ((x : ℝ) * V)) ^ 2) ≤
            (Q : ℝ) *
              ((Q : ℝ) * Real.sqrt (Q : ℝ) * V *
                (Real.log ((x : ℝ) * V)) ^ 2) := by
          gcongr
          exact_mod_cast (show (Finset.Ioc 1 Q).card ≤ Q by
            simp [Nat.card_Ioc])
        _ = (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V *
            (Real.log ((x : ℝ) * V)) ^ 2 := by ring
theorem sum_weightedPrimitiveVaughanTwistedSumTwoEndpointMaximum_lt
    {V : ℝ} {x Q : ℕ}
    (hx : 4 ≤ x) (hV : 1 ≤ V) (hQ : 2 ≤ Q)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : primitiveCharacters q,
          vaughanTwistedSumTwoEndpointMaximum V x q chi.1) <
      ((x : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V) *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
  have hone : 1 ∈ Finset.Ioc 0 Q := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have honeValue :
      (1 : ℝ) / ((1 : ℕ).totient : ℝ) *
          ∑ chi : primitiveCharacters 1,
            vaughanTwistedSumTwoEndpointMaximum V x 1 chi.1 <
        (x : ℝ) * (Real.log ((x : ℝ) * V)) ^ 2 := by
    simp only [Nat.totient_one, Nat.cast_one, div_one, one_mul]
    rw [Fintype.sum_unique]
    exact vaughanTwistedSumTwoEndpointMaximum_level_one_lt_endpoint_mul_log_sq
      hx hV bv38_primitiveCharacterOne.1
  have hsplit : Finset.Ioc 0 Q \ {1} = Finset.Ioc 1 Q := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_singleton]
    omega
  calc
    (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanTwistedSumTwoEndpointMaximum V x q chi.1) =
        (1 : ℝ) / ((1 : ℕ).totient : ℝ) *
            ∑ chi : primitiveCharacters 1,
              vaughanTwistedSumTwoEndpointMaximum V x 1 chi.1 +
          ∑ q ∈ Finset.Ioc 1 Q,
            (q : ℝ) / (q.totient : ℝ) *
              ∑ chi : primitiveCharacters q,
                vaughanTwistedSumTwoEndpointMaximum V x q chi.1 := by
      rw [← hsplit, Finset.sdiff_singleton_eq_erase]
      simpa only [Nat.cast_one] using
        (Finset.add_sum_erase (M := ℝ) (Finset.Ioc 0 Q)
        (fun q : ℕ ↦
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : primitiveCharacters q,
              vaughanTwistedSumTwoEndpointMaximum V x q chi.1) hone).symm
    _ < (x : ℝ) * (Real.log ((x : ℝ) * V)) ^ 2 +
        (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V *
          (Real.log ((x : ℝ) * V)) ^ 2 :=
      add_lt_add_of_lt_of_le honeValue
        (bv38_sum_weightedPrimitiveVaughanTwistedSumTwoEndpointMaximum_rest_le
          hx hV hQsqrt)
    _ = ((x : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V) *
        (Real.log ((x : ℝ) * V)) ^ 2 := by ring
end
end BoundedGaps.Maynard
end ImportedBV38
section ImportedBV39
namespace BoundedGaps.Maynard
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable def vaughanThirdCoefficient
    (U V : ℝ) (t : ℕ) : ℝ :=
  ∑ md ∈ t.divisorsAntidiagonal.filter
      (fun md : ℕ × ℕ ↦
        (md.1 : ℝ) ≤ U ∧ (md.2 : ℝ) ≤ V),
    ArithmeticFunction.vonMangoldt md.1 *
      (ArithmeticFunction.moebius md.2 : ℝ)
theorem abs_vaughanThirdCoefficient_le_log
    (U V : ℝ) (t : ℕ) :
    |vaughanThirdCoefficient U V t| ≤ Real.log t := by
  unfold vaughanThirdCoefficient
  calc
    |∑ md ∈ t.divisorsAntidiagonal.filter
        (fun md : ℕ × ℕ ↦ (md.1 : ℝ) ≤ U ∧ (md.2 : ℝ) ≤ V),
        ArithmeticFunction.vonMangoldt md.1 *
          (ArithmeticFunction.moebius md.2 : ℝ)| ≤
      ∑ md ∈ t.divisorsAntidiagonal.filter
        (fun md : ℕ × ℕ ↦ (md.1 : ℝ) ≤ U ∧ (md.2 : ℝ) ≤ V),
        |ArithmeticFunction.vonMangoldt md.1 *
          (ArithmeticFunction.moebius md.2 : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ md ∈ t.divisorsAntidiagonal.filter
        (fun md : ℕ × ℕ ↦ (md.1 : ℝ) ≤ U ∧ (md.2 : ℝ) ≤ V),
        ArithmeticFunction.vonMangoldt md.1 := by
      apply Finset.sum_le_sum
      intro md _hmd
      have hmuInt := ArithmeticFunction.abs_moebius_le_one (n := md.2)
      have hmu : |(ArithmeticFunction.moebius md.2 : ℝ)| ≤ 1 := by
        exact_mod_cast hmuInt
      rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      simpa using mul_le_mul_of_nonneg_left hmu
        ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ ∑ md ∈ t.divisorsAntidiagonal,
        ArithmeticFunction.vonMangoldt md.1 := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun md _hmd _hnot ↦ ArithmeticFunction.vonMangoldt_nonneg)
    _ = ∑ m ∈ t.divisors, ArithmeticFunction.vonMangoldt m := by
      exact Nat.sum_divisorsAntidiagonal
        (fun m _d ↦ ArithmeticFunction.vonMangoldt m)
    _ = Real.log t := ArithmeticFunction.vonMangoldt_sum
theorem norm_vaughanThirdCoefficient_le_log
    (U V : ℝ) (t : ℕ) :
    ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ)‖ ≤ Real.log t := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_vaughanThirdCoefficient_le_log U V t
theorem norm_vaughanThirdCoefficient_mul_character_le_log
    (U V : ℝ) (t q : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ) * χ t‖ ≤ Real.log t := by
  rw [norm_mul]
  calc
    ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ)‖ * ‖χ t‖ ≤
        ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ)‖ * 1 :=
      mul_le_mul_of_nonneg_left (χ.norm_le_one t) (norm_nonneg _)
    _ = ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ)‖ := mul_one _
    _ ≤ Real.log t := norm_vaughanThirdCoefficient_le_log U V t
theorem norm_vaughanThirdCoefficient_le_log_cutoff
    {U V : ℝ} {t : ℕ} (ht : 0 < t) (htU : (t : ℝ) ≤ U) :
    ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ)‖ ≤ Real.log U := by
  exact (norm_vaughanThirdCoefficient_le_log U V t).trans
    (Real.log_le_log (by exact_mod_cast ht) htU)
theorem norm_vaughanThirdCoefficient_mul_character_le_log_cutoff
    {U V : ℝ} {t q : ℕ} (χ : DirichletCharacter ℂ q)
    (ht : 0 < t) (htU : (t : ℝ) ≤ U) :
    ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ) * χ t‖ ≤ Real.log U := by
  exact (norm_vaughanThirdCoefficient_mul_character_le_log U V t q χ).trans
    (Real.log_le_log (by exact_mod_cast ht) htU)
end BoundedGaps.Maynard
end ImportedBV39
section ImportedBV40
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
def vaughanThirdSmallIndices (U : ℝ) (y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 y).filter (fun t : ℕ ↦ (t : ℝ) ≤ U)
def vaughanThirdLargeIndices (U V : ℝ) (y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 y).filter
    (fun t : ℕ ↦ U < (t : ℝ) ∧ (t : ℝ) ≤ U * V)
noncomputable def vaughanTwistedSumThreeSmall
    (U V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ t ∈ vaughanThirdSmallIndices U y,
    ((vaughanThirdCoefficient U V t : ℝ) : ℂ) * χ t *
      dirichletCharacterIntervalSum 1 (y / t) q χ
noncomputable def vaughanTwistedSumThreeLarge
    (U V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ t ∈ vaughanThirdLargeIndices U V y,
    ((vaughanThirdCoefficient U V t : ℝ) : ℂ) * χ t *
      dirichletCharacterIntervalSum 1 (y / t) q χ
private theorem bv40_mem_positiveFactorPairs_iff
    {y : ℕ} (p : ℕ × ℕ) :
    p ∈ positiveFactorPairs y ↔
      p.1 ∈ Finset.Icc 1 y ∧ p.2 ∈ Finset.Icc 1 (y / p.1) := by
  constructor
  · intro hp
    rcases Finset.mem_filter.mp hp with ⟨hp, hprod⟩
    rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
    rw [Finset.mem_Ioc] at hp₁ hp₂
    exact ⟨Finset.mem_Icc.mpr ⟨hp₁.1, hp₁.2⟩,
      Finset.mem_Icc.mpr ⟨hp₂.1,
        (Nat.le_div_iff_mul_le hp₁.1).mpr (by simpa [Nat.mul_comm] using hprod)⟩⟩
  · rintro ⟨ht, hr⟩
    rw [Finset.mem_Icc] at ht hr
    have hprod : p.1 * p.2 ≤ y := by
      simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le ht.1).mp hr.2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Ioc.mpr ht,
          Finset.mem_Ioc.mpr
            ⟨hr.1, hr.2.trans (Nat.div_le_self y p.1)⟩⟩,
        hprod⟩
theorem neg_vaughanTwistedSumThree_eq_allCoefficientPrefixSums
    (U V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    -vaughanTwistedSumThree U V y q χ =
      ∑ t ∈ Finset.Icc 1 y,
        ((vaughanThirdCoefficient U V t : ℝ) : ℂ) * χ t *
          dirichletCharacterIntervalSum 1 (y / t) q χ := by
  unfold vaughanTwistedSumThree
  change -(∑ n ∈ Finset.Icc 1 y,
      χ n * ((-∑ tr ∈ n.divisorsAntidiagonal,
        vaughanThirdCoefficient U V tr.1 : ℝ) : ℂ)) = _
  rw [← Finset.sum_neg_distrib]
  calc
    (∑ n ∈ Finset.Icc 1 y,
        -(χ n * ((-∑ tr ∈ n.divisorsAntidiagonal,
          vaughanThirdCoefficient U V tr.1 : ℝ) : ℂ))) =
        ∑ n ∈ Finset.Icc 1 y,
          ∑ tr ∈ n.divisorsAntidiagonal,
            χ n * ((vaughanThirdCoefficient U V tr.1 : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [Complex.ofReal_neg, Complex.ofReal_sum]
      simp only [mul_neg, neg_neg]
      rw [Finset.mul_sum]
    _ = ∑ n ∈ Finset.Ioc 0 y,
        ∑ tr ∈ n.divisorsAntidiagonal,
          χ (tr.1 * tr.2) *
            ((vaughanThirdCoefficient U V tr.1 : ℝ) : ℂ) := by
      rw [show Finset.Icc 1 y = Finset.Ioc 0 y by
        simpa using Finset.Icc_succ_left_eq_Ioc 0 y]
      apply Finset.sum_congr rfl
      intro n _hn
      apply Finset.sum_congr rfl
      intro tr htr
      rw [← (Nat.mem_divisorsAntidiagonal.mp htr).1]
      simp only [Nat.cast_mul]
    _ = ∑ tr ∈ positiveFactorPairs y,
        χ (tr.1 * tr.2) *
          ((vaughanThirdCoefficient U V tr.1 : ℝ) : ℂ) :=
      sum_divisorsAntidiagonal_up_to_eq_sum_positiveFactorPairs
        (fun t r ↦
          χ (t * r) * ((vaughanThirdCoefficient U V t : ℝ) : ℂ))
    _ = ∑ t ∈ Finset.Icc 1 y,
        ∑ r ∈ Finset.Icc 1 (y / t),
          χ (t * r) *
            ((vaughanThirdCoefficient U V t : ℝ) : ℂ) := by
      exact Finset.sum_finset_product
        (positiveFactorPairs y) (Finset.Icc 1 y)
        (fun t ↦ Finset.Icc 1 (y / t)) bv40_mem_positiveFactorPairs_iff
    _ = ∑ t ∈ Finset.Icc 1 y,
        ((vaughanThirdCoefficient U V t : ℝ) : ℂ) * χ t *
          dirichletCharacterIntervalSum 1 (y / t) q χ := by
      unfold dirichletCharacterIntervalSum
      apply Finset.sum_congr rfl
      intro t _ht
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _hr
      rw [map_mul]
      ring
theorem vaughanThirdCoefficient_eq_zero_of_cutoffProduct_lt
    {U V : ℝ} (hU : 0 ≤ U) (_hV : 0 ≤ V) {t : ℕ}
    (ht : U * V < (t : ℝ)) :
    vaughanThirdCoefficient U V t = 0 := by
  unfold vaughanThirdCoefficient
  apply Finset.sum_eq_zero
  intro md hmd
  rcases Finset.mem_filter.mp hmd with ⟨hmd, hcut⟩
  have hanti := Nat.mem_divisorsAntidiagonal.mp hmd
  have hle : (t : ℝ) ≤ U * V := by
    calc
      (t : ℝ) = (md.1 : ℝ) * (md.2 : ℝ) := by
        exact_mod_cast hanti.1.symm
      _ ≤ U * V := mul_le_mul hcut.1 hcut.2 (Nat.cast_nonneg _) hU
  exact False.elim ((not_le_of_gt ht) hle)
theorem neg_vaughanTwistedSumThree_eq_coefficientPrefixSums
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    -vaughanTwistedSumThree U V y q χ =
      ∑ t ∈ (Finset.Icc 1 y).filter
          (fun t : ℕ ↦ (t : ℝ) ≤ U * V),
        ((vaughanThirdCoefficient U V t : ℝ) : ℂ) * χ t *
          dirichletCharacterIntervalSum 1 (y / t) q χ := by
  rw [neg_vaughanTwistedSumThree_eq_allCoefficientPrefixSums]
  symm
  apply Finset.sum_filter_of_ne
  intro t _ht hterm
  by_contra htUV
  have hzero := vaughanThirdCoefficient_eq_zero_of_cutoffProduct_lt
    (zero_le_one.trans hU) (zero_le_one.trans hV) (lt_of_not_ge htUV)
  simp [hzero] at hterm
theorem neg_vaughanTwistedSumThree_eq_small_add_large
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    -vaughanTwistedSumThree U V y q χ =
      vaughanTwistedSumThreeSmall U V y q χ +
        vaughanTwistedSumThreeLarge U V y q χ := by
  let f : ℕ → ℂ := fun t ↦
    ((vaughanThirdCoefficient U V t : ℝ) : ℂ) * χ t *
      dirichletCharacterIntervalSum 1 (y / t) q χ
  have hUUV : U ≤ U * V := by
    calc
      U = U * 1 := (mul_one U).symm
      _ ≤ U * V := mul_le_mul_of_nonneg_left hV (zero_le_one.trans hU)
  have hunion :
      vaughanThirdSmallIndices U y ∪ vaughanThirdLargeIndices U V y =
        (Finset.Icc 1 y).filter (fun t : ℕ ↦ (t : ℝ) ≤ U * V) := by
    ext t
    simp only [vaughanThirdSmallIndices, vaughanThirdLargeIndices,
      Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨ht, htU⟩ | ⟨ht, _htU, htUV⟩)
      · exact ⟨ht, htU.trans hUUV⟩
      · exact ⟨ht, htUV⟩
    · rintro ⟨ht, htUV⟩
      by_cases htU : (t : ℝ) ≤ U
      · exact Or.inl ⟨ht, htU⟩
      · exact Or.inr ⟨ht, lt_of_not_ge htU, htUV⟩
  have hdisjoint :
      Disjoint (vaughanThirdSmallIndices U y)
        (vaughanThirdLargeIndices U V y) := by
    rw [Finset.disjoint_left]
    intro t htSmall htLarge
    exact (not_lt_of_ge (Finset.mem_filter.mp htSmall).2)
      (Finset.mem_filter.mp htLarge).2.1
  rw [neg_vaughanTwistedSumThree_eq_coefficientPrefixSums hU hV]
  change (∑ t ∈ (Finset.Icc 1 y).filter
      (fun t : ℕ ↦ (t : ℝ) ≤ U * V), f t) = _
  rw [← hunion, Finset.sum_union hdisjoint]
  rfl
theorem card_vaughanThirdSmallIndices_le_cutoff
    {U : ℝ} (hU : 1 ≤ U) (y : ℕ) :
    ((vaughanThirdSmallIndices U y).card : ℝ) ≤ U := by
  have hsubset :
      vaughanThirdSmallIndices U y ⊆ Finset.Icc 1 ⌊U⌋₊ := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨ht, htU⟩
    exact Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp ht).1, Nat.le_floor htU⟩
  have hcard := Finset.card_le_card hsubset
  calc
    ((vaughanThirdSmallIndices U y).card : ℝ) ≤
        ((Finset.Icc 1 ⌊U⌋₊).card : ℝ) := by exact_mod_cast hcard
    _ = (⌊U⌋₊ : ℝ) := by simp [Nat.card_Icc]
    _ ≤ U := Nat.floor_le (zero_le_one.trans hU)
end
end BoundedGaps.Maynard
end ImportedBV40
section ImportedBV41
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
theorem norm_vaughanTwistedSumThreeSmall_le_log_mul_sum_prefix
    {U V : ℝ} {y q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖vaughanTwistedSumThreeSmall U V y q χ‖ ≤
      Real.log U *
        ∑ t ∈ vaughanThirdSmallIndices U y,
          ‖dirichletCharacterIntervalSum 1 (y / t) q χ‖ := by
  unfold vaughanTwistedSumThreeSmall
  calc
    ‖∑ t ∈ vaughanThirdSmallIndices U y,
        ((vaughanThirdCoefficient U V t : ℝ) : ℂ) * χ t *
          dirichletCharacterIntervalSum 1 (y / t) q χ‖ ≤
        ∑ t ∈ vaughanThirdSmallIndices U y,
          ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ) * χ t *
            dirichletCharacterIntervalSum 1 (y / t) q χ‖ :=
      norm_sum_le _ _
    _ ≤ ∑ t ∈ vaughanThirdSmallIndices U y,
        Real.log U *
          ‖dirichletCharacterIntervalSum 1 (y / t) q χ‖ := by
      apply Finset.sum_le_sum
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨hty, htU⟩
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (norm_vaughanThirdCoefficient_mul_character_le_log_cutoff χ
          (Finset.mem_Icc.mp hty).1 htU)
        (norm_nonneg _)
    _ = Real.log U *
        ∑ t ∈ vaughanThirdSmallIndices U y,
          ‖dirichletCharacterIntervalSum 1 (y / t) q χ‖ := by
      rw [Finset.mul_sum]
private theorem bv41_norm_dirichletCharacterPrefixSum_le_upper
    {b q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖dirichletCharacterIntervalSum 1 b q χ‖ ≤ (b : ℝ) := by
  rw [dirichletCharacterIntervalSum]
  calc
    ‖∑ n ∈ Finset.Icc 1 b, χ n‖ ≤
        ∑ n ∈ Finset.Icc 1 b, ‖χ n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 b, (1 : ℝ) := by
      gcongr with n _hn
      exact χ.norm_le_one n
    _ = ((Finset.Icc 1 b).card : ℝ) := by simp
    _ = (b : ℝ) := by simp [Nat.card_Icc]
theorem norm_vaughanTwistedSumThreeSmall_level_one_le_endpoint_mul_log_mul_one_add_log
    {U V : ℝ} {y : ℕ} (hU : 1 ≤ U)
    (χ : DirichletCharacter ℂ 1) :
    ‖vaughanTwistedSumThreeSmall U V y 1 χ‖ ≤
      (y : ℝ) * Real.log U * (1 + Real.log U) := by
  have hlogU : 0 ≤ Real.log U := Real.log_nonneg hU
  calc
    ‖vaughanTwistedSumThreeSmall U V y 1 χ‖ ≤
        Real.log U *
          ∑ t ∈ vaughanThirdSmallIndices U y,
            ‖dirichletCharacterIntervalSum 1 (y / t) 1 χ‖ :=
      norm_vaughanTwistedSumThreeSmall_le_log_mul_sum_prefix χ
    _ ≤ Real.log U *
        ∑ t ∈ vaughanThirdSmallIndices U y,
          (y : ℝ) * ((t : ℝ))⁻¹ := by
      gcongr with t _ht
      calc
        ‖dirichletCharacterIntervalSum 1 (y / t) 1 χ‖ ≤
            ((y / t : ℕ) : ℝ) :=
          bv41_norm_dirichletCharacterPrefixSum_le_upper χ
        _ ≤ (y : ℝ) / (t : ℝ) := Nat.cast_div_le
        _ = (y : ℝ) * ((t : ℝ))⁻¹ := by rw [div_eq_mul_inv]
    _ = (y : ℝ) * Real.log U *
        ∑ t ∈ vaughanThirdSmallIndices U y, ((t : ℝ))⁻¹ := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ (y : ℝ) * Real.log U * (1 + Real.log U) := by
      gcongr
      simpa [vaughanThirdSmallIndices, vaughanSecondTermIndices] using
        sum_inv_vaughanSecondTermIndices_le_one_add_log hU y
theorem norm_vaughanTwistedSumThreeSmall_level_one_lt_endpoint_mul_log_sq
    {U V : ℝ} {x y : ℕ}
    (hx : 4 ≤ x) (hU : 1 ≤ U) (hyx : y ≤ x)
    (χ : DirichletCharacter ℂ 1) :
    ‖vaughanTwistedSumThreeSmall U V y 1 χ‖ <
      (x : ℝ) * (Real.log ((x : ℝ) * U)) ^ 2 := by
  have hxpos : (0 : ℝ) < x := by
    exact_mod_cast (show 0 < x by omega)
  have hxone : (1 : ℝ) < x := by
    exact_mod_cast (show 1 < x by omega)
  have hUpos : (0 : ℝ) < U := zero_lt_one.trans_le hU
  have hlogU : 0 ≤ Real.log U := Real.log_nonneg hU
  have hlogTwo : (2 / 3 : ℝ) < Real.log 2 := by
    convert Real.lt_log_one_add_of_pos (x := (1 : ℝ)) (by norm_num) using 1 <;>
      norm_num
  have hlogFour : (4 / 3 : ℝ) < Real.log 4 := by
    calc
      (4 / 3 : ℝ) = 2 * (2 / 3) := by ring
      _ < 2 * Real.log 2 := by nlinarith
      _ = Real.log 4 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num,
          Real.log_mul (by norm_num) (by norm_num)]
        ring
  have hlogFourLe : Real.log (4 : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hx)
  have hlogx : 1 < Real.log (x : ℝ) := by linarith
  have hlogStrict :
      Real.log U * (1 + Real.log U) <
        (Real.log ((x : ℝ) * U)) ^ 2 := by
    rw [Real.log_mul hxpos.ne' hUpos.ne']
    have hterm :
        0 ≤ Real.log U * (2 * Real.log (x : ℝ) - 1) :=
      mul_nonneg hlogU (by linarith)
    have hsquare : 0 < (Real.log (x : ℝ)) ^ 2 :=
      sq_pos_of_pos (zero_lt_one.trans hlogx)
    nlinarith
  have hfactor :
      0 ≤ Real.log U * (1 + Real.log U) := by positivity
  calc
    ‖vaughanTwistedSumThreeSmall U V y 1 χ‖ ≤
        (y : ℝ) * Real.log U * (1 + Real.log U) :=
      norm_vaughanTwistedSumThreeSmall_level_one_le_endpoint_mul_log_mul_one_add_log
        hU χ
    _ ≤ (x : ℝ) * (Real.log U * (1 + Real.log U)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hyx) hfactor
    _ < (x : ℝ) * (Real.log ((x : ℝ) * U)) ^ 2 :=
      mul_lt_mul_of_pos_left hlogStrict hxpos
theorem norm_vaughanTwistedSumThreeSmall_lt_sqrt_mul_cutoff_mul_log_sq
    {Q U V : ℝ} {x y q : ℕ}
    (hx : 4 ≤ x) (hU : 1 ≤ U)
    (hq : 1 < q) (hqQ : (q : ℝ) ≤ Q)
    (hQsqrt : Q ≤ Real.sqrt (x : ℝ))
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ‖vaughanTwistedSumThreeSmall U V y q χ‖ <
      Real.sqrt (q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast Nat.zero_lt_of_lt hq
  have hsqrtq : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.2 hqpos
  have hlogq : 0 < Real.log (q : ℝ) :=
    Real.log_pos (by exact_mod_cast hq)
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  have hlogU : 0 ≤ Real.log U := Real.log_nonneg hU
  have hxone : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hsqrtxlt : Real.sqrt (x : ℝ) < (x : ℝ) :=
    Real.sqrt_lt_self_iff.mpr hxone
  have hxUpos : 0 < (x : ℝ) * U := by positivity
  have hU_lt_xU : U < (x : ℝ) * U := by nlinarith
  have hq_lt_xU : (q : ℝ) < (x : ℝ) * U :=
    (hqQ.trans hQsqrt).trans_lt (hsqrtxlt.trans_le (by nlinarith))
  have hlogU_lt : Real.log U < Real.log ((x : ℝ) * U) :=
    Real.strictMonoOn_log hUpos hxUpos hU_lt_xU
  have hlogq_lt : Real.log (q : ℝ) < Real.log ((x : ℝ) * U) :=
    Real.strictMonoOn_log hqpos hxUpos hq_lt_xU
  have hlogxUpos : 0 < Real.log ((x : ℝ) * U) :=
    Real.log_pos (hxone.trans_le (by nlinarith))
  have hlogs :
      Real.log U * Real.log (q : ℝ) <
        (Real.log ((x : ℝ) * U)) ^ 2 := by
    calc
      Real.log U * Real.log (q : ℝ) <
          Real.log ((x : ℝ) * U) * Real.log (q : ℝ) :=
        mul_lt_mul_of_pos_right hlogU_lt hlogq
      _ < Real.log ((x : ℝ) * U) * Real.log ((x : ℝ) * U) :=
        mul_lt_mul_of_pos_left hlogq_lt hlogxUpos
      _ = (Real.log ((x : ℝ) * U)) ^ 2 := by ring
  have hprefix (t : ℕ) (_ht : t ∈ vaughanThirdSmallIndices U y) :
      ‖dirichletCharacterIntervalSum 1 (y / t) q χ‖ ≤
        Real.sqrt (q : ℝ) * Real.log (q : ℝ) :=
    (norm_dirichletCharacterIntervalSum_lt_sqrt_mul_log
      hq χ hχ 1 (y / t)).le
  calc
    ‖vaughanTwistedSumThreeSmall U V y q χ‖ ≤
        Real.log U *
          ∑ t ∈ vaughanThirdSmallIndices U y,
            ‖dirichletCharacterIntervalSum 1 (y / t) q χ‖ :=
      norm_vaughanTwistedSumThreeSmall_le_log_mul_sum_prefix χ
    _ ≤ Real.log U *
        ∑ _t ∈ vaughanThirdSmallIndices U y,
          Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
      gcongr with t ht
      exact hprefix t ht
    _ = Real.log U * ((vaughanThirdSmallIndices U y).card : ℝ) *
        (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) := by
      simp [mul_assoc]
    _ ≤ Real.log U * U *
        (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) := by
      gcongr
      exact card_vaughanThirdSmallIndices_le_cutoff hU y
    _ = Real.sqrt (q : ℝ) * U *
        (Real.log U * Real.log (q : ℝ)) := by ring
    _ < Real.sqrt (q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
      gcongr
end
end BoundedGaps.Maynard
end ImportedBV41
section ImportedBV42
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
private noncomputable def bv42_primitiveCharacterOne : primitiveCharacters 1 :=
  ⟨(1 : DirichletCharacter ℂ 1),
    DirichletCharacter.isPrimitive_one_level_one⟩
private noncomputable local instance bv42_primitiveCharactersOneUnique :
    Unique (primitiveCharacters 1) where
  default := bv42_primitiveCharacterOne
  uniq χ := by
    apply Subtype.ext
    exact DirichletCharacter.level_one χ.1
noncomputable def vaughanTwistedSumThreeSmallEndpointMaximum
    (U V : ℝ) (x q : ℕ) (χ : DirichletCharacter ℂ q) : ℝ :=
  if hx : 1 ≤ x then
    (Finset.Icc 1 x).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
      (fun y ↦ ‖vaughanTwistedSumThreeSmall U V y q χ‖)
  else 0
theorem vaughanTwistedSumThreeSmallEndpointMaximum_level_one_lt_endpoint_mul_log_sq
    {U V : ℝ} {x : ℕ} (hx : 4 ≤ x) (hU : 1 ≤ U)
    (χ : DirichletCharacter ℂ 1) :
    vaughanTwistedSumThreeSmallEndpointMaximum U V x 1 χ <
      (x : ℝ) * (Real.log ((x : ℝ) * U)) ^ 2 := by
  unfold vaughanTwistedSumThreeSmallEndpointMaximum
  rw [dif_pos (by omega)]
  apply (Finset.sup'_lt_iff _).2
  intro y hy
  exact norm_vaughanTwistedSumThreeSmall_level_one_lt_endpoint_mul_log_sq
    hx hU (Finset.mem_Icc.mp hy).2 χ
theorem vaughanTwistedSumThreeSmallEndpointMaximum_lt_sqrt_mul_cutoff_mul_log_sq
    {Q U V : ℝ} {x q : ℕ}
    (hx : 4 ≤ x) (hU : 1 ≤ U)
    (hq : 1 < q) (hqQ : (q : ℝ) ≤ Q)
    (hQsqrt : Q ≤ Real.sqrt (x : ℝ))
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ <
      Real.sqrt (q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
  unfold vaughanTwistedSumThreeSmallEndpointMaximum
  rw [dif_pos (by omega)]
  apply (Finset.sup'_lt_iff _).2
  intro y _hy
  exact norm_vaughanTwistedSumThreeSmall_lt_sqrt_mul_cutoff_mul_log_sq
    hx hU hq hqQ hQsqrt χ hχ
private theorem bv42_weightedPrimitiveVaughanTwistedSumThreeSmallEndpointMaximum_le
    {U V : ℝ} {x Q q : ℕ}
    (hx : 4 ≤ x) (hU : 1 ≤ U)
    (hq : 1 < q) (hqQ : q ≤ Q)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (q : ℝ) / (q.totient : ℝ) *
        ∑ χ : primitiveCharacters q,
          vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1 ≤
      (q : ℝ) * Real.sqrt (q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
  have hqpos : 0 < q := Nat.zero_lt_of_lt hq
  have hphi : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hqpos
  have hboundNonneg :
      0 ≤ Real.sqrt (q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
    positivity
  have hmass :
      (∑ χ : primitiveCharacters q,
          vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1) ≤
        (q.totient : ℝ) *
          (Real.sqrt (q : ℝ) * U *
            (Real.log ((x : ℝ) * U)) ^ 2) := by
    calc
      (∑ χ : primitiveCharacters q,
          vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1) ≤
          ∑ _χ : primitiveCharacters q,
            Real.sqrt (q : ℝ) * U *
              (Real.log ((x : ℝ) * U)) ^ 2 := by
        apply Finset.sum_le_sum
        intro χ _hχ
        exact
          (vaughanTwistedSumThreeSmallEndpointMaximum_lt_sqrt_mul_cutoff_mul_log_sq
            hx hU hq (by exact_mod_cast hqQ) hQsqrt χ.1 χ.2).le
      _ = (Fintype.card (primitiveCharacters q) : ℝ) *
          (Real.sqrt (q : ℝ) * U *
            (Real.log ((x : ℝ) * U)) ^ 2) := by
        simp
      _ ≤ (q.totient : ℝ) *
          (Real.sqrt (q : ℝ) * U *
            (Real.log ((x : ℝ) * U)) ^ 2) := by
        gcongr
        exact_mod_cast card_primitiveCharacters_le_totient hqpos
  calc
    (q : ℝ) / (q.totient : ℝ) *
        ∑ χ : primitiveCharacters q,
          vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1 ≤
      (q : ℝ) / (q.totient : ℝ) *
        ((q.totient : ℝ) *
          (Real.sqrt (q : ℝ) * U *
            (Real.log ((x : ℝ) * U)) ^ 2)) := by
      gcongr
    _ = (q : ℝ) * Real.sqrt (q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
      field_simp
private theorem bv42_sum_weightedPrimitiveVaughanTwistedSumThreeSmallEndpointMaximum_rest_le
    {U V : ℝ} {x Q : ℕ}
    (hx : 4 ≤ x) (hU : 1 ≤ U)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (∑ q ∈ Finset.Ioc 1 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ χ : primitiveCharacters q,
          vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1) ≤
      (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
  have hUsqrtNonneg :
      0 ≤ Real.sqrt (Q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
    positivity
  calc
    (∑ q ∈ Finset.Ioc 1 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ χ : primitiveCharacters q,
            vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1) ≤
        ∑ q ∈ Finset.Ioc 1 Q,
          (q : ℝ) * Real.sqrt (q : ℝ) * U *
            (Real.log ((x : ℝ) * U)) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      exact bv42_weightedPrimitiveVaughanTwistedSumThreeSmallEndpointMaximum_le
        hx hU (Finset.mem_Ioc.mp hq).1 (Finset.mem_Ioc.mp hq).2 hQsqrt
    _ ≤ ∑ _q ∈ Finset.Ioc 1 Q,
        (Q : ℝ) * Real.sqrt (Q : ℝ) * U *
          (Real.log ((x : ℝ) * U)) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      have hqQ : (q : ℝ) ≤ Q := by
        exact_mod_cast (Finset.mem_Ioc.mp hq).2
      have hsqrt : Real.sqrt (q : ℝ) ≤ Real.sqrt (Q : ℝ) :=
        Real.sqrt_le_sqrt hqQ
      gcongr
    _ ≤ (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        (Finset.Ioc 1 Q).card *
            ((Q : ℝ) * Real.sqrt (Q : ℝ) * U *
              (Real.log ((x : ℝ) * U)) ^ 2) ≤
            (Q : ℝ) *
              ((Q : ℝ) * Real.sqrt (Q : ℝ) * U *
                (Real.log ((x : ℝ) * U)) ^ 2) := by
          gcongr
          exact_mod_cast (show (Finset.Ioc 1 Q).card ≤ Q by
            simp [Nat.card_Ioc])
        _ = (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U *
            (Real.log ((x : ℝ) * U)) ^ 2 := by ring
theorem sum_weightedPrimitiveVaughanTwistedSumThreeSmallEndpointMaximum_lt
    {U V : ℝ} {x Q : ℕ}
    (hx : 4 ≤ x) (hU : 1 ≤ U) (hQ : 2 ≤ Q)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ χ : primitiveCharacters q,
          vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1) <
      ((x : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U) *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
  have hone : 1 ∈ Finset.Ioc 0 Q :=
    Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have honeValue :
      (1 : ℝ) / ((1 : ℕ).totient : ℝ) *
          ∑ χ : primitiveCharacters 1,
            vaughanTwistedSumThreeSmallEndpointMaximum U V x 1 χ.1 <
        (x : ℝ) * (Real.log ((x : ℝ) * U)) ^ 2 := by
    simp only [Nat.totient_one, Nat.cast_one, div_one, one_mul]
    rw [Fintype.sum_unique]
    exact
      vaughanTwistedSumThreeSmallEndpointMaximum_level_one_lt_endpoint_mul_log_sq
        hx hU bv42_primitiveCharacterOne.1
  have hsplit : Finset.Ioc 0 Q \ {1} = Finset.Ioc 1 Q := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_singleton]
    omega
  calc
    (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ χ : primitiveCharacters q,
            vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1) =
        (1 : ℝ) / ((1 : ℕ).totient : ℝ) *
            ∑ χ : primitiveCharacters 1,
              vaughanTwistedSumThreeSmallEndpointMaximum U V x 1 χ.1 +
          ∑ q ∈ Finset.Ioc 1 Q,
            (q : ℝ) / (q.totient : ℝ) *
              ∑ χ : primitiveCharacters q,
                vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1 := by
      rw [← hsplit, Finset.sdiff_singleton_eq_erase]
      simpa only [Nat.cast_one] using
        (Finset.add_sum_erase (M := ℝ) (Finset.Ioc 0 Q)
        (fun q : ℕ ↦
          (q : ℝ) / (q.totient : ℝ) *
            ∑ χ : primitiveCharacters q,
              vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1) hone).symm
    _ < (x : ℝ) * (Real.log ((x : ℝ) * U)) ^ 2 +
        (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U *
          (Real.log ((x : ℝ) * U)) ^ 2 :=
      add_lt_add_of_lt_of_le honeValue
        (bv42_sum_weightedPrimitiveVaughanTwistedSumThreeSmallEndpointMaximum_rest_le
          hx hU hQsqrt)
    _ = ((x : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U) *
        (Real.log ((x : ℝ) * U)) ^ 2 := by ring
end
end BoundedGaps.Maynard
end ImportedBV42
section ImportedBV43
open scoped ComplexConjugate
open Finset Matrix
noncomputable section
namespace BoundedGaps.Maynard
noncomputable def cosecantBilinearForm
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ r, ∑ s ∈ Finset.univ.erase r,
    u r * star (u s) *
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)
namespace CosecantHilbert
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def cosecantKernel (x : ι → ℝ) : Matrix ι ι ℂ := fun r s =>
  if r = s then 0
  else (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)
def hermitianCosecantKernel (x : ι → ℝ) : Matrix ι ι ℂ :=
  Complex.I • cosecantKernel x
def sourceRowSum (x : ι → ℝ) (u : ι → ℂ) (s : ι) : ℂ :=
  ∑ r ∈ Finset.univ.erase s,
    u r * (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)
omit [Fintype ι] in
lemma cosecantKernel_diag (x : ι → ℝ) (r : ι) : cosecantKernel x r r = 0 := by
  simp [cosecantKernel]
omit [Fintype ι] in
lemma cosecantKernel_swap (x : ι → ℝ) (r s : ι) :
    cosecantKernel x s r = -cosecantKernel x r s := by
  by_cases hrs : r = s
  · subst s
    simp [cosecantKernel]
  · rw [cosecantKernel, cosecantKernel, if_neg hrs, if_neg (Ne.symm hrs)]
    rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.sin_neg, inv_neg]
    norm_cast
omit [Fintype ι] in
lemma star_cosecantKernel (x : ι → ℝ) (r s : ι) :
    star (cosecantKernel x r s) = cosecantKernel x r s := by
  by_cases hrs : r = s
  · subst s
    simp [cosecantKernel]
  · rw [cosecantKernel, if_neg hrs]
    exact Complex.conj_ofReal _
omit [Fintype ι] in
lemma hermitianCosecantKernel_isHermitian (x : ι → ℝ) :
    (hermitianCosecantKernel x).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro r s
  change star (Complex.I * (cosecantKernel x) s r) =
    Complex.I * (cosecantKernel x) r s
  calc
    star (Complex.I * (cosecantKernel x) s r) =
        star Complex.I * star ((cosecantKernel x) s r) := by rw [star_mul']
    _ = (-Complex.I) * (cosecantKernel x) s r := by
      rw [show star Complex.I = -Complex.I by exact Complex.conj_I,
        star_cosecantKernel]
    _ = (-Complex.I) * (-(cosecantKernel x) r s) := by
      rw [cosecantKernel_swap]
    _ = Complex.I * (cosecantKernel x) r s := by ring
lemma sourceRowSum_eq_neg_mulVec (x : ι → ℝ) (u : ι → ℂ) (s : ι) :
    sourceRowSum x u s = -(cosecantKernel x *ᵥ u) s := by
  have hdiag : (cosecantKernel x) s s * u s = 0 := by
    rw [cosecantKernel_diag, zero_mul]
  have hsum :
      ∑ i ∈ Finset.univ.erase s, (cosecantKernel x) s i * u i =
        ∑ i, (cosecantKernel x) s i * u i :=
    Finset.sum_erase Finset.univ hdiag
  rw [sourceRowSum, mulVec, dotProduct, ← hsum]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  have hrs : r ≠ s := Finset.ne_of_mem_erase hr
  rw [show (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) =
      (cosecantKernel x) r s by simp [cosecantKernel, hrs]]
  rw [cosecantKernel_swap]
  ring
lemma sourceRowSum_of_eigenvector
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : hermitianCosecantKernel x *ᵥ u = (μ : ℂ) • u) (s : ι) :
    sourceRowSum x u s = Complex.I * μ * u s := by
  have hs := congr_fun hu s
  rw [sourceRowSum_eq_neg_mulVec]
  have hs' : Complex.I * (cosecantKernel x *ᵥ u) s = (μ : ℂ) * u s := by
    simpa only [hermitianCosecantKernel, smul_mulVec, Pi.smul_apply, smul_eq_mul]
      using hs
  calc
    -(cosecantKernel x *ᵥ u) s =
        Complex.I * (Complex.I * (cosecantKernel x *ᵥ u) s) := by
          rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    _ = Complex.I * ((μ : ℂ) * u s) := by rw [hs']
    _ = Complex.I * μ * u s := by ring
lemma sum_erase_eq_sum_ite (a : ι) (f : ι → ℂ) :
    ∑ b ∈ Finset.univ.erase a, f b = ∑ b, if b = a then 0 else f b := by
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, zero_add]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Finset.mem_univ]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₂, h₁⟩
lemma cosecantBilinearForm_eq_sum_star_mul_sourceRowSum
    (x : ι → ℝ) (u : ι → ℂ) :
    cosecantBilinearForm x u = ∑ s, star (u s) * sourceRowSum x u s := by
  simp_rw [cosecantBilinearForm, sourceRowSum, Finset.mul_sum,
    sum_erase_eq_sum_ite]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hrs : r = s
  · subst s
    simp
  · simp [hrs, Ne.symm hrs]
    ring
end CosecantHilbert
end BoundedGaps.Maynard
end
end ImportedBV43
section ImportedBV44
open scoped ComplexConjugate
open Finset Matrix
noncomputable section
namespace BoundedGaps.Maynard.CosecantHilbert
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
section SourceCancellation
def conjugateCosecantRow (x : ι → ℝ) (u : ι → ℂ) (r : ι) : ℂ :=
  ∑ s ∈ Finset.univ.erase r,
    star (u s) * (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)
def montgomeryVaughanS1 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ r, ∑ s ∈ Finset.univ.erase r,
    star (u s) * u s *
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) ^ 2
def montgomeryVaughanS2 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ r, ∑ s ∈ Finset.univ.erase r,
    ∑ t ∈ (Finset.univ.erase r).erase s,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
        (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ)
lemma cauchyEnergy_eq_S1_add_S2 (x : ι → ℝ) (u : ι → ℂ) :
    (∑ r, (Complex.normSq (conjugateCosecantRow x u r) : ℂ)) =
      montgomeryVaughanS1 x u + montgomeryVaughanS2 x u := by
  rw [montgomeryVaughanS1, montgomeryVaughanS2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.sum_add_distrib]
  rw [conjugateCosecantRow, Complex.normSq_eq_conj_mul_self]
  rw [mul_comm]
  simp only [map_sum, map_mul, Complex.conj_ofReal]
  simp_rw [starRingEnd_apply, star_star]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mul_sum]
  have hsmem : s ∈ Finset.univ.erase r := hs
  rw [← Finset.sum_erase_add (Finset.univ.erase r)
    (fun t =>
      star (u s) *
        ↑(Real.sin (Real.pi * (x r - x s)))⁻¹ *
        (u t * ↑(Real.sin (Real.pi * (x r - x t)))⁻¹)) hsmem]
  ring_nf
lemma offDiagonal_sum_comm (f : ι → ι → ℂ) :
    (∑ s, ∑ r ∈ Finset.univ.erase s, f r s) =
      ∑ r, ∑ s ∈ Finset.univ.erase r, f r s := by
  simp_rw [sum_erase_eq_sum_ite]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  by_cases h : r = s
  · subst s
    simp
  · simp [h, Ne.symm h]
omit [Fintype ι] in
private lemma bv44_sum_erase_eq_sum_ite_on (S : Finset ι) (a : ι) (f : ι → ℂ) :
    ∑ b ∈ S.erase a, f b = ∑ b ∈ S, if b = a then 0 else f b := by
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, zero_add]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₂, h₁⟩
omit [Fintype ι] in
lemma offDiagonal_sum_comm_on (S : Finset ι) (f : ι → ι → ℂ) :
    (∑ s ∈ S, ∑ r ∈ S.erase s, f s r) =
      ∑ r ∈ S, ∑ s ∈ S.erase r, f s r := by
  simp_rw [bv44_sum_erase_eq_sum_ite_on]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  by_cases h : r = s
  · subst s
    simp
  · simp [h, Ne.symm h]
def cotangentPiDiff (x : ι → ℝ) (r s : ι) : ℝ :=
  Real.cos (Real.pi * (x r - x s)) *
    (Real.sin (Real.pi * (x r - x s)))⁻¹
def CosecantCotangentIdentity (x : ι → ℝ) : Prop :=
  ∀ r s t, r ≠ s → r ≠ t → s ≠ t →
    (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
        (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ) =
      (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        ((cotangentPiDiff x r s : ℂ) - (cotangentPiDiff x r t : ℂ))
end SourceCancellation
end BoundedGaps.Maynard.CosecantHilbert
end
end ImportedBV44
section ImportedBV45
open scoped ComplexConjugate
open Finset Matrix
noncomputable section
namespace BoundedGaps.Maynard.CosecantHilbert
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
section SourceCancellation
private def bv45_montgomeryVaughanA (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ r, ∑ s ∈ Finset.univ.erase r,
    ∑ t ∈ (Finset.univ.erase r).erase s,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (cotangentPiDiff x r s : ℂ)
private def bv45_montgomeryVaughanB (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ r, ∑ s ∈ Finset.univ.erase r,
    ∑ t ∈ (Finset.univ.erase r).erase s,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (cotangentPiDiff x r t : ℂ)
lemma montgomeryVaughanS2_eq_A_sub_B
    (x : ι → ℝ) (u : ι → ℂ) (htrig : CosecantCotangentIdentity x) :
    montgomeryVaughanS2 x u =
      bv45_montgomeryVaughanA x u - bv45_montgomeryVaughanB x u := by
  rw [montgomeryVaughanS2, bv45_montgomeryVaughanA, bv45_montgomeryVaughanB,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have hrs : r ≠ s := Ne.symm (Finset.ne_of_mem_erase hs)
  have htr : t ≠ r := by
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
  have hts : t ≠ s := Finset.ne_of_mem_erase ht
  have hi := htrig r s t hrs (Ne.symm htr) (Ne.symm hts)
  calc
    star (u s) * u t *
        (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
        (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ) =
      (star (u s) * u t) *
        ((((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
        (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ)) := by ring
    _ = (star (u s) * u t) *
        ((((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        ((cotangentPiDiff x r s : ℂ) - (cotangentPiDiff x r t : ℂ))) := by rw [hi]
    _ = star (u s) * u t *
          (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
          (cotangentPiDiff x r s : ℂ) -
        star (u s) * u t *
          (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
          (cotangentPiDiff x r t : ℂ) := by ring
omit [Fintype ι] [DecidableEq ι] in
lemma cotangentPiDiff_swap (x : ι → ℝ) (r s : ι) :
    cotangentPiDiff x s r = -cotangentPiDiff x r s := by
  rw [cotangentPiDiff, cotangentPiDiff]
  rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.cos_neg,
    Real.sin_neg, inv_neg]
  ring
lemma reverseSourceRowSum_eq_neg (x : ι → ℝ) (u : ι → ℂ) (s : ι) :
    (∑ r ∈ Finset.univ.erase s,
      u r * (((Real.sin (Real.pi * (x s - x r)))⁻¹ : ℝ) : ℂ)) =
      -sourceRowSum x u s := by
  rw [sourceRowSum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.sin_neg, inv_neg]
  rw [Complex.ofReal_neg]
  ring
def montgomeryVaughanS3 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ s, ∑ r ∈ Finset.univ.erase s, ∑ t ∈ Finset.univ.erase s,
    star (u s) * u t *
      (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
      (cotangentPiDiff x r s : ℂ)
def montgomeryVaughanS4 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ t, ∑ r ∈ Finset.univ.erase t, ∑ s ∈ Finset.univ.erase t,
    star (u s) * u t *
      (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
      (cotangentPiDiff x r t : ℂ)
def montgomeryVaughanS5 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ s, ∑ r ∈ Finset.univ.erase s,
    star (u s) * u r *
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
      (cotangentPiDiff x r s : ℂ)
def cscCotangentKernel (x : ι → ℝ) : Matrix ι ι ℂ := fun s r =>
  if s = r then 0
  else (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
    (cotangentPiDiff x r s : ℂ)
omit [Fintype ι] in
lemma cscCotangentKernel_isHermitian (x : ι → ℝ) :
    (cscCotangentKernel x).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro s r
  by_cases hsr : s = r
  · subst r
    simp [cscCotangentKernel]
  · rw [cscCotangentKernel, cscCotangentKernel, if_neg hsr,
      if_neg (Ne.symm hsr)]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.sin_neg, inv_neg,
      cotangentPiDiff_swap]
    push_cast
    ring
lemma montgomeryVaughanS5_eq_star_dotProduct_mulVec
    (x : ι → ℝ) (u : ι → ℂ) :
    montgomeryVaughanS5 x u = star u ⬝ᵥ (cscCotangentKernel x *ᵥ u) := by
  rw [montgomeryVaughanS5, dotProduct]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro s hs
  have hdiag : (cscCotangentKernel x) s s * u s = 0 := by
    simp [cscCotangentKernel]
  have hsum :
      ∑ r ∈ Finset.univ.erase s, (cscCotangentKernel x) s r * u r =
        ∑ r, (cscCotangentKernel x) s r * u r :=
    Finset.sum_erase Finset.univ hdiag
  rw [← hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hrs : r ≠ s := Finset.ne_of_mem_erase hr
  rw [cscCotangentKernel, if_neg (Ne.symm hrs)]
  rw [Pi.star_apply]
  ring
lemma montgomeryVaughanS5_im (x : ι → ℝ) (u : ι → ℂ) :
    (montgomeryVaughanS5 x u).im = 0 := by
  rw [montgomeryVaughanS5_eq_star_dotProduct_mulVec]
  exact (cscCotangentKernel_isHermitian x).im_star_dotProduct_mulVec_self u
lemma star_montgomeryVaughanS5 (x : ι → ℝ) (u : ι → ℂ) :
    star (montgomeryVaughanS5 x u) = montgomeryVaughanS5 x u := by
  rw [Complex.star_def, Complex.conj_eq_iff_im]
  exact montgomeryVaughanS5_im x u
lemma montgomeryVaughanS5_row_first (x : ι → ℝ) (u : ι → ℂ) :
    montgomeryVaughanS5 x u =
      ∑ r, ∑ s ∈ Finset.univ.erase r,
        star (u s) * u r *
          (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
          (cotangentPiDiff x r s : ℂ) := by
  rw [montgomeryVaughanS5]
  exact offDiagonal_sum_comm (fun r s =>
    star (u s) * u r *
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
      (cotangentPiDiff x r s : ℂ))
lemma montgomeryVaughanS5_same_orientation (x : ι → ℝ) (u : ι → ℂ) :
    montgomeryVaughanS5 x u =
      ∑ r, ∑ t ∈ Finset.univ.erase r,
        star (u r) * u t *
          (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ) *
          (cotangentPiDiff x r t : ℂ) := by
  rw [montgomeryVaughanS5]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro t ht
  rw [show x t - x r = -(x r - x t) by ring, mul_neg, Real.sin_neg, inv_neg,
    Complex.ofReal_neg, cotangentPiDiff_swap, Complex.ofReal_neg]
  ring
private lemma bv45_montgomeryVaughanB_t_first (x : ι → ℝ) (u : ι → ℂ) :
    bv45_montgomeryVaughanB x u =
      ∑ r, ∑ t ∈ Finset.univ.erase r,
        ∑ s ∈ (Finset.univ.erase r).erase t,
          star (u s) * u t *
            (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
            (cotangentPiDiff x r t : ℂ) := by
  rw [bv45_montgomeryVaughanB]
  apply Finset.sum_congr rfl
  intro r hr
  exact offDiagonal_sum_comm_on (Finset.univ.erase r)
    (fun s t =>
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (cotangentPiDiff x r t : ℂ))
lemma montgomeryVaughanS3_eq_A_sub_S5 (x : ι → ℝ) (u : ι → ℂ) :
    montgomeryVaughanS3 x u =
      bv45_montgomeryVaughanA x u - montgomeryVaughanS5 x u := by
  rw [montgomeryVaughanS3]
  calc
    (∑ s, ∑ r ∈ Finset.univ.erase s, ∑ t ∈ Finset.univ.erase s,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (cotangentPiDiff x r s : ℂ)) =
      ∑ r, ∑ s ∈ Finset.univ.erase r, ∑ t ∈ Finset.univ.erase s,
        star (u s) * u t *
          (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
          (cotangentPiDiff x r s : ℂ) :=
        offDiagonal_sum_comm (fun r s =>
          ∑ t ∈ Finset.univ.erase s,
            star (u s) * u t *
              (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
              (cotangentPiDiff x r s : ℂ))
    _ = bv45_montgomeryVaughanA x u - montgomeryVaughanS5 x u := by
      rw [bv45_montgomeryVaughanA, montgomeryVaughanS5_row_first,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s hs
      have hsr : s ≠ r := Finset.ne_of_mem_erase hs
      have hrmem : r ∈ Finset.univ.erase s := by simp [Ne.symm hsr]
      rw [← Finset.sum_erase_add (Finset.univ.erase s)
        (fun t =>
          star (u s) * u t *
            (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
            (cotangentPiDiff x r s : ℂ)) hrmem]
      rw [Finset.erase_right_comm]
      rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.sin_neg, inv_neg,
        Complex.ofReal_neg]
      ring
lemma montgomeryVaughanS4_eq_B_add_S5 (x : ι → ℝ) (u : ι → ℂ) :
    montgomeryVaughanS4 x u =
      bv45_montgomeryVaughanB x u + montgomeryVaughanS5 x u := by
  rw [montgomeryVaughanS4]
  calc
    (∑ t, ∑ r ∈ Finset.univ.erase t, ∑ s ∈ Finset.univ.erase t,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (cotangentPiDiff x r t : ℂ)) =
      ∑ r, ∑ t ∈ Finset.univ.erase r, ∑ s ∈ Finset.univ.erase t,
        star (u s) * u t *
          (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
          (cotangentPiDiff x r t : ℂ) :=
        offDiagonal_sum_comm (fun r t =>
          ∑ s ∈ Finset.univ.erase t,
            star (u s) * u t *
              (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
              (cotangentPiDiff x r t : ℂ))
    _ = bv45_montgomeryVaughanB x u + montgomeryVaughanS5 x u := by
      rw [bv45_montgomeryVaughanB_t_first, montgomeryVaughanS5_same_orientation,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t ht
      have htr : t ≠ r := Finset.ne_of_mem_erase ht
      have hrmem : r ∈ Finset.univ.erase t := by simp [Ne.symm htr]
      rw [← Finset.sum_erase_add (Finset.univ.erase t)
        (fun s =>
          star (u s) * u t *
            (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
            (cotangentPiDiff x r t : ℂ)) hrmem]
      rw [Finset.erase_right_comm]
lemma montgomeryVaughanS2_eq_S3_sub_S4_add_two_S5
    (x : ι → ℝ) (u : ι → ℂ) (htrig : CosecantCotangentIdentity x) :
    montgomeryVaughanS2 x u =
      montgomeryVaughanS3 x u - montgomeryVaughanS4 x u +
        2 * montgomeryVaughanS5 x u := by
  rw [montgomeryVaughanS2_eq_A_sub_B x u htrig]
  have h3 := montgomeryVaughanS3_eq_A_sub_S5 x u
  have h4 := montgomeryVaughanS4_eq_B_add_S5 x u
  linear_combination -h3 + h4
lemma montgomeryVaughanS5_eq_ofReal_re (x : ι → ℝ) (u : ι → ℂ) :
    montgomeryVaughanS5 x u = ((montgomeryVaughanS5 x u).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [montgomeryVaughanS5_im]
def cotangentWeightedDiagonal (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ s, ∑ r ∈ Finset.univ.erase s,
    star (u s) * u s * (cotangentPiDiff x r s : ℂ)
lemma montgomeryVaughanS3_eq_of_source_eigenvector
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s) :
    montgomeryVaughanS3 x u =
      (-Complex.I * μ) * cotangentWeightedDiagonal x u := by
  rw [montgomeryVaughanS3, cotangentWeightedDiagonal]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [show (∑ t ∈ Finset.univ.erase s,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (cotangentPiDiff x r s : ℂ)) =
      star (u s) *
        (∑ t ∈ Finset.univ.erase s,
          u t * (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ)) *
        (cotangentPiDiff x r s : ℂ) by
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro t ht
          ring]
  rw [reverseSourceRowSum_eq_neg, hu]
  ring
lemma montgomeryVaughanS4_eq_of_source_eigenvector
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s) :
    montgomeryVaughanS4 x u =
      (-Complex.I * μ) * cotangentWeightedDiagonal x u := by
  rw [montgomeryVaughanS4, cotangentWeightedDiagonal]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hconj :
      (∑ s ∈ Finset.univ.erase t,
        star (u s) *
          (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ)) =
        -Complex.I * μ * star (u t) := by
    have hstar := congrArg star (hu t)
    rw [sourceRowSum] at hstar
    simp only [map_sum, map_mul, Complex.conj_ofReal, Complex.star_def,
      Complex.conj_I] at hstar
    simpa only [Complex.star_def] using hstar
  rw [show (∑ s ∈ Finset.univ.erase t,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (cotangentPiDiff x r t : ℂ)) =
      (∑ s ∈ Finset.univ.erase t,
        star (u s) *
          (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ)) *
        u t * (cotangentPiDiff x r t : ℂ) by
          rw [Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro s hs
          ring]
  rw [hconj]
  ring
lemma montgomeryVaughanS3_eq_S4_of_source_eigenvector
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s) :
    montgomeryVaughanS3 x u = montgomeryVaughanS4 x u := by
  rw [montgomeryVaughanS3_eq_of_source_eigenvector x u μ hu,
    montgomeryVaughanS4_eq_of_source_eigenvector x u μ hu]
lemma montgomeryVaughanS2_eq_two_re_S5_of_source_eigenvector
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (htrig : CosecantCotangentIdentity x)
    (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s) :
    montgomeryVaughanS2 x u =
      2 * ((montgomeryVaughanS5 x u).re : ℂ) := by
  rw [montgomeryVaughanS2_eq_S3_sub_S4_add_two_S5 x u htrig,
    montgomeryVaughanS3_eq_S4_of_source_eigenvector x u μ hu, sub_self, zero_add]
  exact congrArg (fun z : ℂ => 2 * z) (montgomeryVaughanS5_eq_ofReal_re x u)
end SourceCancellation
end BoundedGaps.Maynard.CosecantHilbert
end
end ImportedBV45
section ImportedBV46
open scoped ComplexConjugate
open Finset Matrix
noncomputable section
namespace BoundedGaps.Maynard.CosecantHilbert
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
section EigenbasisBound
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
omit [DecidableEq ι] in
lemma norm_inner_apply_le_of_orthonormal_eigenbasis
    (T : E →ₗ[ℂ] E) (b : OrthonormalBasis ι ℂ E) (μ : ι → ℝ)
    (hT : ∀ i, T (b i) = (μ i : ℂ) • b i)
    {C : ℝ} (_hC : 0 ≤ C) (hμ : ∀ i, |μ i| ≤ C) (u : E) :
    ‖inner ℂ u (T u)‖ ≤ C * ‖u‖ ^ 2 := by
  let a : ι → ℂ := fun i => (b.repr u).ofLp i
  have hu : ∑ i, a i • b i = u := b.sum_repr u
  have hTu : T u = ∑ i, ((μ i : ℂ) * a i) • b i := by
    rw [← hu, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul, hT]
    simp only [smul_smul]
    ring_nf
  have hinner :
      inner ℂ u (T u) = ∑ i, star (a i) * ((μ i : ℂ) * a i) := by
    calc
      inner ℂ u (T u) =
          inner ℂ (∑ i, a i • b i) (∑ i, ((μ i : ℂ) * a i) • b i) := by
            rw [hu, hTu]
      _ = ∑ i, star (a i) * ((μ i : ℂ) * a i) := by
        rw [sum_inner]
        apply Finset.sum_congr rfl
        intro i hi
        rw [inner_smul_left]
        rw [b.orthonormal.inner_right_fintype]
        rw [Complex.star_def]
  have hnorm : ∑ i, ‖a i‖ ^ 2 = ‖u‖ ^ 2 := by
    change (∑ i, ‖(b.repr u).ofLp i‖ ^ 2) = ‖u‖ ^ 2
    rw [← PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℂ) (b.repr u)]
    rw [b.repr.norm_map]
  rw [hinner]
  calc
    ‖∑ i, star (a i) * ((μ i : ℂ) * a i)‖ ≤
        ∑ i, ‖star (a i) * ((μ i : ℂ) * a i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, C * ‖a i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, norm_star, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have ha : 0 ≤ ‖a i‖ := norm_nonneg _
      nlinarith [hμ i]
    _ = C * ∑ i, ‖a i‖ ^ 2 := by rw [Finset.mul_sum]
    _ = C * ‖u‖ ^ 2 := by rw [hnorm]
lemma norm_star_dotProduct_mulVec_le_of_eigenvalues
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    {C : ℝ} (hC : 0 ≤ C) (hμ : ∀ i, |hA.eigenvalues i| ≤ C)
    (u : ι → ℂ) :
    ‖star u ⬝ᵥ (A *ᵥ u)‖ ≤ C * ∑ i, ‖u i‖ ^ 2 := by
  let U : EuclideanSpace ℂ ι := WithLp.toLp 2 u
  have hbound := norm_inner_apply_le_of_orthonormal_eigenbasis
    (ι := ι) (E := EuclideanSpace ℂ ι) ((Matrix.toLpLin 2 2) A)
    hA.eigenvectorBasis hA.eigenvalues
    (fun i => by
      rw [Matrix.toLpLin_apply, hA.mulVec_eigenvectorBasis]
      rw [WithLp.toLp_smul, WithLp.toLp_ofLp]
      exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _)
    hC hμ U
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hbound
  change ‖star u ⬝ᵥ (A *ᵥ u)‖ ≤ C * ∑ i, ‖u i‖ ^ 2
  simpa only [U, WithLp.ofLp_toLp, Matrix.toLpLin_apply,
    PiLp.norm_sq_eq_of_L2, dotProduct_comm] using hbound
lemma cosecantBilinearForm_eq_I_mul_hermitianForm
    (x : ι → ℝ) (u : ι → ℂ) :
    cosecantBilinearForm x u =
      Complex.I * (star u ⬝ᵥ (hermitianCosecantKernel x *ᵥ u)) := by
  rw [cosecantBilinearForm_eq_sum_star_mul_sourceRowSum, dotProduct]
  simp_rw [sourceRowSum_eq_neg_mulVec]
  rw [hermitianCosecantKernel, smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  calc
    star (u s) * -(cosecantKernel x *ᵥ u) s =
        -(star (u s) * (cosecantKernel x *ᵥ u) s) := by ring
    _ = (Complex.I * Complex.I) *
        (star (u s) * (cosecantKernel x *ᵥ u) s) := by
          rw [Complex.I_mul_I]
          ring
    _ = Complex.I *
        (star (u s) * (Complex.I * (cosecantKernel x *ᵥ u) s)) := by ring
lemma norm_cosecantBilinearForm_le_of_eigenvalue_sq_le
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (heigen : ∀ i,
      (hermitianCosecantKernel_isHermitian x).eigenvalues i ^ 2 ≤ δ⁻¹ ^ 2)
    (u : ι → ℂ) :
    ‖cosecantBilinearForm x u‖ ≤ δ⁻¹ * ∑ i, ‖u i‖ ^ 2 := by
  have hC : 0 ≤ δ⁻¹ := (inv_pos.mpr hδ).le
  have habs : ∀ i,
      |(hermitianCosecantKernel_isHermitian x).eigenvalues i| ≤ δ⁻¹ := by
    intro i
    rw [← (sq_le_sq₀ (abs_nonneg _) hC)]
    simpa only [sq_abs] using heigen i
  rw [cosecantBilinearForm_eq_I_mul_hermitianForm, norm_mul, Complex.norm_I,
    one_mul]
  exact norm_star_dotProduct_mulVec_le_of_eigenvalues
    (hermitianCosecantKernel x) (hermitianCosecantKernel_isHermitian x)
    hC habs u
lemma norm_cosecantBilinearForm_le_of_normalized_eigenvector_estimate
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hanalytic : ∀ (μ : ℝ) (v : ι → ℂ),
      (∀ s, sourceRowSum x v s = Complex.I * μ * v s) →
      (∑ r, ‖v r‖ ^ 2) = 1 → μ ^ 2 ≤ δ⁻¹ ^ 2)
    (u : ι → ℂ) :
    ‖cosecantBilinearForm x u‖ ≤ δ⁻¹ * ∑ i, ‖u i‖ ^ 2 := by
  apply norm_cosecantBilinearForm_le_of_eigenvalue_sq_le x hδ
  intro i
  let hH := hermitianCosecantKernel_isHermitian x
  let v : ι → ℂ := (hH.eigenvectorBasis i).ofLp
  have hv : hermitianCosecantKernel x *ᵥ v =
      (hH.eigenvalues i : ℂ) • v := by
    have heig := hH.mulVec_eigenvectorBasis i
    change hermitianCosecantKernel x *ᵥ (hH.eigenvectorBasis i).ofLp =
      (hH.eigenvalues i : ℂ) • (hH.eigenvectorBasis i).ofLp
    rw [heig]
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  apply hanalytic (hH.eigenvalues i) v
  · exact fun s => sourceRowSum_of_eigenvector x v (hH.eigenvalues i) hv s
  · have hvnorm : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    have hsquare := PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℂ) (hH.eigenvectorBasis i)
    simpa only [v, hvnorm, one_pow] using hsquare.symm
end EigenbasisBound
end BoundedGaps.Maynard.CosecantHilbert
end
end ImportedBV46
section ImportedBV47
open scoped ComplexConjugate
open Finset
noncomputable section
namespace BoundedGaps.Maynard.CosecantHilbert
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma conjugateCosecantRow_of_source_eigenvector
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s) (r : ι) :
    conjugateCosecantRow x u r = Complex.I * μ * star (u r) := by
  have hstar := congrArg star (reverseSourceRowSum_eq_neg x u r)
  simp only [map_sum, map_mul, Complex.conj_ofReal, map_neg, Complex.star_def] at hstar
  rw [hu] at hstar
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal] at hstar
  rw [conjugateCosecantRow]
  change (∑ s ∈ Finset.univ.erase r,
    (starRingEnd ℂ) (u s) *
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)) =
    Complex.I * μ * (starRingEnd ℂ) (u r)
  calc
    _ = -(-Complex.I * μ * (starRingEnd ℂ) (u r)) := hstar
    _ = Complex.I * μ * (starRingEnd ℂ) (u r) := by ring
lemma cauchyEnergy_eq_eigenvalue_sq
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s)
    (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
    (∑ r, (Complex.normSq (conjugateCosecantRow x u r) : ℂ)) = (μ ^ 2 : ℂ) := by
  have hsquare (r : ι) :
      Complex.normSq (Complex.I * (μ : ℂ) * star (u r)) = μ ^ 2 * ‖u r‖ ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_I,
      Complex.normSq_ofReal]
    change 1 * (μ * μ) * Complex.normSq ((starRingEnd ℂ) (u r)) =
      μ ^ 2 * ‖u r‖ ^ 2
    rw [Complex.normSq_conj, Complex.normSq_eq_norm_sq]
    ring
  simp_rw [conjugateCosecantRow_of_source_eigenvector x u μ hu, hsquare]
  have hnormC : (∑ r, (‖u r‖ : ℂ) ^ 2) = 1 := by
    exact_mod_cast hnorm
  push_cast
  rw [← Finset.mul_sum, hnormC]
  norm_num
lemma eigenvalue_sq_eq_S1_add_two_re_S5
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (htrig : CosecantCotangentIdentity x)
    (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s)
    (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
    (μ ^ 2 : ℂ) = montgomeryVaughanS1 x u +
      2 * ((montgomeryVaughanS5 x u).re : ℂ) := by
  rw [← cauchyEnergy_eq_eigenvalue_sq x u μ hu hnorm,
    cauchyEnergy_eq_S1_add_S2,
    montgomeryVaughanS2_eq_two_re_S5_of_source_eigenvector x u μ htrig hu]
lemma eigenvalue_sq_eq_re_S1_add_two_re_S5
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (htrig : CosecantCotangentIdentity x)
    (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s)
    (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
    μ ^ 2 = (montgomeryVaughanS1 x u).re +
      2 * (montgomeryVaughanS5 x u).re := by
  have h := congrArg Complex.re
    (eigenvalue_sq_eq_S1_add_two_re_S5 x u μ htrig hu hnorm)
  norm_num [pow_two, Complex.mul_re] at h
  simpa [pow_two] using h
lemma norm_cosecantBilinearForm_le_of_energy_bound
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (htrig : CosecantCotangentIdentity x)
    (henergy : ∀ (μ : ℝ) (v : ι → ℂ),
      (∀ s, sourceRowSum x v s = Complex.I * μ * v s) →
      (∑ r, ‖v r‖ ^ 2) = 1 →
      (montgomeryVaughanS1 x v).re + 2 * (montgomeryVaughanS5 x v).re ≤ δ⁻¹ ^ 2)
    (u : ι → ℂ) :
    ‖cosecantBilinearForm x u‖ ≤ δ⁻¹ * ∑ i, ‖u i‖ ^ 2 := by
  apply norm_cosecantBilinearForm_le_of_normalized_eigenvector_estimate x hδ
  intro μ v hv hnorm
  rw [eigenvalue_sq_eq_re_S1_add_two_re_S5 x v μ htrig hv hnorm]
  exact henergy μ v hv hnorm
end BoundedGaps.Maynard.CosecantHilbert
end
end ImportedBV47
section ImportedBV48
open Metric
noncomputable section
namespace BoundedGaps.Maynard.CosecantHilbert
lemma sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero (a : ℝ)
    (ha : (a : UnitAddCircle) ≠ 0) :
    Real.sin (Real.pi * a) ≠ 0 := by
  rw [Real.sin_ne_zero_iff]
  intro n hn
  apply ha
  rw [AddCircle.coe_eq_zero_iff]
  refine ⟨n, ?_⟩
  have hna : (n : ℝ) = a := by
    nlinarith [Real.pi_pos]
  simpa [zsmul_eq_mul] using hna
lemma quotientDiff_ne_zero
    {ι : Type*} (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    {r s : ι} (hrs : r ≠ s) :
    ((x r - x s : ℝ) : UnitAddCircle) ≠ 0 := by
  change (x r : UnitAddCircle) - (x s : UnitAddCircle) ≠ 0
  rw [sub_ne_zero]
  intro heq
  have hzero : dist (x r : UnitAddCircle) (x s : UnitAddCircle) = 0 := by
    rw [heq, dist_self]
  linarith [hsep r s hrs]
lemma cosecantCotangentIdentity_of_separated
    {ι : Type*} (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle)) :
    CosecantCotangentIdentity x := by
  intro r s t hrs hrt hst
  have hrs0 := sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero (x r - x s)
    (quotientDiff_ne_zero x hδ hsep hrs)
  have hrt0 := sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero (x r - x t)
    (quotientDiff_ne_zero x hδ hsep hrt)
  have hst0 := sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero (x s - x t)
    (quotientDiff_ne_zero x hδ hsep hst)
  have real_identity (a b c : ℝ) (hc : c = b-a)
      (ha : Real.sin a ≠ 0) (hb : Real.sin b ≠ 0) (hs : Real.sin c ≠ 0) :
      (Real.sin a)⁻¹ * (Real.sin b)⁻¹ =
        (Real.sin c)⁻¹ * (Real.cos a * (Real.sin a)⁻¹ - Real.cos b * (Real.sin b)⁻¹) := by
    field_simp [ha,hb,hs]
    rw [hc,Real.sin_sub]
    ring
  have hangle : Real.pi * (x s - x t) =
      Real.pi * (x r - x t) - Real.pi * (x r - x s) := by ring
  have hh := real_identity _ _ _ hangle hrs0 hrt0 hst0
  simpa only [Complex.ofReal_mul,Complex.ofReal_sub,cotangentPiDiff]
    using congrArg Complex.ofReal hh
end BoundedGaps.Maynard.CosecantHilbert
end
end ImportedBV48
section ImportedBV49
open scoped BigOperators
open Set Metric
noncomputable section
private def bv49_centeredRepresentative (z : UnitAddCircle) : ℝ :=
  AddCircle.equivIco 1 (-(1 / 2 : ℝ)) z
private lemma bv49_centeredRepresentative_mem (z : UnitAddCircle) :
    bv49_centeredRepresentative z ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2) := by
  have hz := (AddCircle.equivIco 1 (-(1 / 2 : ℝ)) z).property
  constructor
  · exact hz.1
  · dsimp [bv49_centeredRepresentative]
    linarith [hz.2]
private lemma bv49_coe_centeredRepresentative (z : UnitAddCircle) :
    (bv49_centeredRepresentative z : UnitAddCircle) = z := by
  exact AddCircle.coe_equivIco
private lemma bv49_abs_centeredRepresentative_le (z : UnitAddCircle) :
    |bv49_centeredRepresentative z| ≤ (1 / 2 : ℝ) := by
  rw [abs_le]
  exact ⟨(bv49_centeredRepresentative_mem z).1,
    (bv49_centeredRepresentative_mem z).2.le⟩
private lemma bv49_norm_eq_abs_centeredRepresentative (z : UnitAddCircle) :
    ‖z‖ = |bv49_centeredRepresentative z| := by
  calc
    ‖z‖ = ‖(bv49_centeredRepresentative z : UnitAddCircle)‖ := by
      rw [bv49_coe_centeredRepresentative]
    _ = |bv49_centeredRepresentative z| :=
      (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by
        simpa using bv49_abs_centeredRepresentative_le z)
private lemma bv49_dist_eq_abs_centeredRepresentative_sub (a b : UnitAddCircle) :
    dist a b = |bv49_centeredRepresentative (b - a)| := by
  rw [dist_comm, dist_eq_norm, bv49_norm_eq_abs_centeredRepresentative]
private lemma bv49_dist_le_abs_centeredRepresentative_sub_sub
    (a b base : UnitAddCircle) :
    dist a b ≤
      |bv49_centeredRepresentative (a - base) - bv49_centeredRepresentative (b - base)| := by
  rw [dist_eq_norm]
  have hcoe :
      ((bv49_centeredRepresentative (a - base) - bv49_centeredRepresentative (b - base) : ℝ) :
          UnitAddCircle) = a - b := by
    change (bv49_centeredRepresentative (a - base) : UnitAddCircle) -
      (bv49_centeredRepresentative (b - base) : UnitAddCircle) = a - b
    rw [bv49_coe_centeredRepresentative, bv49_coe_centeredRepresentative]
    abel
  calc
    ‖a - b‖ =
        ‖((bv49_centeredRepresentative (a - base) - bv49_centeredRepresentative (b - base) : ℝ) :
          UnitAddCircle)‖ := by rw [hcoe]
    _ ≤ |bv49_centeredRepresentative (a - base) - bv49_centeredRepresentative (b - base)| := by
      change ‖(QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
          (bv49_centeredRepresentative (a - base)) -
        (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
          (bv49_centeredRepresentative (b - base))‖ ≤
            |bv49_centeredRepresentative (a - base) - bv49_centeredRepresentative (b - base)|
      rw [← map_sub]
      exact QuotientAddGroup.norm_mk_le_norm
private def bv49_packingBin {ι : Type*} (y : ι → UnitAddCircle) (i j : ι) (δ : ℝ) : ℕ :=
  ⌊|bv49_centeredRepresentative (y j - y i)| / δ⌋₊
private def bv49_packingKey {ι : Type*} (y : ι → UnitAddCircle) (i : ι) (δ : ℝ)
    (j : {j // j ≠ i}) : ℕ ⊕ ℕ :=
  if 0 ≤ bv49_centeredRepresentative (y j - y i) then
    Sum.inl (bv49_packingBin y i j δ)
  else
    Sum.inr (bv49_packingBin y i j δ)
private lemma bv49_packingKey_injective {ι : Type*} [Fintype ι]
    (y : ι → UnitAddCircle) (i : ι) {δ : ℝ} (hδ : 0 < δ)
    (hsep : Pairwise fun j k => δ ≤ dist (y j) (y k)) :
    Function.Injective (bv49_packingKey y i δ) := by
  intro a b hab
  by_contra hab'
  have hab_val : (a : ι) ≠ b := fun h => hab' (Subtype.ext h)
  have hsep_ab : δ ≤ dist (y a) (y b) := hsep hab_val
  let ca := bv49_centeredRepresentative (y a - y i)
  let cb := bv49_centeredRepresentative (y b - y i)
  have hmetric : dist (y a) (y b) ≤ |ca - cb| := by
    simpa [ca, cb] using bv49_dist_le_abs_centeredRepresentative_sub_sub (y a) (y b) (y i)
  have hfloor_bounds (c : ℝ) :
      ((⌊|c| / δ⌋₊ : ℕ) : ℝ) * δ ≤ |c| ∧
        |c| < (((⌊|c| / δ⌋₊ : ℕ) : ℝ) + 1) * δ := by
    constructor
    · exact (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (abs_nonneg c) hδ.le))
    · exact (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (|c| / δ))
  by_cases ha : 0 ≤ ca <;> by_cases hb : 0 ≤ cb
  · have hn : bv49_packingBin y i a δ = bv49_packingBin y i b δ := by
      simpa [bv49_packingKey, ca, cb, ha, hb] using hab
    have hba := hfloor_bounds ca
    have hbb := hfloor_bounds cb
    have hca : |ca| = ca := abs_of_nonneg ha
    have hcb : |cb| = cb := abs_of_nonneg hb
    rw [hca] at hba
    rw [hcb] at hbb
    have hbin : (⌊|ca| / δ⌋₊ : ℝ) = (⌊|cb| / δ⌋₊ : ℝ) := by
      exact_mod_cast (show ⌊|ca| / δ⌋₊ = ⌊|cb| / δ⌋₊ by
        simpa [bv49_packingBin, ca, cb] using hn)
    rw [hca, hcb] at hbin
    rw [← hbin] at hbb
    have : |ca - cb| < δ := by rw [abs_lt]; constructor <;> nlinarith
    linarith
  · exfalso
    simp [bv49_packingKey, ca, cb, ha, hb] at hab
  · exfalso
    simp [bv49_packingKey, ca, cb, ha, hb] at hab
  · have hn : bv49_packingBin y i a δ = bv49_packingBin y i b δ := by
      simpa [bv49_packingKey, ca, cb, ha, hb] using hab
    have hba := hfloor_bounds ca
    have hbb := hfloor_bounds cb
    have hca : |ca| = -ca := abs_of_nonpos (le_of_not_ge ha)
    have hcb : |cb| = -cb := abs_of_nonpos (le_of_not_ge hb)
    rw [hca] at hba
    rw [hcb] at hbb
    have hbin : (⌊|ca| / δ⌋₊ : ℝ) = (⌊|cb| / δ⌋₊ : ℝ) := by
      exact_mod_cast (show ⌊|ca| / δ⌋₊ = ⌊|cb| / δ⌋₊ by
        simpa [bv49_packingBin, ca, cb] using hn)
    rw [hca, hcb] at hbin
    rw [← hbin] at hbb
    have : |ca - cb| < δ := by rw [abs_lt]; constructor <;> nlinarith
    linarith
private def bv49_packingMajorant (δ : ℝ) : ℕ ⊕ ℕ → ℝ :=
  Sum.elim (fun n => (1 / (n : ℝ) ^ 2) / δ ^ 2)
    (fun n => (1 / (n : ℝ) ^ 2) / δ ^ 2)
private lemma bv49_packingMajorant_term_eq (n : ℕ) (δ : ℝ) :
    (((n : ℝ) * δ) ^ 2)⁻¹ = (1 / (n : ℝ) ^ 2) / δ ^ 2 := by
  by_cases hn : (n : ℝ) = 0
  · simp [hn]
  by_cases hδ : δ = 0
  · simp [hδ]
  field_simp
private lemma bv49_hasSum_packingMajorant (δ : ℝ) :
    HasSum (bv49_packingMajorant δ) (Real.pi ^ 2 / (3 * δ ^ 2)) := by
  have hnat : HasSum (fun n : ℕ => (1 / (n : ℝ) ^ 2) / δ ^ 2)
      ((Real.pi ^ 2 / 6) / δ ^ 2) := hasSum_zeta_two.div_const (δ ^ 2)
  have hsum : HasSum (bv49_packingMajorant δ)
      ((Real.pi ^ 2 / 6) / δ ^ 2 + (Real.pi ^ 2 / 6) / δ ^ 2) := by
    apply HasSum.sum
    · change HasSum (fun n : ℕ => (1 / (n : ℝ) ^ 2) / δ ^ 2)
        ((Real.pi ^ 2 / 6) / δ ^ 2)
      exact hnat
    · change HasSum (fun n : ℕ => (1 / (n : ℝ) ^ 2) / δ ^ 2)
        ((Real.pi ^ 2 / 6) / δ ^ 2)
      exact hnat
  convert hsum using 1
  ring
private lemma bv49_packingTerm_le_majorant {ι : Type*} [Fintype ι]
    (y : ι → UnitAddCircle) (i : ι) {δ : ℝ} (hδ : 0 < δ)
    (hsep : Pairwise fun j k => δ ≤ dist (y j) (y k)) (j : {j // j ≠ i}) :
    (dist (y i) (y j) ^ 2)⁻¹ ≤ bv49_packingMajorant δ (bv49_packingKey y i δ j) := by
  let c := bv49_centeredRepresentative (y j - y i)
  let n := bv49_packingBin y i j δ
  have hsep_ij : δ ≤ dist (y i) (y j) := hsep (Ne.symm j.property)
  have hdist_pos : 0 < dist (y i) (y j) := hδ.trans_le hsep_ij
  have hdist : dist (y i) (y j) = |c| := by
    simpa [c] using bv49_dist_eq_abs_centeredRepresentative_sub (y i) (y j)
  have hn_le : (n : ℝ) * δ ≤ dist (y i) (y j) := by
    rw [hdist]
    exact (le_div_iff₀ hδ).mp
      (Nat.floor_le (div_nonneg (abs_nonneg c) hδ.le) :
        (n : ℝ) ≤ |c| / δ)
  have hratio : 1 ≤ |c| / δ := by
    apply (le_div_iff₀ hδ).2
    simpa [← hdist] using hsep_ij
  have hn_pos : 0 < n := by
    exact Nat.floor_pos.mpr hratio
  have hnδ_pos : 0 < (n : ℝ) * δ := mul_pos (by exact_mod_cast hn_pos) hδ
  have hsquare : ((n : ℝ) * δ) ^ 2 ≤ dist (y i) (y j) ^ 2 :=
    (sq_le_sq₀ hnδ_pos.le (dist_nonneg : 0 ≤ dist (y i) (y j))).2 hn_le
  have hinv : (dist (y i) (y j) ^ 2)⁻¹ ≤ (((n : ℝ) * δ) ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos hnδ_pos) hsquare
  rw [bv49_packingMajorant_term_eq] at hinv
  by_cases hc : 0 ≤ c
  · simpa [bv49_packingMajorant, bv49_packingKey, bv49_packingBin, c, n, hc] using hinv
  · simpa [bv49_packingMajorant, bv49_packingKey, bv49_packingBin, c, n, hc] using hinv
namespace BoundedGaps.Maynard
theorem sum_inv_sq_circle_dist_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → UnitAddCircle) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s → δ ≤ dist (y r) (y s)) (i : ι) :
    (∑ j ∈ Finset.univ.erase i, (dist (y i) (y j) ^ 2)⁻¹) <
      Real.pi ^ 2 / (3 * δ ^ 2) := by
  classical
  have hpair : Pairwise fun j k => δ ≤ dist (y j) (y k) := fun j k hjk => hsep j k hjk
  let J := {j // j ≠ i}
  let f : J → ℝ := fun j => (dist (y i) (y j) ^ 2)⁻¹
  let e : J → ℕ ⊕ ℕ := bv49_packingKey y i δ
  let g : ℕ ⊕ ℕ → ℝ := bv49_packingMajorant δ
  let S : Finset (ℕ ⊕ ℕ) := Finset.univ.image e
  let project : ℕ ⊕ ℕ → ℕ := Sum.elim id id
  let T : Finset ℕ := insert 0 (S.image project)
  obtain ⟨m, hm⟩ := Finset.exists_notMem T
  have hm_zero : m ≠ 0 := by
    intro hm0
    apply hm
    simp [T, hm0]
  let missing : ℕ ⊕ ℕ := Sum.inl m
  have hmissing : missing ∉ S := by
    intro hmem
    apply hm
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    exact ⟨missing, hmem, by simp [project, missing]⟩
  have hmissing_pos : 0 < g missing := by
    have hm_pos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm_zero
    simp only [g, missing, bv49_packingMajorant, Sum.elim_inl]
    positivity
  have hsum_le : (∑ j : J, f j) ≤ ∑ j : J, g (e j) := by
    apply Finset.sum_le_sum
    intro j hj
    exact bv49_packingTerm_le_majorant y i hδ hpair j
  have hreindex : (∑ j : J, g (e j)) = ∑ k ∈ S, g k := by
    symm
    exact Finset.sum_image (bv49_packingKey_injective y i hδ hpair).injOn
  have hfinite_lt : (∑ k ∈ S, g k) < ∑' k, g k := by
    have hproper : (∑ k ∈ S, g k) < ∑ k ∈ insert missing S, g k := by
      rw [Finset.sum_insert hmissing]
      linarith
    exact hproper.trans_le ((bv49_hasSum_packingMajorant δ).summable.sum_le_tsum
      (insert missing S) (by
        intro k hk
        cases k <;>
          simp only [g, bv49_packingMajorant, Sum.elim_inl, Sum.elim_inr] <;> positivity))
  calc
    (∑ j ∈ Finset.univ.erase i, (dist (y i) (y j) ^ 2)⁻¹) = ∑ j : J, f j := by
      change (∑ j ∈ Finset.univ.erase i, (dist (y i) (y j) ^ 2)⁻¹) =
        ∑ j : {j // j ≠ i}, (dist (y i) (y j) ^ 2)⁻¹
      exact Finset.sum_subtype (p := fun j => j ≠ i)
        (Finset.univ.erase i) (fun j => by simp)
        (fun j => (dist (y i) (y j) ^ 2)⁻¹)
    _ ≤ ∑ j : J, g (e j) := hsum_le
    _ = ∑ k ∈ S, g k := hreindex
    _ < ∑' k, g k := hfinite_lt
    _ = Real.pi ^ 2 / (3 * δ ^ 2) := (bv49_hasSum_packingMajorant δ).tsum_eq
theorem sum_inv_sq_circle_dist_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → UnitAddCircle) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s → δ ≤ dist (y r) (y s)) (i : ι) :
    (∑ j ∈ Finset.univ.erase i, (dist (y i) (y j) ^ 2)⁻¹) ≤
      Real.pi ^ 2 / (3 * δ ^ 2) :=
  (sum_inv_sq_circle_dist_lt y hδ hsep i).le
end BoundedGaps.Maynard
end
end ImportedBV49
section ImportedBV50
namespace BoundedGaps.Maynard
noncomputable def cosecantPi (x : ℝ) : ℝ :=
  (Real.sin (Real.pi * x))⁻¹
private theorem bv50_cos_le_quartic {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  let f : ℝ → ℝ := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y
  have hderiv (y : ℝ) :
      deriv f y = Real.sin y - (y - y ^ 3 / 6) := by
    simp (disch := fun_prop) [f]
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro y hy
    rw [hderiv]
    exact sub_nonneg.mpr (Real.sin_ge_sub_cube (interior_subset hy))
  have h := hmono (by simp) ht ht
  norm_num [f] at h
  linarith
private theorem bv50_trig_core {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ Real.pi / 2) :
    t ^ 2 * (1 + 2 * |Real.cos t|) ≤ 3 * Real.sin t ^ 2 := by
  have hcos0 : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [Real.pi_pos]) ht
  rw [abs_of_nonneg hcos0]
  have hcos := bv50_cos_le_quartic ht0
  have hsin := Real.sin_ge_sub_cube ht0
  have hsin0 : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht0
      (ht.trans (by linarith [Real.pi_pos]))
  have ht_two : t ≤ 2 := by linarith [Real.pi_lt_four]
  have hpoly0 : 0 ≤ t - t ^ 3 / 6 := by
    nlinarith [sq_nonneg t, mul_self_le_mul_self ht0 ht_two]
  have hsq : (t - t ^ 3 / 6) ^ 2 ≤ Real.sin t ^ 2 := by
    nlinarith
  nlinarith [sq_nonneg t]
private theorem bv50_abs_sin_pi_eq_sin_pi_norm (x : ℝ) :
    |Real.sin (Real.pi * x)| =
      Real.sin (Real.pi * ‖(x : UnitAddCircle)‖) := by
  let z : ℝ := x - (round x : ℝ)
  have hzabs : |z| = ‖(x : UnitAddCircle)‖ := by
    simp only [z, UnitAddCircle.norm_eq]
  have hzle : |Real.pi * z| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := abs_sub_round x
    nlinarith [Real.pi_pos]
  have hlocal : |Real.sin (Real.pi * z)| = Real.sin (Real.pi * |z|) := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi hzle]
    rw [abs_mul, abs_of_pos Real.pi_pos]
  have hshift := Real.sin_sub_int_mul_pi (Real.pi * x) (round x)
  have habs := congrArg abs hshift
  rw [show Real.pi * x - (round x : ℝ) * Real.pi = Real.pi * z by
    simp [z]
    ring] at habs
  have hsign : |((-1 : ℝ) ^ (round x))| = 1 := by
    rw [abs_zpow]
    simp
  rw [abs_mul, hsign, one_mul] at habs
  rw [← habs, hlocal, hzabs]
private theorem bv50_abs_cos_pi_eq_cos_pi_norm (x : ℝ) :
    |Real.cos (Real.pi * x)| =
      Real.cos (Real.pi * ‖(x : UnitAddCircle)‖) := by
  let z : ℝ := x - (round x : ℝ)
  have hzabs : |z| = ‖(x : UnitAddCircle)‖ := by
    simp only [z, UnitAddCircle.norm_eq]
  have htheta : Real.pi * |z| ≤ Real.pi / 2 := by
    have := abs_sub_round x
    dsimp [z]
    nlinarith [Real.pi_pos]
  have hcos0 : 0 ≤ Real.cos (Real.pi * |z|) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by
        have : 0 ≤ Real.pi * |z| := by positivity
        linarith [Real.pi_pos]) htheta
  have hlocal : |Real.cos (Real.pi * z)| = Real.cos (Real.pi * |z|) := by
    rw [← Real.cos_abs]
    rw [abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hcos0]
  have hshift := Real.cos_sub_int_mul_pi (Real.pi * x) (round x)
  have habs := congrArg abs hshift
  rw [show Real.pi * x - (round x : ℝ) * Real.pi = Real.pi * z by
    simp [z]
    ring] at habs
  have hsign : |((-1 : ℝ) ^ (round x))| = 1 := by
    rw [abs_zpow]
    simp
  rw [abs_mul, hsign, one_mul] at habs
  rw [← habs, hlocal, hzabs]
private theorem bv50_cosecantPi_sq_mul_one_add_two_abs_cos_le
    (x : ℝ) (hx : (x : UnitAddCircle) ≠ 0) :
    cosecantPi x ^ 2 * (1 + 2 * |Real.cos (Real.pi * x)|) ≤
      3 / (Real.pi ^ 2 * ‖(x : UnitAddCircle)‖ ^ 2) := by
  let d : ℝ := ‖(x : UnitAddCircle)‖
  let t : ℝ := Real.pi * d
  have hd0 : 0 < d := norm_pos_iff.mpr hx
  have hdhalf : d ≤ 1 / 2 := by
    simpa [d] using
      (AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero
        (x := (x : UnitAddCircle)))
  have ht0 : 0 ≤ t := by positivity
  have ht : t ≤ Real.pi / 2 := by
    dsimp [t]
    nlinarith [Real.pi_pos]
  have hsinpos : 0 < Real.sin t := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · linarith [Real.pi_pos]
  have htrig := bv50_trig_core ht0 ht
  have hcost0 : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [Real.pi_pos]) ht
  rw [abs_of_nonneg hcost0] at htrig
  have hsinequal : |Real.sin (Real.pi * x)| = Real.sin t := by
    simpa [t, d] using bv50_abs_sin_pi_eq_sin_pi_norm x
  have hcosequal : |Real.cos (Real.pi * x)| = Real.cos t := by
    simpa [t, d] using bv50_abs_cos_pi_eq_cos_pi_norm x
  have hpi : 0 < Real.pi := Real.pi_pos
  change cosecantPi x ^ 2 * (1 + 2 * |Real.cos (Real.pi * x)|) ≤
    3 / (Real.pi ^ 2 * d ^ 2)
  rw [hcosequal]
  simp only [cosecantPi]
  rw [← sq_abs (Real.sin (Real.pi * x))⁻¹, abs_inv, hsinequal]
  rw [inv_pow, inv_mul_eq_div]
  rw [div_le_div_iff₀ (sq_pos_of_pos hsinpos)
    (mul_pos (sq_pos_of_pos hpi) (sq_pos_of_pos hd0))]
  dsimp [t] at htrig
  nlinarith
theorem cosecant_cotangent_majorant
    (x : ℝ) (hx : (x : UnitAddCircle) ≠ 0) :
    cosecantPi x ^ 2 +
        2 * |Real.cot (Real.pi * x) * cosecantPi x| ≤
      3 / (Real.pi ^ 2 * ‖(x : UnitAddCircle)‖ ^ 2) := by
  have hfactor := bv50_cosecantPi_sq_mul_one_add_two_abs_cos_le x hx
  convert hfactor using 1
  rw [Real.cot_eq_cos_div_sin, div_eq_mul_inv]
  simp only [cosecantPi]
  rw [abs_mul, abs_mul]
  have habs :
      |(Real.sin (Real.pi * x))⁻¹| * |(Real.sin (Real.pi * x))⁻¹| =
        (Real.sin (Real.pi * x))⁻¹ ^ 2 := by
    rw [← sq, sq_abs]
  rw [mul_assoc, habs]
  ring
end BoundedGaps.Maynard
end ImportedBV50
section ImportedBV51
open scoped ComplexConjugate
open Finset Metric
noncomputable section
namespace BoundedGaps.Maynard.CosecantHilbert
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private lemma bv51_sum_erase_eq_sum_ite_real (a : ι) (f : ι → ℝ) :
    ∑ b ∈ Finset.univ.erase a, f b = ∑ b, if b = a then 0 else f b := by
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, zero_add]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Finset.mem_univ]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₂, h₁⟩
private lemma bv51_offDiagonal_sum_comm_real (f : ι → ι → ℝ) :
    (∑ s, ∑ r ∈ Finset.univ.erase s, f r s) =
      ∑ r, ∑ s ∈ Finset.univ.erase r, f r s := by
  simp_rw [bv51_sum_erase_eq_sum_ite_real]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  by_cases h : r = s
  · subst s
    simp
  · simp [h, Ne.symm h]
omit [Fintype ι] [DecidableEq ι] in
private lemma bv51_cotangentPiDiff_eq_cot (x : ι → ℝ) (r s : ι) :
    cotangentPiDiff x r s = Real.cot (Real.pi * (x r - x s)) := by
  rw [cotangentPiDiff, Real.cot_eq_cos_div_sin, div_eq_mul_inv]
private def bv51_cscCotangentWeight (x : ι → ℝ) (r s : ι) : ℝ :=
  |cotangentPiDiff x r s * cosecantPi (x r - x s)|
private lemma bv51_cosecantPi_neg (a : ℝ) :
    cosecantPi (-a) = -cosecantPi a := by
  rw [cosecantPi, cosecantPi, mul_neg, Real.sin_neg, inv_neg]
omit [Fintype ι] [DecidableEq ι] in
private lemma bv51_cscCotangentWeight_comm (x : ι → ℝ) (r s : ι) :
    bv51_cscCotangentWeight x r s = bv51_cscCotangentWeight x s r := by
  rw [bv51_cscCotangentWeight, bv51_cscCotangentWeight, cotangentPiDiff_swap,
    show x s - x r = -(x r - x s) by ring, bv51_cosecantPi_neg]
  congr 1
  ring
omit [Fintype ι] [DecidableEq ι] in
private lemma bv51_csc_sq_add_two_weight_le
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    {r s : ι} (hrs : r ≠ s) :
    cosecantPi (x r - x s) ^ 2 + 2 * bv51_cscCotangentWeight x r s ≤
      3 / (Real.pi ^ 2 *
        dist (x r : UnitAddCircle) (x s : UnitAddCircle) ^ 2) := by
  have hpoint := cosecant_cotangent_majorant (x r - x s)
    (quotientDiff_ne_zero x hδ hsep hrs)
  have hnorm : ‖((x r - x s : ℝ) : UnitAddCircle)‖ =
      dist (x r : UnitAddCircle) (x s : UnitAddCircle) := by
    change ‖(x r : UnitAddCircle) - (x s : UnitAddCircle)‖ = _
    rw [dist_eq_norm]
  rw [hnorm] at hpoint
  rw [bv51_cscCotangentWeight, bv51_cotangentPiDiff_eq_cot]
  exact hpoint
private lemma bv51_sum_csc_sq_add_two_weight_le_inv_sq
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    (s : ι) :
    (∑ r ∈ Finset.univ.erase s,
      (cosecantPi (x r - x s) ^ 2 + 2 * bv51_cscCotangentWeight x r s)) ≤
      δ⁻¹ ^ 2 := by
  calc
    (∑ r ∈ Finset.univ.erase s,
      (cosecantPi (x r - x s) ^ 2 + 2 * bv51_cscCotangentWeight x r s)) ≤
        ∑ r ∈ Finset.univ.erase s,
          3 / (Real.pi ^ 2 *
            dist (x r : UnitAddCircle) (x s : UnitAddCircle) ^ 2) := by
      apply Finset.sum_le_sum
      intro r hr
      exact bv51_csc_sq_add_two_weight_le x hδ hsep (Finset.ne_of_mem_erase hr)
    _ = (3 / Real.pi ^ 2) *
        ∑ r ∈ Finset.univ.erase s,
          (dist (x s : UnitAddCircle) (x r : UnitAddCircle) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [dist_comm (x s : UnitAddCircle) (x r : UnitAddCircle)]
      simp only [div_eq_mul_inv, _root_.mul_inv_rev]
      ring
    _ ≤ (3 / Real.pi ^ 2) * (Real.pi ^ 2 / (3 * δ ^ 2)) := by
      apply mul_le_mul_of_nonneg_left
      · exact sum_inv_sq_circle_dist_le
          (fun r => (x r : UnitAddCircle)) hδ hsep s
      · positivity
    _ = δ⁻¹ ^ 2 := by
      field_simp [ne_of_gt Real.pi_pos, hδ.ne']
private lemma bv51_montgomeryVaughanS1_re_eq (x : ι → ℝ) (u : ι → ℂ) :
    (montgomeryVaughanS1 x u).re =
      ∑ r, ∑ s ∈ Finset.univ.erase r,
        ‖u s‖ ^ 2 * cosecantPi (x r - x s) ^ 2 := by
  rw [montgomeryVaughanS1, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [show star (u s) * u s = (‖u s‖ ^ 2 : ℂ) by
    exact RCLike.conj_mul (u s)]
  rw [cosecantPi]
  norm_cast
private lemma bv51_montgomeryVaughanS5_re_le (x : ι → ℝ) (u : ι → ℂ) :
    (montgomeryVaughanS5 x u).re ≤
      ∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ * ‖u r‖ * bv51_cscCotangentWeight x r s := by
  rw [montgomeryVaughanS5, Complex.re_sum]
  apply Finset.sum_le_sum
  intro s hs
  rw [Complex.re_sum]
  apply Finset.sum_le_sum
  intro r hr
  apply (Complex.re_le_norm _).trans_eq
  simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
  rw [bv51_cscCotangentWeight, cosecantPi, cotangentPiDiff, abs_mul]
  simp only [abs_mul]
  ring
private lemma bv51_two_mul_sum_norm_mul_norm_weight_le
    (x : ι → ℝ) (u : ι → ℂ) :
    2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
      ‖u s‖ * ‖u r‖ * bv51_cscCotangentWeight x r s) ≤
      2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ ^ 2 * bv51_cscCotangentWeight x r s) := by
  let D := ∑ s, ∑ r ∈ Finset.univ.erase s,
    ‖u s‖ ^ 2 * bv51_cscCotangentWeight x r s
  have hyoung :
      2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ * ‖u r‖ * bv51_cscCotangentWeight x r s) ≤
        ∑ s, ∑ r ∈ Finset.univ.erase s,
          (‖u s‖ ^ 2 + ‖u r‖ ^ 2) * bv51_cscCotangentWeight x r s := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s hs
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    calc
      2 * (‖u s‖ * ‖u r‖ * bv51_cscCotangentWeight x r s) =
          (2 * ‖u s‖ * ‖u r‖) * bv51_cscCotangentWeight x r s := by ring
      _ ≤ (‖u s‖ ^ 2 + ‖u r‖ ^ 2) * bv51_cscCotangentWeight x r s :=
        mul_le_mul_of_nonneg_right (two_mul_le_add_sq _ _) (abs_nonneg _)
  have hswap :
      (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u r‖ ^ 2 * bv51_cscCotangentWeight x r s) = D := by
    calc
      (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u r‖ ^ 2 * bv51_cscCotangentWeight x r s) =
          ∑ r, ∑ s ∈ Finset.univ.erase r,
            ‖u r‖ ^ 2 * bv51_cscCotangentWeight x r s :=
        bv51_offDiagonal_sum_comm_real
          (fun r s => ‖u r‖ ^ 2 * bv51_cscCotangentWeight x r s)
      _ = D := by
        dsimp [D]
        apply Finset.sum_congr rfl
        intro r hr
        apply Finset.sum_congr rfl
        intro s hs
        rw [bv51_cscCotangentWeight_comm]
  calc
    2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
      ‖u s‖ * ‖u r‖ * bv51_cscCotangentWeight x r s) ≤
        ∑ s, ∑ r ∈ Finset.univ.erase s,
          (‖u s‖ ^ 2 + ‖u r‖ ^ 2) * bv51_cscCotangentWeight x r s := hyoung
    _ = D + D := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      rw [hswap]
    _ = 2 * D := by ring
    _ = 2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ ^ 2 * bv51_cscCotangentWeight x r s) := rfl
private lemma bv51_montgomeryVaughan_energy_le
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    (u : ι → ℂ) (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
    (montgomeryVaughanS1 x u).re + 2 * (montgomeryVaughanS5 x u).re ≤
      δ⁻¹ ^ 2 := by
  have hS1 : (montgomeryVaughanS1 x u).re =
      ∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ ^ 2 * cosecantPi (x r - x s) ^ 2 := by
    rw [bv51_montgomeryVaughanS1_re_eq]
    exact (bv51_offDiagonal_sum_comm_real
      (fun r s => ‖u s‖ ^ 2 * cosecantPi (x r - x s) ^ 2)).symm
  have hS5 : 2 * (montgomeryVaughanS5 x u).re ≤
      2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ ^ 2 * bv51_cscCotangentWeight x r s) := by
    calc
      2 * (montgomeryVaughanS5 x u).re ≤
          2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
            ‖u s‖ * ‖u r‖ * bv51_cscCotangentWeight x r s) :=
        mul_le_mul_of_nonneg_left (bv51_montgomeryVaughanS5_re_le x u) (by norm_num)
      _ ≤ 2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
          ‖u s‖ ^ 2 * bv51_cscCotangentWeight x r s) :=
        bv51_two_mul_sum_norm_mul_norm_weight_le x u
  calc
    (montgomeryVaughanS1 x u).re + 2 * (montgomeryVaughanS5 x u).re ≤
        (montgomeryVaughanS1 x u).re +
          2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
            ‖u s‖ ^ 2 * bv51_cscCotangentWeight x r s) :=
      add_le_add_right hS5 _
    _ = ∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ ^ 2 *
          (cosecantPi (x r - x s) ^ 2 + 2 * bv51_cscCotangentWeight x r s) := by
      rw [hS1]
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      ring_nf
    _ ≤ ∑ s, ‖u s‖ ^ 2 * δ⁻¹ ^ 2 := by
      apply Finset.sum_le_sum
      intro s hs
      calc
        (∑ r ∈ Finset.univ.erase s,
          ‖u s‖ ^ 2 *
            (cosecantPi (x r - x s) ^ 2 + 2 * bv51_cscCotangentWeight x r s)) =
            ‖u s‖ ^ 2 *
              ∑ r ∈ Finset.univ.erase s,
                (cosecantPi (x r - x s) ^ 2 +
                  2 * bv51_cscCotangentWeight x r s) := by
          rw [Finset.mul_sum]
        _ ≤ ‖u s‖ ^ 2 * δ⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (bv51_sum_csc_sq_add_two_weight_le_inv_sq x hδ hsep s)
            (sq_nonneg ‖u s‖)
    _ = δ⁻¹ ^ 2 := by
      rw [← Finset.sum_mul, hnorm, one_mul]
lemma normalizedEigenvalue_sq_le_of_separated
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s)
    (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
    μ ^ 2 ≤ δ⁻¹ ^ 2 := by
  rw [eigenvalue_sq_eq_re_S1_add_two_re_S5 x u μ
    (cosecantCotangentIdentity_of_separated x hδ hsep) hu hnorm]
  exact bv51_montgomeryVaughan_energy_le x hδ hsep u hnorm
lemma norm_cosecantBilinearForm_le_of_separated
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    (u : ι → ℂ) :
    ‖cosecantBilinearForm x u‖ ≤ δ⁻¹ * ∑ i, ‖u i‖ ^ 2 := by
  apply norm_cosecantBilinearForm_le_of_normalized_eigenvector_estimate x hδ
  intro μ v hv hnorm
  exact normalizedEigenvalue_sq_le_of_separated x hδ hsep v μ hv hnorm
end BoundedGaps.Maynard.CosecantHilbert
end
end ImportedBV51
section ImportedBV52
open scoped BigOperators
open Metric
noncomputable section
namespace BoundedGaps.Maynard
theorem norm_cosecantBilinearForm_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    (u : ι → ℂ) :
    ‖cosecantBilinearForm x u‖ ≤ δ⁻¹ * ∑ r, ‖u r‖ ^ 2 :=
  CosecantHilbert.norm_cosecantBilinearForm_le_of_separated x hδ hsep u
end BoundedGaps.Maynard
end
end ImportedBV52
section ImportedBV53
open scoped BigOperators ComplexConjugate
namespace BoundedGaps.Maynard.AdditiveLargeSieve
private lemma bv53_norm_sum_mul_sq_le (s : Finset ι) (a b : ι → ℂ) :
    ‖∑ i ∈ s, a i * b i‖ ^ 2 ≤
      (∑ i ∈ s, ‖a i‖ ^ 2) * ∑ i ∈ s, ‖b i‖ ^ 2 := by
  have hnorm :
      ‖∑ i ∈ s, a i * b i‖ ≤ ∑ i ∈ s, ‖a i‖ * ‖b i‖ := by
    calc
      _ ≤ ∑ i ∈ s, ‖a i * b i‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, ‖a i‖ * ‖b i‖ := by simp_rw [Complex.norm_mul]
  calc
    ‖∑ i ∈ s, a i * b i‖ ^ 2 ≤
        (∑ i ∈ s, ‖a i‖ * ‖b i‖) ^ 2 := by
      exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (norm_nonneg (a i)) (norm_nonneg (b i)))).mpr hnorm
    _ ≤ (∑ i ∈ s, ‖a i‖ ^ 2) * ∑ i ∈ s, ‖b i‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖a i‖) (fun i => ‖b i‖)
private lemma bv53_complex_norm_sq_cast (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rfl
private def bv53_transposeSum
    (s : Finset ι) (C : ι → κ → ℂ) (v : ι → ℂ) (n : κ) : ℂ :=
  ∑ r ∈ s, C r n * v r
private def bv53_matrixSum
    (t : Finset κ) (C : ι → κ → ℂ) (w : κ → ℂ) (r : ι) : ℂ :=
  ∑ n ∈ t, C r n * w n
private lemma bv53_energy_nonneg (s : Finset ι) (f : ι → ℂ) :
    0 ≤ ∑ i ∈ s, ‖f i‖ ^ 2 :=
  Finset.sum_nonneg fun i _ => sq_nonneg ‖f i‖
private lemma bv53_matrix_energy_as_pairing
    (s : Finset ι) (t : Finset κ) (C : ι → κ → ℂ) (w : κ → ℂ) :
    (((∑ r ∈ s, ‖bv53_matrixSum t C w r‖ ^ 2 : ℝ) : ℂ)) =
      ∑ n ∈ t, w n * ∑ r ∈ s, C r n * star (bv53_matrixSum t C w r) := by
  calc
    (((∑ r ∈ s, ‖bv53_matrixSum t C w r‖ ^ 2 : ℝ) : ℂ)) =
        ∑ r ∈ s, star (bv53_matrixSum t C w r) * bv53_matrixSum t C w r := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro r _
      exact bv53_complex_norm_sq_cast _
    _ = ∑ r ∈ s, ∑ n ∈ t,
          star (bv53_matrixSum t C w r) * (C r n * w n) := by
      simp_rw [bv53_matrixSum, Finset.mul_sum]
    _ = ∑ n ∈ t, ∑ r ∈ s,
          star (bv53_matrixSum t C w r) * (C r n * w n) := by
      rw [Finset.sum_comm]
    _ = ∑ n ∈ t, ∑ r ∈ s,
          w n * (C r n * star (bv53_matrixSum t C w r)) := by
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = ∑ n ∈ t, w n * ∑ r ∈ s,
          C r n * star (bv53_matrixSum t C w r) := by
      simp_rw [Finset.mul_sum]
theorem finite_transpose_l2_bound
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (C : ι → κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hdual : ∀ v : ι → ℂ,
      (∑ n, ‖∑ r, C r n * v r‖ ^ 2) ≤
        A * ∑ r, ‖v r‖ ^ 2)
    (w : κ → ℂ) :
    (∑ r, ‖∑ n, C r n * w n‖ ^ 2) ≤
      A * ∑ n, ‖w n‖ ^ 2 := by
  let z : ι → ℂ := bv53_matrixSum Finset.univ C w
  let v : ι → ℂ := fun r => star (z r)
  let L : ℝ := ∑ r, ‖z r‖ ^ 2
  let W : ℝ := ∑ n, ‖w n‖ ^ 2
  let R : ℝ := ∑ n, ‖bv53_transposeSum Finset.univ C v n‖ ^ 2
  have hL : 0 ≤ L := bv53_energy_nonneg Finset.univ z
  have hW : 0 ≤ W := bv53_energy_nonneg Finset.univ w
  have hpair : (L : ℂ) = ∑ n, w n * bv53_transposeSum Finset.univ C v n := by
    dsimp only [L, v, z, bv53_transposeSum]
    rw [bv53_matrix_energy_as_pairing]
  have hcs : L ^ 2 ≤ W * R := by
    calc
      L ^ 2 = ‖(L : ℂ)‖ ^ 2 := by rw [Complex.norm_of_nonneg hL]
      _ = ‖∑ n, w n * bv53_transposeSum Finset.univ C v n‖ ^ 2 := by rw [hpair]
      _ ≤ W * R := bv53_norm_sum_mul_sq_le Finset.univ w
        (bv53_transposeSum Finset.univ C v)
  have hR : R ≤ A * L := by
    calc
      R ≤ A * ∑ r, ‖v r‖ ^ 2 := by
        dsimp only [R, bv53_transposeSum]
        exact hdual v
      _ = A * L := by
        dsimp only [L, v]
        rw [Complex.star_def]
        simp only [Complex.norm_conj]
  have hsq : L ^ 2 ≤ (A * W) * L := by
    calc
      L ^ 2 ≤ W * R := hcs
      _ ≤ W * (A * L) := mul_le_mul_of_nonneg_left hR hW
      _ = (A * W) * L := by ring
  have hmain : L ≤ A * W := by
    rcases hL.eq_or_lt with hLzero | hLpos
    · rw [← hLzero]
      exact mul_nonneg hA hW
    · rw [← mul_le_mul_iff_right₀ hLpos]
      simpa only [pow_two, mul_assoc, mul_comm] using hsq
  simpa only [L, W, z, bv53_matrixSum] using hmain
end BoundedGaps.Maynard.AdditiveLargeSieve
end ImportedBV53
section ImportedBV54
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
abbrev positiveModuliUpTo (Q : ℕ) :=
  {q : ℕ // q ∈ Finset.Icc 1 Q}
abbrev reducedFractionIndices (Q : ℕ) :=
  Σ q : positiveModuliUpTo Q, (ZMod q.1)ˣ
noncomputable instance reducedFractionIndicesFintype (Q : ℕ) :
    Fintype (reducedFractionIndices Q) := Fintype.ofFinite _
instance positiveModulusNeZero {Q : ℕ}
    (q : positiveModuliUpTo Q) : NeZero q.1 := ⟨by
  have hq := q.2
  simp only [Finset.mem_Icc] at hq
  omega⟩
noncomputable def reducedFractionPoint {Q : ℕ}
    (x : reducedFractionIndices Q) : UnitAddCircle :=
  ZMod.toAddCircle (x.2 : ZMod x.1.1)
noncomputable def unitAddCircleAddChar : AddChar UnitAddCircle ℂ :=
  Circle.coeHom.compAddChar AddCircle.toCircle_addChar
theorem unitAddCircleAddChar_nsmul_reducedFractionPoint
    {Q : ℕ} (x : reducedFractionIndices Q) (n : ℕ) :
    unitAddCircleAddChar (n • reducedFractionPoint x) =
      ZMod.stdAddChar ((x.2 : ZMod x.1.1) * (n : ZMod x.1.1)) := by
  calc
    unitAddCircleAddChar (n • reducedFractionPoint x) =
        unitAddCircleAddChar (reducedFractionPoint x) ^ n :=
      AddChar.map_nsmul_eq_pow _ _ _
    _ = ZMod.stdAddChar (x.2 : ZMod x.1.1) ^ n := by
      rfl
    _ = ZMod.stdAddChar (n • (x.2 : ZMod x.1.1)) := by
      rw [AddChar.map_nsmul_eq_pow]
    _ = ZMod.stdAddChar
        ((x.2 : ZMod x.1.1) * (n : ZMod x.1.1)) := by
      congr 1
      simp [nsmul_eq_mul, mul_comm]
private theorem bv54_addOrderOf_coe_unit {q : ℕ} [NeZero q]
    (u : (ZMod q)ˣ) :
    addOrderOf (u : ZMod q) = q := by
  rw [← ZMod.natCast_zmod_val (u : ZMod q)]
  rw [ZMod.addOrderOf_coe (u : ZMod q).val (NeZero.ne q)]
  have hu := ZMod.val_coe_unit_coprime u
  rw [Nat.gcd_comm, hu.gcd_eq_one, Nat.div_one]
theorem addOrderOf_reducedFractionPoint {Q : ℕ}
    (x : reducedFractionIndices Q) :
    addOrderOf (reducedFractionPoint x) = x.1.1 := by
  apply Nat.dvd_antisymm
  · rw [← bv54_addOrderOf_coe_unit x.2]
    exact addOrderOf_map_dvd ZMod.toAddCircle (x.2 : ZMod x.1.1)
  · rw [← bv54_addOrderOf_coe_unit x.2,
      addOrderOf_dvd_iff_nsmul_eq_zero]
    apply ZMod.toAddCircle_injective x.1.1
    rw [AddMonoidHom.map_nsmul, map_zero]
    rw [show ZMod.toAddCircle (x.2 : ZMod x.1.1) =
      reducedFractionPoint x by rfl]
    rw [addOrderOf_nsmul_eq_zero]
theorem reducedFractionPoint_injective {Q : ℕ} :
    Function.Injective
      (reducedFractionPoint : reducedFractionIndices Q → UnitAddCircle) := by
  intro x y hxy
  have hq : x.1.1 = y.1.1 := by
    rw [← addOrderOf_reducedFractionPoint x,
      ← addOrderOf_reducedFractionPoint y, hxy]
  rcases x with ⟨q, u⟩
  rcases y with ⟨r, v⟩
  have hqr : q = r := Subtype.ext hq
  subst r
  have huv : u = v := by
    apply Units.ext
    apply ZMod.toAddCircle_injective q.1
    exact hxy
  subst v
  exact Sigma.ext_iff.mpr ⟨rfl, HEq.rfl⟩
theorem one_div_sq_le_dist_reducedFractionPoint
    {Q : ℕ} {x y : reducedFractionIndices Q} (hxy : x ≠ y) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤
      dist (reducedFractionPoint x) (reducedFractionPoint y) := by
  have hxq := x.1.2
  have hyq := y.1.2
  simp only [Finset.mem_Icc] at hxq hyq
  have hQ : 0 < Q := by omega
  have hxzero : x.1.1 • reducedFractionPoint x = 0 := by
    rw [← addOrderOf_reducedFractionPoint x, addOrderOf_nsmul_eq_zero]
  have hyzero : y.1.1 • reducedFractionPoint y = 0 := by
    rw [← addOrderOf_reducedFractionPoint y, addOrderOf_nsmul_eq_zero]
  have hproduct :
      (x.1.1 * y.1.1) •
          (reducedFractionPoint x - reducedFractionPoint y) = 0 := by
    rw [nsmul_sub]
    rw [mul_nsmul, hxzero, nsmul_zero]
    rw [mul_comm, mul_nsmul, hyzero, nsmul_zero, sub_zero]
  have hproduct_pos : 0 < x.1.1 * y.1.1 := Nat.mul_pos hxq.1 hyq.1
  have hfinite :
      IsOfFinAddOrder (reducedFractionPoint x - reducedFractionPoint y) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨x.1.1 * y.1.1, hproduct_pos, hproduct⟩
  have hdiff : reducedFractionPoint x - reducedFractionPoint y ≠ 0 :=
    sub_ne_zero.mpr (reducedFractionPoint_injective.ne hxy)
  have horder :
      addOrderOf (reducedFractionPoint x - reducedFractionPoint y) ≤
        x.1.1 * y.1.1 :=
    addOrderOf_le_of_nsmul_eq_zero hproduct_pos hproduct
  have hunit :
      (1 : ℝ) ≤
        (addOrderOf
          (reducedFractionPoint x - reducedFractionPoint y) : ℝ) *
          ‖reducedFractionPoint x - reducedFractionPoint y‖ := by
    simpa [nsmul_eq_mul] using
      AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hfinite hdiff
  rw [dist_eq_norm]
  rw [div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hQ))]
  calc
    (1 : ℝ) ≤
        (addOrderOf
          (reducedFractionPoint x - reducedFractionPoint y) : ℝ) *
          ‖reducedFractionPoint x - reducedFractionPoint y‖ := hunit
    _ ≤ ((x.1.1 * y.1.1 : ℕ) : ℝ) *
          ‖reducedFractionPoint x - reducedFractionPoint y‖ := by
      gcongr
    _ ≤ (Q : ℝ) ^ 2 *
          ‖reducedFractionPoint x - reducedFractionPoint y‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      norm_cast
      nlinarith
    _ = ‖reducedFractionPoint x - reducedFractionPoint y‖ *
          (Q : ℝ) ^ 2 := by ring
end
end BoundedGaps.Maynard
end ImportedBV54
section ImportedBV55
open scoped BigOperators
noncomputable section
namespace BoundedGaps.Maynard.AdditiveLargeSieve
private noncomputable def bv55_phase (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)
private lemma bv55_phase_nat_mul (x : ℝ) (n : ℕ) :
    bv55_phase ((n : ℝ) * x) = bv55_phase x ^ n := by
  rw [bv55_phase, bv55_phase, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
private lemma bv55_phase_add (x y : ℝ) :
    bv55_phase (x + y) = bv55_phase x * bv55_phase y := by
  rw [bv55_phase, bv55_phase, bv55_phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring
private lemma bv55_sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero (t : ℝ)
    (ht : (t : UnitAddCircle) ≠ 0) :
    Real.sin (Real.pi * t) ≠ 0 := by
  rw [Real.sin_ne_zero_iff]
  intro n hn
  apply ht
  rw [AddCircle.coe_eq_zero_iff]
  refine ⟨n, ?_⟩
  have hnt : (n : ℝ) = t := by
    nlinarith [Real.pi_pos]
  simpa [zsmul_eq_mul] using hnt
private lemma bv55_phase_half_denominator (t : ℝ) :
    (1 - bv55_phase t) * Complex.I =
      2 * bv55_phase (t / 2) * (Real.sin (Real.pi * t) : ℂ) := by
  rw [show bv55_phase t = bv55_phase (t / 2 + t / 2) by congr 1; ring,
    bv55_phase_add]
  simp only [bv55_phase]
  have hhalf : Complex.exp (2 * Real.pi * Complex.I * ((t / 2 : ℝ) : ℂ)) =
      Complex.exp (Real.pi * Complex.I * t) := by
    congr 1
    push_cast
    ring
  rw [hhalf]
  rw [Complex.ofReal_sin]
  rw [show ((Real.pi * t : ℝ) : ℂ) =
      (Real.pi : ℂ) * (t : ℂ) by push_cast; rfl]
  change (1 - Complex.exp (Real.pi * Complex.I * t) *
      Complex.exp (Real.pi * Complex.I * t)) * Complex.I =
    2 * Complex.exp (Real.pi * Complex.I * t) *
      (Complex.sin (Real.pi * t) : ℂ)
  rw [Complex.sin]
  have hcancel :
      Complex.exp (Real.pi * Complex.I * t) *
          Complex.exp (-(Real.pi * Complex.I * t)) = 1 := by
    rw [← Complex.exp_add]
    simp
  ring_nf
  rw [show Complex.I * Complex.exp (Real.pi * Complex.I * t) *
      Complex.exp (-(Real.pi * Complex.I * t)) = Complex.I by
        rw [mul_assoc, hcancel, mul_one]]
private lemma bv55_unitAddCircleAddChar_nsmul_coe (n : ℕ) (t : ℝ) :
    BoundedGaps.Maynard.unitAddCircleAddChar
        (n • (t : UnitAddCircle)) = bv55_phase ((n : ℝ) * t) := by
  rw [AddChar.map_nsmul_eq_pow, bv55_phase_nat_mul]
  congr 1
  rw [BoundedGaps.Maynard.unitAddCircleAddChar]
  change ((AddCircle.toCircle (t : UnitAddCircle) : Circle) : ℂ) = bv55_phase t
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  simp only [bv55_phase]
  congr 1
  push_cast
  ring
private lemma bv55_phase_ne_one_of_unitAddCircle_ne_zero (t : ℝ)
    (ht : (t : UnitAddCircle) ≠ 0) : bv55_phase t ≠ 1 := by
  intro hphase
  have hzero : (1 - bv55_phase t) * Complex.I = 0 := by rw [hphase]; ring
  have hzero' :
      2 * bv55_phase (t / 2) * (Real.sin (Real.pi * t) : ℂ) = 0 := by
    rw [← bv55_phase_half_denominator]
    exact hzero
  have hsinC : (Real.sin (Real.pi * t) : ℂ) = 0 :=
    (mul_eq_zero.mp hzero').resolve_left
      (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
  exact bv55_sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero t ht
    (Complex.ofReal_eq_zero.mp hsinC)
private lemma bv55_sum_Ioc_nat_eq_sum_range_succ
    {A : Type*} [AddCommMonoid A] (f : ℕ → A) (m0 N : ℕ) :
    (∑ n ∈ Finset.Ioc m0 (m0 + N), f n) =
      ∑ k ∈ Finset.range N, f (m0 + k + 1) := by
  let e : ℕ ↪ ℕ :=
    ⟨fun k ↦ m0 + k + 1, by intro a b hab; dsimp at hab; omega⟩
  have hset : Finset.Ioc m0 (m0 + N) = (Finset.range N).map e := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_map, Finset.mem_range, e]
    constructor
    · intro hn
      try dsimp [e]
      refine ⟨n - m0 - 1, ?_, ?_⟩
      · omega
      · omega
    · rintro ⟨k, hk, rfl⟩
      try dsimp [e]
      omega
  rw [hset, Finset.sum_map]
  simp [e]
private lemma bv55_sum_phase_Ioc (t : ℝ) (ht : (t : UnitAddCircle) ≠ 0)
    (m0 N : ℕ) :
    (∑ n ∈ Finset.Ioc m0 (m0 + N),
      bv55_phase ((n : ℝ) * t)) =
      bv55_phase (((m0 : ℝ) + 1) * t) *
        ((1 - bv55_phase ((N : ℝ) * t)) / (1 - bv55_phase t)) := by
  rw [bv55_sum_Ioc_nat_eq_sum_range_succ]
  have hterm (k : ℕ) :
      bv55_phase (((m0 + k + 1 : ℕ) : ℝ) * t) =
        bv55_phase (((m0 : ℝ) + 1) * t) * bv55_phase t ^ k := by
    have harg : (((m0 + k + 1 : ℕ) : ℝ) * t) =
        (((m0 : ℝ) + 1) * t) + ((k : ℝ) * t) := by
      push_cast
      ring
    rw [harg, bv55_phase_add, bv55_phase_nat_mul]
  simp_rw [hterm]
  rw [← Finset.mul_sum, geom_sum_eq
    (bv55_phase_ne_one_of_unitAddCircle_ne_zero t ht)]
  rw [bv55_phase_nat_mul]
  congr 1
  rw [show bv55_phase t - 1 = -(1 - bv55_phase t) by ring, div_neg]
  ring
private lemma bv55_phase_one_half_split (a t : ℝ) :
    bv55_phase ((a + 1) * t) =
      bv55_phase ((a + 1 / 2) * t) * bv55_phase (t / 2) := by
  rw [show (a + 1) * t = (a + 1 / 2) * t + t / 2 by ring,
    bv55_phase_add]
private lemma bv55_phase_add_nat_interval (a t : ℝ) (N : ℕ) :
    bv55_phase ((a + 1) * t) * bv55_phase ((N : ℝ) * t) =
      bv55_phase (((a + (N : ℝ)) + 1) * t) := by
  rw [← bv55_phase_add]
  congr 1
  ring
private lemma bv55_half_phase_ratio {H Z s : ℂ}
    (hden : (1 - Z) * Complex.I = 2 * H * s)
    (hZ : Z ≠ 1) (hs : s ≠ 0) :
    H * (1 - Z)⁻¹ = (Complex.I / 2) * s⁻¹ := by
  field_simp [sub_ne_zero.mpr hZ, hs]
  calc
    H * 2 * s = 2 * H * s := by ring
    _ = (1 - Z) * Complex.I := hden.symm
theorem sum_unitAddCircleAddChar_Ioc_eq_cosecant
    (t : ℝ) (ht : (t : UnitAddCircle) ≠ 0) (m0 N : ℕ) :
    (∑ n ∈ Finset.Ioc m0 (m0 + N),
      BoundedGaps.Maynard.unitAddCircleAddChar (n • (t : UnitAddCircle))) =
      Complex.I / 2 *
        (Complex.exp (2 * Real.pi * Complex.I *
          (((m0 : ℝ) + 1 / 2) * t)) -
         Complex.exp (2 * Real.pi * Complex.I *
          ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t))) *
        (((Real.sin (Real.pi * t))⁻¹ : ℝ) : ℂ) := by
  calc
    (∑ n ∈ Finset.Ioc m0 (m0 + N),
        BoundedGaps.Maynard.unitAddCircleAddChar
          (n • (t : UnitAddCircle))) =
        ∑ n ∈ Finset.Ioc m0 (m0 + N), bv55_phase ((n : ℝ) * t) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact bv55_unitAddCircleAddChar_nsmul_coe n t
    _ = bv55_phase (((m0 : ℝ) + 1) * t) *
        ((1 - bv55_phase ((N : ℝ) * t)) / (1 - bv55_phase t)) :=
      bv55_sum_phase_Ioc t ht m0 N
    _ = Complex.I / 2 *
        (Complex.exp (2 * Real.pi * Complex.I *
          (((m0 : ℝ) + 1 / 2) * t)) -
         Complex.exp (2 * Real.pi * Complex.I *
          ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t))) *
        (((Real.sin (Real.pi * t))⁻¹ : ℝ) : ℂ) := by
      let A : ℂ := bv55_phase (((m0 : ℝ) + 1 / 2) * t)
      let B : ℂ := bv55_phase ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t)
      let H : ℂ := bv55_phase (t / 2)
      let Z : ℂ := bv55_phase t
      let s : ℂ := (Real.sin (Real.pi * t) : ℂ)
      have hstart : bv55_phase (((m0 : ℝ) + 1) * t) = A * H := by
        dsimp [A, H]
        exact bv55_phase_one_half_split (m0 : ℝ) t
      have hend : bv55_phase (((m0 : ℝ) + 1) * t) *
          bv55_phase ((N : ℝ) * t) = B * H := by
        have h₁ := bv55_phase_add_nat_interval (m0 : ℝ) t N
        have h₂ := bv55_phase_one_half_split (((m0 + N : ℕ) : ℝ)) t
        dsimp [B, H]
        calc
          _ = bv55_phase (((m0 : ℝ) + (N : ℝ) + 1) * t) := h₁
          _ = bv55_phase ((((m0 + N : ℕ) : ℝ) + 1) * t) := by
            congr 1
            push_cast
            ring
          _ = _ := h₂
      have hnum : bv55_phase (((m0 : ℝ) + 1) * t) *
          (1 - bv55_phase ((N : ℝ) * t)) = (A - B) * H := by
        calc
          _ = bv55_phase (((m0 : ℝ) + 1) * t) -
              bv55_phase (((m0 : ℝ) + 1) * t) * bv55_phase ((N : ℝ) * t) := by ring
          _ = A * H - bv55_phase (((m0 : ℝ) + 1) * t) *
              bv55_phase ((N : ℝ) * t) := by rw [hstart]
          _ = A * H - B * H := by rw [hend]
          _ = (A - B) * H := by ring
      have hden : (1 - Z) * Complex.I = 2 * H * s := by
        dsimp [Z, H, s]
        exact bv55_phase_half_denominator t
      have hratio : H * (1 - Z)⁻¹ = (Complex.I / 2) * s⁻¹ :=
        bv55_half_phase_ratio hden
          (bv55_phase_ne_one_of_unitAddCircle_ne_zero t ht)
          (Complex.ofReal_ne_zero.mpr
            (bv55_sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero t ht))
      dsimp [A, B, H, Z, s] at hnum hratio ⊢
      calc
        bv55_phase (((m0 : ℝ) + 1) * t) *
            ((1 - bv55_phase ((N : ℝ) * t)) / (1 - bv55_phase t)) =
            (bv55_phase (((m0 : ℝ) + 1) * t) *
              (1 - bv55_phase ((N : ℝ) * t))) * (1 - bv55_phase t)⁻¹ := by
                rw [div_eq_mul_inv]
                ring
        _ = ((bv55_phase (((m0 : ℝ) + 1 / 2) * t) -
              bv55_phase ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t)) *
              bv55_phase (t / 2)) * (1 - bv55_phase t)⁻¹ := by rw [hnum]
        _ = (Complex.I / 2) *
              (bv55_phase (((m0 : ℝ) + 1 / 2) * t) -
                bv55_phase ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t)) *
              (Real.sin (Real.pi * t) : ℂ)⁻¹ := by
                rw [show ((bv55_phase (((m0 : ℝ) + 1 / 2) * t) -
                    bv55_phase ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t)) *
                    bv55_phase (t / 2)) * (1 - bv55_phase t)⁻¹ =
                  (bv55_phase (((m0 : ℝ) + 1 / 2) * t) -
                    bv55_phase ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t)) *
                    (bv55_phase (t / 2) * (1 - bv55_phase t)⁻¹) by ring]
                rw [hratio]
                ring
        _ = _ := by
          simp only [bv55_phase]
          push_cast
          ring
end BoundedGaps.Maynard.AdditiveLargeSieve
end
end ImportedBV55
section ImportedBV56
open scoped BigOperators ComplexConjugate
open Metric
namespace BoundedGaps.Maynard
noncomputable section
open AdditiveLargeSieve
private noncomputable def bv56_phase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
private def bv56_lift (x : UnitAddCircle) : ℝ :=
  AddCircle.equivIco 1 (0 : ℝ) x
private lemma bv56_coe_lift (x : UnitAddCircle) : (bv56_lift x : UnitAddCircle) = x := by
  exact AddCircle.coe_equivIco
private lemma bv56_phase_norm (x : ℝ) : ‖bv56_phase x‖ = 1 := by
  rw [bv56_phase]
  exact Complex.norm_exp_ofReal_mul_I _
private lemma bv56_char_coe_phase (x : ℝ) (n : ℕ) :
    unitAddCircleAddChar (n • (x : UnitAddCircle)) = bv56_phase ((n : ℝ) * x) := by
  unfold unitAddCircleAddChar bv56_phase
  change Circle.coeHom (AddCircle.toCircle (n • (x : UnitAddCircle))) = _
  rw [AddCircle.toCircle_nsmul, map_pow, AddCircle.toCircle_apply_mk]
  rw [show Circle.coeHom (Circle.exp (2 * Real.pi / 1 * x)) =
      Complex.exp ((2 * Real.pi / 1 * x : ℝ) * Complex.I) by rfl]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring_nf
private lemma bv56_char_lift_phase (x : UnitAddCircle) (n : ℕ) :
    unitAddCircleAddChar (n • x) = bv56_phase ((n : ℝ) * bv56_lift x) := by
  calc
    unitAddCircleAddChar (n • x) =
        unitAddCircleAddChar (n • (bv56_lift x : UnitAddCircle)) := by
      rw [bv56_coe_lift]
    _ = bv56_phase ((n : ℝ) * bv56_lift x) := bv56_char_coe_phase (bv56_lift x) n
private lemma bv56_phase_sub_factor (a x y : ℝ) :
    bv56_phase (a * (x - y)) = bv56_phase (a * x) * star (bv56_phase (a * y)) := by
  unfold bv56_phase
  simp only [Complex.star_def]
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  simp [Complex.conj_ofReal, Complex.conj_I]
  rw [show (starRingEnd ℂ) (2 : ℂ) = 2 by
    rw [map_ofNat]]
  ring_nf
private lemma bv56_sum_phase_norm_sq_expand
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ℕ) (y : ι → ℝ) (v : ι → ℂ) :
    (((∑ n ∈ S, ‖∑ r, bv56_phase ((n : ℝ) * y r) * v r‖ ^ 2 : ℝ) : ℂ)) =
      ∑ r, ∑ s,
        v r * star (v s) *
          ∑ n ∈ S, bv56_phase ((n : ℝ) * (y r - y s)) := by
  calc
    (((∑ n ∈ S, ‖∑ r, bv56_phase ((n : ℝ) * y r) * v r‖ ^ 2 : ℝ) : ℂ)) =
        ∑ n ∈ S,
          (∑ r, bv56_phase ((n : ℝ) * y r) * v r) *
            star (∑ s, bv56_phase ((n : ℝ) * y s) * v s) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      rw [Complex.star_def]
      ring
    _ = ∑ n ∈ S, ∑ r, ∑ s,
          (bv56_phase ((n : ℝ) * y r) * v r) *
            star (bv56_phase ((n : ℝ) * y s) * v s) := by
      simp only [Complex.star_def, map_sum, star_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      simp only [map_mul]
      ring
    _ = ∑ r, ∑ s,
          v r * star (v s) *
            ∑ n ∈ S, bv56_phase ((n : ℝ) * (y r - y s)) := by
      simp only [Complex.star_def]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      simp only [map_mul]
      have hphase := bv56_phase_sub_factor (n : ℝ) (y r) (y s)
      simp only [Complex.star_def] at hphase
      calc
        bv56_phase ((n : ℝ) * y r) * v r *
            ((starRingEnd ℂ) (bv56_phase ((n : ℝ) * y s)) *
              (starRingEnd ℂ) (v s)) =
            (bv56_phase ((n : ℝ) * y r) *
              (starRingEnd ℂ) (bv56_phase ((n : ℝ) * y s))) *
              (v r * (starRingEnd ℂ) (v s)) := by ring
        _ = bv56_phase ((n : ℝ) * (y r - y s)) *
              (v r * (starRingEnd ℂ) (v s)) := by rw [← hphase]
        _ = v r * (starRingEnd ℂ) (v s) *
              bv56_phase ((n : ℝ) * (y r - y s)) := by ring
private lemma bv56_sum_phase_diag (S : Finset ℕ) (y : ℝ) :
    ∑ n ∈ S, bv56_phase ((n : ℝ) * (y - y)) = (S.card : ℂ) := by
  simp [bv56_phase]
private lemma bv56_sum_phase_norm_sq_eq_diag_add_offDiagonal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ℕ) (y : ι → ℝ) (v : ι → ℂ) :
    (((∑ n ∈ S, ‖∑ r, bv56_phase ((n : ℝ) * y r) * v r‖ ^ 2 : ℝ) : ℂ)) =
      ((S.card : ℝ) * ∑ r, ‖v r‖ ^ 2 : ℝ) +
        ∑ r, ∑ s ∈ Finset.univ.erase r,
          v r * star (v s) *
            ∑ n ∈ S, bv56_phase ((n : ℝ) * (y r - y s)) := by
  rw [bv56_sum_phase_norm_sq_expand S y v]
  calc
    (∑ r, ∑ s,
        v r * star (v s) *
          ∑ n ∈ S, bv56_phase ((n : ℝ) * (y r - y s))) =
        ∑ r, (v r * star (v r) *
            ∑ n ∈ S, bv56_phase ((n : ℝ) * (y r - y r)) +
          ∑ s ∈ Finset.univ.erase r,
            v r * star (v s) *
              ∑ n ∈ S, bv56_phase ((n : ℝ) * (y r - y s))) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [add_comm]
      exact (Finset.sum_erase_add Finset.univ
        (fun s => v r * star (v s) *
          ∑ n ∈ S, bv56_phase ((n : ℝ) * (y r - y s)))
        (Finset.mem_univ r)).symm
    _ = ∑ r, (((S.card : ℝ) * ‖v r‖ ^ 2 : ℝ) : ℂ) +
          ∑ r, ∑ s ∈ Finset.univ.erase r,
            v r * star (v s) *
              ∑ n ∈ S, bv56_phase ((n : ℝ) * (y r - y s)) := by
      rw [Finset.sum_add_distrib]
      apply congrArg (fun z : ℂ => z + _)
      apply Finset.sum_congr rfl
      intro r _
      rw [bv56_sum_phase_diag]
      simp only [Complex.star_def, RCLike.mul_conj]
      push_cast
      exact mul_comm _ _
    _ = (((S.card : ℝ) * ∑ r, ‖v r‖ ^ 2 : ℝ) : ℂ) +
          ∑ r, ∑ s ∈ Finset.univ.erase r,
            v r * star (v s) *
              ∑ n ∈ S, bv56_phase ((n : ℝ) * (y r - y s)) := by
      congr 1
      push_cast
      rw [Finset.mul_sum]
private lemma bv56_sum_phase_Ioc_eq_cosecant
    (t : ℝ) (ht : (t : UnitAddCircle) ≠ 0) (m0 N : ℕ) :
    (∑ n ∈ Finset.Ioc m0 (m0 + N), bv56_phase ((n : ℝ) * t)) =
      Complex.I / 2 *
        (bv56_phase (((m0 : ℝ) + 1 / 2) * t) -
          bv56_phase ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t)) *
        (((Real.sin (Real.pi * t))⁻¹ : ℝ) : ℂ) := by
  calc
    (∑ n ∈ Finset.Ioc m0 (m0 + N), bv56_phase ((n : ℝ) * t)) =
        ∑ n ∈ Finset.Ioc m0 (m0 + N),
          unitAddCircleAddChar (n • (t : UnitAddCircle)) := by
      apply Finset.sum_congr rfl
      intro n _
      exact (bv56_char_coe_phase t n).symm
    _ = Complex.I / 2 *
        (Complex.exp (2 * Real.pi * Complex.I *
          (((m0 : ℝ) + 1 / 2) * t)) -
         Complex.exp (2 * Real.pi * Complex.I *
          ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t))) *
        (((Real.sin (Real.pi * t))⁻¹ : ℝ) : ℂ) :=
      sum_unitAddCircleAddChar_Ioc_eq_cosecant t ht m0 N
    _ = _ := by
      simp only [bv56_phase]
      congr 3 <;> push_cast <;> ring_nf
private lemma bv56_offDiagonal_eq_endpoint_forms
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (v : ι → ℂ)
    (hneq : ∀ r s, r ≠ s →
      ((y r - y s : ℝ) : UnitAddCircle) ≠ 0)
    (m0 N : ℕ) :
    (∑ r, ∑ s ∈ Finset.univ.erase r,
      v r * star (v s) *
        ∑ n ∈ Finset.Ioc m0 (m0 + N),
          bv56_phase ((n : ℝ) * (y r - y s))) =
      Complex.I / 2 *
        (cosecantBilinearForm y
            (fun r => v r * bv56_phase (((m0 : ℝ) + 1 / 2) * y r)) -
          cosecantBilinearForm y
            (fun r => v r *
              bv56_phase ((((m0 + N : ℕ) : ℝ) + 1 / 2) * y r))) := by
  rw [cosecantBilinearForm, cosecantBilinearForm]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hrs : r ≠ s := Ne.symm (Finset.ne_of_mem_erase hs)
  rw [bv56_sum_phase_Ioc_eq_cosecant (y r - y s) (hneq r s hrs)]
  rw [bv56_phase_sub_factor, bv56_phase_sub_factor]
  simp only [star_mul']
  ring
private lemma bv56_phase_twist_energy
    {ι : Type*} [Fintype ι]
    (a : ℝ) (y : ι → ℝ) (v : ι → ℂ) :
    (∑ r, ‖v r * bv56_phase (a * y r)‖ ^ 2) = ∑ r, ‖v r‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro r _
  rw [Complex.norm_mul, bv56_phase_norm, mul_one]
private lemma bv56_norm_offDiagonal_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (y r : UnitAddCircle) (y s : UnitAddCircle))
    (v : ι → ℂ) (m0 N : ℕ) :
    ‖∑ r, ∑ s ∈ Finset.univ.erase r,
      v r * star (v s) *
        ∑ n ∈ Finset.Ioc m0 (m0 + N),
          bv56_phase ((n : ℝ) * (y r - y s))‖ ≤
      δ⁻¹ * ∑ r, ‖v r‖ ^ 2 := by
  have hneq : ∀ r s, r ≠ s →
      ((y r - y s : ℝ) : UnitAddCircle) ≠ 0 := by
    intro r s hrs
    change (y r : UnitAddCircle) - (y s : UnitAddCircle) ≠ 0
    exact sub_ne_zero.mpr (dist_pos.mp (hδ.trans_le (hsep r s hrs)))
  rw [bv56_offDiagonal_eq_endpoint_forms y v hneq m0 N]
  let u₀ : ι → ℂ :=
    fun r => v r * bv56_phase (((m0 : ℝ) + 1 / 2) * y r)
  let u₁ : ι → ℂ :=
    fun r => v r * bv56_phase ((((m0 + N : ℕ) : ℝ) + 1 / 2) * y r)
  have h₀ := norm_cosecantBilinearForm_le y hδ hsep u₀
  have h₁ := norm_cosecantBilinearForm_le y hδ hsep u₁
  have he₀ : (∑ r, ‖u₀ r‖ ^ 2) = ∑ r, ‖v r‖ ^ 2 := by
    exact bv56_phase_twist_energy _ y v
  have he₁ : (∑ r, ‖u₁ r‖ ^ 2) = ∑ r, ‖v r‖ ^ 2 := by
    exact bv56_phase_twist_energy _ y v
  calc
    ‖Complex.I / 2 *
        (cosecantBilinearForm y u₀ - cosecantBilinearForm y u₁)‖ =
        (1 / 2 : ℝ) *
          ‖cosecantBilinearForm y u₀ - cosecantBilinearForm y u₁‖ := by
      rw [Complex.norm_mul, norm_div, Complex.norm_I]
      norm_num
    _ ≤ (1 / 2 : ℝ) *
        (‖cosecantBilinearForm y u₀‖ +
          ‖cosecantBilinearForm y u₁‖) := by
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) *
        (δ⁻¹ * ∑ r, ‖v r‖ ^ 2 + δ⁻¹ * ∑ r, ‖v r‖ ^ 2) := by
      gcongr
      · simpa only [he₀] using h₀
      · simpa only [he₁] using h₁
    _ = δ⁻¹ * ∑ r, ‖v r‖ ^ 2 := by ring
private lemma bv56_sum_phase_norm_sq_Ioc_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (y r : UnitAddCircle) (y s : UnitAddCircle))
    (m0 N : ℕ) (v : ι → ℂ) :
    (∑ n ∈ Finset.Ioc m0 (m0 + N),
      ‖∑ r, bv56_phase ((n : ℝ) * y r) * v r‖ ^ 2) ≤
      ((N : ℝ) + δ⁻¹) * ∑ r, ‖v r‖ ^ 2 := by
  let S : Finset ℕ := Finset.Ioc m0 (m0 + N)
  let E : ℝ := ∑ r, ‖v r‖ ^ 2
  let O : ℂ := ∑ r, ∑ s ∈ Finset.univ.erase r,
    v r * star (v s) *
      ∑ n ∈ S, bv56_phase ((n : ℝ) * (y r - y s))
  have hexpand :
      (((∑ n ∈ S, ‖∑ r, bv56_phase ((n : ℝ) * y r) * v r‖ ^ 2 : ℝ) : ℂ)) =
        ((S.card : ℝ) * E : ℝ) + O := by
    exact bv56_sum_phase_norm_sq_eq_diag_add_offDiagonal S y v
  have hre := congrArg Complex.re hexpand
  have hre' :
      (∑ n ∈ S, ‖∑ r, bv56_phase ((n : ℝ) * y r) * v r‖ ^ 2) =
        (S.card : ℝ) * E + O.re := by
    simpa only [Complex.add_re, Complex.ofReal_re] using hre
  have hcard : (S.card : ℝ) = N := by
    dsimp only [S]
    rw [Nat.card_Ioc]
    norm_num
  have hO : ‖O‖ ≤ δ⁻¹ * E := by
    exact bv56_norm_offDiagonal_le y hδ hsep v m0 N
  calc
    (∑ n ∈ Finset.Ioc m0 (m0 + N),
        ‖∑ r, bv56_phase ((n : ℝ) * y r) * v r‖ ^ 2) =
        (N : ℝ) * E + O.re := by rw [hre', hcard]
    _ ≤ (N : ℝ) * E + ‖O‖ :=
      add_le_add_right (Complex.re_le_norm O) _
    _ ≤ (N : ℝ) * E + δ⁻¹ * E :=
      add_le_add_right hO _
    _ = ((N : ℝ) + δ⁻¹) * ∑ r, ‖v r‖ ^ 2 := by
      dsimp only [E]
      ring
theorem sum_norm_sq_unitAddCircleAddChar_Ioc_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → UnitAddCircle) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s → δ ≤ dist (x r) (x s))
    (m0 N : ℕ) (c : ℕ → ℂ) :
    (∑ r, ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
      c n * unitAddCircleAddChar (n • x r)‖ ^ 2) ≤
      ((N : ℝ) + δ⁻¹) *
        ∑ n ∈ Finset.Ioc m0 (m0 + N), ‖c n‖ ^ 2 := by
  classical
  let S : Finset ℕ := Finset.Ioc m0 (m0 + N)
  let y : ι → ℝ := fun r => bv56_lift (x r)
  let C : ι → {n : ℕ // n ∈ S} → ℂ :=
    fun r n => unitAddCircleAddChar (n.1 • x r)
  let w : {n : ℕ // n ∈ S} → ℂ := fun n => c n.1
  have hsep' : ∀ r s, r ≠ s →
      δ ≤ dist (y r : UnitAddCircle) (y s : UnitAddCircle) := by
    intro r s hrs
    simpa only [y, bv56_coe_lift] using hsep r s hrs
  have hA : 0 ≤ (N : ℝ) + δ⁻¹ :=
    add_nonneg (Nat.cast_nonneg N) (inv_nonneg.mpr hδ.le)
  have hdual : ∀ v : ι → ℂ,
      (∑ n : {n : ℕ // n ∈ S}, ‖∑ r, C r n * v r‖ ^ 2) ≤
        ((N : ℝ) + δ⁻¹) * ∑ r, ‖v r‖ ^ 2 := by
    intro v
    dsimp only [C]
    rw [Finset.sum_coe_sort S
      (fun n : ℕ => ‖∑ r, unitAddCircleAddChar (n • x r) * v r‖ ^ 2)]
    simpa only [S, y, bv56_char_lift_phase] using
      bv56_sum_phase_norm_sq_Ioc_le y hδ hsep' m0 N v
  have htranspose := finite_transpose_l2_bound C hA hdual w
  dsimp only [C, w] at htranspose
  have hinner (r : ι) :
      (∑ n : {n : ℕ // n ∈ S},
        unitAddCircleAddChar (n.1 • x r) * c n.1) =
        ∑ n ∈ S, unitAddCircleAddChar (n • x r) * c n :=
    Finset.sum_coe_sort S
      (fun n : ℕ => unitAddCircleAddChar (n • x r) * c n)
  simp_rw [hinner] at htranspose
  rw [Finset.sum_coe_sort S (fun n : ℕ => ‖c n‖ ^ 2)] at htranspose
  simpa only [S, mul_comm] using htranspose
end
end BoundedGaps.Maynard
end ImportedBV56
section ImportedBV57
open scoped BigOperators
noncomputable section
namespace BoundedGaps.Maynard
theorem sum_norm_sq_reducedFraction_stdAddChar_Ioc_le
    (Q m0 N : ℕ) (c : ℕ → ℂ) :
    (∑ z : reducedFractionIndices Q,
      ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
        c n * ZMod.stdAddChar
          ((z.2 : ZMod z.1.1) * (n : ZMod z.1.1))‖ ^ 2) ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ Finset.Ioc m0 (m0 + N), ‖c n‖ ^ 2 := by
  classical
  by_cases hQ : Q = 0
  · subst Q
    simp [reducedFractionIndices, positiveModuliUpTo]
    positivity
  · have hQpos : (0 : ℝ) < Q := by
      exact_mod_cast Nat.pos_of_ne_zero hQ
    have hdelta : (0 : ℝ) < 1 / (Q : ℝ) ^ 2 :=
      div_pos zero_lt_one (sq_pos_of_pos hQpos)
    have hlarge := sum_norm_sq_unitAddCircleAddChar_Ioc_le
      (x := reducedFractionPoint)
      (δ := (1 : ℝ) / (Q : ℝ) ^ 2) hdelta
      (fun r s hrs => one_div_sq_le_dist_reducedFractionPoint hrs)
      m0 N c
    simp_rw [unitAddCircleAddChar_nsmul_reducedFractionPoint] at hlarge
    simpa only [inv_div, div_one] using hlarge
end BoundedGaps.Maynard
end
end ImportedBV57
section ImportedBV58
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
noncomputable def dirichletCharacterUnitTransform
    {q : ℕ} [NeZero q] (b : (ZMod q)ˣ → ℂ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ a : (ZMod q)ˣ, χ⁻¹ (a : ZMod q) * b a
private theorem bv58_star_inv_dirichletCharacter_apply_unit
    {q : ℕ} (χ : DirichletCharacter ℂ q) (a : (ZMod q)ˣ) :
    star (χ⁻¹ (a : ZMod q)) = χ (a : ZMod q) := by
  rw [MulChar.star_apply']
  simp
private theorem bv58_dirichletCharacter_map_inv_unit
    {q : ℕ} (χ : DirichletCharacter ℂ q) (a : (ZMod q)ˣ) :
    χ ((a : ZMod q)⁻¹) = (χ (a : ZMod q))⁻¹ := by
  rw [show ((a : ZMod q)⁻¹) = (a⁻¹ : (ZMod q)ˣ) by
    exact ZMod.inv_coe_unit a]
  rw [← MulChar.coe_toUnitHom χ, ← MulChar.coe_toUnitHom χ]
  simp
private theorem bv58_sum_star_inv_char_mul_inv_char_unit
    {q : ℕ} [NeZero q] (a c : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q,
      star (χ⁻¹ (a : ZMod q)) * χ⁻¹ (c : ZMod q)) =
      if a = c then (q.totient : ℂ) else 0 := by
  simp_rw [bv58_star_inv_dirichletCharacter_apply_unit]
  simp_rw [MulChar.inv_apply_eq_inv']
  calc
    (∑ χ : DirichletCharacter ℂ q,
        χ (a : ZMod q) * (χ (c : ZMod q))⁻¹) =
        ∑ χ : DirichletCharacter ℂ q,
          χ ((c : ZMod q)⁻¹) * χ (a : ZMod q) := by
      apply Finset.sum_congr rfl
      intro χ _hχ
      rw [bv58_dirichletCharacter_map_inv_unit]
      ring
    _ = if (c : ZMod q) = (a : ZMod q) then (q.totient : ℂ) else 0 :=
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ c.isUnit (a : ZMod q)
    _ = if a = c then (q.totient : ℂ) else 0 := by
      congr 1
      exact propext (by
        simpa [eq_comm] using (Units.val_inj : (a : ZMod q) = c ↔ a = c))
private theorem bv58_star_dirichletCharacterUnitTransform
    {q : ℕ} [NeZero q] (b : (ZMod q)ˣ → ℂ)
    (χ : DirichletCharacter ℂ q) :
    star (dirichletCharacterUnitTransform b χ) =
      ∑ a : (ZMod q)ˣ, star (b a) * star (χ⁻¹ (a : ZMod q)) := by
  unfold dirichletCharacterUnitTransform
  calc
    star (∑ a : (ZMod q)ˣ, χ⁻¹ (a : ZMod q) * b a) =
        ∑ a : (ZMod q)ˣ, star (χ⁻¹ (a : ZMod q) * b a) := by
      exact map_sum (starRingEnd ℂ) _ Finset.univ
    _ = ∑ a : (ZMod q)ˣ,
        star (b a) * star (χ⁻¹ (a : ZMod q)) := by
      apply Finset.sum_congr rfl
      intro a _ha
      rw [star_mul]
theorem sum_norm_sq_dirichletCharacterUnitTransform
    {q : ℕ} [NeZero q] (b : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q,
      ‖dirichletCharacterUnitTransform b χ‖ ^ 2) =
      (q.totient : ℝ) * ∑ a : (ZMod q)ˣ, ‖b a‖ ^ 2 := by
  have hcomplex :
      (∑ χ : DirichletCharacter ℂ q,
        star (dirichletCharacterUnitTransform b χ) *
          dirichletCharacterUnitTransform b χ) =
        (q.totient : ℂ) * ∑ a : (ZMod q)ˣ, star (b a) * b a := by
    simp_rw [bv58_star_dirichletCharacterUnitTransform]
    unfold dirichletCharacterUnitTransform
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    calc
      (∑ χ : DirichletCharacter ℂ q,
          ∑ a : (ZMod q)ˣ,
            ∑ c : (ZMod q)ˣ,
              (star (b a) * star (χ⁻¹ (a : ZMod q))) *
                (χ⁻¹ (c : ZMod q) * b c)) =
          ∑ a : (ZMod q)ˣ,
            ∑ c : (ZMod q)ˣ,
              ∑ χ : DirichletCharacter ℂ q,
                (star (b a) * star (χ⁻¹ (a : ZMod q))) *
                  (χ⁻¹ (c : ZMod q) * b c) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _ha
        rw [Finset.sum_comm]
      _ = ∑ a : (ZMod q)ˣ,
          ∑ c : (ZMod q)ˣ,
            (star (b a) * b c) *
              ∑ χ : DirichletCharacter ℂ q,
                star (χ⁻¹ (a : ZMod q)) * χ⁻¹ (c : ZMod q) := by
        apply Finset.sum_congr rfl
        intro a _ha
        apply Finset.sum_congr rfl
        intro c _hc
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _hχ
        ring
      _ = ∑ a : (ZMod q)ˣ,
          ∑ c : (ZMod q)ˣ,
            (star (b a) * b c) *
              (if a = c then (q.totient : ℂ) else 0) := by
        simp_rw [bv58_sum_star_inv_char_mul_inv_char_unit]
      _ = ∑ a : (ZMod q)ˣ,
          (q.totient : ℂ) * (star (b a) * b a) := by
        apply Finset.sum_congr rfl
        intro a _ha
        simp
        ring
  rw [Complex.star_def] at hcomplex
  simp_rw [← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq] at hcomplex
  exact_mod_cast hcomplex
private theorem bv58_sum_norm_sq_primitiveCharacterUnitTransform_le_all
    {q : ℕ} [NeZero q] (b : (ZMod q)ˣ → ℂ) :
    (∑ ψ : primitiveCharacters q,
      ‖dirichletCharacterUnitTransform b ψ.1‖ ^ 2) ≤
      ∑ χ : DirichletCharacter ℂ q,
        ‖dirichletCharacterUnitTransform b χ‖ ^ 2 := by
  classical
  rw [← Finset.sum_subtype
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive))
    (by simp) (fun χ ↦ ‖dirichletCharacterUnitTransform b χ‖ ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (by intros; positivity)
theorem sum_norm_sq_primitiveCharacterUnitTransform_le
    {q : ℕ} [NeZero q] (b : (ZMod q)ˣ → ℂ) :
    (∑ ψ : primitiveCharacters q,
      ‖dirichletCharacterUnitTransform b ψ.1‖ ^ 2) ≤
      (q.totient : ℝ) * ∑ a : (ZMod q)ˣ, ‖b a‖ ^ 2 := by
  rw [← sum_norm_sq_dirichletCharacterUnitTransform]
  exact bv58_sum_norm_sq_primitiveCharacterUnitTransform_le_all b
theorem weighted_sum_norm_sq_primitiveCharacterUnitTransform_le
    {q : ℕ} [NeZero q] (b : (ZMod q)ˣ → ℂ) :
    (q : ℝ) / (q.totient : ℝ) *
        ∑ ψ : primitiveCharacters q,
          ‖dirichletCharacterUnitTransform b ψ.1‖ ^ 2 ≤
      (q : ℝ) * ∑ a : (ZMod q)ˣ, ‖b a‖ ^ 2 := by
  have hphi : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr q.pos_of_neZero
  calc
    (q : ℝ) / (q.totient : ℝ) *
        ∑ ψ : primitiveCharacters q,
          ‖dirichletCharacterUnitTransform b ψ.1‖ ^ 2 ≤
        (q : ℝ) / (q.totient : ℝ) *
          ((q.totient : ℝ) * ∑ a : (ZMod q)ˣ, ‖b a‖ ^ 2) := by
      gcongr
      exact sum_norm_sq_primitiveCharacterUnitTransform_le b
    _ = (q : ℝ) * ∑ a : (ZMod q)ˣ, ‖b a‖ ^ 2 := by
      field_simp
end
end BoundedGaps.Maynard
end ImportedBV58
section ImportedBV59
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
private theorem bv59_sum_units_invCharacter_mul_stdAddChar_eq_sum_zmod
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ZMod q) :
    (∑ u : (ZMod q)ˣ,
      χ⁻¹ (u : ZMod q) * ZMod.stdAddChar ((u : ZMod q) * n)) =
      ∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (a * n) := by
  classical
  letI : Fintype (IsUnit.submonoid (ZMod q)) := Fintype.ofFinite _
  calc
    (∑ u : (ZMod q)ˣ,
        χ⁻¹ (u : ZMod q) * ZMod.stdAddChar ((u : ZMod q) * n)) =
        ∑ a : IsUnit.submonoid (ZMod q),
          χ⁻¹ (a : ZMod q) * ZMod.stdAddChar ((a : ZMod q) * n) := by
      apply Fintype.sum_equiv
        (Submonoid.unitsTypeEquivIsUnitSubmonoid (M := ZMod q)).toEquiv
      intro u
      rfl
    _ = ∑ a ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
        χ⁻¹ a * ZMod.stdAddChar (a * n) := by
      exact (Finset.sum_subtype
        (p := IsUnit) ((Finset.univ : Finset (ZMod q)).filter IsUnit)
        (by simp) (fun a ↦ χ⁻¹ a * ZMod.stdAddChar (a * n))).symm
    _ = ∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (a * n) := by
      apply Finset.sum_filter_of_ne
      intro a _ha hterm
      by_contra ha
      simp [MulChar.map_nonunit χ⁻¹ ha] at hterm
theorem dirichletCharacterUnitTransform_additive_eq_gaussSum_mul_twist
    {q : ℕ} [NeZero q] (s : Finset ℕ) (c : ℕ → ℂ)
    (ψ : primitiveCharacters q) :
    dirichletCharacterUnitTransform
        (fun u ↦ ∑ n ∈ s,
          c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))) ψ.1 =
      gaussSum ψ.1⁻¹ ZMod.stdAddChar *
        ∑ n ∈ s, c n * ψ.1 n := by
  unfold dirichletCharacterUnitTransform
  calc
    (∑ u : (ZMod q)ˣ,
        ψ.1⁻¹ (u : ZMod q) *
          ∑ n ∈ s,
            c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))) =
        ∑ u : (ZMod q)ˣ,
          ∑ n ∈ s,
            ψ.1⁻¹ (u : ZMod q) *
              (c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))) := by
      apply Finset.sum_congr rfl
      intro u _hu
      rw [Finset.mul_sum]
    _ = ∑ n ∈ s,
        ∑ u : (ZMod q)ˣ,
          ψ.1⁻¹ (u : ZMod q) *
            (c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))) := by
      rw [Finset.sum_comm]
    _ = ∑ n ∈ s, c n *
        ∑ u : (ZMod q)ˣ,
          ψ.1⁻¹ (u : ZMod q) *
            ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q)) := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _hu
      ring
    _ = ∑ n ∈ s, c n *
        (ψ.1 (n : ZMod q) * gaussSum ψ.1⁻¹ ZMod.stdAddChar) := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [bv59_sum_units_invCharacter_mul_stdAddChar_eq_sum_zmod]
      rw [primitive_fourier_expansion (χ := ψ.1) ψ.2 (n : ZMod q)]
    _ = gaussSum ψ.1⁻¹ ZMod.stdAddChar *
        ∑ n ∈ s, c n * ψ.1 n := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _hn
      ring
theorem weighted_sum_norm_sq_primitiveTwists_le_unitAdditiveSums
    {q : ℕ} [NeZero q] (s : Finset ℕ) (c : ℕ → ℂ) :
    (q : ℝ) / (q.totient : ℝ) *
        ∑ ψ : primitiveCharacters q,
          ‖∑ n ∈ s, c n * ψ.1 n‖ ^ 2 ≤
      ∑ u : (ZMod q)ˣ,
        ‖∑ n ∈ s,
          c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))‖ ^ 2 := by
  let b : (ZMod q)ˣ → ℂ := fun u ↦
    ∑ n ∈ s, c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))
  have hphi : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr q.pos_of_neZero
  have htransform (ψ : primitiveCharacters q) :
      ‖dirichletCharacterUnitTransform b ψ.1‖ ^ 2 =
        (q : ℝ) * ‖∑ n ∈ s, c n * ψ.1 n‖ ^ 2 := by
    have hψinv : ψ.1⁻¹.IsPrimitive := by
      rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
      exact ψ.2
    rw [dirichletCharacterUnitTransform_additive_eq_gaussSum_mul_twist]
    rw [norm_mul, mul_pow,
      norm_gaussSum_stdAddChar_of_isPrimitive ψ.1⁻¹ hψinv]
    rw [Real.sq_sqrt (Nat.cast_nonneg q)]
  have hsum :
      (∑ ψ : primitiveCharacters q,
        ‖dirichletCharacterUnitTransform b ψ.1‖ ^ 2) =
        (q : ℝ) *
          ∑ ψ : primitiveCharacters q,
            ‖∑ n ∈ s, c n * ψ.1 n‖ ^ 2 := by
    simp_rw [htransform, Finset.mul_sum]
  have hparseval := sum_norm_sq_primitiveCharacterUnitTransform_le b
  rw [div_mul_eq_mul_div, div_le_iff₀ hphi]
  calc
    (q : ℝ) *
        ∑ ψ : primitiveCharacters q,
          ‖∑ n ∈ s, c n * ψ.1 n‖ ^ 2 =
        ∑ ψ : primitiveCharacters q,
          ‖dirichletCharacterUnitTransform b ψ.1‖ ^ 2 := hsum.symm
    _ ≤ (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, ‖b u‖ ^ 2 := hparseval
    _ = (∑ u : (ZMod q)ˣ, ‖b u‖ ^ 2) * (q.totient : ℝ) := by ring
end
end BoundedGaps.Maynard
end ImportedBV59
section ImportedBV60
open scoped BigOperators
noncomputable section
namespace BoundedGaps.Maynard
private theorem bv60_Icc_one_eq_Ioc_zero (Q : ℕ) :
    Finset.Icc 1 Q = Finset.Ioc 0 Q := by
  ext q
  simp
  omega
private theorem bv60_sum_positiveModuliUpTo_eq_sum_Ioc
    (Q : ℕ) (f : ℕ → ℝ) :
    (∑ q : positiveModuliUpTo Q, f q.1) =
      ∑ q ∈ Finset.Ioc 0 Q, f q := by
  calc
    (∑ q : positiveModuliUpTo Q, f q.1) =
        ∑ q ∈ Finset.Icc 1 Q, f q :=
      (Finset.sum_subtype (p := fun q => q ∈ Finset.Icc 1 Q)
        (Finset.Icc 1 Q) (by simp) f).symm
    _ = ∑ q ∈ Finset.Ioc 0 Q, f q := by rw [bv60_Icc_one_eq_Ioc_zero]
private theorem bv60_sum_units_eq_sum_reduced
    (Q : ℕ) (f : reducedFractionIndices Q → ℝ) :
    (∑ q : positiveModuliUpTo Q, ∑ u : (ZMod q.1)ˣ, f ⟨q, u⟩) =
      ∑ z : reducedFractionIndices Q, f z := by
  rw [← Finset.sum_sigma]
  apply Finset.sum_congr
  · ext z
    simp
  · intro z _hz
    rfl
theorem sum_weighted_norm_sq_primitiveTwists_Ioc_le
    (Q m0 N : ℕ) (c : ℕ → ℂ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (Nat.totient q : ℝ) *
        ∑ psi : primitiveCharacters q,
          ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
            c n * psi.1 n‖ ^ 2) ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ Finset.Ioc m0 (m0 + N), ‖c n‖ ^ 2 := by
  classical
  have hfixed :
      (∑ q : positiveModuliUpTo Q,
        (q.1 : ℝ) / (Nat.totient q.1 : ℝ) *
          ∑ psi : primitiveCharacters q.1,
            ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
              c n * psi.1 n‖ ^ 2) ≤
        ∑ q : positiveModuliUpTo Q,
          ∑ u : (ZMod q.1)ˣ,
            ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
              c n * ZMod.stdAddChar
                ((u : ZMod q.1) * (n : ZMod q.1))‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro q _hq
    exact weighted_sum_norm_sq_primitiveTwists_le_unitAdditiveSums
      (q := q.1) (Finset.Ioc m0 (m0 + N)) c
  calc
    (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (Nat.totient q : ℝ) *
          ∑ psi : primitiveCharacters q,
            ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
              c n * psi.1 n‖ ^ 2) =
        ∑ q : positiveModuliUpTo Q,
          (q.1 : ℝ) / (Nat.totient q.1 : ℝ) *
            ∑ psi : primitiveCharacters q.1,
              ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
                c n * psi.1 n‖ ^ 2 :=
      (bv60_sum_positiveModuliUpTo_eq_sum_Ioc Q fun q =>
        (q : ℝ) / (Nat.totient q : ℝ) *
          ∑ psi : primitiveCharacters q,
            ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
              c n * psi.1 n‖ ^ 2).symm
    _ ≤ ∑ q : positiveModuliUpTo Q,
          ∑ u : (ZMod q.1)ˣ,
            ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
              c n * ZMod.stdAddChar
                ((u : ZMod q.1) * (n : ZMod q.1))‖ ^ 2 := hfixed
    _ = ∑ z : reducedFractionIndices Q,
          ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
            c n * ZMod.stdAddChar
              ((z.2 : ZMod z.1.1) * (n : ZMod z.1.1))‖ ^ 2 := by
      exact bv60_sum_units_eq_sum_reduced Q fun z =>
        ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
          c n * ZMod.stdAddChar
            ((z.2 : ZMod z.1.1) * (n : ZMod z.1.1))‖ ^ 2
    _ ≤ ((N : ℝ) + (Q : ℝ) ^ 2) *
          ∑ n ∈ Finset.Ioc m0 (m0 + N), ‖c n‖ ^ 2 :=
      sum_norm_sq_reducedFraction_stdAddChar_Ioc_le Q m0 N c
private theorem bv60_sum_zeroExtension_mul
    (s t : Finset ℕ) (hst : s ⊆ t) (c f : ℕ → ℂ) :
    (∑ n ∈ t, (if n ∈ s then c n else 0) * f n) =
      ∑ n ∈ s, c n * f n := by
  calc
    (∑ n ∈ t, (if n ∈ s then c n else 0) * f n) =
        ∑ n ∈ s, (if n ∈ s then c n else 0) * f n := by
      symm
      apply Finset.sum_subset hst
      intro n _hnt hns
      simp [hns]
    _ = ∑ n ∈ s, c n * f n := by
      apply Finset.sum_congr rfl
      intro n hns
      simp [hns]
private theorem bv60_sum_norm_sq_zeroExtension
    (s t : Finset ℕ) (hst : s ⊆ t) (c : ℕ → ℂ) :
    (∑ n ∈ t, ‖if n ∈ s then c n else 0‖ ^ 2) =
      ∑ n ∈ s, ‖c n‖ ^ 2 := by
  calc
    (∑ n ∈ t, ‖if n ∈ s then c n else 0‖ ^ 2) =
        ∑ n ∈ s, ‖if n ∈ s then c n else 0‖ ^ 2 := by
      symm
      apply Finset.sum_subset hst
      intro n _hnt hns
      simp [hns]
    _ = ∑ n ∈ s, ‖c n‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro n hns
      simp [hns]
theorem sum_weighted_norm_sq_primitiveTwists_subset_Ioc_le
    (Q m0 N : ℕ) (s : Finset ℕ)
    (hs : s ⊆ Finset.Ioc m0 (m0 + N)) (c : ℕ → ℂ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (Nat.totient q : ℝ) *
        ∑ psi : primitiveCharacters q,
          ‖∑ n ∈ s, c n * psi.1 n‖ ^ 2) ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ s, ‖c n‖ ^ 2 := by
  classical
  let d : ℕ → ℂ := fun n => if n ∈ s then c n else 0
  have htwist (q : ℕ) (psi : primitiveCharacters q) :
      (∑ n ∈ Finset.Ioc m0 (m0 + N), d n * psi.1 n) =
        ∑ n ∈ s, c n * psi.1 n := by
    simpa only [d] using bv60_sum_zeroExtension_mul s
      (Finset.Ioc m0 (m0 + N)) hs c (fun n => psi.1 n)
  have henergy :
      (∑ n ∈ Finset.Ioc m0 (m0 + N), ‖d n‖ ^ 2) =
        ∑ n ∈ s, ‖c n‖ ^ 2 := by
    simpa only [d] using bv60_sum_norm_sq_zeroExtension s
      (Finset.Ioc m0 (m0 + N)) hs c
  have hlarge := sum_weighted_norm_sq_primitiveTwists_Ioc_le Q m0 N d
  simp_rw [htwist] at hlarge
  rw [henergy] at hlarge
  exact hlarge
end BoundedGaps.Maynard
end
end ImportedBV60

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-bpg-multiplicative-large-sieve-chars/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Bounded Prime Gaps Stepping-Stone Lemma — Multiplicative Large Sieve Inequality Over Primitive Dirichlet Characters (q ≤ Q) (`lemma-bpg-multiplicative-large-sieve-chars`):
    Combines the Additive Large Sieve with the Gauss sum norm |τ(χ)|² = q to bound character sums averaged over all primitive Dirichlet characters of conductor q ≤ Q. -/
def multiplicative_large_sieve_chars : Prop :=
  ∀ (N Q : ℕ) (a : ℕ → ℂ), 1 ≤ N → 1 ≤ Q →
    (Finset.Icc 1 Q).sum (fun q =>
      ((q : ℝ) / (Nat.totient q : ℝ)) *
      (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).sum (fun χ =>
        ‖(Finset.Icc 1 N).sum (fun n => a n * χ (n : ZMod q))‖ ^ 2)) ≤
    ((N : ℝ) + (Q : ℝ) ^ 2) * (Finset.Icc 1 N).sum (fun n => ‖a n‖ ^ 2)

private theorem multiplicative_aux : multiplicative_large_sieve_chars := by
  classical
  intro N Q a _ _
  have hb := BoundedGaps.Maynard.sum_weighted_norm_sq_primitiveTwists_Ioc_le Q 0 N a
  have hi (n : ℕ) : Finset.Ioc 0 n = Finset.Icc 1 n := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hsub (q : ℕ) (F : DirichletCharacter ℂ q → ℝ) :
      (∑ ψ : BoundedGaps.Maynard.primitiveCharacters q, F ψ.1) =
        (Finset.univ.filter (fun ψ => ψ.IsPrimitive)).sum F :=
    (Finset.sum_subtype (p := fun ψ : DirichletCharacter ℂ q => ψ.IsPrimitive)
      (Finset.univ.filter (fun ψ => ψ.IsPrimitive)) (by simp) F).symm
  simp only [zero_add, hi] at hb
  refine le_trans ?_ hb
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  exact (hsub q (fun χ => ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2)).symm

end CrowdSharp.Lemmas




/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-bpg-type-ii-bilinear-large-sieve/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Bounded Prime Gaps Stepping-Stone Lemma — Type II Bilinear Character Sum Bound via Cauchy–Schwarz + Multiplicative Large Sieve (`lemma-bpg-type-ii-bilinear-large-sieve`):
    Applies Cauchy–Schwarz and the Multiplicative Large Sieve twice to bound Type II bilinear character sums—the heart of Bombieri–Vinogradov. -/
def type_ii_bilinear_large_sieve : Prop :=
  ∀ (M N Q : ℕ) (α β : ℕ → ℂ), 1 ≤ M → 1 ≤ N → 1 ≤ Q →
    (Finset.Icc 1 Q).sum (fun q =>
      ((q : ℝ) / (Nat.totient q : ℝ)) *
      (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).sum (fun χ =>
        ‖(Finset.Icc 1 M).sum (fun m => α m * χ (m : ZMod q)) *
         (Finset.Icc 1 N).sum (fun n => β n * χ (n : ZMod q))‖)) ≤
    Real.sqrt (((M : ℝ) + (Q : ℝ) ^ 2) * ((N : ℝ) + (Q : ℝ) ^ 2)) *
      Real.sqrt ((Finset.Icc 1 M).sum (fun m => ‖α m‖ ^ 2)) *
      Real.sqrt ((Finset.Icc 1 N).sum (fun n => ‖β n‖ ^ 2))

private theorem weighted_nested_cauchy_schwarz
    {ι : Type} {β : ι → Type} (s : Finset ι) (t : ∀ i, Finset (β i))
    (w : ι → ℝ) (f g : ∀ i, β i → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i j, 0 ≤ f i j) (hg : ∀ i j, 0 ≤ g i j) :
    (∑ i ∈ s, w i * ∑ j ∈ t i, f i j * g i j) ≤
      Real.sqrt (∑ i ∈ s, w i * ∑ j ∈ t i, f i j ^ 2) *
        Real.sqrt (∑ i ∈ s, w i * ∑ j ∈ t i, g i j ^ 2) := by
  let F : Sigma β → ℝ := fun p => w p.1 * f p.1 p.2 ^ 2
  let G : Sigma β → ℝ := fun p => w p.1 * g p.1 p.2 ^ 2
  have H := Real.sum_sqrt_mul_sqrt_le (s.sigma t) (f := F) (g := G)
    (fun p => mul_nonneg (hw _) (sq_nonneg _))
    (fun p => mul_nonneg (hw _) (sq_nonneg _))
  have hterm (i : ι) (j : β i) :
      Real.sqrt (F ⟨i,j⟩) * Real.sqrt (G ⟨i,j⟩) = w i * (f i j * g i j) := by
    dsimp [F, G]
    rw [Real.sqrt_mul (hw i), Real.sqrt_mul (hw i), Real.sqrt_sq (hf i j),
      Real.sqrt_sq (hg i j), mul_mul_mul_comm, ← sq, Real.sq_sqrt (hw i)]
  simp only [Finset.sum_sigma, hterm, F, G, ← Finset.mul_sum] at H
  exact H

theorem target_lemma : type_ii_bilinear_large_sieve := by
  classical
  intro M N Q α β hM hN hQ
  let w : ℕ → ℝ := fun q => (q : ℝ) / q.totient
  let F (q : ℕ) (χ : DirichletCharacter ℂ q) :=
    ‖∑ m ∈ Finset.Icc 1 M, α m * χ (m : ZMod q)‖
  let G (q : ℕ) (χ : DirichletCharacter ℂ q) :=
    ‖∑ n ∈ Finset.Icc 1 N, β n * χ (n : ZMod q)‖
  let t (q : ℕ) : Finset (DirichletCharacter ℂ q) :=
    Finset.univ.filter (fun χ => χ.IsPrimitive)
  have hCS := weighted_nested_cauchy_schwarz (Finset.Icc 1 Q) t w F G
    (fun _ => by dsimp [w]; positivity) (fun _ _ => norm_nonneg _)
    (fun _ _ => norm_nonneg _)
  simp only [Complex.norm_mul]
  refine hCS.trans ?_
  have hm := Real.sqrt_le_sqrt (multiplicative_aux M Q α hM hQ)
  have hn := Real.sqrt_le_sqrt (multiplicative_aux N Q β hN hQ)
  refine (mul_le_mul hm hn (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity : 0 ≤ (M : ℝ) + (Q : ℝ) ^ 2),
    Real.sqrt_mul (by positivity : 0 ≤ (N : ℝ) + (Q : ℝ) ^ 2),
    mul_mul_mul_comm, ← Real.sqrt_mul (by positivity : 0 ≤ (M : ℝ) + (Q : ℝ) ^ 2), mul_assoc]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
