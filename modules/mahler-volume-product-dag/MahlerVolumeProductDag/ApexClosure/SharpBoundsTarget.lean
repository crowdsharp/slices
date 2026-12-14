/-
SPDX-License-Identifier: Apache-2.0
OpenAI symmetric Mahler proof, adapted from openai/math at 1581d4cbdd69a0faf34b2089614fe2a814316a6a.
The imported source files and their original notices are retained in dependency order.
-/

import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic.Push
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Operator.Asymptotics
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.LeftRight
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Tactic.Ext
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.StdBasis
import MahlerVolumeProductDag.Specs
import MahlerVolumeProductDag.DimOneIntervalExactFourMahlerEliminator
import MahlerVolumeProductDag.PositiveScalingMahlerProductInvarianceAdapter
import MahlerVolumeProductDag.UnitHypercubePolarCrossPolytopeSharpnessWitness
import MahlerVolumeProductDag.UnitVolumeNormalizedMahlerGate

/- Upstream module: OAI.Analysis.Mahler.HorizontalForms -/
section
namespace OAI

open scoped TensorProduct
namespace Mahler
open AlternatingMap
variable {T : Type*} [AddCommGroup T] [Module ℝ T]

/-- A form annihilates a vector in every slot. -/
def Horizontal {ι : Type*} (a : T [⋀^ι]→ₗ[ℝ] ℂ) (V : T) : Prop :=
  ∀ (v : ι → T) (i : ι), v i = V → a v = 0

/-- A horizontal top-degree form vanishes when the contracting vector is nonzero. -/
theorem horizontal_top_eq_zero [FiniteDimensional ℝ T]
    {ι : Type*} [Fintype ι] {a : T [⋀^ι]→ₗ[ℝ] ℂ} {V : T}
    (hdim : Fintype.card ι = Module.finrank ℝ T) (hV : V ≠ 0)
    (ha : Horizontal a V) : a = 0 := by
  classical
  ext v
  by_cases hv : LinearIndependent ℝ v
  · let b := basisOfLinearIndependentOfCardEqFinrank' v hv hdim
    have hb (i : ι) : b i = v i :=
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' v hv hdim) i
    obtain ⟨i, hi⟩ : ∃ i, b.repr V i ≠ 0 := by
      by_contra hn
      push Not at hn
      apply hV
      apply b.repr.injective
      ext i
      simpa using hn i
    have hz := ha (Function.update v i V) i (Function.update_self ..)
    have he : V = ∑ j, b.repr V j • v j := by
      simpa only [← hb] using (b.sum_repr V).symm
    rw [he, a.map_update_sum] at hz
    have hs : (∑ j, a (Function.update v i (b.repr V j • v j))) =
        (b.repr V i) • a v := by
      rw [Finset.sum_eq_single i]
      · rw [a.map_update_smul, Function.update_eq_self]
      · intro j hj hji
        rw [a.map_update_smul, a.map_update_self _ hji.symm, smul_zero]
      · simp
    rw [hs] at hz
    exact (smul_eq_zero.mp hz).resolve_left hi
  · exact a.map_linearDependent v hv

/-- The exterior product uses the shuffle convention, with scalar
multiplication after the tensor-valued alternating product. -/
noncomputable def wedge {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (a : T [⋀^ι]→ₗ[ℝ] ℂ) (b : T [⋀^κ]→ₗ[ℝ] ℂ) : T [⋀^ι ⊕ κ]→ₗ[ℝ] ℂ :=
  (LinearMap.mul' ℝ ℂ).compAlternatingMap (a.domCoprod b)

/-- Exterior products of horizontal forms are horizontal. -/
theorem Horizontal.wedge {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {a : T [⋀^ι]→ₗ[ℝ] ℂ} {b : T [⋀^κ]→ₗ[ℝ] ℂ} {V : T}
    (ha : Horizontal a V) (hb : Horizontal b V) : Horizontal (wedge a b) V := by
  intro v i hi
  suffices h : a.domCoprod b v = 0 by
    change (LinearMap.mul' ℝ ℂ) (a.domCoprod b v) = 0
    rw [h, _root_.map_zero]
  change (∑ σ : Equiv.Perm.ModSumCongr ι κ, AlternatingMap.domCoprod.summand a b σ) v = 0
  rw [sum_apply]
  apply Finset.sum_eq_zero
  intro σ hσ
  induction σ using Quotient.inductionOn' with
  | h σ =>
    rw [AlternatingMap.domCoprod.summand_mk'']
    simp only [_root_.smul_apply, MultilinearMap.domDomCongr_apply,
      MultilinearMap.domCoprod_apply, AlternatingMap.coe_multilinearMap]
    have hpre : v (σ (σ.symm i)) = V := by simpa using hi
    cases he : σ.symm i with
    | inl j =>
      have hz := ha (fun j => v (σ (Sum.inl j))) j (by simpa [he] using hpre)
      simp [hz]
    | inr j =>
      have hz := hb (fun j => v (σ (Sum.inr j))) j (by simpa [he] using hpre)
      simp [hz]

/-- Slot types retain the order of each two-form factor. -/
def WedgePowerSlots : ℕ → Type
  | 0 => Fin 0
  | n + 1 => Fin 2 ⊕ WedgePowerSlots n

instance wedgePowerSlotsFintype (n : ℕ) : Fintype (WedgePowerSlots n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype (Fin 0))
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Fin 2 ⊕ WedgePowerSlots n))

noncomputable instance wedgePowerSlotsDecidableEq (n : ℕ) : DecidableEq (WedgePowerSlots n) :=
  Classical.decEq _

lemma card_wedgePowerSlots (n : ℕ) : Fintype.card (WedgePowerSlots n) = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Fin 2 ⊕ WedgePowerSlots n) = _
    rw [Fintype.card_sum, Fintype.card_fin, ih]
    omega

/-- Iterated shuffle exterior power of an actual alternating two-form. -/
noncomputable def wedgePower (a : T [⋀^Fin 2]→ₗ[ℝ] ℂ) :
    (n : ℕ) → T [⋀^WedgePowerSlots n]→ₗ[ℝ] ℂ
  | 0 => AlternatingMap.constOfIsEmpty ℝ T (Fin 0) 1
  | n + 1 => wedge a (wedgePower a n)

lemma Horizontal.wedgePower {a : T [⋀^Fin 2]→ₗ[ℝ] ℂ} {V : T}
    (ha : Horizontal a V) (n : ℕ) : Horizontal (wedgePower a n) V := by
  induction n with
  | zero => intro v i; exact Fin.elim0 i
  | succ n ih => exact ha.wedge ih

/-- The form beta wedge (d alpha_t)^(n-1) vanishes in top degree.
Here k = n-1 and T is the sphere tangent space, of dimension 2k+1. -/
theorem beta_wedge_power_eq_zero [FiniteDimensional ℝ T]
    (k : ℕ) {b : T [⋀^Fin 1]→ₗ[ℝ] ℂ} {a : T [⋀^Fin 2]→ₗ[ℝ] ℂ} {V : T}
    (hdim : Module.finrank ℝ T = 2 * k + 1) (hV : V ≠ 0)
    (hb : Horizontal b V) (ha : Horizontal a V) : wedge b (wedgePower a k) = 0 := by
  apply horizontal_top_eq_zero (V := V) _ hV (hb.wedge (ha.wedgePower k))
  rw [Fintype.card_sum, Fintype.card_fin, card_wedgePowerSlots, hdim]
  omega

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.WedgeAlgebra -/
section
namespace OAI

open scoped TensorProduct

namespace Mahler
variable {T : Type*} [AddCommGroup T] [Module ℝ T]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma wedge_smul_left (c : ℂ) (a : T [⋀^ι]→ₗ[ℝ] ℂ) (b : T [⋀^κ]→ₗ[ℝ] ℂ) :
    wedge (c • a) b = c • wedge a b := by
  ext v
  change (LinearMap.mul' ℝ ℂ) ((c • a).domCoprod b v) =
    c * (LinearMap.mul' ℝ ℂ) (a.domCoprod b v)
  simp only [AlternatingMap.domCoprod_apply, sum_apply, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  induction σ using Quotient.inductionOn' with
  | h σ =>
    simp only [AlternatingMap.domCoprod.summand_mk'', smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
      AlternatingMap.coe_multilinearMap, AlternatingMap.smul_apply,
      smul_eq_mul]
    simp only [Units.smul_def, TensorProduct.smul_tmul']
    simp only [LinearMap.mul'_apply]
    ring

lemma wedge_smul_right (c : ℂ) (a : T [⋀^ι]→ₗ[ℝ] ℂ) (b : T [⋀^κ]→ₗ[ℝ] ℂ) :
    wedge a (c • b) = c • wedge a b := by
  ext v
  change (LinearMap.mul' ℝ ℂ) (a.domCoprod (c • b) v) =
    c * (LinearMap.mul' ℝ ℂ) (a.domCoprod b v)
  simp only [AlternatingMap.domCoprod_apply, sum_apply, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  induction σ using Quotient.inductionOn' with
  | h σ =>
    simp only [AlternatingMap.domCoprod.summand_mk'', smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
      AlternatingMap.coe_multilinearMap, AlternatingMap.smul_apply,
      smul_eq_mul]
    simp only [Units.smul_def, TensorProduct.smul_tmul']
    simp only [LinearMap.mul'_apply]
    ring

lemma wedgePower_smul (c : ℂ) (a : T [⋀^Fin 2]→ₗ[ℝ] ℂ) (k : ℕ) :
    wedgePower (c • a) k = c ^ k • wedgePower a k := by
  induction k with
  | zero =>
    ext v
    change (1 : ℂ) = c ^ 0 * 1
    simp
  | succ k ih =>
    change wedge (c • a) (wedgePower (c • a) k) = c ^ (k + 1) • wedge a (wedgePower a k)
    simp only [ih, wedge_smul_left, wedge_smul_right, smul_smul]
    rw [pow_succ]

lemma wedge_compLinearMap {S : Type*} [AddCommGroup S] [Module ℝ S]
    (L : S →ₗ[ℝ] T) (a : T [⋀^ι]→ₗ[ℝ] ℂ) (b : T [⋀^κ]→ₗ[ℝ] ℂ) :
    (wedge a b).compLinearMap L = wedge (a.compLinearMap L) (b.compLinearMap L) := by
  ext v
  change (LinearMap.mul' ℝ ℂ) (a.domCoprod b (fun i => L (v i))) =
    (LinearMap.mul' ℝ ℂ) ((a.compLinearMap L).domCoprod (b.compLinearMap L) v)
  simp only [AlternatingMap.domCoprod_apply, sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  induction σ using Quotient.inductionOn' with
  | h σ =>
    simp only [AlternatingMap.domCoprod.summand_mk'', smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
      AlternatingMap.coe_multilinearMap, AlternatingMap.compLinearMap_apply]

lemma wedgePower_compLinearMap {S : Type*} [AddCommGroup S] [Module ℝ S]
    (L : S →ₗ[ℝ] T) (a : T [⋀^Fin 2]→ₗ[ℝ] ℂ) (k : ℕ) :
    (wedgePower a k).compLinearMap L = wedgePower (a.compLinearMap L) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (wedge a (wedgePower a k)).compLinearMap L = _
    rw [wedge_compLinearMap, ih]
    rfl

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.CovectorVolume -/
section
namespace OAI

open scoped TensorProduct BigOperators

namespace Mahler
variable {T : Type*} [AddCommGroup T] [Module ℝ T]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The alternating product of a family of real-linear complex covectors. -/
noncomputable def covectorVolume (l : ι → T →ₗ[ℝ] ℂ) : T [⋀^ι]→ₗ[ℝ] ℂ :=
  ((MultilinearMap.mkPiAlgebra ℝ ι ℂ).compLinearMap l).alternatization

lemma covectorVolume_apply (l : ι → T →ₗ[ℝ] ℂ) (v : ι → T) :
    covectorVolume l v = Matrix.det (Matrix.of (fun row column => l column (v row))) := by
  simp only [covectorVolume, MultilinearMap.alternatization_def, Matrix.det_apply,
    Matrix.of_apply, _root_.sum_apply, _root_.smul_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]

/-- Exterior multiplication of simple forms concatenates their covectors,
with the exact shuffle normalization and slot order. -/
theorem wedge_covectorVolume (l : ι → T →ₗ[ℝ] ℂ) (r : κ → T →ₗ[ℝ] ℂ) :
    wedge (covectorVolume l) (covectorVolume r) = covectorVolume (Sum.elim l r) := by
  unfold covectorVolume wedge
  rw [← MultilinearMap.domCoprod_alternization,
    ← LinearMap.compMultilinearMap_alternatization]
  congr 1
  ext v
  simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.domCoprod_apply,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    LinearMap.mul'_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]

lemma wedge_sum_left {J : Type*} (s : Finset J) (a : J → T [⋀^ι]→ₗ[ℝ] ℂ)
    (b : T [⋀^κ]→ₗ[ℝ] ℂ) : wedge (∑ j ∈ s, a j) b = ∑ j ∈ s, wedge (a j) b := by
  simp only [wedge, ← AlternatingMap.domCoprod'_apply,
    ← LinearMap.compAlternatingMapₗ_apply ℝ, TensorProduct.sum_tmul, map_sum]

lemma wedge_sum_right {J : Type*} (s : Finset J) (a : T [⋀^ι]→ₗ[ℝ] ℂ)
    (b : J → T [⋀^κ]→ₗ[ℝ] ℂ) : wedge a (∑ j ∈ s, b j) = ∑ j ∈ s, wedge a (b j) := by
  simp only [wedge, ← AlternatingMap.domCoprod'_apply,
    ← LinearMap.compAlternatingMapₗ_apply ℝ, TensorProduct.tmul_sum, map_sum]

/-- A change of covectors multiplies the associated volume by its determinant. -/
theorem covectorVolume_linearCombination (C : Matrix ι ι ℂ) (l : ι → T →ₗ[ℝ] ℂ) :
    covectorVolume (fun j => ∑ k, C j k • l k) = C.det • covectorVolume l := by
  ext v
  rw [covectorVolume_apply]
  change Matrix.det (fun i j => (∑ k, C j k • l k) (v i)) = C.det * covectorVolume l v
  rw [covectorVolume_apply]
  let M : Matrix ι ι ℂ := fun i j => l j (v i)
  have hm : ((fun i j => (∑ k, C j k • l k) (v i)) : Matrix ι ι ℂ) =
      M * C.transpose := by
    ext i j
    change (∑ k, C j k • l k) (v i) = ∑ index, l index (v i) * C j index
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [hm, Matrix.det_mul, Matrix.det_transpose, mul_comm]
  rfl

lemma covectorVolume_reindex_apply (l : ι → T →ₗ[ℝ] ℂ) (e : κ ≃ ι) (v : κ → T) :
    covectorVolume (l ∘ e) v = covectorVolume l (v ∘ e.symm) := by
  rw [covectorVolume_apply, covectorVolume_apply]
  convert (Matrix.det_submatrix_equiv_self e (fun i j => l j (v (e.symm i)))) using 1 <;>
    first | rfl | (congr 1; ext i j; change _ = l (e j) (v (e.symm (e i))); simp)

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.WedgeDecomposition -/
section
namespace OAI

open scoped BigOperators

namespace Mahler
variable {T J ι : Type*} [AddCommGroup T] [Module ℝ T]
  [Fintype J] [Fintype ι] [DecidableEq ι]

noncomputable def complexCoord (b : Module.Basis J ℝ T) (j : J) : T →ₗ[ℝ] ℂ :=
  Complex.ofRealLI.toLinearMap.comp (b.coord j)

omit [Fintype J] in
@[simp] lemma complexCoord_apply [Fintype J] (b : Module.Basis J ℝ T) (j : J) (x : T) :
    complexCoord b j x = (b.repr x j : ℂ) := rfl

lemma multilinear_basis_expansion (b : Module.Basis J ℝ T)
    (a : MultilinearMap (RingHom.id ℝ) (fun _ : ι => T) ℂ) :
    a = ∑ q : ι → J, a (b ∘ q) •
      ((MultilinearMap.mkPiAlgebra ℝ ι ℂ).compLinearMap (complexCoord b ∘ q)) := by
  classical
  ext v
  calc
    a v = a (fun i => ∑ j, b.repr (v i) j • b j) := by
      congr 1
      funext i
      exact (b.sum_repr (v i)).symm
    _ = ∑ q : ι → J, (∏ i, b.repr (v i) (q i)) • a (b ∘ q) := by
      rw [a.map_sum]
      simp only [MultilinearMap.map_smul_univ, RingHom.id_apply, Function.comp_def]
    _ = _ := by
      simp only [sum_apply, smul_apply, MultilinearMap.compLinearMap_apply,
        MultilinearMap.mkPiAlgebra_apply, Function.comp_apply, complexCoord_apply]
      apply Finset.sum_congr rfl
      intro q hq
      simp only [Complex.real_smul, Complex.ofReal_prod]
      ring
/-- Every finite-dimensional form is an explicit finite sum of simple forms.
The factorial is retained, matching the unnormalized alternatization. -/
theorem alternating_basis_expansion (b : Module.Basis J ℝ T)
    (a : T [⋀^ι]→ₗ[ℝ] ℂ) :
    (Fintype.card ι).factorial • a =
      ∑ q : ι → J, a (b ∘ q) • covectorVolume (complexCoord b ∘ q) := by
  have hs (c : ℂ) (f : MultilinearMap (RingHom.id ℝ) (fun _ : ι => T) ℂ) :
      MultilinearMap.alternatization (c • f) = c • MultilinearMap.alternatization f := by
    ext v
    simp only [MultilinearMap.alternatization_apply, smul_apply,
      MultilinearMap.domDomCongr_apply, AlternatingMap.smul_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro σ hσ
    exact smul_comm _ _ _
  have h := congrArg MultilinearMap.alternatization
    (multilinear_basis_expansion b a.toMultilinearMap)
  simpa only [AlternatingMap.coe_alternatization, map_sum,
    hs, covectorVolume, AlternatingMap.coe_multilinearMap] using h

theorem alternating_basis_expansion_normalized (b : Module.Basis J ℝ T)
    (a : T [⋀^ι]→ₗ[ℝ] ℂ) :
    a = ∑ q : ι → J, (a (b ∘ q) / (Fintype.card ι).factorial) •
      covectorVolume (complexCoord b ∘ q) := by
  have hf : ((Fintype.card ι).factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (Fintype.card ι)
  have h := congrArg (fun A : T [⋀^ι]→ₗ[ℝ] ℂ =>
    (((Fintype.card ι).factorial : ℂ)⁻¹) • A) (alternating_basis_expansion b a)
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hf, one_smul] at h
  simpa only [Finset.smul_sum, smul_smul, div_eq_mul_inv, mul_comm] using h

/-- Induction on simple forms, justified by a finite basis expansion. -/
theorem alternating_induction (b : Module.Basis J ℝ T)
    (P : (T [⋀^ι]→ₗ[ℝ] ℂ) → Prop)
    (hz : P 0) (ha : ∀ A B, P A → P B → P (A+B))
    (hs : ∀ (c : ℂ) A, P A → P (c • A))
    (hv : ∀ l : ι → T →ₗ[ℝ] ℂ, P (covectorVolume l))
    (a : T [⋀^ι]→ₗ[ℝ] ℂ) : P a := by
  classical
  rw [alternating_basis_expansion_normalized b a]
  apply Finset.sum_induction
  · exact ha
  · exact hz
  · intro q hq
    exact hs _ _ (hv _)

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.WedgeAssociativity -/
section
namespace OAI

open scoped BigOperators

namespace Mahler
variable {T J ι κ ν : Type*} [AddCommGroup T] [Module ℝ T] [Fintype J]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν]

lemma domDomCongr_sum {A B Q : Type*} [Fintype Q] (e : A ≃ B)
    (f : Q → T [⋀^A]→ₗ[ℝ] ℂ) :
    (∑ q, f q).domDomCongr e = ∑ q, (f q).domDomCongr e := by
  exact map_sum (AlternatingMap.domDomCongrₗ ℂ e) f Finset.univ

lemma covectorVolume_domDomCongr (l : ι → T →ₗ[ℝ] ℂ) (e : ι ≃ κ) :
    (covectorVolume l).domDomCongr e = covectorVolume (l ∘ e.symm) := by
  ext v
  simpa only [AlternatingMap.domDomCongr_apply, Equiv.symm_symm] using
    (covectorVolume_reindex_apply l e.symm v).symm

/-- Associativity of the actual shuffle product, with the ordered slot
reassociation made explicit. -/
theorem wedge_assoc (basis : Module.Basis J ℝ T)
    (a : T [⋀^ι]→ₗ[ℝ] ℂ) (b : T [⋀^κ]→ₗ[ℝ] ℂ) (c : T [⋀^ν]→ₗ[ℝ] ℂ) :
    (wedge (wedge a b) c).domDomCongr (Equiv.sumAssoc ι κ ν) = wedge a (wedge b c) := by
  rw [alternating_basis_expansion_normalized basis a,
    alternating_basis_expansion_normalized basis b,
    alternating_basis_expansion_normalized basis c]
  simp only [wedge_sum_left, wedge_sum_right, wedge_smul_left, wedge_smul_right,
    domDomCongr_sum, AlternatingMap.domDomCongr_smul, wedge_covectorVolume, Finset.smul_sum, smul_smul, mul_assoc]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  congr 1
  rw [covectorVolume_domDomCongr]
  congr 1
  funext i
  rcases i with i | i | i <;> rfl

/-- Swapping blocks means reindexing by the actual block swap; signs arise
when both sides are subsequently put into the same Fin order. -/
theorem wedge_swap (basis : Module.Basis J ℝ T)
    (a : T [⋀^ι]→ₗ[ℝ] ℂ) (b : T [⋀^κ]→ₗ[ℝ] ℂ) :
    (wedge a b).domDomCongr (Equiv.sumComm ι κ) = wedge b a := by
  rw [alternating_basis_expansion_normalized basis a,
    alternating_basis_expansion_normalized basis b]
  simp only [wedge_sum_left, wedge_sum_right, wedge_smul_left, wedge_smul_right,
    domDomCongr_sum, AlternatingMap.domDomCongr_smul, wedge_covectorVolume, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro q hq
  rw [mul_comm]
  congr 1
  rw [covectorVolume_domDomCongr]
  congr 1
  funext i
  cases i <;> rfl

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.WedgeOne -/
section
namespace OAI

open scoped BigOperators

namespace Mahler
variable {T J : Type*} [AddCommGroup T] [Module ℝ T] [Fintype J]

def prependFinEquiv (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n+1) :=
  { toFun := Sum.elim (fun _ => 0) Fin.succ
    invFun := Fin.cases (Sum.inl 0) Sum.inr
    left_inv := by
      intro s
      cases s with
      | inl i => exact congrArg Sum.inl (Subsingleton.elim _ _)
      | inr i => rfl
    right_inv := by
      intro i
      refine Fin.cases rfl (fun j => rfl) i }

lemma covectorVolume_cons_apply {n : ℕ} (a : T →ₗ[ℝ] ℂ)
    (l : Fin n → T →ₗ[ℝ] ℂ) (v : Fin (n+1) → T) :
    covectorVolume (Fin.cons a l) v =
      ∑ i : Fin (n+1), (-1 : ℂ)^i.val * a (v i) * covectorVolume l (i.removeNth v) := by
  rw [covectorVolume_apply]
  rw [Matrix.det_succ_column_zero]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [covectorVolume_apply]
  congr 2

lemma covectorVolume_prepend {n : ℕ} (a : T →ₗ[ℝ] ℂ)
    (l : Fin n → T →ₗ[ℝ] ℂ) :
    (covectorVolume (Sum.elim (fun _ : Fin 1 => a) l)).domDomCongr (prependFinEquiv n) =
      covectorVolume (Fin.cons a l) := by
  rw [covectorVolume_domDomCongr]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [prependFinEquiv]
  · simp [prependFinEquiv]

lemma alternating_sum_eval {Q ι : Type*} (s : Finset Q)
    (f : Q → T [⋀^ι]→ₗ[ℝ] ℂ) (v : ι → T) :
    (∑ q ∈ s, f q) v = ∑ q ∈ s, f q v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AlternatingMap.zero_apply]
  | @insert q s hq ih =>
    simp only [Finset.sum_insert hq, AlternatingMap.add_apply, ih]

/-- One-form wedge evaluation in standard Fin order, with the unnormalized
exterior-derivative signs. -/
theorem wedge_one_eval (basis : Module.Basis J ℝ T) {n : ℕ}
    (a : T →ₗ[ℝ] ℂ) (B : T [⋀^Fin n]→ₗ[ℝ] ℂ) (v : Fin (n+1) → T) :
    (wedge (covectorVolume (fun _ : Fin 1 => a)) B).domDomCongr (prependFinEquiv n) v =
      ∑ i : Fin (n+1), (-1 : ℂ)^i.val * a (v i) * B (i.removeNth v) := by
  rw [alternating_basis_expansion_normalized basis B]
  simp only [wedge_sum_right, wedge_smul_right, domDomCongr_sum,
    AlternatingMap.domDomCongr_smul, wedge_covectorVolume, covectorVolume_prepend]
  simp only [alternating_sum_eval, AlternatingMap.smul_apply,
    covectorVolume_cons_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro q hq
  ring

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.Hessian -/
section
namespace OAI

open Complex
open scoped BigOperators Topology


namespace Mahler
variable {E : Type*} [normedAddCommGroupE : NormedAddCommGroup E] [normedSpaceComplexE : NormedSpace ℂ E]
  [normedSpaceRealE : NormedSpace ℝ E] [isScalarTowerRealComplexE : IsScalarTower ℝ ℂ E]

/-- Wirtinger derivative, defined from the real Frechet derivative. -/
noncomputable def dz (u : E → ℂ) (x v : E) : ℂ :=
  (fderiv ℝ u x v - I * fderiv ℝ u x (I • v)) / 2
/-- Conjugate Wirtinger derivative with the same normalization. -/
noncomputable def dbar (u : E → ℂ) (x v : E) : ℂ :=
  (fderiv ℝ u x v + I * fderiv ℝ u x (I • v)) / 2

lemma dz_holomorphic {f : E → ℂ} {x v : E} (hf : DifferentiableAt ℂ f x) :
    dz f x v = fderiv ℂ f x v := by
  rw [dz, (hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  change (fderiv ℂ f x v - I * fderiv ℂ f x (I • v)) / 2 = _
  rw [map_smul]
  simp only [smul_eq_mul]
  have hi := I_mul_I
  calc
    _ = (fderiv ℂ f x v - (I * I) * fderiv ℂ f x v) / 2 := by ring
    _ = _ := by rw [hi]; ring

lemma dbar_holomorphic {f : E → ℂ} {x v : E} (hf : DifferentiableAt ℂ f x) :
    dbar f x v = 0 := by
  rw [dbar, (hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  change (fderiv ℂ f x v + I * fderiv ℂ f x (I • v)) / 2 = _
  rw [map_smul]
  simp only [smul_eq_mul]
  calc
    _ = (fderiv ℂ f x v + (I * I) * fderiv ℂ f x v) / 2 := by ring
    _ = _ := by rw [I_mul_I]; ring

omit isScalarTowerRealComplexE in
lemma dz_conj [IsScalarTower ℝ ℂ E] {f : E → ℂ} {x v : E} (hf : DifferentiableAt ℝ f x) :
    dz (fun y => (starRingEnd ℂ) (f y)) x v = (starRingEnd ℂ) (dbar f x v) := by
  have h : HasFDerivAt (fun y => (starRingEnd ℂ) (f y))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f x)) x :=
    Complex.conjCLE.hasFDerivAt.comp x hf.hasFDerivAt
  rw [dz, h.fderiv]
  simp [dbar, map_add, map_mul, conj_I, map_ofNat, sub_eq_add_neg]

omit isScalarTowerRealComplexE in
lemma dbar_conj [IsScalarTower ℝ ℂ E] {f : E → ℂ} {x v : E} (hf : DifferentiableAt ℝ f x) :
    dbar (fun y => (starRingEnd ℂ) (f y)) x v = (starRingEnd ℂ) (dz f x v) := by
  have h : HasFDerivAt (fun y => (starRingEnd ℂ) (f y))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f x)) x :=
    Complex.conjCLE.hasFDerivAt.comp x hf.hasFDerivAt
  rw [dbar, h.fderiv]
  simp [dz, map_sub, map_mul, conj_I, map_ofNat]

omit isScalarTowerRealComplexE in
lemma dz_mul [IsScalarTower ℝ ℂ E] {f g : E → ℂ} {x v : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dz (fun y => f y * g y) x v = dz f x v * g x + f x * dz g x v := by
  have h := hf.hasFDerivAt.mul hg.hasFDerivAt
  simp only [Pi.mul_def] at h
  rw [dz, h.fderiv]
  simp [dz]
  ; ring

omit isScalarTowerRealComplexE in
lemma dbar_mul [IsScalarTower ℝ ℂ E] {f g : E → ℂ} {x v : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dbar (fun y => f y * g y) x v = dbar f x v * g x + f x * dbar g x v := by
  have h := hf.hasFDerivAt.mul hg.hasFDerivAt
  simp only [Pi.mul_def] at h
  rw [dbar, h.fderiv]
  simp [dbar]
  ; ring

omit isScalarTowerRealComplexE in
lemma dz_sum [IsScalarTower ℝ ℂ E] {ι : Type*} [Fintype ι] {f : ι → E → ℂ} {x v : E}
    (hf : ∀ j, DifferentiableAt ℝ (f j) x) :
    dz (fun y => ∑ j, f j y) x v = ∑ j, dz (f j) x v := by
  have h : HasFDerivAt (fun y => ∑ j, f j y) (∑ j, fderiv ℝ (f j) x) x :=
    HasFDerivAt.fun_sum (fun j _ => (hf j).hasFDerivAt)
  rw [dz, h.fderiv]
  simp only [dz, sum_apply, Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]

omit isScalarTowerRealComplexE in
lemma dbar_sum [IsScalarTower ℝ ℂ E] {ι : Type*} [Fintype ι] {f : ι → E → ℂ} {x v : E}
    (hf : ∀ j, DifferentiableAt ℝ (f j) x) :
    dbar (fun y => ∑ j, f j y) x v = ∑ j, dbar (f j) x v := by
  have h : HasFDerivAt (fun y => ∑ j, f j y) (∑ j, fderiv ℝ (f j) x) x :=
    HasFDerivAt.fun_sum (fun j _ => (hf j).hasFDerivAt)
  rw [dbar, h.fderiv]
  simp only [dbar, sum_apply, Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_add_distrib]

omit isScalarTowerRealComplexE in
lemma dz_clog [IsScalarTower ℝ ℂ E] {u : E → ℂ} {x v : E} (hu : DifferentiableAt ℝ u x)
    (hp : u x ∈ slitPlane) :
    dz (fun y => Complex.log (u y)) x v = dz u x v / u x := by
  have h := ((Complex.hasDerivAt_log hp).hasFDerivAt.restrictScalars ℝ).comp x hu.hasFDerivAt
  change HasFDerivAt (fun y => Complex.log (u y)) _ x at h
  rw [dz, h.fderiv]
  simp [dz, ContinuousLinearMap.comp_apply, div_eq_mul_inv]
  ; ring

omit isScalarTowerRealComplexE in
lemma dbar_div [IsScalarTower ℝ ℂ E] {f g : E → ℂ} {x v : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hn : g x ≠ 0) :
    dbar (fun y => f y / g y) x v =
      (dbar f x v * g x - f x * dbar g x v) / g x ^ 2 := by
  have hi := ((hasDerivAt_inv hn).hasFDerivAt.restrictScalars ℝ).comp x hg.hasFDerivAt
  change HasFDerivAt (fun y => (g y)⁻¹) _ x at hi
  have h := hf.hasFDerivAt.mul hi
  simp only [Pi.mul_def] at h
  simp only [div_eq_mul_inv]
  rw [dbar, h.fderiv]
  simp [dbar]
  ; field_simp [hn]
  ; ring

variable {ι : Type*} [Fintype ι]
/-- The squared Euclidean norm of a finite holomorphic map. -/
noncomputable def tau (f : ι → E → ℂ) (x : E) : ℝ := ∑ j, normSq (f j x)
noncomputable def energy (f : ι → E → ℂ) (x : E) : ℂ := ∑ j, (starRingEnd ℂ) (f j x) * f j x
noncomputable def logTau (f : ι → E → ℂ) (x : E) : ℂ := (Real.log (tau f x) : ℂ)

omit normedAddCommGroupE normedSpaceComplexE normedSpaceRealE isScalarTowerRealComplexE in
lemma tau_nonneg [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (f : ι → E → ℂ) (x : E) : 0 ≤ tau f x :=
  Finset.sum_nonneg (fun j _ => normSq_nonneg (f j x))
omit normedAddCommGroupE normedSpaceComplexE normedSpaceRealE isScalarTowerRealComplexE in
lemma energy_eq_tau [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (f : ι → E → ℂ) (x : E) : energy f x = (tau f x : ℂ) := by
  simp [energy, tau, Complex.normSq_eq_conj_mul_self]
lemma logTau_eq (f : ι → E → ℂ) : logTau f = fun x => Complex.log (energy f x) := by
  funext x
  rw [logTau, energy_eq_tau, Complex.ofReal_log (tau_nonneg f x)]

omit normedSpaceComplexE isScalarTowerRealComplexE in
lemma diff_conj [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {f : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => (starRingEnd ℂ) (f y)) x :=
  Complex.conjCLE.differentiableAt.comp x hf

lemma differentiable_energy {f : ι → E → ℂ} {x : E}
    (hf : ∀ j, DifferentiableAt ℂ (f j) x) : DifferentiableAt ℝ (energy f) x := by
  exact DifferentiableAt.fun_sum (fun j _ =>
    (diff_conj ((hf j).restrictScalars ℝ)).mul ((hf j).restrictScalars ℝ))

lemma dz_energy {f : ι → E → ℂ} {x v : E}
    (hf : ∀ j, DifferentiableAt ℂ (f j) x) :
    dz (energy f) x v = ∑ j, (starRingEnd ℂ) (f j x) * fderiv ℂ (f j) x v := by
  change dz (fun y => ∑ j, (starRingEnd ℂ) (f j y) * f j y) x v = _
  rw [dz_sum (f := fun j y => (starRingEnd ℂ) (f j y) * f j y) (fun j => (diff_conj ((hf j).restrictScalars ℝ)).mul
    ((hf j).restrictScalars ℝ))]
  apply Finset.sum_congr rfl
  intro j _
  rw [dz_mul (diff_conj ((hf j).restrictScalars ℝ)) ((hf j).restrictScalars ℝ),
    dz_conj ((hf j).restrictScalars ℝ), dbar_holomorphic (hf j), dz_holomorphic (hf j)]
  simp

lemma dbar_energy {f : ι → E → ℂ} {x v : E}
    (hf : ∀ j, DifferentiableAt ℂ (f j) x) :
    dbar (energy f) x v = ∑ j, (starRingEnd ℂ) (fderiv ℂ (f j) x v) * f j x := by
  change dbar (fun y => ∑ j, (starRingEnd ℂ) (f j y) * f j y) x v = _
  rw [dbar_sum (f := fun j y => (starRingEnd ℂ) (f j y) * f j y) (fun j => (diff_conj ((hf j).restrictScalars ℝ)).mul
    ((hf j).restrictScalars ℝ))]
  apply Finset.sum_congr rfl
  intro j _
  rw [dbar_mul (diff_conj ((hf j).restrictScalars ℝ)) ((hf j).restrictScalars ℝ),
    dbar_conj ((hf j).restrictScalars ℝ), dz_holomorphic (hf j), dbar_holomorphic (hf j)]
  simp

lemma dz_logTau {f : ι → E → ℂ} {x v : E}
    (hf : ∀ j, DifferentiableAt ℂ (f j) x) (ht : 0 < tau f x) :
    dz (logTau f) x v = (∑ j, (starRingEnd ℂ) (f j x) * fderiv ℂ (f j) x v) / (tau f x : ℂ) := by
  rw [logTau_eq, dz_clog (differentiable_energy hf) (by
    rw [energy_eq_tau]; exact Complex.ofReal_mem_slitPlane.mpr ht), dz_energy hf,
    energy_eq_tau]

omit isScalarTowerRealComplexE in
lemma dbar_congr_nhds [IsScalarTower ℝ ℂ E] {u q : E → ℂ} {x v : E} (h : u =ᶠ[𝓝 x] q) :
    dbar u x v = dbar q x v := by
  simp only [dbar, h.fderiv_eq]

noncomputable def numerator (f : ι → E → ℂ) (v x : E) : ℂ :=
  ∑ j, (starRingEnd ℂ) (f j x) * fderiv ℂ (f j) x v

omit normedSpaceRealE isScalarTowerRealComplexE in
lemma diff_first [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {f : E → ℂ} {x v : E} (hf : AnalyticAt ℂ f x) :
    DifferentiableAt ℂ (fun y => fderiv ℂ f y v) x := by
  exact hf.fderiv.differentiableAt.clm_apply (differentiableAt_const v)

lemma diff_numerator {f : ι → E → ℂ} {x v : E}
    (hf : ∀ j, AnalyticAt ℂ (f j) x) : DifferentiableAt ℝ (numerator f v) x := by
  exact DifferentiableAt.fun_sum (fun j _ =>
    (diff_conj ((hf j).differentiableAt.restrictScalars ℝ)).mul
    ((diff_first (hf j)).restrictScalars ℝ))

lemma dbar_numerator {f : ι → E → ℂ} {x v w : E}
    (hf : ∀ j, AnalyticAt ℂ (f j) x) :
    dbar (numerator f v) x w = ∑ j, (starRingEnd ℂ) (fderiv ℂ (f j) x w) * fderiv ℂ (f j) x v := by
  change dbar (fun y => ∑ j, (starRingEnd ℂ) (f j y) * fderiv ℂ (f j) y v) x w = _
  rw [dbar_sum (f := fun j y => (starRingEnd ℂ) (f j y) * fderiv ℂ (f j) y v) (fun j => (diff_conj ((hf j).differentiableAt.restrictScalars ℝ)).mul
    ((diff_first (hf j)).restrictScalars ℝ))]
  apply Finset.sum_congr rfl
  intro j _
  rw [dbar_mul (diff_conj ((hf j).differentiableAt.restrictScalars ℝ))
    ((diff_first (hf j)).restrictScalars ℝ),
    dbar_conj ((hf j).differentiableAt.restrictScalars ℝ),
    dz_holomorphic (hf j).differentiableAt, dbar_holomorphic (diff_first (hf j))]
  simp

/-- Actual mixed Wirtinger derivative of the squared norm. -/
theorem mixed_energy {f : ι → E → ℂ} {x v w : E}
    (hf : ∀ j, AnalyticAt ℂ (f j) x) :
    dbar (fun y => dz (energy f) y v) x w =
      ∑ j, (starRingEnd ℂ) (fderiv ℂ (f j) x w) * fderiv ℂ (f j) x v := by
  have hh : ∀ᶠ y in 𝓝 x, ∀ j, AnalyticAt ℂ (f j) y :=
    Filter.eventually_all.mpr (fun j => (hf j).eventually_analyticAt)
  have he : (fun y => dz (energy f) y v) =ᶠ[𝓝 x] numerator f v := by
    filter_upwards [hh] with y hy
    exact dz_energy (fun j => (hy j).differentiableAt)
  rw [dbar_congr_nhds he, dbar_numerator hf]

/-- Actual mixed derivative of the real logarithm, on the positive tau domain. -/
theorem mixed_logTau {f : ι → E → ℂ} {x v w : E}
    (hf : ∀ j, AnalyticAt ℂ (f j) x) (ht : 0 < tau f x) :
    dbar (fun y => dz (logTau f) y v) x w =
      ((tau f x : ℂ) * (∑ j, (starRingEnd ℂ) (fderiv ℂ (f j) x w) * fderiv ℂ (f j) x v)
        - (∑ j, (starRingEnd ℂ) (f j x) * fderiv ℂ (f j) x v) *
          (∑ j, (starRingEnd ℂ) (fderiv ℂ (f j) x w) * f j x)) / (tau f x : ℂ)^2 := by
  have hh : ∀ᶠ y in 𝓝 x, ∀ j, AnalyticAt ℂ (f j) y :=
    Filter.eventually_all.mpr (fun j => (hf j).eventually_analyticAt)
  have hc : ContinuousAt (tau f) x := by
    have h := Complex.continuous_re.continuousAt.comp
      (differentiable_energy (fun j => (hf j).differentiableAt)).continuousAt
    simpa only [Function.comp_def, energy_eq_tau, Complex.ofReal_re] using h
  have hp : ∀ᶠ y in 𝓝 x, 0 < tau f y := hc.eventually (lt_mem_nhds ht)
  have he : (fun y => dz (logTau f) y v) =ᶠ[𝓝 x]
      (fun y => numerator f v y / energy f y) := by
    filter_upwards [hh, hp] with y hy hty
    simpa only [numerator, energy_eq_tau] using dz_logTau
      (v := v) (fun j => (hy j).differentiableAt) hty
  rw [dbar_congr_nhds he, dbar_div (diff_numerator hf)
    (differentiable_energy (fun j => (hf j).differentiableAt)) (by
      rw [energy_eq_tau]; exact_mod_cast ne_of_gt ht),
    dbar_numerator hf, dbar_energy (fun j => (hf j).differentiableAt), energy_eq_tau]
  simp only [numerator]
  ring

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.Positivity -/
section
namespace OAI

open Complex
open scoped BigOperators ComplexOrder
namespace Mahler
variable {ι : Type*} [Fintype ι]

lemma finite_cauchy_schwarz (a b : ι → ℂ) :
    normSq (∑ j, (starRingEnd ℂ) (a j) * b j) ≤
      (∑ j, normSq (a j)) * (∑ j, normSq (b j)) := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 a) (WithLp.toLp 2 b)
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  simpa [PiLp.inner_apply, RCLike.inner_apply, EuclideanSpace.norm_sq_eq,
    mul_pow, Complex.normSq_eq_norm_sq, mul_comm] using hs

noncomputable def pairing (a b : ι → ℂ) : ℂ := ∑ j, (starRingEnd ℂ) (a j) * b j
noncomputable def sizeSq (a : ι → ℂ) : ℝ := ∑ j, normSq (a j)
noncomputable def logKernel (a b c : ι → ℂ) : ℂ :=
  ((sizeSq a : ℂ) * pairing b c - pairing a c * pairing b a) / (sizeSq a : ℂ)^2

lemma pairing_conj (a b : ι → ℂ) : (starRingEnd ℂ) (pairing a b) = pairing b a := by
  simp [pairing, map_sum, map_mul, mul_comm]
lemma pairing_self (a : ι → ℂ) : pairing a a = (sizeSq a : ℂ) := by
  simp [pairing, sizeSq, Complex.normSq_eq_conj_mul_self]
lemma logKernel_conj (a b c : ι → ℂ) : (starRingEnd ℂ) (logKernel a b c) = logKernel a c b := by
  simp only [logKernel, map_div₀, map_sub, map_mul, map_pow, pairing_conj, conj_ofReal]
  ring

lemma logKernel_diagonal (a b : ι → ℂ) :
    logKernel a b b = (((sizeSq a * sizeSq b - normSq (pairing a b)) /
      sizeSq a ^ 2 : ℝ) : ℂ) := by
  rw [logKernel, pairing_self]
  push_cast
  rw [Complex.normSq_eq_conj_mul_self, pairing_conj]
  ring

lemma logKernel_nonneg (a b : ι → ℂ) : 0 ≤ logKernel a b b := by
  rw [logKernel_diagonal, Complex.nonneg_iff]
  simp only [ofReal_re, ofReal_im, and_true]
  exact div_nonneg (sub_nonneg.mpr (finite_cauchy_schwarz a b)) (sq_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

lemma mixed_logTau_kernel {f : ι → E → ℂ} {x v w : E}
    (hf : ∀ j, AnalyticAt ℂ (f j) x) (ht : 0 < tau f x) :
    dbar (fun y => dz (logTau f) y v) x w =
      logKernel (fun j => f j x) (fun j => fderiv ℂ (f j) x w)
        (fun j => fderiv ℂ (f j) x v) := by
  exact mixed_logTau hf ht

/-- Nonnegativity of the actual Levi form, proved using Cauchy-Schwarz. -/
theorem levi_logTau_nonneg {f : ι → E → ℂ} {x v : E}
    (hf : ∀ j, AnalyticAt ℂ (f j) x) (ht : 0 < tau f x) :
    0 ≤ dbar (fun y => dz (logTau f) y v) x v := by
  rw [mixed_logTau_kernel hf ht]
  exact logKernel_nonneg _ _

/-- The actual Levi form of tau is a sum of squared moduli. -/
theorem levi_energy_nonneg {f : ι → E → ℂ} {x v : E}
    (hf : ∀ j, AnalyticAt ℂ (f j) x) :
    0 ≤ dbar (fun y => dz (energy f) y v) x v := by
  rw [mixed_energy hf]
  change 0 ≤ pairing (fun j => fderiv ℂ (f j) x v) _
  rw [pairing_self, Complex.nonneg_iff]
  simp only [ofReal_re, ofReal_im, and_true]
  exact Finset.sum_nonneg (fun j _ => normSq_nonneg _)

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.MatrixHessian -/
section
namespace OAI
open Complex Matrix
open scoped BigOperators ComplexOrder

namespace Mahler
variable {ι κ : Type*} [Fintype ι] [fintypeKappa : Fintype κ]

lemma pairing_sum_right (a : ι → ℂ) (B : κ → ι → ℂ) :
    pairing a (fun j => ∑ k, B k j) = ∑ k, pairing a (B k) := by
  simp only [pairing, Finset.mul_sum]
  rw [Finset.sum_comm]
lemma pairing_sum_left (a : ι → ℂ) (B : κ → ι → ℂ) :
    pairing (fun j => ∑ k, B k j) a = ∑ k, pairing (B k) a := by
  simp only [pairing, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
lemma pairing_mul_right (a b : ι → ℂ) (r : ℂ) :
    pairing a (fun j => r * b j) = r * pairing a b := by
  simp [pairing, Finset.mul_sum, mul_left_comm]
lemma pairing_mul_left (a b : ι → ℂ) (r : ℂ) :
    pairing (fun j => r * b j) a = (starRingEnd ℂ) r * pairing b a := by
  simp [pairing, map_mul, Finset.mul_sum, mul_assoc]

lemma logKernel_sum_right (a b : ι → ℂ) (B : κ → ι → ℂ) :
    logKernel a b (fun j => ∑ k, B k j) = ∑ k, logKernel a b (B k) := by
  simp only [logKernel, pairing_sum_right, Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
lemma logKernel_sum_left (a b : ι → ℂ) (B : κ → ι → ℂ) :
    logKernel a (fun j => ∑ k, B k j) b = ∑ k, logKernel a (B k) b := by
  simp only [logKernel, pairing_sum_left, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
lemma logKernel_mul_right (a b c : ι → ℂ) (r : ℂ) :
    logKernel a b (fun j => r * c j) = r * logKernel a b c := by
  simp only [logKernel, pairing_mul_right]
  ring
lemma logKernel_mul_left (a b c : ι → ℂ) (r : ℂ) :
    logKernel a (fun j => r * b j) c = (starRingEnd ℂ) r * logKernel a b c := by
  simp only [logKernel, pairing_mul_left]
  ring

noncomputable def kernelMatrix (a : ι → ℂ) (B : κ → ι → ℂ) : Matrix κ κ ℂ :=
  fun i j => logKernel a (B i) (B j)

omit fintypeKappa in
lemma kernelMatrix_hermitian [Fintype κ] (a : ι → ℂ) (B : κ → ι → ℂ) :
    (kernelMatrix a B).IsHermitian := by
  ext i j
  exact logKernel_conj a (B j) (B i)

lemma kernelMatrix_quadratic (a : ι → ℂ) (B : κ → ι → ℂ) (c : κ → ℂ) :
    star c ⬝ᵥ (kernelMatrix a B *ᵥ c) =
      logKernel a (fun k => ∑ i, c i * B i k) (fun k => ∑ i, c i * B i k) := by
  rw [logKernel_sum_left]
  simp_rw [logKernel_mul_left, logKernel_sum_right, logKernel_mul_right]
  simp [dotProduct, mulVec, kernelMatrix, mul_comm]

lemma kernelMatrix_posSemidef (a : ι → ℂ) (B : κ → ι → ℂ) :
    (kernelMatrix a B).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (kernelMatrix_hermitian a B)
  intro c
  rw [kernelMatrix_quadratic]
  exact logKernel_nonneg _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
/-- Mixed Hessian in a finite family of directions; the row is the conjugate index. -/
noncomputable def complexHessian (u : E → ℂ) (x : E) (e : κ → E) : Matrix κ κ ℂ :=
  fun i j => dbar (fun y => dz u y (e j)) x (e i)

omit fintypeKappa in
lemma complexHessian_logTau_eq [Fintype κ] {f : ι → E → ℂ} {x : E} (e : κ → E)
    (hf : ∀ j, AnalyticAt ℂ (f j) x) (ht : 0 < tau f x) :
    complexHessian (logTau f) x e =
      kernelMatrix (fun j => f j x) (fun i j => fderiv ℂ (f j) x (e i)) := by
  ext i j
  exact mixed_logTau_kernel hf ht

/-- PSD of the actual complex Hessian, with no assumed Hessian formula. -/
theorem complexHessian_logTau_posSemidef {f : ι → E → ℂ} {x : E} (e : κ → E)
    (hf : ∀ j, AnalyticAt ℂ (f j) x) (ht : 0 < tau f x) :
    (complexHessian (logTau f) x e).PosSemidef := by
  rw [complexHessian_logTau_eq e hf ht]
  exact kernelMatrix_posSemidef _ _

/-- The determinant is real and nonnegative, in the complex real-axis order. -/
theorem complexHessian_logTau_det_nonneg [DecidableEq κ]
    {f : ι → E → ℂ} {x : E} (e : κ → E)
    (hf : ∀ j, AnalyticAt ℂ (f j) x) (ht : 0 < tau f x) :
    0 ≤ (complexHessian (logTau f) x e).det :=
  (complexHessian_logTau_posSemidef e hf ht).det_nonneg

noncomputable def jacobian (f : ι → E → ℂ) (x : E) (e : κ → E) : Matrix ι κ ℂ :=
  fun j i => fderiv ℂ (f j) x (e i)

omit fintypeKappa in
lemma complexHessian_energy_eq_gram [Fintype κ] {f : ι → E → ℂ} {x : E} (e : κ → E)
    (hf : ∀ j, AnalyticAt ℂ (f j) x) :
    complexHessian (energy f) x e =
      (jacobian f x e)ᴴ * jacobian f x e := by
  ext i j
  exact mixed_energy hf

theorem complexHessian_energy_posSemidef {f : ι → E → ℂ} {x : E} (e : κ → E)
    (hf : ∀ j, AnalyticAt ℂ (f j) x) :
    (complexHessian (energy f) x e).PosSemidef := by
  rw [complexHessian_energy_eq_gram e hf]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem complexHessian_energy_det_nonneg [DecidableEq κ]
    {f : ι → E → ℂ} {x : E} (e : κ → E)
    (hf : ∀ j, AnalyticAt ℂ (f j) x) :
    0 ≤ (complexHessian (energy f) x e).det :=
  (complexHessian_energy_posSemidef e hf).det_nonneg

/-- Complex Hessian indexing: row k is z_k, column l is bar z_l. -/
noncomputable def sourceHessian (u : E → ℂ) (x : E) (e : κ → E) : Matrix κ κ ℂ :=
  (complexHessian u x e).transpose

/-- The complex Hessian in this indexing has real nonnegative determinant. -/
theorem sourceHessian_logTau_det_nonneg [DecidableEq κ]
    {f : ι → E → ℂ} {x : E} (e : κ → E)
    (hf : ∀ j, AnalyticAt ℂ (f j) x) (ht : 0 < tau f x) :
    0 ≤ (sourceHessian (logTau f) x e).det := by
  rw [sourceHessian, Matrix.det_transpose]
  exact complexHessian_logTau_det_nonneg e hf ht

theorem sourceHessian_energy_det_nonneg [DecidableEq κ]
    {f : ι → E → ℂ} {x : E} (e : κ → E)
    (hf : ∀ j, AnalyticAt ℂ (f j) x) :
    0 ≤ (sourceHessian (energy f) x e).det := by
  rw [sourceHessian, Matrix.det_transpose]
  exact complexHessian_energy_det_nonneg e hf

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.HomogeneousFlux -/
section
namespace OAI
open Complex
open scoped BigOperators

namespace Mahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [normedSpaceRealE : NormedSpace ℝ E] [isScalarTowerRealComplexE : IsScalarTower ℝ ℂ E]

/-- The convention d^c u(v) = -D_R u(iv)/4. -/
noncomputable def dc (u : E → ℂ) (x v : E) : ℂ := -fderiv ℝ u x (I • v) / 4

omit isScalarTowerRealComplexE in
lemma dc_circle [IsScalarTower ℝ ℂ E] (u : E → ℂ) (x : E) :
    dc u x (I • x) = (dz u x x + dbar u x x) / 4 := by
  simp only [dc, dz, dbar, smul_smul, I_mul_I, neg_smul, one_smul, map_neg]
  ring

lemma dbar_real {u : E → ℂ} {x v : E} (hr : ∀ y, (starRingEnd ℂ) (u y) = u y)
    (hu : DifferentiableAt ℝ u x) : dbar u x v = (starRingEnd ℂ) (dz u x v) := by
  have h := dbar_conj (v := v) hu
  simpa only [hr] using h

omit normedSpaceRealE isScalarTowerRealComplexE in
/-- Euler's identity derived by differentiating the homogeneous scaling identity. -/
lemma homogeneous_euler [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {f : E → ℂ} {x : E} {m : ℕ}
    (hf : DifferentiableAt ℂ f x) (hh : ∀ c : ℂ, f (c • x) = c^m * f x) :
    fderiv ℂ f x x = (m : ℂ) * f x := by
  have hl : HasDerivAt (fun c : ℂ => c • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).smul_const x
  have hfd : HasFDerivAt f (fderiv ℂ f x) ((1 : ℂ) • x) := by simpa using hf.hasFDerivAt
  have hleft := hfd.comp_hasDerivAt 1 hl
  have hright : HasDerivAt (fun c : ℂ => c^m * f x) ((m : ℂ) * f x) 1 := by
    simpa using ((hasDerivAt_id (1 : ℂ)).pow m).mul_const (f x)
  have he : (fun c : ℂ => f (c • x)) = (fun c : ℂ => c^m * f x) := funext hh
  change HasDerivAt (fun c : ℂ => f (c • x)) _ 1 at hleft
  rw [he] at hleft
  exact hleft.unique hright

variable {ι : Type*} [Fintype ι]
lemma differentiable_logTau {f : ι → E → ℂ} {x : E}
    (hf : ∀ j, DifferentiableAt ℂ (f j) x) (ht : 0 < tau f x) :
    DifferentiableAt ℝ (logTau f) x := by
  rw [logTau_eq]
  have hp : energy f x ∈ slitPlane := by
    rw [energy_eq_tau]
    exact Complex.ofReal_mem_slitPlane.mpr ht
  exact (((Complex.hasDerivAt_log hp).hasFDerivAt.restrictScalars ℝ).comp x
    (differentiable_energy hf).hasFDerivAt).differentiableAt

lemma dz_logTau_radial {f : ι → E → ℂ} {x : E} {m : ℕ}
    (hf : ∀ j, DifferentiableAt ℂ (f j) x) (ht : 0 < tau f x)
    (hh : ∀ j (c : ℂ), f j (c • x) = c^m * f j x) :
    dz (logTau f) x x = (m : ℂ) := by
  rw [dz_logTau hf ht]
  simp_rw [homogeneous_euler (hf _) (hh _)]
  have hs : (∑ j, (starRingEnd ℂ) (f j x) * ((m : ℂ) * f j x)) = (m : ℂ) * energy f x := by
    simp [energy, Finset.mul_sum, mul_left_comm]
  rw [hs, energy_eq_tau]
  have hn : (tau f x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht
  field_simp [hn]

/-- The homogeneous sphere-flux normalization alpha(V)=m/2, V(z)=iz. -/
theorem homogeneous_dc_circle {f : ι → E → ℂ} {x : E} {m : ℕ}
    (hf : ∀ j, DifferentiableAt ℂ (f j) x) (ht : 0 < tau f x)
    (hh : ∀ j (c : ℂ), f j (c • x) = c^m * f j x) :
    dc (logTau f) x (I • x) = (m : ℂ) / 2 := by
  rw [dc_circle, dbar_real (by intro y; simp [logTau]) (differentiable_logTau hf ht),
    dz_logTau_radial hf ht hh]
  simp only [map_natCast]
  ring

omit isScalarTowerRealComplexE in
lemma dc_sub [IsScalarTower ℝ ℂ E] {u q : E → ℂ} {x v : E}
    (hu : DifferentiableAt ℝ u x) (hq : DifferentiableAt ℝ q x) :
    dc (fun y => u y - q y) x v = dc u x v - dc q x v := by
  have h := hu.hasFDerivAt.sub hq.hasFDerivAt
  simp only [Pi.sub_def] at h
  rw [dc, h.fderiv]
  simp [dc]
  ring

omit isScalarTowerRealComplexE in
lemma dc_const_mul [IsScalarTower ℝ ℂ E] {u : E → ℂ} {x v : E} (r : ℂ)
    (hu : DifferentiableAt ℝ u x) :
    dc (fun y => r * u y) x v = r * dc u x v := by
  have h := (hasFDerivAt_const r x).mul hu.hasFDerivAt
  simp only [Pi.mul_def] at h
  rw [dc, h.fderiv]
  simp [dc]
  ring

/-- The beta in the homogeneous flux argument annihilates the circle direction.
The comparison map g has degree one; in particular, it can be the coordinate identity map. -/
theorem homogeneous_beta_circle {κ : Type*} [Fintype κ]
    {f : ι → E → ℂ} {g : κ → E → ℂ} {x : E} {m : ℕ}
    (hf : ∀ j, DifferentiableAt ℂ (f j) x) (htf : 0 < tau f x)
    (hfg : ∀ j (c : ℂ), f j (c • x) = c^m * f j x)
    (hg : ∀ j, DifferentiableAt ℂ (g j) x) (htg : 0 < tau g x)
    (hgg : ∀ j (c : ℂ), g j (c • x) = c^1 * g j x) :
    dc (fun y => logTau f y - (m : ℂ) * logTau g y) x (I • x) = 0 := by
  rw [dc_sub (q := fun y => (m : ℂ) * logTau g y) (differentiable_logTau hf htf)
    ((differentiableAt_const (m : ℂ)).mul (differentiable_logTau hg htg)),
    dc_const_mul _ (differentiable_logTau hg htg),
    homogeneous_dc_circle hf htf hfg, homogeneous_dc_circle hg htg hgg]
  norm_num
  ring

omit normedSpaceRealE isScalarTowerRealComplexE in
/-- Scaling of the actual squared norm follows from component homogeneity. -/
lemma tau_homogeneous [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {f : ι → E → ℂ} {x : E} {m : ℕ}
    (hh : ∀ j (c : ℂ), f j (c • x) = c^m * f j x) (c : ℂ) :
    tau f (c • x) = normSq c ^ m * tau f x := by
  simp [tau, hh, map_mul, map_pow, Finset.mul_sum]

/-- Circle invariance is derived from homogeneity, not assumed. -/
lemma logTau_circle_invariant {f : ι → E → ℂ} {x : E} {m : ℕ}
    (hh : ∀ j (c : ℂ), f j (c • x) = c^m * f j x)
    {c : ℂ} (hc : normSq c = 1) : logTau f (c • x) = logTau f x := by
  simp only [logTau, tau_homogeneous hh, hc, one_pow, one_mul]

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.HolomorphicRegularity -/
section
namespace OAI

open Complex Set Metric Filter MeasureTheory
open scoped Topology Interval

namespace Mahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The complex Schwarz estimate gives a local bound on the full derivative,
from first-order holomorphicity alone. -/
lemma locally_bounded_fderiv {f : E → ℂ} {U : Set E} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hf : DifferentiableOn ℂ f U) :
    ∃ r > 0, ∃ C ≥ 0, ball x r ⊆ U ∧
      ∀ y ∈ ball x r, ‖fderiv ℂ f y‖ ≤ C := by
  have hc := (hf x hx).differentiableAt (hU.mem_nhds hx) |>.continuousAt
  have hn : U ∩ f ⁻¹' ball (f x) 1 ∈ 𝓝 x :=
    inter_mem (hU.mem_nhds hx) (hc.preimage_mem_nhds (ball_mem_nhds _ zero_lt_one))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨r / 2, by positivity, 2 / (r / 2), by positivity, ?_, ?_⟩
  · intro y hy
    exact (hsub (ball_subset_ball (by linarith) hy)).1
  · intro y hy
    have hball : ball y (r / 2) ⊆ ball x r := by
      intro z hz
      have := dist_triangle z y x
      rw [mem_ball] at hy hz ⊢
      linarith
    apply Complex.norm_fderiv_le_div_of_mapsTo_ball
      (hf.mono (hball.trans (fun z hz => (hsub hz).1))) ?_ (by positivity)
    intro z hz
    have hzy := (hsub (hball hz)).2
    have hyx := (hsub (ball_subset_ball (by linarith) hy)).2
    rw [mem_closedBall]
    have := dist_triangle (f z) (f x) (f y)
    change dist (f z) (f x) < 1 at hzy
    change dist (f y) (f x) < 1 at hyx
    rw [dist_comm (f x) (f y)] at this
    linarith

variable [FiniteDimensional ℂ E]

set_option maxHeartbeats 3200000 in
/-- Differentiability of a Cauchy integral in an ambient finite-dimensional
complex parameter. The derivative bound is obtained locally by Schwarz. -/
lemma differentiable_cauchy_parameter {f : E → ℂ} {U : Set E} {x v : E}
    {R C r : ℝ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hR : 0 < R) (hr : 0 < r) (hv : r * ‖v‖ < R / 2)
    (hsub : ball x R ⊆ U)
    (hb : ∀ y ∈ ball x R, ‖fderiv ℂ f y‖ ≤ C) :
    DifferentiableAt ℂ
      (fun y => ∮ z in C(0, r), (1 / z ^ 2) • f (y + z • v)) x := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let c : ℝ → ℂ := circleMap 0 r
  let k : ℝ → ℂ := fun t => (c t * I) * (1 / c t ^ 2)
  have hc : Continuous c := continuous_circleMap _ _
  have hcn (t : ℝ) : ‖c t‖ = r := by simp [c, abs_of_pos hr]
  have hcz (t : ℝ) : c t ≠ 0 := by
    intro h
    have := hcn t
    rw [h, norm_zero] at this
    linarith
  have hk : Continuous k := (hc.mul continuous_const).mul
    (continuous_const.div (hc.pow 2) (fun t => pow_ne_zero _ (hcz t)))
  have hkn (t : ℝ) : ‖k t‖ = 1 / r := by
    simp [k, norm_pow, hcn, norm_I]
    field_simp
  have hshift {y : E} (hy : y ∈ ball x (R / 2)) (t : ℝ) :
      y + c t • v ∈ ball x R := by
    rw [mem_ball, dist_eq_norm] at hy ⊢
    have htri := norm_add_le (y - x) (c t • v)
    have he : y + c t • v - x = (y - x) + c t • v := by abel
    rw [he]
    rw [norm_smul, hcn] at htri
    linarith
  have hcont {y : E} (hy : y ∈ ball x (R / 2)) :
      Continuous (fun t => k t * f (y + c t • v)) := by
    apply hk.mul
    exact hf.continuousOn.comp_continuous (by fun_prop) (fun t => hsub (hshift hy t))
  let F' : E → ℝ → E →L[ℂ] ℂ := fun y t => k t • fderiv ℂ f (y + c t • v)
  have hd {y : E} (hy : y ∈ ball x (R / 2)) (t : ℝ) :
      HasFDerivAt (fun y => k t * f (y + c t • v)) (F' y t) y := by
    have hf' := ((hf _ (hsub (hshift hy t))).differentiableAt
      (hU.mem_nhds (hsub (hshift hy t)))).hasFDerivAt
    simpa only [F', Function.comp_apply, id_eq, ContinuousLinearMap.comp_id] using
      (hf'.comp y ((hasFDerivAt_id y).add_const (c t • v))).const_mul (k t)
  have hm : AEStronglyMeasurable (F' x) := by
    apply Measurable.aestronglyMeasurable
    exact hk.measurable.smul ((measurable_fderiv ℂ f).comp
      (show Continuous (fun t => x + c t • v) by fun_prop).measurable)
  let funAt : E → ℝ → ℂ := fun y t => k t * f (y + c t • v)
  let rgn := ball x (R / 2)
  let D := (1 / r) * C
  have hnhds : rgn ∈ 𝓝 x := ball_mem_nhds x (by positivity)
  have hMeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (funAt y)
      (volume.restrict (Ι (0 : ℝ) (2 * Real.pi))) := by
    filter_upwards [hnhds] with y hy
    exact (hcont hy).aestronglyMeasurable
  have hInt : IntervalIntegrable (funAt x) volume 0 (2 * Real.pi) :=
    (hcont (mem_ball_self (by positivity))).intervalIntegrable _ _
  have hBnd : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ι (0 : ℝ) (2 * Real.pi) →
      ∀ y ∈ rgn, ‖F' y t‖ ≤ D := by
    filter_upwards [] with t _ y hy
    simp only [F', norm_smul, hkn, D]
    exact mul_le_mul_of_nonneg_left (hb _ (hshift hy t)) (by positivity)
  have hDiff : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ι (0 : ℝ) (2 * Real.pi) →
      ∀ y ∈ rgn, HasFDerivAt (fun y => funAt y t) (F' y t) y := by
    filter_upwards [] with t _ y hy
    exact hd hy t
  have hint := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℂ) (μ := volume) (F := funAt) (F' := F') (bound := fun _ => D)
    hnhds hMeas hInt hm.restrict hBnd intervalIntegrable_const hDiff
  have he : (fun y => ∮ z in C(0, r), (1 / z ^ 2) • f (y + z • v)) =
      (fun y => ∫ t in (0 : ℝ)..2 * Real.pi, k t * f (y + c t • v)) := by
    funext y
    simp only [circleIntegral, deriv_circleMap, smul_eq_mul, c, k, mul_assoc]
  rw [he]
  exact hint.differentiableAt

set_option maxHeartbeats 800000 in
/-- A directional component of the ambient first derivative is holomorphic.
Only first-order holomorphicity on the open domain is assumed. -/
theorem differentiableAt_fderiv_apply_of_open {f : E → ℂ} {U : Set E} {x v : E}
    (hU : IsOpen U) (hx : x ∈ U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableAt ℂ (fun y => fderiv ℂ f y v) x := by
  obtain ⟨R, hR, C, hC, hsub, hb⟩ := locally_bounded_fderiv hU hx hf
  let r := (R / 2) / (‖v‖ + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  have hv : r * ‖v‖ < R / 2 := by
    dsimp [r]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < ‖v‖ + 1)]
    nlinarith
  have hshift {y : E} (hy : y ∈ ball x (R / 2)) {z : ℂ}
      (hz : z ∈ closedBall 0 r) : y + z • v ∈ U := by
    apply hsub
    rw [mem_ball, dist_eq_norm] at hy ⊢
    have hzn : ‖z‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
    have htri := norm_add_le (y - x) (z • v)
    have he : y + z • v - x = (y - x) + z • v := by abel
    rw [he]
    rw [norm_smul] at htri
    have hmul := mul_le_mul_of_nonneg_right hzn (norm_nonneg v)
    linarith
  have he : (fun y => fderiv ℂ f y v) =ᶠ[𝓝 x]
      (fun y => (2 * Real.pi * I : ℂ)⁻¹ *
        ∮ z in C(0, r), (1 / z ^ 2) • f (y + z • v)) := by
    filter_upwards [ball_mem_nhds x (by positivity : 0 < R / 2)] with y hy
    have hl : Differentiable ℂ (fun z : ℂ => y + z • v) := by fun_prop
    have hline : DifferentiableOn ℂ (fun z : ℂ => f (y + z • v)) (closedBall 0 r) :=
      hf.comp hl.differentiableOn (fun z hz => hshift hy hz)
    have hcauchy := hline.deriv_eq_smul_circleIntegral hr
    have hfy : DifferentiableAt ℂ f y :=
      (hf y (by simpa using hshift hy (mem_closedBall_self hr.le))).differentiableAt
        (hU.mem_nhds (by simpa using hshift hy (mem_closedBall_self hr.le)))
    have hl' : HasDerivAt (fun z : ℂ => y + z • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
    have hfy' : HasFDerivAt f (fderiv ℂ f y) (y + (0 : ℂ) • v) := by
      simpa using hfy.hasFDerivAt
    have hder := hfy'.comp_hasDerivAt 0 hl'
    change HasDerivAt (fun z : ℂ => f (y + z • v)) (fderiv ℂ f y v) 0 at hder
    rw [hder.deriv] at hcauchy
    simp only [sub_zero, smul_eq_mul] at hcauchy ⊢
    rw [hcauchy, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]
  exact ((differentiable_cauchy_parameter hU hf hR hr hv hsub hb).const_mul
    (2 * Real.pi * I : ℂ)⁻¹).congr_of_eventuallyEq he

/-- Holomorphic functions on open finite-dimensional complex domains are C^k
for every finite k. Smoothness is derived, not added to the hypotheses. -/
theorem contDiffOn_nat_of_differentiableOn_open {U : Set E} (hU : IsOpen U)
    (k : ℕ) {f : E → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℂ k f U := by
  induction k generalizing f with
  | zero => exact contDiffOn_zero.mpr hf.continuousOn
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one]
    apply contDiffOn_succ_of_fderiv_apply hf (by simp)
    intro v
    have hd : DifferentiableOn ℂ (fun y => fderiv ℂ f y v) U :=
      fun y hy => (differentiableAt_fderiv_apply_of_open hU hy hf).differentiableWithinAt
    apply (ih hd).congr
    intro y hy
    rw [fderivWithin_of_isOpen hU hy]

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ExteriorFlux -/
section
namespace OAI

open Complex ContinuousAlternatingMap
open scoped Topology

namespace Mahler
variable {E : Type*} [NormedAddCommGroup E] [normedSpaceComplexE : NormedSpace ℂ E]
  [NormedSpace ℝ E] [isScalarTowerRealComplexE : IsScalarTower ℝ ℂ E]

/-- Multiplication by i as a real continuous linear map. -/
noncomputable def complexStructure : E →L[ℝ] E :=
  (I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ

@[simp] lemma complexStructure_apply (v : E) : complexStructure v = I • v := rfl

/-- The operator d^c, bundled as a real continuous linear one-form. -/
noncomputable def dcLinear (u : E → ℂ) (x : E) : E →L[ℝ] ℂ :=
  (-1 / 4 : ℂ) • (fderiv ℝ u x).comp complexStructure

@[simp] lemma dcLinear_apply (u : E → ℂ) (x v : E) : dcLinear u x v = dc u x v := by
  simp [dcLinear, dc]
  ring

/-- A continuous linear one-form regarded as a continuous alternating one-form. -/
noncomputable def oneForm (a : E → E →L[ℝ] ℂ) (x : E) : E [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ 0 (a x)

omit normedSpaceComplexE isScalarTowerRealComplexE in
@[simp] lemma oneForm_apply [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (a : E → E →L[ℝ] ℂ) (x : E) (v : Fin 1 → E) :
    oneForm a x v = a x (v 0) := rfl

omit normedSpaceComplexE isScalarTowerRealComplexE in
lemma differentiableAt_oneForm [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {a : E → E →L[ℝ] ℂ} {x : E}
    (ha : DifferentiableAt ℝ a x) : DifferentiableAt ℝ (oneForm a) x :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1)).toContinuousLinearEquiv.differentiableAt.comp x ha

/-- Exterior differentiation uses the usual unnormalized alternating sum. -/
lemma extDeriv_oneForm {a : E → E →L[ℝ] ℂ} {x : E}
    (ha : DifferentiableAt ℝ a x) (v w : E) :
    extDeriv (oneForm a) x ![v, w] =
      fderiv ℝ (fun y => a y w) x v - fderiv ℝ (fun y => a y v) x w := by
  rw [extDeriv_apply (differentiableAt_oneForm ha)]
  simp [Fin.sum_univ_two, Fin.removeNth, oneForm_apply, sub_eq_add_neg]

lemma hasDerivAt_circle_smul (point : E) :
    HasDerivAt (fun angle : ℝ => circleMap 0 1 angle • point) (I • point) 0 := by
  simpa [circleMap] using (hasDerivAt_circleMap 0 1 0).smul_const point

lemma hasDerivAt_circle_form {form : E → E →L[ℝ] ℂ} {point : E}
    (hform : DifferentiableAt ℝ form point) (argument : E) :
    HasDerivAt
      (fun angle : ℝ => form (circleMap 0 1 angle • point)
        (circleMap 0 1 angle • argument))
      (form point (I • argument) + fderiv ℝ form point (I • point) argument) 0 := by
  have hzero : circleMap 0 1 0 = 1 := by simp [circleMap]
  have hbase : HasFDerivAt form (fderiv ℝ form point) (circleMap 0 1 0 • point) := by
    simpa only [hzero, one_smul] using hform.hasFDerivAt
  have hcomposition : HasDerivAt (fun angle : ℝ => form (circleMap 0 1 angle • point))
      (fderiv ℝ form point (I • point)) 0 :=
    hbase.comp_hasDerivAt 0 (hasDerivAt_circle_smul point)
  simpa only [hzero, one_smul, add_comm] using
    hcomposition.clm_apply (hasDerivAt_circle_smul argument)

lemma fderiv_circle_invariant {a : E → E →L[ℝ] ℂ} {x : E}
    (ha : DifferentiableAt ℝ a x)
    (hinv : ∀ (t : ℝ) (w : E),
      a (circleMap 0 1 t • x) (circleMap 0 1 t • w) = a x w) (w : E) :
    a x (I • w) + fderiv ℝ a x (I • x) w = 0 := by
  have h1 := hasDerivAt_circle_form ha w
  have he : (fun t : ℝ => a (circleMap 0 1 t • x) (circleMap 0 1 t • w)) =
      (fun _ => a x w) := funext (fun t => hinv t w)
  rw [he] at h1
  exact h1.unique (hasDerivAt_const 0 (a x w))

lemma fderiv_circle_contraction {a : E → E →L[ℝ] ℂ} {x : E} {q : ℂ}
    (ha : DifferentiableAt ℝ a x)
    (hconst : (fun y => a y (I • y)) =ᶠ[𝓝 x] (fun _ => q)) (w : E) :
    a x (I • w) + fderiv ℝ a x w (I • x) = 0 := by
  have h2 := ha.hasFDerivAt.clm_apply complexStructure.hasFDerivAt
  change HasFDerivAt (fun y => a y (I • y)) _ x at h2
  have hi2 := congrArg (fun L : E →L[ℝ] ℂ => L w)
    (h2.fderiv.symm.trans hconst.fderiv_eq)
  simpa using hi2

omit normedSpaceComplexE isScalarTowerRealComplexE in
lemma fderiv_form_apply {form : E → E →L[ℝ] ℂ} {point : E}
    (hform : DifferentiableAt ℝ form point) (argument direction : E) :
    fderiv ℝ (fun value => form value argument) point direction =
      fderiv ℝ form point direction argument := by
  simpa using congrArg (fun derivative : E →L[ℝ] ℂ => derivative direction)
    (hform.hasFDerivAt.clm_apply (hasFDerivAt_const argument point)).fderiv

/-- Cartan's contraction identity for the circle field, proved using actual
Fréchet derivatives and circle invariance. -/
theorem extDeriv_circle_horizontal {a : E → E →L[ℝ] ℂ} {x : E} {q : ℂ}
    (ha : DifferentiableAt ℝ a x)
    (hinv : ∀ (t : ℝ) (w : E),
      a (circleMap 0 1 t • x) (circleMap 0 1 t • w) = a x w)
    (hconst : (fun y => a y (I • y)) =ᶠ[𝓝 x] (fun _ => q)) (w : E) :
    extDeriv (oneForm a) x ![I • x, w] = 0 := by
  rw [extDeriv_oneForm ha, fderiv_form_apply ha, fderiv_form_apply ha]
  linear_combination fderiv_circle_invariant ha hinv w -
    fderiv_circle_contraction ha hconst w

/-- C^2 regularity of log tau follows from first-order holomorphicity. -/
lemma contDiffAt_logTau_of_open [FiniteDimensional ℂ E]
    {ι : Type*} [Fintype ι] {f : ι → E → ℂ} {U : Set E} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ∀ j, DifferentiableOn ℂ (f j) U)
    (ht : 0 < tau f x) : ContDiffAt ℝ 2 (logTau f) x := by
  have hc (j : ι) : ContDiffAt ℝ 2 (f j) x :=
    ((contDiffOn_nat_of_differentiableOn_open hU 2 (hf j)).contDiffAt
      (hU.mem_nhds hx)).restrict_scalars ℝ
  have he : ContDiffAt ℝ 2 (energy f) x := by
    apply ContDiffAt.sum
    intro j hj
    exact (Complex.conjCLE.contDiff.contDiffAt.comp x (hc j)).mul (hc j)
  rw [logTau_eq]
  exact ((Complex.contDiffAt_log (x := energy f x) (n := 2) (by
    rw [energy_eq_tau]; exact Complex.ofReal_mem_slitPlane.mpr ht)).restrict_scalars ℝ).comp x he

lemma differentiableAt_dcLinear {u : E → ℂ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) : DifferentiableAt ℝ (dcLinear u) x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (by norm_num)
  exact ((hd.clm_comp contDiffAt_const).const_smul (-1 / 4 : ℂ)).differentiableAt (by norm_num)

/-- d^c respects the circle action when the scalar function does. -/
lemma dcLinear_rotation {u : E → ℂ} {x : E} {c : ℂ}
    (hu : DifferentiableAt ℝ u (c • x))
    (hinv : ∀ y, u (c • y) = u y) (w : E) :
    dcLinear u (c • x) (c • w) = dcLinear u x w := by
  let L : E →L[ℝ] E := (c • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  have h := hu.hasFDerivAt.comp x L.hasFDerivAt
  have he : (u ∘ L) = u := funext hinv
  change HasFDerivAt (u ∘ L) _ x at h
  rw [he] at h
  have hd := congrArg (fun A : E →L[ℝ] ℂ => A (I • w)) h.fderiv
  simp only [ContinuousLinearMap.comp_apply] at hd
  have hm : L (I • w) = I • (c • w) := by simp [L, smul_smul, mul_comm]
  rw [hm] at hd
  simp only [dcLinear_apply, dc]
  rw [hd]

variable {ι : Type*} [Fintype ι]
/-- The homogeneous alpha has horizontal exterior derivative, with all
regularity derived from holomorphicity. -/
theorem homogeneous_extDeriv_horizontal [FiniteDimensional ℂ E]
    {f : ι → E → ℂ} {x : E} {m : ℕ}
    (hf : ∀ j, Differentiable ℂ (f j)) (ht : 0 < tau f x)
    (hh : ∀ j (y : E) (c : ℂ), f j (c • y) = c^m * f j y) (w : E) :
    extDeriv (oneForm (dcLinear (logTau f))) x ![I • x, w] = 0 := by
  have hc := contDiffAt_logTau_of_open isOpen_univ (Set.mem_univ x)
    (fun j => (hf j).differentiableOn) ht
  apply extDeriv_circle_horizontal (q := (m : ℂ) / 2) (differentiableAt_dcLinear hc)
  · intro t v
    have hnorm : normSq (circleMap 0 1 t) = 1 := by
      rw [Complex.normSq_eq_norm_sq]
      simp
    apply dcLinear_rotation
    · apply differentiable_logTau (fun j => (hf j).differentiableAt)
      simpa [tau_homogeneous (fun j c => hh j x c), hnorm] using ht
    · intro y
      exact logTau_circle_invariant (fun j c => hh j y c) hnorm
  · have hcont : ContinuousAt (tau f) x := by
      have h := Complex.continuous_re.continuousAt.comp
        (differentiable_energy (x := x) (fun j => (hf j).differentiableAt)).continuousAt
      simpa only [Function.comp_def, energy_eq_tau, Complex.ofReal_re] using h
    filter_upwards [hcont.eventually (lt_mem_nhds ht)] with y hy
    simp only [dcLinear_apply]
    exact homogeneous_dc_circle (fun j => (hf j).differentiableAt) hy (fun j c => hh j y c)

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ExteriorCoefficient -/
section
namespace OAI

namespace Mahler
variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [Fintype J]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- Exterior differentiation of a scalar coefficient times an arbitrary
constant continuous form, in every degree and the actual shuffle convention. -/
theorem extDeriv_scalar_const [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (basis : Module.Basis J ℝ E) {n : ℕ}
    (B : E [⋀^Fin n]→L[ℝ] ℂ) {f : E → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    (extDeriv (fun y => f y • B) x).toAlternatingMap =
      (wedge (covectorVolume (fun _ : Fin 1 => (fderiv ℝ f x).toLinearMap))
        B.toAlternatingMap).domDomCongr (prependFinEquiv n) := by
  ext v
  rw [wedge_one_eval basis]
  change extDeriv (fun y => f y • B) x v = _
  rw [extDeriv_apply (hf.smul_const B)]
  apply Finset.sum_congr rfl
  intro i hi
  have he : fderiv ℝ (fun y => (f y • B) (i.removeNth v)) x (v i) =
      fderiv ℝ f x (v i) * B (i.removeNth v) := by
    simpa [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_comm] using
      congrArg (fun L : E →L[ℝ] ℂ => L (v i))
        (hf.hasFDerivAt.mul_const (B (i.removeNth v))).fderiv
  rw [he]
  simp [ContinuousLinearMap.coe_coe, zsmul_eq_mul, mul_assoc]

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.WedgeCalculus -/
section
namespace OAI

open scoped TensorProduct

namespace Mahler
variable {T : Type*} [AddCommGroup T] [Module ℝ T]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma wedge_summand_eval (a : T [⋀^ι]→ₗ[ℝ] ℂ) (b : T [⋀^κ]→ₗ[ℝ] ℂ)
    (σ : Equiv.Perm (ι ⊕ κ)) (v : ι ⊕ κ → T) :
    (LinearMap.mul' ℝ ℂ) (AlternatingMap.domCoprod.summand a b (Quotient.mk'' σ) v) =
      (((Equiv.Perm.sign σ : ℤ) : ℂ)) *
        (a (fun i => v (σ (Sum.inl i))) * b (fun i => v (σ (Sum.inr i)))) := by
  rw [AlternatingMap.domCoprod.summand_mk'']
  change (LinearMap.mul' ℝ ℂ) ((Equiv.Perm.sign σ : ℤ) •
    (a (fun index => v (σ (Sum.inl index))) ⊗ₜ[ℝ]
      b (fun index => v (σ (Sum.inr index))))) = _
  rw [map_zsmul, LinearMap.mul'_apply, zsmul_eq_mul]

/-- Differentiating the actual finite shuffle sum, at each vector tuple. -/
theorem hasDerivAt_wedge_eval {a : ℝ → T [⋀^ι]→ₗ[ℝ] ℂ}
    {b : ℝ → T [⋀^κ]→ₗ[ℝ] ℂ} {da : T [⋀^ι]→ₗ[ℝ] ℂ}
    {db : T [⋀^κ]→ₗ[ℝ] ℂ} {t : ℝ}
    (ha : ∀ v, HasDerivAt (fun s => a s v) (da v) t)
    (hb : ∀ v, HasDerivAt (fun s => b s v) (db v) t) (v : ι ⊕ κ → T) :
    HasDerivAt (fun s => wedge (a s) (b s) v)
      ((wedge da (b t) + wedge (a t) db) v) t := by
  have hterm (σ : Equiv.Perm.ModSumCongr ι κ) :
      HasDerivAt
        (fun s => (LinearMap.mul' ℝ ℂ) (AlternatingMap.domCoprod.summand (a s) (b s) σ v))
        ((LinearMap.mul' ℝ ℂ) (AlternatingMap.domCoprod.summand da (b t) σ v) +
         (LinearMap.mul' ℝ ℂ) (AlternatingMap.domCoprod.summand (a t) db σ v)) t := by
    induction σ using Quotient.inductionOn' with
    | h σ =>
      simp only [wedge_summand_eval]
      convert ((ha (fun i => v (σ (Sum.inl i)))).mul
        (hb (fun i => v (σ (Sum.inr i))))).const_mul (((Equiv.Perm.sign σ : ℤ) : ℂ)) using 1
      ring
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => hterm σ)
  simpa only [wedge, LinearMap.compAlternatingMap_apply, AlternatingMap.domCoprod_apply,
    sum_apply, map_sum, AlternatingMap.add_apply, Finset.sum_add_distrib] using hs

/-- The exact variation of an iterated shuffle power, without suppressing any
terms by a formal commutativity or integration-by-parts assumption. -/
noncomputable def wedgePowerVariation (a da : T [⋀^Fin 2]→ₗ[ℝ] ℂ) :
    (k : ℕ) → T [⋀^WedgePowerSlots k]→ₗ[ℝ] ℂ
  | 0 => 0
  | k + 1 => wedge da (wedgePower a k) + wedge a (wedgePowerVariation a da k)

theorem hasDerivAt_wedgePower_eval {a : ℝ → T [⋀^Fin 2]→ₗ[ℝ] ℂ}
    {da : T [⋀^Fin 2]→ₗ[ℝ] ℂ} {t : ℝ}
    (ha : ∀ v, HasDerivAt (fun s => a s v) (da v) t) (k : ℕ)
    (v : WedgePowerSlots k → T) :
    HasDerivAt (fun s => wedgePower (a s) k v) (wedgePowerVariation (a t) da k v) t := by
  induction k with
  | zero => exact hasDerivAt_const t (1 : ℂ)
  | succ k ih =>
    exact hasDerivAt_wedge_eval ha ih v

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.WedgeEven -/
section
namespace OAI

open scoped BigOperators

namespace Mahler
variable {T J ι κ ν : Type*} [AddCommGroup T] [Module ℝ T] [Fintype J]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν]

lemma wedge_reindex (basis : Module.Basis J ℝ T)
    {ι' κ' : Type*} [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']
    (e : ι ≃ ι') (f : κ ≃ κ')
    (a : T [⋀^ι]→ₗ[ℝ] ℂ) (b : T [⋀^κ]→ₗ[ℝ] ℂ) :
    (wedge a b).domDomCongr (Equiv.sumCongr e f) =
      wedge (a.domDomCongr e) (b.domDomCongr f) := by
  rw [alternating_basis_expansion_normalized basis a,
    alternating_basis_expansion_normalized basis b]
  simp only [domDomCongr_sum, AlternatingMap.domDomCongr_smul,
    wedge_sum_left, wedge_sum_right, wedge_smul_left, wedge_smul_right,
    wedge_covectorVolume, Finset.smul_sum, smul_smul, covectorVolume_domDomCongr]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r hr
  congr 2
  funext i
  cases i <;> rfl

/-- The swap of two two-slot blocks has positive sign. -/
lemma two_block_swap_sign : Equiv.Perm.sign (Equiv.sumComm (Fin 2) (Fin 2)) = 1 := by
  decide

lemma wedge_two_comm (basis : Module.Basis J ℝ T)
    (a b : T [⋀^Fin 2]→ₗ[ℝ] ℂ) : wedge a b = wedge b a := by
  have h := wedge_swap basis a b
  rw [AlternatingMap.domDomCongr_perm, two_block_swap_sign, one_smul] at h
  exact h

/-- Two degree-two factors commute in their original nested slot order. -/
lemma wedge_two_left_comm (basis : Module.Basis J ℝ T)
    (a b : T [⋀^Fin 2]→ₗ[ℝ] ℂ) (c : T [⋀^ν]→ₗ[ℝ] ℂ) :
    wedge a (wedge b c) = wedge b (wedge a c) := by
  rw [← wedge_assoc basis, ← wedge_assoc basis, wedge_two_comm basis a b]

lemma wedge_add_left (a a' : T [⋀^ι]→ₗ[ℝ] ℂ) (b : T [⋀^κ]→ₗ[ℝ] ℂ) :
    wedge (a+a') b = wedge a b + wedge a' b := by
  simp only [wedge, ← AlternatingMap.domCoprod'_apply, TensorProduct.add_tmul,
    map_add, LinearMap.compAlternatingMap_add]

lemma wedge_add_right (a : T [⋀^ι]→ₗ[ℝ] ℂ) (b b' : T [⋀^κ]→ₗ[ℝ] ℂ) :
    wedge a (b+b') = wedge a b + wedge a b' := by
  simp only [wedge, ← AlternatingMap.domCoprod'_apply, TensorProduct.tmul_add,
    map_add, LinearMap.compAlternatingMap_add]

/-- The k+1 genuine variation placements are equal, with no suppressed signs
or reassociations. This is the multiplicity in homogeneous transgression. -/
theorem wedgePowerVariation_succ (basis : Module.Basis J ℝ T)
    (a da : T [⋀^Fin 2]→ₗ[ℝ] ℂ) (k : ℕ) :
    wedgePowerVariation a da (k+1) =
      ((k+1 : ℕ) : ℂ) • wedge da (wedgePower a k) := by
  induction k with
  | zero =>
    have hz : wedge a (0 : T [⋀^WedgePowerSlots 0]→ₗ[ℝ] ℂ) = 0 := by
      have h := wedge_smul_right 0 a (0 : T [⋀^WedgePowerSlots 0]→ₗ[ℝ] ℂ)
      simpa only [zero_smul] using h
    have hzero : wedgePowerVariation a da (0+1) = wedge da (wedgePower a 0) := by
      change wedge da (wedgePower a 0) + wedge a 0 = wedge da (wedgePower a 0)
      rw [hz, add_zero]
    rw [hzero]
    simp only [Nat.cast_one, zero_add, one_smul]
    rfl
  | succ k ih =>
    have hc : wedge a (wedge da (wedgePower a k)) =
        wedge da (wedge a (wedgePower a k)) :=
      wedge_two_left_comm basis a da (wedgePower a k)
    have hdec : (inferInstance : DecidableEq (Fin 2 ⊕ WedgePowerSlots k)) =
        wedgePowerSlotsDecidableEq (k+1) := Subsingleton.elim _ _
    have hfin : (inferInstance : Fintype (Fin 2 ⊕ WedgePowerSlots k)) =
        wedgePowerSlotsFintype (k+1) := Subsingleton.elim _ _
    let B : T [⋀^WedgePowerSlots (k+1)]→ₗ[ℝ] ℂ := wedge da (wedgePower a k)
    have hc' : wedge a B =
        wedge da (wedgePower a (k+1)) := by
      dsimp only [B, wedgePower]
      rw [← hdec]
      exact hc
    change wedge da (wedgePower a (k+1)) + wedge a (wedgePowerVariation a da (k+1)) =
      ((k+1+1 : ℕ) : ℂ) • wedge da (wedgePower a (k+1))
    calc
      _ = wedge da (wedgePower a (k+1)) +
          ((k+1 : ℕ) : ℂ) • wedge a B := by
        exact congrArg (fun D : T [⋀^Fin 2 ⊕ WedgePowerSlots (k+1)]→ₗ[ℝ] ℂ =>
          wedge da (wedgePower a (k+1)) + D)
          ((congrArg (fun C : T [⋀^WedgePowerSlots (k+1)]→ₗ[ℝ] ℂ => wedge a C) ih).trans
            (wedge_smul_right _ a B))
      _ = wedge da (wedgePower a (k+1)) +
          ((k+1 : ℕ) : ℂ) • wedge da (wedgePower a (k+1)) := by
        exact congrArg (fun B : T [⋀^Fin 2 ⊕ WedgePowerSlots (k+1)]→ₗ[ℝ] ℂ =>
          wedge da (wedgePower a (k+1)) + ((k+1 : ℕ) : ℂ) • B) hc'
      _ = _ := by
        simp only [Nat.cast_add, Nat.cast_one]
        module

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.BasisContinuousWedge -/
section
namespace OAI

open scoped BigOperators

namespace Mahler
variable {E J ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  [Fintype J] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

noncomputable def continuousCovectorVolume (l : ι → E →ₗ[ℝ] ℂ) : E [⋀^ι]→L[ℝ] ℂ :=
  { covectorVolume l with
    cont := by
      change Continuous (fun v => covectorVolume l v)
      simp only [covectorVolume_apply]
      apply Continuous.matrix_det
      fun_prop }

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
@[simp] lemma continuousCovectorVolume_toAlternatingMap [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (l : ι → E →ₗ[ℝ] ℂ) :
    (continuousCovectorVolume l).toAlternatingMap = covectorVolume l := rfl

noncomputable def basisContinuousWedge (basis : Module.Basis J ℝ E)
    (A : E [⋀^ι]→L[ℝ] ℂ) (B : E [⋀^κ]→L[ℝ] ℂ) : E [⋀^ι ⊕ κ]→L[ℝ] ℂ :=
  ∑ q : ι → J, ∑ r : κ → J,
    ((A (basis ∘ q) / (Fintype.card ι).factorial) *
      (B (basis ∘ r) / (Fintype.card κ).factorial)) •
      continuousCovectorVolume (Sum.elim (complexCoord basis ∘ q) (complexCoord basis ∘ r))

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
lemma basisContinuousWedge_toAlternatingMap [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (basis : Module.Basis J ℝ E)
    (A : E [⋀^ι]→L[ℝ] ℂ) (B : E [⋀^κ]→L[ℝ] ℂ) :
    (basisContinuousWedge basis A B).toAlternatingMap = wedge A.toAlternatingMap B.toAlternatingMap := by
  rw [alternating_basis_expansion_normalized basis A.toAlternatingMap,
    alternating_basis_expansion_normalized basis B.toAlternatingMap]
  simp only [wedge_sum_left, wedge_sum_right, wedge_smul_left, wedge_smul_right,
    wedge_covectorVolume, Finset.smul_sum, smul_smul]
  unfold basisContinuousWedge
  ext v
  simp only [ContinuousAlternatingMap.sum_apply, alternating_sum_eval,
    continuousCovectorVolume, ContinuousAlternatingMap.smul_apply, AlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.coe_toAlternatingMap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro q hq
  ring_nf
  rfl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
lemma contDiffAt_basisContinuousWedge [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (basis : Module.Basis J ℝ E) {n : WithTop ℕ∞}
    {A : E → E [⋀^ι]→L[ℝ] ℂ} {B : E → E [⋀^κ]→L[ℝ] ℂ} {x : E}
    (hA : ContDiffAt ℝ n A x) (hB : ContDiffAt ℝ n B x) :
    ContDiffAt ℝ n (fun y => basisContinuousWedge basis (A y) (B y)) x := by
  unfold basisContinuousWedge
  apply ContDiffAt.sum
  intro q hq
  apply ContDiffAt.sum
  intro r hr
  apply ContDiffAt.smul_const
  apply ContDiffAt.mul
  · exact ((ContinuousAlternatingMap.apply ℝ E ℂ (basis ∘ q)).contDiff.contDiffAt.comp x hA).div_const _
  · exact ((ContinuousAlternatingMap.apply ℝ E ℂ (basis ∘ r)).contDiff.contDiffAt.comp x hB).div_const _

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ExteriorCoordinates -/
section
namespace OAI

open scoped BigOperators

namespace Mahler
variable {E J ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  [Fintype J] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

noncomputable def continuousReindex (e : ι ≃ κ) :
    (E [⋀^ι]→L[ℝ] ℂ) →L[ℝ] (E [⋀^κ]→L[ℝ] ℂ) :=
  AlternatingMap.mkContinuousLinear
    ((AlternatingMap.domDomCongrₗ ℝ e).comp
      (ContinuousAlternatingMap.toAlternatingMapLinear (R := ℝ))) 1 (by
    intro A v
    change ‖A (v ∘ e)‖ ≤ 1 * ‖A‖ * ∏ i, ‖v i‖
    simp only [one_mul]
    have h := A.le_opNorm (v ∘ e)
    simpa only [Function.comp_def, e.prod_comp (fun i => ‖v i‖)] using h)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [DecidableEq ι] [DecidableEq κ] in
@[simp] lemma continuousReindex_apply [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (A : E [⋀^ι]→L[ℝ] ℂ) (v : κ → E) :
    continuousReindex e A v = A (v ∘ e) := rfl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [DecidableEq ι] [DecidableEq κ] in
@[simp] lemma continuousReindex_toAlternatingMap [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (A : E [⋀^ι]→L[ℝ] ℂ) :
    (continuousReindex e A).toAlternatingMap = A.toAlternatingMap.domDomCongr e := rfl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
lemma continuous_basis_expansion [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (basis : Module.Basis J ℝ E) (A : E [⋀^ι]→L[ℝ] ℂ) :
    A = ∑ q : ι → J, (A (basis ∘ q) / (Fintype.card ι).factorial) •
      continuousCovectorVolume (complexCoord basis ∘ q) := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [alternating_basis_expansion_normalized basis A.toAlternatingMap]
  ext v
  simp only [alternating_sum_eval, ContinuousAlternatingMap.coe_toAlternatingMap,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    AlternatingMap.smul_apply]
  rfl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
lemma extDeriv_sum [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] {Q : Type*} (s : Finset Q) {n : ℕ}
    (F : Q → E → E [⋀^Fin n]→L[ℝ] ℂ) {x : E}
    (hF : ∀ q ∈ s, DifferentiableAt ℝ (F q) x) :
    extDeriv (fun y => ∑ q ∈ s, F q y) x = ∑ q ∈ s, extDeriv (F q) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, extDeriv, fderiv_fun_const]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ)
  | @insert q s hq ih =>
    simp only [Finset.sum_insert hq]
    rw [extDeriv_fun_add (hF q (Finset.mem_insert_self _ _))
      (DifferentiableAt.fun_sum (fun r hr => hF r (Finset.mem_insert_of_mem hr))),
      ih (fun r hr => hF r (Finset.mem_insert_of_mem hr))]

/-- Exact coordinate expression for exterior differentiation; the factorial
is the one forced by the actual unnormalized shuffle product. -/
theorem extDeriv_basis_expansion (basis : Module.Basis J ℝ E) {n : ℕ}
    {A : E → E [⋀^Fin n]→L[ℝ] ℂ} {x : E} (hA : DifferentiableAt ℝ A x) :
    (extDeriv A x).toAlternatingMap =
      ∑ q : Fin n → J,
        (wedge (covectorVolume (fun _ : Fin 1 =>
          (fderiv ℝ (fun y => A y (basis ∘ q) / (n.factorial : ℂ)) x).toLinearMap))
          (covectorVolume (complexCoord basis ∘ q))).domDomCongr (prependFinEquiv n) := by
  have hc (q : Fin n → J) : DifferentiableAt ℝ
      (fun y => A y (basis ∘ q) / (n.factorial : ℂ)) x := by
    simpa only [div_eq_mul_inv, Function.comp_def, ContinuousAlternatingMap.apply_apply] using
      ((ContinuousAlternatingMap.apply ℝ E ℂ (basis ∘ q)).differentiableAt.comp x hA).mul_const ((n.factorial : ℂ)⁻¹)
  have he : A = fun y => ∑ q : Fin n → J,
      (A y (basis ∘ q) / (n.factorial : ℂ)) •
        continuousCovectorVolume (complexCoord basis ∘ q) := by
    funext y
    simpa only [Fintype.card_fin] using continuous_basis_expansion basis (A y)
  conv_lhs => rw [he]
  rw [extDeriv_sum _ _ (fun q _ => (hc q).smul_const _)]
  change (ContinuousAlternatingMap.toAlternatingMapLinear (R := ℝ)) _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro q hq
  exact extDeriv_scalar_const basis _ (hc q)

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ExteriorDirectional -/
section
namespace OAI

open scoped BigOperators

namespace Mahler
variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [Fintype J]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
/-- The actual exterior derivative is the sum of coordinate one-forms wedged
with directional derivatives. No Leibniz rule is assumed. -/
theorem extDeriv_directional [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] (basis : Module.Basis J ℝ E) {n : ℕ}
    {A : E → E [⋀^Fin n]→L[ℝ] ℂ} {x : E} (hA : DifferentiableAt ℝ A x) :
    (extDeriv A x).toAlternatingMap =
      ∑ j : J, (wedge (covectorVolume (fun _ : Fin 1 => complexCoord basis j))
        (fderiv ℝ A x (basis j)).toAlternatingMap).domDomCongr (prependFinEquiv n) := by
  ext v
  simp only [alternating_sum_eval, wedge_one_eval basis, complexCoord_apply,
    ContinuousAlternatingMap.coe_toAlternatingMap]
  rw [extDeriv_apply hA, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have he : fderiv ℝ (fun y => A y (i.removeNth v)) x (v i) =
      fderiv ℝ A x (v i) (i.removeNth v) := by
    exact congrArg (fun L : E →L[ℝ] ℂ => L (v i))
      ((ContinuousAlternatingMap.apply ℝ E ℂ (i.removeNth v)).hasFDerivAt.comp x hA.hasFDerivAt).fderiv
  rw [he]
  conv_lhs => rw [← basis.sum_repr (v i)]
  simp only [map_sum, map_smul, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, Complex.real_smul, Finset.smul_sum, zsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  push_cast
  ring

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ContinuousWedgeDerivative -/
section
namespace OAI

open scoped BigOperators

namespace Mahler
variable {E J ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  [Fintype J] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [DecidableEq ι] in
lemma differentiableAt_formCoefficient [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [DecidableEq ι] {A : E → E [⋀^ι]→L[ℝ] ℂ} {x : E}
    (hA : DifferentiableAt ℝ A x) (v : ι → E) (c : ℂ) :
    DifferentiableAt ℝ (fun y => A y v / c) x := by
  simpa only [div_eq_mul_inv, Function.comp_def, ContinuousAlternatingMap.apply_apply] using
    ((ContinuousAlternatingMap.apply ℝ E ℂ v).differentiableAt.comp x hA).mul_const c⁻¹

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [DecidableEq ι] in
lemma fderiv_formCoefficient [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [DecidableEq ι] {A : E → E [⋀^ι]→L[ℝ] ℂ} {x : E}
    (hA : DifferentiableAt ℝ A x) (v : ι → E) (c : ℂ) (u : E) :
    fderiv ℝ (fun y => A y v / c) x u = fderiv ℝ A x u v / c := by
  have h := ((ContinuousAlternatingMap.apply ℝ E ℂ v).hasFDerivAt.comp x
    hA.hasFDerivAt).mul_const c⁻¹
  simpa only [div_eq_mul_inv, Function.comp_def, ContinuousAlternatingMap.apply_apply,
    _root_.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, mul_comm] using
    congrArg (fun L : E →L[ℝ] ℂ => L u) h.fderiv

lemma differentiableAt_basisContinuousWedge (basis : Module.Basis J ℝ E)
    {A : E → E [⋀^ι]→L[ℝ] ℂ} {B : E → E [⋀^κ]→L[ℝ] ℂ} {x : E}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    DifferentiableAt ℝ (fun y => basisContinuousWedge basis (A y) (B y)) x := by
  unfold basisContinuousWedge
  exact DifferentiableAt.fun_sum (fun q _ => DifferentiableAt.fun_sum (fun r _ =>
    ((differentiableAt_formCoefficient hA _ _).mul
      (differentiableAt_formCoefficient hB _ _)).smul_const _))

/-- The Frechet product rule for the continuous, actual shuffle wedge. -/
theorem fderiv_basisContinuousWedge (basis : Module.Basis J ℝ E)
    {A : E → E [⋀^ι]→L[ℝ] ℂ} {B : E → E [⋀^κ]→L[ℝ] ℂ} {x : E}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) (u : E) :
    fderiv ℝ (fun y => basisContinuousWedge basis (A y) (B y)) x u =
      basisContinuousWedge basis (fderiv ℝ A x u) (B x) +
      basisContinuousWedge basis (A x) (fderiv ℝ B x u) := by
  have hc (q : ι → J) (r : κ → J) :=
    ((differentiableAt_formCoefficient hA (basis ∘ q) ((Fintype.card ι).factorial : ℂ)).mul
      (differentiableAt_formCoefficient hB (basis ∘ r) ((Fintype.card κ).factorial : ℂ))).smul_const
        (continuousCovectorVolume (Sum.elim (complexCoord basis ∘ q) (complexCoord basis ∘ r)))
  simp only [Pi.mul_apply] at hc
  unfold basisContinuousWedge
  rw [fderiv_fun_sum (u := Finset.univ) (fun q _ =>
    DifferentiableAt.fun_sum (u := Finset.univ) (fun r _ => hc q r))]
  simp only [_root_.sum_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  rw [fderiv_fun_sum (u := Finset.univ) (fun r _ => hc q r)]
  simp only [_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro r hr
  have hm := (differentiableAt_formCoefficient hA (basis ∘ q) ((Fintype.card ι).factorial : ℂ)).mul
    (differentiableAt_formCoefficient hB (basis ∘ r) ((Fintype.card κ).factorial : ℂ))
  change DifferentiableAt ℝ (fun y =>
    (A y (basis ∘ q) / ((Fintype.card ι).factorial : ℂ)) *
    (B y (basis ∘ r) / ((Fintype.card κ).factorial : ℂ))) x at hm
  rw [fderiv_smul_const hm]
  rw [fderiv_fun_mul (differentiableAt_formCoefficient hA (basis ∘ q) ((Fintype.card ι).factorial : ℂ))
    (differentiableAt_formCoefficient hB (basis ∘ r) ((Fintype.card κ).factorial : ℂ))]
  simp only [ContinuousLinearMap.smulRight_apply, _root_.add_apply,
    _root_.smul_apply, fderiv_formCoefficient hA,
    fderiv_formCoefficient hB, smul_eq_mul, add_smul]
  rw [add_comm]
  congr 1 ; congr 1 ; ring

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ExteriorPower -/
section
namespace OAI

open scoped BigOperators

namespace Mahler

/-- The recursive wedge slots list each coordinate's real slot before its
imaginary slot. This equivalence records that interleaved order. -/
def pairSlotEquiv : (k : ℕ) → WedgePowerSlots k ≃ Fin k × Fin 2
  | 0 => by
    change Fin 0 ≃ Fin 0 × Fin 2
    exact Equiv.equivOfIsEmpty _ _
  | k+1 =>
    { toFun := Sum.elim (fun j => (0,j))
        (fun s => ((pairSlotEquiv k s).1.succ, (pairSlotEquiv k s).2))
      invFun := fun p => Fin.cases (Sum.inl p.2)
        (fun i => Sum.inr ((pairSlotEquiv k).symm (i,p.2))) p.1
      left_inv := by
        intro s
        cases s with
        | inl j => rfl
        | inr s =>
          change Sum.inr ((pairSlotEquiv k).symm (pairSlotEquiv k s)) = Sum.inr s
          rw [Equiv.symm_apply_apply]
      right_inv := by
        rintro ⟨i,j⟩
        refine Fin.cases ?_ (fun i => ?_) i
        · rfl
        · change ((pairSlotEquiv k ((pairSlotEquiv k).symm (i, j))).1.succ,
            (pairSlotEquiv k ((pairSlotEquiv k).symm (i, j))).2) = (i.succ, j)
          rw [Equiv.apply_symm_apply] }

variable {T : Type*} [AddCommGroup T] [Module ℝ T]

noncomputable def pairedCovectors {k : ℕ} (p : Fin k → Fin 2 → T →ₗ[ℝ] ℂ) :
    WedgePowerSlots k → T →ₗ[ℝ] ℂ :=
  fun s => p (pairSlotEquiv k s).1 (pairSlotEquiv k s).2

lemma pairedCovectors_succ {k : ℕ} (p : Fin (k+1) → Fin 2 → T →ₗ[ℝ] ℂ) :
    pairedCovectors p = Sum.elim (p 0) (pairedCovectors (fun i => p i.succ)) := by
  funext s
  cases s <;> rfl

/-- Expand the actual shuffle power as a sum of determinants of selected
covector pairs. This identity includes every term, also repeated selections. -/
theorem wedgePower_sum_pairs {J : Type*} [Fintype J]
    (p : J → Fin 2 → T →ₗ[ℝ] ℂ) (k : ℕ) :
    wedgePower (∑ j, covectorVolume (p j)) k =
      ∑ q : Fin k → J, covectorVolume (pairedCovectors (fun i => p (q i))) := by
  classical
  induction k with
  | zero =>
    ext v
    change (1 : ℂ) = (∑ q : Fin 0 → J, covectorVolume
      (pairedCovectors (fun index => p (q index)))) v
    simp only [Fintype.sum_unique]
    rw [covectorVolume_apply]
    let : IsEmpty (WedgePowerSlots 0) := inferInstanceAs (IsEmpty (Fin 0))
    exact Matrix.det_isEmpty.symm
  | succ k ih =>
    change wedge (∑ j, covectorVolume (p j)) (wedgePower (∑ j, covectorVolume (p j)) k) = _
    rw [ih, wedge_sum_left]
    simp_rw [wedge_sum_right, wedge_covectorVolume]
    simp_rw [pairedCovectors_succ]
    trans ∑ q : J × (Fin k → J), covectorVolume (Sum.elim (p q.1) (pairedCovectors (fun i => p (q.2 i))))
    · exact (Fintype.sum_prod_type (fun q : J × (Fin k → J) => covectorVolume (Sum.elim (p q.1) (pairedCovectors (fun i => p (q.2 i)))))).symm
    · apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k+1) => J))
      intro q
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
      rw [show wedgePowerSlotsDecidableEq (k+1) =
        (inferInstance : DecidableEq (Fin 2 ⊕ WedgePowerSlots k)) from Subsingleton.elim _ _]
      rfl

noncomputable def pairPermutation {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm (WedgePowerSlots k) :=
  (pairSlotEquiv k).symm.permCongr (Equiv.prodCongrLeft (fun _ : Fin 2 => σ))

lemma pairPermutation_sign {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign (pairPermutation σ) = 1 := by
  simp [pairPermutation, Equiv.Perm.sign_prodCongrLeft]

lemma pairedCovectors_perm {k : ℕ} (p : Fin k → Fin 2 → T →ₗ[ℝ] ℂ)
    (σ : Equiv.Perm (Fin k)) :
    pairedCovectors (fun i => p (σ i)) = pairedCovectors p ∘ pairPermutation σ := by
  funext s
  simp [pairedCovectors, pairPermutation, Equiv.prodCongrLeft]

lemma covectorVolume_pairs_perm {k : ℕ} (p : Fin k → Fin 2 → T →ₗ[ℝ] ℂ)
    (σ : Equiv.Perm (Fin k)) :
    covectorVolume (pairedCovectors (fun i => p (σ i))) = covectorVolume (pairedCovectors p) := by
  ext v
  rw [pairedCovectors_perm, covectorVolume_apply, covectorVolume_apply]
  change Matrix.det ((Matrix.of (fun row column => pairedCovectors p column (v row))).submatrix
    id (pairPermutation σ)) = _
  rw [Matrix.det_permute', pairPermutation_sign]
  simp only [Units.val_one, Int.cast_one, one_mul]

lemma covectorVolume_pairs_noninjective {k : ℕ} (p : Fin k → Fin 2 → T →ₗ[ℝ] ℂ)
    (q : Fin k → Fin k) (hq : ¬Function.Injective q) :
    covectorVolume (pairedCovectors (fun i => p (q i))) = 0 := by
  classical
  obtain ⟨i,j,hij,hne⟩ : ∃ i j, q i = q j ∧ i ≠ j := by
    simpa only [Function.Injective, not_forall, exists_prop] using hq
  ext v
  rw [covectorVolume_apply]
  apply Matrix.det_zero_of_column_eq
    (i := (pairSlotEquiv k).symm (i,0)) (j := (pairSlotEquiv k).symm (j,0))
  · intro h
    have h' := congrArg (fun s => (pairSlotEquiv k s).1) h
    exact hne (by simpa using h')
  · intro s
    simp [pairedCovectors, hij]

/-- The n-fold shuffle power of n simple two-forms is n! times their
interleaved covector volume. Repeated choices vanish; pair permutations have
positive sign. This yields the factorial in the normalization. -/
theorem wedgePower_sum_pairs_top (k : ℕ) (p : Fin k → Fin 2 → T →ₗ[ℝ] ℂ) :
    wedgePower (∑ j, covectorVolume (p j)) k =
      (k.factorial : ℂ) • covectorVolume (pairedCovectors p) := by
  classical
  rw [wedgePower_sum_pairs]
  calc
    (∑ q : Fin k → Fin k, covectorVolume (pairedCovectors (fun i => p (q i)))) =
        ∑ q : Fin k → Fin k with Function.Bijective q,
          covectorVolume (pairedCovectors (fun i => p (q i))) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) (fun q _ hq => ?_)).symm
      apply covectorVolume_pairs_noninjective p q
      intro hi
      exact hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, Finite.surjective_of_injective hi⟩)
    _ = ∑ σ : Equiv.Perm (Fin k), covectorVolume (pairedCovectors (fun i => p (σ i))) :=
      Finset.sum_bij (fun q h => Equiv.ofBijective q (Finset.mem_filter.1 h).2)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => by injection h)
        (fun b _ => ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.bijective⟩,
          Equiv.coe_fn_injective rfl⟩) (fun _ _ => rfl)
    _ = (k.factorial : ℂ) • covectorVolume (pairedCovectors p) := by
      simp only [covectorVolume_pairs_perm, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin]
      exact (Nat.cast_smul_eq_nsmul ℂ k.factorial _).symm

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.MassTarget -/
section
namespace OAI

open Complex MeasureTheory Filter
open scoped BigOperators Topology ENNReal
namespace Mahler

abbrev ComplexEuclidean (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- The hypotheses for the isolated-zero mass inequality.
This structure records hypotheses; it does not assert the inequality. -/
structure MassHypotheses (n N m : ℕ) (U : Set (ComplexEuclidean n))
    (f : Fin N → ComplexEuclidean n → ℂ)
    (G : Fin N → MvPolynomial (Fin n) ℂ) : Prop where
  dimension_pos : 1 ≤ n
  degree_pos : 1 ≤ m
  open_domain : IsOpen U
  zero_mem : (0 : ComplexEuclidean n) ∈ U
  holomorphic : ∀ j, DifferentiableOn ℂ (f j) U
  isolated_zero : ∀ z ∈ U, (∀ j, f j z = 0) ↔ z = 0
  homogeneous : ∀ j, (G j).IsHomogeneous m
  leading_nonzero : ∀ z : ComplexEuclidean n, z ≠ 0 →
    ∃ j, MvPolynomial.eval (fun i => z i) (G j) ≠ 0
  taylor_remainder : Asymptotics.IsBigO (𝓝[≠] (0 : ComplexEuclidean n))
    (fun z => (WithLp.toLp 2 (fun j => f j z - MvPolynomial.eval (fun i => z i) (G j)) :
      ComplexEuclidean N)) (fun z => ‖z‖ ^ (m + 1))
  compact_sublevels : ∀ R : ℝ, 0 < R → R < 1 →
    IsCompact (closure (U ∩ {z | tau f z < R})) ∧
      closure (U ∩ {z | tau f z < R}) ⊆ U

/-- The density n! det(tau_{z_k bar z_l}) for the complex Hessian convention. -/
noncomputable def massDensity {n N : ℕ} (f : Fin N → ComplexEuclidean n → ℂ)
    (z : ComplexEuclidean n) : ℝ :=
  (n.factorial : ℝ) * (sourceHessian (energy f) z
    (fun i => EuclideanSpace.single i (1 : ℂ))).det.re

/-- The extended nonnegative integral allows infinite mass.
This definition does not assert its equality to an exterior-form integral. -/
noncomputable def massIntegral {n N : ℕ} (U : Set (ComplexEuclidean n))
    (f : Fin N → ComplexEuclidean n → ℂ) : ℝ≥0∞ :=
  ∫⁻ z in U ∩ {z | tau f z < 1}, ENNReal.ofReal (massDensity f z)

def MassBoundTarget : Prop :=
  ∀ (n N m : ℕ) (U : Set (ComplexEuclidean n))
    (f : Fin N → ComplexEuclidean n → ℂ) (G : Fin N → MvPolynomial (Fin n) ℂ),
    MassHypotheses n N m U f G →
      ENNReal.ofReal ((Real.pi * (m : ℝ)) ^ n) ≤ massIntegral U f

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SourceHomogeneous -/
section
namespace OAI

open Complex
open scoped BigOperators Topology

namespace Mahler

/-- Conversion from the polynomial homogeneity predicate to
its scaling equation; no functional homogeneity assumption is added. -/
lemma eval_homogeneous_scale {σ : Type*} {p : MvPolynomial σ ℂ} {m : ℕ}
    (hp : p.IsHomogeneous m) (z : σ → ℂ) (c : ℂ) :
    MvPolynomial.eval (fun i => c * z i) p = c ^ m * MvPolynomial.eval z p := by
  classical
  simp only [MvPolynomial.eval_eq]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hp.degree_eq_sum_deg_support hd]
  ring

noncomputable def polynomialMap {n N : ℕ} (G : Fin N → MvPolynomial (Fin n) ℂ)
    (j : Fin N) (z : ComplexEuclidean n) : ℂ := MvPolynomial.eval (fun i => z i) (G j)

lemma polynomialMap_differentiable {n N : ℕ} (G : Fin N → MvPolynomial (Fin n) ℂ) :
    ∀ j, Differentiable ℂ (polynomialMap G j) := by
  intro j x
  have ha : AnalyticAt ℂ (fun z : ComplexEuclidean n =>
      MvPolynomial.eval (fun i => z i) (G j)) x :=
    AnalyticAt.aeval_mvPolynomial
      (fun i : Fin n => (EuclideanSpace.proj (𝕜 := ℂ) i).analyticAt x) (G j)
  exact ha.differentiableAt

lemma polynomialMap_homogeneous {n N m : ℕ} {G : Fin N → MvPolynomial (Fin n) ℂ}
    (hG : ∀ j, (G j).IsHomogeneous m) :
    ∀ j (z : ComplexEuclidean n) (c : ℂ),
      polynomialMap G j (c • z) = c ^ m * polynomialMap G j z := by
  intro j z c
  exact eval_homogeneous_scale (hG j) (fun i => z i) c

lemma tau_pos_of_component_ne_zero {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ι → E → ℂ} {x : E} (hf : ∃ j, f j x ≠ 0) : 0 < tau f x := by
  obtain ⟨j, hj⟩ := hf
  apply lt_of_lt_of_le (Complex.normSq_pos.mpr hj)
  exact Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (f k x)) (Finset.mem_univ j)

/-- The original mass hypotheses imply horizontality of the actual homogeneous
exterior derivative at every nonzero point. -/
theorem MassHypotheses.homogeneous_extDeriv_horizontal {n N m : ℕ}
    {U : Set (ComplexEuclidean n)} {f : Fin N → ComplexEuclidean n → ℂ}
    {G : Fin N → MvPolynomial (Fin n) ℂ} (h : MassHypotheses n N m U f G)
    {z : ComplexEuclidean n} (hz : z ≠ 0) (v : ComplexEuclidean n) :
    extDeriv (oneForm (dcLinear (logTau (polynomialMap G)))) z ![I • z, v] = 0 :=
  Mahler.homogeneous_extDeriv_horizontal (polynomialMap_differentiable G)
    (tau_pos_of_component_ne_zero (f := polynomialMap G) (x := z) (h.leading_nonzero z hz))
    (polynomialMap_homogeneous h.homogeneous) v

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.HomogeneousDeformation -/
section
namespace OAI

open Complex
open scoped Topology

namespace Mahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The deformation beta, represented as a real-linear one-form. -/
noncomputable def betaLinear (f : ι → E → ℂ) (g : κ → E → ℂ) (m : ℕ)
    (x : E) : E →L[ℝ] ℂ := dcLinear (logTau f) x - (m : ℝ) • dcLinear (logTau g) x

/-- The actual one-form alpha_t = m alpha_0 + t beta. -/
noncomputable def alphaPath (f : ι → E → ℂ) (g : κ → E → ℂ) (m : ℕ)
    (t : ℝ) (x : E) : E →L[ℝ] ℂ :=
  (m : ℝ) • dcLinear (logTau g) x + t • betaLinear f g m x

omit [FiniteDimensional ℂ E] in
lemma betaLinear_circle [FiniteDimensional ℂ E] {f : ι → E → ℂ} {g : κ → E → ℂ} {x : E} {m : ℕ}
    (hf : ∀ j, DifferentiableAt ℂ (f j) x) (htf : 0 < tau f x)
    (hfg : ∀ j (c : ℂ), f j (c • x) = c^m * f j x)
    (hg : ∀ j, DifferentiableAt ℂ (g j) x) (htg : 0 < tau g x)
    (hgg : ∀ j (c : ℂ), g j (c • x) = c^1 * g j x) :
    betaLinear f g m x (I • x) = 0 := by
  simp only [betaLinear, _root_.sub_apply, _root_.smul_apply,
    dcLinear_apply, homogeneous_dc_circle hf htf hfg, homogeneous_dc_circle hg htg hgg]
  simp [Complex.real_smul, div_eq_mul_inv]

omit [FiniteDimensional ℂ E] in
/-- The bundled beta is exactly d^c(log T - m log |z|^2)
when g is the coordinate map. -/
lemma betaLinear_eq_dc [FiniteDimensional ℂ E] {f : ι → E → ℂ} {g : κ → E → ℂ} {x : E} {m : ℕ}
    (hf : ∀ j, DifferentiableAt ℂ (f j) x) (htf : 0 < tau f x)
    (hg : ∀ j, DifferentiableAt ℂ (g j) x) (htg : 0 < tau g x) (v : E) :
    betaLinear f g m x v = dc (fun y => logTau f y - (m : ℂ) * logTau g y) x v := by
  have hg' : DifferentiableAt ℝ (fun y => (m : ℂ) * logTau g y) x :=
    (differentiableAt_const (m : ℂ)).mul (differentiable_logTau hg htg)
  rw [dc_sub (differentiable_logTau hf htf) hg',
    dc_const_mul _ (differentiable_logTau hg htg)]
  simp [betaLinear, Complex.real_smul]

lemma alphaPath_circle {f : ι → E → ℂ} {g : κ → E → ℂ} {x : E} {m : ℕ}
    (hf : ∀ j, DifferentiableAt ℂ (f j) x) (htf : 0 < tau f x)
    (hfg : ∀ j (c : ℂ), f j (c • x) = c^m * f j x)
    (hg : ∀ j, DifferentiableAt ℂ (g j) x) (htg : 0 < tau g x)
    (hgg : ∀ j (c : ℂ), g j (c • x) = c^1 * g j x) (t : ℝ) :
    alphaPath f g m t x (I • x) = (m : ℂ) / 2 := by
  simp only [alphaPath, _root_.add_apply, _root_.smul_apply,
    betaLinear_circle hf htf hfg hg htg hgg, smul_zero, add_zero, dcLinear_apply,
    homogeneous_dc_circle hg htg hgg]
  simp [Complex.real_smul, div_eq_mul_inv]

omit [FiniteDimensional ℂ E] in
lemma homogeneous_dcLinear_rotation [FiniteDimensional ℂ E] {f : ι → E → ℂ} {x : E} {m : ℕ}
    (hf : ∀ j, Differentiable ℂ (f j)) (ht : 0 < tau f x)
    (hh : ∀ j (y : E) (c : ℂ), f j (c • y) = c^m * f j y)
    {c : ℂ} (hc : normSq c = 1) (v : E) :
    dcLinear (logTau f) (c • x) (c • v) = dcLinear (logTau f) x v := by
  apply dcLinear_rotation
  · apply differentiable_logTau (fun j => (hf j).differentiableAt)
    simpa [tau_homogeneous (fun j c => hh j x c), hc] using ht
  · intro y
    exact logTau_circle_invariant (fun j c => hh j y c) hc

omit [FiniteDimensional ℂ E] in
lemma tau_continuousAt [FiniteDimensional ℂ E] {f : ι → E → ℂ} {x : E}
    (hf : ∀ j, DifferentiableAt ℂ (f j) x) : ContinuousAt (tau f) x := by
  have h := Complex.continuous_re.continuousAt.comp (differentiable_energy hf).continuousAt
  simpa only [Function.comp_def, energy_eq_tau, Complex.ofReal_re] using h

/-- Circle horizontality for the actual whole deformation, for every real t.
The only regularity hypotheses are first-order holomorphicity. -/
theorem alphaPath_extDeriv_horizontal {f : ι → E → ℂ} {g : κ → E → ℂ}
    {x : E} {m : ℕ}
    (hf : ∀ j, Differentiable ℂ (f j)) (htf : 0 < tau f x)
    (hfg : ∀ j (y : E) (c : ℂ), f j (c • y) = c^m * f j y)
    (hg : ∀ j, Differentiable ℂ (g j)) (htg : 0 < tau g x)
    (hgg : ∀ j (y : E) (c : ℂ), g j (c • y) = c^1 * g j y)
    (t : ℝ) (v : E) :
    extDeriv (oneForm (alphaPath f g m t)) x ![I • x, v] = 0 := by
  have hdf := differentiableAt_dcLinear (contDiffAt_logTau_of_open isOpen_univ
    (Set.mem_univ x) (fun j => (hf j).differentiableOn) htf)
  have hdg := differentiableAt_dcLinear (contDiffAt_logTau_of_open isOpen_univ
    (Set.mem_univ x) (fun j => (hg j).differentiableOn) htg)
  apply extDeriv_circle_horizontal (q := (m : ℂ) / 2)
    ((hdg.const_smul (m : ℝ)).add ((hdf.sub (hdg.const_smul (m : ℝ))).const_smul t))
  · intro s w
    have hc : normSq (circleMap 0 1 s) = 1 := by rw [Complex.normSq_eq_norm_sq]; simp
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, _root_.add_apply,
      _root_.sub_apply, _root_.smul_apply]
    rw [homogeneous_dcLinear_rotation hf htf hfg hc,
      homogeneous_dcLinear_rotation hg htg hgg hc]
  · have hcf := tau_continuousAt (x := x) (fun j => (hf j).differentiableAt)
    have hcg := tau_continuousAt (x := x) (fun j => (hg j).differentiableAt)
    filter_upwards [hcf.eventually (lt_mem_nhds htf), hcg.eventually (lt_mem_nhds htg)] with y hyf hyg
    exact alphaPath_circle (fun j => (hf j).differentiableAt) hyf (fun j c => hfg j y c)
      (fun j => (hg j).differentiableAt) hyg (fun j c => hgg j y c) t

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SphereForms -/
section
namespace OAI

open Complex
open scoped BigOperators

namespace Mahler

noncomputable def coordinateMap (n : ℕ) (j : Fin n) (z : ComplexEuclidean n) : ℂ := z j

lemma coordinateMap_differentiable (n : ℕ) : ∀ j, Differentiable ℂ (coordinateMap n j) :=
  fun j => (EuclideanSpace.proj (𝕜 := ℂ) j).differentiable

lemma coordinateMap_homogeneous (n : ℕ) : ∀ j (z : ComplexEuclidean n) (c : ℂ),
    coordinateMap n j (c • z) = c^1 * coordinateMap n j z := by
  intros
  simp [coordinateMap]

lemma coordinateMap_tau_pos {n : ℕ} {z : ComplexEuclidean n} (hz : z ≠ 0) :
    0 < tau (coordinateMap n) z := by
  apply tau_pos_of_component_ne_zero
  by_contra h
  push Not at h
  apply hz
  ext i
  exact h i

/-- The tangent hyperplane of a Euclidean sphere, with its usual real metric. -/
noncomputable def sphereTangent {n : ℕ} (z : ComplexEuclidean n) : Submodule ℝ (ComplexEuclidean n) :=
  (ℝ ∙ z)ᗮ

lemma circle_mem_sphereTangent {n : ℕ} (z : ComplexEuclidean n) : I • z ∈ sphereTangent z := by
  rw [sphereTangent, Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro i hi
  exact real_inner_I_smul_self ℂ (z i)

noncomputable def circleTangent {n : ℕ} (z : ComplexEuclidean n) : sphereTangent z :=
  ⟨I • z, circle_mem_sphereTangent z⟩

lemma circleTangent_ne_zero {n : ℕ} {z : ComplexEuclidean n} (hz : z ≠ 0) :
    circleTangent z ≠ 0 := by
  intro h
  have he : I • z = 0 := congrArg Subtype.val h
  exact (smul_eq_zero.mp he).elim I_ne_zero hz

lemma sphereTangent_finrank {n : ℕ} (hn : 1 ≤ n) {z : ComplexEuclidean n} (hz : z ≠ 0) :
    Module.finrank ℝ (sphereTangent z) = 2 * (n - 1) + 1 := by
  have hd : Module.finrank ℝ (ComplexEuclidean n) = 2 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (ComplexEuclidean n)]
    simp [ComplexEuclidean, Complex.finrank_real_complex]
  let : Fact (Module.finrank ℝ (ComplexEuclidean n) = (2 * (n - 1) + 1) + 1) :=
    ⟨by rw [hd]; omega⟩
  exact Submodule.finrank_orthogonal_span_singleton hz

lemma horizontal_twoForm {T : Type*} [AddCommGroup T] [Module ℝ T]
    {a : T [⋀^Fin 2]→ₗ[ℝ] ℂ} {V : T} (ha : ∀ w, a ![V, w] = 0) : Horizontal a V := by
  intro v i hi
  fin_cases i
  · have he : v = ![V, v 1] := by ext i; fin_cases i <;> simp_all
    rw [he, ha]
  · have he : v = ![v 0, V] := by ext i; fin_cases i <;> simp_all
    have hs := a.map_swap ![V, v 0] (i := 0) (j := 1) (by decide)
    have he' : ![V, v 0] ∘ Equiv.swap (0 : Fin 2) 1 = ![v 0, V] := by
      ext i; fin_cases i <;> simp
    rw [he', ha, neg_zero] at hs
    rw [he, hs]

noncomputable def tangentForm {n : ℕ} {ι : Type*} (z : ComplexEuclidean n)
    (a : ComplexEuclidean n [⋀^ι]→ₗ[ℝ] ℂ) : sphereTangent z [⋀^ι]→ₗ[ℝ] ℂ :=
  a.compLinearMap (sphereTangent z).subtype

lemma Horizontal.tangentForm {n : ℕ} {ι : Type*} {z : ComplexEuclidean n}
    {a : ComplexEuclidean n [⋀^ι]→ₗ[ℝ] ℂ} (ha : Horizontal a (I • z)) :
    Horizontal (tangentForm z a) (circleTangent z) := by
  intro v i hi
  apply ha (fun i => (v i : ComplexEuclidean n)) i
  exact congrArg Subtype.val hi

/-- The top-degree deformation term vanishes on every sphere tangent
space under the polynomial hypotheses. -/
theorem MassHypotheses.sphere_beta_wedge_power_zero {n N m : ℕ}
    {U : Set (ComplexEuclidean n)} {f : Fin N → ComplexEuclidean n → ℂ}
    {G : Fin N → MvPolynomial (Fin n) ℂ} (h : MassHypotheses n N m U f G)
    {z : ComplexEuclidean n} (hz : z ≠ 0) (t : ℝ) :
    wedge
      (tangentForm z (oneForm (betaLinear (polynomialMap G) (coordinateMap n) m) z).toAlternatingMap)
      (wedgePower (tangentForm z
        (extDeriv (oneForm (alphaPath (polynomialMap G) (coordinateMap n) m t)) z).toAlternatingMap)
        (n - 1)) = 0 := by
  have hfG := polynomialMap_differentiable G
  have htG := tau_pos_of_component_ne_zero (f := polynomialMap G) (x := z) (h.leading_nonzero z hz)
  have hhG := polynomialMap_homogeneous h.homogeneous
  apply beta_wedge_power_eq_zero (n - 1) (sphereTangent_finrank h.dimension_pos hz)
    (circleTangent_ne_zero hz)
  · apply Horizontal.tangentForm
    intro v i hi
    have hi0 : i = 0 := Subsingleton.elim _ _
    subst i
    change betaLinear (polynomialMap G) (coordinateMap n) m z (v 0) = 0
    rw [hi]
    exact betaLinear_circle (fun j => (hfG j).differentiableAt) htG (fun j c => hhG j z c)
      (fun j => (coordinateMap_differentiable n j).differentiableAt) (coordinateMap_tau_pos hz)
      (fun j c => coordinateMap_homogeneous n j z c)
  · apply Horizontal.tangentForm
    apply horizontal_twoForm
    intro v
    exact alphaPath_extDeriv_horizontal hfG htG hhG (coordinateMap_differentiable n)
      (coordinateMap_tau_pos hz) (coordinateMap_homogeneous n) t v

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.NormSquareForm -/
section
namespace OAI

open Complex
open scoped BigOperators

namespace Mahler

noncomputable def normEnergy (n : ℕ) (z : ComplexEuclidean n) : ℂ := (‖z‖ ^ 2 : ℝ)

lemma normEnergy_contDiff (n : ℕ) : ContDiff ℝ 2 (normEnergy n) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_id.norm_sq (𝕜 := ℝ))

/-- The actual d^c of the Euclidean squared norm. -/
lemma dc_normEnergy {n : ℕ} (x v : ComplexEuclidean n) :
    dc (normEnergy n) x v = (-1 / 2 : ℂ) * (inner ℝ x (I • v) : ℂ) := by
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  change HasFDerivAt (normEnergy n) _ x at hd
  rw [dc, hd.fderiv]
  simp
  ring

lemma real_inner_complexStructure_swap {n : ℕ} (v w : ComplexEuclidean n) :
    inner ℝ w (I • v) = -inner ℝ v (I • w) := by
  simp only [PiLp.inner_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Complex.inner, Complex.mul_re, Complex.mul_im]
  ring

/-- The exterior normalization dd^c |z|^2 is the
standard symplectic two-form, with positive dx_k wedge dy_k orientation. -/
theorem extDeriv_dc_normEnergy {n : ℕ} (x v w : ComplexEuclidean n) :
    extDeriv (oneForm (dcLinear (normEnergy n))) x ![v, w] =
      ((∑ j : Fin n, ((v j).re * (w j).im - (v j).im * (w j).re) : ℝ) : ℂ) := by
  rw [extDeriv_oneForm (differentiableAt_dcLinear (normEnergy_contDiff n).contDiffAt)]
  have hd (a b : ComplexEuclidean n) :
      fderiv ℝ (fun y => dcLinear (normEnergy n) y a) x b =
        (-1 / 2 : ℂ) * (inner ℝ b (I • a) : ℂ) := by
    have he : (fun y => dcLinear (normEnergy n) y a) =
        (fun y => (-1 / 2 : ℂ) * (inner ℝ (I • a) y : ℂ)) := by
      funext y
      rw [dcLinear_apply, dc_normEnergy, real_inner_comm]
    rw [he]
    have hh := ((Complex.ofRealCLM.comp (innerSL ℝ (I • a))).hasFDerivAt (x := x)).const_mul (-1 / 2 : ℂ)
    change HasFDerivAt (fun y => (-1 / 2 : ℂ) * (inner ℝ (I • a) y : ℂ)) _ x at hh
    rw [hh.fderiv]
    simp [real_inner_comm]
  rw [hd, hd, real_inner_complexStructure_swap v w, Complex.ofReal_neg]
  have he : -(inner ℝ v (I • w)) = ∑ j : Fin n, ((v j).re * (w j).im - (v j).im * (w j).re) := by
    simp only [PiLp.inner_apply, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp [Complex.inner, Complex.mul_re, Complex.mul_im]
    ring
  rw [← he, Complex.ofReal_neg]
  ring

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.NormExteriorPower -/
section
namespace OAI

open Complex
open scoped BigOperators

namespace Mahler

lemma alternatingMap_sum_apply {T : Type*} [AddCommGroup T] [Module ℝ T]
    {ι J : Type*} (s : Finset J) (a : J → T [⋀^ι]→ₗ[ℝ] ℂ) (v : ι → T) :
    (∑ j ∈ s, a j) v = ∑ j ∈ s, a j v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    change a j v + (∑ i ∈ s, a i) v = _
    rw [ih]

noncomputable def realCoordinate {n : ℕ} (j : Fin n) : ComplexEuclidean n →ₗ[ℝ] ℂ :=
  (Complex.ofRealCLM.comp (Complex.reCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ))).toLinearMap
noncomputable def imagCoordinate {n : ℕ} (j : Fin n) : ComplexEuclidean n →ₗ[ℝ] ℂ :=
  (Complex.ofRealCLM.comp (Complex.imCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ))).toLinearMap

@[simp] lemma realCoordinate_apply {n : ℕ} (j : Fin n) (v : ComplexEuclidean n) :
    realCoordinate j v = ((v j).re : ℂ) := rfl
@[simp] lemma imagCoordinate_apply {n : ℕ} (j : Fin n) (v : ComplexEuclidean n) :
    imagCoordinate j v = ((v j).im : ℂ) := rfl

noncomputable def coordinatePair {n : ℕ} (j : Fin n) : Fin 2 → ComplexEuclidean n →ₗ[ℝ] ℂ :=
  ![realCoordinate j, imagCoordinate j]

/-- The actual positive coordinate volume form, ordered dx_1,dy_1,... . -/
noncomputable def interleavedVolume (n : ℕ) :
    ComplexEuclidean n [⋀^WedgePowerSlots n]→ₗ[ℝ] ℂ :=
  covectorVolume (pairedCovectors (coordinatePair (n := n)))

lemma extDeriv_normEnergy_covectors {n : ℕ} (x : ComplexEuclidean n) :
    (extDeriv (oneForm (dcLinear (normEnergy n))) x).toAlternatingMap =
      ∑ j : Fin n, covectorVolume (coordinatePair j) := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [alternatingMap_sum_apply]
  change extDeriv (oneForm (dcLinear (normEnergy n))) x v = _
  rw [hv, extDeriv_dc_normEnergy]
  simp only [covectorVolume_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro coordinate hcoordinate
  simp only [Matrix.det_fin_two, Matrix.of_apply, coordinatePair,
    Matrix.cons_val_zero, Matrix.cons_val_one, realCoordinate_apply, imagCoordinate_apply,
    Complex.ofReal_sub, Complex.ofReal_mul]

/-- Full squared-norm exterior normalization, in arbitrary dimension, for the
actual exterior derivative and standard shuffle powers. -/
theorem extDeriv_normEnergy_top (n : ℕ) (x : ComplexEuclidean n) :
    wedgePower (extDeriv (oneForm (dcLinear (normEnergy n))) x).toAlternatingMap n =
      (n.factorial : ℂ) • interleavedVolume n := by
  rw [extDeriv_normEnergy_covectors, wedgePower_sum_pairs_top]
  rfl

/-- The positively ordered real coordinate basis, using the same recursive
slots as the exterior power. -/
noncomputable def interleavedBasis {n : ℕ} (s : WedgePowerSlots n) : ComplexEuclidean n :=
  EuclideanSpace.single (pairSlotEquiv n s).1 (if (pairSlotEquiv n s).2 = 0 then 1 else I)

/-- The normalization is positive on dx_1,dy_1,..., not just determined up
to an unspecified orientation sign. -/
theorem interleavedVolume_basis (n : ℕ) : interleavedVolume n interleavedBasis = 1 := by
  rw [interleavedVolume, covectorVolume_apply]
  have hm : Matrix.of (fun a b : WedgePowerSlots n =>
      pairedCovectors (coordinatePair (n := n)) b (interleavedBasis a)) =
      (1 : Matrix (WedgePowerSlots n) (WedgePowerSlots n) ℂ) := by
    ext a b
    obtain ⟨i,α,ha⟩ : ∃ i α, pairSlotEquiv n a = (i,α) := ⟨_,_,rfl⟩
    obtain ⟨j,β,hb⟩ : ∃ j β, pairSlotEquiv n b = (j,β) := ⟨_,_,rfl⟩
    have hab : a = b ↔ i = j ∧ α = β := by
      rw [← (pairSlotEquiv n).injective.eq_iff, ha, hb, Prod.mk.injEq]
    fin_cases α <;> fin_cases β <;>
      simp [pairedCovectors, interleavedBasis, ha, hb, coordinatePair,
        Matrix.of_apply, Matrix.one_apply, hab, eq_comm] <;> split_ifs <;> simp_all
  rw [hm, Matrix.det_one]

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SphereNormalization -/
section
namespace OAI

open MeasureTheory Metric
open scoped BigOperators
namespace Mahler

lemma complexEuclidean_finrank_real (n : ℕ) :
    Module.finrank ℝ (ComplexEuclidean n) = 2 * n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (ComplexEuclidean n)]
  simp [ComplexEuclidean, Complex.finrank_real_complex]

/-- The concrete area measure induced by Euclidean volume on the unit sphere. -/
noncomputable def sphereArea (n : ℕ) : Measure (sphere (0 : ComplexEuclidean n) 1) :=
  (volume : Measure (ComplexEuclidean n)).toSphere

/-- The numerical integral for sphere normalization. This does not
assume equality of the constant density and the reference exterior form. -/
theorem reference_sphere_density_integral (n : ℕ) (hn : 1 ≤ n) :
    (∫ _z : sphere (0 : ComplexEuclidean n) 1,
      ((n - 1).factorial : ℝ) / 2 ∂sphereArea n) = Real.pi ^ n := by
  have hdim := complexEuclidean_finrank_real n
  have : Nontrivial (ComplexEuclidean n) :=
    Module.nontrivial_of_finrank_pos (by rw [hdim]; omega)
  have hv : (volume : Measure (ComplexEuclidean n)).real (ball 0 1) =
      Real.pi ^ n / (n.factorial : ℝ) := by
    rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even hdim]
    simp
    positivity
  rw [integral_const, sphereArea, Measure.toSphere_real_apply_univ, hdim, hv, smul_eq_mul]
  have hn' : n = (n - 1) + 1 := by omega
  have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    conv_lhs => rw [hn', Nat.factorial_succ]
    push_cast
    congr 1
    exact_mod_cast hn'.symm
  rw [hfac]
  have hnn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hfn : ((n - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - 1)
  push_cast
  field_simp

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.OrientedSphereDensity -/
section
namespace OAI

open scoped BigOperators
open MeasureTheory Metric

namespace Mahler

section Cofactors
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d : ℕ}

/-- Outward surface coefficient in an ambient orthonormal frame. Division by
`Ω b` fixes the orientation to the specified ambient volume form. At a unit
normal x this is the cofactor formula for the restriction of B to x-perp. -/
noncomputable def orientedDensity (b : OrthonormalBasis (Fin (d+1)) ℝ E)
    (Ω : E [⋀^Fin (d+1)]→ₗ[ℝ] ℂ) (B : E [⋀^Fin d]→ₗ[ℝ] ℂ) (x : E) : ℂ :=
  (∑ i : Fin (d+1), (b.repr x i : ℂ) * (-1 : ℂ)^i.val * B (i.removeNth b)) / Ω b

lemma volume_update_basis (b : OrthonormalBasis (Fin (d+1)) ℝ E)
    (Ω : E [⋀^Fin (d+1)]→ₗ[ℝ] ℂ) (x : E) (i : Fin (d+1)) :
    Ω (Function.update b i x) = (b.repr x i : ℂ) * Ω b := by
  classical
  nth_rw 1 [← b.sum_repr x]
  rw [Ω.map_update_sum, Finset.sum_eq_single i]
  · rw [Ω.map_update_smul, Function.update_eq_self]
    rfl
  · intro j hj hji
    rw [Ω.map_update_smul, Ω.map_update_self _ hji.symm, smul_zero]
  · simp

lemma volume_cons_remove (b : OrthonormalBasis (Fin (d+1)) ℝ E)
    (Ω : E [⋀^Fin (d+1)]→ₗ[ℝ] ℂ) (x : E) (i : Fin (d+1)) :
    Ω (Matrix.vecCons x (i.removeNth b)) =
      (-1 : ℂ)^i.val * (b.repr x i : ℂ) * Ω b := by
  have h := Ω.neg_one_pow_smul_map_insertNth i x (i.removeNth b)
  rw [Fin.insertNth_removeNth, volume_update_basis] at h
  rw [← h]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  ring

/-- The cofactor density of contraction of ambient volume by the outward
radial vector is exactly norm squared, with positive sign. -/
theorem orientedDensity_contraction (b : OrthonormalBasis (Fin (d+1)) ℝ E)
    (Ω : E [⋀^Fin (d+1)]→ₗ[ℝ] ℂ) (hΩ : Ω b ≠ 0) (x : E) :
    orientedDensity b Ω (Ω.curryLeft x) x = (‖x‖^2 : ℝ) := by
  unfold orientedDensity
  have hs : (∑ i : Fin (d+1), (b.repr x i : ℂ) * (-1 : ℂ)^i.val *
      Ω.curryLeft x (i.removeNth b)) =
      (∑ i : Fin (d+1), ((b.repr x i)^2 : ℝ)) * Ω b := by
    rw [Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [AlternatingMap.curryLeft_apply_apply, volume_cons_remove]
    have hsign : (-1 : ℂ)^i.val * (-1 : ℂ)^i.val = 1 := by
      rw [← mul_pow]; norm_num
    push_cast
    linear_combination (b.repr x i : ℂ)^2 * Ω b * hsign
  rw [hs, mul_div_cancel_right₀ _ hΩ]
  congr 1
  have hn := EuclideanSpace.norm_sq_eq (b.repr x)
  simpa only [LinearIsometryEquiv.norm_map, Real.norm_eq_abs, sq_abs] using hn.symm

lemma orientedDensity_smul (b : OrthonormalBasis (Fin (d+1)) ℝ E)
    (Ω : E [⋀^Fin (d+1)]→ₗ[ℝ] ℂ) (B : E [⋀^Fin d]→ₗ[ℝ] ℂ) (x : E) (c : ℂ) :
    orientedDensity b Ω (c • B) x = c * orientedDensity b Ω B x := by
  unfold orientedDensity
  simp only [AlternatingMap.smul_apply, smul_eq_mul]
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Exterior multiplication by the normal covector, expressed by the
standard alternating sum. It is used only to verify the surface density. -/
noncomputable def normalWedge (x : E) (B : E [⋀^Fin d]→ₗ[ℝ] ℂ) :
    E [⋀^Fin (d+1)]→ₗ[ℝ] ℂ :=
  AlternatingMap.alternatizeUncurryFin ((innerSL ℝ x).toLinearMap.smulRight B)

lemma normalWedge_basis (b : OrthonormalBasis (Fin (d+1)) ℝ E)
    (B : E [⋀^Fin d]→ₗ[ℝ] ℂ) (x : E) :
    normalWedge x B b =
      ∑ i : Fin (d+1), (b.repr x i : ℂ) * (-1 : ℂ)^i.val * B (i.removeNth b) := by
  rw [normalWedge, AlternatingMap.alternatizeUncurryFin_apply]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [LinearMap.smulRight_apply, AlternatingMap.smul_apply,
    ContinuousLinearMap.coe_coe, innerSL_apply_apply, OrthonormalBasis.repr_apply_apply,
    real_inner_comm x (b i), Complex.real_smul, zsmul_eq_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  ring

lemma orientedDensity_eq_normalWedge (b : OrthonormalBasis (Fin (d+1)) ℝ E)
    (Ω : E [⋀^Fin (d+1)]→ₗ[ℝ] ℂ) (B : E [⋀^Fin d]→ₗ[ℝ] ℂ) (x : E) :
    orientedDensity b Ω B x = normalWedge x B b / Ω b := by
  rw [normalWedge_basis]; rfl

/-- On a unit sphere, the normal wedge evaluates on outward normal followed
by tangent vectors as exactly the boundary form. This checks the sign and
shows which surface restriction the cofactor formula represents. -/
theorem normalWedge_outward_tangent (B : E [⋀^Fin d]→ₗ[ℝ] ℂ) {x : E}
    (hx : ‖x‖ = 1) (v : Fin d → E) (hv : ∀ i, inner ℝ x (v i) = 0) :
    normalWedge x B (Matrix.vecCons x v) = B v := by
  rw [normalWedge, AlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ]
  have hzero : (∑ i : Fin d, (-1 : ℤ)^i.succ.val •
      ((innerSL ℝ x).toLinearMap.smulRight B) (Matrix.vecCons x v i.succ)
        (i.succ.removeNth (Matrix.vecCons x v))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [Matrix.vecCons, LinearMap.smulRight_apply, hv i]
  rw [hzero]
  simp [LinearMap.smulRight_apply, hx, Matrix.vecCons]

lemma topForm_ext_on_basis (b : Module.Basis (Fin (d+1)) ℝ E)
    {A C : E [⋀^Fin (d+1)]→ₗ[ℝ] ℂ} (h : A b = C b) : A = C := by
  classical
  apply b.ext_alternating
  intro v hv
  let e : Equiv.Perm (Fin (d+1)) := Equiv.ofBijective v ⟨hv, Finite.surjective_of_injective hv⟩
  change A (b ∘ e) = C (b ∘ e)
  rw [A.map_perm, C.map_perm, h]

lemma normalWedge_eq_density_smul (b : OrthonormalBasis (Fin (d+1)) ℝ E)
    (Ω : E [⋀^Fin (d+1)]→ₗ[ℝ] ℂ) (hΩ : Ω b ≠ 0)
    (B : E [⋀^Fin d]→ₗ[ℝ] ℂ) (x : E) :
    normalWedge x B = orientedDensity b Ω B x • Ω := by
  apply topForm_ext_on_basis b.toBasis
  change normalWedge x B b = orientedDensity b Ω B x * Ω b
  rw [orientedDensity_eq_normalWedge, div_mul_cancel₀ _ hΩ]

/-- The density multiplies the outward area form to give the actual
restriction of B to every tuple of tangent vectors. -/
theorem orientedDensity_spec (b : OrthonormalBasis (Fin (d+1)) ℝ E)
    (Ω : E [⋀^Fin (d+1)]→ₗ[ℝ] ℂ) (hΩ : Ω b ≠ 0)
    (B : E [⋀^Fin d]→ₗ[ℝ] ℂ) {x : E} (hx : ‖x‖ = 1)
    (v : Fin d → E) (hv : ∀ i, inner ℝ x (v i) = 0) :
    B v = orientedDensity b Ω B x * Ω (Matrix.vecCons x v) := by
  rw [← normalWedge_outward_tangent B hx v hv, normalWedge_eq_density_smul b Ω hΩ]
  rfl

/-- Cofactor density is independent of the ambient orthonormal frame.
Both frames use the same specified source orientation Ω. -/
theorem orientedDensity_frame_independent
    (b c : OrthonormalBasis (Fin (d+1)) ℝ E)
    (Ω : E [⋀^Fin (d+1)]→ₗ[ℝ] ℂ) (hb : Ω b ≠ 0) (hc : Ω c ≠ 0)
    (B : E [⋀^Fin d]→ₗ[ℝ] ℂ) (x : E) :
    orientedDensity b Ω B x = orientedDensity c Ω B x := by
  have h := congrArg (fun A : E [⋀^Fin (d+1)]→ₗ[ℝ] ℂ => A c)
    (normalWedge_eq_density_smul b Ω hb B x)
  change normalWedge x B c = orientedDensity b Ω B x * Ω c at h
  rw [orientedDensity_eq_normalWedge c, h, mul_div_cancel_right₀ _ hc]

end Cofactors

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.OpenHessian -/
section
namespace OAI
open Complex Matrix
open scoped BigOperators Topology ComplexOrder
namespace Mahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  {ι κ : Type*} [Fintype ι] [fintypeKappa : Fintype κ]

lemma diff_numerator_of_open {f : ι → E → ℂ} {U : Set E} {x v : E}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ∀ j, DifferentiableOn ℂ (f j) U) : DifferentiableAt ℝ (numerator f v) x := by
  exact DifferentiableAt.fun_sum (fun j _ =>
    (diff_conj (((hf j x hx).differentiableAt (hU.mem_nhds hx)).restrictScalars ℝ)).mul
    ((differentiableAt_fderiv_apply_of_open hU hx (hf j)).restrictScalars ℝ))

lemma dbar_numerator_of_open {f : ι → E → ℂ} {U : Set E} {x v w : E}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ∀ j, DifferentiableOn ℂ (f j) U) :
    dbar (numerator f v) x w = ∑ j, (starRingEnd ℂ) (fderiv ℂ (f j) x w) * fderiv ℂ (f j) x v := by
  change dbar (fun y => ∑ j, (starRingEnd ℂ) (f j y) * fderiv ℂ (f j) y v) x w = _
  rw [dbar_sum (f := fun j y => (starRingEnd ℂ) (f j y) * fderiv ℂ (f j) y v) (fun j => (diff_conj (((hf j x hx).differentiableAt (hU.mem_nhds hx)).restrictScalars ℝ)).mul
    ((differentiableAt_fderiv_apply_of_open hU hx (hf j)).restrictScalars ℝ))]
  apply Finset.sum_congr rfl
  intro j _
  rw [dbar_mul (diff_conj (((hf j x hx).differentiableAt (hU.mem_nhds hx)).restrictScalars ℝ))
    ((differentiableAt_fderiv_apply_of_open hU hx (hf j)).restrictScalars ℝ),
    dbar_conj (((hf j x hx).differentiableAt (hU.mem_nhds hx)).restrictScalars ℝ),
    dz_holomorphic ((hf j x hx).differentiableAt (hU.mem_nhds hx)), dbar_holomorphic (differentiableAt_fderiv_apply_of_open hU hx (hf j))]
  simp

/-- Actual mixed Wirtinger derivative of the squared norm. -/
theorem mixed_energy_of_open {f : ι → E → ℂ} {U : Set E} {x v w : E}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ∀ j, DifferentiableOn ℂ (f j) U) :
    dbar (fun y => dz (energy f) y v) x w =
      ∑ j, (starRingEnd ℂ) (fderiv ℂ (f j) x w) * fderiv ℂ (f j) x v := by
  have hh : ∀ᶠ y in 𝓝 x, ∀ j, DifferentiableAt ℂ (f j) y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact fun j => (hf j y hy).differentiableAt (hU.mem_nhds hy)
  have he : (fun y => dz (energy f) y v) =ᶠ[𝓝 x] numerator f v := by
    filter_upwards [hh] with y hy
    exact dz_energy (fun j => hy j)
  rw [dbar_congr_nhds he, dbar_numerator_of_open hU hx hf]

/-- Actual mixed derivative of the real logarithm, on the positive tau domain. -/
theorem mixed_logTau_of_open {f : ι → E → ℂ} {U : Set E} {x v w : E}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ∀ j, DifferentiableOn ℂ (f j) U) (ht : 0 < tau f x) :
    dbar (fun y => dz (logTau f) y v) x w =
      ((tau f x : ℂ) * (∑ j, (starRingEnd ℂ) (fderiv ℂ (f j) x w) * fderiv ℂ (f j) x v)
        - (∑ j, (starRingEnd ℂ) (f j x) * fderiv ℂ (f j) x v) *
          (∑ j, (starRingEnd ℂ) (fderiv ℂ (f j) x w) * f j x)) / (tau f x : ℂ)^2 := by
  have hh : ∀ᶠ y in 𝓝 x, ∀ j, DifferentiableAt ℂ (f j) y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact fun j => (hf j y hy).differentiableAt (hU.mem_nhds hy)
  have hc : ContinuousAt (tau f) x := by
    have h := Complex.continuous_re.continuousAt.comp
      (differentiable_energy (fun j => ((hf j x hx).differentiableAt (hU.mem_nhds hx)))).continuousAt
    simpa only [Function.comp_def, energy_eq_tau, Complex.ofReal_re] using h
  have hp : ∀ᶠ y in 𝓝 x, 0 < tau f y := hc.eventually (lt_mem_nhds ht)
  have he : (fun y => dz (logTau f) y v) =ᶠ[𝓝 x]
      (fun y => numerator f v y / energy f y) := by
    filter_upwards [hh, hp] with y hy hty
    simpa only [numerator, energy_eq_tau] using dz_logTau
      (v := v) (fun j => hy j) hty
  rw [dbar_congr_nhds he, dbar_div (diff_numerator_of_open hU hx hf)
    (differentiable_energy (fun j => ((hf j x hx).differentiableAt (hU.mem_nhds hx)))) (by
      rw [energy_eq_tau]; exact_mod_cast ne_of_gt ht),
    dbar_numerator_of_open hU hx hf, dbar_energy (fun j => ((hf j x hx).differentiableAt (hU.mem_nhds hx))), energy_eq_tau]
  simp only [numerator]
  ring

omit fintypeKappa in
lemma complexHessian_logTau_eq_of_open [Fintype κ] {f : ι → E → ℂ} {U : Set E} {x : E}
    (e : κ → E) (hU : IsOpen U) (hx : x ∈ U)
    (hf : ∀ j, DifferentiableOn ℂ (f j) U) (ht : 0 < tau f x) :
    complexHessian (logTau f) x e =
      kernelMatrix (fun j => f j x) (fun i j => fderiv ℂ (f j) x (e i)) := by
  ext i j
  exact mixed_logTau_of_open hU hx hf ht

theorem complexHessian_logTau_posSemidef_of_open {f : ι → E → ℂ} {U : Set E} {x : E}
    (e : κ → E) (hU : IsOpen U) (hx : x ∈ U)
    (hf : ∀ j, DifferentiableOn ℂ (f j) U) (ht : 0 < tau f x) :
    (complexHessian (logTau f) x e).PosSemidef := by
  rw [complexHessian_logTau_eq_of_open e hU hx hf ht]
  exact kernelMatrix_posSemidef _ _

omit fintypeKappa in
lemma complexHessian_energy_eq_gram_of_open [Fintype κ] {f : ι → E → ℂ} {U : Set E} {x : E}
    (e : κ → E) (hU : IsOpen U) (hx : x ∈ U)
    (hf : ∀ j, DifferentiableOn ℂ (f j) U) :
    complexHessian (energy f) x e = (jacobian f x e)ᴴ * jacobian f x e := by
  ext i j
  exact mixed_energy_of_open hU hx hf

theorem complexHessian_energy_posSemidef_of_open {f : ι → E → ℂ} {U : Set E} {x : E}
    (e : κ → E) (hU : IsOpen U) (hx : x ∈ U)
    (hf : ∀ j, DifferentiableOn ℂ (f j) U) :
    (complexHessian (energy f) x e).PosSemidef := by
  rw [complexHessian_energy_eq_gram_of_open e hU hx hf]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem sourceHessian_logTau_det_nonneg_of_open [DecidableEq κ]
    {f : ι → E → ℂ} {U : Set E} {x : E}
    (e : κ → E) (hU : IsOpen U) (hx : x ∈ U)
    (hf : ∀ j, DifferentiableOn ℂ (f j) U) (ht : 0 < tau f x) :
    0 ≤ (sourceHessian (logTau f) x e).det := by
  rw [sourceHessian, Matrix.det_transpose]
  exact (complexHessian_logTau_posSemidef_of_open e hU hx hf ht).det_nonneg

theorem sourceHessian_energy_det_nonneg_of_open [DecidableEq κ]
    {f : ι → E → ℂ} {U : Set E} {x : E}
    (e : κ → E) (hU : IsOpen U) (hx : x ∈ U)
    (hf : ∀ j, DifferentiableOn ℂ (f j) U) :
    0 ≤ (sourceHessian (energy f) x e).det := by
  rw [sourceHessian, Matrix.det_transpose]
  exact (complexHessian_energy_posSemidef_of_open e hU hx hf).det_nonneg

/-- The mass density is nonnegative under the mass hypotheses. -/
theorem MassHypotheses.massDensity_nonneg {n N m : ℕ} {U : Set (ComplexEuclidean n)}
    {f : Fin N → ComplexEuclidean n → ℂ} {G : Fin N → MvPolynomial (Fin n) ℂ}
    (h : MassHypotheses n N m U f G) {z : ComplexEuclidean n} (hz : z ∈ U) :
    0 ≤ massDensity f z := by
  apply mul_nonneg (Nat.cast_nonneg _)
  exact (Complex.nonneg_iff.mp (sourceHessian_energy_det_nonneg_of_open _
    h.open_domain hz h.holomorphic)).1

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ExteriorHessian -/
section
namespace OAI

open Complex

namespace Mahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

omit [IsScalarTower ℝ ℂ E] in
/-- Actual mixed derivatives expanded in the real second Fréchet derivative. -/
lemma mixed_second_real [IsScalarTower ℝ ℂ E] {u : E → ℂ} {x v w : E} (hu : ContDiffAt ℝ 2 u x) :
    dbar (fun y => dz u y v) x w =
      (fderiv ℝ (fderiv ℝ u) x w v - I * fderiv ℝ (fderiv ℝ u) x w (I • v) +
        I * fderiv ℝ (fderiv ℝ u) x (I • w) v +
        fderiv ℝ (fderiv ℝ u) x (I • w) (I • v)) / 4 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableAt (by norm_num)
  have hv := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hiv := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (I • v) x)
  have hdz := (hv.sub (hiv.const_mul I)).mul_const (2 : ℂ)⁻¹
  change HasFDerivAt (fun y => dz u y v) _ x at hdz
  rw [dbar, hdz.fderiv]
  simp
  linear_combination -(fderiv ℝ (fderiv ℝ u) x (I • w) (I • v) / 4) * I_mul_I

/-- The exterior derivative of the d^c one-form is exactly the
antisymmetrized mixed Hessian, with coefficient i/2. -/
theorem extDeriv_dc_mixed {u : E → ℂ} {x : E} (hu : ContDiffAt ℝ 2 u x) (v w : E) :
    extDeriv (oneForm (dcLinear u)) x ![v, w] =
      (I / 2) * (dbar (fun y => dz u y v) x w - dbar (fun y => dz u y w) x v) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableAt (by norm_num)
  have hdc (a b : E) : fderiv ℝ (fun y => dcLinear u y a) x b =
      (-1 / 4 : ℂ) * fderiv ℝ (fderiv ℝ u) x b (I • a) := by
    have he : (fun y => dcLinear u y a) =
        (fun y => (-1 / 4 : ℂ) * fderiv ℝ u y (I • a)) := by
      funext y
      simp [dcLinear]
    rw [he]
    have hh := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (I • a) x)).const_mul (-1 / 4 : ℂ)
    rw [hh.fderiv]
    simp
  rw [extDeriv_oneForm (differentiableAt_dcLinear hu), hdc, hdc,
    mixed_second_real hu, mixed_second_real hu]
  have hs := hu.isSymmSndFDerivAt (by simp)
  rw [hs.eq w v, hs.eq (I • w) v, hs.eq (I • v) w, hs.eq (I • w) (I • v)]
  linear_combination -((fderiv ℝ (fderiv ℝ u) x v (I • w) -
    fderiv ℝ (fderiv ℝ u) x w (I • v)) / 4) * I_mul_I

/-- The exterior two-form identity, with no added regularity. -/
theorem extDeriv_dc_logTau_of_open [FiniteDimensional ℂ E]
    {ι : Type*} [Fintype ι] {f : ι → E → ℂ} {U : Set E} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ∀ j, DifferentiableOn ℂ (f j) U)
    (ht : 0 < tau f x) (v w : E) :
    extDeriv (oneForm (dcLinear (logTau f))) x ![v, w] =
      (I / 2) *
        (logKernel (fun j => f j x) (fun j => fderiv ℂ (f j) x w)
          (fun j => fderiv ℂ (f j) x v) -
         logKernel (fun j => f j x) (fun j => fderiv ℂ (f j) x v)
          (fun j => fderiv ℂ (f j) x w)) := by
  rw [extDeriv_dc_mixed (contDiffAt_logTau_of_open hU hx hf ht)]
  rw [mixed_logTau_of_open hU hx hf ht, mixed_logTau_of_open hU hx hf ht]
  rfl

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.LevelForms -/
section
namespace OAI

open Complex
open scoped Topology

namespace Mahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  {ι : Type*} [Fintype ι]

lemma contDiffAt_energy_of_open {f : ι → E → ℂ} {U : Set E} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ∀ j, DifferentiableOn ℂ (f j) U) :
    ContDiffAt ℝ 2 (energy f) x := by
  have hc (j : ι) : ContDiffAt ℝ 2 (f j) x :=
    ((contDiffOn_nat_of_differentiableOn_open hU 2 (hf j)).contDiffAt
      (hU.mem_nhds hx)).restrict_scalars ℝ
  apply ContDiffAt.sum
  intro j hj
  exact (Complex.conjCLE.contDiff.contDiffAt.comp x (hc j)).mul (hc j)

omit [FiniteDimensional ℂ E] in
lemma dc_logTau_eq_div [FiniteDimensional ℂ E] {f : ι → E → ℂ} {x v : E}
    (hf : ∀ j, DifferentiableAt ℂ (f j) x) (ht : 0 < tau f x) :
    dc (logTau f) x v = dc (energy f) x v / energy f x := by
  have hp : energy f x ∈ slitPlane := by
    rw [energy_eq_tau]; exact Complex.ofReal_mem_slitPlane.mpr ht
  have hh := ((Complex.hasDerivAt_log hp).hasFDerivAt.restrictScalars ℝ).comp x
    (differentiable_energy hf).hasFDerivAt
  change HasFDerivAt (fun y => Complex.log (energy f y)) _ x at hh
  rw [logTau_eq, dc, hh.fderiv]
  simp [dc]
  ring

/-- On tangent vectors to an energy level, the actual exterior log form is
energy^{-1} times the energy form. This is local calculus, not Stokes. -/
theorem extDeriv_logTau_on_level {f : ι → E → ℂ} {U : Set E} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ∀ j, DifferentiableOn ℂ (f j) U)
    (ht : 0 < tau f x) (v w : E)
    (hv : fderiv ℝ (energy f) x v = 0) (hw : fderiv ℝ (energy f) x w = 0) :
    extDeriv (oneForm (dcLinear (logTau f))) x ![v, w] =
      (energy f x)⁻¹ * extDeriv (oneForm (dcLinear (energy f))) x ![v, w] := by
  have he := contDiffAt_energy_of_open hU hx hf
  have hde := differentiableAt_dcLinear he
  have hdl := differentiableAt_dcLinear (contDiffAt_logTau_of_open hU hx hf ht)
  have hfe := differentiable_energy (fun j => (hf j x hx).differentiableAt (hU.mem_nhds hx))
  have hn : energy f x ≠ 0 := by rw [energy_eq_tau]; exact_mod_cast ne_of_gt ht
  have hc : ContinuousAt (tau f) x := tau_continuousAt
    (fun j => (hf j x hx).differentiableAt (hU.mem_nhds hx))
  have hval (a b : E) (hb : fderiv ℝ (energy f) x b = 0) :
      fderiv ℝ (fun y => dcLinear (logTau f) y a) x b =
        (energy f x)⁻¹ * fderiv ℝ (fun y => dcLinear (energy f) y a) x b := by
    have heq : (fun y => dcLinear (logTau f) y a) =ᶠ[𝓝 x]
        (fun y => (energy f y)⁻¹ * dcLinear (energy f) y a) := by
      filter_upwards [hU.mem_nhds hx, hc.eventually (lt_mem_nhds ht)] with y hy hty
      simp only [dcLinear_apply, dc_logTau_eq_div
        (fun j => (hf j y hy).differentiableAt (hU.mem_nhds hy)) hty, div_eq_mul_inv]
      ring
    rw [heq.fderiv_eq]
    have hi := ((hasDerivAt_inv hn).hasFDerivAt.restrictScalars ℝ).comp x hfe.hasFDerivAt
    have ha := hde.hasFDerivAt.clm_apply (hasFDerivAt_const a x)
    have hh := hi.mul ha
    change HasFDerivAt (fun y => (energy f y)⁻¹ * dcLinear (energy f) y a) _ x at hh
    rw [hh.fderiv]
    have hae := congrArg (fun L : E →L[ℝ] ℂ => L b) ha.fderiv
    simp at hae
    simp [hb, hae]
  rw [extDeriv_oneForm hdl, extDeriv_oneForm hde, hval w v hv, hval v w hw]
  ring

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ReferenceSphere -/
section
namespace OAI

open Complex
open scoped BigOperators

namespace Mahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  {ι : Type*} [Fintype ι]

/-- Restriction to any linear space of vectors tangent to an energy level. -/
theorem level_oneForm_scaling {f : ι → E → ℂ} {U : Set E} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ∀ j, DifferentiableOn ℂ (f j) U)
    (ht : 0 < tau f x) (S : Submodule ℝ E) :
    (oneForm (dcLinear (logTau f)) x).toAlternatingMap.compLinearMap S.subtype =
      (energy f x)⁻¹ •
        (oneForm (dcLinear (energy f)) x).toAlternatingMap.compLinearMap S.subtype := by
  ext v
  change dcLinear (logTau f) x (v 0) = (energy f x)⁻¹ * dcLinear (energy f) x (v 0)
  rw [dcLinear_apply, dcLinear_apply,
    dc_logTau_eq_div (fun j => (hf j x hx).differentiableAt (hU.mem_nhds hx)) ht]
  ring

theorem level_twoForm_scaling {f : ι → E → ℂ} {U : Set E} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ∀ j, DifferentiableOn ℂ (f j) U)
    (ht : 0 < tau f x) (S : Submodule ℝ E)
    (hS : ∀ v : S, fderiv ℝ (energy f) x v = 0) :
    (extDeriv (oneForm (dcLinear (logTau f))) x).toAlternatingMap.compLinearMap S.subtype =
      (energy f x)⁻¹ •
        (extDeriv (oneForm (dcLinear (energy f))) x).toAlternatingMap.compLinearMap S.subtype := by
  ext v
  change extDeriv (oneForm (dcLinear (logTau f))) x (fun i => (v i : E)) =
    (energy f x)⁻¹ * extDeriv (oneForm (dcLinear (energy f))) x (fun i => (v i : E))
  have hv : (fun i => (v i : E)) = ![(v 0 : E), (v 1 : E)] := by
    ext i; fin_cases i <;> rfl
  rw [hv]
  exact extDeriv_logTau_on_level hU hx hf ht (v 0) (v 1) (hS (v 0)) (hS (v 1))

/-- The complete boundary form scales by tau^(-(k+1)), with the actual
shuffle exterior power. No integration identity is assumed. -/
theorem level_boundaryForm_scaling {f : ι → E → ℂ} {U : Set E} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ∀ j, DifferentiableOn ℂ (f j) U)
    (ht : 0 < tau f x) (S : Submodule ℝ E)
    (hS : ∀ v : S, fderiv ℝ (energy f) x v = 0) (k : ℕ) :
    wedge ((oneForm (dcLinear (logTau f)) x).toAlternatingMap.compLinearMap S.subtype)
      (wedgePower ((extDeriv (oneForm (dcLinear (logTau f))) x).toAlternatingMap.compLinearMap S.subtype) k) =
    ((energy f x)⁻¹) ^ (k+1) •
      wedge ((oneForm (dcLinear (energy f)) x).toAlternatingMap.compLinearMap S.subtype)
        (wedgePower ((extDeriv (oneForm (dcLinear (energy f))) x).toAlternatingMap.compLinearMap S.subtype) k) := by
  rw [level_oneForm_scaling hU hx hf ht S, level_twoForm_scaling hU hx hf ht S hS,
    wedgePower_smul, wedge_smul_left, wedge_smul_right, smul_smul, pow_succ']

lemma coordinateMap_energy (n : ℕ) : energy (coordinateMap n) = normEnergy n := by
  funext z
  rw [energy_eq_tau]
  simp [tau, coordinateMap, normEnergy, EuclideanSpace.norm_sq_eq,
    Complex.normSq_eq_norm_sq, Complex.ofReal_sum]

lemma normEnergy_fderiv {n : ℕ} (x v : ComplexEuclidean n) :
    fderiv ℝ (normEnergy n) x v = (2 * inner ℝ x v : ℝ) := by
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  change HasFDerivAt (normEnergy n) _ x at hd
  rw [hd.fderiv]
  simp

lemma normEnergy_sphere_tangent {n : ℕ} (x : ComplexEuclidean n)
    (v : sphereTangent x) : fderiv ℝ (normEnergy n) x v = 0 := by
  rw [normEnergy_fderiv]
  have hv : inner ℝ x (v : ComplexEuclidean n) = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property)
  simp [hv]

/-- The reference logarithmic boundary form equals the actual squared-norm
boundary form on the unit sphere, in every exterior degree. -/
theorem reference_sphere_boundaryForm {n : ℕ} {z : ComplexEuclidean n}
    (hz : ‖z‖ = 1) (k : ℕ) :
    wedge (tangentForm z (oneForm (dcLinear (logTau (coordinateMap n))) z).toAlternatingMap)
      (wedgePower (tangentForm z
        (extDeriv (oneForm (dcLinear (logTau (coordinateMap n)))) z).toAlternatingMap) k) =
    wedge (tangentForm z (oneForm (dcLinear (normEnergy n)) z).toAlternatingMap)
      (wedgePower (tangentForm z
        (extDeriv (oneForm (dcLinear (normEnergy n))) z).toAlternatingMap) k) := by
  have hnz : z ≠ 0 := by intro h; simp [h] at hz
  have h := level_boundaryForm_scaling isOpen_univ (Set.mem_univ z)
    (fun j => (coordinateMap_differentiable n j).differentiableOn)
    (coordinateMap_tau_pos hnz) (sphereTangent z)
    (by rw [coordinateMap_energy]; exact normEnergy_sphere_tangent z) k
  simpa only [coordinateMap_energy, normEnergy, hz, one_pow, Complex.ofReal_one,
    inv_one, one_smul, tangentForm] using h

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SphereFluxIntegral -/
section
namespace OAI

open MeasureTheory Metric
open scoped BigOperators

namespace Mahler

/-- The order is recursive and interleaved, not an arbitrary finite equivalence. -/
def powerFinEquiv : (k : ℕ) → WedgePowerSlots k ≃ Fin (2*k)
  | 0 => Equiv.refl _
  | k+1 => (Equiv.sumCongr (Equiv.refl (Fin 2)) (powerFinEquiv k)).trans
      (finSumFinEquiv.trans (finCongr (by omega)))

def boundaryFinEquiv (k : ℕ) : (Fin 1 ⊕ WedgePowerSlots k) ≃ Fin (2*k+1) :=
  (Equiv.sumCongr (Equiv.refl (Fin 1)) (powerFinEquiv k)).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

def ambientFinEquiv (k : ℕ) : WedgePowerSlots (k+1) ≃ Fin ((2*k+1)+1) :=
  (powerFinEquiv (k+1)).trans (finCongr (by omega))

noncomputable def sphereVolume (k : ℕ) :
    ComplexEuclidean (k+1) [⋀^Fin ((2*k+1)+1)]→ₗ[ℝ] ℂ :=
  (interleavedVolume (k+1)).domDomCongr (ambientFinEquiv k)

noncomputable def sphereFrame (k : ℕ) :
    OrthonormalBasis (Fin ((2*k+1)+1)) ℝ (ComplexEuclidean (k+1)) :=
  (Pi.orthonormalBasis (fun _ : Fin (k+1) => Complex.orthonormalBasisOneI)).reindex
    ((Equiv.sigmaEquivProd (Fin (k+1)) (Fin 2)).trans
      ((pairSlotEquiv (k+1)).symm.trans (ambientFinEquiv k)))

lemma topForm_basis_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ E)
    {Ω : E [⋀^Fin d]→ₗ[ℝ] ℂ} (hΩ : Ω ≠ 0) : Ω b ≠ 0 := by
  classical
  intro hz
  apply hΩ
  apply b.ext_alternating
  intro v hv
  let e : Equiv.Perm (Fin d) := Equiv.ofBijective v ⟨hv, Finite.surjective_of_injective hv⟩
  change Ω (b ∘ e) = 0
  rw [Ω.map_perm, hz, smul_zero]

lemma sphereVolume_frame_ne_zero (k : ℕ) : sphereVolume k (sphereFrame k) ≠ 0 := by
  apply topForm_basis_ne_zero (sphereFrame k).toBasis
  intro hz
  have h := congrArg (fun a => a (interleavedBasis ∘ (ambientFinEquiv k).symm)) hz
  have he : ((interleavedBasis ∘ (ambientFinEquiv k).symm) ∘ ambientFinEquiv k) =
      (interleavedBasis : WedgePowerSlots (k+1) → ComplexEuclidean (k+1)) := by
    funext i; simp
  simp only [sphereVolume, AlternatingMap.domDomCongr_apply, he,
    interleavedVolume_basis, AlternatingMap.zero_apply] at h
  exact one_ne_zero h

/-- Actual boundary form, in its standard ordered slots. -/
noncomputable def boundaryFormFin {k : ℕ}
    (a : ComplexEuclidean (k+1) → ComplexEuclidean (k+1) →L[ℝ] ℂ)
    (x : ComplexEuclidean (k+1)) :
    ComplexEuclidean (k+1) [⋀^Fin (2*k+1)]→ₗ[ℝ] ℂ :=
  (wedge (oneForm a x).toAlternatingMap
    (wedgePower (extDeriv (oneForm a) x).toAlternatingMap k)).domDomCongr (boundaryFinEquiv k)

/-- The integral uses Euclidean area and the cofactor surface density with
outward normal x on the unit sphere. -/
noncomputable def sphereFlux (k : ℕ)
    (B : ComplexEuclidean (k+1) → ComplexEuclidean (k+1) [⋀^Fin (2*k+1)]→ₗ[ℝ] ℂ) : ℝ :=
  ∫ x : sphere (0 : ComplexEuclidean (k+1)) 1,
    (orientedDensity (sphereFrame k) (sphereVolume k) (B x) x).re ∂sphereArea (k+1)

/-- The coefficient for contraction of the normalized top
volume. Equality with the Liouville boundary
form is not assumed. -/
theorem sphereFlux_normalized_contraction (k : ℕ) :
    sphereFlux k (fun x => ((k.factorial : ℂ) / 2) • (sphereVolume k).curryLeft x) =
      Real.pi^(k+1) := by
  unfold sphereFlux
  convert reference_sphere_density_integral (k+1) (by omega) using 1
  apply integral_congr_ae
  filter_upwards [] with x
  have hx : ‖(x : ComplexEuclidean (k+1))‖ = 1 := by
    simpa only [mem_sphere_iff_norm, sub_zero] using x.property
  rw [orientedDensity_smul, orientedDensity_contraction _ _ (sphereVolume_frame_ne_zero k)]
  simp [hx]

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.WedgeUnit -/
section
namespace OAI

namespace Mahler
variable {T J ι : Type*} [AddCommGroup T] [Module ℝ T] [Fintype J]
  [Fintype ι] [DecidableEq ι]

def emptyRightEquiv (ι : Type*) : ι ⊕ Fin 0 ≃ ι where
  toFun := Sum.elim id Fin.elim0
  invFun := Sum.inl
  left_inv := by intro s; cases s with
    | inl i => rfl
    | inr i => exact Fin.elim0 i
  right_inv := fun _ => rfl

lemma wedge_unit_right (basis : Module.Basis J ℝ T) (A : T [⋀^ι]→ₗ[ℝ] ℂ) :
    (wedge A (AlternatingMap.constOfIsEmpty ℝ T (Fin 0) 1)).domDomCongr
      (emptyRightEquiv ι) = A := by
  have hu : AlternatingMap.constOfIsEmpty ℝ T (Fin 0) (1 : ℂ) =
      covectorVolume (fun i : Fin 0 => Fin.elim0 i) := by
    ext v
    rw [covectorVolume_apply, Matrix.det_isEmpty]
    rfl
  rw [hu, alternating_basis_expansion_normalized basis A]
  simp only [wedge_sum_left, wedge_smul_left, wedge_covectorVolume,
    domDomCongr_sum, AlternatingMap.domDomCongr_smul, covectorVolume_domDomCongr]
  apply Finset.sum_congr rfl
  intro q hq
  congr 2

lemma powerFinEquiv_one : powerFinEquiv 1 = emptyRightEquiv (Fin 2) := by
  ext s
  cases s with
  | inl i => rfl
  | inr i => exact Fin.elim0 i

lemma wedgePower_one_fin (basis : Module.Basis J ℝ T) (A : T [⋀^Fin 2]→ₗ[ℝ] ℂ) :
    (wedgePower A 1).domDomCongr (powerFinEquiv 1) = A := by
  rw [powerFinEquiv_one]
  unfold wedgePower
  rw [show wedgePowerSlotsDecidableEq 0 =
    (inferInstance : DecidableEq (Fin 0)) from Subsingleton.elim _ _]
  exact wedge_unit_right basis A

lemma prependFinEquiv_eq (n : ℕ) : prependFinEquiv n =
    (finSumFinEquiv.trans (finCongr (show 1+n = n+1 by omega))) := by
  ext s
  cases s with
  | inl i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  | inr i =>
    simp [prependFinEquiv]

lemma boundaryFinEquiv_factor (k : ℕ) : boundaryFinEquiv k =
    (Equiv.sumCongr (Equiv.refl (Fin 1)) (powerFinEquiv k)).trans
      (prependFinEquiv (2*k)) := by
  rw [prependFinEquiv_eq]
  rfl

lemma wedge_power_one_boundary (basis : Module.Basis J ℝ T)
    (a : T [⋀^Fin 1]→ₗ[ℝ] ℂ) (A : T [⋀^Fin 2]→ₗ[ℝ] ℂ) :
    (wedge a (wedgePower A 1)).domDomCongr (boundaryFinEquiv 1) =
      (wedge a A).domDomCongr (prependFinEquiv 2) := by
  rw [boundaryFinEquiv_factor, AlternatingMap.domDomCongr_trans,
    wedge_reindex basis, wedgePower_one_fin basis]
  rfl

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.WedgeTwoDifferentialAlgebra -/
section
namespace OAI

namespace Mahler
variable {E J : Type*} [AddCommGroup E] [Module ℝ E] [Fintype J]

def twoOnePermutation : Equiv.Perm (Fin 3) :=
  (finSumFinEquiv (m := 2) (n := 1)).symm.trans
    ((Equiv.sumComm (Fin 2) (Fin 1)).trans finSumFinEquiv)

lemma twoOnePermutation_sign : Equiv.Perm.sign twoOnePermutation = 1 := by decide

lemma wedge_two_one_fin (basis : Module.Basis J ℝ E)
    (A : E [⋀^Fin 2]→ₗ[ℝ] ℂ) (a : E [⋀^Fin 1]→ₗ[ℝ] ℂ) :
    (wedge A a).domDomCongr finSumFinEquiv =
      (wedge a A).domDomCongr finSumFinEquiv := by
  have h := congrArg (fun C : E [⋀^Fin 1 ⊕ Fin 2]→ₗ[ℝ] ℂ =>
    C.domDomCongr finSumFinEquiv) (wedge_swap basis A a)
  rw [← AlternatingMap.domDomCongr_trans] at h
  have he : (Equiv.sumComm (Fin 2) (Fin 1)).trans finSumFinEquiv =
      (finSumFinEquiv (m := 2) (n := 1)).trans twoOnePermutation := by
    ext i
    simp [twoOnePermutation]
  rw [he, AlternatingMap.domDomCongr_trans, AlternatingMap.domDomCongr_perm,
    twoOnePermutation_sign, one_smul] at h
  exact h

def derivativeLeftEquiv (n : ℕ) : Fin 3 ⊕ Fin n ≃ Fin (2+n+1) :=
  finSumFinEquiv.trans (finCongr (by omega))

def derivativeRightEquiv (n : ℕ) : Fin 2 ⊕ Fin (n+1) ≃ Fin (2+n+1) :=
  finSumFinEquiv.trans (finCongr (by omega))

lemma wedge_derivative_assoc (basis : Module.Basis J ℝ E) {n : ℕ}
    (a : E [⋀^Fin 1]→ₗ[ℝ] ℂ) (A : E [⋀^Fin 2]→ₗ[ℝ] ℂ)
    (B : E [⋀^Fin n]→ₗ[ℝ] ℂ) :
    (wedge a ((wedge A B).domDomCongr finSumFinEquiv)).domDomCongr
        (prependFinEquiv (2+n)) =
      (wedge ((wedge a A).domDomCongr (prependFinEquiv 2)) B).domDomCongr
        (derivativeLeftEquiv n) := by
  have h1 := wedge_reindex basis (Equiv.refl (Fin 1))
    (finSumFinEquiv (m := 2) (n := n)) a (wedge A B)
  have h2 := wedge_reindex basis (prependFinEquiv 2) (Equiv.refl (Fin n))
    (wedge a A) B
  simp only [AlternatingMap.domDomCongr_refl] at h1 h2
  rw [← h1, ← h2, ← AlternatingMap.domDomCongr_trans,
    ← AlternatingMap.domDomCongr_trans, ← wedge_assoc basis,
    ← AlternatingMap.domDomCongr_trans]
  congr 1
  ext i
  rcases i with (i | i) | i
  · fin_cases i ; rfl
  · fin_cases i <;> rfl
  · simp [derivativeLeftEquiv, prependFinEquiv, finSumFinEquiv]
    omega

lemma wedge_derivative_move_two (basis : Module.Basis J ℝ E) {n : ℕ}
    (a : E [⋀^Fin 1]→ₗ[ℝ] ℂ) (A : E [⋀^Fin 2]→ₗ[ℝ] ℂ)
    (B : E [⋀^Fin n]→ₗ[ℝ] ℂ) :
    (wedge a ((wedge A B).domDomCongr finSumFinEquiv)).domDomCongr
        (prependFinEquiv (2+n)) =
      (wedge A ((wedge a B).domDomCongr (prependFinEquiv n))).domDomCongr
        (derivativeRightEquiv n) := by
  rw [wedge_derivative_assoc basis]
  have hp : prependFinEquiv 2 = (finSumFinEquiv (m := 1) (n := 2)) := by
    ext i
    cases i with
    | inl i => fin_cases i; rfl
    | inr i => fin_cases i <;> rfl
  rw [hp, ← wedge_two_one_fin basis]
  have h1 := wedge_reindex basis (finSumFinEquiv (m := 2) (n := 1))
    (Equiv.refl (Fin n)) (wedge A a) B
  have h2 := wedge_reindex basis (Equiv.refl (Fin 2)) (prependFinEquiv n) A (wedge a B)
  simp only [AlternatingMap.domDomCongr_refl] at h1 h2
  rw [← h1, ← h2, ← AlternatingMap.domDomCongr_trans,
    ← AlternatingMap.domDomCongr_trans, ← wedge_assoc basis,
    ← AlternatingMap.domDomCongr_trans]
  congr 1
  ext i
  rcases i with (i | i) | i
  · fin_cases i <;> rfl
  · fin_cases i ; rfl
  · change 3 + i.val = 2 + (i.val + 1)
    omega

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ExteriorLeibnizTwo -/
section
namespace OAI

open scoped BigOperators

namespace Mahler
variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [Fintype J]

noncomputable def continuousWedgeFin (basis : Module.Basis J ℝ E) {p q : ℕ}
    (A : E [⋀^Fin p]→L[ℝ] ℂ) (B : E [⋀^Fin q]→L[ℝ] ℂ) :
    E [⋀^Fin (p+q)]→L[ℝ] ℂ :=
  continuousReindex finSumFinEquiv (basisContinuousWedge basis A B)

@[simp] lemma continuousWedgeFin_toAlternatingMap (basis : Module.Basis J ℝ E) {p q : ℕ}
    (A : E [⋀^Fin p]→L[ℝ] ℂ) (B : E [⋀^Fin q]→L[ℝ] ℂ) :
    (continuousWedgeFin basis A B).toAlternatingMap =
      (wedge A.toAlternatingMap B.toAlternatingMap).domDomCongr finSumFinEquiv := by
  rw [continuousWedgeFin, continuousReindex_toAlternatingMap, basisContinuousWedge_toAlternatingMap]

lemma differentiableAt_continuousWedgeFin (basis : Module.Basis J ℝ E) {p q : ℕ}
    {A : E → E [⋀^Fin p]→L[ℝ] ℂ} {B : E → E [⋀^Fin q]→L[ℝ] ℂ} {x : E}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    DifferentiableAt ℝ (fun y => continuousWedgeFin basis (A y) (B y)) x :=
  (continuousReindex finSumFinEquiv).differentiableAt.comp x
    (differentiableAt_basisContinuousWedge basis hA hB)

lemma contDiffAt_continuousWedgeFin (basis : Module.Basis J ℝ E) {p q : ℕ}
    {r : WithTop ℕ∞} {A : E → E [⋀^Fin p]→L[ℝ] ℂ}
    {B : E → E [⋀^Fin q]→L[ℝ] ℂ} {x : E}
    (hA : ContDiffAt ℝ r A x) (hB : ContDiffAt ℝ r B x) :
    ContDiffAt ℝ r (fun y => continuousWedgeFin basis (A y) (B y)) x :=
  (continuousReindex (E := E) (finSumFinEquiv (m := p) (n := q))).contDiff.contDiffAt.comp x
    (contDiffAt_basisContinuousWedge basis hA hB)

lemma fderiv_continuousWedgeFin (basis : Module.Basis J ℝ E) {p q : ℕ}
    {A : E → E [⋀^Fin p]→L[ℝ] ℂ} {B : E → E [⋀^Fin q]→L[ℝ] ℂ} {x : E}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) (u : E) :
    fderiv ℝ (fun y => continuousWedgeFin basis (A y) (B y)) x u =
      continuousWedgeFin basis (fderiv ℝ A x u) (B x) +
      continuousWedgeFin basis (A x) (fderiv ℝ B x u) := by
  have h := (continuousReindex (E := E) (finSumFinEquiv (m := p) (n := q))).hasFDerivAt.comp x
    (differentiableAt_basisContinuousWedge basis hA hB).hasFDerivAt
  have he := congrArg (fun L => L u) h.fderiv
  change fderiv ℝ (fun y => continuousWedgeFin basis (A y) (B y)) x u =
    continuousReindex finSumFinEquiv
      (fderiv ℝ (fun y => basisContinuousWedge basis (A y) (B y)) x u) at he
  rw [he, fderiv_basisContinuousWedge basis hA hB, map_add]
  rfl

/-- Exterior Leibniz rule for an actual two-form times an arbitrary-degree
form. The sign is positive because the left degree is two. -/
theorem extDeriv_continuousWedge_two (basis : Module.Basis J ℝ E) {n : ℕ}
    {A : E → E [⋀^Fin 2]→L[ℝ] ℂ} {B : E → E [⋀^Fin n]→L[ℝ] ℂ} {x : E}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    (extDeriv (fun y => continuousWedgeFin basis (A y) (B y)) x).toAlternatingMap =
      (wedge (extDeriv A x).toAlternatingMap (B x).toAlternatingMap).domDomCongr
        (derivativeLeftEquiv n) +
      (wedge (A x).toAlternatingMap (extDeriv B x).toAlternatingMap).domDomCongr
        (derivativeRightEquiv n) := by
  rw [extDeriv_directional basis (differentiableAt_continuousWedgeFin basis hA hB),
    extDeriv_directional basis hA, extDeriv_directional basis hB]
  simp only [fderiv_continuousWedgeFin basis hA hB,
    ContinuousAlternatingMap.toAlternatingMap_add, continuousWedgeFin_toAlternatingMap,
    wedge_add_right, AlternatingMap.domDomCongr_add, Finset.sum_add_distrib,
    wedge_sum_left, wedge_sum_right, domDomCongr_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    exact wedge_derivative_assoc basis _ _ _
  · apply Finset.sum_congr rfl
    intro j hj
    exact wedge_derivative_move_two basis _ _ _

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.UnitaryReference -/
section
namespace OAI

open Complex
open scoped BigOperators

namespace Mahler

lemma normEnergy_twoForm_inner {n : ℕ} (x v w : ComplexEuclidean n) :
    extDeriv (oneForm (dcLinear (normEnergy n))) x ![v,w] =
      -(inner ℝ v (I • w) : ℂ) := by
  rw [extDeriv_dc_normEnergy]
  have h : (∑ j : Fin n, ((v j).re * (w j).im - (v j).im * (w j).re)) =
      -inner ℝ v (I • w) := by
    simp only [PiLp.inner_apply, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp [Complex.inner, Complex.mul_re, Complex.mul_im]
    ring
  rw [h, Complex.ofReal_neg]

lemma unitary_real_inner {n : ℕ}
    (L : ComplexEuclidean n ≃ₗᵢ[ℂ] ComplexEuclidean n) (v w : ComplexEuclidean n) :
    inner ℝ (L v) (L w) = inner ℝ v w := by
  let Lr : ComplexEuclidean n ≃ₗᵢ[ℝ] ComplexEuclidean n :=
    { L.toLinearEquiv.restrictScalars ℝ with norm_map' := L.norm_map }
  exact Lr.inner_map_map v w

lemma normEnergy_oneForm_unitary {n : ℕ}
    (L : ComplexEuclidean n ≃ₗᵢ[ℂ] ComplexEuclidean n) (x : ComplexEuclidean n) :
    (oneForm (dcLinear (normEnergy n)) (L x)).toAlternatingMap.compLinearMap
      (L.toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      (oneForm (dcLinear (normEnergy n)) x).toAlternatingMap := by
  ext v
  change dcLinear (normEnergy n) (L x) (L (v 0)) = dcLinear (normEnergy n) x (v 0)
  simp only [dcLinear_apply]
  rw [dc_normEnergy, dc_normEnergy, ← L.map_smul, unitary_real_inner]

lemma normEnergy_twoForm_unitary {n : ℕ}
    (L : ComplexEuclidean n ≃ₗᵢ[ℂ] ComplexEuclidean n) (x : ComplexEuclidean n) :
    (extDeriv (oneForm (dcLinear (normEnergy n))) (L x)).toAlternatingMap.compLinearMap
      (L.toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      (extDeriv (oneForm (dcLinear (normEnergy n))) x).toAlternatingMap := by
  ext v
  have hv : v = ![v 0,v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  change extDeriv (oneForm (dcLinear (normEnergy n))) (L x) (fun i => L (![v 0,v 1] i)) = _
  have he : (fun i => L (![v 0,v 1] i)) = ![L (v 0), L (v 1)] := by
    ext i; fin_cases i <;> rfl
  change extDeriv (oneForm (dcLinear (normEnergy n))) (L x) (fun i => L (![v 0,v 1] i)) =
    extDeriv (oneForm (dcLinear (normEnergy n))) x ![v 0,v 1]
  rw [he, normEnergy_twoForm_inner, normEnergy_twoForm_inner, ← L.map_smul,
    unitary_real_inner]

/-- Unitary maps preserve the actual positive coordinate volume. The proof
uses the normalized symplectic top power, so no determinant sign is assumed. -/
theorem interleavedVolume_unitary {n : ℕ}
    (L : ComplexEuclidean n ≃ₗᵢ[ℂ] ComplexEuclidean n) :
    (interleavedVolume n).compLinearMap (L.toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      interleavedVolume n := by
  have h := congrArg (fun a => wedgePower a n) (normEnergy_twoForm_unitary L 0)
  rw [← wedgePower_compLinearMap, extDeriv_normEnergy_top, extDeriv_normEnergy_top] at h
  ext v
  have hv := congrArg (fun a => a v) h
  change (n.factorial : ℂ) * interleavedVolume n (fun i => L (v i)) =
    (n.factorial : ℂ) * interleavedVolume n v at hv
  exact mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n) hv

lemma normEnergy_boundary_unitary {n : ℕ}
    (L : ComplexEuclidean n ≃ₗᵢ[ℂ] ComplexEuclidean n) (x : ComplexEuclidean n) (k : ℕ) :
    (wedge (oneForm (dcLinear (normEnergy n)) (L x)).toAlternatingMap
      (wedgePower (extDeriv (oneForm (dcLinear (normEnergy n))) (L x)).toAlternatingMap k)).compLinearMap
      (L.toLinearEquiv.toLinearMap.restrictScalars ℝ) =
    wedge (oneForm (dcLinear (normEnergy n)) x).toAlternatingMap
      (wedgePower (extDeriv (oneForm (dcLinear (normEnergy n))) x).toAlternatingMap k) := by
  rw [wedge_compLinearMap, wedgePower_compLinearMap, normEnergy_oneForm_unitary,
    normEnergy_twoForm_unitary]

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ReferencePole -/
section
namespace OAI

open Complex
open scoped BigOperators

namespace Mahler

noncomputable def referencePole (k : ℕ) : ComplexEuclidean (k+1) :=
  EuclideanSpace.single 0 1

lemma referencePole_norm (k : ℕ) : ‖referencePole k‖ = 1 := by
  simp [referencePole]

lemma referencePole_inner {k : ℕ} (v : ComplexEuclidean (k+1)) :
    inner ℝ (referencePole k) v = (v 0).re := by
  simp [referencePole, PiLp.inner_apply, Complex.inner]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j hj hj0; simp [hj0]
  · simp

lemma referencePole_tangent_iff {k : ℕ} (v : ComplexEuclidean (k+1)) :
    v ∈ sphereTangent (referencePole k) ↔ (v 0).re = 0 := by
  rw [sphereTangent, Submodule.mem_orthogonal_singleton_iff_inner_right, referencePole_inner]

lemma covectorVolume_compLinearMap {T S ι : Type*} [AddCommGroup T] [Module ℝ T]
    [AddCommGroup S] [Module ℝ S] [Fintype ι] [DecidableEq ι]
    (p : ι → T →ₗ[ℝ] ℂ) (L : S →ₗ[ℝ] T) :
    (covectorVolume p).compLinearMap L = covectorVolume (fun i => (p i).comp L) := by
  ext v
  simp only [AlternatingMap.compLinearMap_apply, covectorVolume_apply, LinearMap.comp_apply]

lemma referencePole_pair_zero (k : ℕ) :
    (covectorVolume (coordinatePair (0 : Fin (k+1)))).compLinearMap
      (sphereTangent (referencePole k)).subtype = 0 := by
  ext v
  simp only [AlternatingMap.compLinearMap_apply, covectorVolume_apply, Matrix.det_fin_two, Matrix.of_apply,
    coordinatePair, Matrix.cons_val_zero, Matrix.cons_val_one, realCoordinate_apply,
    imagCoordinate_apply, AlternatingMap.zero_apply]
  have h0 := (referencePole_tangent_iff _).mp (v 0).property
  have h1 := (referencePole_tangent_iff _).mp (v 1).property
  simp [h0,h1]

lemma referencePole_twoForm (k : ℕ) :
    tangentForm (referencePole k)
      (extDeriv (oneForm (dcLinear (normEnergy (k+1)))) (referencePole k)).toAlternatingMap =
      ∑ j : Fin k, covectorVolume (fun i =>
        (coordinatePair j.succ i).comp (sphereTangent (referencePole k)).subtype) := by
  rw [extDeriv_normEnergy_covectors, Fin.sum_univ_succ]
  change ((covectorVolume (coordinatePair 0) + ∑ j : Fin k, covectorVolume (coordinatePair j.succ))).compLinearMap _ = _
  ext v
  simp only [AlternatingMap.compLinearMap_apply, AlternatingMap.add_apply,
    alternatingMap_sum_apply]
  have hz := congrArg (fun a => a v) (referencePole_pair_zero k)
  change covectorVolume (coordinatePair 0) (fun i => (v i : ComplexEuclidean (k+1))) = 0 at hz
  simp only [Submodule.subtype_apply]
  rw [hz, zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [covectorVolume_apply, LinearMap.comp_apply, Submodule.subtype_apply]

lemma oneForm_covectorVolume {T : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T]
    [NormedSpace ℝ T] [IsScalarTower ℝ ℂ T]
    (a : T → T →L[ℝ] ℂ) (x : T) :
    (oneForm a x).toAlternatingMap = covectorVolume (fun _ : Fin 1 => (a x).toLinearMap) := by
  ext v
  simp [covectorVolume_apply, Matrix.det_unique, oneForm_apply]

lemma referencePole_oneForm (k : ℕ) :
    tangentForm (referencePole k) (oneForm (dcLinear (normEnergy (k+1))) (referencePole k)).toAlternatingMap =
      (1/2 : ℂ) • covectorVolume (fun _ : Fin 1 =>
        (imagCoordinate (0 : Fin (k+1))).comp (sphereTangent (referencePole k)).subtype) := by
  ext v
  change dcLinear (normEnergy (k+1)) (referencePole k) (v 0) = _
  rw [dcLinear_apply, dc_normEnergy, referencePole_inner]
  simp [covectorVolume_apply, Matrix.det_unique, Complex.mul_re]
  ring

/-- At the standard pole, the reference boundary form is the determinant of
the positively ordered tangent covectors, with the exact k!/2 coefficient. -/
theorem referencePole_boundary (k : ℕ) :
    wedge (tangentForm (referencePole k)
      (oneForm (dcLinear (normEnergy (k+1))) (referencePole k)).toAlternatingMap)
      (wedgePower (tangentForm (referencePole k)
        (extDeriv (oneForm (dcLinear (normEnergy (k+1)))) (referencePole k)).toAlternatingMap) k) =
    ((k.factorial : ℂ)/2) • covectorVolume
      (Sum.elim
        (fun _ : Fin 1 => (imagCoordinate (0 : Fin (k+1))).comp (sphereTangent (referencePole k)).subtype)
        (pairedCovectors (fun j : Fin k => fun i =>
          (coordinatePair j.succ i).comp (sphereTangent (referencePole k)).subtype))) := by
  rw [referencePole_oneForm, referencePole_twoForm, wedgePower_sum_pairs_top,
    wedge_smul_left, wedge_smul_right, wedge_covectorVolume, smul_smul]
  congr 1
  ring

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ReferencePoleFrame -/
section
namespace OAI

open Complex
open scoped BigOperators

namespace Mahler

noncomputable def poleFrameVector (k : ℕ) : Fin 1 ⊕ WedgePowerSlots k → ComplexEuclidean (k+1) :=
  Sum.elim (fun _ => EuclideanSpace.single 0 I)
    (fun s => EuclideanSpace.single (pairSlotEquiv k s).1.succ
      (if (pairSlotEquiv k s).2 = 0 then 1 else I))

lemma poleFrameVector_tangent {k : ℕ} (s : Fin 1 ⊕ WedgePowerSlots k) :
    poleFrameVector k s ∈ sphereTangent (referencePole k) := by
  rw [referencePole_tangent_iff]
  cases s <;> simp [poleFrameVector]

noncomputable def poleTangentFrame (k : ℕ) :
    Fin 1 ⊕ WedgePowerSlots k → sphereTangent (referencePole k) :=
  fun s => ⟨poleFrameVector k s, poleFrameVector_tangent s⟩

lemma pole_covector_matrix (k : ℕ) :
    Matrix.of (fun a b : Fin 1 ⊕ WedgePowerSlots k =>
      (Sum.elim
        (fun _ : Fin 1 => (imagCoordinate (0 : Fin (k+1))).comp (sphereTangent (referencePole k)).subtype)
        (pairedCovectors (fun j : Fin k => fun i =>
          (coordinatePair j.succ i).comp (sphereTangent (referencePole k)).subtype))) b
        (poleTangentFrame k a)) = (1 : Matrix (Fin 1 ⊕ WedgePowerSlots k) (Fin 1 ⊕ WedgePowerSlots k) ℂ) := by
  ext a b
  simp only [Matrix.of_apply]
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      simp [poleTangentFrame, poleFrameVector, Matrix.one_apply]
      exact Subsingleton.elim _ _
    | inr b =>
      obtain ⟨j,β,hb⟩ : ∃ j β, pairSlotEquiv k b = (j,β) := ⟨_,_,rfl⟩
      fin_cases β <;> simp [pairedCovectors, hb, coordinatePair, poleTangentFrame,
        poleFrameVector]
  | inr a =>
    cases b with
    | inl b => simp [poleTangentFrame, poleFrameVector]
    | inr b =>
      obtain ⟨i,α,ha⟩ : ∃ i α, pairSlotEquiv k a = (i,α) := ⟨_,_,rfl⟩
      obtain ⟨j,β,hb⟩ : ∃ j β, pairSlotEquiv k b = (j,β) := ⟨_,_,rfl⟩
      have hab : a = b ↔ i = j ∧ α = β := by
        rw [← (pairSlotEquiv k).injective.eq_iff, ha, hb, Prod.mk.injEq]
      fin_cases α <;> fin_cases β <;>
        simp [pairedCovectors, poleTangentFrame, poleFrameVector, ha, hb, coordinatePair,
          PiLp.single_apply, Matrix.one_apply, hab, eq_comm] <;> split_ifs <;> simp_all

lemma referencePole_boundary_value (k : ℕ) :
    wedge (tangentForm (referencePole k)
      (oneForm (dcLinear (normEnergy (k+1))) (referencePole k)).toAlternatingMap)
      (wedgePower (tangentForm (referencePole k)
        (extDeriv (oneForm (dcLinear (normEnergy (k+1)))) (referencePole k)).toAlternatingMap) k)
      (poleTangentFrame k) = (k.factorial : ℂ)/2 := by
  rw [referencePole_boundary]
  simp only [AlternatingMap.smul_apply, smul_eq_mul, covectorVolume_apply,
    pole_covector_matrix, Matrix.det_one, mul_one]

lemma ambientFinEquiv_real_zero (k : ℕ) :
    ambientFinEquiv k (Sum.inl 0) = 0 := by
  apply Fin.ext
  rfl

lemma ambientFinEquiv_imag_zero (k : ℕ) :
    ambientFinEquiv k (Sum.inl 1) = (boundaryFinEquiv k (Sum.inl 0)).succ := by
  apply Fin.ext
  rfl

lemma ambientFinEquiv_tail (k : ℕ) (s : WedgePowerSlots k) :
    ambientFinEquiv k (Sum.inr s) = (boundaryFinEquiv k (Sum.inr s)).succ := by
  apply Fin.ext
  change 2 + (powerFinEquiv k s).val = (1 + (powerFinEquiv k s).val) + 1
  omega

noncomputable def poleFrameFin (k : ℕ) : Fin (2*k+1) → ComplexEuclidean (k+1) :=
  poleFrameVector k ∘ (boundaryFinEquiv k).symm

lemma poleFrameFin_volume (k : ℕ) :
    sphereVolume k (Matrix.vecCons (referencePole k) (poleFrameFin k)) = 1 := by
  have he : (Matrix.vecCons (referencePole k) (poleFrameFin k)) ∘ ambientFinEquiv k =
      (interleavedBasis : WedgePowerSlots (k+1) → ComplexEuclidean (k+1)) := by
    funext s
    cases s with
    | inl j =>
      fin_cases j
      · change Matrix.vecCons (referencePole k) (poleFrameFin k) (ambientFinEquiv k (Sum.inl 0)) = _
        rw [ambientFinEquiv_real_zero]
        simp [Matrix.vecCons, referencePole, interleavedBasis, pairSlotEquiv]
        rfl
      · change Matrix.vecCons (referencePole k) (poleFrameFin k) (ambientFinEquiv k (Sum.inl 1)) = _
        rw [ambientFinEquiv_imag_zero]
        simp [Matrix.vecCons, poleFrameFin, interleavedBasis, pairSlotEquiv, poleFrameVector]
        rfl
    | inr s =>
      change Matrix.vecCons (referencePole k) (poleFrameFin k) (ambientFinEquiv k (Sum.inr s)) = _
      rw [ambientFinEquiv_tail]
      simp [Matrix.vecCons, poleFrameFin, interleavedBasis, pairSlotEquiv, poleFrameVector]
      rfl
  simp only [sphereVolume, AlternatingMap.domDomCongr_apply, he, interleavedVolume_basis]

lemma referencePole_boundaryFin_value (k : ℕ) :
    boundaryFormFin (dcLinear (normEnergy (k+1))) (referencePole k) (poleFrameFin k) =
      (k.factorial : ℂ)/2 := by
  have h := referencePole_boundary_value k
  have he : (poleFrameFin k ∘ boundaryFinEquiv k) = poleFrameVector k := by
    ext s; simp [poleFrameFin]
  simp only [boundaryFormFin, AlternatingMap.domDomCongr_apply, he]
  simpa only [tangentForm, ← wedgePower_compLinearMap, ← wedge_compLinearMap,
    AlternatingMap.compLinearMap_apply, Submodule.subtype_apply, poleTangentFrame] using h

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ReferenceSphereIntegral -/
section
namespace OAI

open Complex MeasureTheory Metric
open scoped BigOperators

namespace Mahler

lemma exists_unitary_referencePole {k : ℕ} {x : ComplexEuclidean (k+1)}
    (hx : ‖x‖ = 1) :
    ∃ L : ComplexEuclidean (k+1) ≃ₗᵢ[ℂ] ComplexEuclidean (k+1), L (referencePole k) = x := by
  classical
  have hv : Orthonormal ℂ (({0} : Set (Fin (k+1))).domRestrict (fun _ => x)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext (by simpa using i.property.trans j.property.symm)
    simp [hij, Set.domRestrict, inner_self_eq_norm_sq_to_K, hx]
  obtain ⟨b,hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp [ComplexEuclidean])
  refine ⟨b.repr.symm, ?_⟩
  rw [referencePole, b.repr_symm_single]
  exact hb 0 (Set.mem_singleton 0)

lemma sphereVolume_unitary {k : ℕ}
    (L : ComplexEuclidean (k+1) ≃ₗᵢ[ℂ] ComplexEuclidean (k+1))
    (v : Fin ((2*k+1)+1) → ComplexEuclidean (k+1)) :
    sphereVolume k (L ∘ v) = sphereVolume k v := by
  have h := congrArg (fun A => A (v ∘ ambientFinEquiv k)) (interleavedVolume_unitary L)
  simpa only [sphereVolume, AlternatingMap.domDomCongr_apply,
    AlternatingMap.compLinearMap_apply, Function.comp_def, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv] using h

lemma normEnergy_boundaryFin_unitary {k : ℕ}
    (L : ComplexEuclidean (k+1) ≃ₗᵢ[ℂ] ComplexEuclidean (k+1))
    (x : ComplexEuclidean (k+1)) (v : Fin (2*k+1) → ComplexEuclidean (k+1)) :
    boundaryFormFin (dcLinear (normEnergy (k+1))) (L x) (L ∘ v) =
      boundaryFormFin (dcLinear (normEnergy (k+1))) x v := by
  have h := congrArg (fun A => A (v ∘ boundaryFinEquiv k)) (normEnergy_boundary_unitary L x k)
  simpa only [boundaryFormFin, AlternatingMap.domDomCongr_apply,
    AlternatingMap.compLinearMap_apply, Function.comp_def, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv] using h

lemma reference_boundaryFin_on_tangent {k : ℕ} {x : ComplexEuclidean (k+1)}
    (hx : ‖x‖ = 1) (v : Fin (2*k+1) → ComplexEuclidean (k+1))
    (hv : ∀ i, inner ℝ x (v i) = 0) :
    boundaryFormFin (dcLinear (logTau (coordinateMap (k+1)))) x v =
      boundaryFormFin (dcLinear (normEnergy (k+1))) x v := by
  let w : Fin 1 ⊕ WedgePowerSlots k → sphereTangent x := fun s =>
    ⟨v (boundaryFinEquiv k s), Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hv _)⟩
  have h := congrArg (fun A => A w) (reference_sphere_boundaryForm hx k)
  simpa only [boundaryFormFin, AlternatingMap.domDomCongr_apply, tangentForm,
    ← wedgePower_compLinearMap, ← wedge_compLinearMap, AlternatingMap.compLinearMap_apply,
    Submodule.subtype_apply, w, Function.comp_def] using h

/-- The actual reference logarithmic boundary form has the constant outward
sphere density k!/2 in complex dimension k+1. -/
theorem reference_boundary_density {k : ℕ} {x : ComplexEuclidean (k+1)} (hx : ‖x‖ = 1) :
    orientedDensity (sphereFrame k) (sphereVolume k)
      (boundaryFormFin (dcLinear (logTau (coordinateMap (k+1)))) x) x =
      (k.factorial : ℂ)/2 := by
  obtain ⟨L,hL⟩ := exists_unitary_referencePole hx
  let v := L ∘ poleFrameFin k
  have hv0 (i : Fin (2*k+1)) : inner ℝ (referencePole k) (poleFrameFin k i) = 0 := by
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (poleFrameVector_tangent _)
  have hv (i : Fin (2*k+1)) : inner ℝ x (v i) = 0 := by
    rw [← hL]
    exact (unitary_real_inner L _ _).trans (hv0 i)
  have hvol : sphereVolume k (Matrix.vecCons x v) = 1 := by
    have he : Matrix.vecCons x v = L ∘ Matrix.vecCons (referencePole k) (poleFrameFin k) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [Matrix.vecCons] using hL.symm
      · rfl
    rw [he, sphereVolume_unitary, poleFrameFin_volume]
  have hb : boundaryFormFin (dcLinear (logTau (coordinateMap (k+1)))) x v =
      (k.factorial : ℂ)/2 := by
    rw [reference_boundaryFin_on_tangent hx v hv, ← hL]
    exact (normEnergy_boundaryFin_unitary L (referencePole k) (poleFrameFin k)).trans
      (referencePole_boundaryFin_value k)
  have h := orientedDensity_spec (sphereFrame k) (sphereVolume k) (sphereVolume_frame_ne_zero k)
    (boundaryFormFin (dcLinear (logTau (coordinateMap (k+1)))) x) hx v hv
  rw [hvol, mul_one, hb] at h
  exact h.symm

/-- Integration of the reference boundary form against Euclidean
sphere area, with outward orientation and the dc convention. -/
theorem reference_boundary_flux (k : ℕ) :
    sphereFlux k (boundaryFormFin (dcLinear (logTau (coordinateMap (k+1))))) =
      Real.pi^(k+1) := by
  unfold sphereFlux
  convert reference_sphere_density_integral (k+1) (by omega) using 1
  apply integral_congr_ae
  filter_upwards [] with x
  have hx : ‖(x : ComplexEuclidean (k+1))‖ = 1 := by
    simpa only [mem_sphere_iff_norm, sub_zero] using x.property
  rw [reference_boundary_density hx]
  simp

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SphereDensityRestriction -/
section
namespace OAI

open Complex
namespace Mahler

/-- Pointwise adapted tangent frames suffice; no global tangent frame is
chosen or assumed continuous. -/
theorem exists_outward_tangent_frame {k : ℕ} {x : ComplexEuclidean (k+1)} (hx : ‖x‖ = 1) :
    ∃ v : Fin (2*k+1) → ComplexEuclidean (k+1),
      (∀ i, inner ℝ x (v i) = 0) ∧ sphereVolume k (Matrix.vecCons x v) = 1 := by
  obtain ⟨L,hL⟩ := exists_unitary_referencePole hx
  refine ⟨L ∘ poleFrameFin k, ?_, ?_⟩
  · intro i
    rw [← hL]
    exact (unitary_real_inner L _ _).trans
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (poleFrameVector_tangent _))
  · have he : Matrix.vecCons x (L ∘ poleFrameFin k) =
        L ∘ Matrix.vecCons (referencePole k) (poleFrameFin k) := by
      funext i
      refine Fin.cases ?_ (fun _ => rfl) i
      simpa [Matrix.vecCons] using hL.symm
    rw [he, sphereVolume_unitary, poleFrameFin_volume]

/-- The ambient cofactor formula depends only on the actual tangent
restriction of the boundary form. -/
theorem orientedDensity_congr_on_tangent {k : ℕ} {x : ComplexEuclidean (k+1)}
    (hx : ‖x‖ = 1)
    {B C : ComplexEuclidean (k+1) [⋀^Fin (2*k+1)]→ₗ[ℝ] ℂ}
    (h : ∀ v : Fin (2*k+1) → ComplexEuclidean (k+1),
      (∀ i, inner ℝ x (v i) = 0) → B v = C v) :
    orientedDensity (sphereFrame k) (sphereVolume k) B x =
      orientedDensity (sphereFrame k) (sphereVolume k) C x := by
  obtain ⟨v,hv,hvol⟩ := exists_outward_tangent_frame hx
  have hB := orientedDensity_spec (sphereFrame k) (sphereVolume k)
    (sphereVolume_frame_ne_zero k) B hx v hv
  have hC := orientedDensity_spec (sphereFrame k) (sphereVolume k)
    (sphereVolume_frame_ne_zero k) C hx v hv
  rw [hvol, mul_one] at hB hC
  rw [← hB, ← hC, h v hv]

lemma orientedDensity_zero {k : ℕ} (x : ComplexEuclidean (k+1)) :
    orientedDensity (sphereFrame k) (sphereVolume k) 0 x = 0 := by
  simp [orientedDensity]

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.FluxVariation -/
section
namespace OAI

open Complex

namespace Mahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
lemma oneForm_add [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (a b : E → E →L[ℝ] ℂ) : oneForm (a+b) = oneForm a + oneForm b := by
  funext x
  ext v
  rfl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
lemma oneForm_smul [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (c : ℝ) (a : E → E →L[ℝ] ℂ) : oneForm (c • a) = c • oneForm a := by
  funext x
  ext v
  rfl

lemma extDeriv_oneForm_affine {a b : E → E →L[ℝ] ℂ} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (t : ℝ) :
    extDeriv (oneForm (a+t • b)) x =
      extDeriv (oneForm a) x + t • extDeriv (oneForm b) x := by
  rw [oneForm_add, oneForm_smul, extDeriv_add (differentiableAt_oneForm ha)
    ((differentiableAt_oneForm hb).const_smul t), extDeriv_smul]

/-- Actual parameter derivative of the boundary form, at each vector tuple.
The spatial derivatives are exterior derivatives. -/
theorem hasDerivAt_boundaryForm {a b : E → E →L[ℝ] ℂ} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (S : Submodule ℝ E) (t : ℝ) (k : ℕ) (v : Fin 1 ⊕ WedgePowerSlots k → S) :
    HasDerivAt
      (fun s => wedge
        ((oneForm (a+s • b) x).toAlternatingMap.compLinearMap S.subtype)
        (wedgePower ((extDeriv (oneForm (a+s • b)) x).toAlternatingMap.compLinearMap S.subtype) k) v)
      ((wedge ((oneForm b x).toAlternatingMap.compLinearMap S.subtype)
        (wedgePower ((extDeriv (oneForm (a+t • b)) x).toAlternatingMap.compLinearMap S.subtype) k) +
        wedge ((oneForm (a+t • b) x).toAlternatingMap.compLinearMap S.subtype)
          (wedgePowerVariation
            ((extDeriv (oneForm (a+t • b)) x).toAlternatingMap.compLinearMap S.subtype)
            ((extDeriv (oneForm b) x).toAlternatingMap.compLinearMap S.subtype) k)) v) t := by
  apply hasDerivAt_wedge_eval
  · intro w
    change HasDerivAt (fun s : ℝ => a x (w 0) + s • b x (w 0)) (b x (w 0)) t
    have hh := (hasDerivAt_const t (a x (w 0))).add ((hasDerivAt_id t).smul_const (b x (w 0)))
    change HasDerivAt (fun s : ℝ => a x (w 0) + s • b x (w 0)) (0 + (1 : ℝ) • b x (w 0)) t at hh
    simpa only [zero_add, one_smul] using hh
  · apply hasDerivAt_wedgePower_eval
    intro w
    simp only [extDeriv_oneForm_affine ha hb]
    change HasDerivAt
      (fun s : ℝ => extDeriv (oneForm a) x (fun i => (w i : E)) +
        s • extDeriv (oneForm b) x (fun i => (w i : E)))
      (extDeriv (oneForm b) x (fun i => (w i : E))) t
    have hh := (hasDerivAt_const t (extDeriv (oneForm a) x (fun i => (w i : E)))).add
      ((hasDerivAt_id t).smul_const (extDeriv (oneForm b) x (fun i => (w i : E))))
    change HasDerivAt (fun s : ℝ => extDeriv (oneForm a) x (fun i => (w i : E)) + s • extDeriv (oneForm b) x (fun i => (w i : E))) (0 + (1 : ℝ) • extDeriv (oneForm b) x (fun i => (w i : E))) t at hh
    simpa only [zero_add, one_smul] using hh

/-- The first variation term vanishes for the homogeneous path.
The remaining term is displayed explicitly; this is not flux constancy. -/
theorem MassHypotheses.sphere_boundaryForm_derivative {n N m : ℕ}
    {U : Set (ComplexEuclidean n)} {f : Fin N → ComplexEuclidean n → ℂ}
    {G : Fin N → MvPolynomial (Fin n) ℂ} (h : MassHypotheses n N m U f G)
    {z : ComplexEuclidean n} (hz : z ≠ 0) (t : ℝ)
    (v : Fin 1 ⊕ WedgePowerSlots (n-1) → sphereTangent z) :
    HasDerivAt
      (fun s => wedge
        (tangentForm z (oneForm (alphaPath (polynomialMap G) (coordinateMap n) m s) z).toAlternatingMap)
        (wedgePower (tangentForm z
          (extDeriv (oneForm (alphaPath (polynomialMap G) (coordinateMap n) m s)) z).toAlternatingMap) (n-1)) v)
      (wedge
        (tangentForm z (oneForm (alphaPath (polynomialMap G) (coordinateMap n) m t) z).toAlternatingMap)
        (wedgePowerVariation
          (tangentForm z (extDeriv (oneForm (alphaPath (polynomialMap G) (coordinateMap n) m t)) z).toAlternatingMap)
          (tangentForm z (extDeriv (oneForm (betaLinear (polynomialMap G) (coordinateMap n) m)) z).toAlternatingMap)
          (n-1)) v) t := by
  have hfG := polynomialMap_differentiable G
  have htG := tau_pos_of_component_ne_zero (f := polynomialMap G) (x := z) (h.leading_nonzero z hz)
  have hdG := differentiableAt_dcLinear (contDiffAt_logTau_of_open isOpen_univ (Set.mem_univ z)
    (fun j => (hfG j).differentiableOn) htG)
  have hd0 := differentiableAt_dcLinear (contDiffAt_logTau_of_open isOpen_univ (Set.mem_univ z)
    (fun j => (coordinateMap_differentiable n j).differentiableOn) (coordinateMap_tau_pos hz))
  have hdA : DifferentiableAt ℝ ((m : ℝ) • dcLinear (logTau (coordinateMap n))) z := hd0.const_smul _
  have hdB : DifferentiableAt ℝ (betaLinear (polynomialMap G) (coordinateMap n) m) z :=
    hdG.sub hdA
  have hh := hasDerivAt_boundaryForm hdA hdB (sphereTangent z) t (n-1) v
  change HasDerivAt _
    ((wedge (tangentForm z (oneForm (betaLinear (polynomialMap G) (coordinateMap n) m) z).toAlternatingMap)
      (wedgePower (tangentForm z
        (extDeriv (oneForm (alphaPath (polynomialMap G) (coordinateMap n) m t)) z).toAlternatingMap) (n-1))) v + _) t at hh
  rw [h.sphere_beta_wedge_power_zero hz t] at hh
  convert hh using 1 <;> simp only [tangentForm, AlternatingMap.zero_apply, zero_add]
  all_goals rfl

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.HomogeneousSphereIntegral -/
section
namespace OAI

open Complex MeasureTheory Metric

namespace Mahler

lemma boundaryFormFin_smul {k : ℕ}
    (a : ComplexEuclidean (k+1) → ComplexEuclidean (k+1) →L[ℝ] ℂ) (c : ℝ)
    (x : ComplexEuclidean (k+1)) :
    boundaryFormFin (c • a) x = (c : ℂ)^(k+1) • boundaryFormFin a x := by
  have ho : (oneForm (c • a) x).toAlternatingMap = (c : ℂ) • (oneForm a x).toAlternatingMap := by
    ext v
    simp [oneForm_apply, Complex.real_smul]
  have hd : (extDeriv (oneForm (c • a)) x).toAlternatingMap =
      (c : ℂ) • (extDeriv (oneForm a) x).toAlternatingMap := by
    rw [oneForm_smul, extDeriv_smul]
    ext v
    simp [Complex.real_smul]
  unfold boundaryFormFin
  rw [ho, hd, wedgePower_smul, wedge_smul_left, wedge_smul_right, smul_smul, ← pow_succ']
  ext v
  rfl

/-- The flux along the one-form deformation. -/
noncomputable def homogeneousPathFlux (k N m : ℕ)
    (G : Fin N → MvPolynomial (Fin (k+1)) ℂ) (t : ℝ) : ℝ :=
  sphereFlux k (boundaryFormFin (alphaPath (polynomialMap G) (coordinateMap (k+1)) m t))

/-- The actual homogeneous endpoint, with no flux-constancy premise. -/
noncomputable def homogeneousSphereFlux (k N : ℕ)
    (G : Fin N → MvPolynomial (Fin (k+1)) ℂ) : ℝ :=
  sphereFlux k (boundaryFormFin (dcLinear (logTau (polynomialMap G))))

lemma alphaPath_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → E → ℂ) (g : κ → E → ℂ) (m : ℕ) :
    alphaPath f g m 0 = (m : ℝ) • dcLinear (logTau g) := by
  funext x
  simp [alphaPath]
  exact zero_smul ℝ (betaLinear f g m x)

lemma alphaPath_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → E → ℂ) (g : κ → E → ℂ) (m : ℕ) :
    alphaPath f g m 1 = dcLinear (logTau f) := by
  funext x
  simp [alphaPath, betaLinear]

theorem homogeneousPathFlux_zero (k N m : ℕ)
    (G : Fin N → MvPolynomial (Fin (k+1)) ℂ) :
    homogeneousPathFlux k N m G 0 = (Real.pi * (m : ℝ))^(k+1) := by
  unfold homogeneousPathFlux sphereFlux
  simp only [alphaPath_zero, boundaryFormFin_smul]
  have he : (fun x : sphere (0 : ComplexEuclidean (k+1)) 1 =>
      (orientedDensity (sphereFrame k) (sphereVolume k)
        ((↑(m : ℝ) : ℂ)^(k+1) • boundaryFormFin (dcLinear (logTau (coordinateMap (k+1)))) x) x).re) =
      (fun x : sphere (0 : ComplexEuclidean (k+1)) 1 =>
        (m : ℝ)^(k+1) * (orientedDensity (sphereFrame k) (sphereVolume k)
          (boundaryFormFin (dcLinear (logTau (coordinateMap (k+1)))) x) x).re) := by
    funext x
    rw [orientedDensity_smul, ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [he, integral_const_mul]
  change (m : ℝ)^(k+1) * sphereFlux k (boundaryFormFin (dcLinear (logTau (coordinateMap (k+1))))) = _
  rw [reference_boundary_flux, mul_pow, mul_comm]

lemma homogeneousPathFlux_one (k N m : ℕ)
    (G : Fin N → MvPolynomial (Fin (k+1)) ℂ) :
    homogeneousPathFlux k N m G 1 = homogeneousSphereFlux k N G := by
  simp only [homogeneousPathFlux, homogeneousSphereFlux, alphaPath_one]

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.HomogeneousDensityVariation -/
section
namespace OAI

open Complex

namespace Mahler

lemma wedgePowerVariation_compLinearMap {T S : Type*}
    [AddCommGroup T] [Module ℝ T] [AddCommGroup S] [Module ℝ S]
    (L : S →ₗ[ℝ] T) (a da : T [⋀^Fin 2]→ₗ[ℝ] ℂ) (k : ℕ) :
    (wedgePowerVariation a da k).compLinearMap L =
      wedgePowerVariation (a.compLinearMap L) (da.compLinearMap L) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hadd {ι : Type} (A C : T [⋀^ι]→ₗ[ℝ] ℂ) :
        (A+C).compLinearMap L = A.compLinearMap L + C.compLinearMap L := by ext v; rfl
    simp only [wedgePowerVariation]
    have h1 := wedge_compLinearMap L da (wedgePower a k)
    have h2 := wedge_compLinearMap L a (wedgePowerVariation a da k)
    rw [wedgePower_compLinearMap] at h1
    rw [ih] at h2
    exact congrArg₂ (fun A B => A+B) h1 h2

/-- The residual variation, retaining all terms and the actual exterior
spatial derivatives. Its sphere integral has not been asserted to vanish. -/
noncomputable def boundaryResidualFin {k : ℕ}
    (a b : ComplexEuclidean (k+1) → ComplexEuclidean (k+1) →L[ℝ] ℂ)
    (x : ComplexEuclidean (k+1)) :
    ComplexEuclidean (k+1) [⋀^Fin (2*k+1)]→ₗ[ℝ] ℂ :=
  (wedge (oneForm a x).toAlternatingMap
    (wedgePowerVariation (extDeriv (oneForm a) x).toAlternatingMap
      (extDeriv (oneForm b) x).toAlternatingMap k)).domDomCongr (boundaryFinEquiv k)

/-- Pointwise parameter derivative of the actual oriented sphere density.
The horizontal term is eliminated; the residual is kept explicit. -/
theorem MassHypotheses.sphere_density_derivative {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+1))} {f : Fin N → ComplexEuclidean (k+1) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+1)) ℂ} (h : MassHypotheses (k+1) N m U f G)
    {x : ComplexEuclidean (k+1)} (hx : ‖x‖ = 1) (t : ℝ) :
    HasDerivAt
      (fun s => orientedDensity (sphereFrame k) (sphereVolume k)
        (boundaryFormFin (alphaPath (polynomialMap G) (coordinateMap (k+1)) m s) x) x)
      (orientedDensity (sphereFrame k) (sphereVolume k)
        (boundaryResidualFin (alphaPath (polynomialMap G) (coordinateMap (k+1)) m t)
          (betaLinear (polynomialMap G) (coordinateMap (k+1)) m) x) x) t := by
  obtain ⟨v,hv,hvol⟩ := exists_outward_tangent_frame hx
  let w : Fin 1 ⊕ WedgePowerSlots k → sphereTangent x := fun s =>
    ⟨v (boundaryFinEquiv k s), Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hv _)⟩
  have hxn : x ≠ 0 := by intro he; simp [he] at hx
  have hd := h.sphere_boundaryForm_derivative hxn t w
  have hval (B : ComplexEuclidean (k+1) [⋀^Fin (2*k+1)]→ₗ[ℝ] ℂ) :
      B v = orientedDensity (sphereFrame k) (sphereVolume k) B x := by
    simpa only [hvol, mul_one] using orientedDensity_spec (sphereFrame k)
      (sphereVolume k) (sphereVolume_frame_ne_zero k) B hx v hv
  have he : HasDerivAt
      (fun s => boundaryFormFin (alphaPath (polynomialMap G) (coordinateMap (k+1)) m s) x v)
      (boundaryResidualFin (alphaPath (polynomialMap G) (coordinateMap (k+1)) m t)
        (betaLinear (polynomialMap G) (coordinateMap (k+1)) m) x v) t := by
    simp only [boundaryFormFin, boundaryResidualFin,
      AlternatingMap.domDomCongr_apply, tangentForm, ← wedgePower_compLinearMap,
      ← wedgePowerVariation_compLinearMap, ← wedge_compLinearMap,
      AlternatingMap.compLinearMap_apply, Submodule.subtype_apply, w, Function.comp_def] at hd ⊢
    convert hd using 1 <;> rfl
  simpa only [hval] using he

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.HomogeneousSmoothForms -/
section
namespace OAI

open Complex

namespace Mahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- The required local smoothness follows from the literal holomorphic data,
for every finite order, wherever tau is positive. -/
lemma contDiffAt_logTau_order [FiniteDimensional ℂ E]
    {ι : Type*} [Fintype ι] {f : ι → E → ℂ} {U : Set E} {x : E}
    (q : ℕ) (hU : IsOpen U) (hx : x ∈ U)
    (hf : ∀ j, DifferentiableOn ℂ (f j) U) (ht : 0 < tau f x) :
    ContDiffAt ℝ q (logTau f) x := by
  have hc (j : ι) : ContDiffAt ℝ q (f j) x :=
    ((contDiffOn_nat_of_differentiableOn_open hU q (hf j)).contDiffAt
      (hU.mem_nhds hx)).restrict_scalars ℝ
  have he : ContDiffAt ℝ q (energy f) x := by
    apply ContDiffAt.sum
    intro j hj
    exact (Complex.conjCLE.contDiff.contDiffAt.comp x (hc j)).mul (hc j)
  rw [logTau_eq]
  exact ((Complex.contDiffAt_log (x := energy f x) (n := q) (by
    rw [energy_eq_tau]; exact Complex.ofReal_mem_slitPlane.mpr ht)).restrict_scalars ℝ).comp x he

lemma contDiffAt_dcLinear_order {u : E → ℂ} {x : E} (q : ℕ)
    (hu : ContDiffAt ℝ (q+1) u x) : ContDiffAt ℝ q (dcLinear u) x := by
  have hd : ContDiffAt ℝ q (fderiv ℝ u) x := hu.fderiv_right (by norm_cast)
  exact (hd.clm_comp contDiffAt_const).const_smul (-1 / 4 : ℂ)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
lemma contDiffAt_oneForm_order [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {a : E → E →L[ℝ] ℂ} {x : E} (q : ℕ)
    (ha : ContDiffAt ℝ q a x) : ContDiffAt ℝ q (oneForm a) x :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1)).toContinuousLinearEquiv.contDiff.contDiffAt.comp x ha

theorem MassHypotheses.alpha_beta_contDiffAt {n N m : ℕ}
    {U : Set (ComplexEuclidean n)} {f : Fin N → ComplexEuclidean n → ℂ}
    {G : Fin N → MvPolynomial (Fin n) ℂ} (h : MassHypotheses n N m U f G)
    {z : ComplexEuclidean n} (hz : z ≠ 0) (t : ℝ) (q : ℕ) :
    ContDiffAt ℝ q (alphaPath (polynomialMap G) (coordinateMap n) m t) z ∧
    ContDiffAt ℝ q (betaLinear (polynomialMap G) (coordinateMap n) m) z := by
  have hg := contDiffAt_dcLinear_order q (contDiffAt_logTau_order (q+1)
    isOpen_univ (Set.mem_univ z)
    (fun j => (polynomialMap_differentiable G j).differentiableOn)
    (tau_pos_of_component_ne_zero (h.leading_nonzero z hz)))
  have h0 := contDiffAt_dcLinear_order q (contDiffAt_logTau_order (q+1)
    isOpen_univ (Set.mem_univ z)
    (fun j => (coordinateMap_differentiable n j).differentiableOn)
    (coordinateMap_tau_pos hz))
  have hb := hg.sub (h0.const_smul (m : ℝ))
  exact ⟨(h0.const_smul (m : ℝ)).add (hb.const_smul t), hb⟩

/-- The d squared term vanishes along the homogeneous path; no
closedness or higher smoothness premise is added. -/
theorem MassHypotheses.alphaPath_extDeriv_extDeriv {n N m : ℕ}
    {U : Set (ComplexEuclidean n)} {f : Fin N → ComplexEuclidean n → ℂ}
    {G : Fin N → MvPolynomial (Fin n) ℂ} (h : MassHypotheses n N m U f G)
    {z : ComplexEuclidean n} (hz : z ≠ 0) (t : ℝ) :
    extDeriv (extDeriv (oneForm (alphaPath (polynomialMap G) (coordinateMap n) m t))) z = 0 := by
  apply extDeriv_extDeriv_apply
    (contDiffAt_oneForm_order 2 (h.alpha_beta_contDiffAt hz t 2).1)
  norm_num

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ClosedWedgePowers -/
section
namespace OAI

namespace Mahler
variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [Fintype J]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
lemma continuousReindex_finCongr_extDeriv [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] {p q : ℕ} (h : p = q)
    (A : E → E [⋀^Fin p]→L[ℝ] ℂ) (x : E) :
    extDeriv (fun y => continuousReindex (finCongr h) (A y)) x =
      continuousReindex (finCongr (congrArg (·+1) h)) (extDeriv A x) := by
  subst q
  rfl

noncomputable def basisContinuousWedgePower (basis : Module.Basis J ℝ E)
    (A : E [⋀^Fin 2]→L[ℝ] ℂ) : (k : ℕ) → E [⋀^Fin (2*k)]→L[ℝ] ℂ
  | 0 => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1
  | k+1 => continuousReindex (finCongr (by omega))
      (continuousWedgeFin basis A (basisContinuousWedgePower basis A k))

lemma basisContinuousWedgePower_toAlternatingMap (basis : Module.Basis J ℝ E)
    (A : E [⋀^Fin 2]→L[ℝ] ℂ) (k : ℕ) :
    (basisContinuousWedgePower basis A k).toAlternatingMap =
      (wedgePower A.toAlternatingMap k).domDomCongr (powerFinEquiv k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [basisContinuousWedgePower, continuousReindex_toAlternatingMap,
      continuousWedgeFin_toAlternatingMap, ih, powerFinEquiv]
    have he := wedge_reindex basis (Equiv.refl (Fin 2)) (powerFinEquiv k)
      A.toAlternatingMap (wedgePower A.toAlternatingMap k)
    simp only [AlternatingMap.domDomCongr_refl] at he
    rw [← he]
    rfl

lemma contDiffAt_basisContinuousWedgePower (basis : Module.Basis J ℝ E)
    {q : WithTop ℕ∞} {A : E → E [⋀^Fin 2]→L[ℝ] ℂ} {x : E}
    (hA : ContDiffAt ℝ q A x) (k : ℕ) :
    ContDiffAt ℝ q (fun y => basisContinuousWedgePower basis (A y) k) x := by
  induction k with
  | zero => exact contDiffAt_const
  | succ k ih =>
    exact (continuousReindex (E := E) (finCongr (show 2+2*k=2*(k+1) by omega))).contDiff.contDiffAt.comp x
      (contDiffAt_continuousWedgeFin basis hA ih)

lemma differentiableAt_basisContinuousWedgePower (basis : Module.Basis J ℝ E)
    {A : E → E [⋀^Fin 2]→L[ℝ] ℂ} {x : E}
    (hA : DifferentiableAt ℝ A x) (k : ℕ) :
    DifferentiableAt ℝ (fun y => basisContinuousWedgePower basis (A y) k) x := by
  induction k with
  | zero => exact differentiableAt_const _
  | succ k ih =>
    exact (continuousReindex (finCongr (by omega))).differentiableAt.comp x
      (differentiableAt_continuousWedgeFin basis hA ih)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
lemma wedge_power_zero_right [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : E [⋀^ι]→ₗ[ℝ] ℂ) :
    wedge A (0 : E [⋀^κ]→ₗ[ℝ] ℂ) = 0 := by
  simpa only [zero_smul] using wedge_smul_right 0 A (0 : E [⋀^κ]→ₗ[ℝ] ℂ)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
lemma wedge_power_zero_left [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : E [⋀^κ]→ₗ[ℝ] ℂ) :
    wedge (0 : E [⋀^ι]→ₗ[ℝ] ℂ) A = 0 := by
  simpa only [zero_smul] using wedge_smul_left 0 (0 : E [⋀^ι]→ₗ[ℝ] ℂ) A

/-- Every power of an actual closed differentiable two-form is closed. -/
theorem extDeriv_basisContinuousWedgePower (basis : Module.Basis J ℝ E)
    {A : E → E [⋀^Fin 2]→L[ℝ] ℂ} {x : E}
    (hA : DifferentiableAt ℝ A x) (hclosed : extDeriv A x = 0) (k : ℕ) :
    extDeriv (fun y => basisContinuousWedgePower basis (A y) k) x = 0 := by
  induction k with
  | zero =>
    simp only [basisContinuousWedgePower, extDeriv, fderiv_fun_const]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ)
  | succ k ih =>
    change extDeriv (fun y => continuousReindex (finCongr (by omega))
      (continuousWedgeFin basis (A y) (basisContinuousWedgePower basis (A y) k))) x = 0
    rw [continuousReindex_finCongr_extDeriv]
    have he := extDeriv_continuousWedge_two basis hA
      (differentiableAt_basisContinuousWedgePower basis hA k)
    rw [hclosed, ih] at he
    simp only [ContinuousAlternatingMap.toAlternatingMap_zero, wedge_power_zero_left,
      wedge_power_zero_right, AlternatingMap.domDomCongr_zero, add_zero] at he
    have hz : extDeriv (fun y => continuousWedgeFin basis (A y)
        (basisContinuousWedgePower basis (A y) k)) x = 0 := by
      apply ContinuousAlternatingMap.toAlternatingMap_injective
      exact he
    rw [hz, map_zero]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
lemma contDiffAt_extDeriv_power_order [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] {p : ℕ} {A : E → E [⋀^Fin p]→L[ℝ] ℂ}
    {x : E} (q : ℕ) (hA : ContDiffAt ℝ (q+1) A x) :
    ContDiffAt ℝ q (extDeriv A) x :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ).contDiff.contDiffAt.comp x
    (hA.fderiv_right (by norm_cast))

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.PairTransgression -/
section
namespace OAI

open Complex ContinuousAlternatingMap

namespace Mahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- The actual ordered two-form alpha wedge beta, as a continuous form. -/
noncomputable def pairExterior (a b : E →L[ℝ] ℂ) : E [⋀^Fin 2]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ContinuousLinearMap.mul ℝ ℂ).bilinearComp a b))

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
lemma pairExterior_apply [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (a b : E →L[ℝ] ℂ) (v : Fin 2 → E) :
    pairExterior a b v = a (v 0) * b (v 1) - a (v 1) * b (v 0) := by
  simp [pairExterior, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_two, Fin.removeNth, sub_eq_add_neg]

lemma pairExterior_toAlternatingMap (a b : E →L[ℝ] ℂ) :
    (pairExterior a b).toAlternatingMap = covectorVolume ![a.toLinearMap,b.toLinearMap] := by
  ext v
  rw [covectorVolume_apply, Matrix.det_fin_two]
  simp only [ContinuousAlternatingMap.coe_toAlternatingMap, pairExterior_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.coe_coe]
  ring

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
lemma differentiableAt_pairExterior [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {a b : E → E →L[ℝ] ℂ} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    DifferentiableAt ℝ (fun y => pairExterior (a y) (b y)) x := by
  unfold pairExterior ContinuousLinearMap.bilinearComp
  change DifferentiableAt ℝ
    (fun y => ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ)
        (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((((ContinuousLinearMap.mul ℝ ℂ).comp (a y)).flip.comp (b y)).flip))) x
  apply (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ).differentiableAt.comp x
  have hf1 := (ContinuousLinearMap.flipₗᵢ ℝ E ℂ ℂ).toContinuousLinearEquiv.toContinuousLinearMap.differentiable
  have hf2 := (ContinuousLinearMap.flipₗᵢ ℝ E E ℂ).toContinuousLinearEquiv.toContinuousLinearMap.differentiable
  change Differentiable ℝ (fun L : E →L[ℝ] ℂ →L[ℝ] ℂ => L.flip) at hf1
  change Differentiable ℝ (fun L : E →L[ℝ] E →L[ℝ] ℂ => L.flip) at hf2
  fun_prop

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
lemma contDiffAt_pairExterior [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {a b : E → E →L[ℝ] ℂ} {x : E} (q : ℕ)
    (ha : ContDiffAt ℝ q a x) (hb : ContDiffAt ℝ q b x) :
    ContDiffAt ℝ q (fun y => pairExterior (a y) (b y)) x := by
  unfold pairExterior ContinuousLinearMap.bilinearComp
  change ContDiffAt ℝ q
    (fun y => ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ)
        (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((((ContinuousLinearMap.mul ℝ ℂ).comp (a y)).flip.comp (b y)).flip))) x
  have hA : ContDiff ℝ (q : WithTop ℕ∞)
      (fun L : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℂ =>
        ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 1) ℝ E ℂ L) :=
    ContinuousLinearMap.contDiff _
  apply hA.contDiffAt.comp x
  let L1 : (E →L[ℝ] ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] E →L[ℝ] ℂ) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E ℂ ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  let L2 : (E →L[ℝ] E →L[ℝ] ℂ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℂ) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  have hf1 : ContDiff ℝ q L1 := ContinuousLinearMap.contDiff _
  have hf2 : ContDiff ℝ q L2 := ContinuousLinearMap.contDiff _
  change ContDiff ℝ q (fun L : E →L[ℝ] ℂ →L[ℝ] ℂ => L.flip) at hf1
  change ContDiff ℝ q (fun L : E →L[ℝ] E →L[ℝ] ℂ => L.flip) at hf2
  fun_prop

lemma fderiv_pairExterior_eval {a b : E → E →L[ℝ] ℂ} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (v : Fin 2 → E) (u : E) :
    fderiv ℝ (fun y => pairExterior (a y) (b y) v) x u =
      fderiv ℝ a x u (v 0) * b x (v 1) + a x (v 0) * fderiv ℝ b x u (v 1) -
      (fderiv ℝ a x u (v 1) * b x (v 0) + a x (v 1) * fderiv ℝ b x u (v 0)) := by
  have hh := ((ha.hasFDerivAt.clm_apply (hasFDerivAt_const (v 0) x)).mul
    (hb.hasFDerivAt.clm_apply (hasFDerivAt_const (v 1) x))).sub
    ((ha.hasFDerivAt.clm_apply (hasFDerivAt_const (v 1) x)).mul
      (hb.hasFDerivAt.clm_apply (hasFDerivAt_const (v 0) x)))
  convert congrArg (fun L : E →L[ℝ] ℂ => L u) hh.fderiv using 1 <;>
    simp [pairExterior_apply] <;> first | rfl | ring

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
lemma covectorVolume_one [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (a : E →L[ℝ] ℂ) :
    covectorVolume (fun _ : Fin 1 => a.toLinearMap) =
      (oneForm (fun _ : E => a) 0).toAlternatingMap := by
  ext v
  simp [covectorVolume_apply, Matrix.det_unique, oneForm_apply]

/-- The negative-sign exterior Leibniz identity for two actual one-forms.
All derivatives are exterior derivatives, and the shuffle order is
identified explicitly with the standard three slots. -/
theorem extDeriv_pairExterior {J : Type*} [Fintype J]
    (basis : Module.Basis J ℝ E) {a b : E → E →L[ℝ] ℂ} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    (extDeriv (fun y => pairExterior (a y) (b y)) x).toAlternatingMap =
      (wedge (oneForm b x).toAlternatingMap (extDeriv (oneForm a) x).toAlternatingMap).domDomCongr
        (prependFinEquiv 2) -
      (wedge (oneForm a x).toAlternatingMap (extDeriv (oneForm b) x).toAlternatingMap).domDomCongr
        (prependFinEquiv 2) := by
  ext v
  have hvol (c : E → E →L[ℝ] ℂ) :
      (oneForm c x).toAlternatingMap = covectorVolume (fun _ : Fin 1 => (c x).toLinearMap) := by
    rw [covectorVolume_one]
    rfl
  simp only [AlternatingMap.sub_apply, hvol, wedge_one_eval basis,
    ContinuousAlternatingMap.coe_toAlternatingMap]
  rw [extDeriv_apply (differentiableAt_pairExterior ha hb)]
  simp only [fderiv_pairExterior_eval ha hb]
  have hev (c : E → E →L[ℝ] ℂ) (hc : DifferentiableAt ℝ c x) (w u : E) :
      fderiv ℝ (fun y => c y w) x u = fderiv ℝ c x u w := by
    simpa using congrArg (fun L : E →L[ℝ] ℂ => L u)
      (hc.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).fderiv
  have hd (c : E → E →L[ℝ] ℂ) (hc : DifferentiableAt ℝ c x) (w : Fin 2 → E) :
      extDeriv (oneForm c) x w =
        fderiv ℝ c x (w 0) (w 1) - fderiv ℝ c x (w 1) (w 0) := by
    have he : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    rw [he, extDeriv_oneForm hc, hev c hc, hev c hc]
    rfl
  simp only [hd a ha, hd b hb,
    ContinuousLinearMap.coe_coe]
  simp [Fin.sum_univ_three, Fin.removeNth, Fin.succAbove]
  ring

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.PairExteriorBridge -/
section
namespace OAI

open Complex ContinuousAlternatingMap

namespace Mahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- The continuous primitive is the shuffle wedge, with
its two slots kept in their specified order. -/
lemma pairExterior_is_wedge (a b : E →L[ℝ] ℂ) :
    (pairExterior a b).toAlternatingMap =
      (wedge (oneForm (fun _ : E => a) 0).toAlternatingMap
        (oneForm (fun _ : E => b) 0).toAlternatingMap).domDomCongr (prependFinEquiv 1) := by
  rw [← covectorVolume_one a, ← covectorVolume_one b, wedge_covectorVolume,
    covectorVolume_prepend, pairExterior_toAlternatingMap]
  congr 1
  funext i
  fin_cases i <;> rfl

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.HomogeneousVariationCoefficient -/
section
namespace OAI

namespace Mahler

lemma wedge_wedgePowerVariation_succ {Space : Type*} [AddCommGroup Space]
    [Module ℝ Space] [FiniteDimensional ℝ Space]
    (leadingForm : Space [⋀^Fin 1]→ₗ[ℝ] ℂ) (form variation : Space [⋀^Fin 2]→ₗ[ℝ] ℂ)
    (degree : ℕ) :
    wedge leadingForm (wedgePowerVariation form variation (degree+1)) =
      ((degree+1 : ℕ) : ℂ) • wedge leadingForm
        (show Space [⋀^WedgePowerSlots (degree+1)]→ₗ[ℝ] ℂ from
          wedge variation (wedgePower form degree)) := by
  let residual : Space [⋀^WedgePowerSlots (degree+1)]→ₗ[ℝ] ℂ :=
    wedge variation (wedgePower form degree)
  calc
    _ = wedge leadingForm (((degree+1 : ℕ) : ℂ) • residual) :=
      congrArg (fun alternatingForm : Space [⋀^WedgePowerSlots (degree+1)]→ₗ[ℝ] ℂ =>
        wedge leadingForm alternatingForm)
        (wedgePowerVariation_succ (Module.finBasis ℝ Space) form variation degree)
    _ = _ := wedge_smul_right _ leadingForm residual

/-- The residual with one explicit d beta factor and no suppressed placements.
The intermediate slot type keeps the original recursive order. -/
noncomputable def boundarySingleResidualFin {k : ℕ}
    (a b : ComplexEuclidean (k+2) → ComplexEuclidean (k+2) →L[ℝ] ℂ)
    (x : ComplexEuclidean (k+2)) :
    ComplexEuclidean (k+2) [⋀^Fin (2*(k+1)+1)]→ₗ[ℝ] ℂ :=
  let B : ComplexEuclidean (k+2) [⋀^WedgePowerSlots (k+1)]→ₗ[ℝ] ℂ :=
    wedge (extDeriv (oneForm b) x).toAlternatingMap
      (wedgePower (extDeriv (oneForm a) x).toAlternatingMap k)
  (wedge (oneForm a x).toAlternatingMap B).domDomCongr (boundaryFinEquiv (k+1))

/-- All residual placements combine with the positive multiplicity k+1.
The residual is retained; its integral is not assumed to vanish. -/
theorem boundaryResidualFin_succ {k : ℕ}
    (a b : ComplexEuclidean (k+2) → ComplexEuclidean (k+2) →L[ℝ] ℂ)
    (x : ComplexEuclidean (k+2)) :
    boundaryResidualFin (k := k+1) a b x =
      ((k+1 : ℕ) : ℂ) • boundarySingleResidualFin a b x := by
  have variationIdentity := wedge_wedgePowerVariation_succ (oneForm a x).toAlternatingMap
    (extDeriv (oneForm a) x).toAlternatingMap
    (extDeriv (oneForm b) x).toAlternatingMap k
  have reindexedIdentity := congrArg
    (fun form : ComplexEuclidean (k+2) [⋀^Fin 1 ⊕ WedgePowerSlots (k+1)]→ₗ[ℝ] ℂ =>
      form.domDomCongr (boundaryFinEquiv (k+1)))
    variationIdentity
  exact reindexedIdentity.trans (AlternatingMap.domDomCongr_smul _ _ _)

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.PowerTransgression -/
section
namespace OAI

namespace Mahler
variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [Fintype J]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
lemma wedge_triple_power_order [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℝ E] (basis : Module.Basis J ℝ E) (k : ℕ)
    (c : E [⋀^Fin 1]→ₗ[ℝ] ℂ) (D A : E [⋀^Fin 2]→ₗ[ℝ] ℂ) :
    ((wedge ((wedge c D).domDomCongr (prependFinEquiv 2))
      ((wedgePower A k).domDomCongr (powerFinEquiv k))).domDomCongr
        (derivativeLeftEquiv (2*k))).domDomCongr (finCongr (by omega)) =
    (wedge c (wedge D (wedgePower A k))).domDomCongr (boundaryFinEquiv (k+1)) := by
  rw [← wedge_derivative_assoc basis]
  have h1 := wedge_reindex basis (Equiv.refl (Fin 2)) (powerFinEquiv k) D (wedgePower A k)
  simp only [AlternatingMap.domDomCongr_refl] at h1
  rw [← h1]
  simp only [← AlternatingMap.domDomCongr_trans]
  have h2 := wedge_reindex basis (Equiv.refl (Fin 1))
    (((Equiv.refl (Fin 2)).sumCongr (powerFinEquiv k)).trans finSumFinEquiv)
    c (wedge D (wedgePower A k))
  simp only [AlternatingMap.domDomCongr_refl] at h2
  rw [← h2, ← AlternatingMap.domDomCongr_trans]
  congr 1
  ext i
  rcases i with i | (i | i)
  · fin_cases i; rfl
  · fin_cases i <;> rfl
  · change 2 + (powerFinEquiv k i).val + 1 = 1 + (2 + (powerFinEquiv k i).val)
    omega

/-- The ordered primitive alpha wedge beta wedge (d alpha)^k. -/
noncomputable def powerTransgressionPrimitive (basis : Module.Basis J ℝ E)
    (a b : E → E →L[ℝ] ℂ) (k : ℕ) (x : E) : E [⋀^Fin (2*(k+1))]→L[ℝ] ℂ :=
  continuousReindex (finCongr (by omega))
    (continuousWedgeFin basis (pairExterior (a x) (b x))
      (basisContinuousWedgePower basis (extDeriv (oneForm a) x) k))

def primitiveFinEquiv (k : ℕ) :
    (Fin 1 ⊕ (Fin 1 ⊕ WedgePowerSlots k)) ≃ Fin (2*(k+1)) :=
  (Equiv.sumAssoc (Fin 1) (Fin 1) (WedgePowerSlots k)).symm.trans
    (((prependFinEquiv 1).sumCongr (powerFinEquiv k)).trans
      (finSumFinEquiv.trans (finCongr (by omega))))

/-- The continuous primitive is the ordered shuffle product. -/
lemma powerTransgressionPrimitive_is_wedge (basis : Module.Basis J ℝ E)
    (a b : E → E →L[ℝ] ℂ) (k : ℕ) (x : E) :
    (powerTransgressionPrimitive basis a b k x).toAlternatingMap =
      (wedge (oneForm a x).toAlternatingMap
        (wedge (oneForm b x).toAlternatingMap
          (wedgePower (extDeriv (oneForm a) x).toAlternatingMap k))).domDomCongr
        (primitiveFinEquiv k) := by
  unfold powerTransgressionPrimitive
  rw [continuousReindex_toAlternatingMap, continuousWedgeFin_toAlternatingMap,
    pairExterior_is_wedge, basisContinuousWedgePower_toAlternatingMap,
    ← wedge_reindex basis, ← AlternatingMap.domDomCongr_trans,
    ← AlternatingMap.domDomCongr_trans, ← wedge_assoc basis,
    ← AlternatingMap.domDomCongr_trans]
  congr 1
  ext i
  rcases i with (i | i) | i <;> rfl

/-- Full ambient transgression identity in every degree. The hypotheses are
actual differentiability and d squared alpha = 0, not a formal product law. -/
theorem extDeriv_powerTransgressionPrimitive (basis : Module.Basis J ℝ E)
    {a b : E → E →L[ℝ] ℂ} {x : E} (k : ℕ)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hda : DifferentiableAt ℝ (extDeriv (oneForm a)) x)
    (hclosed : extDeriv (extDeriv (oneForm a)) x = 0) :
    (extDeriv (powerTransgressionPrimitive basis a b k) x).toAlternatingMap =
      (wedge (oneForm b x).toAlternatingMap
        (wedgePower (extDeriv (oneForm a) x).toAlternatingMap (k+1))).domDomCongr
        (boundaryFinEquiv (k+1)) -
      (wedge (oneForm a x).toAlternatingMap
        (wedge (extDeriv (oneForm b) x).toAlternatingMap
          (wedgePower (extDeriv (oneForm a) x).toAlternatingMap k))).domDomCongr
        (boundaryFinEquiv (k+1)) := by
  unfold powerTransgressionPrimitive
  rw [continuousReindex_finCongr_extDeriv, continuousReindex_toAlternatingMap,
    extDeriv_continuousWedge_two basis (differentiableAt_pairExterior ha hb)
      (differentiableAt_basisContinuousWedgePower basis hda k),
    extDeriv_basisContinuousWedgePower basis hda hclosed k]
  simp only [ContinuousAlternatingMap.toAlternatingMap_zero, wedge_power_zero_right,
    AlternatingMap.domDomCongr_zero, add_zero]
  rw [extDeriv_pairExterior basis ha hb, basisContinuousWedgePower_toAlternatingMap]
  have hsub (A B : E [⋀^Fin 3]→ₗ[ℝ] ℂ) (C : E [⋀^Fin (2*k)]→ₗ[ℝ] ℂ) :
      wedge (A-B) C = wedge A C - wedge B C := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ B, wedge_add_left, wedge_smul_left]
    simp only [neg_one_smul, sub_eq_add_neg]
  have hr {ι κ : Type} (e : ι ≃ κ) (C D : E [⋀^ι]→ₗ[ℝ] ℂ) :
      (C-D).domDomCongr e = C.domDomCongr e - D.domDomCongr e :=
    map_sub (AlternatingMap.domDomCongrₗ ℂ e) C D
  rw [hsub, hr, hr,
    wedge_triple_power_order basis, wedge_triple_power_order basis]
  have hdec : wedgePowerSlotsDecidableEq (k+1) =
      (inferInstance : DecidableEq (Fin 2 ⊕ WedgePowerSlots k)) := Subsingleton.elim _ _
  have hfin : wedgePowerSlotsFintype (k+1) =
      (inferInstance : Fintype (Fin 2 ⊕ WedgePowerSlots k)) := Subsingleton.elim _ _
  simp only [wedgePower]
  rw [hdec, hfin]
  congr 3

lemma contDiffAt_powerTransgressionPrimitive (basis : Module.Basis J ℝ E)
    {a b : E → E →L[ℝ] ℂ} {x : E} (k q : ℕ)
    (ha : ContDiffAt ℝ (q+1) a x) (hb : ContDiffAt ℝ q b x) :
    ContDiffAt ℝ q (powerTransgressionPrimitive basis a b k) x := by
  unfold powerTransgressionPrimitive
  apply (continuousReindex (E := E) (finCongr (show 2+2*k=2*(k+1) by omega))).contDiff.contDiffAt.comp x
  apply contDiffAt_continuousWedgeFin basis
  · exact contDiffAt_pairExterior q (ha.of_le (by norm_cast; omega)) hb
  · exact contDiffAt_basisContinuousWedgePower basis
      (contDiffAt_extDeriv_power_order q (contDiffAt_oneForm_order (q+1) ha)) k

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.HomogeneousTransgression -/
section
namespace OAI

open Complex

namespace Mahler

/-- The transgression primitive in every complex dimension k+2. -/
noncomputable def homogeneousPrimitive {k N m : ℕ}
    (G : Fin N → MvPolynomial (Fin (k+2)) ℂ) (t : ℝ) :=
  powerTransgressionPrimitive (sphereFrame (k+1)).toBasis
    (alphaPath (polynomialMap G) (coordinateMap (k+2)) m t)
    (betaLinear (polynomialMap G) (coordinateMap (k+2)) m) k

lemma homogeneousPrimitive_is_wedge {k N m : ℕ}
    (G : Fin N → MvPolynomial (Fin (k+2)) ℂ) (t : ℝ)
    (x : ComplexEuclidean (k+2)) :
    (homogeneousPrimitive (m := m) G t x).toAlternatingMap =
      (wedge (oneForm (alphaPath (polynomialMap G) (coordinateMap (k+2)) m t) x).toAlternatingMap
        (wedge (oneForm (betaLinear (polynomialMap G) (coordinateMap (k+2)) m) x).toAlternatingMap
          (wedgePower (extDeriv (oneForm (alphaPath (polynomialMap G) (coordinateMap (k+2)) m t)) x).toAlternatingMap k))).domDomCongr
        (primitiveFinEquiv k) :=
  powerTransgressionPrimitive_is_wedge (sphereFrame (k+1)).toBasis _ _ k x

/-- The full ambient identity; the horizontal term has not been discarded. -/
theorem MassHypotheses.homogeneousPrimitive_extDeriv {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+2))} {f : Fin N → ComplexEuclidean (k+2) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+2)) ℂ} (h : MassHypotheses (k+2) N m U f G)
    {x : ComplexEuclidean (k+2)} (hx : x ≠ 0) (t : ℝ) :
    (extDeriv (homogeneousPrimitive (m := m) G t) x).toAlternatingMap =
      (wedge (oneForm (betaLinear (polynomialMap G) (coordinateMap (k+2)) m) x).toAlternatingMap
        (wedgePower (extDeriv (oneForm
          (alphaPath (polynomialMap G) (coordinateMap (k+2)) m t)) x).toAlternatingMap
          (k+1))).domDomCongr (boundaryFinEquiv (k+1)) -
      boundarySingleResidualFin
        (alphaPath (polynomialMap G) (coordinateMap (k+2)) m t)
        (betaLinear (polynomialMap G) (coordinateMap (k+2)) m) x := by
  have hs := h.alpha_beta_contDiffAt hx t 1
  have hda := (contDiffAt_extDeriv_power_order 1
      (contDiffAt_oneForm_order 2 (h.alpha_beta_contDiffAt hx t 2).1)).differentiableAt
      (by norm_num)
  have he := extDeriv_powerTransgressionPrimitive (sphereFrame (k+1)).toBasis k
    (hs.1.differentiableAt (by norm_num)) (hs.2.differentiableAt (by norm_num))
    hda (h.alphaPath_extDeriv_extDeriv hx t)
  unfold homogeneousPrimitive boundarySingleResidualFin
  have hdec : wedgePowerSlotsDecidableEq (k+1) =
      (inferInstance : DecidableEq (Fin 2 ⊕ WedgePowerSlots k)) := Subsingleton.elim _ _
  have hfin : wedgePowerSlotsFintype (k+1) =
      (inferInstance : Fintype (Fin 2 ⊕ WedgePowerSlots k)) := Subsingleton.elim _ _
  rw [hdec, hfin] at he ⊢
  exact he

/-- Every required smoothness order follows from MassHypotheses. -/
theorem MassHypotheses.homogeneousPrimitive_contDiffAt {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+2))} {f : Fin N → ComplexEuclidean (k+2) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+2)) ℂ} (h : MassHypotheses (k+2) N m U f G)
    {x : ComplexEuclidean (k+2)} (hx : x ≠ 0) (t : ℝ) (q : ℕ) :
    ContDiffAt ℝ q (homogeneousPrimitive (m := m) G t) x :=
  contDiffAt_powerTransgressionPrimitive (sphereFrame (k+1)).toBasis k q
    (h.alpha_beta_contDiffAt hx t (q+1)).1 (h.alpha_beta_contDiffAt hx t q).2

/-- Exact negative-sign residual transgression on sphere tangents, with the
actual multiplicity n-1, in all complex dimensions n=k+2. -/
theorem MassHypotheses.sphere_residual_transgression {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+2))} {f : Fin N → ComplexEuclidean (k+2) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+2)) ℂ} (h : MassHypotheses (k+2) N m U f G)
    {x : ComplexEuclidean (k+2)} (hx : x ≠ 0) (t : ℝ)
    (v : Fin (2*(k+1)+1) → ComplexEuclidean (k+2))
    (hv : ∀ i, inner ℝ x (v i) = 0) :
    boundaryResidualFin (k := k+1)
      (alphaPath (polynomialMap G) (coordinateMap (k+2)) m t)
      (betaLinear (polynomialMap G) (coordinateMap (k+2)) m) x v =
      -((k+1 : ℕ) : ℂ) * extDeriv (homogeneousPrimitive (m := m) G t) x v := by
  let a := alphaPath (polynomialMap G) (coordinateMap (k+2)) m t
  let b := betaLinear (polynomialMap G) (coordinateMap (k+2)) m
  have hzero : (wedge (oneForm b x).toAlternatingMap
      (wedgePower (extDeriv (oneForm a) x).toAlternatingMap (k+1))).domDomCongr
        (boundaryFinEquiv (k+1)) v = 0 := by
    let w : Fin 1 ⊕ WedgePowerSlots (k+1) → sphereTangent x := fun i =>
      ⟨v (boundaryFinEquiv (k+1) i), Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hv _)⟩
    have hz0 := h.sphere_beta_wedge_power_zero hx t
    rw [show k+2-1=k+1 by omega] at hz0
    have hz := congrArg (fun B => B w) hz0
    simpa only [show k+2-1 = k+1 by omega, tangentForm, ← wedgePower_compLinearMap,
      ← wedge_compLinearMap, AlternatingMap.compLinearMap_apply,
      AlternatingMap.domDomCongr_apply, Submodule.subtype_apply,
      AlternatingMap.zero_apply, w, a, b, Function.comp_def] using hz
  have he := congrArg (fun B => B v) (h.homogeneousPrimitive_extDeriv hx t)
  change extDeriv (homogeneousPrimitive (m := m) G t) x v =
    (wedge (oneForm b x).toAlternatingMap
      (wedgePower (extDeriv (oneForm a) x).toAlternatingMap (k+1))).domDomCongr
        (boundaryFinEquiv (k+1)) v - boundarySingleResidualFin a b x v at he
  rw [hzero, zero_sub] at he
  rw [boundaryResidualFin_succ, AlternatingMap.smul_apply, he]
  change _ * _ = _ * _
  ring

theorem MassHypotheses.sphere_density_transgression {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+2))} {f : Fin N → ComplexEuclidean (k+2) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+2)) ℂ} (h : MassHypotheses (k+2) N m U f G)
    {x : ComplexEuclidean (k+2)} (hx : ‖x‖ = 1) (t : ℝ) :
    HasDerivAt
      (fun s => orientedDensity (sphereFrame (k+1)) (sphereVolume (k+1))
        (boundaryFormFin (alphaPath (polynomialMap G) (coordinateMap (k+2)) m s) x) x)
      (orientedDensity (sphereFrame (k+1)) (sphereVolume (k+1))
        (-((k+1 : ℕ) : ℂ) •
          (extDeriv (homogeneousPrimitive (m := m) G t) x).toAlternatingMap) x) t := by
  have hxn : x ≠ 0 := by intro he; simp [he] at hx
  have hd := h.sphere_density_derivative hx t
  have he := orientedDensity_congr_on_tangent (k := k+1) hx
    (B := boundaryResidualFin
      (alphaPath (polynomialMap G) (coordinateMap (k+2)) m t)
      (betaLinear (polynomialMap G) (coordinateMap (k+2)) m) x)
    (C := -((k+1 : ℕ) : ℂ) •
      (extDeriv (homogeneousPrimitive (m := m) G t) x).toAlternatingMap)
    (fun v hv => h.sphere_residual_transgression hxn t v hv)
  exact he ▸ hd

/-- The actual boundary-form derivative on every tangent tuple. -/
theorem MassHypotheses.sphere_boundaryForm_transgression {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+2))} {f : Fin N → ComplexEuclidean (k+2) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+2)) ℂ} (h : MassHypotheses (k+2) N m U f G)
    {x : ComplexEuclidean (k+2)} (hx : x ≠ 0) (t : ℝ)
    (v : Fin (2*(k+1)+1) → ComplexEuclidean (k+2))
    (hv : ∀ i, inner ℝ x (v i) = 0) :
    HasDerivAt
      (fun s => boundaryFormFin (alphaPath (polynomialMap G) (coordinateMap (k+2)) m s) x v)
      (-((k+1 : ℕ) : ℂ) * extDeriv (homogeneousPrimitive (m := m) G t) x v) t := by
  let w : Fin 1 ⊕ WedgePowerSlots (k+1) → sphereTangent x := fun i =>
    ⟨v (boundaryFinEquiv (k+1) i), Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hv _)⟩
  have hd0 := h.sphere_boundaryForm_derivative hx t
  rw [show k+2-1=k+1 by omega] at hd0
  have hd := hd0 w
  have he : HasDerivAt
      (fun s => boundaryFormFin (alphaPath (polynomialMap G) (coordinateMap (k+2)) m s) x v)
      (boundaryResidualFin (alphaPath (polynomialMap G) (coordinateMap (k+2)) m t)
        (betaLinear (polynomialMap G) (coordinateMap (k+2)) m) x v) t := by
    simpa only [show k+2-1=k+1 by omega, boundaryFormFin, boundaryResidualFin,
      AlternatingMap.domDomCongr_apply, tangentForm, ← wedgePower_compLinearMap,
      ← wedgePowerVariation_compLinearMap, ← wedge_compLinearMap,
      AlternatingMap.compLinearMap_apply, Submodule.subtype_apply, w, Function.comp_def] using hd
  exact h.sphere_residual_transgression hx t v hv ▸ he

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.PrimitiveRegularity -/
section
namespace OAI

open Complex ContinuousAlternatingMap
open scoped TensorProduct

noncomputable section
namespace Mahler
variable {E X J ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Fintype J] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Continuous form for a fixed basis covector determinant. -/
def basisVolumeContinuous (b : Module.Basis J ℝ E) (q : ι → J) :
    E [⋀^ι]→L[ℝ] ℂ :=
  ((ContinuousMultilinearMap.mkPiAlgebra ℝ ι ℂ).compContinuousLinearMap
    (fun i => { complexCoord b (q i) with
      cont := (complexCoord b (q i)).continuous_of_finiteDimensional })).alternatization

omit [Fintype J] in
lemma basisVolumeContinuous_eq [Fintype J] (b : Module.Basis J ℝ E) (q : ι → J) :
    (basisVolumeContinuous b q).toAlternatingMap = covectorVolume (complexCoord b ∘ q) := by
  ext v
  simp [basisVolumeContinuous, covectorVolume,
    MultilinearMap.alternatization_apply]

/-- Bundle an actual finite-dimensional form using its exact normalized basis
expansion. Forgetting continuity returns the original form. -/
def bundleFiniteForm (b : Module.Basis J ℝ E) (a : E [⋀^ι]→ₗ[ℝ] ℂ) :
    E [⋀^ι]→L[ℝ] ℂ :=
  ∑ q : ι → J, (a (b ∘ q) / (Fintype.card ι).factorial) • basisVolumeContinuous b q

lemma bundleFiniteForm_eq (b : Module.Basis J ℝ E) (a : E [⋀^ι]→ₗ[ℝ] ℂ) :
    (bundleFiniteForm b a).toAlternatingMap = a := by
  classical
  conv_rhs => rw [alternating_basis_expansion_normalized b a]
  ext v
  simp only [bundleFiniteForm, ContinuousAlternatingMap.coe_toAlternatingMap,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    alternatingMap_sum_apply, AlternatingMap.smul_apply]
  apply Finset.sum_congr rfl
  intro q hq
  rw [← basisVolumeContinuous_eq b q]
  rfl

set_option maxHeartbeats 3200000 in
lemma contDiffAt_bundleFiniteForm (b : Module.Basis J ℝ E)
    {a : X → E [⋀^ι]→ₗ[ℝ] ℂ} {x : X} (s : ℕ)
    (ha : ∀ v, ContDiffAt ℝ s (fun y => a y v) x) :
    ContDiffAt ℝ s (fun y => bundleFiniteForm b (a y)) x := by
  unfold bundleFiniteForm
  refine ContDiffAt.sum (s := Finset.univ) ?_
  intro q _
  have hcoeff := (ha (b ∘ q)).div_const ((Fintype.card ι).factorial : ℂ)
  exact hcoeff.smul contDiffAt_const

omit [FiniteDimensional ℝ E] in
lemma contDiffAt_wedge_eval [FiniteDimensional ℝ E] {a : X → E [⋀^ι]→ₗ[ℝ] ℂ}
    {b : X → E [⋀^κ]→ₗ[ℝ] ℂ} {x : X} (s : ℕ)
    (ha : ∀ v, ContDiffAt ℝ s (fun y => a y v) x)
    (hb : ∀ v, ContDiffAt ℝ s (fun y => b y v) x) (v : ι ⊕ κ → E) :
    ContDiffAt ℝ s (fun y => wedge (a y) (b y) v) x := by
  have ht (σ : Equiv.Perm.ModSumCongr ι κ) :
      ContDiffAt ℝ s (fun y => (LinearMap.mul' ℝ ℂ)
        (AlternatingMap.domCoprod.summand (a y) (b y) σ v)) x := by
    induction σ using Quotient.inductionOn' with
    | h σ =>
      simp only [wedge_summand_eval]
      exact contDiffAt_const.mul ((ha _).mul (hb _))
  simpa only [wedge, LinearMap.compAlternatingMap_apply, AlternatingMap.domCoprod_apply,
    _root_.sum_apply, _root_.map_sum] using
    (ContDiffAt.sum (s := Finset.univ) (fun σ _ => ht σ))

lemma contDiffAt_wedgePower_eval {a : X → E [⋀^Fin 2]→ₗ[ℝ] ℂ}
    {x : X} (s : ℕ) (ha : ∀ v, ContDiffAt ℝ s (fun y => a y v) x)
    (k : ℕ) (v : WedgePowerSlots k → E) :
    ContDiffAt ℝ s (fun y => wedgePower (a y) k v) x := by
  induction k with
  | zero => exact contDiffAt_const
  | succ k ih => exact contDiffAt_wedge_eval s ha ih v

end Mahler

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.DilationTransport -/
section
namespace OAI

open Complex ContinuousAlternatingMap Filter
open scoped Topology
namespace Mahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

noncomputable def realDilation (r : ℝ) : E →L[ℝ] E := r • ContinuousLinearMap.id ℝ E
omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
@[simp] lemma realDilation_apply [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (r : ℝ) (x : E) : realDilation r x = r • x := rfl

lemma dcLinear_dilation {u : E → ℂ} {r : ℝ} {x : E}
    (hu : DifferentiableAt ℝ u (r • x)) (v : E) :
    dcLinear (fun y => u (r • y)) x v = dcLinear u (r • x) (r • v) := by
  have hd := hu.hasFDerivAt.comp x (realDilation r).hasFDerivAt
  change HasFDerivAt (fun y => u (r • y)) _ x at hd
  simp only [dcLinear_apply, dc]
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, realDilation_apply]
  rw [smul_comm r I v]

lemma dcLinear_sub_const (u : E → ℂ) (c : ℂ) (x : E) :
    dcLinear (fun y => u y - c) x = dcLinear u x := by
  unfold dcLinear
  congr 2
  exact fderiv_sub_const c

/-- The full shuffle boundary form, using actual exterior differentiation. -/
noncomputable def boundaryForm (u : E → ℂ) (k : ℕ) (x : E) :
    E [⋀^Fin 1 ⊕ WedgePowerSlots k]→ₗ[ℝ] ℂ :=
  wedge (oneForm (dcLinear u) x).toAlternatingMap
    (wedgePower (extDeriv (oneForm (dcLinear u)) x).toAlternatingMap k)

lemma oneForm_dilation_eventually {u : E → ℂ} {r : ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u (r • x)) :
    oneForm (dcLinear (fun y => u (r • y))) =ᶠ[𝓝 x]
      (fun y => (oneForm (dcLinear u) (r • y)).compContinuousLinearMap (realDilation r)) := by
  have hev : ∀ᶠ y in 𝓝 (r • x), DifferentiableAt ℝ u y :=
    (hu.eventually (by norm_num)).mono (fun y hy => hy.differentiableAt (by norm_num))
  have hc : Tendsto (fun y : E => r • y) (𝓝 x) (𝓝 (r • x)) :=
    (realDilation r).continuous.continuousAt
  filter_upwards [hc.eventually hev] with y hy
  ext v
  exact dcLinear_dilation hy (v 0)

/-- Pullback of the actual dd^c under a real dilation. -/
theorem extDeriv_dc_dilation {u : E → ℂ} {r : ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u (r • x)) :
    extDeriv (oneForm (dcLinear (fun y => u (r • y)))) x =
      (extDeriv (oneForm (dcLinear u)) (r • x)).compContinuousLinearMap (realDilation r) := by
  have hn := extDeriv_pullback (f := realDilation r)
    (differentiableAt_oneForm (differentiableAt_dcLinear hu))
    ((realDilation r).contDiff.contDiffAt : ContDiffAt ℝ 2 (realDilation r) x)
    (by norm_num : minSmoothness ℝ 2 ≤ (2 : WithTop ℕ∞))
  simp only [ContinuousLinearMap.fderiv, realDilation_apply] at hn
  rw [← hn]
  unfold extDeriv
  rw [(oneForm_dilation_eventually hu).fderiv_eq]

/-- Every tangent slot is transported by the derivative of dilation; the
constant subtracted from the logarithm disappears from both derivatives. -/
theorem boundaryForm_dilation {u : E → ℂ} {r : ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u (r • x)) (c : ℂ) (k : ℕ) :
    boundaryForm (fun y => u (r • y) - c) k x =
      (boundaryForm u k (r • x)).compLinearMap (realDilation r).toLinearMap := by
  have he : dcLinear (fun y => u (r • y) - c) = dcLinear (fun y => u (r • y)) :=
    funext (dcLinear_sub_const _ c)
  unfold boundaryForm
  rw [he, wedge_compLinearMap, wedgePower_compLinearMap, extDeriv_dc_dilation hu]
  congr 1
  ext v
  exact dcLinear_dilation (hu.differentiableAt (by norm_num)) (v 0)

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.BoundaryJet -/
section
namespace OAI

open Complex ContinuousAlternatingMap
open scoped Topology TensorProduct

namespace Mahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- The linear operation taking a real derivative to d^c. -/
noncomputable def dcOperator : (E →L[ℝ] ℂ) →L[ℝ] (E →L[ℝ] ℂ) :=
  (-1 / 4 : ℂ) • (ContinuousLinearMap.compL ℝ E E ℂ).flip complexStructure

noncomputable def dcOneOperator : (E →L[ℝ] ℂ) →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℂ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp dcOperator

lemma dcOneOperator_fderiv (u : E → ℂ) (x : E) :
    dcOneOperator (fderiv ℝ u x) = oneForm (dcLinear u) x := rfl

/-- The second derivative determines the actual exterior derivative of d^c. -/
noncomputable def ddcTwoJet (B : E →L[ℝ] (E →L[ℝ] ℂ)) :
    E [⋀^Fin 2]→L[ℝ] ℂ :=
  alternatizeUncurryFin (dcOneOperator.comp B)

theorem extDeriv_dc_eq_twoJet {u : E → ℂ} {x : E}
    (hu : DifferentiableAt ℝ (fderiv ℝ u) x) :
    extDeriv (oneForm (dcLinear u)) x = ddcTwoJet (fderiv ℝ (fderiv ℝ u) x) := by
  have hd := dcOneOperator.hasFDerivAt.comp x hu.hasFDerivAt
  change HasFDerivAt (oneForm (dcLinear u)) _ x at hd
  unfold extDeriv ddcTwoJet
  rw [hd.fderiv]

lemma continuous_dcOneOperator : Continuous (dcOneOperator (E := E)) :=
  dcOneOperator.continuous

lemma continuous_ddcTwoJet : Continuous (ddcTwoJet (E := E)) := by
  unfold ddcTwoJet alternatizeUncurryFin
  exact (alternatizeUncurryFinCLM ℝ E ℂ).continuous.comp
    (continuous_const.clm_comp continuous_id)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
lemma continuous_wedge_eval [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {X : Type*} [TopologicalSpace X]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {a : X → E [⋀^ι]→ₗ[ℝ] ℂ} {b : X → E [⋀^κ]→ₗ[ℝ] ℂ}
    (ha : ∀ v, Continuous (fun s => a s v))
    (hb : ∀ v, Continuous (fun s => b s v)) (v : ι ⊕ κ → E) :
    Continuous (fun s => wedge (a s) (b s) v) := by
  have ht (σ : Equiv.Perm.ModSumCongr ι κ) :
      Continuous (fun s => (LinearMap.mul' ℝ ℂ)
        (AlternatingMap.domCoprod.summand (a s) (b s) σ v)) := by
    induction σ using Quotient.inductionOn' with
    | h σ =>
      simp only [wedge_summand_eval]
      exact continuous_const.mul ((ha _).mul (hb _))
  simpa only [wedge, LinearMap.compAlternatingMap_apply, AlternatingMap.domCoprod_apply,
    _root_.sum_apply, _root_.map_sum] using continuous_finsetSum Finset.univ (fun σ _ => ht σ)

lemma continuous_wedgePower_eval {X : Type*} [TopologicalSpace X]
    {a : X → E [⋀^Fin 2]→ₗ[ℝ] ℂ}
    (ha : ∀ v, Continuous (fun s => a s v)) (k : ℕ) (v : WedgePowerSlots k → E) :
    Continuous (fun s => wedgePower (a s) k v) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih => exact continuous_wedge_eval ha ih v

abbrev RealComplexTwoJet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (E →L[ℝ] ℂ) × (E →L[ℝ] (E →L[ℝ] ℂ))

noncomputable def boundaryJet (p : RealComplexTwoJet E) (k : ℕ) :
    E [⋀^Fin 1 ⊕ WedgePowerSlots k]→ₗ[ℝ] ℂ :=
  wedge (dcOneOperator p.1).toAlternatingMap
    (wedgePower (ddcTwoJet p.2).toAlternatingMap k)

lemma continuous_boundaryJet_eval (k : ℕ) (v : Fin 1 ⊕ WedgePowerSlots k → E) :
    Continuous (fun p : RealComplexTwoJet E => boundaryJet p k v) := by
  apply continuous_wedge_eval
  · intro w
    change Continuous (fun p : RealComplexTwoJet E => dcOperator p.1 (w 0))
    exact (dcOperator.continuous.comp continuous_fst).clm_apply continuous_const
  · apply continuous_wedgePower_eval
    intro w
    change Continuous (fun p : RealComplexTwoJet E => ddcTwoJet p.2 w)
    exact (continuous_eval_const w).comp
      (continuous_ddcTwoJet.comp continuous_snd)

theorem boundaryForm_eq_jet {u : E → ℂ} {x : E}
    (hu : DifferentiableAt ℝ (fderiv ℝ u) x) (k : ℕ) :
    boundaryForm u k x = boundaryJet (fderiv ℝ u x, fderiv ℝ (fderiv ℝ u) x) k := by
  unfold boundaryForm boundaryJet
  rw [dcOneOperator_fderiv, extDeriv_dc_eq_twoJet hu]

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.LogUniform -/
section
namespace OAI

open Set Filter Metric
open scoped Topology
namespace SymmetricMahler

/-- Compactness supplies a single positive bound, and uniform convergence
preserves half of it simultaneously at every point. -/
theorem eventually_uniform_pos {X I : Type*} [TopologicalSpace X]
    {K : Set X} {l : Filter I} {u : I → X → ℝ} {t : X → ℝ}
    (hK : IsCompact K) (ht : ContinuousOn t K)
    (hp : ∀ x ∈ K, 0 < t x) (hu : TendstoUniformlyOn u t l K) :
    ∃ c : ℝ, 0 < c ∧ (∀ x ∈ K, 2*c ≤ t x) ∧
      ∀ᶠ i in l, ∀ x ∈ K, c ≤ u i x := by
  by_cases hn : K.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hn ht
    refine ⟨t x / 2, by linarith [hp x hx], ?_, ?_⟩
    · intro y hy
      have hb : t x ≤ t y := hmin hy
      linarith
    · have hc : 0 < t x / 2 := by linarith [hp x hx]
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (t x / 2) hc] with i hi
      intro y hy
      have hd := hi y hy
      rw [Real.dist_eq] at hd
      have ha := (abs_lt.mp hd).2
      have hb : t x ≤ t y := hmin hy
      linarith
  · refine ⟨1, by norm_num, ?_, Filter.Eventually.of_forall ?_⟩ <;>
      simp_all [Set.not_nonempty_iff_eq_empty]

/-- A continuous operation preserves uniform convergence when its inputs
converge uniformly to a continuous function on a compact set in a proper space. -/
theorem uniform_comp_of_compact {X I E H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [ProperSpace E] [UniformSpace H]
    {K : Set X} {l : Filter I} {u : I → X → E} {t : X → E}
    (hK : IsCompact K) (ht : ContinuousOn t K)
    (hu : TendstoUniformlyOn u t l K) {g : E → H} (hg : Continuous g) :
    TendstoUniformlyOn (fun i x => g (u i x)) (fun x => g (t x)) l K := by
  obtain ⟨R, hR⟩ := (hK.image_of_continuousOn ht).isBounded.subset_closedBall (0 : E)
  have hf : ∀ x ∈ K, t x ∈ closedBall (0 : E) (R+1) := by
    intro x hx
    exact closedBall_subset_closedBall (by linarith) (hR (mem_image_of_mem t hx))
  have he : ∀ᶠ i in l, ∀ x ∈ K, u i x ∈ closedBall (0 : E) (R+1) := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 (by norm_num)] with i hi
    intro x hx
    have hb := hR (mem_image_of_mem t hx)
    have hd := hi x hx
    rw [mem_closedBall] at hb ⊢
    calc
      dist (u i x) 0 ≤ dist (u i x) (t x) + dist (t x) 0 := dist_triangle _ _ _
      _ ≤ R + 1 := by rw [dist_comm] at hd; linarith
  exact (isCompact_closedBall (0 : E) (R+1)).uniformContinuousOn_of_continuous hg.continuousOn
    |>.comp_tendstoUniformlyOn_eventually he hf hu

/-- Uniform convergence of a finite family, in its product norm. -/
theorem uniform_finite_pi {X I J V : Type*} [Fintype J] [PseudoMetricSpace V]
    {K : Set X} {l : Filter I} {u : I → J → X → V} {t : J → X → V}
    (h : ∀ j, TendstoUniformlyOn (fun i => u i j) (t j) l K) :
    TendstoUniformlyOn (fun i x j => u i j x) (fun x j => t j x) l K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have he : ∀ᶠ i in l, ∀ j, ∀ x ∈ K, dist (t j x) (u i j x) < ε :=
    (Filter.eventually_all).mpr (fun j => Metric.tendstoUniformlyOn_iff.mp (h j) ε hε)
  filter_upwards [he] with i hi
  intro x hx
  exact (dist_pi_lt_iff hε).mpr (fun j => hi j x hx)

/-- Same-parameter product version of uniform convergence. -/
theorem uniform_pair {X I V W : Type*} [UniformSpace V] [UniformSpace W]
    {K : Set X} {l : Filter I} {u : I → X → V} {v : I → X → W}
    {t : X → V} {s : X → W}
    (hu : TendstoUniformlyOn u t l K) (hv : TendstoUniformlyOn v s l K) :
    TendstoUniformlyOn (fun i x => (u i x, v i x)) (fun x => (t x, s x)) l K := by
  intro d hd
  exact ((hu.prodMk hv) d hd).diag_of_prod

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SphereFlux -/
section
namespace OAI

open Complex MeasureTheory Metric Filter Set
open scoped Topology BigOperators

namespace Mahler

/-- Reassociate the two leading real slots to preserve the interleaved order. -/
def sphereFrameSlots (k : ℕ) :
    Fin 1 ⊕ (Fin 1 ⊕ WedgePowerSlots k) ≃ WedgePowerSlots (k+1) where
  toFun s := match s with
    | .inl _ => .inl 0
    | .inr (.inl _) => .inl 1
    | .inr (.inr j) => .inr j
  invFun s := match s with
    | .inl i => if i = 0 then .inl 0 else .inr (.inl 0)
    | .inr j => .inr (.inr j)
  left_inv := by intro s; rcases s with i | (i | j) <;> simp; all_goals fin_cases i ; rfl
  right_inv := by intro s; rcases s with i | j; fin_cases i <;> rfl; rfl

/-- The positive frame is exactly x_1,y_1,...,x_n,y_n. -/
noncomputable def sphereFluxFrame (k : ℕ) :
    Fin 1 ⊕ (Fin 1 ⊕ WedgePowerSlots k) → ComplexEuclidean (k+1) :=
  interleavedBasis ∘ sphereFrameSlots k

lemma sphereFluxFrame_positive (k : ℕ) :
    (interleavedVolume (k+1)).domDomCongr (sphereFrameSlots k).symm (sphereFluxFrame k) = 1 := by
  convert interleavedVolume_basis (k+1) using 1
  simp [AlternatingMap.domDomCongr_apply, sphereFluxFrame, Function.comp_def]

/-- The real metric dual of the outward unit normal, with complex-valued output. -/
noncomputable def sphereNormal {n : ℕ} (z : ComplexEuclidean n) :
    ComplexEuclidean n [⋀^Fin 1]→ₗ[ℝ] ℂ :=
  (oneForm (fun _ => Complex.ofRealCLM.comp (innerSL ℝ z)) z).toAlternatingMap

/-- Surface density of a top degree form: evaluate normal^flat wedge omega
on the positively oriented Euclidean coordinate frame. -/
noncomputable def sphereDensity (k : ℕ) (z : ComplexEuclidean (k+1))
    (a : ComplexEuclidean (k+1) [⋀^Fin 1 ⊕ WedgePowerSlots k]→ₗ[ℝ] ℂ) : ℂ :=
  wedge (sphereNormal z) a (sphereFluxFrame k)

noncomputable def sphereJetDensity (k : ℕ)
    (p : ComplexEuclidean (k+1) × RealComplexTwoJet (ComplexEuclidean (k+1))) : ℂ :=
  sphereDensity k p.1 (boundaryJet p.2 k)

lemma continuous_sphereJetDensity (k : ℕ) : Continuous (sphereJetDensity k) := by
  apply continuous_wedge_eval
  · intro v
    change Continuous (fun p : ComplexEuclidean (k+1) × RealComplexTwoJet _ =>
      (inner ℝ p.1 (v 0) : ℂ))
    exact Complex.continuous_ofReal.comp (continuous_fst.inner continuous_const)
  · intro v
    exact (continuous_boundaryJet_eval k v).comp continuous_snd

/-- Actual complex Bochner integral against Euclidean unit-sphere area. -/
noncomputable def unitSphereFlux (k : ℕ) (u : ComplexEuclidean (k+1) → ℂ) : ℂ :=
  ∫ z : sphere (0 : ComplexEuclidean (k+1)) 1,
    sphereDensity k z (boundaryForm u k z) ∂sphereArea (k+1)

/-- Radius-r sphere flux in the positive radial parametrization. The surface
Jacobian is r^(2k+1); the normal is z, directed out of the ball. -/
noncomputable def smallSphereFlux (k : ℕ) (u : ComplexEuclidean (k+1) → ℂ) (r : ℝ) : ℂ :=
  ∫ z : sphere (0 : ComplexEuclidean (k+1)) 1,
    (r : ℂ)^(2*k+1) * sphereDensity k z (boundaryForm u k (r • (z : ComplexEuclidean (k+1))))
      ∂sphereArea (k+1)

lemma boundaryForm_pullback_scale {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (u : E → ℂ) (k : ℕ) (x : E) (r : ℝ) :
    (boundaryForm u k x).compLinearMap (realDilation r).toLinearMap =
      ((r : ℂ)^(2*k+1)) • boundaryForm u k x := by
  ext v
  change boundaryForm u k x (fun i => r • v i) = _
  rw [AlternatingMap.map_smul_univ]
  simp [AlternatingMap.smul_apply, smul_eq_mul, Complex.real_smul,
    Fintype.card_sum, card_wedgePowerSlots, add_comm]

/-- Pointwise pullback proves equality of the actual sphere integrals. -/
theorem smallSphereFlux_eq_unit {k : ℕ} {u : ComplexEuclidean (k+1) → ℂ} {r : ℝ}
    (hu : ∀ z : sphere (0 : ComplexEuclidean (k+1)) 1,
      ContDiffAt ℝ 2 u (r • (z : ComplexEuclidean (k+1)))) (c : ℂ) :
    smallSphereFlux k u r = unitSphereFlux k (fun y => u (r • y) - c) := by
  apply integral_congr_ae
  filter_upwards [] with z
  rw [boundaryForm_dilation (hu z) c k, boundaryForm_pullback_scale]
  unfold sphereDensity
  rw [wedge_smul_right]
  rfl

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.HomogeneousPrimitiveRegularity -/
section
namespace OAI

open Complex ContinuousAlternatingMap Set

noncomputable section
namespace Mahler

/-- Evaluation at a fixed tuple preserves finite-order regularity. -/
lemma contDiffAt_form_eval {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
    {a : X → E [⋀^ι]→L[ℝ] ℂ} {x : X} (q : ℕ)
    (ha : ContDiffAt ℝ q a x) (v : ι → E) :
    ContDiffAt ℝ q (fun y => a y v) x := by
  let ev : (E [⋀^ι]→L[ℝ] ℂ) →L[ℝ] ℂ :=
    { toFun := fun A => A v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_eval_const v }
  exact ev.contDiff.contDiffAt.comp x ha

lemma contDiffAt_extDeriv_order {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} {a : E → E [⋀^Fin p]→L[ℝ] ℂ} {x : E} (q : ℕ)
    (ha : ContDiffAt ℝ (q+1) a x) :
    ContDiffAt ℝ q (extDeriv a) x := by
  have hd : ContDiffAt ℝ q (fderiv ℝ a) x := ha.fderiv_right (by norm_cast)
  exact (alternatizeUncurryFinCLM ℝ E ℂ).contDiff.contDiffAt.comp x hd

/-- The order alpha, beta, followed by k ordered d-alpha factors. -/
def sourcePrimitiveSlots (k : ℕ) :
    (Fin 1 ⊕ (Fin 1 ⊕ WedgePowerSlots k)) ≃ Fin (2*(k+1)) :=
  (sphereFrameSlots k).trans (powerFinEquiv (k+1))

def sourcePrimitiveFin {k : ℕ}
    (a b : ComplexEuclidean (k+2) → ComplexEuclidean (k+2) →L[ℝ] ℂ)
    (x : ComplexEuclidean (k+2)) :
    ComplexEuclidean (k+2) [⋀^Fin (2*(k+1))]→ₗ[ℝ] ℂ :=
  (wedge (oneForm a x).toAlternatingMap
    (wedge (oneForm b x).toAlternatingMap
      (wedgePower (extDeriv (oneForm a) x).toAlternatingMap k))).domDomCongr
        (sourcePrimitiveSlots k)

/-- The literal homogeneous primitive, continuously bundled by exact finite
basis expansion. No exterior differentiation identity is assumed here. -/
def sourceHomogeneousPrimitive {k N m : ℕ}
    (G : Fin N → MvPolynomial (Fin (k+2)) ℂ) (t : ℝ)
    (x : ComplexEuclidean (k+2)) :
    ComplexEuclidean (k+2) [⋀^Fin (2*(k+1))]→L[ℝ] ℂ :=
  bundleFiniteForm (sphereFrame (k+1)).toBasis
    (sourcePrimitiveFin (alphaPath (polynomialMap G) (coordinateMap (k+2)) m t)
      (betaLinear (polynomialMap G) (coordinateMap (k+2)) m) x)

theorem sourceHomogeneousPrimitive_eq {k N m : ℕ}
    (G : Fin N → MvPolynomial (Fin (k+2)) ℂ) (t : ℝ)
    (x : ComplexEuclidean (k+2)) :
    (sourceHomogeneousPrimitive (m := m) G t x).toAlternatingMap =
      sourcePrimitiveFin (alphaPath (polynomialMap G) (coordinateMap (k+2)) m t)
        (betaLinear (polynomialMap G) (coordinateMap (k+2)) m) x :=
  bundleFiniteForm_eq _ _

theorem MassHypotheses.sourceHomogeneousPrimitive_contDiffAt {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+2))} {f : Fin N → ComplexEuclidean (k+2) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+2)) ℂ} (h : MassHypotheses (k+2) N m U f G)
    {x : ComplexEuclidean (k+2)} (hx : x ≠ 0) (t : ℝ) (q : ℕ) :
    ContDiffAt ℝ q (sourceHomogeneousPrimitive (m := m) G t) x := by
  apply contDiffAt_bundleFiniteForm
  intro v
  have hs := h.alpha_beta_contDiffAt hx t q
  have hs1 := h.alpha_beta_contDiffAt hx t (q+1)
  apply contDiffAt_wedge_eval q
  · intro w
    exact contDiffAt_form_eval q (contDiffAt_oneForm_order q hs.1) w
  · apply contDiffAt_wedge_eval q
    · intro w
      exact contDiffAt_form_eval q (contDiffAt_oneForm_order q hs.2) w
    · apply contDiffAt_wedgePower_eval q
      intro w
      exact contDiffAt_form_eval q (contDiffAt_extDeriv_order q
        (contDiffAt_oneForm_order (q+1) hs1.1)) w

theorem MassHypotheses.sourceHomogeneousPrimitive_C2 {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+2))} {f : Fin N → ComplexEuclidean (k+2) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+2)) ℂ} (h : MassHypotheses (k+2) N m U f G)
    (t : ℝ) : ContDiffOn ℝ 2 (sourceHomogeneousPrimitive (m := m) G t) ({0}ᶜ) := by
  intro x hx
  exact (h.sourceHomogeneousPrimitive_contDiffAt (by simpa using hx) t 2).contDiffWithinAt

end Mahler

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SphereVolumeOrientation -/
section
namespace OAI

open Complex

namespace Mahler

/-- The cofactor frame is the actual interleaved real orthonormal coordinate
frame, with the same index equivalence used for the volume form. -/
lemma sphereFrame_interleaved (k : ℕ) (s : WedgePowerSlots (k+1)) :
    sphereFrame k (ambientFinEquiv k s) = interleavedBasis s := by
  simp only [sphereFrame, OrthonormalBasis.reindex_apply,
    Pi.orthonormalBasis_apply]
  obtain ⟨j,α,h⟩ : ∃ j α, pairSlotEquiv (k+1) s = (j,α) := ⟨_,_,rfl⟩
  fin_cases α <;> simp [interleavedBasis, h, Complex.coe_orthonormalBasisOneI]

/-- The volume form evaluates to +1 on a real orthonormal frame.
This verifies its Euclidean metric normalization as well as its sign. -/
theorem sphereVolume_orthonormalFrame (k : ℕ) : sphereVolume k (sphereFrame k) = 1 := by
  rw [sphereVolume, AlternatingMap.domDomCongr_apply]
  have he : sphereFrame k ∘ ambientFinEquiv k = interleavedBasis :=
    funext (sphereFrame_interleaved k)
  rw [he, interleavedVolume_basis]

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.CoordinateBall -/
section
namespace OAI

noncomputable section
open Set MeasureTheory
open scoped Topology
namespace MahlerStokes

/-- The squared Euclidean radius, in real coordinates with standard Lebesgue measure. -/
def radiusSq {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, x i ^ 2
/-- An actual Euclidean ball in coordinates; the ambient Pi norm is irrelevant. -/
def coordBall (n : ℕ) (R : ℝ) : Set (Fin n → ℝ) := {x | radiusSq x < R ^ 2}
def chord {n : ℕ} (R : ℝ) (y : Fin n → ℝ) : ℝ := Real.sqrt (R ^ 2 - radiusSq y)

lemma radiusSq_insertNth {n : ℕ} (i : Fin (n+1)) (t : ℝ) (y : Fin n → ℝ) :
    radiusSq (i.insertNth t y) = t ^ 2 + radiusSq y := by
  unfold radiusSq
  rw [Fin.sum_univ_succAbove _ i]
  simp

lemma measurableSet_coordBall (n : ℕ) (R : ℝ) : MeasurableSet (coordBall n R) := by
  apply IsOpen.measurableSet
  exact isOpen_lt (by unfold radiusSq; fun_prop) continuous_const

lemma ball_slice {n : ℕ} (i : Fin (n+1)) (R : ℝ) (y : Fin n → ℝ) :
    {t : ℝ | i.insertNth t y ∈ coordBall (n+1) R} = Ioo (-chord R y) (chord R y) := by
  ext t
  simp only [coordBall, mem_ofPred_eq, radiusSq_insertNth, mem_Ioo, chord]
  by_cases h : 0 ≤ R ^ 2 - radiusSq y
  · rw [← abs_lt, ← Real.sqrt_sq_eq_abs t, Real.sqrt_lt_sqrt_iff (sq_nonneg t)]
    constructor <;> intro ht <;> linarith
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)]
    constructor
    · intro ht; nlinarith [sq_nonneg t]
    · intro ht; linarith

/-- Fubini in the i-th coordinate, for an actual restricted Lebesgue integral. -/
theorem setIntegral_slice {n : ℕ} (i : Fin (n+1)) {s : Set (Fin (n+1) → ℝ)}
    (hs : MeasurableSet s) (f : (Fin (n+1) → ℝ) → ℝ) (hf : IntegrableOn f s) :
    (∫ x in s, f x) = ∫ y : Fin n → ℝ, ∫ t in {t | i.insertNth t y ∈ s}, f (i.insertNth t y) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
  have hint : Integrable (fun p : ℝ × (Fin n → ℝ) => s.indicator f (i.insertNth p.1 p.2)) :=
    (hp.integrable_comp_emb e.symm.measurableEmbedding).2 (hf.integrable_indicator hs)
  calc
    (∫ x in s, f x) = ∫ p : ℝ × (Fin n → ℝ), s.indicator f (i.insertNth p.1 p.2) := by
      rw [← integral_indicator hs]
      exact (hp.integral_comp e.symm.measurableEmbedding (s.indicator f)).symm
    _ = ∫ y : Fin n → ℝ, ∫ t : ℝ, s.indicator f (i.insertNth t y) := (integral_prod _ hint).trans (integral_integral_swap hint)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      change _ = ∫ t in (fun t : ℝ => i.insertNth t y) ⁻¹' s, f (i.insertNth t y)
      rw [← integral_indicator (hs.preimage (by fun_prop : Measurable (fun t : ℝ => i.insertNth t y)))]
      congr 1

lemma coordBall_subset_cube {n : ℕ} (R : ℝ) :
    coordBall n R ⊆ Icc (fun _ => -|R|) (fun _ => |R|) := by
  intro x hx
  have hx' : radiusSq x < R ^ 2 := hx
  have hi (i : Fin n) : |x i| < |R| := by
    have hs : x i ^ 2 ≤ radiusSq x := Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    nlinarith [sq_abs (x i), sq_abs R, abs_nonneg (x i), abs_nonneg R]
  exact ⟨fun i => (abs_lt.mp (hi i)).1.le, fun i => (abs_lt.mp (hi i)).2.le⟩

lemma integrableOn_coordBall {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Continuous f) (R : ℝ) : IntegrableOn f (coordBall n R) :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set (coordBall_subset_cube R)

lemma hasDerivAt_insertNth {n : ℕ} (i : Fin (n+1)) (y : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (i.insertNth s y : Fin (n+1) → ℝ)) (Pi.single i 1) t := by
  have he : (fun s : ℝ => (i.insertNth s y : Fin (n+1) → ℝ)) =
      Function.update (i.insertNth (0 : ℝ) y : Fin (n+1) → ℝ) i := by
    funext s
    apply funext
    rw [i.forall_iff_succAbove]
    constructor
    · simp
    · intro j; simp
  rw [he]
  exact hasDerivAt_update _ i t

/-- Divergence for one component on an actual Euclidean ball, by integration
along coordinate chords. Each boundary term is an ordinary Lebesgue integral
on a hemisphere parameter domain; its sign is outward from the ball. -/
theorem integral_partial_coordBall {n : ℕ} (i : Fin (n+1)) (R : ℝ)
    (f : (Fin (n+1) → ℝ) → ℝ) (hf : Differentiable ℝ f)
    (hg : Continuous (fun x => fderiv ℝ f x (Pi.single i 1))) :
    (∫ x in coordBall (n+1) R, fderiv ℝ f x (Pi.single i 1)) =
      ∫ y in coordBall n R,
        f (i.insertNth (chord R y) y) - f (i.insertNth (-chord R y) y) := by
  rw [setIntegral_slice i (measurableSet_coordBall _ _) _ (integrableOn_coordBall hg R)]
  have he (y : Fin n → ℝ) :
      (∫ t in {t | i.insertNth t y ∈ coordBall (n+1) R}, fderiv ℝ f (i.insertNth t y) (Pi.single i 1)) =
        f (i.insertNth (chord R y) y) - f (i.insertNth (-chord R y) y) := by
    rw [ball_slice]
    have hc : Continuous (fun t : ℝ => fderiv ℝ f (i.insertNth t y) (Pi.single i 1)) :=
      hg.comp (by fun_prop)
    have hd (t : ℝ) := (hf (i.insertNth t y)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_insertNth i y t)
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (neg_le_self (Real.sqrt_nonneg _) : -chord R y ≤ chord R y)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)
  simp_rw [he]
  rw [← integral_indicator (measurableSet_coordBall n R)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ coordBall n R
  · simp [hy]
  · have hz : chord R y = 0 := Real.sqrt_eq_zero_of_nonpos (by change ¬radiusSq y < R^2 at hy; linarith)
    simp [hy, hz]

/-- Actual divergence equals the sum of oriented hemisphere-coordinate fluxes. -/
theorem integral_divergence_coordBall {n : ℕ} (R : ℝ)
    (F : Fin (n+1) → (Fin (n+1) → ℝ) → ℝ)
    (hF : ∀ i, Differentiable ℝ (F i))
    (hD : ∀ i, Continuous (fun x => fderiv ℝ (F i) x (Pi.single i 1))) :
    (∫ x in coordBall (n+1) R, ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) =
      ∑ i, ∫ y in coordBall n R,
        F i (i.insertNth (chord R y) y) - F i (i.insertNth (-chord R y) y) := by
  rw [integral_finsetSum _ (fun i _ => integrableOn_coordBall (hD i) R)]
  exact Finset.sum_congr rfl (fun i _ => integral_partial_coordBall i R (F i) (hF i) (hD i))

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.CoordinateAnnulus -/
section
namespace OAI

noncomputable section
open Set MeasureTheory
namespace MahlerStokes

/-- The closed annulus is used only for local differentiability and continuity. -/
def closedShell (n : ℕ) (a R : ℝ) : Set (Fin n → ℝ) :=
  {x | a^2 ≤ radiusSq x ∧ radiusSq x ≤ R^2}

set_option maxHeartbeats 3200000 in
/-- Fundamental theorem of calculus on a punctured chord. No regularity
is required in the deleted middle interval. -/
theorem integral_punctured_chord {a A : ℝ} (ha : 0 ≤ a) (hA : a ≤ A)
    (f g : ℝ → ℝ)
    (hl : ∀ t ∈ Icc (-A) (-a), HasDerivAt f (g t) t)
    (hr : ∀ t ∈ Icc a A, HasDerivAt f (g t) t)
    (hgl : IntervalIntegrable g volume (-A) (-a))
    (hgr : IntervalIntegrable g volume a A) :
    (∫ t in Ioo (-A) A \ Ioo (-a) a, g t) =
      (f A - f (-A)) - (f a - f (-a)) := by
  have hs : Ioo (-A) A \ Ioo (-a) a = Ioc (-A) (-a) ∪ Ico a A := by
    ext t
    simp only [mem_sdiff, mem_Ioo, mem_union, mem_Ioc, mem_Ico]
    constructor
    · rintro ⟨⟨htl,htr⟩, ht⟩
      by_cases hta : t ≤ -a
      · exact Or.inl ⟨htl, hta⟩
      · exact Or.inr ⟨le_of_not_gt (fun h => ht ⟨lt_of_not_ge hta,h⟩), htr⟩
    · rintro (⟨htl,htr⟩ | ⟨htl,htr⟩)
      · exact ⟨⟨htl, by linarith⟩, fun h => by linarith [h.1]⟩
      · exact ⟨⟨by linarith, htr⟩, fun h => by linarith [h.2]⟩
  have hd : AEDisjoint volume (Ioc (-A) (-a)) (Ico a A) := by
    apply measure_mono_null (t := ({0} : Set ℝ))
    · intro t ht
      simp only [mem_inter_iff, mem_Ioc, mem_Ico, mem_singleton_iff] at ht ⊢
      linarith [ht.1.2, ht.2.1]
    · exact measure_singleton 0
  have hIl : IntegrableOn g (Ioc (-A) (-a)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_le_neg hA)).1 hgl
  have hIr : IntegrableOn g (Ico a A) :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le hA).1 hgr
  have heL : (∫ t in (-A)..(-a), g t) = f (-a) - f (-A) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa only [uIcc_of_le (neg_le_neg hA)] using hl) hgl
  have heR : (∫ t in a..A, g t) = f A - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa only [uIcc_of_le hA] using hr) hgr
  rw [hs, setIntegral_union₀ hd measurableSet_Ico.nullMeasurableSet hIl hIr]
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_neg hA),
    ← intervalIntegral.integral_of_le hA, heL, heR]
  ring

lemma chord_mono {n : ℕ} {a R : ℝ} (h : a^2 ≤ R^2) (y : Fin n → ℝ) :
    chord a y ≤ chord R y := Real.sqrt_le_sqrt (sub_le_sub_right h _)

lemma chord_shell {n : ℕ} {a R : ℝ} {y : Fin n → ℝ}
    (hy : y ∈ coordBall n R) {t : ℝ}
    (ht : t ∈ Icc (-chord R y) (-chord a y) ∪ Icc (chord a y) (chord R y))
    (i : Fin (n+1)) : i.insertNth t y ∈ closedShell (n+1) a R := by
  have hR : (chord R y)^2 = R^2 - radiusSq y :=
    Real.sq_sqrt (by change radiusSq y < R^2 at hy; linarith)
  have ha : a^2 - radiusSq y ≤ (chord a y)^2 := by
    by_cases h : 0 ≤ a^2 - radiusSq y
    · exact (Real.sq_sqrt h).ge
    · exact le_trans (le_of_not_ge h) (sq_nonneg _)
  have hnA : 0 ≤ chord R y := Real.sqrt_nonneg _
  have hna : 0 ≤ chord a y := Real.sqrt_nonneg _
  have htabs : chord a y ≤ |t| ∧ |t| ≤ chord R y := by
    rcases ht with ht | ht
    · rw [abs_of_nonpos (by linarith [ht.2])]
      constructor <;> linarith [ht.1, ht.2]
    · rw [abs_of_nonneg (by linarith [ht.1])]
      exact ht
  have hlo := (sq_le_sq₀ hna (abs_nonneg t)).2 htabs.1
  have hhi := (sq_le_sq₀ (abs_nonneg t) hnA).2 htabs.2
  change a^2 ≤ radiusSq (i.insertNth t y) ∧ radiusSq (i.insertNth t y) ≤ R^2
  rw [radiusSq_insertNth]
  rw [sq_abs] at hlo hhi
  constructor <;> linarith

/-- Open-ball puncture; the inner sphere has zero volume. -/
def coordAnnulus (n : ℕ) (a R : ℝ) : Set (Fin n → ℝ) :=
  coordBall n R \ coordBall n a

lemma boundary_difference_zero {n : ℕ} (i : Fin (n+1)) (R : ℝ)
    (f : (Fin (n+1) → ℝ) → ℝ) {y : Fin n → ℝ} (hy : y ∉ coordBall n R) :
    f (i.insertNth (chord R y) y) - f (i.insertNth (-chord R y) y) = 0 := by
  have hz : chord R y = 0 := Real.sqrt_eq_zero_of_nonpos
    (by change ¬ radiusSq y < R^2 at hy; linarith)
  simp [hz]

lemma integral_boundary_difference {n : ℕ} (i : Fin (n+1)) (R : ℝ)
    (f : (Fin (n+1) → ℝ) → ℝ) :
    (∫ y : Fin n → ℝ, f (i.insertNth (chord R y) y) - f (i.insertNth (-chord R y) y)) =
      ∫ y in coordBall n R, f (i.insertNth (chord R y) y) - f (i.insertNth (-chord R y) y) := by
  rw [← integral_indicator (measurableSet_coordBall n R)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ coordBall n R
  · simp [hy]
  · simp [hy, boundary_difference_zero i R f hy]

/-- Divergence for one component on an annulus. Differentiability and
continuity of the actual partial derivative are required only on its closed
shell, so a singularity anywhere inside the hole is permitted. -/
theorem integral_partial_coordAnnulus {n : ℕ} (i : Fin (n+1)) {a R : ℝ}
    (haR : a^2 ≤ R^2) (f : (Fin (n+1) → ℝ) → ℝ)
    (hf : ∀ x ∈ closedShell (n+1) a R, DifferentiableAt ℝ f x)
    (hg : ContinuousOn (fun x => fderiv ℝ f x (Pi.single i 1)) (closedShell (n+1) a R))
    (hgi : IntegrableOn (fun x => fderiv ℝ f x (Pi.single i 1)) (coordAnnulus (n+1) a R))
    (hbR : Integrable (fun y : Fin n → ℝ =>
      f (i.insertNth (chord R y) y) - f (i.insertNth (-chord R y) y)))
    (hba : Integrable (fun y : Fin n → ℝ =>
      f (i.insertNth (chord a y) y) - f (i.insertNth (-chord a y) y))) :
    (∫ x in coordAnnulus (n+1) a R, fderiv ℝ f x (Pi.single i 1)) =
      (∫ y in coordBall n R, f (i.insertNth (chord R y) y) - f (i.insertNth (-chord R y) y)) -
      ∫ y in coordBall n a, f (i.insertNth (chord a y) y) - f (i.insertNth (-chord a y) y) := by
  rw [setIntegral_slice i (s := coordAnnulus (n+1) a R) ((measurableSet_coordBall _ _).diff (measurableSet_coordBall _ _)) _ hgi]
  have hslice (y : Fin n → ℝ) :
      {t : ℝ | i.insertNth t y ∈ coordAnnulus (n+1) a R} =
        Ioo (-chord R y) (chord R y) \ Ioo (-chord a y) (chord a y) := by
    change {t | i.insertNth t y ∈ coordBall (n+1) R} \ {t | i.insertNth t y ∈ coordBall (n+1) a} = _
    rw [ball_slice, ball_slice]
  simp_rw [hslice]
  have he (y : Fin n → ℝ) :
      (∫ t in Ioo (-chord R y) (chord R y) \ Ioo (-chord a y) (chord a y),
        fderiv ℝ f (i.insertNth t y) (Pi.single i 1)) =
      (f (i.insertNth (chord R y) y) - f (i.insertNth (-chord R y) y)) -
      (f (i.insertNth (chord a y) y) - f (i.insertNth (-chord a y) y)) := by
    by_cases hy : y ∈ coordBall n R
    · have hleft : MapsTo (fun t : ℝ => i.insertNth t y) (Icc (-chord R y) (-chord a y))
          (closedShell (n+1) a R) := fun t ht => chord_shell hy (Or.inl ht) i
      have hright : MapsTo (fun t : ℝ => i.insertNth t y) (Icc (chord a y) (chord R y))
          (closedShell (n+1) a R) := fun t ht => chord_shell hy (Or.inr ht) i
      apply integral_punctured_chord (a := chord a y) (A := chord R y) (Real.sqrt_nonneg _) (chord_mono haR y)
        (fun t => f (i.insertNth t y)) (fun t => fderiv ℝ f (i.insertNth t y) (Pi.single i 1))
      · intro t ht
        exact (hf _ (hleft ht)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_insertNth i y t)
      · intro t ht
        exact (hf _ (hright ht)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_insertNth i y t)
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le (neg_le_neg (chord_mono haR y))]
        exact hg.comp (by fun_prop) hleft
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le (chord_mono haR y)]
        exact hg.comp (by fun_prop) hright
    · have hya : y ∉ coordBall n a := by
        intro h; apply hy; change radiusSq y < R^2; exact lt_of_lt_of_le h haR
      have hz : chord R y = 0 := Real.sqrt_eq_zero_of_nonpos
        (by change ¬radiusSq y < R^2 at hy; linarith)
      simp [hz, boundary_difference_zero i a f hya]
  simp_rw [he]
  rw [integral_sub hbR hba, integral_boundary_difference i R f, integral_boundary_difference i a f]

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ShellRegularity -/
section
namespace OAI

noncomputable section
open Set MeasureTheory
namespace MahlerStokes

def coordClosedBall (n : ℕ) (R : ℝ) : Set (Fin n → ℝ) := {x | radiusSq x ≤ R^2}

lemma continuous_radiusSq (n : ℕ) : Continuous (radiusSq (n := n)) := by
  unfold radiusSq; fun_prop

lemma isCompact_coordClosedBall (n : ℕ) (R : ℝ) : IsCompact (coordClosedBall n R) := by
  have hs : coordClosedBall n R ⊆ Icc (fun _ => -|R|) (fun _ => |R|) := by
    intro x hx
    have hi (i : Fin n) : |x i| ≤ |R| := by
      have hsum : x i ^ 2 ≤ radiusSq x := Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      have hx' : radiusSq x ≤ R^2 := hx
      nlinarith [sq_abs (x i), sq_abs R, abs_nonneg (x i), abs_nonneg R]
    exact ⟨fun i => (abs_le.mp (hi i)).1, fun i => (abs_le.mp (hi i)).2⟩
  exact isCompact_Icc.of_isClosed_subset (isClosed_le (continuous_radiusSq n) continuous_const) hs

lemma isCompact_closedShell (n : ℕ) (a R : ℝ) : IsCompact (closedShell n a R) := by
  apply (isCompact_coordClosedBall n R).of_isClosed_subset
  · exact (isClosed_le continuous_const (continuous_radiusSq n)).inter
      (isClosed_le (continuous_radiusSq n) continuous_const)
  · intro x hx; exact hx.2

lemma coordAnnulus_subset_shell (n : ℕ) (a R : ℝ) :
    coordAnnulus n a R ⊆ closedShell n a R := by
  intro x hx
  exact ⟨le_of_not_gt hx.2, hx.1.le⟩

lemma integrableOn_shell_annulus {n : ℕ} {a R : ℝ} {g : (Fin n → ℝ) → ℝ}
    (hg : ContinuousOn g (closedShell n a R)) : IntegrableOn g (coordAnnulus n a R) :=
  (hg.integrableOn_compact (isCompact_closedShell n a R)).mono_set (coordAnnulus_subset_shell n a R)

lemma radiusSq_boundary {n : ℕ} (i : Fin (n+1)) (R : ℝ) {y : Fin n → ℝ}
    (hy : y ∈ coordClosedBall n R) :
    radiusSq (i.insertNth (chord R y) y) = R^2 ∧
    radiusSq (i.insertNth (-chord R y) y) = R^2 := by
  have hc : (chord R y)^2 = R^2 - radiusSq y := Real.sq_sqrt (sub_nonneg.mpr hy)
  simp only [radiusSq_insertNth, neg_sq]
  constructor <;> linarith

/-- Boundary integrability follows from ordinary continuity on the sphere. -/
lemma integrable_boundary_difference {n : ℕ} (i : Fin (n+1)) (R : ℝ)
    (f : (Fin (n+1) → ℝ) → ℝ) (hf : ContinuousOn f {x | radiusSq x = R^2}) :
    Integrable (fun y : Fin n → ℝ =>
      f (i.insertNth (chord R y) y) - f (i.insertNth (-chord R y) y)) := by
  have hch : Continuous (chord (n := n) R) := by
    unfold chord; exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_radiusSq n))
  have htop : ContinuousOn (fun y : Fin n → ℝ => f (i.insertNth (chord R y) y)) (coordClosedBall n R) :=
    hf.comp (by fun_prop) (fun y hy => (radiusSq_boundary i R hy).1)
  have hbot : ContinuousOn (fun y : Fin n → ℝ => f (i.insertNth (-chord R y) y)) (coordClosedBall n R) :=
    hf.comp (by fun_prop) (fun y hy => (radiusSq_boundary i R hy).2)
  have hint : IntegrableOn (fun y : Fin n → ℝ =>
      f (i.insertNth (chord R y) y) - f (i.insertNth (-chord R y) y)) (coordBall n R) :=
    ((htop.sub hbot).integrableOn_compact (isCompact_coordClosedBall n R)).mono_set (fun x hy => (show radiusSq x < R^2 from hy).le)
  have he : (coordBall n R).indicator (fun y : Fin n → ℝ =>
      f (i.insertNth (chord R y) y) - f (i.insertNth (-chord R y) y)) =
      (fun y : Fin n → ℝ => f (i.insertNth (chord R y) y) - f (i.insertNth (-chord R y) y)) := by
    funext y
    by_cases hy : y ∈ coordBall n R
    · simp [hy]
    · simp [hy, boundary_difference_zero i R f hy]
  rw [← he]
  exact hint.integrable_indicator (measurableSet_coordBall n R)

/-- The annulus identity under local C1 assumptions only; integrability of
both volume and boundary terms is proved, not assumed. -/
theorem integral_partial_annulus_of_C1 {n : ℕ} (i : Fin (n+1)) {a R : ℝ}
    (haR : a^2 ≤ R^2) (f : (Fin (n+1) → ℝ) → ℝ)
    (hf : ∀ x ∈ closedShell (n+1) a R, DifferentiableAt ℝ f x)
    (hg : ContinuousOn (fun x => fderiv ℝ f x (Pi.single i 1)) (closedShell (n+1) a R)) :
    (∫ x in coordAnnulus (n+1) a R, fderiv ℝ f x (Pi.single i 1)) =
      (∫ y in coordBall n R, f (i.insertNth (chord R y) y) - f (i.insertNth (-chord R y) y)) -
      ∫ y in coordBall n a, f (i.insertNth (chord a y) y) - f (i.insertNth (-chord a y) y) := by
  have hc : ContinuousOn f (closedShell (n+1) a R) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  apply integral_partial_coordAnnulus i haR f hf hg (integrableOn_shell_annulus hg)
  · apply integrable_boundary_difference
    exact hc.mono (fun x hx => ⟨hx ▸ haR, hx.le⟩)
  · apply integrable_boundary_difference
    exact hc.mono (fun x hx => ⟨hx.ge, hx ▸ haR⟩)

/-- Full divergence with the inner sphere oriented outward from its own ball.
Its flux consequently occurs with a minus sign. -/
theorem integral_divergence_annulus_of_C1 {n : ℕ} {a R : ℝ} (haR : a^2 ≤ R^2)
    (F : Fin (n+1) → (Fin (n+1) → ℝ) → ℝ)
    (hF : ∀ i x, x ∈ closedShell (n+1) a R → DifferentiableAt ℝ (F i) x)
    (hD : ∀ i, ContinuousOn (fun x => fderiv ℝ (F i) x (Pi.single i 1)) (closedShell (n+1) a R)) :
    (∫ x in coordAnnulus (n+1) a R, ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) =
      (∑ i, ∫ y in coordBall n R,
        F i (i.insertNth (chord R y) y) - F i (i.insertNth (-chord R y) y)) -
      ∑ i, ∫ y in coordBall n a,
        F i (i.insertNth (chord a y) y) - F i (i.insertNth (-chord a y) y) := by
  rw [integral_finsetSum _ (fun i _ => integrableOn_shell_annulus (hD i)), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => integral_partial_annulus_of_C1 i haR (F i) (hF i) (hD i))

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.CoordinateSphere -/
section
namespace OAI

noncomputable section
open Set MeasureTheory
namespace MahlerStokes

lemma finite_radiusSq_slice {n : ℕ} (i : Fin (n+1)) (R : ℝ) (y : Fin n → ℝ) :
    Set.Finite {t : ℝ | radiusSq (i.insertNth t y) = R^2} := by
  apply (Set.toFinite ({chord R y, -chord R y} : Set ℝ)).subset
  intro t ht
  have hsq : t^2 = R^2 - radiusSq y := by
    change radiusSq (i.insertNth t y) = R^2 at ht
    rw [radiusSq_insertNth] at ht; linarith
  have hc : (chord R y)^2 = R^2 - radiusSq y := Real.sq_sqrt (hsq ▸ sq_nonneg t)
  have he : t = chord R y ∨ t = -chord R y := sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans hc.symm)
  simpa only [mem_insert_iff, mem_singleton_iff] using he

/-- Coordinate Euclidean spheres have zero Lebesgue measure. -/
theorem volume_coordSphere {n : ℕ} (R : ℝ) :
    volume {x : Fin (n+1) → ℝ | radiusSq x = R^2} = 0 := by
  let s : Set (Fin (n+1) → ℝ) := {x | radiusSq x = R^2}
  have hs : MeasurableSet s := (isClosed_eq (continuous_radiusSq _) continuous_const).measurableSet
  have hsub : s ⊆ coordClosedBall (n+1) R := fun x hx => hx.le
  have hf : IntegrableOn (fun _ : Fin (n+1) → ℝ => (1 : ℝ)) s :=
    (continuous_const.continuousOn.integrableOn_compact (isCompact_coordClosedBall (n+1) R)).mono_set hsub
  have hi : (∫ x in s, (1 : ℝ)) = 0 := by
    rw [setIntegral_slice (0 : Fin (n+1)) hs _ hf]
    have hz (y : Fin n → ℝ) :
        (∫ t in {t | (0 : Fin (n+1)).insertNth t y ∈ s}, (1 : ℝ)) = 0 := by
      apply setIntegral_measure_zero
      exact (finite_radiusSq_slice 0 R y).measure_zero volume
    simp_rw [hz]
    simp
  have hfinite : volume s ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_coordClosedBall (n+1) R).measure_ne_top (measure_mono hsub)
  have hr : (volume s).toReal = 0 := by simpa [measureReal_def] using hi
  exact (ENNReal.toReal_eq_zero_iff _).1 hr |>.resolve_right hfinite

/-- Removing the closed inner ball changes no volume integral. -/
theorem coordAnnulus_ae_eq_puncture {n : ℕ} (a R : ℝ) :
    coordAnnulus (n+1) a R =ᵐ[volume]
      coordBall (n+1) R \ coordClosedBall (n+1) a := by
  have hae : ∀ᵐ x : Fin (n+1) → ℝ ∂volume, x ∉ {x | radiusSq x = a^2} :=
    (ae_iff).2 (by simpa using volume_coordSphere (n := n) a)
  filter_upwards [hae] with x hx
  change (radiusSq x < R^2 ∧ ¬radiusSq x < a^2) ↔
    (radiusSq x < R^2 ∧ ¬radiusSq x ≤ a^2)
  have hn : radiusSq x ≠ a^2 := hx
  constructor
  · intro h; exact ⟨h.1, fun hh => hn (le_antisymm hh (le_of_not_gt h.2))⟩
  · intro h; exact ⟨h.1, fun hh => h.2 hh.le⟩

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.CoordinateEuclidean -/
section
namespace OAI

noncomputable section
open Set Metric
namespace MahlerStokes

/-- Explicit identification with the L2 Euclidean norm, rather than the
ambient supremum norm on the coordinate function space. -/
theorem radiusSq_eq_euclidean_norm_sq {n : ℕ} (x : Fin n → ℝ) :
    radiusSq x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖^2 := by
  simp [EuclideanSpace.real_norm_sq_eq, radiusSq]

theorem coordBall_eq_euclidean_ball {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    coordBall n R = (fun x : Fin n → ℝ => (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))) ⁻¹'
      ball 0 R := by
  ext x
  change radiusSq x < R^2 ↔ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) - 0‖ < R
  rw [sub_zero, radiusSq_eq_euclidean_norm_sq]
  exact sq_lt_sq₀ (norm_nonneg _) hR

theorem coordClosedBall_eq_euclidean_closedBall {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    coordClosedBall n R = (fun x : Fin n → ℝ => (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))) ⁻¹'
      closedBall 0 R := by
  ext x
  change radiusSq x ≤ R^2 ↔ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) - 0‖ ≤ R
  rw [sub_zero, radiusSq_eq_euclidean_norm_sq]
  exact sq_le_sq₀ (norm_nonneg _) hR

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ComplexCoordinates -/
section
namespace OAI

noncomputable section
open Set MeasureTheory WithLp
open scoped ENNReal
namespace MahlerStokes

/-- Interleaved real coordinates: index 2i is real and index 2i+1 imaginary. -/
def interleavedEuclidean (n : ℕ) :
    EuclideanSpace ℝ (Fin (n*2)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun x := toLp 2 (fun i => ⟨x (finProdFinEquiv (i,0)), x (finProdFinEquiv (i,1))⟩)
  invFun z := toLp 2 (fun j => if (finProdFinEquiv.symm j).2 = 0 then
    (z (finProdFinEquiv.symm j).1).re else (z (finProdFinEquiv.symm j).1).im)
  left_inv x := by
    ext j
    obtain ⟨⟨i,k⟩, rfl⟩ := finProdFinEquiv.surjective j
    fin_cases k <;> simp
  right_inv z := by
    ext i; simp
  map_add' x y := by ext i; rfl
  map_smul' c x := by
    ext i : 1
    apply Complex.ext <;> simp [Complex.real_smul]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    rw [← Equiv.sum_comp finProdFinEquiv]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_two, Complex.sq_norm]
    simp only [Complex.normSq_apply, pow_two]
    rfl

/-- The same coordinate map on the ordinary Pi space used by the Stokes integrals. -/
def complexCoordinates (n : ℕ) :
    (Fin (n*2) → ℝ) ≃L[ℝ] EuclideanSpace ℂ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n*2) => ℝ)).symm.trans
    (interleavedEuclidean n).toContinuousLinearEquiv

lemma complexCoordinates_apply (n : ℕ) (x : Fin (n*2) → ℝ) (i : Fin n) :
    complexCoordinates n x i = ⟨x (finProdFinEquiv (i,0)), x (finProdFinEquiv (i,1))⟩ := rfl

/-- Euclidean volume is transported with factor exactly one. -/
theorem measurePreserving_complexCoordinates (n : ℕ) :
    MeasurePreserving (complexCoordinates n) := by
  exact (interleavedEuclidean n).measurePreserving.comp
    (PiLp.volume_preserving_toLp (Fin (n*2)))

/-- The coordinate squared radius is exactly the complex Euclidean squared norm. -/
theorem norm_complexCoordinates_sq (n : ℕ) (x : Fin (n*2) → ℝ) :
    ‖complexCoordinates n x‖^2 = radiusSq x := by
  rw [radiusSq_eq_euclidean_norm_sq]
  exact congrArg (fun t : ℝ => t^2) ((interleavedEuclidean n).norm_map _)

/-- The coordinate map sends the ordered real basis to x_i,y_i without a
sign or scale change. -/
theorem complexCoordinates_basis (n : ℕ) (i : Fin n) (b : Fin 2) :
    complexCoordinates n (Pi.single (finProdFinEquiv (i,b)) 1) =
      EuclideanSpace.single i (if b = 0 then 1 else Complex.I) := by
  ext j : 1
  rw [complexCoordinates_apply]
  by_cases hij : i = j
  · subst j
    fin_cases b <;> simp <;> rfl
  · have hji : j ≠ i := Ne.symm hij
    fin_cases b <;> simp [hji] <;> rfl

 theorem interleavedIndex_val (n : ℕ) (i : Fin n) (b : Fin 2) :
    (finProdFinEquiv (i,b)).val = 2*i.val+b.val := by
  change b.val+2*i.val = _
  omega

/-- Ordinary real density integrals in the explicit interleaved coordinates. -/
theorem setIntegral_complexCoordinates (n : ℕ) (S : Set (EuclideanSpace ℂ (Fin n)))
    (f : EuclideanSpace ℂ (Fin n) → ℝ) :
    (∫ x in (complexCoordinates n) ⁻¹' S, f (complexCoordinates n x)) = ∫ z in S, f z :=
  (measurePreserving_complexCoordinates n).setIntegral_preimage_emb
    (complexCoordinates n).toHomeomorph.toMeasurableEquiv.measurableEmbedding f S

/-- Nonnegative mass integrals transport even when the mass is infinite. -/
theorem setLIntegral_complexCoordinates (n : ℕ) (S : Set (EuclideanSpace ℂ (Fin n)))
    (f : EuclideanSpace ℂ (Fin n) → ℝ≥0∞) :
    (∫⁻ x in (complexCoordinates n) ⁻¹' S, f (complexCoordinates n x)) = ∫⁻ z in S, f z :=
  (measurePreserving_complexCoordinates n).setLIntegral_comp_preimage_emb
    (complexCoordinates n).toHomeomorph.toMeasurableEquiv.measurableEmbedding f S

 theorem coordBall_complexCoordinates (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    coordBall (n*2) r = (complexCoordinates n) ⁻¹' Metric.ball 0 r := by
  ext x
  simp only [mem_preimage, Metric.mem_ball, dist_zero_right]
  change radiusSq x < r^2 ↔ ‖complexCoordinates n x‖ < r
  rw [← norm_complexCoordinates_sq]
  exact sq_lt_sq₀ (norm_nonneg _) hr

 theorem coordClosedBall_complexCoordinates (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    coordClosedBall (n*2) r = (complexCoordinates n) ⁻¹' Metric.closedBall 0 r := by
  ext x
  simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right]
  change radiusSq x ≤ r^2 ↔ ‖complexCoordinates n x‖ ≤ r
  rw [← norm_complexCoordinates_sq]
  exact sq_le_sq₀ (norm_nonneg _) hr

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SphereTransport -/
section
namespace OAI

noncomputable section
open Set MeasureTheory Metric
open scoped Pointwise
namespace MahlerStokes

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual restriction of a real linear isometry to the unit sphere. -/
def sphereIsometry (e : E ≃ₗᵢ[ℝ] F) : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 := by
  refine { toEquiv := ?_, continuous_toFun := ?_, continuous_invFun := ?_ }
  · exact {
      toFun := fun x => ⟨e (x : E), by simpa only [mem_sphere, dist_zero_right, e.norm_map] using x.property⟩
      invFun := fun y => ⟨e.symm (y : F), by simpa only [mem_sphere, dist_zero_right, e.symm.norm_map] using y.property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y) }
  · exact (e.continuous.comp continuous_subtype_val).subtype_mk _
  · exact (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

lemma sphereIsometry_cone_preimage (e : E ≃ₗᵢ[ℝ] F) (s : Set (sphere (0 : F) 1)) :
    Ioo (0 : ℝ) 1 • ((↑) '' ((sphereIsometry e) ⁻¹' s)) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨r, hr, e z, ⟨sphereIsometry e z, hz, rfl⟩, (e.map_smul r z).symm⟩
  · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, he⟩
    refine ⟨r, hr, e.symm z, ⟨(sphereIsometry e).symm z, ?_, rfl⟩, ?_⟩
    · simpa using hz
    · apply e.injective
      simpa using he

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

/-- Surface area induced by ambient volume is transported without a factor
by a volume-preserving real linear isometry. -/
theorem measurePreserving_sphereIsometry (e : E ≃ₗᵢ[ℝ] F)
    (μ : Measure E) (ν : Measure F) (he : MeasurePreserving e μ ν) :
    MeasurePreserving (sphereIsometry e) μ.toSphere ν.toSphere := by
  refine ⟨(sphereIsometry e).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (sphereIsometry e).measurable hs,
    Measure.toSphere_apply' _ ((sphereIsometry e).measurable hs),
    Measure.toSphere_apply' _ hs, sphereIsometry_cone_preimage]
  rw [e.toLinearEquiv.finrank_eq]
  congr 1
  exact he.measure_preimage_emb e.toHomeomorph.measurableEmbedding _

/-- The explicit interleaved real/complex map preserves the actual unit sphere area. -/
theorem measurePreserving_interleavedSphere (n : ℕ) :
    MeasurePreserving (sphereIsometry (interleavedEuclidean n))
      (volume : Measure (EuclideanSpace ℝ (Fin (n*2)))).toSphere
      (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere :=
  measurePreserving_sphereIsometry _ _ _ (interleavedEuclidean n).measurePreserving

/-- No integrability hypothesis is needed for change of variables along the
measure-preserving measurable equivalence. -/
theorem integral_interleavedSphere (n : ℕ)
    (f : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ) :
    (∫ x, f (sphereIsometry (interleavedEuclidean n) x)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n*2)))).toSphere) =
    ∫ z, f z ∂(volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere :=
  (measurePreserving_interleavedSphere n).integral_comp
    (sphereIsometry (interleavedEuclidean n)).measurableEmbedding f

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.FormStokes -/
section
namespace OAI

noncomputable section
open Set MeasureTheory
namespace MahlerStokes

/-- Ordered coordinate basis for dx_0 wedge ... wedge dx_n. -/
def coordinateBasis (n : ℕ) (i : Fin n) : Fin n → ℝ := Pi.single i 1

/-- Ball Stokes for alternating differential forms. The
boundary is written as explicit oriented hemisphere-coordinate integrals. -/
theorem integral_extDeriv_coordBall {n : ℕ} (R : ℝ)
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hω : Differentiable ℝ ω)
    (hD : ∀ i : Fin (n+1), Continuous (fun x =>
      fderiv ℝ (fun z => ω z (i.removeNth (coordinateBasis (n+1)))) x (coordinateBasis (n+1) i))) :
    (∫ x in coordBall (n+1) R, extDeriv ω x (coordinateBasis (n+1))) =
      ∑ i : Fin (n+1), (-1 : ℝ)^i.val *
        ∫ y in coordBall n R,
          ω (i.insertNth (chord R y) y) (i.removeNth (coordinateBasis (n+1))) -
          ω (i.insertNth (-chord R y) y) (i.removeNth (coordinateBasis (n+1))) := by
  have he (x : Fin (n+1) → ℝ) := extDeriv_apply (hω x) (coordinateBasis (n+1))
  simp_rw [he, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [integral_finsetSum _ (fun i _ => (integrableOn_coordBall (hD i) R).const_mul _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  congr 1
  exact integral_partial_coordBall i R _ (hω.continuousAlternatingMap_apply_const _) (hD i)

/-- Punctured-ball Stokes for actual differential forms, with no regularity
assumption in the interior of the removed inner ball. -/
theorem integral_extDeriv_coordAnnulus {n : ℕ} {a R : ℝ} (haR : a^2 ≤ R^2)
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hω : ∀ x ∈ closedShell (n+1) a R, DifferentiableAt ℝ ω x)
    (hD : ∀ i : Fin (n+1), ContinuousOn (fun x =>
      fderiv ℝ (fun z => ω z (i.removeNth (coordinateBasis (n+1)))) x (coordinateBasis (n+1) i))
      (closedShell (n+1) a R)) :
    (∫ x in coordAnnulus (n+1) a R, extDeriv ω x (coordinateBasis (n+1))) =
      (∑ i : Fin (n+1), (-1 : ℝ)^i.val *
        ∫ y in coordBall n R,
          ω (i.insertNth (chord R y) y) (i.removeNth (coordinateBasis (n+1))) -
          ω (i.insertNth (-chord R y) y) (i.removeNth (coordinateBasis (n+1)))) -
      ∑ i : Fin (n+1), (-1 : ℝ)^i.val *
        ∫ y in coordBall n a,
          ω (i.insertNth (chord a y) y) (i.removeNth (coordinateBasis (n+1))) -
          ω (i.insertNth (-chord a y) y) (i.removeNth (coordinateBasis (n+1))) := by
  have he : (∫ x in coordAnnulus (n+1) a R, extDeriv ω x (coordinateBasis (n+1))) =
      ∫ x in coordAnnulus (n+1) a R, ∑ i : Fin (n+1), (-1 : ℝ)^i.val *
        fderiv ℝ (fun z => ω z (i.removeNth (coordinateBasis (n+1)))) x (coordinateBasis (n+1) i) := by
    apply setIntegral_congr_fun ((measurableSet_coordBall _ _).diff (measurableSet_coordBall _ _))
    intro x hx
    simpa only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using
      extDeriv_apply (hω x (coordAnnulus_subset_shell _ _ _ hx)) (coordinateBasis (n+1))
  rw [he, integral_finsetSum _ (fun i _ => (integrableOn_shell_annulus (hD i)).const_mul _),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [coordinateBasis] at *
  rw [integral_const_mul, integral_partial_annulus_of_C1 i haR _
    (fun x hx => (hω x hx).continuousAlternatingMap_apply_const _) (hD i), mul_sub]

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ExactFormCoordinates -/
section
namespace OAI

noncomputable section
open Set Metric MeasureTheory
open scoped Topology ContDiff
namespace Mahler

/-- Coordinates in the positively oriented orthonormal frame already used by sphereFlux. -/
def fluxCoordinates (k : ℕ) :
    (Fin ((2*k+1)+1) → ℝ) ≃L[ℝ] ComplexEuclidean (k+1) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin ((2*k+1)+1) => ℝ)).symm.trans
    (sphereFrame k).repr.symm.toContinuousLinearEquiv

lemma fluxCoordinates_basis (k : ℕ) (i : Fin ((2*k+1)+1)) :
    fluxCoordinates k (MahlerStokes.coordinateBasis ((2*k+1)+1) i) = sphereFrame k i := by
  apply (sphereFrame k).repr.injective
  simp [fluxCoordinates, MahlerStokes.coordinateBasis, OrthonormalBasis.repr_self]

lemma fluxCoordinates_repr (k : ℕ) (x : Fin ((2*k+1)+1) → ℝ) :
    (sphereFrame k).repr (fluxCoordinates k x) = WithLp.toLp 2 x := by
  simp [fluxCoordinates]

lemma norm_fluxCoordinates_sq (k : ℕ) (x : Fin ((2*k+1)+1) → ℝ) :
    ‖fluxCoordinates k x‖^2 = MahlerStokes.radiusSq x := by
  rw [MahlerStokes.radiusSq_eq_euclidean_norm_sq]
  exact congrArg (fun t : ℝ => t^2) ((sphereFrame k).repr.symm.norm_map _)

/-- Real-part projection on continuous forms, as a continuous linear map. -/
def realFormCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℕ) :
    (E [⋀^Fin q]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin q]→L[ℝ] ℝ) :=
  ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℝ (Fin q) Complex.reCLM

@[simp] lemma realFormCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℕ} (a : E [⋀^Fin q]→L[ℝ] ℂ) (v : Fin q → E) :
    realFormCLM E q a v = (a v).re := rfl

/-- Exterior differentiation commutes with taking the real part; C1 supplies
only the first derivative used here. -/
theorem extDeriv_realForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℕ} {eta : E → E [⋀^Fin q]→L[ℝ] ℂ} {x : E}
    (h : DifferentiableAt ℝ eta x) :
    extDeriv (fun y => realFormCLM E q (eta y)) x =
      realFormCLM E (q+1) (extDeriv eta x) := by
  ext v
  change (ContinuousAlternatingMap.alternatizeUncurryFin
    (fderiv ℝ (fun y => realFormCLM E q (eta y)) x)) v =
      ((ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ eta x)) v).re
  have hd : fderiv ℝ (fun y => realFormCLM E q (eta y)) x =
      (realFormCLM E q).comp (fderiv ℝ eta x) := by
    simpa only [Function.comp_def] using ((realFormCLM E q).hasFDerivAt.comp x h.hasFDerivAt).fderiv
  rw [hd]
  simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousLinearMap.comp_apply, realFormCLM_apply]
  change _ = Complex.reCLM (∑ i : Fin (q+1), (-1 : ℤ)^i.val •
    fderiv ℝ eta x (v i) (i.removeNth v))
  simp only [map_sum, map_zsmul]
  rfl

/-- The actual real coordinate form, with the same ordered slots as eta. -/
def fluxPullback {k q : ℕ}
    (eta : ComplexEuclidean (k+1) → ComplexEuclidean (k+1) [⋀^Fin q]→L[ℝ] ℂ)
    (x : Fin ((2*k+1)+1) → ℝ) :
    (Fin ((2*k+1)+1) → ℝ) [⋀^Fin q]→L[ℝ] ℝ :=
  realFormCLM _ q ((eta (fluxCoordinates k x)).compContinuousLinearMap
    (fluxCoordinates k).toContinuousLinearMap)

lemma contDiffOn_fluxPullback {k q : ℕ} {s : ℕ∞ω}
    {eta : ComplexEuclidean (k+1) → ComplexEuclidean (k+1) [⋀^Fin q]→L[ℝ] ℂ}
    {U : Set (ComplexEuclidean (k+1))} (h : ContDiffOn ℝ s eta U) :
    ContDiffOn ℝ s (fluxPullback eta) ((fluxCoordinates k) ⁻¹' U) := by
  exact (realFormCLM _ q).contDiff.comp_contDiffOn
    ((ContinuousAlternatingMap.compContinuousLinearMapCLM
      (fluxCoordinates k).toContinuousLinearMap).contDiff.comp_contDiffOn
      (h.comp (s := (fluxCoordinates k) ⁻¹' U)
        (fluxCoordinates k).contDiff.contDiffOn (fun _ hx => hx)))

/-- Naturality for the actual fixed linear coordinates, requiring only a
first derivative of eta. The coordinate map itself is smooth. -/
theorem extDeriv_fluxPullback {k q : ℕ}
    {eta : ComplexEuclidean (k+1) → ComplexEuclidean (k+1) [⋀^Fin q]→L[ℝ] ℂ}
    {x : Fin ((2*k+1)+1) → ℝ} (h : DifferentiableAt ℝ eta (fluxCoordinates k x)) :
    extDeriv (fluxPullback eta) x = fluxPullback (extDeriv eta) x := by
  have hp : DifferentiableAt ℝ (fun y => (eta (fluxCoordinates k y)).compContinuousLinearMap
      (fluxCoordinates k).toContinuousLinearMap) x :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (fluxCoordinates k).toContinuousLinearMap (ι := Fin q) (F := ℂ)).differentiableAt.comp x
      (h.comp x (fluxCoordinates k).differentiableAt)
  change extDeriv (fun y => realFormCLM _ q
    ((eta (fluxCoordinates k y)).compContinuousLinearMap (fluxCoordinates k).toContinuousLinearMap)) x = _
  rw [extDeriv_realForm hp]
  have hn := extDeriv_pullback h ((fluxCoordinates k).contDiff.contDiffAt (n := 2)) (by simp)
  simpa only [ContinuousLinearEquiv.fderiv, fluxPullback] using congrArg (realFormCLM _ (q+1)) hn

end Mahler

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.HemisphereChart -/
section
namespace OAI

noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace MahlerStokes

lemma radiusSq_smul {n : ℕ} (r : ℝ) (x : Fin n → ℝ) :
    radiusSq (r • x) = r^2 * radiusSq x := by
  simp only [radiusSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma chord_pos {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ coordBall n 1) :
    0 < chord 1 y := Real.sqrt_pos.2 (sub_pos.mpr hy)

lemma chord_sq {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ coordBall n 1) :
    (chord 1 y)^2 = 1 - radiusSq y := by
  simp only [chord, one_pow]
  apply Real.sq_sqrt
  have h : radiusSq y < 1 := by simpa [coordBall] using hy
  linarith

/-- Upper hemisphere graph, in the precise coordinate order used by Stokes. -/
def hemisphereGraph {n : ℕ} (i : Fin (n+1)) (y : Fin n → ℝ) : Fin (n+1) → ℝ :=
  i.insertNth (chord 1 y) y

lemma radiusSq_hemisphereGraph {n : ℕ} (i : Fin (n+1)) {y : Fin n → ℝ}
    (hy : y ∈ coordBall n 1) : radiusSq (hemisphereGraph i y) = 1 := by
  rw [hemisphereGraph, radiusSq_insertNth, chord_sq hy]
  ring

/-- Radial coordinates on the open upper half-ball. The i-th domain
coordinate is radius; all remaining coordinates parametrize the hemisphere. -/
def hemisphereCone {n : ℕ} (i : Fin (n+1)) (x : Fin (n+1) → ℝ) : Fin (n+1) → ℝ :=
  x i • hemisphereGraph i (i.removeNth x)

def hemisphereConeDomain {n : ℕ} (i : Fin (n+1)) : Set (Fin (n+1) → ℝ) :=
  {x | x i ∈ Ioo (0 : ℝ) 1 ∧ i.removeNth x ∈ coordBall n 1}

lemma radiusSq_hemisphereCone {n : ℕ} (i : Fin (n+1)) {x : Fin (n+1) → ℝ}
    (hx : x ∈ hemisphereConeDomain i) : radiusSq (hemisphereCone i x) = (x i)^2 := by
  rw [hemisphereCone, radiusSq_smul, radiusSq_hemisphereGraph i hx.2, mul_one]

lemma hemisphereCone_injOn {n : ℕ} (i : Fin (n+1)) :
    InjOn (hemisphereCone i) (hemisphereConeDomain i) := by
  intro x hx y hy h
  have hr : x i = y i := (sq_eq_sq₀ hx.1.1.le hy.1.1.le).mp
    ((radiusSq_hemisphereCone i hx).symm.trans ((congrArg radiusSq h).trans
      (radiusSq_hemisphereCone i hy)))
  have hv : i.removeNth x = i.removeNth y := by
    funext j
    have hj := congrFun h (i.succAbove j)
    simp only [hemisphereCone, hemisphereGraph, Pi.smul_apply, smul_eq_mul,
      Fin.insertNth_apply_succAbove] at hj
    rw [hr] at hj
    exact mul_left_cancel₀ hy.1.1.ne' hj
  apply funext
  rw [i.forall_iff_succAbove]
  exact ⟨hr, fun k => congrFun hv k⟩

lemma hemisphereCone_image {n : ℕ} (i : Fin (n+1)) :
    hemisphereCone i '' hemisphereConeDomain i =
      coordBall (n+1) 1 ∩ {x | 0 < x i} := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    constructor
    · change radiusSq (hemisphereCone i x) < 1^2
      rw [radiusSq_hemisphereCone i hx]
      exact (sq_lt_sq₀ hx.1.1.le (by positivity)).2 hx.1.2
    · simpa [hemisphereCone, hemisphereGraph] using mul_pos hx.1.1 (chord_pos hx.2)
  · rintro ⟨hz, hi⟩
    change 0 < z i at hi
    have hzsum : radiusSq z = (z i)^2 + radiusSq (i.removeNth z) := by
      have he : i.insertNth (z i) (i.removeNth z) = z := by simp
      rw [← he, radiusSq_insertNth]
      simp
    have hrest : 0 ≤ radiusSq (i.removeNth z) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hrad : 0 < radiusSq z := by rw [hzsum]; positivity
    let t := Real.sqrt (radiusSq z)
    have ht : 0 < t := Real.sqrt_pos.2 hrad
    have htsq : t^2 = radiusSq z := Real.sq_sqrt hrad.le
    have ht1 : t < 1 := by
      apply (sq_lt_sq₀ ht.le (by positivity)).1
      simpa [htsq, coordBall] using hz
    let y := t⁻¹ • i.removeNth z
    have hysq : radiusSq y = t⁻¹^2 * radiusSq (i.removeNth z) := radiusSq_smul _ _
    have hy : y ∈ coordBall n 1 := by
      change radiusSq y < 1^2
      rw [hysq, inv_pow, inv_mul_eq_div, one_pow]
      apply (div_lt_one (sq_pos_of_pos ht)).2
      rw [htsq, hzsum]
      nlinarith
    have hc : chord 1 y = t⁻¹ * z i := by
      apply (sq_eq_sq₀ (chord_pos hy).le (le_of_lt (mul_pos (inv_pos.2 ht) hi))).1
      rw [chord_sq hy, hysq, mul_pow]
      field_simp
      nlinarith [htsq, hzsum]
    refine ⟨i.insertNth t y, ?_, ?_⟩
    · simpa [hemisphereConeDomain] using And.intro (And.intro ht ht1) hy
    · apply funext
      rw [i.forall_iff_succAbove]
      constructor
      · simp [hemisphereCone, hemisphereGraph, hc, ht.ne']
      · intro k
        simp [hemisphereCone, hemisphereGraph, y, ht.ne']
        rfl

/-- Real dot product as a continuous linear functional on coordinate space. -/
def coordinateDot {n : ℕ} (y : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ j, y j • ContinuousLinearMap.proj j

lemma coordinateDot_apply {n : ℕ} (y v : Fin n → ℝ) :
    coordinateDot y v = ∑ j, y j * v j := by
  simp [coordinateDot]

lemma hasFDerivAt_radiusSq {n : ℕ} (y : Fin n → ℝ) :
    HasFDerivAt radiusSq (2 • coordinateDot y) y := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
    ((ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt (x := y)).pow 2)
  convert! h using 1
  ext v
  simp [coordinateDot, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

def chordDerivative {n : ℕ} (y : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  -(chord 1 y)⁻¹ • coordinateDot y

lemma hasFDerivAt_chord {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ coordBall n 1) :
    HasFDerivAt (chord 1) (chordDerivative y) y := by
  have h := ((hasFDerivAt_radiusSq y).const_sub (1^2)).sqrt (sub_pos.mpr hy).ne'
  convert! h using 1
  ext v
  simp [chordDerivative, chord]
  ring

/-- Derivative of the hemisphere graph. -/
def hemisphereGraphDerivative {n : ℕ} (i : Fin (n+1)) (y : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin (n+1) → ℝ) :=
  ContinuousLinearMap.pi (i.insertNth (chordDerivative y) (fun j => ContinuousLinearMap.proj j))

lemma hasFDerivAt_hemisphereGraph {n : ℕ} (i : Fin (n+1)) {y : Fin n → ℝ}
    (hy : y ∈ coordBall n 1) :
    HasFDerivAt (hemisphereGraph i) (hemisphereGraphDerivative i y) y := by
  apply hasFDerivAt_pi.2
  rw [i.forall_iff_succAbove]
  constructor
  · simpa [hemisphereGraph, hemisphereGraphDerivative] using hasFDerivAt_chord hy
  · intro j
    simp only [hemisphereGraph, Fin.insertNth_apply_succAbove]
    exact hasFDerivAt_apply j y

def removeCoordinate {n : ℕ} (i : Fin (n+1)) :
    (Fin (n+1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (i.succAbove j))

def hemisphereConeDerivative {n : ℕ} (i : Fin (n+1)) (x : Fin (n+1) → ℝ) :
    (Fin (n+1) → ℝ) →L[ℝ] (Fin (n+1) → ℝ) :=
  x i • (hemisphereGraphDerivative i (i.removeNth x)).comp (removeCoordinate i) +
    (ContinuousLinearMap.proj i).smulRight (hemisphereGraph i (i.removeNth x))

lemma hasFDerivAt_hemisphereCone {n : ℕ} (i : Fin (n+1)) {x : Fin (n+1) → ℝ}
    (hx : x ∈ hemisphereConeDomain i) :
    HasFDerivAt (hemisphereCone i) (hemisphereConeDerivative i x) x := by
  exact (ContinuousLinearMap.proj i : (Fin (n+1) → ℝ) →L[ℝ] ℝ).hasFDerivAt.smul
    ((hasFDerivAt_hemisphereGraph i hx.2).comp x (removeCoordinate i).hasFDerivAt)

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.HemisphereJacobian -/
section
namespace OAI

noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace MahlerStokes

/-- Move the distinguished coordinate first without changing the relative
order of any other coordinates. The same reindexing is used on both matrix axes. -/
def splitCoordinate {n : ℕ} (i : Fin (n+1)) : Fin 1 ⊕ Fin n ≃ Fin (n+1) :=
  Equiv.ofBijective (Sum.elim (fun _ => i) i.succAbove) (by
    constructor
    · intro a b h
      rcases a with a | a <;> rcases b with b | b
      · congr 1; exact Subsingleton.elim _ _
      · exact (i.succAbove_ne b h.symm).elim
      · exact (i.succAbove_ne a h).elim
      · exact congrArg Sum.inr (i.succAbove_right_injective h)
    · rw [Function.Surjective, i.forall_iff_succAbove]
      exact ⟨⟨Sum.inl 0, rfl⟩, fun j => ⟨Sum.inr j, rfl⟩⟩)

def hemisphereFrameMatrix {n : ℕ} (y : Fin n → ℝ) :
    Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (fun _ _ => chord 1 y) (fun _ j => -(chord 1 y)⁻¹ * y j)
    (fun j _ => y j) 1

@[simp] lemma splitCoordinate_inl {n : ℕ} (i : Fin (n+1)) (index : Fin 1) :
    splitCoordinate i (Sum.inl index) = i := rfl

@[simp] lemma splitCoordinate_inr {n : ℕ} (i : Fin (n+1)) (index : Fin n) :
    splitCoordinate i (Sum.inr index) = i.succAbove index := rfl

lemma det_hemisphereFrameMatrix {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ coordBall n 1) :
    (hemisphereFrameMatrix y).det = (chord 1 y)⁻¹ := by
  change (Matrix.fromBlocks (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) => chord 1 y))
    (Matrix.of (fun _ j => -(chord 1 y)⁻¹ * y j))
    (Matrix.of (fun j _ => y j)) (1 : Matrix (Fin n) (Fin n) ℝ)).det = _
  rw [Matrix.det_fromBlocks_one₂₂, Matrix.det_fin_one]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply]
  have hs : (∑ j, (-(chord 1 y)⁻¹ * y j) * y j) =
      -(chord 1 y)⁻¹ * radiusSq y := by
    rw [radiusSq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs]
  have hc := chord_sq hy
  have hn := (chord_pos hy).ne'
  field_simp
  nlinarith

lemma hemisphereConeDerivative_matrix {n : ℕ} (i : Fin (n+1)) (x : Fin (n+1) → ℝ) :
    (LinearMap.toMatrix' (hemisphereConeDerivative i x).toLinearMap).submatrix
      (splitCoordinate i) (splitCoordinate i) =
    Matrix.updateCol (x i • hemisphereFrameMatrix (i.removeNth x)) (Sum.inl 0)
      (fun j => hemisphereFrameMatrix (i.removeNth x) j (Sum.inl 0)) := by
  ext a b
  rcases a with a | a <;> rcases b with b | b
  all_goals try (have hb : b = (0 : Fin 1) := Subsingleton.elim _ _; subst b)
  all_goals
    simp [LinearMap.toMatrix'_apply, hemisphereConeDerivative,
      hemisphereGraphDerivative, removeCoordinate, hemisphereGraph, chordDerivative,
      coordinateDot, hemisphereFrameMatrix, Matrix.updateCol, Matrix.fromBlocks,
      Fin.removeNth, Pi.single_apply, Function.update,
      Fin.ne_succAbove, eq_comm, mul_comm, Matrix.one_apply, mul_ite, mul_one, mul_zero]

/-- The actual ambient Jacobian of radial hemisphere coordinates. The
singularity is only at the equator, outside the open parameter domain. -/
theorem det_hemisphereConeDerivative {n : ℕ} (i : Fin (n+1))
    {x : Fin (n+1) → ℝ} (hx : x ∈ hemisphereConeDomain i) :
    (hemisphereConeDerivative i x).toLinearMap.det =
      (x i)^n * (chord 1 (i.removeNth x))⁻¹ := by
  rw [← LinearMap.det_toMatrix', ← Matrix.det_submatrix_equiv_self (splitCoordinate i),
    hemisphereConeDerivative_matrix, Matrix.det_updateCol_smul_left,
    Matrix.updateCol_eq_self, det_hemisphereFrameMatrix hx.2]
  simp

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.HemisphereMeasure -/
section
namespace OAI

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace MahlerStokes

/-- Nonnegative Fubini in the distinguished coordinate; no integrability
assumption is needed for the singular hemisphere area density. -/
theorem setLIntegral_slice {n : ℕ} (i : Fin (n+1)) {s : Set (Fin (n+1) → ℝ)}
    (hs : MeasurableSet s) (f : (Fin (n+1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in s, f x) = ∫⁻ y : Fin n → ℝ,
      ∫⁻ t in {t | i.insertNth t y ∈ s}, f (i.insertNth t y) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
  calc
    (∫⁻ x in s, f x) = ∫⁻ p : ℝ × (Fin n → ℝ), s.indicator f (i.insertNth p.1 p.2) := by
      rw [← lintegral_indicator hs]
      exact (hp.lintegral_comp_emb e.symm.measurableEmbedding (s.indicator f)).symm
    _ = ∫⁻ y : Fin n → ℝ, ∫⁻ t : ℝ, s.indicator f (i.insertNth t y) := by
      exact (lintegral_prod _ ((hf.indicator hs).comp e.symm.measurable).aemeasurable).trans
        (lintegral_lintegral_swap ((hf.indicator hs).comp e.symm.measurable).aemeasurable)
    _ = _ := by
      apply lintegral_congr
      intro y
      change _ = ∫⁻ t in (fun t : ℝ => i.insertNth t y) ⁻¹' s, f (i.insertNth t y)
      rw [← lintegral_indicator (hs.preimage (by fun_prop : Measurable (fun t : ℝ => i.insertNth t y)))]
      rfl

lemma measurableSet_hemisphereConeDomain {n : ℕ} (i : Fin (n+1)) :
    MeasurableSet (hemisphereConeDomain i) :=
  ((measurable_pi_apply i) measurableSet_Ioo).inter
    ((removeCoordinate i).measurable (measurableSet_coordBall n 1))

/-- The nonnegative change of variables for radial hemisphere coordinates,
with its computed Jacobian rather than an assumed surface integration law. -/
theorem lintegral_hemisphereCone {n : ℕ} (i : Fin (n+1))
    (g : (Fin (n+1) → ℝ) → ℝ≥0∞) :
    (∫⁻ z in coordBall (n+1) 1 ∩ {z | 0 < z i}, g z) =
      ∫⁻ x in hemisphereConeDomain i,
        ENNReal.ofReal ((x i)^n * (chord 1 (i.removeNth x))⁻¹) * g (hemisphereCone i x) := by
  rw [← hemisphereCone_image i]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (measurableSet_hemisphereConeDomain i)
    (fun x hx => (hasFDerivAt_hemisphereCone i hx).hasFDerivWithinAt)
    (hemisphereCone_injOn i)]
  apply setLIntegral_congr_fun (measurableSet_hemisphereConeDomain i)
  intro x hx
  change ENNReal.ofReal |(hemisphereConeDerivative i x).toLinearMap.det| * _ = _
  rw [det_hemisphereConeDerivative i hx, abs_of_pos
    (mul_pos (pow_pos hx.1.1 _) (inv_pos.2 (chord_pos hx.2)))]

lemma lintegral_pow_unitInterval (n : ℕ) :
    (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t^n)) =
      ENNReal.ofReal ((n+1 : ℝ)⁻¹) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [← ofReal_integral_eq_lintegral_ofReal ((continuous_pow n).intervalIntegrable (0 : ℝ) 1).1]
  · rw [← intervalIntegral.integral_of_le zero_le_one]
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact pow_nonneg ht.1.le n

def coneStrip {n : ℕ} (i : Fin (n+1)) (S : Set (Fin n → ℝ)) : Set (Fin (n+1) → ℝ) :=
  {x | x i ∈ Ioo (0 : ℝ) 1 ∧ i.removeNth x ∈ S}

lemma measurableSet_coneStrip {n : ℕ} (i : Fin (n+1)) {S : Set (Fin n → ℝ)}
    (hS : MeasurableSet S) : MeasurableSet (coneStrip i S) :=
  ((measurable_pi_apply i) measurableSet_Ioo).inter ((removeCoordinate i).measurable hS)

lemma coneStrip_subset {n : ℕ} (i : Fin (n+1)) {S : Set (Fin n → ℝ)}
    (hS : S ⊆ coordBall n 1) : coneStrip i S ⊆ hemisphereConeDomain i :=
  fun _ hx => ⟨hx.1, hS hx.2⟩

/-- Integrating the exact radial Jacobian leaves the hemisphere area density,
with the inverse dimension factor appearing in the cone definition of area. -/
theorem volume_hemisphereCone_strip {n : ℕ} (i : Fin (n+1))
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) (hSB : S ⊆ coordBall n 1) :
    volume (hemisphereCone i '' coneStrip i S) =
      ENNReal.ofReal ((n+1 : ℝ)⁻¹) * ∫⁻ y in S, ENNReal.ofReal (chord 1 y)⁻¹ := by
  have hs := measurableSet_coneStrip i hS
  have hsub := coneStrip_subset i hSB
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hs
    (fun x hx => (hasFDerivAt_hemisphereCone i (hsub hx)).hasFDerivWithinAt)
    ((hemisphereCone_injOn i).mono hsub)]
  have he : (∫⁻ x in coneStrip i S, ENNReal.ofReal |(hemisphereConeDerivative i x).det|) =
      ∫⁻ x in coneStrip i S,
        ENNReal.ofReal ((x i)^n) * ENNReal.ofReal (chord 1 (i.removeNth x))⁻¹ := by
    apply setLIntegral_congr_fun hs
    intro x hx
    change ENNReal.ofReal |(hemisphereConeDerivative i x).toLinearMap.det| = _
    rw [det_hemisphereConeDerivative i (hsub hx), abs_of_pos
      (mul_pos (pow_pos hx.1.1 _) (inv_pos.2 (chord_pos (hSB hx.2)))),
      ENNReal.ofReal_mul (pow_nonneg hx.1.1.le n)]
  rw [he, setLIntegral_slice i hs _ (by unfold chord radiusSq Fin.removeNth; fun_prop)]
  rw [← lintegral_indicator hS, ← lintegral_const_mul _ (by unfold chord radiusSq; fun_prop)]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ S
  · have ht : {t : ℝ | i.insertNth t y ∈ coneStrip i S} = Ioo 0 1 := by
      ext t; simp [coneStrip, hy]
    simp only [ht, Fin.insertNth_apply_same, Fin.removeNth_insertNth,
      indicator_of_mem hy]
    rw [lintegral_mul_const _ (by fun_prop), lintegral_pow_unitInterval]
  · have ht : {t : ℝ | i.insertNth t y ∈ coneStrip i S} = ∅ := by
      ext t; simp [coneStrip, hy]
    simp [ht, hy]

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.HemisphereArea -/
section
namespace OAI

noncomputable section
open Set MeasureTheory Metric WithLp
open scoped ENNReal Pointwise
namespace MahlerStokes

lemma continuous_hemisphereGraph {n : ℕ} (i : Fin (n+1)) : Continuous (hemisphereGraph i) := by
  unfold hemisphereGraph chord radiusSq
  fun_prop

/-- The upper hemisphere parametrization into the actual Euclidean unit sphere. -/
def hemisphereParam {n : ℕ} (i : Fin (n+1)) :
    coordBall n 1 → sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 := fun y =>
  ⟨toLp 2 (hemisphereGraph i y), by
    simp only [mem_sphere, dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← radiusSq_eq_euclidean_norm_sq, radiusSq_hemisphereGraph i y.property, one_pow]⟩

lemma continuous_hemisphereParam {n : ℕ} (i : Fin (n+1)) : Continuous (hemisphereParam i) := by
  apply continuous_induced_rng.2
  exact (PiLp.continuous_toLp 2 _).comp ((continuous_hemisphereGraph i).comp continuous_subtype_val)

lemma hemisphereParam_injective {n : ℕ} (i : Fin (n+1)) : Function.Injective (hemisphereParam i) := by
  intro y z h
  apply Subtype.ext
  funext j
  have he := congrArg (fun w : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 =>
    (w : EuclideanSpace ℝ (Fin (n+1))) (i.succAbove j)) h
  simpa [hemisphereParam, hemisphereGraph] using he

lemma hemisphereParam_range {n : ℕ} (i : Fin (n+1)) :
    range (hemisphereParam i) =
      {z : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 | 0 < (z : EuclideanSpace ℝ (Fin (n+1))) i} := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    simpa [hemisphereParam, hemisphereGraph] using chord_pos y.property
  · intro hz
    let x : Fin (n+1) → ℝ := ofLp (z : EuclideanSpace ℝ (Fin (n+1)))
    have hnorm : ‖(z : EuclideanSpace ℝ (Fin (n+1)))‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using z.property
    have hr : radiusSq x = 1 := by rw [radiusSq_eq_euclidean_norm_sq]; simp [x, hnorm]
    have hs : radiusSq x = (x i)^2 + radiusSq (i.removeNth x) := by
      have he : i.insertNth (x i) (i.removeNth x) = x := by simp
      rw [← he, radiusSq_insertNth]; simp
    have hi : 0 < x i := hz
    have hy : i.removeNth x ∈ coordBall n 1 := by
      change radiusSq (i.removeNth x) < 1^2
      nlinarith
    have hc : chord 1 (i.removeNth x) = x i := by
      apply (sq_eq_sq₀ (chord_pos hy).le hi.le).1
      rw [chord_sq hy]
      linarith
    refine ⟨⟨i.removeNth x, hy⟩, ?_⟩
    apply Subtype.ext
    change toLp 2 (hemisphereGraph i (i.removeNth x)) = toLp 2 x
    congr 1
    simp [hemisphereGraph, hc]

lemma hemisphereParam_measurableEmbedding {n : ℕ} (i : Fin (n+1)) :
    MeasurableEmbedding (hemisphereParam i) := by
  let := (measurableSet_coordBall n 1).standardBorel
  exact (continuous_hemisphereParam i).measurable.measurableEmbedding (hemisphereParam_injective i)

lemma hemisphereCone_image_toLp {n : ℕ} (i : Fin (n+1)) (S : Set (Fin n → ℝ)) :
    (toLp 2 : (Fin (n+1) → ℝ) → EuclideanSpace ℝ (Fin (n+1))) ''
      (hemisphereCone i '' coneStrip i S) =
    Ioo (0 : ℝ) 1 • ((fun y => (toLp 2 (hemisphereGraph i y) : EuclideanSpace ℝ (Fin (n+1)))) '' S) := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x i, hx.1, toLp 2 (hemisphereGraph i (i.removeNth x)),
      ⟨i.removeNth x, hx.2, rfl⟩, rfl⟩
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨hemisphereCone i (i.insertNth r y), ⟨i.insertNth r y, ?_, rfl⟩, ?_⟩
    · simpa [coneStrip] using And.intro hr hy
    · simp [hemisphereCone]

lemma volume_toLp_image {n : ℕ} (S : Set (Fin n → ℝ)) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (toLp 2 '' S) = volume S := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  have h := (PiLp.volume_preserving_toLp (Fin n)).measure_preimage_emb
    e.toHomeomorph.measurableEmbedding (e '' S)
  change volume (e ⁻¹' (e '' S)) = volume (e '' S) at h
  rw [e.injective.preimage_image] at h
  exact h.symm

/-- The hemisphere chart pushes forward exactly the reciprocal-chord area
measure. This is proved from the cone definition of volume.toSphere. -/
theorem toSphere_hemisphereParam_image {n : ℕ} (i : Fin (n+1))
    {S : Set (coordBall n 1)} (hS : MeasurableSet S) :
    (volume : Measure (EuclideanSpace ℝ (Fin (n+1)))).toSphere (hemisphereParam i '' S) =
      ∫⁻ y in (Subtype.val '' S), ENNReal.ofReal (chord 1 y)⁻¹ := by
  have hm := (hemisphereParam_measurableEmbedding i).measurableSet_image.mpr hS
  rw [Measure.toSphere_apply' _ hm]
  have he : Subtype.val '' (hemisphereParam i '' S) =
      (fun y => (toLp 2 (hemisphereGraph i y) : EuclideanSpace ℝ (Fin (n+1)))) '' (Subtype.val '' S) := by
    rw [← image_comp, image_image]
    rfl
  rw [he, ← hemisphereCone_image_toLp, volume_toLp_image,
    volume_hemisphereCone_strip i
      ((MeasurableEmbedding.subtype_coe (measurableSet_coordBall n 1)).measurableSet_image.mpr hS)
      (by rintro y ⟨z, hz, rfl⟩; exact z.property)]
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1 := by simp
  rw [hd, ← mul_assoc]
  have hc : (↑(n+1) : ℝ≥0∞) * ENNReal.ofReal ((n+1 : ℝ)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    push_cast
    rw [mul_inv_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0)]
    simp
  rw [hc, one_mul]

/-- Actual Euclidean hemisphere area in graph coordinates. -/
def hemisphereParameterArea (n : ℕ) : Measure (coordBall n 1) :=
  (volume.comap Subtype.val).withDensity
    (fun y => ENNReal.ofReal (chord 1 (y : Fin n → ℝ))⁻¹)

lemma measurableSet_hemisphereRange {n : ℕ} (i : Fin (n+1)) :
    MeasurableSet (range (hemisphereParam i)) :=
  (hemisphereParam_measurableEmbedding i).measurableSet_range

/-- Full measure equality, sufficient for Bochner as well as nonnegative
integration. No sphere integration identity is a premise. -/
theorem measurePreserving_hemisphereParam {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (hemisphereParam i) (hemisphereParameterArea n)
      ((volume : Measure (EuclideanSpace ℝ (Fin (n+1)))).toSphere.restrict
        (range (hemisphereParam i))) := by
  refine ⟨(continuous_hemisphereParam i).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (continuous_hemisphereParam i).measurable hs,
    hemisphereParameterArea, withDensity_apply _ ((continuous_hemisphereParam i).measurable hs),
    setLIntegral_subtype (measurableSet_coordBall n 1) _
      (fun y : Fin n → ℝ => ENNReal.ofReal (chord 1 y)⁻¹),
    Measure.restrict_apply hs]
  rw [← toSphere_hemisphereParam_image i ((continuous_hemisphereParam i).measurable hs),
    image_preimage_eq_inter_range]

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.HemisphereFlux -/
section
namespace OAI

noncomputable section
open Set MeasureTheory Metric WithLp
namespace MahlerStokes

/-- The positive normal coordinate cancels the reciprocal-chord surface
Jacobian, giving exactly the coordinate hemisphere integral used by Stokes. -/
theorem integral_upperHemisphere {n : ℕ} (i : Fin (n+1))
    (f : EuclideanSpace ℝ (Fin (n+1)) → ℝ) :
    (∫ z in range (hemisphereParam i),
      (z : EuclideanSpace ℝ (Fin (n+1))) i * f z
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n+1)))).toSphere) =
    ∫ y in coordBall n 1, f (toLp 2 (hemisphereGraph i y)) := by
  have hw : Measurable (fun y : coordBall n 1 => ENNReal.ofReal ((chord 1 (y : Fin n → ℝ))⁻¹)) := by
    apply Measurable.ennreal_ofReal
    apply Measurable.inv
    exact ((show Continuous (chord (n := n) 1) by unfold chord radiusSq; fun_prop).comp continuous_subtype_val).measurable
  rw [← (measurePreserving_hemisphereParam i).integral_comp
    (hemisphereParam_measurableEmbedding i)
    (fun z => (z : EuclideanSpace ℝ (Fin (n+1))) i * f z),
    hemisphereParameterArea, integral_withDensity_eq_integral_toReal_smul
      hw (by simp)]
  calc
    _ = ∫ y : coordBall n 1, f (toLp 2 (hemisphereGraph i y)) ∂volume.comap Subtype.val := by
      apply integral_congr_ae
      filter_upwards [] with y
      have hc := chord_pos y.property
      simp [hemisphereParam, hemisphereGraph, ENNReal.toReal_ofReal (inv_nonneg.2 hc.le),
        smul_eq_mul, hc.ne']
    _ = _ := integral_subtype_comap (measurableSet_coordBall n 1) (fun y => f (toLp 2 (hemisphereGraph i y)))

lemma coordBall_neg_preimage (n : ℕ) :
    (Neg.neg : (Fin n → ℝ) → (Fin n → ℝ)) ⁻¹' coordBall n 1 = coordBall n 1 := by
  ext y
  simp [coordBall, radiusSq]

lemma neg_hemisphereGraph {n : ℕ} (i : Fin (n+1)) (y : Fin n → ℝ) :
    -(hemisphereGraph i y) = i.insertNth (-chord 1 (-y)) (-y) := by
  apply funext
  rw [i.forall_iff_succAbove]
  constructor
  · simp [hemisphereGraph, chord, radiusSq]
  · intro j; simp [hemisphereGraph]

/-- Lower hemisphere, with the negative normal coordinate and the same
positive coordinate measure on the parameter ball. -/
theorem integral_lowerHemisphere {n : ℕ} (i : Fin (n+1))
    (f : EuclideanSpace ℝ (Fin (n+1)) → ℝ) :
    (∫ z in {z : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 |
        (z : EuclideanSpace ℝ (Fin (n+1))) i < 0},
      (z : EuclideanSpace ℝ (Fin (n+1))) i * f z
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n+1)))).toSphere) =
    -(∫ y in coordBall n 1, f (toLp 2 (i.insertNth (-chord 1 y) y))) := by
  let e := sphereIsometry (LinearIsometryEquiv.neg ℝ :
    EuclideanSpace ℝ (Fin (n+1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n+1)))
  have hp := measurePreserving_sphereIsometry
    (LinearIsometryEquiv.neg ℝ : EuclideanSpace ℝ (Fin (n+1)) ≃ₗᵢ[ℝ] _) volume volume
    (LinearIsometryEquiv.neg ℝ).measurePreserving
  have hpre : e ⁻¹' {z : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 |
      (z : EuclideanSpace ℝ (Fin (n+1))) i < 0} = range (hemisphereParam i) := by
    rw [hemisphereParam_range]
    ext z
    simp [e, sphereIsometry]
  have hi := hp.setIntegral_preimage_emb e.measurableEmbedding
    (fun z : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 =>
      (z : EuclideanSpace ℝ (Fin (n+1))) i * f z)
    {z | (z : EuclideanSpace ℝ (Fin (n+1))) i < 0}
  rw [hpre] at hi
  rw [← hi]
  have he : (fun z : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 =>
      (e z : EuclideanSpace ℝ (Fin (n+1))) i * f (e z)) =
    (fun z : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 => -((z : EuclideanSpace ℝ (Fin (n+1))) i * f (-(z : EuclideanSpace ℝ (Fin (n+1)))))) := by
    funext z
    simp [e, sphereIsometry]
  rw [he, integral_neg, integral_upperHemisphere i (fun z => f (-z))]
  congr 1
  have hnegPi : MeasurePreserving (Neg.neg : (Fin n → ℝ) → (Fin n → ℝ)) :=
    volume_preserving_pi (fun _ : Fin n =>
      (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).measurePreserving)
  have hb := hnegPi.setIntegral_preimage_emb
    (MeasurableEquiv.neg (Fin n → ℝ)).measurableEmbedding
    (fun y => f (toLp 2 (i.insertNth (-chord 1 y) y))) (coordBall n 1)
  rw [coordBall_neg_preimage] at hb
  convert! hb using 1
  apply setIntegral_congr_fun (measurableSet_coordBall n 1)
  intro y _
  dsimp only
  rw [← neg_hemisphereGraph]
  rfl

lemma integral_sphere_coordinate_of_integrable {n : ℕ} (i : Fin (n+1))
    (f : EuclideanSpace ℝ (Fin (n+1)) → ℝ)
    (hf : Integrable (fun z : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 =>
      (z : EuclideanSpace ℝ (Fin (n+1))) i * f z)
      (volume : Measure (EuclideanSpace ℝ (Fin (n+1)))).toSphere)
    (hp : IntegrableOn (fun y => f (toLp 2 (hemisphereGraph i y))) (coordBall n 1))
    (hm : IntegrableOn (fun y => f (toLp 2 (i.insertNth (-chord 1 y) y))) (coordBall n 1)) :
    (∫ z : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1,
      (z : EuclideanSpace ℝ (Fin (n+1))) i * f z
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n+1)))).toSphere) =
    ∫ y in coordBall n 1,
      f (toLp 2 (i.insertNth (chord 1 y) y)) - f (toLp 2 (i.insertNth (-chord 1 y) y)) := by
  have hneg : MeasurableSet {z : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 |
      (z : EuclideanSpace ℝ (Fin (n+1))) i < 0} := by
    exact isOpen_lt (by fun_prop) continuous_const |>.measurableSet
  have he : (∫ z in (range (hemisphereParam i))ᶜ,
      (z : EuclideanSpace ℝ (Fin (n+1))) i * f z
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n+1)))).toSphere) =
      ∫ z in {z : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 | (z : EuclideanSpace ℝ (Fin (n+1))) i < 0},
      (z : EuclideanSpace ℝ (Fin (n+1))) i * f z
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n+1)))).toSphere := by
    rw [← integral_indicator (measurableSet_hemisphereRange i).compl, ← integral_indicator hneg]
    apply integral_congr_ae
    filter_upwards [] with z
    by_cases hz : (z : EuclideanSpace ℝ (Fin (n+1))) i < 0
    · have hn : ¬0 < (z : EuclideanSpace ℝ (Fin (n+1))) i := by linarith
      simp [hemisphereParam_range, hz, hn]
    · by_cases hp : 0 < (z : EuclideanSpace ℝ (Fin (n+1))) i
      · simp [hemisphereParam_range, hp, hz]
      · have hzero : (z : EuclideanSpace ℝ (Fin (n+1))) i = 0 := by linarith
        simp [hzero]
  rw [← integral_add_compl (measurableSet_hemisphereRange i) hf, he,
    integral_upperHemisphere, integral_lowerHemisphere, ← sub_eq_add_neg, ← integral_sub hp hm]
  rfl

lemma mem_unitSphere_of_radiusSq {n : ℕ} {x : Fin n → ℝ} (hx : radiusSq x = 1) :
    (toLp 2 x : EuclideanSpace ℝ (Fin n)) ∈ sphere 0 1 := by
  simp only [mem_sphere, dist_zero_right]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← radiusSq_eq_euclidean_norm_sq, hx, one_pow]

/-- Continuity only on the sphere supplies every integrability premise.
The integrand may be singular at the origin. -/
theorem integral_sphere_coordinate {n : ℕ} (i : Fin (n+1))
    (f : EuclideanSpace ℝ (Fin (n+1)) → ℝ)
    (hf : ContinuousOn f (sphere 0 1)) :
    (∫ z : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1,
      (z : EuclideanSpace ℝ (Fin (n+1))) i * f z
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n+1)))).toSphere) =
    ∫ y in coordBall n 1,
      f (toLp 2 (i.insertNth (chord 1 y) y)) - f (toLp 2 (i.insertNth (-chord 1 y) y)) := by
  apply integral_sphere_coordinate_of_integrable i f
  · let : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have hc : Continuous (fun z : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 =>
        (z : EuclideanSpace ℝ (Fin (n+1))) i * f z) :=
      (by fun_prop : Continuous (fun z : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 =>
        (z : EuclideanSpace ℝ (Fin (n+1))) i)).mul (hf.comp_continuous continuous_subtype_val (fun z => z.property))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · refine IntegrableOn.mono_set (s := coordBall n 1) (t := coordClosedBall n 1) ?_
      (fun y hy => (show radiusSq y < 1^2 from hy).le)
    apply ContinuousOn.integrableOn_compact (isCompact_coordClosedBall n 1)
    apply hf.comp ((PiLp.continuous_toLp 2 _).comp (continuous_hemisphereGraph i)).continuousOn
    intro y hy
    apply mem_unitSphere_of_radiusSq
    simpa [hemisphereGraph] using (radiusSq_boundary i 1 hy).1
  · refine IntegrableOn.mono_set (s := coordBall n 1) (t := coordClosedBall n 1) ?_
      (fun y hy => (show radiusSq y < 1^2 from hy).le)
    apply ContinuousOn.integrableOn_compact (isCompact_coordClosedBall n 1)
    apply hf.comp (show Continuous (fun y : Fin n → ℝ =>
      (toLp 2 (i.insertNth (-chord 1 y) y) : EuclideanSpace ℝ (Fin (n+1)))) by
        unfold chord radiusSq; fun_prop).continuousOn
    intro y hy
    apply mem_unitSphere_of_radiusSq
    simpa using (radiusSq_boundary i 1 hy).2

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.DCForms -/
section
namespace OAI

noncomputable section
open Set Filter
open scoped Topology
namespace MahlerStokes
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- Multiplication by i, viewed as a real continuous linear map. -/
def complexStructure : E →L[ℝ] E :=
  (Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ

/-- The operator d^c as a real alternating one-form. -/
def dcForm (g : E → ℝ) (x : E) : E [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
    ((- (1 / 4 : ℝ)) • (fderiv ℝ g x).comp complexStructure)

lemma dcForm_apply (g : E → ℝ) (x : E) (v : Fin 1 → E) :
    dcForm g x v = -(fderiv ℝ g x (Complex.I • v 0)) / 4 := by
  simp [dcForm, complexStructure]
  ring

theorem dcForm_complex_coe {g : E → ℝ} {x : E} (hg : DifferentiableAt ℝ g x) (v : Fin 1 → E) :
    (dcForm g x v : ℂ) =
      -(fderiv ℝ (fun y => (g y : ℂ)) x (Complex.I • v 0)) / 4 := by
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x hg.hasFDerivAt
  simp only [Function.comp_def, Complex.ofRealCLM_apply] at hc
  rw [dcForm_apply, hc.fderiv]
  simp

/-- The identity d^c log g = g^{-1} d^c g, with the real logarithm. -/
theorem dcForm_log {g : E → ℝ} {x : E} (hg : DifferentiableAt ℝ g x) (hp : 0 < g x) :
    dcForm (fun y => Real.log (g y)) x = (g x)⁻¹ • dcForm g x := by
  have hl := (Real.hasDerivAt_log hp.ne').comp_hasFDerivAt x hg.hasFDerivAt
  simp only [Function.comp_def] at hl
  ext v
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, dcForm_apply]
  rw [hl.fderiv]
  simp
  ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The usual pullback, defined using the actual derivative of the parametrization. -/
def pullbackForm {k : ℕ} (φ : V → E) (ω : E → E [⋀^Fin k]→L[ℝ] ℝ)
    (y : V) : V [⋀^Fin k]→L[ℝ] ℝ :=
  (ω (φ y)).compContinuousLinearMap (fderiv ℝ φ y)

/-- On a level parametrization, the actual pulled-back one-form scales by R^{-1}. -/
theorem pullback_dc_log_level {φ : V → E} {g : E → ℝ} {R : ℝ} {y : V}
    (hR : 0 < R) (hg : DifferentiableAt ℝ g (φ y)) (hlevel : g (φ y) = R) :
    pullbackForm φ (dcForm (fun x => Real.log (g x))) y =
      R⁻¹ • pullbackForm φ (dcForm g) y := by
  unfold pullbackForm
  rw [dcForm_log hg (hlevel ▸ hR), hlevel]
  ext v
  simp

/-- Taking the actual exterior derivative on a level chart preserves the
same factor. This uses a proved local equality, not a Stokes assumption. -/
theorem extDeriv_pullback_dc_log_level {φ : V → E} {g : E → ℝ} {R : ℝ} {s : Set V} {y : V}
    (hs : IsOpen s) (hy : y ∈ s) (hR : 0 < R)
    (hg : ∀ z ∈ s, DifferentiableAt ℝ g (φ z)) (hlevel : ∀ z ∈ s, g (φ z) = R) :
    extDeriv (pullbackForm φ (dcForm (fun x => Real.log (g x)))) y =
      R⁻¹ • extDeriv (pullbackForm φ (dcForm g)) y := by
  have he : pullbackForm φ (dcForm (fun x => Real.log (g x))) =ᶠ[𝓝 y]
      (fun z => R⁻¹ • pullbackForm φ (dcForm g) z) := by
    filter_upwards [hs.mem_nhds hy] with z hz
    exact pullback_dc_log_level hR (hg z hz) (hlevel z hz)
  rw [he.extDeriv_eq]
  exact extDeriv_smul R⁻¹ (pullbackForm φ (dcForm g))

/-- Boundary restriction of dd^c log g: the pullback of the
exterior derivative is R^{-1} times that of dd^c g. -/
theorem pullback_ddc_log_level {φ : V → E} {g : E → ℝ} {R : ℝ} {s : Set V} {y : V}
    (hs : IsOpen s) (hy : y ∈ s) (hR : 0 < R)
    (hg : ∀ z ∈ s, DifferentiableAt ℝ g (φ z)) (hlevel : ∀ z ∈ s, g (φ z) = R)
    (hφ : ContDiffAt ℝ 2 φ y)
    (hdc : DifferentiableAt ℝ (dcForm g) (φ y))
    (hlog : DifferentiableAt ℝ (dcForm (fun x => Real.log (g x))) (φ y)) :
    pullbackForm φ (extDeriv (dcForm (fun x => Real.log (g x)))) y =
      R⁻¹ • pullbackForm φ (extDeriv (dcForm g)) y := by
  have he := extDeriv_pullback_dc_log_level hs hy hR hg hlevel
  unfold pullbackForm at he ⊢
  rw [extDeriv_pullback hlog hφ (by simp), extDeriv_pullback hdc hφ (by simp)] at he
  exact he

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.PullbackRegularity -/
section
namespace OAI

noncomputable section
open Set Filter
open scoped Topology
namespace MahlerStokes

 theorem contDiffAt_of_toMultilinear {d n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → (Fin d → ℝ) [⋀^Fin n]→L[ℝ] ℝ} {x : X}
    (hf : ContDiffAt ℝ 1 (fun y => (f y).toContinuousMultilinearMap) x) :
    ContDiffAt ℝ 1 f x := by
  let J : ((Fin d → ℝ) [⋀^Fin n]→L[ℝ] ℝ) →L[ℝ] ((Fin d → ℝ) [×n]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  have hJ : LinearMap.ker J.toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  obtain ⟨Q, hQ⟩ := J.toLinearMap.exists_leftInverse_of_injective hJ
  let : FiniteDimensional ℝ ((Fin d → ℝ) [×n]→L[ℝ] ℝ) :=
    FiniteDimensional.of_injective (ContinuousMultilinearMap.toMultilinearMapLinear)
      ContinuousMultilinearMap.toMultilinearMap_injective
  let Qc := Q.toContinuousLinearMap
  have he : (fun y => Qc ((f y).toContinuousMultilinearMap)) = f := by
    funext y
    exact congrArg (fun L => L (f y)) hQ
  rw [← he]
  exact Qc.contDiff.contDiffAt.comp x hf

/-- The pullback operation is C1 jointly in the form and the linear map.
It is polynomial in the linear map, so C1 regularity needs no extra premise. -/
theorem contDiffAt_compAlternating {d n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → (Fin d → ℝ) [⋀^Fin n]→L[ℝ] ℝ}
    {L : X → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {x : X}
    (hf : ContDiffAt ℝ 1 f x) (hL : ContDiffAt ℝ 1 L x) :
    ContDiffAt ℝ 1 (fun y => (f y).compContinuousLinearMap (L y)) x := by
  apply contDiffAt_of_toMultilinear
  let C := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin n => Fin d → ℝ) (fun _ : Fin n => Fin d → ℝ) ℝ
  have hC : ContDiffAt ℝ 1 (fun y => C (fun _ => L y)) x := by
    exact (ContinuousMultilinearMap.contDiffAt
      (F := ((Fin d → ℝ) [×n]→L[ℝ] ℝ) →L[ℝ] ((Fin d → ℝ) [×n]→L[ℝ] ℝ)) C).comp x
        (contDiffAt_pi.mpr (fun _ : Fin n => hL))
  let J : ((Fin d → ℝ) [⋀^Fin n]→L[ℝ] ℝ) →L[ℝ] ((Fin d → ℝ) [×n]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  have hF : ContDiffAt ℝ 1 (fun y => (f y).toContinuousMultilinearMap) x :=
    J.contDiff.contDiffAt.comp x hf
  exact hC.clm_apply hF

/-- A C2 parametrization and C1 ambient form give a C1 actual pullback. -/
theorem contDiffAt_pullbackForm {d n : ℕ}
    {φ : (Fin d → ℝ) → (Fin d → ℝ)}
    {ω : (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin n]→L[ℝ] ℝ} {x : Fin d → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hω : ContDiffAt ℝ 1 ω (φ x)) :
    ContDiffAt ℝ 1 (pullbackForm φ ω) x := by
  exact contDiffAt_compAlternating (hω.comp x (hφ.of_le (by simp)))
    (hφ.fderiv_right (by norm_num))

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ChartStokes -/
section
namespace OAI

noncomputable section
open Set MeasureTheory
namespace MahlerStokes

/-- Actual coefficient of an n-form in the oriented omitted-coordinate basis. -/
def orientedCoefficient {n : ℕ}
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (i : Fin (n+1)) (x : Fin (n+1) → ℝ) : ℝ :=
  (-1 : ℝ)^i.val * ω x (i.removeNth (coordinateBasis (n+1)))

lemma contDiff_orientedCoefficient {n : ℕ}
    {ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ}
    (hω : ContDiff ℝ 1 ω) (i : Fin (n+1)) : ContDiff ℝ 1 (orientedCoefficient ω i) := by
  have h := (((-1 : ℝ)^i.val • ContinuousAlternatingMap.apply ℝ _ ℝ
    (i.removeNth (coordinateBasis (n+1)))).contDiff.comp hω)
  change ContDiff ℝ 1 (fun x => (-1 : ℝ)^i.val * ω x (i.removeNth (coordinateBasis (n+1))))
  simpa only [Function.comp_def, smul_apply, smul_eq_mul, ContinuousAlternatingMap.apply_apply] using h

lemma extDeriv_eq_divergence {n : ℕ}
    {ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ}
    {x : Fin (n+1) → ℝ} (hω : DifferentiableAt ℝ ω x) :
    extDeriv ω x (coordinateBasis (n+1)) =
      ∑ i : Fin (n+1), fderiv ℝ (orientedCoefficient ω i) x (Pi.single i 1) := by
  rw [extDeriv_apply hω]
  apply Finset.sum_congr rfl
  intro i _
  have hd := (hω.continuousAlternatingMap_apply_const
    (i.removeNth (coordinateBasis (n+1)))).hasFDerivAt.const_mul ((-1 : ℝ)^i.val)
  change HasFDerivAt (orientedCoefficient ω i) _ x at hd
  rw [hd.fderiv]
  simp [coordinateBasis, zsmul_eq_mul]

/-- Coordinate Stokes on a box, for actual C1 differential forms. -/
theorem integral_extDeriv_box {n : ℕ} (a b : Fin (n+1) → ℝ) (hab : a ≤ b)
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hω : ContDiff ℝ 1 ω) :
    (∫ x in Icc a b, extDeriv ω x (coordinateBasis (n+1))) =
      ∑ i : Fin (n+1), (-1 : ℝ)^i.val *
        ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            ω (i.insertNth (b i) y) (i.removeNth (coordinateBasis (n+1)))) -
          ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            ω (i.insertNth (a i) y) (i.removeNth (coordinateBasis (n+1)))) := by
  have hc (i : Fin (n+1)) := contDiff_orientedCoefficient hω i
  have hd : Continuous (fun x => ∑ i : Fin (n+1),
      fderiv ℝ (orientedCoefficient ω i) x (Pi.single i 1)) := by
    apply continuous_finsetSum
    intro i _
    exact ((hc i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have he := integral_divergence_of_hasFDerivAt_off_countable' a b hab
    (orientedCoefficient ω) (fun i x => fderiv ℝ (orientedCoefficient ω i) x)
    ∅ countable_empty (fun i => (hc i).continuous.continuousOn)
    (fun x _ i => ((hc i).differentiable one_ne_zero x).hasFDerivAt)
    hd.continuousOn.integrableOn_Icc
  have hex (x : Fin (n+1) → ℝ) := extDeriv_eq_divergence (hω.differentiable one_ne_zero x)
  simp_rw [hex]
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  simp only [orientedCoefficient, integral_const_mul, mul_sub]

/-- Local boundary-chart Stokes after a cutoff kills all artificial faces.
Only the selected physical boundary face contributes. -/
theorem integral_extDeriv_box_one_face {n : ℕ} (a b : Fin (n+1) → ℝ) (hab : a ≤ b)
    (k : Fin (n+1))
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hω : ContDiff ℝ 1 ω)
    (hback : ∀ i : Fin (n+1), ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      ω (i.insertNth (a i) y) (i.removeNth (coordinateBasis (n+1))) = 0)
    (hfront : ∀ i : Fin (n+1), i ≠ k → ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      ω (i.insertNth (b i) y) (i.removeNth (coordinateBasis (n+1))) = 0) :
    (∫ x in Icc a b, extDeriv ω x (coordinateBasis (n+1))) =
      (-1 : ℝ)^k.val * ∫ y in Icc (a ∘ k.succAbove) (b ∘ k.succAbove),
        ω (k.insertNth (b k) y) (k.removeNth (coordinateBasis (n+1))) := by
  have hb (i : Fin (n+1)) :
      (∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        ω (i.insertNth (a i) y) (i.removeNth (coordinateBasis (n+1)))) = 0 := by
    calc
      _ = ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), (0 : ℝ) :=
        setIntegral_congr_fun measurableSet_Icc (hback i)
      _ = 0 := by simp
  rw [integral_extDeriv_box a b hab ω hω]
  simp_rw [hb, sub_zero]
  apply Finset.sum_eq_single k
  · intro i _ hik
    have hi : (∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        ω (i.insertNth (b i) y) (i.removeNth (coordinateBasis (n+1)))) = 0 := by
      calc
        _ = ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), (0 : ℝ) :=
          setIntegral_congr_fun measurableSet_Icc (hfront i hik)
        _ = 0 := by simp
    rw [hi, mul_zero]
  · simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Stokes on a parametrized box. Every integrand is the actual pullback
along φ, including its derivative and orientation. This is the local chart
identity needed before assembling a compact regular sublevel. -/
theorem integral_pullback_extDeriv_box {n : ℕ} (a b : Fin (n+1) → ℝ) (hab : a ≤ b)
    (φ : (Fin (n+1) → ℝ) → E) (ω : E → E [⋀^Fin n]→L[ℝ] ℝ)
    (hφ : ContDiff ℝ 2 φ) (hω : Differentiable ℝ ω)
    (hpb : ContDiff ℝ 1 (pullbackForm φ ω)) :
    (∫ x in Icc a b,
      extDeriv ω (φ x) (fun i => fderiv ℝ φ x (coordinateBasis (n+1) i))) =
      ∑ i : Fin (n+1), (-1 : ℝ)^i.val *
        ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          pullbackForm φ ω (i.insertNth (b i) y) (i.removeNth (coordinateBasis (n+1)))) -
        ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          pullbackForm φ ω (i.insertNth (a i) y) (i.removeNth (coordinateBasis (n+1)))) := by
  have he (x : Fin (n+1) → ℝ) :
      extDeriv (pullbackForm φ ω) x =
        (extDeriv ω (φ x)).compContinuousLinearMap (fderiv ℝ φ x) :=
    extDeriv_pullback (hω (φ x)) (hφ.contDiffAt) (by simp)
  have h := integral_extDeriv_box a b hab (pullbackForm φ ω) hpb
  simpa only [he, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def] using h

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.OrientedChartIntegral -/
section
namespace OAI

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MahlerStokes

/-- Orientation of a real Jacobian. Its value at zero is immaterial for
change of variables; genuine local diffeomorphisms have nonzero Jacobian. -/
def jacobianOrientation (a : ℝ) : ℝ := if 0 ≤ a then 1 else -1

lemma jacobianOrientation_mul (a : ℝ) : jacobianOrientation a * a = |a| := by
  unfold jacobianOrientation
  split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (lt_of_not_ge h)]

/-- A top alternating form transforms by the determinant in the ordered
standard coordinate basis. -/
theorem topForm_apply_linear {d : ℕ}
    (A : (Fin d → ℝ) [⋀^Fin d]→L[ℝ] ℝ) (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :
    A (fun i => L (coordinateBasis d i)) = L.det * A (coordinateBasis d) := by
  let b := Pi.basisFun ℝ (Fin d)
  have he := congrArg (fun f : (Fin d → ℝ) [⋀^Fin d]→ₗ[ℝ] ℝ =>
    f (fun i => L (b i))) (A.toAlternatingMap.eq_smul_basis_det b)
  have hd : b.det (fun i => L (b i)) = L.det := by
    change b.det (L.toLinearMap ∘ b) = L.det
    rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  simp only [AlternatingMap.smul_apply, smul_eq_mul] at he
  rw [hd] at he
  have hb : (b : Fin d → (Fin d → ℝ)) = coordinateBasis d := by
    ext i j
    simp [b, coordinateBasis]
  rw [← hb]
  exact he.trans (mul_comm _ _)

/-- Actual Lebesgue change of variables for an oriented top form. The
orientation factor converts the signed determinant to the positive Jacobian. -/
theorem integral_image_topForm {d : ℕ} {s : Set (Fin d → ℝ)}
    (φ : (Fin d → ℝ) → (Fin d → ℝ))
    (A : (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin d]→L[ℝ] ℝ)
    (hs : MeasurableSet s) (hφ : ∀ x ∈ s, DifferentiableAt ℝ φ x) (hinj : InjOn φ s) :
    (∫ x in φ '' s, A x (coordinateBasis d)) =
      ∫ y in s, jacobianOrientation (fderiv ℝ φ y).det *
        A (φ y) (fun i => fderiv ℝ φ y (coordinateBasis d i)) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun x hx => (hφ x hx).hasFDerivAt.hasFDerivWithinAt) hinj]
  apply integral_congr_ae
  filter_upwards with y
  rw [topForm_apply_linear, ← mul_assoc, jacobianOrientation_mul]
  rfl

/-- The actual exterior derivative on a C2 coordinate chart, with the
Jacobian orientation made explicit in the volume integral. -/
theorem integral_image_extDeriv {n : ℕ} {s : Set (Fin (n+1) → ℝ)}
    (φ : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ))
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hs : MeasurableSet s) (hφ : ∀ x ∈ s, ContDiffAt ℝ 2 φ x)
    (hinj : InjOn φ s) (hω : ∀ x ∈ s, DifferentiableAt ℝ ω (φ x)) :
    (∫ x in φ '' s, extDeriv ω x (coordinateBasis (n+1))) =
      ∫ y in s, jacobianOrientation (fderiv ℝ φ y).det *
        extDeriv (pullbackForm φ ω) y (coordinateBasis (n+1)) := by
  rw [integral_image_topForm φ (extDeriv ω) hs
    (fun x hx => (hφ x hx).differentiableAt (by simp)) hinj]
  apply setIntegral_congr_fun hs
  intro y hy
  dsimp only
  unfold pullbackForm
  rw [extDeriv_pullback (hω y hy) (hφ y hy) (by simp)]
  rfl

/-- At a nonzero Jacobian, orientation is locally constant. -/
theorem jacobianOrientation_eventuallyEq {E : Type*} [TopologicalSpace E]
    {f : E → ℝ} {x : E} (hf : ContinuousAt f x) (hx : f x ≠ 0) :
    (fun y => jacobianOrientation (f y)) =ᶠ[𝓝 x] (fun _ => jacobianOrientation (f x)) := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hn : ∀ᶠ y in 𝓝 x, f y < 0 := hf.preimage_mem_nhds (isOpen_Iio.mem_nhds hneg)
    filter_upwards [hn] with y hy
    simp [jacobianOrientation, not_le.mpr hy, not_le.mpr hneg]
  · have hn : ∀ᶠ y in 𝓝 x, 0 < f y :=
      hf.preimage_mem_nhds (isOpen_Ioi.mem_nhds (show f x ∈ Ioi (0 : ℝ) from hpos))
    filter_upwards [hn] with y hy
    simp [jacobianOrientation, hy.le, hpos.le]

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.RegularLevelCharts -/
section
namespace OAI

noncomputable section
open Set Filter
open scoped Topology
namespace MahlerStokes

/-- Replace the k-th coordinate by the potential itself. -/
def levelCoordinates {d : ℕ} (g : (Fin d → ℝ) → ℝ) (k : Fin d)
    (x : Fin d → ℝ) : Fin d → ℝ := Function.update x k (g x)

def levelDerivative {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ) (k : Fin d) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i => if i = k then L else ContinuousLinearMap.proj i

lemma levelDerivative_apply {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ) (k : Fin d)
    (x : Fin d → ℝ) (i : Fin d) :
    levelDerivative L k x i = if i = k then L x else x i := by
  by_cases hi : i = k <;> simp [levelDerivative, hi]

lemma exists_nonzero_coordinate {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ k : Fin d, L (Pi.single k 1) ≠ 0 := by
  classical
  by_contra! h
  apply hL
  ext x
  have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  rw [hx, map_sum]
  simp [h]

lemma levelDerivative_injective {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ) (k : Fin d)
    (hk : L (Pi.single k 1) ≠ 0) : Function.Injective (levelDerivative L k) := by
  classical
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have hxk : L x = 0 := by
    have := congrFun hx k
    simpa [levelDerivative_apply] using this
  have hxi (i : Fin d) (hi : i ≠ k) : x i = 0 := by
    have := congrFun hx i
    simpa [levelDerivative_apply, hi] using this
  have he : x = x k • Pi.single k (1 : ℝ) := by
    ext i
    by_cases hi : i = k
    · subst i; simp
    · simp [hi, hxi i hi]
  have hkx : x k = 0 := by
    rw [he, map_smul, smul_eq_mul] at hxk
    exact (mul_eq_zero.mp hxk).resolve_right hk
  rw [he, hkx, zero_smul]

def levelDerivativeEquiv {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ) (k : Fin d)
    (hk : L (Pi.single k 1) ≠ 0) : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearEquiv.ofBijective (levelDerivative L k)
    (LinearMap.ker_eq_bot.mpr (levelDerivative_injective L k hk))
    (LinearMap.range_eq_top.mpr
      (LinearMap.injective_iff_surjective.mp (levelDerivative_injective L k hk)))

lemma hasFDerivAt_levelCoordinates {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ} {L : (Fin d → ℝ) →L[ℝ] ℝ} (hg : HasFDerivAt g L x) (k : Fin d) :
    HasFDerivAt (levelCoordinates g k) (levelDerivative L k) x := by
  classical
  apply hasFDerivAt_pi.mpr
  intro i
  by_cases hi : i = k
  · subst i; simpa [levelCoordinates, levelDerivative] using hg
  · simpa [levelCoordinates, levelDerivative, hi] using (hasFDerivAt_apply i x)

lemma contDiffAt_levelCoordinates {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ} {r : WithTop ℕ∞} (hg : ContDiffAt ℝ r g x) (k : Fin d) :
    ContDiffAt ℝ r (levelCoordinates g k) x := by
  classical
  apply contDiffAt_pi.mpr
  intro i
  by_cases hi : i = k
  · subst i; simpa [levelCoordinates] using hg
  · simpa [levelCoordinates, hi] using (contDiffAt_apply ℝ (fun _ : Fin d => ℝ) i (f := x))

/-- A genuine C2 chart flattening a regular level. No boundary decomposition is assumed. -/
theorem exists_regular_level_chart {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ} (hg : ContDiffAt ℝ 2 g x) (hreg : fderiv ℝ g x ≠ 0) :
    ∃ (k : Fin d) (e : OpenPartialHomeomorph (Fin d → ℝ) (Fin d → ℝ)),
      x ∈ e.source ∧ (∀ z, e z = levelCoordinates g k z) ∧
      ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target := by
  obtain ⟨k, hk⟩ := exists_nonzero_coordinate (fderiv ℝ g x) hreg
  let L := levelDerivativeEquiv (fderiv ℝ g x) k hk
  have hd : HasFDerivAt (levelCoordinates g k) (L : _ →L[ℝ] _) x :=
    hasFDerivAt_levelCoordinates (hg.differentiableAt (by simp)).hasFDerivAt k
  have hc := contDiffAt_levelCoordinates hg k
  let e := hc.toOpenPartialHomeomorph (levelCoordinates g k) hd (by simp)
  have hx : x ∈ e.source := hc.mem_toOpenPartialHomeomorph_source hd (by simp)
  have he : (e : (Fin d → ℝ) → (Fin d → ℝ)) = levelCoordinates g k :=
    hc.toOpenPartialHomeomorph_coe hd (by simp)
  have hi : ContDiffAt ℝ 2 e.symm (e x) := by
    apply e.contDiffAt_symm (f₀' := L) (e.map_source hx)
    · rw [e.left_inv hx, he]
      exact hd
    · rw [e.left_inv hx, he]
      exact hc
  refine ⟨k, e.restrContDiff ℝ 2 (by simp), ?_, ?_, ?_, ?_⟩
  · exact ⟨hx, hc, hi⟩
  · intro z; rfl
  · exact e.contDiffOn_restrContDiff_source ℝ (by simp)
  · exact e.contDiffOn_restrContDiff_target ℝ (by simp)

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.RegularSublevel -/
section
namespace OAI

noncomputable section
open Set Filter
open scoped Topology
namespace MahlerStokes

def regularSublevel {d : ℕ} (U : Set (Fin d → ℝ)) (g : (Fin d → ℝ) → ℝ) (R : ℝ) :=
  U ∩ {x | g x < R}

lemma isOpen_regularSublevel {d : ℕ} {U : Set (Fin d → ℝ)} {g : (Fin d → ℝ) → ℝ}
    {R : ℝ} (hU : IsOpen U) (hg : ContinuousOn g U) : IsOpen (regularSublevel U g R) := by
  exact hg.isOpen_inter_preimage hU isOpen_Iio

/-- Regularity forces a point on the level to be approached from below:
otherwise it would be a local minimum with zero derivative. -/
theorem level_mem_closure_sublevel {d : ℕ} {U : Set (Fin d → ℝ)}
    {g : (Fin d → ℝ) → ℝ} {R : ℝ} {x : Fin d → ℝ}
    (hU : IsOpen U) (hx : x ∈ U) (heq : g x = R) (hreg : fderiv ℝ g x ≠ 0) :
    x ∈ closure (regularSublevel U g R) := by
  by_contra hc
  have hm : IsLocalMin g x := by
    filter_upwards [hU.mem_nhds hx, isClosed_closure.isOpen_compl.mem_nhds hc] with y hy hyn
    rw [heq]
    by_contra! hn
    exact hyn (subset_closure ⟨hy, hn⟩)
  exact hreg hm.fderiv_eq_zero

/-- The boundary of the actual relatively defined sublevel is exactly the
regular level, provided its closure stays inside U. -/
theorem frontier_regularSublevel {d : ℕ} {U : Set (Fin d → ℝ)}
    {g : (Fin d → ℝ) → ℝ} {R : ℝ} (hU : IsOpen U) (hg : ContinuousOn g U)
    (hcl : closure (regularSublevel U g R) ⊆ U)
    (hreg : ∀ x ∈ U, g x = R → fderiv ℝ g x ≠ 0) :
    frontier (regularSublevel U g R) = U ∩ {x | g x = R} := by
  have ho := isOpen_regularSublevel (R := R) hU hg
  rw [ho.frontier_eq]
  ext x
  constructor
  · rintro ⟨hx, hnot⟩
    have hxU := hcl hx
    refine ⟨hxU, le_antisymm ?_ ?_⟩
    · by_contra! hlt
      have hn : ∀ᶠ y in 𝓝 x, R < g y :=
        (hg.continuousAt (hU.mem_nhds hxU)).preimage_mem_nhds (isOpen_Ioi.mem_nhds hlt)
      obtain ⟨y, hy, hys⟩ := mem_closure_iff_nhds.mp hx {y | R < g y} hn
      exact (not_lt_of_ge (le_of_lt (show R < g y from hy))) (show g y < R from hys.2)
    · exact le_of_not_gt (fun h => hnot ⟨hxU, h⟩)
  · rintro ⟨hxU, heq⟩
    exact ⟨level_mem_closure_sublevel hU hxU heq (hreg x hxU heq),
      fun h => (ne_of_lt h.2) heq⟩

 theorem isCompact_regularLevel {d : ℕ} {U : Set (Fin d → ℝ)}
    {g : (Fin d → ℝ) → ℝ} {R : ℝ} (hU : IsOpen U) (hg : ContinuousOn g U)
    (hc : IsCompact (closure (regularSublevel U g R)))
    (hcl : closure (regularSublevel U g R) ⊆ U)
    (hreg : ∀ x ∈ U, g x = R → fderiv ℝ g x ≠ 0) :
    IsCompact (U ∩ {x | g x = R}) := by
  rw [← frontier_regularSublevel hU hg hcl hreg]
  exact hc.of_isClosed_subset isClosed_frontier frontier_subset_closure

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.RegularBoundaryAtlas -/
section
namespace OAI

noncomputable section
open Set Filter
open scoped Topology
namespace MahlerStokes

/-- A bounded open portion of a genuine regular-level chart, inside U. -/
structure RegularBoundaryPatch (d : ℕ) (U : Set (Fin d → ℝ))
    (g : (Fin d → ℝ) → ℝ) where
  coordinate : Fin d
  chart : OpenPartialHomeomorph (Fin d → ℝ) (Fin d → ℝ)
  domain : Set (Fin d → ℝ)
  open_domain : IsOpen domain
  bounded_domain : Bornology.IsBounded domain
  domain_source : domain ⊆ chart.source
  domain_U : domain ⊆ U
  chart_eq : ∀ z, chart z = levelCoordinates g coordinate z
  smooth_chart : ContDiffOn ℝ 2 chart chart.source
  smooth_inverse : ContDiffOn ℝ 2 chart.symm chart.target

 theorem exists_regularBoundaryPatch {d : ℕ} {U : Set (Fin d → ℝ)}
    {g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (hU : IsOpen U) (hx : x ∈ U)
    (hg : ContDiffAt ℝ 2 g x) (hreg : fderiv ℝ g x ≠ 0) :
    ∃ p : RegularBoundaryPatch d U g, x ∈ p.domain := by
  obtain ⟨k, e, he, heq, hs, hi⟩ := exists_regular_level_chart hg hreg
  refine ⟨⟨k, e, e.source ∩ U ∩ Metric.ball x 1,
    (e.open_source.inter hU).inter Metric.isOpen_ball,
    (Metric.isBounded_ball).subset inter_subset_right,
    fun z hz => hz.1.1, fun z hz => hz.1.2, heq, hs, hi⟩, ?_⟩
  exact ⟨⟨he, hx⟩, Metric.mem_ball_self (by norm_num)⟩

/-- A finite cover extracted from actual derivative-based charts. -/
structure RegularBoundaryAtlas (d : ℕ) (U : Set (Fin d → ℝ))
    (g : (Fin d → ℝ) → ℝ) (K : Set (Fin d → ℝ)) where
  Index : Type
  finite : Fintype Index
  patch : Index → RegularBoundaryPatch d U g
  covers : K ⊆ ⋃ i, (patch i).domain

attribute [instance] RegularBoundaryAtlas.finite

 theorem exists_regularBoundaryAtlas {d : ℕ} {U K : Set (Fin d → ℝ)}
    {g : (Fin d → ℝ) → ℝ} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hg : ∀ x ∈ K, ContDiffAt ℝ 2 g x)
    (hreg : ∀ x ∈ K, fderiv ℝ g x ≠ 0) :
    Nonempty (RegularBoundaryAtlas d U g K) := by
  classical
  have hp (x : K) := exists_regularBoundaryPatch hU (hKU x.property)
    (hg x x.property) (hreg x x.property)
  choose p hp using hp
  have hcover : K ⊆ ⋃ x : K, (p x).domain := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hp ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => (p x).domain)
    (fun x => (p x).open_domain) hcover
  refine ⟨⟨t, inferInstance, fun i => p i.val, ?_⟩⟩
  intro x hx
  obtain ⟨i, hit, hi⟩ := mem_iUnion₂.mp (ht hx)
  exact mem_iUnion.mpr ⟨⟨i, hit⟩, hi⟩

/-- The chart identifies the actual sublevel with the lower coordinate half-space. -/
theorem RegularBoundaryPatch.sublevel_iff {d : ℕ} {U : Set (Fin d → ℝ)}
    {g : (Fin d → ℝ) → ℝ} (p : RegularBoundaryPatch d U g) {R : ℝ}
    {x : Fin d → ℝ} (hx : x ∈ p.domain) :
    x ∈ regularSublevel U g R ↔ p.chart x p.coordinate < R := by
  rw [p.chart_eq]
  simp [levelCoordinates, regularSublevel, p.domain_U hx]

 theorem exists_sublevelBoundaryAtlas {d : ℕ} {U : Set (Fin d → ℝ)}
    {g : (Fin d → ℝ) → ℝ} {R : ℝ} (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U)
    (hc : IsCompact (closure (regularSublevel U g R)))
    (hcl : closure (regularSublevel U g R) ⊆ U)
    (hreg : ∀ x ∈ U, g x = R → fderiv ℝ g x ≠ 0) :
    Nonempty (RegularBoundaryAtlas d U g (frontier (regularSublevel U g R))) := by
  rw [frontier_regularSublevel hU hg.continuousOn hcl hreg]
  exact exists_regularBoundaryAtlas hU
    (isCompact_regularLevel hU hg.continuousOn hc hcl hreg) inter_subset_left
    (fun x hx => hg.contDiffAt (hU.mem_nhds hx.1)) (fun x hx => hreg x hx.1 hx.2)

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.RegularPartition -/
section
namespace OAI

noncomputable section
open Set Filter
open scoped Topology Manifold
namespace MahlerStokes

/-- An actual smooth partition with compact supports in a given finite bounded
open cover, equal to one on a neighborhood of the compact set. -/
theorem exists_compact_smooth_partition {d : ℕ} {ι : Type} [Fintype ι]
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (V : ι → Set (Fin d → ℝ))
    (hVo : ∀ i, IsOpen (V i)) (hVb : ∀ i, Bornology.IsBounded (V i))
    (hcover : K ⊆ ⋃ i, V i) :
    ∃ (W : Set (Fin d → ℝ))
      (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ) (closure W)),
      IsOpen W ∧ K ⊆ W ∧ IsCompact (closure W) ∧
      ρ.IsSubordinate V ∧ (∀ i, HasCompactSupport (ρ i)) ∧
      (∀ x ∈ W, ∑ i, ρ i x = 1) := by
  obtain ⟨W, hWo, hKW, hWV, hWc⟩ :=
    exists_open_between_and_isCompact_closure hK (isOpen_iUnion hVo) hcover
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, Fin d → ℝ) isClosed_closure V hVo hWV
  refine ⟨W, ρ, hWo, hKW, hWc, hρ, ?_, ?_⟩
  · intro i
    exact Metric.isCompact_of_isClosed_isBounded isClosed_closure ((hVb i).subset (hρ i))
  · intro x hx
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (subset_closure hx)

/-- The boundary atlas has an actual finite smooth subordinate partition,
with compact supports and sum one on a boundary neighborhood. -/
theorem RegularBoundaryAtlas.exists_partition {d : ℕ} {U K : Set (Fin d → ℝ)}
    {g : (Fin d → ℝ) → ℝ} (a : RegularBoundaryAtlas d U g K) (hK : IsCompact K) :
    ∃ (W : Set (Fin d → ℝ))
      (ρ : SmoothPartitionOfUnity a.Index 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ) (closure W)),
      IsOpen W ∧ K ⊆ W ∧ IsCompact (closure W) ∧
      (∀ i, tsupport (ρ i) ⊆ (a.patch i).domain) ∧
      (∀ i, HasCompactSupport (ρ i)) ∧ (∀ x ∈ W, ∑ i, ρ i x = 1) :=
  exists_compact_smooth_partition hK (fun i => (a.patch i).domain)
    (fun i => (a.patch i).open_domain) (fun i => (a.patch i).bounded_domain) a.covers

/-- Adjoin the actual sublevel as the interior patch. This finite cover covers
the whole closure, so derivative cancellation can be used throughout D_R. -/
def sublevelPatchDomain {d : ℕ} {U : Set (Fin d → ℝ)} {g : (Fin d → ℝ) → ℝ}
    {R : ℝ} (a : RegularBoundaryAtlas d U g (frontier (regularSublevel U g R))) :
    Option a.Index → Set (Fin d → ℝ)
  | none => regularSublevel U g R
  | some i => (a.patch i).domain

 theorem sublevelPatchDomain_covers {d : ℕ} {U : Set (Fin d → ℝ)}
    {g : (Fin d → ℝ) → ℝ} {R : ℝ} (hU : IsOpen U) (hg : ContinuousOn g U)
    (a : RegularBoundaryAtlas d U g (frontier (regularSublevel U g R))) :
    closure (regularSublevel U g R) ⊆ ⋃ i, sublevelPatchDomain a i := by
  intro x hx
  by_cases hi : x ∈ regularSublevel U g R
  · exact mem_iUnion.mpr ⟨none, hi⟩
  · have hf : x ∈ frontier (regularSublevel U g R) := by
      rw [(isOpen_regularSublevel hU hg).frontier_eq]
      exact ⟨hx, hi⟩
    obtain ⟨i, hix⟩ := mem_iUnion.mp (a.covers hf)
    exact mem_iUnion.mpr ⟨some i, hix⟩

 theorem exists_sublevel_partition {d : ℕ} {U : Set (Fin d → ℝ)}
    {g : (Fin d → ℝ) → ℝ} {R : ℝ} (hU : IsOpen U) (hg : ContinuousOn g U)
    (hc : IsCompact (closure (regularSublevel U g R)))
    (a : RegularBoundaryAtlas d U g (frontier (regularSublevel U g R))) :
    ∃ (W : Set (Fin d → ℝ))
      (ρ : SmoothPartitionOfUnity (Option a.Index) 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ) (closure W)),
      IsOpen W ∧ closure (regularSublevel U g R) ⊆ W ∧ IsCompact (closure W) ∧
      ρ.IsSubordinate (sublevelPatchDomain a) ∧ (∀ i, HasCompactSupport (ρ i)) ∧
      (∀ x ∈ W, ∑ i, ρ i x = 1) := by
  apply exists_compact_smooth_partition hc (sublevelPatchDomain a)
  · intro i
    cases i with
    | none => exact isOpen_regularSublevel hU hg
    | some i => exact (a.patch i).open_domain
  · intro i
    cases i with
    | none => exact hc.isBounded.subset subset_closure
    | some i => exact (a.patch i).bounded_domain
  · exact sublevelPatchDomain_covers hU hg a

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.FormLocalization -/
section
namespace OAI

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold
namespace MahlerStokes

 theorem extDeriv_finsetSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {ι : Type*} (t : Finset ι)
    (ω : ι → E → E [⋀^Fin n]→L[ℝ] ℝ) (x : E)
    (hω : ∀ i ∈ t, DifferentiableAt ℝ (ω i) x) :
    extDeriv (fun z => ∑ i ∈ t, ω i z) x = ∑ i ∈ t, extDeriv (ω i) x := by
  simp only [extDeriv, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
    fderiv_fun_sum hω, map_sum]

/-- The cutoff derivatives cancel because the actual localized forms sum to
ω on a neighborhood; no boundary or Stokes equation is assumed. -/
theorem extDeriv_partition_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {ι : Type*} [Fintype ι] {W : Set E} {x : E}
    (ρ : ι → E → ℝ) (ω : E → E [⋀^Fin n]→L[ℝ] ℝ)
    (hW : IsOpen W) (hx : x ∈ W) (hsum : ∀ z ∈ W, ∑ i, ρ i z = 1)
    (hω : ∀ i, DifferentiableAt ℝ (fun z => ρ i z • ω z) x) :
    extDeriv ω x = ∑ i, extDeriv (fun z => ρ i z • ω z) x := by
  have he : ω =ᶠ[𝓝 x] (fun z => ∑ i, ρ i z • ω z) := by
    filter_upwards [hW.mem_nhds hx] with z hz
    rw [← Finset.sum_smul, hsum z hz, one_smul]
  rw [he.extDeriv_eq]
  exact extDeriv_finsetSum Finset.univ _ x (fun i _ => hω i)

 theorem contDiff_localized_form {d n : ℕ} {ι : Type*} {K : Set (Fin d → ℝ)}
    (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ) K)
    (ω : (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin n]→L[ℝ] ℝ) (i : ι)
    (hω : ∀ x ∈ tsupport (ρ i), ContDiffAt ℝ 1 ω x) :
    ContDiff ℝ 1 (fun x => ρ i x • ω x) := by
  exact (ρ.contMDiff_smul (fun x hx => (hω x hx).contMDiffAt)).contDiff

 theorem hasCompactSupport_localized_form {d n : ℕ} {ι : Type*}
    (ρ : ι → (Fin d → ℝ) → ℝ)
    (ω : (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin n]→L[ℝ] ℝ) (i : ι)
    (hρ : HasCompactSupport (ρ i)) : HasCompactSupport (fun x => ρ i x • ω x) := by
  exact hρ.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left _ _)

/-- Every localized C1 compactly supported form has an integrable actual
exterior-derivative coefficient on the whole coordinate space. -/
theorem integrable_extDeriv_coefficient {n : ℕ}
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hω : ContDiff ℝ 1 ω) (hc : HasCompactSupport ω) :
    Integrable (fun x => extDeriv ω x (coordinateBasis (n+1))) := by
  have hi (i : Fin (n+1)) : Integrable
      (fun x => fderiv ℝ (orientedCoefficient ω i) x (Pi.single i 1)) := by
    have hs : HasCompactSupport (orientedCoefficient ω i) :=
      hc.comp_left (g := fun A : (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ => (-1 : ℝ)^i.val *
        A (i.removeNth (coordinateBasis (n+1)))) (by simp)
    exact (((contDiff_orientedCoefficient hω i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport (hs.fderiv_apply ℝ (Pi.single i 1))
  have he (x) := extDeriv_eq_divergence (hω.differentiable one_ne_zero x)
  simp_rw [he]
  exact integrable_finsetSum _ (fun i _ => hi i)

/-- Actual volume integral localization for a finite smooth partition, on
any measurable set contained in its sum-one neighborhood. -/
theorem integral_extDeriv_partition {n : ℕ} {ι : Type*} [Fintype ι]
    {K W s : Set (Fin (n+1) → ℝ)}
    (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, Fin (n+1) → ℝ) (Fin (n+1) → ℝ) K)
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hW : IsOpen W) (hsW : s ⊆ W) (hs : MeasurableSet s)
    (hsum : ∀ x ∈ W, ∑ i, ρ i x = 1)
    (hρ : ∀ i, HasCompactSupport (ρ i))
    (hω : ∀ i, ∀ x ∈ tsupport (ρ i), ContDiffAt ℝ 1 ω x) :
    (∫ x in s, extDeriv ω x (coordinateBasis (n+1))) =
      ∑ i, ∫ x in s, extDeriv (fun z => ρ i z • ω z) x (coordinateBasis (n+1)) := by
  have hd (i) := contDiff_localized_form ρ ω i (hω i)
  have hi (i) := integrable_extDeriv_coefficient _ (hd i)
    (hasCompactSupport_localized_form (fun i x => ρ i x) ω i (hρ i))
  calc
    _ = ∫ x in s, ∑ i, extDeriv (fun z => ρ i z • ω z) x (coordinateBasis (n+1)) := by
      apply setIntegral_congr_fun hs
      intro x hx
      dsimp only
      rw [extDeriv_partition_sum (fun i x => ρ i x) ω hW (hsW hx) hsum
        (fun i => (hd i).differentiable one_ne_zero x)]
      simp
    _ = _ := integral_finsetSum _ (fun i _ => (hi i).integrableOn)

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.HalfspaceStokes -/
section
namespace OAI

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MahlerStokes

def lowerHalfspace {d : ℕ} (k : Fin d) (R : ℝ) : Set (Fin d → ℝ) := {x | x k < R}

lemma measurableSet_lowerHalfspace {d : ℕ} (k : Fin d) (R : ℝ) :
    MeasurableSet (lowerHalfspace k R) :=
  (isOpen_lt (continuous_apply k) continuous_const).measurableSet

lemma slice_eq_update {n : ℕ} (i : Fin (n+1)) (y : Fin n → ℝ) :
    (fun t : ℝ => (i.insertNth t y : Fin (n+1) → ℝ)) =
      Function.update (i.insertNth (0 : ℝ) y : Fin (n+1) → ℝ) i := by
  funext t
  exact (Fin.update_insertNth (α := fun _ : Fin (n+1) => ℝ) i 0 t y).symm

lemma contDiff_slice {n : ℕ} (i : Fin (n+1)) (y : Fin n → ℝ) :
    ContDiff ℝ 1 (fun t : ℝ => (i.insertNth t y : Fin (n+1) → ℝ)) := by
  rw [slice_eq_update]
  exact contDiff_update 1 _ _

lemma hasCompactSupport_slice {n : ℕ} (i : Fin (n+1)) (y : Fin n → ℝ)
    {f : (Fin (n+1) → ℝ) → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun t => f (i.insertNth t y)) := by
  change HasCompactSupport (f ∘ (fun t => i.insertNth t y))
  rw [slice_eq_update]
  exact hf.comp_isClosedEmbedding (isClosedEmbedding_update _ _)

lemma integral_partial_slice_Iio {n : ℕ} (i : Fin (n+1)) (y : Fin n → ℝ) (R : ℝ)
    {f : (Fin (n+1) → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (∫ t in Iio R, fderiv ℝ f (i.insertNth t y) (Pi.single i 1)) = f (i.insertNth R y) := by
  have hd (t : ℝ) := ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_insertNth i y t)).deriv
  have hs := hf.comp (contDiff_slice i y)
  have hsc := hasCompactSupport_slice i y hc
  have h := HasCompactSupport.integral_Iic_deriv_eq hs hsc R
  rw [integral_Iic_eq_integral_Iio] at h
  change ∀ t, deriv (fun s => f (i.insertNth s y)) t = _ at hd
  change (∫ t in Iio R, deriv (fun s => f (i.insertNth s y)) t) = _ at h
  simpa only [hd, Function.comp_def] using h

lemma integral_partial_slice_zero {n : ℕ} (i : Fin (n+1)) (y : Fin n → ℝ)
    {f : (Fin (n+1) → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (∫ t, fderiv ℝ f (i.insertNth t y) (Pi.single i 1)) = 0 := by
  have hs : ContDiff ℝ 1 (fun t => f (i.insertNth t y)) := hf.comp (contDiff_slice i y)
  have hsc := hasCompactSupport_slice i y hc
  have hd (t : ℝ) := (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_insertNth i y t)
  have he (t : ℝ) := (hd t).deriv
  apply integral_eq_zero_of_hasDerivAt_of_integrable hd
  · have hi : Integrable (deriv (fun t => f (i.insertNth t y))) :=
      hs.continuous_deriv le_rfl |>.integrable_of_hasCompactSupport hsc.deriv
    change ∀ t, deriv (fun s => f (i.insertNth s y)) t = _ at he
    change Integrable (fun t => deriv (fun s => f (i.insertNth s y)) t) at hi
    simpa only [he] using hi
  · exact hs.continuous.integrable_of_hasCompactSupport hsc

/-- Coordinate divergence through a flat boundary. Transverse derivatives
integrate to zero; the k derivative gives the upper face with positive sign. -/
theorem integral_partial_lowerHalfspace {n : ℕ} (i k : Fin (n+1)) (R : ℝ)
    {f : (Fin (n+1) → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (∫ x in lowerHalfspace k R, fderiv ℝ f x (Pi.single i 1)) =
      if i = k then ∫ y : Fin n → ℝ, f (k.insertNth R y) else 0 := by
  have hi : Integrable (fun x => fderiv ℝ f x (Pi.single i 1)) :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (Pi.single i 1))
  rw [setIntegral_slice i (measurableSet_lowerHalfspace k R) _ hi.integrableOn]
  by_cases hik : i = k
  · subst i
    simp only [↓reduceIte]
    have hslice (y : Fin n → ℝ) :
        {t : ℝ | k.insertNth t y ∈ lowerHalfspace k R} = Iio R := by
      ext t
      simp [lowerHalfspace]
    simp_rw [hslice, integral_partial_slice_Iio k _ R hf hc]
  · rw [ite_eq_right hik]
    apply integral_eq_zero_of_ae
    filter_upwards with y
    have he (t : ℝ) : (i.insertNth t y : Fin (n+1) → ℝ) k = (i.insertNth (0 : ℝ) y : Fin (n+1) → ℝ) k := by
      rw [← Fin.update_insertNth (α := fun _ : Fin (n+1) => ℝ) i 0 t y]
      simp [Ne.symm hik]
    by_cases hy : (i.insertNth (0 : ℝ) y : Fin (n+1) → ℝ) k < R
    · have hslice : {t : ℝ | i.insertNth t y ∈ lowerHalfspace k R} = univ := by
        ext t
        simp [lowerHalfspace, he, hy]
      rw [hslice, setIntegral_univ]
      exact integral_partial_slice_zero i y hf hc
    · have hslice : {t : ℝ | i.insertNth t y ∈ lowerHalfspace k R} = ∅ := by
        ext t
        simp [lowerHalfspace, he, hy]
      simp [hslice]

/-- Stokes on a coordinate half-space for an actual compactly supported C1
form. The boundary uses the outward orientation, including (-1)^k. -/
theorem integral_extDeriv_lowerHalfspace {n : ℕ} (k : Fin (n+1)) (R : ℝ)
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hω : ContDiff ℝ 1 ω) (hc : HasCompactSupport ω) :
    (∫ x in lowerHalfspace k R, extDeriv ω x (coordinateBasis (n+1))) =
      (-1 : ℝ)^k.val * ∫ y : Fin n → ℝ,
        ω (k.insertNth R y) (k.removeNth (coordinateBasis (n+1))) := by
  have hs (i : Fin (n+1)) : HasCompactSupport (orientedCoefficient ω i) :=
    hc.comp_left (g := fun A : (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ =>
      (-1 : ℝ)^i.val * A (i.removeNth (coordinateBasis (n+1)))) (by simp)
  have hi (i : Fin (n+1)) : Integrable
      (fun x => fderiv ℝ (orientedCoefficient ω i) x (Pi.single i 1)) :=
    (((contDiff_orientedCoefficient hω i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hs i).fderiv_apply ℝ (Pi.single i 1))
  simp_rw [extDeriv_eq_divergence (hω.differentiable one_ne_zero _)]
  rw [integral_finsetSum _ (fun i _ => (hi i).integrableOn)]
  simp_rw [integral_partial_lowerHalfspace _ k R (contDiff_orientedCoefficient hω _) (hs _)]
  simp [orientedCoefficient, integral_const_mul]

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.InteriorStokes -/
section
namespace OAI

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold
namespace MahlerStokes

 theorem extDeriv_zero_off_tsupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (ω : E → E [⋀^Fin n]→L[ℝ] ℝ) {x : E} (hx : x ∉ tsupport ω) :
    extDeriv ω x = 0 := by
  rw [extDeriv, fderiv_of_notMem_tsupport ℝ hx]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ)

 theorem integral_partial_univ {n : ℕ} (i : Fin (n+1))
    {f : (Fin (n+1) → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (∫ x, fderiv ℝ f x (Pi.single i 1)) = 0 := by
  have hi : Integrable (fun x => fderiv ℝ f x (Pi.single i 1)) :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (Pi.single i 1))
  rw [← setIntegral_univ, setIntegral_slice i MeasurableSet.univ _ hi.integrableOn]
  simp only [mem_univ, ofPred_true, setIntegral_univ]
  simp_rw [integral_partial_slice_zero i _ hf hc]
  simp

/-- Stokes for a compactly supported form in the whole ambient space. -/
theorem integral_extDeriv_univ {n : ℕ}
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hω : ContDiff ℝ 1 ω) (hc : HasCompactSupport ω) :
    (∫ x, extDeriv ω x (coordinateBasis (n+1))) = 0 := by
  have hs (i : Fin (n+1)) : HasCompactSupport (orientedCoefficient ω i) :=
    hc.comp_left (g := fun A : (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ =>
      (-1 : ℝ)^i.val * A (i.removeNth (coordinateBasis (n+1)))) (by simp)
  have hi (i : Fin (n+1)) : Integrable
      (fun x => fderiv ℝ (orientedCoefficient ω i) x (Pi.single i 1)) :=
    (((contDiff_orientedCoefficient hω i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hs i).fderiv_apply ℝ (Pi.single i 1))
  simp_rw [extDeriv_eq_divergence (hω.differentiable one_ne_zero _)]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [integral_partial_univ _ (contDiff_orientedCoefficient hω _) (hs _)]
  simp

/-- The actual interior patch contributes zero, since the support of the
localized form stays strictly inside the domain. -/
theorem integral_extDeriv_interior_support {n : ℕ} {s : Set (Fin (n+1) → ℝ)}
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hω : ContDiff ℝ 1 ω) (hc : HasCompactSupport ω) (hs : tsupport ω ⊆ s) :
    (∫ x in s, extDeriv ω x (coordinateBasis (n+1))) = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_extDeriv_univ ω hω hc
  · intro x hx
    rw [extDeriv_zero_off_tsupport ω (fun h => hx (hs h))]
    simp

/-- Remove the interior term from the volume partition. All remaining
terms are supported in boundary charts, before oriented chart transport. -/
theorem integral_extDeriv_boundary_patches {n : ℕ} {ι : Type*} [Fintype ι]
    {K W s : Set (Fin (n+1) → ℝ)}
    (ρ : SmoothPartitionOfUnity (Option ι) 𝓘(ℝ, Fin (n+1) → ℝ) (Fin (n+1) → ℝ) K)
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hW : IsOpen W) (hsW : s ⊆ W) (hs : MeasurableSet s)
    (hsum : ∀ x ∈ W, ∑ i, ρ i x = 1)
    (hρ : ∀ i, HasCompactSupport (ρ i))
    (hω : ∀ i, ∀ x ∈ tsupport (ρ i), ContDiffAt ℝ 1 ω x)
    (hinterior : tsupport (ρ none) ⊆ s) :
    (∫ x in s, extDeriv ω x (coordinateBasis (n+1))) =
      ∑ i : ι, ∫ x in s,
        extDeriv (fun z => ρ (some i) z • ω z) x (coordinateBasis (n+1)) := by
  rw [integral_extDeriv_partition ρ ω hW hsW hs hsum hρ hω, Fintype.sum_option]
  have hz := integral_extDeriv_interior_support (fun z => ρ none z • ω z)
    (contDiff_localized_form ρ ω none (hω none))
    (hasCompactSupport_localized_form (fun i x => ρ i x) ω none (hρ none))
    ((tsupport_smul_subset_left _ _).trans hinterior)
  rw [hz, zero_add]

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ChartExtension -/
section
namespace OAI

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MahlerStokes

/-- The oriented pullback, extended by zero outside the actual chart target. -/
def extendedChartForm {d n : ℕ}
    (e : OpenPartialHomeomorph (Fin d → ℝ) (Fin d → ℝ))
    (ω : (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin n]→L[ℝ] ℝ) :
    (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin n]→L[ℝ] ℝ :=
  e.target.indicator (fun y => jacobianOrientation (fderiv ℝ e.symm y).det •
    pullbackForm e.symm ω y)

 theorem chart_inverse_det_ne_zero {d : ℕ}
    (e : OpenPartialHomeomorph (Fin d → ℝ) (Fin d → ℝ))
    (he : ∀ x ∈ e.source, DifferentiableAt ℝ e x)
    (hi : ∀ y ∈ e.target, DifferentiableAt ℝ e.symm y) {y : Fin d → ℝ} (hy : y ∈ e.target) :
    (fderiv ℝ e.symm y).det ≠ 0 := by
  have hd := (he (e.symm y) (e.map_target hy)).hasFDerivAt.comp y (hi y hy).hasFDerivAt
  have hf : (fun z => e (e.symm z)) =ᶠ[𝓝 y] (fun z => z) := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact e.right_inv hz
  have hm : (fderiv ℝ e (e.symm y)).comp (fderiv ℝ e.symm y) =
      ContinuousLinearMap.id ℝ (Fin d → ℝ) :=
    (hd.congr_of_eventuallyEq hf.symm).unique (hasFDerivAt_id y)
  have hdet := congrArg ContinuousLinearMap.det hm
  change LinearMap.det ((fderiv ℝ e (e.symm y)).toLinearMap.comp
    (fderiv ℝ e.symm y).toLinearMap) = LinearMap.det (LinearMap.id :
      (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) at hdet
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet
  intro hz
  change LinearMap.det (fderiv ℝ e.symm y).toLinearMap = 0 at hz
  rw [hz, mul_zero] at hdet
  exact zero_ne_one hdet

 theorem tsupport_extendedChartForm {d n : ℕ}
    (e : OpenPartialHomeomorph (Fin d → ℝ) (Fin d → ℝ))
    (ω : (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hc : HasCompactSupport ω) (hs : tsupport ω ⊆ e.source) :
    tsupport (extendedChartForm e ω) ⊆ e '' tsupport ω := by
  have hK : IsCompact (e '' tsupport ω) := hc.image_of_continuousOn (e.continuousOn.mono hs)
  apply closure_minimal _ hK.isClosed
  intro y hy
  have hne : extendedChartForm e ω y ≠ 0 := hy
  have hyt : y ∈ e.target := by
    by_contra h
    exact hne (by simp [extendedChartForm, h])
  have hω : ω (e.symm y) ≠ 0 := by
    intro h
    apply hne
    have hz : pullbackForm e.symm ω y = 0 := by
      ext v
      simp [pullbackForm, h]
    simp [extendedChartForm, hyt, hz]
  exact ⟨e.symm y, subset_tsupport ω hω, e.right_inv hyt⟩

 theorem hasCompactSupport_extendedChartForm {d n : ℕ}
    (e : OpenPartialHomeomorph (Fin d → ℝ) (Fin d → ℝ))
    (ω : (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hc : HasCompactSupport ω) (hs : tsupport ω ⊆ e.source) :
    HasCompactSupport (extendedChartForm e ω) :=
  (hc.image_of_continuousOn (e.continuousOn.mono hs)).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_extendedChartForm e ω hc hs)

 theorem extendedChartForm_eventuallyEq {d n : ℕ}
    (e : OpenPartialHomeomorph (Fin d → ℝ) (Fin d → ℝ))
    (ω : (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin n]→L[ℝ] ℝ) {y : Fin d → ℝ}
    (hy : y ∈ e.target) (hi : ContDiffAt ℝ 2 e.symm y)
    (hdet : (fderiv ℝ e.symm y).det ≠ 0) :
    extendedChartForm e ω =ᶠ[𝓝 y]
      (fun z => jacobianOrientation (fderiv ℝ e.symm y).det • pullbackForm e.symm ω z) := by
  have hor := jacobianOrientation_eventuallyEq
    (ContinuousLinearMap.continuous_det.continuousAt.comp (hi.continuousAt_fderiv (by simp))) hdet
  dsimp only [Function.comp_def] at hor
  filter_upwards [e.open_target.mem_nhds hy, hor] with z hz horz
  simp only [extendedChartForm, indicator_of_mem hz, horz]

/-- Compact support inside the chart makes extension by zero C1. This proves
the pullback regularity rather than adding it as a Stokes hypothesis. -/
theorem contDiff_extendedChartForm {d n : ℕ}
    (e : OpenPartialHomeomorph (Fin d → ℝ) (Fin d → ℝ))
    (ω : (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (he : ContDiffOn ℝ 2 e e.source) (hi : ContDiffOn ℝ 2 e.symm e.target)
    (hω : ContDiff ℝ 1 ω) (hc : HasCompactSupport ω) (hs : tsupport ω ⊆ e.source) :
    ContDiff ℝ 1 (extendedChartForm e ω) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ e.target
  · have hiy := hi.contDiffAt (e.open_target.mem_nhds hy)
    have hdet := chart_inverse_det_ne_zero e
      (fun x hx => (he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp))
      (fun x hx => (hi.contDiffAt (e.open_target.mem_nhds hx)).differentiableAt (by simp)) hy
    have hlocal : ContDiffAt ℝ 1 (fun z => jacobianOrientation (fderiv ℝ e.symm y).det •
        pullbackForm e.symm ω z) y :=
      (contDiffAt_const (c := jacobianOrientation (fderiv ℝ e.symm y).det)).smul
        (contDiffAt_pullbackForm hiy hω.contDiffAt)
    exact hlocal.congr_of_eventuallyEq (extendedChartForm_eventuallyEq e ω hy hiy hdet)
  · have hnot : y ∉ tsupport (extendedChartForm e ω) := by
      intro h
      obtain ⟨x, hx, rfl⟩ := tsupport_extendedChartForm e ω hc hs h
      exact hy (e.map_source (hs hx))
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hnot)

/-- On the target, the derivative of the oriented extension is the oriented
pullback of the derivative. The orientation is locally constant. -/
theorem extDeriv_extendedChartForm {d n : ℕ}
    (e : OpenPartialHomeomorph (Fin d → ℝ) (Fin d → ℝ))
    (ω : (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin n]→L[ℝ] ℝ) {y : Fin d → ℝ}
    (hy : y ∈ e.target) (hi : ContDiffAt ℝ 2 e.symm y)
    (hdet : (fderiv ℝ e.symm y).det ≠ 0) (hω : DifferentiableAt ℝ ω (e.symm y)) :
    extDeriv (extendedChartForm e ω) y =
      jacobianOrientation (fderiv ℝ e.symm y).det •
        (extDeriv ω (e.symm y)).compContinuousLinearMap (fderiv ℝ e.symm y) := by
  rw [(extendedChartForm_eventuallyEq e ω hy hi hdet).extDeriv_eq]
  change extDeriv (jacobianOrientation (fderiv ℝ e.symm y).det • pullbackForm e.symm ω) y = _
  rw [extDeriv_smul]
  unfold pullbackForm
  rw [extDeriv_pullback hω hi (by simp)]

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.RegularStokesAssembly -/
section
namespace OAI

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold
namespace MahlerStokes

/-- Compact regular-sublevel hypotheses yield
boundary patches, cutoffs and volume localization with the
interior term eliminated. This does not identify the terms as boundary flux. -/
theorem exists_regular_sublevel_localization {n : ℕ} {U : Set (Fin (n+1) → ℝ)}
    {g : (Fin (n+1) → ℝ) → ℝ} {R : ℝ}
    (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U)
    (hc : IsCompact (closure (regularSublevel U g R)))
    (hcl : closure (regularSublevel U g R) ⊆ U)
    (hreg : ∀ x ∈ U, g x = R → fderiv ℝ g x ≠ 0)
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hω : ContDiffOn ℝ 1 ω U) :
    ∃ (a : RegularBoundaryAtlas (n+1) U g (frontier (regularSublevel U g R)))
      (W : Set (Fin (n+1) → ℝ))
      (ρ : SmoothPartitionOfUnity (Option a.Index) 𝓘(ℝ, Fin (n+1) → ℝ)
        (Fin (n+1) → ℝ) (closure W)),
      IsOpen W ∧ closure (regularSublevel U g R) ⊆ W ∧
      (∀ i, HasCompactSupport (ρ i)) ∧
      (∀ i, tsupport (ρ (some i)) ⊆ (a.patch i).domain) ∧
      (∀ x ∈ W, ∑ i, ρ i x = 1) ∧
      (∫ x in regularSublevel U g R, extDeriv ω x (coordinateBasis (n+1))) =
        ∑ i : a.Index, ∫ x in regularSublevel U g R,
          extDeriv (fun z => ρ (some i) z • ω z) x (coordinateBasis (n+1)) := by
  obtain ⟨a⟩ := exists_sublevelBoundaryAtlas hU hg hc hcl hreg
  obtain ⟨W, ρ, hWo, hCW, _, hρsub, hρc, hsum⟩ :=
    exists_sublevel_partition hU hg.continuousOn hc a
  refine ⟨a, W, ρ, hWo, hCW, hρc, (fun i => hρsub (some i)), hsum, ?_⟩
  have hρU (i : Option a.Index) : tsupport (ρ i) ⊆ U := by
    apply (hρsub i).trans
    cases i with
    | none => exact inter_subset_left
    | some i => exact (a.patch i).domain_U
  exact integral_extDeriv_boundary_patches ρ ω hWo (subset_closure.trans hCW)
    (isOpen_regularSublevel hU hg.continuousOn).measurableSet hsum hρc
    (fun i x hx => hω.contDiffAt (hU.mem_nhds (hρU i hx))) (hρsub none)

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.RegularChartStokes -/
section
namespace OAI

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold
namespace MahlerStokes

 theorem setIntegral_extDeriv_congr_support {n : ℕ} {s t : Set (Fin (n+1) → ℝ)}
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (he : ∀ x ∈ tsupport ω, x ∈ s ↔ x ∈ t) :
    (∫ x in s, extDeriv ω x (coordinateBasis (n+1))) =
      ∫ x in t, extDeriv ω x (coordinateBasis (n+1)) := by
  rw [← integral_indicator hs, ← integral_indicator ht]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport ω
  · by_cases hxs : x ∈ s
    · simp [hxs, (he x hx).mp hxs]
    · have hxt : x ∉ t := fun h => hxs ((he x hx).mpr h)
      simp [hxs, hxt]
  · have hz : extDeriv ω x (coordinateBasis (n+1)) = 0 := by
      rw [extDeriv_zero_off_tsupport ω hx]
      simp
    simp [Set.indicator, hz]

 lemma chart_image_target_inter {d : ℕ}
    (e : OpenPartialHomeomorph (Fin d → ℝ) (Fin d → ℝ)) (H : Set (Fin d → ℝ)) :
    e.symm '' (e.target ∩ H) = e.source ∩ e ⁻¹' H := by
  ext x
  constructor
  · rintro ⟨y, ⟨hyt, hyH⟩, rfl⟩
    refine ⟨e.map_target hyt, ?_⟩
    change e (e.symm y) ∈ H
    rw [e.right_inv hyt]
    exact hyH
  · rintro ⟨hxs, hxH⟩
    exact ⟨e x, ⟨e.map_source hxs, hxH⟩, e.left_inv hxs⟩

/-- Actual oriented boundary-chart integral in the level coordinates. -/
def chartBoundaryFlux {n : ℕ}
    (e : OpenPartialHomeomorph (Fin (n+1) → ℝ) (Fin (n+1) → ℝ))
    (k : Fin (n+1)) (R : ℝ)
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ) : ℝ :=
  (-1 : ℝ)^k.val * ∫ y : Fin n → ℝ,
    extendedChartForm e ω (k.insertNth R y) (k.removeNth (coordinateBasis (n+1)))

/-- Stokes for a localized form in a genuine boundary chart. All pullback
regularity, zero extension, Jacobian and outward signs are derived. -/
theorem integral_extDeriv_chart {n : ℕ} {D : Set (Fin (n+1) → ℝ)}
    (e : OpenPartialHomeomorph (Fin (n+1) → ℝ) (Fin (n+1) → ℝ))
    (k : Fin (n+1)) (R : ℝ)
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hD : MeasurableSet D) (he : ContDiffOn ℝ 2 e e.source)
    (hi : ContDiffOn ℝ 2 e.symm e.target) (hω : ContDiff ℝ 1 ω)
    (hc : HasCompactSupport ω) (hs : tsupport ω ⊆ e.source)
    (hflat : ∀ x ∈ tsupport ω, x ∈ D ↔ e x k < R) :
    (∫ x in D, extDeriv ω x (coordinateBasis (n+1))) = chartBoundaryFlux e k R ω := by
  let S := e.target ∩ lowerHalfspace k R
  let T := e.symm '' S
  let β := extendedChartForm e ω
  have hHo : IsOpen (lowerHalfspace k R) := isOpen_lt (continuous_apply k) continuous_const
  have hSo : IsOpen S := e.open_target.inter hHo
  have hTo : IsOpen T := by
    rw [show T = e.source ∩ e ⁻¹' lowerHalfspace k R from chart_image_target_inter e _]
    exact e.continuousOn.isOpen_inter_preimage e.open_source hHo
  have hβs : tsupport β ⊆ e.target := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := tsupport_extendedChartForm e ω hc hs hy
    exact e.map_source (hs hx)
  have hdet (y) (hy : y ∈ e.target) := chart_inverse_det_ne_zero e
    (fun x hx => (he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp))
    (fun x hx => (hi.contDiffAt (e.open_target.mem_nhds hx)).differentiableAt (by simp)) hy
  calc
    _ = ∫ x in T, extDeriv ω x (coordinateBasis (n+1)) := by
      apply setIntegral_extDeriv_congr_support ω hD hTo.measurableSet
      intro x hx
      rw [show T = e.source ∩ e ⁻¹' lowerHalfspace k R from chart_image_target_inter e _]
      simpa only [mem_inter_iff, mem_preimage, lowerHalfspace, mem_ofPred_eq, hs hx, true_and]
        using hflat x hx
    _ = ∫ y in S, jacobianOrientation (fderiv ℝ e.symm y).det *
        extDeriv ω (e.symm y) (fun i => fderiv ℝ e.symm y (coordinateBasis (n+1) i)) :=
      integral_image_topForm e.symm (extDeriv ω) hSo.measurableSet
        (fun y hy => (hi.contDiffAt (e.open_target.mem_nhds hy.1)).differentiableAt (by simp))
        (e.symm.injOn.mono inter_subset_left)
    _ = ∫ y in S, extDeriv β y (coordinateBasis (n+1)) := by
      apply setIntegral_congr_fun hSo.measurableSet
      intro y hy
      dsimp only
      rw [show extDeriv β y = _ from extDeriv_extendedChartForm e ω hy.1
        (hi.contDiffAt (e.open_target.mem_nhds hy.1)) (hdet y hy.1)
        (hω.differentiable one_ne_zero _)]
      rfl
    _ = ∫ y in lowerHalfspace k R, extDeriv β y (coordinateBasis (n+1)) :=
      setIntegral_extDeriv_congr_support β hSo.measurableSet hHo.measurableSet
        (fun y hy => ⟨fun h => h.2, fun h => ⟨hβs hy, h⟩⟩)
    _ = _ := integral_extDeriv_lowerHalfspace k R β
      (contDiff_extendedChartForm e ω he hi hω hc hs)
      (hasCompactSupport_extendedChartForm e ω hc hs)

/-- Stokes with a fixed admissible atlas and partition. The same boundary
representation can therefore be used for two different forms. -/
theorem integral_extDeriv_regular_partition {n : ℕ} {U : Set (Fin (n+1) → ℝ)}
    {g : (Fin (n+1) → ℝ) → ℝ} {R : ℝ}
    (hU : IsOpen U) (hg : ContinuousOn g U)
    (a : RegularBoundaryAtlas (n+1) U g (frontier (regularSublevel U g R)))
    {W : Set (Fin (n+1) → ℝ)}
    (ρ : SmoothPartitionOfUnity (Option a.Index) 𝓘(ℝ, Fin (n+1) → ℝ)
      (Fin (n+1) → ℝ) (closure W))
    (hWo : IsOpen W) (hCW : closure (regularSublevel U g R) ⊆ W)
    (hρc : ∀ i, HasCompactSupport (ρ i)) (hρsub : ρ.IsSubordinate (sublevelPatchDomain a))
    (hsum : ∀ x ∈ W, ∑ i, ρ i x = 1)
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hω : ContDiffOn ℝ 1 ω U) :
    (∫ x in regularSublevel U g R, extDeriv ω x (coordinateBasis (n+1))) =
      ∑ i : a.Index, chartBoundaryFlux (a.patch i).chart (a.patch i).coordinate R
        (fun z => ρ (some i) z • ω z) := by
  have hρU (i : Option a.Index) : tsupport (ρ i) ⊆ U := by
    apply (hρsub i).trans
    cases i with
    | none => exact inter_subset_left
    | some i => exact (a.patch i).domain_U
  have hvolume := integral_extDeriv_boundary_patches ρ ω hWo (subset_closure.trans hCW)
    (isOpen_regularSublevel hU hg).measurableSet hsum hρc
    (fun i x hx => hω.contDiffAt (hU.mem_nhds (hρU i hx))) (hρsub none)
  apply hvolume.trans
  apply Finset.sum_congr rfl
  intro i _
  have hsi : tsupport (fun z => ρ (some i) z • ω z) ⊆ (a.patch i).domain :=
    (tsupport_smul_subset_left _ _).trans (hρsub (some i))
  exact integral_extDeriv_chart (a.patch i).chart (a.patch i).coordinate R _
    (isOpen_regularSublevel hU hg).measurableSet
    (a.patch i).smooth_chart (a.patch i).smooth_inverse
    (contDiff_localized_form ρ ω (some i) (fun x hx => hω.contDiffAt
      (hU.mem_nhds (hρU (some i) hx))))
    (hasCompactSupport_localized_form (fun i x => ρ i x) ω (some i) (hρc (some i)))
    (hsi.trans (a.patch i).domain_source)
    (fun x hx => (a.patch i).sublevel_iff (hsi hx))

/-- General regular-sublevel Stokes for actual C1 differential forms.
Compactness supplies the finite charts and smooth cutoffs, whose oriented
boundary integrals are assembled here. -/
theorem exists_regular_sublevel_stokes {n : ℕ} {U : Set (Fin (n+1) → ℝ)}
    {g : (Fin (n+1) → ℝ) → ℝ} {R : ℝ}
    (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U)
    (hc : IsCompact (closure (regularSublevel U g R)))
    (hcl : closure (regularSublevel U g R) ⊆ U)
    (hreg : ∀ x ∈ U, g x = R → fderiv ℝ g x ≠ 0)
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hω : ContDiffOn ℝ 1 ω U) :
    ∃ (a : RegularBoundaryAtlas (n+1) U g (frontier (regularSublevel U g R)))
      (W : Set (Fin (n+1) → ℝ))
      (ρ : SmoothPartitionOfUnity (Option a.Index) 𝓘(ℝ, Fin (n+1) → ℝ)
        (Fin (n+1) → ℝ) (closure W)),
      IsOpen W ∧ closure (regularSublevel U g R) ⊆ W ∧
      (∀ i, HasCompactSupport (ρ i)) ∧
      (∀ i, tsupport (ρ (some i)) ⊆ (a.patch i).domain) ∧
      (∀ x ∈ W, ∑ i, ρ i x = 1) ∧
      (∫ x in regularSublevel U g R, extDeriv ω x (coordinateBasis (n+1))) =
        ∑ i : a.Index, chartBoundaryFlux (a.patch i).chart (a.patch i).coordinate R
          (fun z => ρ (some i) z • ω z) := by
  obtain ⟨a⟩ := exists_sublevelBoundaryAtlas hU hg hc hcl hreg
  obtain ⟨W, ρ, hWo, hCW, _, hρsub, hρc, hsum⟩ :=
    exists_sublevel_partition hU hg.continuousOn hc a
  exact ⟨a, W, ρ, hWo, hCW, hρc, (fun i => hρsub (some i)), hsum,
    integral_extDeriv_regular_partition hU hg.continuousOn a ρ hWo hCW hρc hρsub hsum ω hω⟩

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.PuncturedBallStokes -/
section
namespace OAI

noncomputable section
open Set MeasureTheory
namespace MahlerStokes

/-- Exact closed-ball puncture. The sign of the inner boundary is negative,
while its displayed flux is outward from the inner ball itself. -/
theorem integral_extDeriv_punctured_ball {n : ℕ} {a R : ℝ} (haR : a^2 ≤ R^2)
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hω : ∀ x ∈ closedShell (n+1) a R, DifferentiableAt ℝ ω x)
    (hD : ∀ i : Fin (n+1), ContinuousOn (fun x =>
      fderiv ℝ (fun z => ω z (i.removeNth (coordinateBasis (n+1)))) x (coordinateBasis (n+1) i))
      (closedShell (n+1) a R)) :
    (∫ x in coordBall (n+1) R \ coordClosedBall (n+1) a, extDeriv ω x (coordinateBasis (n+1))) =
      (∑ i : Fin (n+1), (-1 : ℝ)^i.val *
        ∫ y in coordBall n R,
          ω (i.insertNth (chord R y) y) (i.removeNth (coordinateBasis (n+1))) -
          ω (i.insertNth (-chord R y) y) (i.removeNth (coordinateBasis (n+1)))) -
      ∑ i : Fin (n+1), (-1 : ℝ)^i.val *
        ∫ y in coordBall n a,
          ω (i.insertNth (chord a y) y) (i.removeNth (coordinateBasis (n+1))) -
          ω (i.insertNth (-chord a y) y) (i.removeNth (coordinateBasis (n+1))) := by
  calc
    _ = ∫ x in coordAnnulus (n+1) a R, extDeriv ω x (coordinateBasis (n+1)) := by
      exact (setIntegral_congr_set (f := fun x => extDeriv ω x (coordinateBasis (n+1)))
        (coordAnnulus_ae_eq_puncture (n := n) a R)).symm
    _ = _ := integral_extDeriv_coordAnnulus haR ω hω hD

lemma radiusSq_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ radiusSq x :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (x i))

lemma coordBall_zero (n : ℕ) : coordBall n 0 = ∅ := by
  ext x
  simp only [coordBall, mem_ofPred_eq, zero_pow (by decide : 2 ≠ 0), mem_empty_iff_false, iff_false]
  exact not_lt_of_ge (radiusSq_nonneg x)

lemma closedShell_zero (n : ℕ) (R : ℝ) : closedShell n 0 R = coordClosedBall n R := by
  ext x
  simp [closedShell, coordClosedBall, radiusSq_nonneg]

/-- Ball Stokes needs C1 regularity only near the closed ball, not globally. -/
theorem integral_extDeriv_ball_of_C1 {n : ℕ} (R : ℝ)
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hω : ∀ x ∈ coordClosedBall (n+1) R, DifferentiableAt ℝ ω x)
    (hD : ∀ i : Fin (n+1), ContinuousOn (fun x =>
      fderiv ℝ (fun z => ω z (i.removeNth (coordinateBasis (n+1)))) x (coordinateBasis (n+1) i)) (coordClosedBall (n+1) R)) :
    (∫ x in coordBall (n+1) R, extDeriv ω x (coordinateBasis (n+1))) =
      ∑ i : Fin (n+1), (-1 : ℝ)^i.val *
        ∫ y in coordBall n R,
          ω (i.insertNth (chord R y) y) (i.removeNth (coordinateBasis (n+1))) -
          ω (i.insertNth (-chord R y) y) (i.removeNth (coordinateBasis (n+1))) := by
  have hw : ∀ x ∈ closedShell (n+1) 0 R, DifferentiableAt ℝ ω x := by
    simpa only [closedShell_zero] using hω
  have hd : ∀ i : Fin (n+1), ContinuousOn (fun x =>
      fderiv ℝ (fun z => ω z (i.removeNth (coordinateBasis (n+1)))) x (coordinateBasis (n+1) i))
      (closedShell (n+1) 0 R) := by
    simpa only [closedShell_zero] using hD
  simpa [coordAnnulus, coordBall_zero] using
    integral_extDeriv_coordAnnulus (a := 0) (R := R) (by simpa using sq_nonneg R) ω hw hd

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.PunctureCutoff -/
section
namespace OAI

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold
namespace MahlerStokes

 theorem continuousOn_extDeriv_coefficient {n : ℕ} {U : Set (Fin (n+1) → ℝ)}
    {ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ}
    (hU : IsOpen U) (hω : ContDiffOn ℝ 1 ω U) :
    ContinuousOn (fun x => extDeriv ω x (coordinateBasis (n+1))) U := by
  let A := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Fin (n+1) → ℝ) ℝ (n := n)
  let V := ContinuousAlternatingMap.apply ℝ (Fin (n+1) → ℝ) ℝ (coordinateBasis (n+1))
  intro x hx
  exact (V.continuous.continuousAt.comp (A.continuous.continuousAt.comp
    ((hω.contDiffAt (hU.mem_nhds hx)).continuousAt_fderiv one_ne_zero))).continuousWithinAt

 theorem integrableOn_extDeriv_compact_closure {n : ℕ} {U D : Set (Fin (n+1) → ℝ)}
    {ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ}
    (hU : IsOpen U) (hω : ContDiffOn ℝ 1 ω U) (hc : IsCompact (closure D))
    (hDU : closure D ⊆ U) :
    IntegrableOn (fun x => extDeriv ω x (coordinateBasis (n+1))) D :=
  (((continuousOn_extDeriv_coefficient hU hω).mono hDU).integrableOn_compact hc).mono_set subset_closure

/-- An actual smooth cutoff removes the singularity at zero and is exactly
one on a neighborhood of every point outside the chosen open ball. -/
theorem exists_puncture_regularization {d n : ℕ} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (ω : (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hω : ContDiffOn ℝ 1 ω (U \ {0})) :
    ∃ η : (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin n]→L[ℝ] ℝ,
      ContDiffOn ℝ 1 η U ∧
      (∀ x ∉ coordBall d r, η =ᶠ[𝓝 x] ω) := by
  have hBo : IsOpen (coordBall d r) := isOpen_lt (continuous_radiusSq d) continuous_const
  have h0 : (0 : Fin d → ℝ) ∈ coordBall d r := by
    simpa [coordBall, radiusSq] using sq_pos_of_pos hr
  have hdis : Disjoint ({0} : Set (Fin d → ℝ)) (coordBall d r)ᶜ := by
    simp [h0]
  obtain ⟨χ, hχ0, hχ1, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, Fin d → ℝ) isClosed_singleton hBo.isClosed_compl hdis (n := 1)
  have hχ : ContDiff ℝ 1 χ := χ.contMDiff.contDiff
  have hχzero : (fun x => χ x) =ᶠ[𝓝 (0 : Fin d → ℝ)] (fun _ => 0) := by
    rw [nhdsSet_singleton] at hχ0
    filter_upwards [hχ0] with x hx
    exact hx
  refine ⟨fun x => χ x • ω x, ?_, ?_⟩
  · intro x hx
    apply ContDiffAt.contDiffWithinAt
    by_cases hx0 : x = 0
    · subst x
      apply (contDiffAt_const (c := (0 : (Fin d → ℝ) [⋀^Fin n]→L[ℝ] ℝ))).congr_of_eventuallyEq
      filter_upwards [hχzero] with z hz
      simp [hz]
    · exact hχ.contDiffAt.smul (hω.contDiffAt
        ((hU.sdiff isClosed_singleton).mem_nhds ⟨hx, by simpa using hx0⟩))
  · intro x hx
    have hone : ∀ᶠ y in 𝓝 x, χ y = 1 := hχ1.filter_mono (nhds_le_nhdsSet hx)
    filter_upwards [hone] with y hy
    simp [hy]

/-- The sphere integral uses the outward orientation from the ball. -/
def sphereFlux {n : ℕ} (r : ℝ)
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ) : ℝ :=
  ∑ i : Fin (n+1), (-1 : ℝ)^i.val * ∫ y in coordBall n r,
    ω (i.insertNth (chord r y) y) (i.removeNth (coordinateBasis (n+1))) -
      ω (i.insertNth (-chord r y) y) (i.removeNth (coordinateBasis (n+1)))

 theorem sphereFlux_congr {n : ℕ} (r : ℝ)
    (ω η : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (he : ∀ x, radiusSq x = r^2 → ω x = η x) : sphereFlux r ω = sphereFlux r η := by
  unfold sphereFlux
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply setIntegral_congr_fun (measurableSet_coordBall n r)
  intro y hy
  obtain ⟨hp, hm⟩ := radiusSq_boundary i r (show y ∈ coordClosedBall n r from (show radiusSq y < r^2 from hy).le)
  dsimp only
  rw [he _ hp, he _ hm]

 theorem integral_closedBall_eq_ball {n : ℕ} (r : ℝ) (f : (Fin (n+1) → ℝ) → ℝ) :
    (∫ x in coordClosedBall (n+1) r, f x) = ∫ x in coordBall (n+1) r, f x := by
  apply setIntegral_congr_set
  have hae : ∀ᵐ x : Fin (n+1) → ℝ, x ∉ {x | radiusSq x = r^2} :=
    ae_iff.mpr (by simpa using volume_coordSphere (n := n) r)
  filter_upwards [hae] with x hx
  change radiusSq x ≤ r^2 ↔ radiusSq x < r^2
  exact (lt_iff_le_and_ne.trans (and_iff_left hx)).symm

 theorem integral_extDeriv_ball_local {n : ℕ} {U : Set (Fin (n+1) → ℝ)} (r : ℝ)
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hU : IsOpen U) (hω : ContDiffOn ℝ 1 ω U) (hBU : coordClosedBall (n+1) r ⊆ U) :
    (∫ x in coordBall (n+1) r, extDeriv ω x (coordinateBasis (n+1))) = sphereFlux r ω := by
  apply integral_extDeriv_ball_of_C1 r ω
  · intro x hx
    exact (hω.contDiffAt (hU.mem_nhds (hBU hx))).differentiableAt one_ne_zero
  · intro i x hx
    have hcoeff : ContDiffOn ℝ 1 (fun z => ω z (i.removeNth (coordinateBasis (n+1)))) U :=
      (ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth (coordinateBasis (n+1)))).contDiff.comp_contDiffOn hω
    exact (((hcoeff.contDiffAt (hU.mem_nhds (hBU hx))).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt

 theorem chartBoundaryFlux_congr {n : ℕ}
    (e : OpenPartialHomeomorph (Fin (n+1) → ℝ) (Fin (n+1) → ℝ))
    (k : Fin (n+1)) (R : ℝ)
    (ω η : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (he : ∀ x ∈ e.source, e x k = R → ω x = η x) :
    chartBoundaryFlux e k R ω = chartBoundaryFlux e k R η := by
  unfold chartBoundaryFlux
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : k.insertNth R y ∈ e.target
  · have hlevel : e (e.symm (k.insertNth R y)) k = R := by rw [e.right_inv hy]; simp
    simp [extendedChartForm, hy, pullbackForm, he _ (e.map_target hy) hlevel]
  · simp [extendedChartForm, hy]

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SphereRadius -/
section
namespace OAI

noncomputable section
open Set MeasureTheory
namespace MahlerStokes

lemma smul_coordBall_unit {n : ℕ} {r : ℝ} (hr : 0 < r) :
    (fun x : Fin n → ℝ => r • x) '' coordBall n 1 = coordBall n r := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change radiusSq (r • x) < r^2
    rw [radiusSq_smul]
    have hh : radiusSq x < 1 := by simpa [coordBall] using hx
    nlinarith [sq_pos_of_pos hr]
  · intro hy
    refine ⟨r⁻¹ • y, ?_, by simp [smul_smul, hr.ne']⟩
    change radiusSq (r⁻¹ • y) < 1^2
    rw [radiusSq_smul, inv_pow, inv_mul_eq_div, one_pow]
    exact (div_lt_one (sq_pos_of_pos hr)).2 hy

/-- Positive dilation of the actual coordinate Lebesgue integral. -/
theorem setIntegral_coordBall_scale {n : ℕ} {r : ℝ} (hr : 0 < r)
    (f : (Fin n → ℝ) → ℝ) :
    (∫ y in coordBall n r, f y) = r^n * ∫ x in coordBall n 1, f (r • x) := by
  rw [← smul_coordBall_unit hr]
  have hd (x : Fin n → ℝ) : HasFDerivAt (fun x : Fin n → ℝ => r • x)
      (r • ContinuousLinearMap.id ℝ (Fin n → ℝ)) x := (hasFDerivAt_id x).const_smul r
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_coordBall n 1)
    (fun x _ => (hd x).hasFDerivWithinAt) (by
      intro x _ y _ h
      exact (smul_right_injective _ hr.ne') h)]
  have he : (r • ContinuousLinearMap.id ℝ (Fin n → ℝ)).det = r^n := by
    change LinearMap.det (r • LinearMap.id) = _
    rw [LinearMap.det_smul]
    simp
  simp only [he, abs_of_pos (pow_pos hr n), smul_eq_mul]
  exact integral_const_mul _ _

lemma chord_pos_scale {n : ℕ} {r : ℝ} (hr : 0 < r) (y : Fin n → ℝ) :
    chord r (r • y) = r * chord 1 y := by
  unfold chord
  rw [radiusSq_smul]
  have he : r^2-r^2*radiusSq y = r^2*(1^2-radiusSq y) := by ring
  rw [he, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, abs_of_pos hr]

lemma insertNth_smul_boundary {n : ℕ} (i : Fin (n+1)) (r t : ℝ) (y : Fin n → ℝ) :
    i.insertNth (r*t) (r • y) = r • i.insertNth t y := by
  apply funext
  rw [i.forall_iff_succAbove]
  constructor
  · simp
  · intro j; simp

/-- Radius scaling of the coordinate sphere flux, without exterior
algebra or flux-form identities. -/
theorem sphereFlux_pos_scale {n : ℕ} {r : ℝ} (hr : 0 < r)
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ) :
    sphereFlux r ω = r^n * sphereFlux 1 (fun x => ω (r • x)) := by
  unfold sphereFlux
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [setIntegral_coordBall_scale hr]
  rw [mul_left_comm]
  congr 2
  apply setIntegral_congr_fun (measurableSet_coordBall n 1)
  intro y _
  dsimp only
  rw [chord_pos_scale hr, insertNth_smul_boundary, ← mul_neg, insertNth_smul_boundary]

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SphereCoordinateIntegral -/
section
namespace OAI

noncomputable section
open Set MeasureTheory Metric WithLp
namespace MahlerStokes

/-- Outward cofactor density in the fixed ordered coordinate basis. The
argument x is the unit normal; r*x is the evaluation point of the form. -/
def coordinateSphereDensity {n : ℕ} (r : ℝ)
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (x : Fin (n+1) → ℝ) : ℝ :=
  ∑ i : Fin (n+1), (-1 : ℝ)^i.val * x i *
    ω (r • x) (i.removeNth (coordinateBasis (n+1)))

lemma continuousOn_sphere_coefficient {n : ℕ}
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hω : ContinuousOn ω {x | radiusSq x = 1}) (i : Fin (n+1)) :
    ContinuousOn (fun z : EuclideanSpace ℝ (Fin (n+1)) =>
      ω (ofLp z) (i.removeNth (coordinateBasis (n+1)))) (sphere 0 1) := by
  have hw : ContinuousOn (fun z : EuclideanSpace ℝ (Fin (n+1)) => ω (ofLp z)) (sphere 0 1) := by
    apply hω.comp (PiLp.continuous_ofLp 2 _).continuousOn
    intro z hz
    change radiusSq (ofLp z) = 1
    rw [radiusSq_eq_euclidean_norm_sq]
    have hn : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
    simp [hn]
  exact (ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth (coordinateBasis (n+1)))).continuous.comp_continuousOn hw

/-- Exact equality of the hemisphere-coordinate Stokes integral and the
outward cofactor density integrated against volume.toSphere. -/
theorem sphereFlux_unit_eq_areaIntegral {n : ℕ}
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hω : ContinuousOn ω {x | radiusSq x = 1}) :
    sphereFlux 1 ω =
      ∫ z : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1,
        coordinateSphereDensity 1 ω (ofLp (z : EuclideanSpace ℝ (Fin (n+1))))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n+1)))).toSphere := by
  let : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hc (i : Fin (n+1)) : Continuous (fun z : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 =>
      (-1 : ℝ)^i.val * (z : EuclideanSpace ℝ (Fin (n+1))) i *
      ω (ofLp (z : EuclideanSpace ℝ (Fin (n+1)))) (i.removeNth (coordinateBasis (n+1)))) :=
    ((continuous_const.mul (by fun_prop)).mul
      ((continuousOn_sphere_coefficient ω hω i).comp_continuous continuous_subtype_val (fun z => z.property)))
  simp only [coordinateSphereDensity, one_smul]
  rw [integral_finsetSum _ (fun i _ =>
    (hc i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  unfold sphereFlux
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [mul_assoc]
  rw [integral_const_mul, integral_sphere_coordinate i _ (continuousOn_sphere_coefficient ω hω i)]

/-- Positive-radius coordinate Stokes flux equals the actual unit-sphere
area integral with the positive tangential dilation Jacobian r^n. Regularity
is required only on the radius-r sphere. -/
theorem sphereFlux_pos_eq_areaIntegral {n : ℕ} {r : ℝ} (hr : 0 < r)
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hω : ContinuousOn ω {x | radiusSq x = r^2}) :
    sphereFlux r ω = r^n *
      ∫ z : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1,
        coordinateSphereDensity r ω (ofLp (z : EuclideanSpace ℝ (Fin (n+1))))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n+1)))).toSphere := by
  rw [sphereFlux_pos_scale hr]
  congr 1
  have hw : ContinuousOn (fun x => ω (r • x)) {x | radiusSq x = 1} := by
    apply hω.comp (by fun_prop : Continuous (fun x : Fin (n+1) → ℝ => r • x)).continuousOn
    intro x hx
    change radiusSq (r • x) = r^2
    rw [radiusSq_smul, hx, mul_one]
  simpa [coordinateSphereDensity] using sphereFlux_unit_eq_areaIntegral (fun x => ω (r • x)) hw

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ExactSphereFluxBridge -/
section
namespace OAI

noncomputable section
open Set Metric MeasureTheory
open scoped Topology BigOperators
namespace Mahler

/-- The real coordinate cofactor sum is the actual complex sphereFlux density.
The volume of the chosen frame is +1, so no orientation or normalization factor remains. -/
theorem coordinateSphereDensity_fluxPullback {k : ℕ}
    (B : ComplexEuclidean (k+1) → ComplexEuclidean (k+1) [⋀^Fin (2*k+1)]→L[ℝ] ℂ)
    (x : Fin ((2*k+1)+1) → ℝ) :
    MahlerStokes.coordinateSphereDensity 1 (fluxPullback B) x =
      (orientedDensity (sphereFrame k) (sphereVolume k)
        (B (fluxCoordinates k x)).toAlternatingMap (fluxCoordinates k x)).re := by
  classical
  unfold MahlerStokes.coordinateSphereDensity orientedDensity
  rw [sphereVolume_orthonormalFrame, div_one]
  simp only [one_smul, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hv : (fluxCoordinates k).toContinuousLinearMap ∘
      i.removeNth (MahlerStokes.coordinateBasis ((2*k+1)+1)) = i.removeNth (sphereFrame k) := by
    funext j
    exact fluxCoordinates_basis k (i.succAbove j)
  simp only [fluxPullback, realFormCLM_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, hv, fluxCoordinates_repr]
  have hs : (-1 : ℂ)^i.val = (((-1 : ℝ)^i.val : ℝ) : ℂ) := by push_cast; rfl
  rw [hs]
  simp only [Complex.mul_re, Complex.mul_im, ContinuousAlternatingMap.coe_toAlternatingMap, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  ring

lemma continuousOn_fluxPullback_sphere {k q : ℕ}
    {B : ComplexEuclidean (k+1) → ComplexEuclidean (k+1) [⋀^Fin q]→L[ℝ] ℂ}
    (hB : ContinuousOn B (sphere 0 1)) :
    ContinuousOn (fluxPullback B) {x | MahlerStokes.radiusSq x = 1} := by
  apply (realFormCLM _ q).continuous.comp_continuousOn
  apply (ContinuousAlternatingMap.compContinuousLinearMapCLM
    (fluxCoordinates k).toContinuousLinearMap).continuous.comp_continuousOn
  apply hB.comp (fluxCoordinates k).continuous.continuousOn
  intro x hx
  simp only [mem_sphere, dist_zero_right]
  have hh := norm_fluxCoordinates_sq k x
  rw [hx] at hh
  nlinarith [norm_nonneg (fluxCoordinates k x)]

/-- The hemisphere-coordinate Stokes flux is exactly Mahler's real flux of a
complex form. Only continuity on the sphere is required. -/
theorem sphereFlux_eq_coordinateFlux {k : ℕ}
    (B : ComplexEuclidean (k+1) → ComplexEuclidean (k+1) [⋀^Fin (2*k+1)]→L[ℝ] ℂ)
    (hB : ContinuousOn B (sphere 0 1)) :
    sphereFlux k (fun x => (B x).toAlternatingMap) =
      MahlerStokes.sphereFlux 1 (fluxPullback B) := by
  rw [MahlerStokes.sphereFlux_unit_eq_areaIntegral _ (continuousOn_fluxPullback_sphere hB)]
  let e := (sphereFrame k).repr.symm
  have hm := MahlerStokes.measurePreserving_sphereIsometry e volume volume e.measurePreserving
  have he := hm.integral_comp (MahlerStokes.sphereIsometry e).measurableEmbedding
    (fun z : sphere (0 : ComplexEuclidean (k+1)) 1 =>
      (orientedDensity (sphereFrame k) (sphereVolume k) (B z).toAlternatingMap z).re)
  unfold sphereFlux sphereArea
  rw [← he]
  apply integral_congr_ae
  filter_upwards [] with z
  exact (coordinateSphereDensity_fluxPullback B (WithLp.ofLp z.val)).symm

end Mahler

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ClosedBoundaryStokes -/
section
namespace OAI

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold
namespace MahlerStokes

/-- C2 regularity of a form gives C1 regularity of its actual exterior derivative. -/
theorem contDiffAt_extDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {ω : E → E [⋀^Fin n]→L[ℝ] ℝ} {x : E}
    (hω : ContDiffAt ℝ 2 ω x) : ContDiffAt ℝ 1 (extDeriv ω) x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ ω) x := hω.fderiv_right (by norm_num)
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ (n := n)).contDiff.contDiffAt.comp x hd

/-- Smooth separation extends a C2 form near a closed subset of its open
regularity domain, with exact equality on a neighborhood of that subset. -/
theorem exists_closed_set_form_extension {d n : ℕ} {U K : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (ω : (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hω : ContDiffOn ℝ 2 ω U) :
    ∃ η : (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin n]→L[ℝ] ℝ,
      ContDiff ℝ 2 η ∧ (∀ x ∈ K, η =ᶠ[𝓝 x] ω) := by
  have hdis : Disjoint Uᶜ K := by
    rw [Set.disjoint_left]
    intro x hx hxK
    exact hx (hKU hxK)
  obtain ⟨χ, hχ0, hχ1, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, Fin d → ℝ) hU.isClosed_compl hK hdis (n := 2)
  have hχ : ContDiff ℝ 2 χ := χ.contMDiff.contDiff
  refine ⟨fun x => χ x • ω x, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul (hω.contDiffAt (hU.mem_nhds hx))
    · have hz : ∀ᶠ y in 𝓝 x, χ y = 0 := hχ0.filter_mono (nhds_le_nhdsSet hx)
      apply (contDiffAt_const (c := (0 : (Fin d → ℝ) [⋀^Fin n]→L[ℝ] ℝ))).congr_of_eventuallyEq
      filter_upwards [hz] with y hy
      simp [hy]
  · intro x hx
    have ho : ∀ᶠ y in 𝓝 x, χ y = 1 := hχ1.filter_mono (nhds_le_nhdsSet hx)
    filter_upwards [ho] with y hy
    simp [hy]

/-- An exact form integrates to zero over the closed sphere. Its primitive
need only be C2 on an open neighborhood of the sphere, not inside the ball. -/
theorem sphereFlux_extDeriv_eq_zero {n : ℕ} {U : Set (Fin (n+1+1) → ℝ)}
    (r : ℝ) (hU : IsOpen U)
    (hSU : {x | radiusSq x = r^2} ⊆ U)
    (ω : (Fin (n+1+1) → ℝ) → (Fin (n+1+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hω : ContDiffOn ℝ 2 ω U) : sphereFlux r (extDeriv ω) = 0 := by
  obtain ⟨η, hη, he⟩ := exists_closed_set_form_extension hU
    (isClosed_eq (continuous_radiusSq _) continuous_const) hSU ω hω
  have hde (x) (hx : radiusSq x = r^2) : extDeriv η x = extDeriv ω x := by
    unfold extDeriv
    rw [(he x hx).fderiv_eq]
  rw [← sphereFlux_congr r (extDeriv η) (extDeriv ω) hde]
  have hs := integral_extDeriv_ball_local r (extDeriv η) isOpen_univ
    (contDiff_iff_contDiffAt.mpr (fun x => contDiffAt_extDeriv hη.contDiffAt)).contDiffOn
    (subset_univ _)
  rw [← hs]
  have hd : extDeriv (extDeriv η) = 0 := extDeriv_extDeriv hη (by simp)
  simp [hd]

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ExactSphereStokes -/
section
namespace OAI

noncomputable section
open Set Metric MeasureTheory
open scoped Topology
namespace Mahler

/-- C1 on an open sphere neighborhood supplies all continuity needed by the
area integral. There is no regularity assumption inside the ball. -/
lemma continuousOn_extDeriv_sphere {k q : ℕ}
    {eta : ComplexEuclidean (k+1) → ComplexEuclidean (k+1) [⋀^Fin q]→L[ℝ] ℂ}
    {U : Set (ComplexEuclidean (k+1))} (hU : IsOpen U)
    (hSU : sphere 0 1 ⊆ U) (h : ContDiffOn ℝ 1 eta U) :
    ContinuousOn (extDeriv eta) (sphere 0 1) := by
  intro x hx
  have hd := ((h.contDiffAt (hU.mem_nhds (hSU hx))).fderiv_right (m := 0) (by norm_num)).continuousAt
  exact ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ _ ℂ (n := q)).continuous.continuousAt.comp hd).continuousWithinAt

/-- Exact C1 transport to the coordinate sphere. This equality
does not assert that the flux vanishes. -/
theorem sphereFlux_extDeriv_eq_coordinateFlux {k : ℕ}
    (eta : ComplexEuclidean (k+1) → ComplexEuclidean (k+1) [⋀^Fin (2*k)]→L[ℝ] ℂ)
    {U : Set (ComplexEuclidean (k+1))} (hU : IsOpen U)
    (hSU : sphere 0 1 ⊆ U) (h : ContDiffOn ℝ 1 eta U) :
    sphereFlux k (fun x => (extDeriv eta x).toAlternatingMap) =
      MahlerStokes.sphereFlux 1 (extDeriv (fluxPullback eta)) := by
  rw [sphereFlux_eq_coordinateFlux _ (continuousOn_extDeriv_sphere hU hSU h)]
  apply MahlerStokes.sphereFlux_congr
  intro x hx
  have hs : fluxCoordinates k x ∈ sphere (0 : ComplexEuclidean (k+1)) 1 := by
    simp only [mem_sphere, dist_zero_right]
    have hh := norm_fluxCoordinates_sq k x
    have hx' : MahlerStokes.radiusSq x = 1 := by simpa using hx
    rw [hx'] at hh
    nlinarith [norm_nonneg (fluxCoordinates k x)]
  exact (extDeriv_fluxPullback ((h.contDiffAt (hU.mem_nhds (hSU hs))).differentiableAt (by norm_num))).symm

/-- The coordinate Stokes theorem for C2 forms. -/
theorem sphereFlux_extDeriv_eq_zero_of_C2 {k : ℕ}
    (eta : ComplexEuclidean (k+1) → ComplexEuclidean (k+1) [⋀^Fin (2*k)]→L[ℝ] ℂ)
    {U : Set (ComplexEuclidean (k+1))} (hU : IsOpen U)
    (hSU : sphere 0 1 ⊆ U) (h : ContDiffOn ℝ 2 eta U) :
    sphereFlux k (fun x => (extDeriv eta x).toAlternatingMap) = 0 := by
  rw [sphereFlux_extDeriv_eq_coordinateFlux eta hU hSU (h.of_le (by norm_num))]
  apply MahlerStokes.sphereFlux_extDeriv_eq_zero 1
    (hU.preimage (fluxCoordinates k).continuous) _ (fluxPullback eta) (contDiffOn_fluxPullback h)
  intro x hx
  apply hSU
  simp only [mem_sphere, dist_zero_right]
  have hh := norm_fluxCoordinates_sq k x
  have hx' : MahlerStokes.radiusSq x = 1 := by simpa using hx
  rw [hx'] at hh
  nlinarith [norm_nonneg (fluxCoordinates k x)]

end Mahler

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SourcePrimitiveStokes -/
section
namespace OAI

open Complex ContinuousAlternatingMap Set Metric MeasureTheory

noncomputable section
namespace Mahler

/-- C2 on the punctured space follows from the mass hypotheses.
The exact-form flux vanishes in every complex dimension at least two. -/
theorem MassHypotheses.sourceHomogeneousPrimitive_flux_zero {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+2))} {f : Fin N → ComplexEuclidean (k+2) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+2)) ℂ} (h : MassHypotheses (k+2) N m U f G)
    (t : ℝ) :
    sphereFlux (k+1) (fun x =>
      (extDeriv (sourceHomogeneousPrimitive (m := m) G t) x).toAlternatingMap) = 0 := by
  apply sphereFlux_extDeriv_eq_zero_of_C2 _ isOpen_compl_singleton _
    (h.sourceHomogeneousPrimitive_C2 t)
  intro x hx
  have hn : ‖x‖ = 1 := by simpa using hx
  simpa only [mem_compl_iff, mem_singleton_iff] using
    (show x ≠ 0 from by intro he; simp [he] at hn)

/-- A form agreeing pointwise on sphere tangent tuples with a fixed real scalar
multiple of an exact form has zero sphere flux. -/
theorem sphereFlux_eq_zero_of_tangent_exact_C2 {k : ℕ}
    (B : ComplexEuclidean (k+1) → ComplexEuclidean (k+1) [⋀^Fin (2*k+1)]→ₗ[ℝ] ℂ)
    (eta : ComplexEuclidean (k+1) → ComplexEuclidean (k+1) [⋀^Fin (2*k)]→L[ℝ] ℂ)
    (c : ℝ) (hreg : ContDiffOn ℝ 2 eta ({0}ᶜ))
    (he : ∀ x, ‖x‖ = 1 → ∀ v : Fin (2*k+1) → ComplexEuclidean (k+1),
      (∀ i, inner ℝ x (v i) = 0) → B x v = (c : ℂ) * extDeriv eta x v) :
    sphereFlux k B = 0 := by
  have hz : sphereFlux k (fun x => (extDeriv eta x).toAlternatingMap) = 0 := by
    apply sphereFlux_extDeriv_eq_zero_of_C2 _ isOpen_compl_singleton _ hreg
    intro x hx
    have hn : ‖x‖ = 1 := by simpa using hx
    simpa only [mem_compl_iff, mem_singleton_iff] using
      (show x ≠ 0 from by intro he; simp [he] at hn)
  have hi : sphereFlux k B = c * sphereFlux k (fun x => (extDeriv eta x).toAlternatingMap) := by
    unfold sphereFlux
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    have hx : ‖(x : ComplexEuclidean (k+1))‖ = 1 := by simp
    have hd := orientedDensity_congr_on_tangent hx
      (B := B x) (C := (c : ℂ) • (extDeriv eta x).toAlternatingMap)
      (fun v hv => he x hx v hv)
    rw [hd, orientedDensity_smul]
    simp
  rw [hi, hz, mul_zero]

theorem MassHypotheses.sourcePrimitive_representation_C2 {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+2))} {f : Fin N → ComplexEuclidean (k+2) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+2)) ℂ} (h : MassHypotheses (k+2) N m U f G)
    (t : ℝ)
    (eta : ComplexEuclidean (k+2) → ComplexEuclidean (k+2) [⋀^Fin (2*(k+1))]→L[ℝ] ℂ)
    (he : ∀ x, (eta x).toAlternatingMap =
      sourcePrimitiveFin (alphaPath (polynomialMap G) (coordinateMap (k+2)) m t)
        (betaLinear (polynomialMap G) (coordinateMap (k+2)) m) x) :
    ContDiffOn ℝ 2 eta ({0}ᶜ) := by
  have hh : eta = sourceHomogeneousPrimitive (m := m) G t := by
    funext x
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    rw [he x, sourceHomogeneousPrimitive_eq]
  rw [hh]
  exact h.sourceHomogeneousPrimitive_C2 t

end Mahler

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.CompactFluxDifferentiation -/
section
namespace OAI

open Set Filter MeasureTheory
open scoped Topology

namespace CompactFluxDifferentiation
variable {X E : Type*} [TopologicalSpace X] [compactSpaceX : CompactSpace X]
  [measurableSpaceX : MeasurableSpace X] [borelSpaceX : BorelSpace X] [secondCountableTopologyX : SecondCountableTopology X]
  [NormedAddCommGroup E] [normedSpaceRealE : NormedSpace ℝ E] [completeSpaceE : CompleteSpace E]
  {μ : Measure X} [IsFiniteMeasure μ]
  {F G : ℝ → X → E} {a b t : ℝ}

omit compactSpaceX measurableSpaceX borelSpaceX secondCountableTopologyX normedSpaceRealE completeSpaceE in
lemma continuous_slice [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [NormedSpace ℝ E] [CompleteSpace E] (hF : ContinuousOn (fun p : ℝ × X => F p.1 p.2)
    (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b) : Continuous (F t) := by
  exact hF.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)

lemma integrable_slice (hF : ContinuousOn (fun p : ℝ × X => F p.1 p.2)
    (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b) : Integrable (F t) μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_slice hF ht).continuousOn
  exact Integrable.of_bound (continuous_slice hF ht).aestronglyMeasurable C
    (ae_of_all μ (fun x => hC x (mem_univ x)))

/-- Continuity includes both endpoints of the compact parameter interval. -/
theorem continuousOn_integral
    (hF : ContinuousOn (fun p : ℝ × X => F p.1 p.2) (Icc a b ×ˢ univ)) :
    ContinuousOn (fun s => ∫ x, F s x ∂μ) (Icc a b) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hF
  apply continuousOn_of_dominated (bound := fun _ => C)
  · intro s hs
    exact (continuous_slice hF hs).aestronglyMeasurable
  · intro s hs
    exact ae_of_all μ (fun x => hC (s,x) ⟨hs, mem_univ x⟩)
  · exact integrable_const C
  · apply ae_of_all
    intro x
    exact hF.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hs, mem_univ x⟩)

/-- The local compact-interval argument also gives continuity on the full line. -/
theorem continuous_integral
    (hF : Continuous (fun p : ℝ × X => F p.1 p.2)) :
    Continuous (fun s => ∫ x, F s x ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (continuousOn_integral (a := t-1) (b := t+1) hF.continuousOn).continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))

/-- Joint continuity on a compact parameter interval and compact finite-measure
fiber supplies every domination and measurability obligation. -/
theorem hasDerivAt_integral
    (hF : ContinuousOn (fun p : ℝ × X => F p.1 p.2) (Icc a b ×ˢ univ))
    (hG : ContinuousOn (fun p : ℝ × X => G p.1 p.2) (Icc a b ×ˢ univ))
    (hd : ∀ s ∈ Ioo a b, ∀ x, HasDerivAt (fun r => F r x) (G s x) s)
    (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ x, F s x ∂μ) (∫ x, G t x ∂μ) t := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hG
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (s := Ioo a b) (bound := fun _ => C)
    (Ioo_mem_nhds ht.1 ht.2) ?_ (integrable_slice hF ⟨ht.1.le, ht.2.le⟩)
    (continuous_slice hG ⟨ht.1.le, ht.2.le⟩).aestronglyMeasurable ?_
    (integrable_const C) ?_).2
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (continuous_slice hF ⟨hs.1.le, hs.2.le⟩).aestronglyMeasurable
  · exact ae_of_all μ (fun x s hs => hC (s,x) ⟨⟨hs.1.le, hs.2.le⟩, mem_univ x⟩)
  · exact ae_of_all μ (fun x s hs => hd s hs x)

end CompactFluxDifferentiation

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SphereFluxDifferentiation -/
section
namespace OAI

open Complex MeasureTheory Metric Set Filter
open scoped Topology BigOperators

namespace Mahler

lemma continuousOn_orientedDensity {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}
    (b : OrthonormalBasis (Fin (d+1)) ℝ E) (Ω : E [⋀^Fin (d+1)]→ₗ[ℝ] ℂ)
    {B : X → E [⋀^Fin d]→ₗ[ℝ] ℂ} {x : X → E} {K : Set X}
    (hB : ∀ v, ContinuousOn (fun p => B p v) K) (hx : ContinuousOn x K) :
    ContinuousOn (fun p => orientedDensity b Ω (B p) (x p)) K := by
  unfold orientedDensity
  apply ContinuousOn.div_const
  apply continuousOn_finsetSum
  intro i hi
  have hc : ContinuousOn (fun p => (b.repr (x p) i : ℂ)) K :=
    Complex.continuous_ofReal.comp_continuousOn
      ((EuclideanSpace.proj i).continuous.comp_continuousOn (b.repr.continuous.comp_continuousOn hx))
  exact (hc.mul continuousOn_const).mul (hB _)

lemma hasDerivAt_orientedDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d : ℕ}
    (b : OrthonormalBasis (Fin (d+1)) ℝ E) (Ω : E [⋀^Fin (d+1)]→ₗ[ℝ] ℂ)
    {B : ℝ → E [⋀^Fin d]→ₗ[ℝ] ℂ} {D : E [⋀^Fin d]→ₗ[ℝ] ℂ} {t : ℝ}
    (hB : ∀ v, HasDerivAt (fun s => B s v) (D v) t) (x : E) :
    HasDerivAt (fun s => orientedDensity b Ω (B s) x) (orientedDensity b Ω D x) t := by
  unfold orientedDensity
  exact (HasDerivAt.fun_sum (fun i _ => (hB (i.removeNth b)).const_mul
    ((b.repr x i : ℂ) * (-1 : ℂ)^i.val))).div_const _

theorem sphereFlux_continuousOn {k : ℕ}
    {B : ℝ → ComplexEuclidean (k+1) →
      ComplexEuclidean (k+1) [⋀^Fin (2*k+1)]→ₗ[ℝ] ℂ} {a b : ℝ}
    (hB : ∀ v, ContinuousOn
      (fun p : ℝ × sphere (0 : ComplexEuclidean (k+1)) 1 => B p.1 p.2 v)
      (Icc a b ×ˢ univ)) :
    ContinuousOn (fun s => sphereFlux k (B s)) (Icc a b) := by
  let : IsFiniteMeasure (sphereArea (k+1)) := by unfold sphereArea; infer_instance
  unfold sphereFlux
  apply CompactFluxDifferentiation.continuousOn_integral
  exact Complex.continuous_re.comp_continuousOn
    (continuousOn_orientedDensity (sphereFrame k) (sphereVolume k) hB
      (continuous_subtype_val.comp continuous_snd).continuousOn)

theorem sphereFlux_continuous {k : ℕ}
    {B : ℝ → ComplexEuclidean (k+1) →
      ComplexEuclidean (k+1) [⋀^Fin (2*k+1)]→ₗ[ℝ] ℂ}
    (hB : ∀ v, Continuous
      (fun p : ℝ × sphere (0 : ComplexEuclidean (k+1)) 1 => B p.1 p.2 v)) :
    Continuous (fun s => sphereFlux k (B s)) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (sphereFlux_continuousOn (a := t-1) (b := t+1)
    (fun v => (hB v).continuousOn)).continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))

/-- Differentiation of the actual outward unit-sphere flux. C1 means joint
continuity of every form coefficient and its parameter derivative on the
compact cylinder; all integral side conditions are derived. -/
theorem sphereFlux_hasDerivAt {k : ℕ}
    {B D : ℝ → ComplexEuclidean (k+1) →
      ComplexEuclidean (k+1) [⋀^Fin (2*k+1)]→ₗ[ℝ] ℂ} {a b t : ℝ}
    (hB : ∀ v, ContinuousOn
      (fun p : ℝ × sphere (0 : ComplexEuclidean (k+1)) 1 => B p.1 p.2 v)
      (Icc a b ×ˢ univ))
    (hD : ∀ v, ContinuousOn
      (fun p : ℝ × sphere (0 : ComplexEuclidean (k+1)) 1 => D p.1 p.2 v)
      (Icc a b ×ˢ univ))
    (hd : ∀ s ∈ Ioo a b, ∀ x : sphere (0 : ComplexEuclidean (k+1)) 1, ∀ v,
      HasDerivAt (fun r => B r x v) (D s x v) s)
    (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => sphereFlux k (B s)) (sphereFlux k (D t)) t := by
  let : IsFiniteMeasure (sphereArea (k+1)) := by unfold sphereArea; infer_instance
  unfold sphereFlux
  apply CompactFluxDifferentiation.hasDerivAt_integral (a := a) (b := b)
    (G := fun s (x : sphere (0 : ComplexEuclidean (k+1)) 1) => (orientedDensity (sphereFrame k) (sphereVolume k) (D s x) x).re)
  · exact Complex.continuous_re.comp_continuousOn
      (continuousOn_orientedDensity (sphereFrame k) (sphereVolume k) hB
        (continuous_subtype_val.comp continuous_snd).continuousOn)
  · exact Complex.continuous_re.comp_continuousOn
      (continuousOn_orientedDensity (sphereFrame k) (sphereVolume k) hD
        (continuous_subtype_val.comp continuous_snd).continuousOn)
  · intro s hs x
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_orientedDensity (sphereFrame k) (sphereVolume k) (hd s hs x) x)
  · exact ht

/-- A tangent-restricted pointwise calculation can be supplied directly as a
density derivative; no ambient extension of that derivative is required. -/
theorem sphereFlux_hasDerivAt_of_density {k : ℕ}
    {B D : ℝ → ComplexEuclidean (k+1) →
      ComplexEuclidean (k+1) [⋀^Fin (2*k+1)]→ₗ[ℝ] ℂ} {a b t : ℝ}
    (hB : ∀ v, ContinuousOn
      (fun p : ℝ × sphere (0 : ComplexEuclidean (k+1)) 1 => B p.1 p.2 v)
      (Icc a b ×ˢ univ))
    (hD : ∀ v, ContinuousOn
      (fun p : ℝ × sphere (0 : ComplexEuclidean (k+1)) 1 => D p.1 p.2 v)
      (Icc a b ×ˢ univ))
    (hd : ∀ s ∈ Ioo a b, ∀ x : sphere (0 : ComplexEuclidean (k+1)) 1,
      HasDerivAt (fun r => orientedDensity (sphereFrame k) (sphereVolume k) (B r x) x)
        (orientedDensity (sphereFrame k) (sphereVolume k) (D s x) x) s)
    (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => sphereFlux k (B s)) (sphereFlux k (D t)) t := by
  let : IsFiniteMeasure (sphereArea (k+1)) := by unfold sphereArea; infer_instance
  unfold sphereFlux
  apply CompactFluxDifferentiation.hasDerivAt_integral (a := a) (b := b)
    (G := fun s (x : sphere (0 : ComplexEuclidean (k+1)) 1) => (orientedDensity (sphereFrame k) (sphereVolume k) (D s x) x).re)
  · exact Complex.continuous_re.comp_continuousOn
      (continuousOn_orientedDensity (sphereFrame k) (sphereVolume k) hB
        (continuous_subtype_val.comp continuous_snd).continuousOn)
  · exact Complex.continuous_re.comp_continuousOn
      (continuousOn_orientedDensity (sphereFrame k) (sphereVolume k) hD
        (continuous_subtype_val.comp continuous_snd).continuousOn)
  · intro s hs x
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hd s hs x)
  · exact ht

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.HomogeneousFluxDifferentiation -/
section
namespace OAI

open Complex MeasureTheory Metric Set Filter ContinuousAlternatingMap
open scoped Topology BigOperators

namespace Mahler

lemma contDiffAt_dcLinear_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {u : E → ℂ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 1 (dcLinear u) x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (by norm_num)
  exact (hd.clm_comp contDiffAt_const).const_smul (-1 / 4 : ℂ)

lemma continuous_sphere_oneForm {k : ℕ}
    {a : ComplexEuclidean (k+1) → ComplexEuclidean (k+1) →L[ℝ] ℂ}
    (ha : ∀ x : sphere (0 : ComplexEuclidean (k+1)) 1, ContDiffAt ℝ 1 a x) :
    Continuous (fun x : sphere (0 : ComplexEuclidean (k+1)) 1 => a x) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (ha x).continuousAt.comp continuous_subtype_val.continuousAt

lemma continuous_sphere_extDeriv {k : ℕ}
    {a : ComplexEuclidean (k+1) → ComplexEuclidean (k+1) →L[ℝ] ℂ}
    (ha : ∀ x : sphere (0 : ComplexEuclidean (k+1)) 1, ContDiffAt ℝ 1 a x) :
    Continuous (fun x : sphere (0 : ComplexEuclidean (k+1)) 1 => extDeriv (oneForm a) x) := by
  rw [continuous_iff_continuousAt]
  intro x
  have ho : ContDiffAt ℝ 1 (oneForm a) (x : ComplexEuclidean (k+1)) :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := ComplexEuclidean (k+1)) (F := ℂ)
      (0 : Fin 1)).toContinuousLinearEquiv.contDiff.contDiffAt.comp (x : ComplexEuclidean (k+1)) (ha x)
  have hf : ContDiffAt ℝ 0 (fderiv ℝ (oneForm a)) (x : ComplexEuclidean (k+1)) :=
    ho.fderiv_right (by norm_num)
  exact ((alternatizeUncurryFinCLM ℝ (ComplexEuclidean (k+1)) ℂ).continuous.continuousAt.comp
    hf.continuousAt).comp continuous_subtype_val.continuousAt

lemma continuous_sphere_affine_oneForm_eval {k : ℕ}
    {a b : ComplexEuclidean (k+1) → ComplexEuclidean (k+1) →L[ℝ] ℂ}
    (ha : ∀ x : sphere (0 : ComplexEuclidean (k+1)) 1, ContDiffAt ℝ 1 a x)
    (hb : ∀ x : sphere (0 : ComplexEuclidean (k+1)) 1, ContDiffAt ℝ 1 b x)
    (v : Fin 1 → ComplexEuclidean (k+1)) :
    Continuous (fun p : ℝ × sphere (0 : ComplexEuclidean (k+1)) 1 =>
      oneForm (a + p.1 • b) p.2 v) := by
  change Continuous (fun p : ℝ × sphere (0 : ComplexEuclidean (k+1)) 1 =>
    a p.2 (v 0) + p.1 • b p.2 (v 0))
  exact ((continuous_sphere_oneForm ha).comp continuous_snd).clm_apply continuous_const |>.add
    (continuous_fst.smul (((continuous_sphere_oneForm hb).comp continuous_snd).clm_apply continuous_const))

lemma continuous_sphere_affine_extDeriv_eval {k : ℕ}
    {a b : ComplexEuclidean (k+1) → ComplexEuclidean (k+1) →L[ℝ] ℂ}
    (ha : ∀ x : sphere (0 : ComplexEuclidean (k+1)) 1, ContDiffAt ℝ 1 a x)
    (hb : ∀ x : sphere (0 : ComplexEuclidean (k+1)) 1, ContDiffAt ℝ 1 b x)
    (v : Fin 2 → ComplexEuclidean (k+1)) :
    Continuous (fun p : ℝ × sphere (0 : ComplexEuclidean (k+1)) 1 =>
      extDeriv (oneForm (a + p.1 • b)) p.2 v) := by
  have he (p : ℝ × sphere (0 : ComplexEuclidean (k+1)) 1) :
      extDeriv (oneForm (a + p.1 • b)) p.2 v =
        extDeriv (oneForm a) p.2 v + p.1 • extDeriv (oneForm b) p.2 v := by
    rw [extDeriv_oneForm_affine ((ha p.2).differentiableAt (by norm_num))
      ((hb p.2).differentiableAt (by norm_num))]
    rfl
  simp_rw [he]
  exact ((continuous_eval_const v).comp ((continuous_sphere_extDeriv ha).comp continuous_snd)).add
    (continuous_fst.smul ((continuous_eval_const v).comp
      ((continuous_sphere_extDeriv hb).comp continuous_snd)))

lemma continuous_wedgePowerVariation_eval {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [TopologicalSpace X] {a b : X → E [⋀^Fin 2]→ₗ[ℝ] ℂ}
    (ha : ∀ v, Continuous (fun p => a p v))
    (hb : ∀ v, Continuous (fun p => b p v)) (k : ℕ)
    (v : WedgePowerSlots k → E) :
    Continuous (fun p => wedgePowerVariation (a p) (b p) k v) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact (continuous_wedge_eval hb (continuous_wedgePower_eval ha k) _).add
      (continuous_wedge_eval ha ih _)

lemma continuous_sphere_affine_boundary_eval {k : ℕ}
    {a b : ComplexEuclidean (k+1) → ComplexEuclidean (k+1) →L[ℝ] ℂ}
    (ha : ∀ x : sphere (0 : ComplexEuclidean (k+1)) 1, ContDiffAt ℝ 1 a x)
    (hb : ∀ x : sphere (0 : ComplexEuclidean (k+1)) 1, ContDiffAt ℝ 1 b x)
    (v : Fin (2*k+1) → ComplexEuclidean (k+1)) :
    Continuous (fun p : ℝ × sphere (0 : ComplexEuclidean (k+1)) 1 =>
      boundaryFormFin (a + p.1 • b) p.2 v) := by
  unfold boundaryFormFin
  simp only [AlternatingMap.domDomCongr_apply]
  apply continuous_wedge_eval
  · exact continuous_sphere_affine_oneForm_eval ha hb
  · exact continuous_wedgePower_eval (continuous_sphere_affine_extDeriv_eval ha hb) k

lemma continuous_sphere_affine_residual_eval {k : ℕ}
    {a b : ComplexEuclidean (k+1) → ComplexEuclidean (k+1) →L[ℝ] ℂ}
    (ha : ∀ x : sphere (0 : ComplexEuclidean (k+1)) 1, ContDiffAt ℝ 1 a x)
    (hb : ∀ x : sphere (0 : ComplexEuclidean (k+1)) 1, ContDiffAt ℝ 1 b x)
    (v : Fin (2*k+1) → ComplexEuclidean (k+1)) :
    Continuous (fun p : ℝ × sphere (0 : ComplexEuclidean (k+1)) 1 =>
      boundaryResidualFin (a + p.1 • b) b p.2 v) := by
  unfold boundaryResidualFin
  simp only [AlternatingMap.domDomCongr_apply]
  apply continuous_wedge_eval
  · exact continuous_sphere_affine_oneForm_eval ha hb
  · apply continuous_wedgePowerVariation_eval (continuous_sphere_affine_extDeriv_eval ha hb)
    intro w
    change Continuous (fun p : ℝ × sphere (0 : ComplexEuclidean (k+1)) 1 =>
      extDeriv (oneForm b) p.2 w)
    exact (continuous_eval_const w).comp ((continuous_sphere_extDeriv hb).comp continuous_snd)

lemma MassHypotheses.homogeneous_path_C1 {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+1))} {f : Fin N → ComplexEuclidean (k+1) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+1)) ℂ} (h : MassHypotheses (k+1) N m U f G) :
    (∀ x : sphere (0 : ComplexEuclidean (k+1)) 1,
      ContDiffAt ℝ 1 ((m : ℝ) • dcLinear (logTau (coordinateMap (k+1)))) x) ∧
    (∀ x : sphere (0 : ComplexEuclidean (k+1)) 1,
      ContDiffAt ℝ 1 (betaLinear (polynomialMap G) (coordinateMap (k+1)) m) x) := by
  have hg (x : sphere (0 : ComplexEuclidean (k+1)) 1) :
      ContDiffAt ℝ 1 (dcLinear (logTau (polynomialMap G))) (x : ComplexEuclidean (k+1)) := by
    have hx : (x : ComplexEuclidean (k+1)) ≠ 0 := by
      intro hx
      have := x.property
      simp [hx] at this
    exact contDiffAt_dcLinear_one (contDiffAt_logTau_of_open isOpen_univ (mem_univ _)
      (fun j => (polynomialMap_differentiable G j).differentiableOn)
      (tau_pos_of_component_ne_zero (h.leading_nonzero x hx)))
  have h0 (x : sphere (0 : ComplexEuclidean (k+1)) 1) :
      ContDiffAt ℝ 1 ((m : ℝ) • dcLinear (logTau (coordinateMap (k+1))))
        (x : ComplexEuclidean (k+1)) := by
    have hx : (x : ComplexEuclidean (k+1)) ≠ 0 := by
      intro hx
      have := x.property
      simp [hx] at this
    exact (contDiffAt_dcLinear_one (contDiffAt_logTau_of_open isOpen_univ (mem_univ _)
      (fun j => (coordinateMap_differentiable (k+1) j).differentiableOn)
      (coordinateMap_tau_pos hx))).const_smul (m : ℝ)
  exact ⟨h0, fun x => (hg x).sub (h0 x)⟩

/-- The homogeneous flux has the residual flux as derivative,
from the mass hypotheses. No integral regularity premise remains.
The residual integral is retained; this theorem does not assert it is zero. -/
theorem MassHypotheses.homogeneousPathFlux_hasDerivAt {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+1))} {f : Fin N → ComplexEuclidean (k+1) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+1)) ℂ} (h : MassHypotheses (k+1) N m U f G)
    (t : ℝ) :
    HasDerivAt (homogeneousPathFlux k N m G)
      (sphereFlux k (boundaryResidualFin
        (alphaPath (polynomialMap G) (coordinateMap (k+1)) m t)
        (betaLinear (polynomialMap G) (coordinateMap (k+1)) m))) t := by
  obtain ⟨ha, hb⟩ := h.homogeneous_path_C1
  unfold homogeneousPathFlux
  apply sphereFlux_hasDerivAt_of_density (a := t-1) (b := t+1)
    (D := fun s => boundaryResidualFin
      (alphaPath (polynomialMap G) (coordinateMap (k+1)) m s)
      (betaLinear (polynomialMap G) (coordinateMap (k+1)) m))
  · intro v
    exact (continuous_sphere_affine_boundary_eval ha hb v).continuousOn
  · intro v
    exact (continuous_sphere_affine_residual_eval ha hb v).continuousOn
  · intro s hs x
    exact h.sphere_density_derivative (by
      simpa only [mem_sphere_iff_norm, sub_zero] using x.property) s
  · constructor <;> linarith

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.HomogeneousFluxFTC -/
section
namespace OAI

open Complex MeasureTheory Metric Set Filter
open scoped Topology

namespace Mahler

/-- The residual flux is continuous on the entire parameter line. -/
theorem MassHypotheses.homogeneousResidualFlux_continuous {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+1))} {f : Fin N → ComplexEuclidean (k+1) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+1)) ℂ} (h : MassHypotheses (k+1) N m U f G) :
    Continuous (fun t => sphereFlux k (boundaryResidualFin
      (alphaPath (polynomialMap G) (coordinateMap (k+1)) m t)
      (betaLinear (polynomialMap G) (coordinateMap (k+1)) m))) := by
  obtain ⟨ha, hb⟩ := h.homogeneous_path_C1
  exact sphereFlux_continuous (continuous_sphere_affine_residual_eval ha hb)

/-- A finite, integrated variation formula for the literal homogeneous path.
This supplies endpoint control as well as the pointwise derivative. The exact
residual integral is not replaced by zero. -/
theorem MassHypotheses.homogeneousPathFlux_sub_eq_integral {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+1))} {f : Fin N → ComplexEuclidean (k+1) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+1)) ℂ} (h : MassHypotheses (k+1) N m U f G)
    (a b : ℝ) :
    homogeneousPathFlux k N m G b - homogeneousPathFlux k N m G a =
      ∫ t in a..b, sphereFlux k (boundaryResidualFin
        (alphaPath (polynomialMap G) (coordinateMap (k+1)) m t)
        (betaLinear (polynomialMap G) (coordinateMap (k+1)) m)) := by
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => h.homogeneousPathFlux_hasDerivAt t)
    (h.homogeneousResidualFlux_continuous.intervalIntegrable a b)).symm

/-- Actual endpoint discrepancy from the reference value, with only the
remaining integrated residual on the right-hand side. -/
theorem MassHypotheses.homogeneousSphereFlux_sub_reference {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+1))} {f : Fin N → ComplexEuclidean (k+1) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+1)) ℂ} (h : MassHypotheses (k+1) N m U f G) :
    homogeneousSphereFlux k N G - (Real.pi * (m : ℝ))^(k+1) =
      ∫ t in (0 : ℝ)..1, sphereFlux k (boundaryResidualFin
        (alphaPath (polynomialMap G) (coordinateMap (k+1)) m t)
        (betaLinear (polynomialMap G) (coordinateMap (k+1)) m)) := by
  simpa only [homogeneousPathFlux_one, homogeneousPathFlux_zero] using
    h.homogeneousPathFlux_sub_eq_integral 0 1

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SphereAreaTransport -/
section
namespace OAI

open MeasureTheory Metric Set
open scoped ENNReal

namespace Mahler

/-- Positive dilation sends the unit sphere to the radius-r sphere. -/
noncomputable def sphereDilation {n : ℕ} (r : ℝ) (hr : 0 < r) :
    sphere (0 : ComplexEuclidean n) 1 → sphere (0 : ComplexEuclidean n) r := fun z =>
  ⟨r • (z : ComplexEuclidean n), by
    have hz : ‖(z : ComplexEuclidean n)‖ = 1 := by simp
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hz]⟩

lemma continuous_sphereDilation {n : ℕ} (r : ℝ) (hr : 0 < r) :
    Continuous (sphereDilation (n := n) r hr) := by
  apply continuous_induced_rng.2
  change Continuous (fun z : sphere (0 : ComplexEuclidean n) 1 => r • (z : ComplexEuclidean n))
  exact (continuous_const : Continuous (fun _ : sphere (0 : ComplexEuclidean n) 1 => r)).smul
    (continuous_subtype_val : Continuous (fun z : sphere (0 : ComplexEuclidean n) 1 => (z : ComplexEuclidean n)))

lemma positive_dilation_outward_normal {n : ℕ} (r : ℝ) (hr : 0 < r)
    (z : sphere (0 : ComplexEuclidean n) 1) :
    ‖r • (z : ComplexEuclidean n)‖⁻¹ • (r • (z : ComplexEuclidean n)) = z := by
  have hz : ‖(z : ComplexEuclidean n)‖ = 1 := by simp
  simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hz, smul_smul, hr.ne']

/-- The derivative restricted to an oriented d-dimensional tangent frame has
positive determinant r^d. This fixes both the surface Jacobian and its sign. -/
theorem positive_dilation_surface_determinant (d : ℕ) (r : ℝ) (hr : 0 < r) :
    Matrix.det (r • (1 : Matrix (Fin d) (Fin d) ℝ)) = r^d ∧ 0 < r^d := by
  constructor
  · simp
  · exact pow_pos hr d

/-- Euclidean sphere area at radius r, transported from the volume-induced
unit sphere measure with its positive tangential Jacobian. -/
noncomputable def radiusSphereArea (n : ℕ) (r : ℝ) (hr : 0 < r) :
    Measure (sphere (0 : ComplexEuclidean n) r) :=
  ENNReal.ofReal (r^(2*n-1)) • (sphereArea n).map (sphereDilation r hr)

/-- The surface measure change of variables for an actual Bochner integral. -/
theorem integral_radiusSphereArea {n : ℕ} (r : ℝ) (hr : 0 < r)
    (g : sphere (0 : ComplexEuclidean n) r → ℂ)
    (hg : AEStronglyMeasurable g ((sphereArea n).map (sphereDilation r hr))) :
    (∫ z, g z ∂radiusSphereArea n r hr) =
      (r^(2*n-1)) • ∫ z : sphere (0 : ComplexEuclidean n) 1,
        g (sphereDilation r hr z) ∂sphereArea n := by
  rw [radiusSphereArea, integral_smul_measure, integral_map
    (continuous_sphereDilation r hr).aemeasurable hg]
  rw [ENNReal.toReal_ofReal (le_of_lt (pow_pos hr _))]

/-- The parameterized flux is also an integral on the actual radius-r sphere,
with its outward normal and Euclidean area measure. -/
theorem smallSphereFlux_eq_radiusIntegral {k : ℕ} (u : ComplexEuclidean (k+1) → ℂ)
    (r : ℝ) (hr : 0 < r)
    (hg : AEStronglyMeasurable
      (fun z : sphere (0 : ComplexEuclidean (k+1)) r =>
        sphereDensity k (r⁻¹ • (z : ComplexEuclidean (k+1))) (boundaryForm u k z))
      ((sphereArea (k+1)).map (sphereDilation r hr))) :
    smallSphereFlux k u r =
      ∫ z : sphere (0 : ComplexEuclidean (k+1)) r,
        sphereDensity k (r⁻¹ • (z : ComplexEuclidean (k+1))) (boundaryForm u k z)
          ∂radiusSphereArea (k+1) r hr := by
  rw [integral_radiusSphereArea r hr _ hg, ← integral_smul]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  have he : 2*(k+1)-1 = 2*k+1 := by omega
  simp only [sphereDilation, he, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  simp [Complex.real_smul]

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SphereFluxLimit -/
section
namespace OAI

open Complex MeasureTheory Metric Filter Set
open scoped Topology

namespace Mahler

noncomputable def actualRealComplexJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℂ) (x : E) : RealComplexTwoJet E :=
  (fderiv ℝ u x, fderiv ℝ (fderiv ℝ u) x)

/-- Uniform first and second derivative convergence gives uniform convergence
of the actual outward sphere densities. The nonlinear operation is a continuous
finite shuffle polynomial. -/
theorem sphereDensity_tendstoUniformlyOn {k : ℕ} {I : Type*} {l : Filter I}
    {u : I → ComplexEuclidean (k+1) → ℂ} {v : ComplexEuclidean (k+1) → ℂ}
    {K : Set (ComplexEuclidean (k+1))} (hK : IsCompact K)
    (hv : ContinuousOn (actualRealComplexJet v) K)
    (h1 : TendstoUniformlyOn (fun i => fderiv ℝ (u i)) (fderiv ℝ v) l K)
    (h2 : TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ (u i)))
      (fderiv ℝ (fderiv ℝ v)) l K) :
    TendstoUniformlyOn
      (fun i x => sphereJetDensity k (x, actualRealComplexJet (u i) x))
      (fun x => sphereJetDensity k (x, actualRealComplexJet v x)) l K := by
  have hj := SymmetricMahler.uniform_pair
    (V := ComplexEuclidean (k+1) →L[ℝ] ℂ)
    (W := ComplexEuclidean (k+1) →L[ℝ] (ComplexEuclidean (k+1) →L[ℝ] ℂ)) h1 h2
  have hid : TendstoUniformlyOn (fun (_ : I) (x : ComplexEuclidean (k+1)) => x) id l K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall (by intro i x hx; simpa using hε)
  exact SymmetricMahler.uniform_comp_of_compact hK (continuousOn_id.prodMk hv)
    (SymmetricMahler.uniform_pair hid hj) (continuous_sphereJetDensity k)

/-- A genuine area integral limit; continuity gives measurability, compactness
gives a bounded limit density, and uniform convergence supplies a common
integrable constant bound. No integral convergence is a hypothesis. -/
theorem sphereJetIntegral_tendsto {k : ℕ} {I : Type*} {l : Filter I}
    [l.IsCountablyGenerated]
    {u : I → ComplexEuclidean (k+1) → ℂ} {v : ComplexEuclidean (k+1) → ℂ}
    {K : Set (ComplexEuclidean (k+1))} (hK : IsCompact K)
    (hS : sphere (0 : ComplexEuclidean (k+1)) 1 ⊆ K)
    (hv : ContinuousOn (actualRealComplexJet v) K)
    (hu : ∀ᶠ i in l, ContinuousOn (actualRealComplexJet (u i)) K)
    (h1 : TendstoUniformlyOn (fun i => fderiv ℝ (u i)) (fderiv ℝ v) l K)
    (h2 : TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ (u i)))
      (fderiv ℝ (fderiv ℝ v)) l K) :
    Tendsto (fun i => ∫ z : sphere (0 : ComplexEuclidean (k+1)) 1,
      sphereJetDensity k ((z : ComplexEuclidean (k+1)), actualRealComplexJet (u i) z)
        ∂sphereArea (k+1)) l
      (𝓝 (∫ z : sphere (0 : ComplexEuclidean (k+1)) 1,
        sphereJetDensity k ((z : ComplexEuclidean (k+1)), actualRealComplexJet v z)
          ∂sphereArea (k+1))) := by
  let : IsFiniteMeasure (sphereArea (k+1)) := by unfold sphereArea; infer_instance
  have hc : ContinuousOn (fun x => sphereJetDensity k (x, actualRealComplexJet v x)) K :=
    (continuous_sphereJetDensity k).comp_continuousOn (continuousOn_id.prodMk hv)
  have huni := sphereDensity_tendstoUniformlyOn hK hv h1 h2
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  apply tendsto_integral_filter_of_norm_le_const
  · filter_upwards [hu] with i hi
    have hci : Continuous (fun z : sphere (0 : ComplexEuclidean (k+1)) 1 =>
        sphereJetDensity k ((z : ComplexEuclidean (k+1)), actualRealComplexJet (u i) z)) :=
      ((continuous_sphereJetDensity k).comp_continuousOn
        (continuousOn_id.prodMk hi)).comp_continuous continuous_subtype_val
          (fun z => hS z.property)
    exact hci.aestronglyMeasurable
  · refine ⟨C+1, ?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp huni 1 (by norm_num)] with i hi
    apply ae_of_all
    intro z
    have hb := hC z (hS z.property)
    have hd := hi z (hS z.property)
    have hh := dist_triangle
      (sphereJetDensity k ((z : ComplexEuclidean (k+1)), actualRealComplexJet (u i) z))
      (sphereJetDensity k ((z : ComplexEuclidean (k+1)), actualRealComplexJet v z)) 0
    simp only [dist_zero_right] at hh
    rw [dist_comm] at hd
    linarith
  · apply ae_of_all
    intro z
    exact huni.tendsto_at (hS z.property)

/-- The limit for actual d^c u wedge (dd^c u)^k, not a surrogate jet integral. -/
theorem unitSphereFlux_tendsto {k : ℕ} {I : Type*} {l : Filter I}
    [l.IsCountablyGenerated]
    {u : I → ComplexEuclidean (k+1) → ℂ} {v : ComplexEuclidean (k+1) → ℂ}
    {K : Set (ComplexEuclidean (k+1))} (hK : IsCompact K)
    (hS : sphere (0 : ComplexEuclidean (k+1)) 1 ⊆ K)
    (hv : ContinuousOn (actualRealComplexJet v) K)
    (hu : ∀ᶠ i in l, ContinuousOn (actualRealComplexJet (u i)) K)
    (hdv : ∀ x ∈ K, DifferentiableAt ℝ (fderiv ℝ v) x)
    (hdu : ∀ᶠ i in l, ∀ x ∈ K, DifferentiableAt ℝ (fderiv ℝ (u i)) x)
    (h1 : TendstoUniformlyOn (fun i => fderiv ℝ (u i)) (fderiv ℝ v) l K)
    (h2 : TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ (u i)))
      (fderiv ℝ (fderiv ℝ v)) l K) :
    Tendsto (fun i => unitSphereFlux k (u i)) l (𝓝 (unitSphereFlux k v)) := by
  have ht := sphereJetIntegral_tendsto hK hS hv hu h1 h2
  have he : (fun i => unitSphereFlux k (u i)) =ᶠ[l]
      (fun i => ∫ z : sphere (0 : ComplexEuclidean (k+1)) 1,
        sphereJetDensity k ((z : ComplexEuclidean (k+1)), actualRealComplexJet (u i) z)
          ∂sphereArea (k+1)) := by
    filter_upwards [hdu] with i hi
    apply integral_congr_ae
    apply ae_of_all
    intro z
    exact congrArg (sphereDensity k z) (boundaryForm_eq_jet (hi z (hS z.property)) k)
  have hev : unitSphereFlux k v =
      ∫ z : sphere (0 : ComplexEuclidean (k+1)) 1,
        sphereJetDensity k ((z : ComplexEuclidean (k+1)), actualRealComplexJet v z)
          ∂sphereArea (k+1) := by
    apply integral_congr_ae
    apply ae_of_all
    intro z
    exact congrArg (sphereDensity k z) (boundaryForm_eq_jet (hdv z (hS z.property)) k)
  rw [hev]
  exact ht.congr' he.symm

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.LogDilation -/
section
namespace OAI

open Complex MeasureTheory Metric Filter Set
open scoped Topology

namespace Mahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

lemma boundaryForm_congr {u v : E → ℂ} {x : E} (h : u =ᶠ[𝓝 x] v) (k : ℕ) :
    boundaryForm u k x = boundaryForm v k x := by
  have hf : oneForm (dcLinear u) =ᶠ[𝓝 x] oneForm (dcLinear v) := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    simp only [oneForm, dcLinear, hy]
  unfold boundaryForm extDeriv
  rw [hf.eq_of_nhds, hf.fderiv_eq]

/-- The rescaling epsilon^(-2m) tau(epsilon z), followed by log. -/
noncomputable def rescaledLog (τ : E → ℝ) (m : ℕ) (r : ℝ) (x : E) : ℂ :=
  (Real.log ((r^(2*m))⁻¹ * τ (r • x)) : ℂ)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
lemma rescaledLog_eventually [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {τ : E → ℝ} {r : ℝ} {x : E} (m : ℕ)
    (hr : 0 < r) (hτ : ContinuousAt τ (r • x)) (hp : 0 < τ (r • x)) :
    rescaledLog τ m r =ᶠ[𝓝 x]
      (fun y => (Real.log (τ (r • y)) : ℂ) - ((2*m : ℕ) : ℂ) * (Real.log r : ℂ)) := by
  have hc : ContinuousAt (fun y : E => τ (r • y)) x :=
    hτ.comp (realDilation r).continuous.continuousAt
  filter_upwards [hc.eventually (lt_mem_nhds hp)] with y hy
  unfold rescaledLog
  rw [Real.log_mul (inv_ne_zero (pow_ne_zero _ hr.ne')) hy.ne', Real.log_inv, Real.log_pow]
  push_cast
  ring

/-- Literal logarithmic rescaling pulls back d^c log tau and every dd^c
factor, with no extra scale or orientation sign. -/
theorem boundaryForm_rescaledLog {τ : E → ℝ} {r : ℝ} {x : E}
    (hr : 0 < r) (hτ : ContinuousAt τ (r • x)) (hp : 0 < τ (r • x))
    (hu : ContDiffAt ℝ 2 (fun y => (Real.log (τ y) : ℂ)) (r • x)) (m k : ℕ) :
    boundaryForm (rescaledLog τ m r) k x =
      (boundaryForm (fun y => (Real.log (τ y) : ℂ)) k (r • x)).compLinearMap
        (realDilation r).toLinearMap := by
  rw [boundaryForm_congr (rescaledLog_eventually m hr hτ hp) k]
  exact boundaryForm_dilation hu _ k

/-- Equality for actual Euclidean surface integrals, before taking a limit. -/
theorem smallSphereFlux_log_eq {k m : ℕ} {τ : ComplexEuclidean (k+1) → ℝ} {r : ℝ}
    (hr : 0 < r)
    (hτ : ∀ z : sphere (0 : ComplexEuclidean (k+1)) 1,
      ContinuousAt τ (r • (z : ComplexEuclidean (k+1))))
    (hp : ∀ z : sphere (0 : ComplexEuclidean (k+1)) 1,
      0 < τ (r • (z : ComplexEuclidean (k+1))))
    (hu : ∀ z : sphere (0 : ComplexEuclidean (k+1)) 1,
      ContDiffAt ℝ 2 (fun y => (Real.log (τ y) : ℂ)) (r • (z : ComplexEuclidean (k+1)))) :
    smallSphereFlux k (fun y => (Real.log (τ y) : ℂ)) r =
      unitSphereFlux k (rescaledLog τ m r) := by
  apply integral_congr_ae
  apply ae_of_all
  intro z
  dsimp only
  rw [boundaryForm_rescaledLog hr (hτ z) (hp z) (hu z) m k, boundaryForm_pullback_scale]
  unfold sphereDensity
  rw [wedge_smul_right]
  rfl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
lemma continuousOn_actualRealComplexJet [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {u : E → ℂ} {K : Set E}
    (hu : ∀ x ∈ K, ContDiffAt ℝ 2 u x) : ContinuousOn (actualRealComplexJet u) K := by
  intro x hx
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ u) x := (hu x hx).fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ u)) x := h1.fderiv_right (by norm_num)
  exact (h1.continuousAt.prodMk h2.continuousAt).continuousWithinAt

/-- A limit theorem whose analytic inputs are C^2 regularity
and uniform first/second log jets on a compact annulus (or any compact set
containing the sphere). Transport and integral convergence are conclusions. -/
theorem smallSphereFlux_log_tendsto {k m : ℕ} {τ : ComplexEuclidean (k+1) → ℝ}
    {v : ComplexEuclidean (k+1) → ℂ} {K : Set (ComplexEuclidean (k+1))}
    (hK : IsCompact K) (hS : sphere (0 : ComplexEuclidean (k+1)) 1 ⊆ K)
    (hv : ∀ x ∈ K, ContDiffAt ℝ 2 v x)
    (hu : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ContDiffAt ℝ 2 (rescaledLog τ m r) x)
    (hτ : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z : sphere (0 : ComplexEuclidean (k+1)) 1,
      ContinuousAt τ (r • (z : ComplexEuclidean (k+1))))
    (hp : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z : sphere (0 : ComplexEuclidean (k+1)) 1,
      0 < τ (r • (z : ComplexEuclidean (k+1))))
    (hlog : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z : sphere (0 : ComplexEuclidean (k+1)) 1,
      ContDiffAt ℝ 2 (fun y => (Real.log (τ y) : ℂ)) (r • (z : ComplexEuclidean (k+1))))
    (h1 : TendstoUniformlyOn (fun r => fderiv ℝ (rescaledLog τ m r))
      (fderiv ℝ v) (𝓝[>] 0) K)
    (h2 : TendstoUniformlyOn (fun r => fderiv ℝ (fderiv ℝ (rescaledLog τ m r)))
      (fderiv ℝ (fderiv ℝ v)) (𝓝[>] 0) K) :
    Tendsto (smallSphereFlux k (fun y => (Real.log (τ y) : ℂ))) (𝓝[>] 0)
      (𝓝 (unitSphereFlux k v)) := by
  have ht := unitSphereFlux_tendsto hK hS (continuousOn_actualRealComplexJet hv)
    (hu.mono (fun r hr => continuousOn_actualRealComplexJet hr))
    (fun x hx => ((hv x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    (hu.mono (fun r hr x hx => ((hr x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))) h1 h2
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin, hτ, hp, hlog] with r hr htr hpr hlr
  exact (smallSphereFlux_log_eq hr htr hpr hlr).symm

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SphereOrientation -/
section
namespace OAI

open Complex MeasureTheory Metric Set
open scoped Topology

namespace Mahler

/-- The coordinate frame used in the flux density is Euclidean orthonormal. -/
lemma interleavedBasis_orthonormal (n : ℕ) : Orthonormal ℝ (interleavedBasis (n := n)) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  obtain ⟨i,α,ha⟩ : ∃ i α, pairSlotEquiv n a = (i,α) := ⟨_,_,rfl⟩
  obtain ⟨j,β,hb⟩ : ∃ j β, pairSlotEquiv n b = (j,β) := ⟨_,_,rfl⟩
  have hab : a = b ↔ i = j ∧ α = β := by
    rw [← (pairSlotEquiv n).injective.eq_iff, ha, hb, Prod.mk.injEq]
  simp only [interleavedBasis, ha, hb]
  fin_cases α <;> fin_cases β <;> by_cases hij : i = j <;>
    simp [PiLp.inner_apply, Complex.inner, hab, hij, eq_comm, apply_ite]

lemma sphereFluxFrame_orthonormal (k : ℕ) : Orthonormal ℝ (sphereFluxFrame k) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  simpa [sphereFluxFrame, Function.comp_def] using
    (orthonormal_iff_ite.mp (interleavedBasis_orthonormal (k+1))
      (sphereFrameSlots k a) (sphereFrameSlots k b))

lemma sphereNormal_outward {n : ℕ} (z : sphere (0 : ComplexEuclidean n) 1) :
    sphereNormal (z : ComplexEuclidean n) (fun _ => (z : ComplexEuclidean n)) = 1 := by
  change (inner ℝ (z : ComplexEuclidean n) (z : ComplexEuclidean n) : ℂ) = 1
  have hz : ‖(z : ComplexEuclidean n)‖ = 1 := by simp
  rw [real_inner_self_eq_norm_sq, hz]
  norm_num

lemma sphereNormal_tangent {n : ℕ} (z : ComplexEuclidean n) (v : sphereTangent z) :
    sphereNormal z (fun _ => (v : ComplexEuclidean n)) = 0 := by
  change (inner ℝ z (v : ComplexEuclidean n) : ℂ) = 0
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property]
  rfl

lemma sphereDilation_surjective {n : ℕ} (r : ℝ) (hr : 0 < r) :
    Function.Surjective (sphereDilation (n := n) r hr) := by
  intro z
  have hz : ‖(z : ComplexEuclidean n)‖ = r := by simp
  let w : sphere (0 : ComplexEuclidean n) 1 := ⟨r⁻¹ • (z : ComplexEuclidean n), by
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hz, hr.ne']⟩
  refine ⟨w, ?_⟩
  apply Subtype.ext
  change r • (r⁻¹ • (z : ComplexEuclidean n)) = z
  simp [smul_smul, hr.ne']

lemma continuous_radiusFluxDensity {k : ℕ} {u : ComplexEuclidean (k+1) → ℂ} (r : ℝ)
    (hu : ∀ z : sphere (0 : ComplexEuclidean (k+1)) r,
      ContDiffAt ℝ 2 u (z : ComplexEuclidean (k+1))) :
    Continuous (fun z : sphere (0 : ComplexEuclidean (k+1)) r =>
      sphereDensity k (r⁻¹ • (z : ComplexEuclidean (k+1))) (boundaryForm u k z)) := by
  have hc : ContinuousOn (actualRealComplexJet u) (sphere (0 : ComplexEuclidean (k+1)) r) :=
    continuousOn_actualRealComplexJet (fun x hx => hu ⟨x,hx⟩)
  have hj : Continuous (fun z : sphere (0 : ComplexEuclidean (k+1)) r => actualRealComplexJet u z) :=
    hc.comp_continuous continuous_subtype_val (fun z => z.property)
  have hn : Continuous (fun z : sphere (0 : ComplexEuclidean (k+1)) r => r⁻¹ • (z : ComplexEuclidean (k+1))) :=
    (continuous_const : Continuous (fun _ : sphere (0 : ComplexEuclidean (k+1)) r => r⁻¹)).smul
      (continuous_subtype_val : Continuous (fun z : sphere (0 : ComplexEuclidean (k+1)) r => (z : ComplexEuclidean (k+1))))
  have ht := (continuous_sphereJetDensity k).comp (hn.prodMk hj)
  convert ht using 1
  funext z
  exact congrArg (sphereDensity k (r⁻¹ • (z : ComplexEuclidean (k+1))))
    (boundaryForm_eq_jet ((hu z).fderiv_right (m := 1) (by norm_num)
      |>.differentiableAt (by norm_num)) k)

/-- Flux on the radius-r sphere itself. For nonpositive radii we use zero;
this branch is irrelevant to the right-sided small-sphere limit. -/
noncomputable def radiusSphereFlux (k : ℕ) (u : ComplexEuclidean (k+1) → ℂ) (r : ℝ) : ℂ :=
  if hr : 0 < r then
    ∫ z : sphere (0 : ComplexEuclidean (k+1)) r,
      sphereDensity k (r⁻¹ • (z : ComplexEuclidean (k+1))) (boundaryForm u k z)
        ∂radiusSphereArea (k+1) r hr
  else 0

/-- No measurability premise is needed: C2 regularity supplies it. -/
theorem radiusSphereFlux_eq_small {k : ℕ} {u : ComplexEuclidean (k+1) → ℂ}
    (r : ℝ) (hr : 0 < r)
    (hu : ∀ z : sphere (0 : ComplexEuclidean (k+1)) r,
      ContDiffAt ℝ 2 u (z : ComplexEuclidean (k+1))) :
    radiusSphereFlux k u r = smallSphereFlux k u r := by
  rw [radiusSphereFlux, dite_eq_left hr]
  exact (smallSphereFlux_eq_radiusIntegral u r hr
    (continuous_radiusFluxDensity r hu).aestronglyMeasurable).symm

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SourceSphereLimit -/
section
namespace OAI

open Complex MeasureTheory Metric Filter Set
open scoped Topology

namespace Mahler

/-- A fixed closed annulus about the unit sphere. -/
noncomputable def sphereAnnulus (n : ℕ) : Set (ComplexEuclidean n) :=
  closedBall 0 2 ∩ {z | (1/2 : ℝ) ≤ ‖z‖}

lemma isCompact_sphereAnnulus (n : ℕ) : IsCompact (sphereAnnulus n) :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)

lemma sphere_subset_annulus (n : ℕ) : sphere (0 : ComplexEuclidean n) 1 ⊆ sphereAnnulus n := by
  intro z hz
  have hn : ‖z‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hz
  constructor <;> norm_num [mem_closedBall, dist_zero_right, hn]

lemma sphereAnnulus_ne_zero {n : ℕ} {z : ComplexEuclidean n} (hz : z ∈ sphereAnnulus n) : z ≠ 0 := by
  intro he
  have := hz.2
  norm_num [he] at this

/-- All regularity and positivity for small rescaled points follows from the
literal open-domain and isolated-zero hypotheses. -/
theorem MassHypotheses.eventually_sphereAnnulus_log_regular {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+1))} {f : Fin N → ComplexEuclidean (k+1) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+1)) ℂ} (h : MassHypotheses (k+1) N m U f G) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ sphereAnnulus (k+1),
      ContinuousAt (tau f) (r • z) ∧ 0 < tau f (r • z) ∧
      ContDiffAt ℝ 2 (logTau f) (r • z) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp h.open_domain 0 h.zero_mem
  have hd : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < δ/3 :=
    (eventually_lt_nhds (by linarith : (0 : ℝ) < δ/3)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hd] with r hr hdr
  intro z hz
  have hz2 : ‖z‖ ≤ 2 := by simpa [mem_closedBall, dist_zero_right] using hz.1
  have hmem : r • z ∈ U := by
    apply hball
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have hr0 : 0 < r := hr
    nlinarith [mul_nonneg hr0.le (sub_nonneg.mpr hz2)]
  have hnz : r • z ≠ 0 := smul_ne_zero hr.ne' (sphereAnnulus_ne_zero hz)
  have hp : 0 < tau f (r • z) := by
    apply tau_pos_of_component_ne_zero
    by_contra he
    push Not at he
    exact hnz ((h.isolated_zero _ hmem).mp he)
  have hf := fun j => (h.holomorphic j (r • z) hmem).differentiableAt (h.open_domain.mem_nhds hmem)
  have hc : ContinuousAt (tau f) (r • z) := by
    have hc := Complex.continuous_re.continuousAt.comp (differentiable_energy hf).continuousAt
    simpa only [Function.comp_def, energy_eq_tau, Complex.ofReal_re] using hc
  exact ⟨hc, hp, contDiffAt_logTau_of_open h.open_domain hmem h.holomorphic hp⟩

/-- C^2 regularity of the actual rescaled logarithm; no regularity premise is
added to MassHypotheses. -/
theorem MassHypotheses.eventually_rescaledLog_C2 {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+1))} {f : Fin N → ComplexEuclidean (k+1) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+1)) ℂ} (h : MassHypotheses (k+1) N m U f G) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ sphereAnnulus (k+1),
      ContDiffAt ℝ 2 (rescaledLog (tau f) m r) z := by
  filter_upwards [self_mem_nhdsWithin, h.eventually_sphereAnnulus_log_regular] with r hr hreg
  intro z hz
  obtain ⟨hc, hp, hl⟩ := hreg z hz
  have he := rescaledLog_eventually m hr hc hp
  have hs : ContDiffAt ℝ 2 (fun y => logTau f (r • y) - ((2*m : ℕ) : ℂ) * (Real.log r : ℂ)) z :=
    (hl.comp z (realDilation r).contDiff.contDiffAt).sub contDiffAt_const
  exact hs.congr_of_eventuallyEq he

theorem MassHypotheses.actual_small_sphere_limit {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+1))} {f : Fin N → ComplexEuclidean (k+1) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+1)) ℂ} (h : MassHypotheses (k+1) N m U f G)
    (h1 : TendstoUniformlyOn (fun r => fderiv ℝ (rescaledLog (tau f) m r))
      (fderiv ℝ (logTau (polynomialMap G))) (𝓝[>] 0) (sphereAnnulus (k+1)))
    (h2 : TendstoUniformlyOn (fun r => fderiv ℝ (fderiv ℝ (rescaledLog (tau f) m r)))
      (fderiv ℝ (fderiv ℝ (logTau (polynomialMap G)))) (𝓝[>] 0) (sphereAnnulus (k+1))) :
    Tendsto (smallSphereFlux k (logTau f)) (𝓝[>] 0)
      (𝓝 (unitSphereFlux k (logTau (polynomialMap G)))) := by
  have hg : ∀ z ∈ sphereAnnulus (k+1), ContDiffAt ℝ 2 (logTau (polynomialMap G)) z := by
    intro z hz
    apply contDiffAt_logTau_of_open isOpen_univ (mem_univ z)
      (fun j => (polynomialMap_differentiable G j).differentiableOn)
    exact tau_pos_of_component_ne_zero (h.leading_nonzero z (sphereAnnulus_ne_zero hz))
  have hc := h.eventually_sphereAnnulus_log_regular
  apply smallSphereFlux_log_tendsto (isCompact_sphereAnnulus (k+1)) (sphere_subset_annulus (k+1))
    hg h.eventually_rescaledLog_C2
  · exact hc.mono (fun r hr z => (hr z (sphere_subset_annulus _ z.property)).1)
  · exact hc.mono (fun r hr z => (hr z (sphere_subset_annulus _ z.property)).2.1)
  · exact hc.mono (fun r hr z => (hr z (sphere_subset_annulus _ z.property)).2.2)
  · exact h1
  · exact h2

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.LogJet -/
section
namespace OAI

open Set Filter ContinuousLinearMap
open scoped Topology
namespace SymmetricMahler
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [normedSpaceComplexE : NormedSpace ℂ E] [NormedSpace ℝ E]
    [isScalarTowerRealComplexE : IsScalarTower ℝ ℂ E]

/-- Real or imaginary projection of a complex first derivative. -/
def projectD (p : ℂ →L[ℝ] ℝ) : (E →L[ℂ] ℂ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (compL ℝ E ℂ ℝ p).comp (restrictScalarsL ℂ E ℂ ℝ ℝ)

/-- Explicit restriction in both arguments of a nested complex derivative. -/
def projectD2 (p : ℂ →L[ℝ] ℝ) (B : E →L[ℂ] (E →L[ℂ] ℂ)) :
    E →L[ℝ] (E →L[ℝ] ℝ) := (projectD p).comp (B.restrictScalars ℝ)

lemma hasFDerivAt_project {f : E → ℂ} {A : E →L[ℂ] ℂ} {x : E}
    (hf : HasFDerivAt f A x) (p : ℂ →L[ℝ] ℝ) :
    HasFDerivAt (fun y => p (f y)) (projectD p A) x :=
  p.hasFDerivAt.comp x (hf.restrictScalars ℝ)

lemma hasFDerivAt_projectD {a : E → (E →L[ℂ] ℂ)}
    {B : E →L[ℂ] (E →L[ℂ] ℂ)} {x : E}
    (ha : HasFDerivAt a B x) (p : ℂ →L[ℝ] ℝ) :
    HasFDerivAt (fun y => projectD p (a y)) (projectD2 p B) x :=
  (projectD p).hasFDerivAt.comp x (ha.restrictScalars ℝ)

/-- The square and its first two derivatives, with the second derivative
as an iterated continuous real linear map. -/
def squareD (v : ℝ) (A : E →L[ℝ] ℝ) := (2*v) • A

def squareD2 (v : ℝ) (A : E →L[ℝ] ℝ) (B : E →L[ℝ] (E →L[ℝ] ℝ)) :=
  (2*v) • B + ((2 : ℝ) • A).smulRight A

omit normedSpaceComplexE isScalarTowerRealComplexE in
lemma hasFDerivAt_square [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {f : E → ℝ} {a : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f a x) : HasFDerivAt (fun y => (f y)^2) (squareD (f x) a) x := by
  simpa only [squareD, pow_two, two_mul, add_smul, Pi.mul_apply] using hf.fun_mul hf

omit normedSpaceComplexE isScalarTowerRealComplexE in
lemma hasFDerivAt_squareD [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {f : E → ℝ} {a : E → (E →L[ℝ] ℝ)}
    {b : E →L[ℝ] (E →L[ℝ] ℝ)} {x : E}
    (hf : HasFDerivAt f (a x) x) (ha : HasFDerivAt a b x) :
    HasFDerivAt (fun y => squareD (f y) (a y)) (squareD2 (f x) (a x) b) x := by
  simpa only [squareD, squareD2, Pi.smul_apply] using (hf.const_mul 2).fun_smul ha

end
end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.NormedSmulRight -/
section
namespace OAI.SymmetricMahler

open ContinuousLinearMap

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Rank-one multiplication on the operator-norm dual of a real normed space. -/
noncomputable def normedSmulRightL : (E →L[ℝ] ℝ) →L[ℝ] F →L[ℝ] E →L[ℝ] F := by
  let a : (E →L[ℝ] ℝ) →ₗ[ℝ] F →ₗ[ℝ] E →L[ℝ] F :=
    { toFun := fun c => c.smulRightₗ (T := ℝ)
      map_add' := fun c d => by
        ext v w
        simp [smulRightₗ, add_smul]
      map_smul' := fun c v => by
        ext z w
        simp [smulRightₗ, smul_smul] }
  refine a.mkContinuous₂ 1 fun c v => ?_
  change ‖c.smulRight v‖ ≤ 1 * ‖c‖ * ‖v‖
  rw [one_mul]
  apply opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro x
  rw [smulRight_apply, norm_smul]
  calc
    _ ≤ (‖c‖ * ‖x‖) * ‖v‖ := mul_le_mul_of_nonneg_right (c.le_opNorm x) (norm_nonneg _)
    _ = _ := by ac_rfl

end OAI.SymmetricMahler
end

/- Upstream module: OAI.Analysis.Mahler.NormSquareJet -/
section
namespace OAI

open Set Filter ContinuousLinearMap
open scoped Topology
namespace SymmetricMahler
noncomputable section
variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [Fintype J]

abbrev ComplexTwoJet (E J : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  (J → ℂ) × (J → E →L[ℂ] ℂ) × (J → E →L[ℂ] (E →L[ℂ] ℂ))

def sumNormSq (v : J → ℂ) : ℝ := ∑ j, Complex.normSq (v j)

def sumNormSqD (v : J → ℂ) (A : J → E →L[ℂ] ℂ) : E →L[ℝ] ℝ :=
  ∑ j, (squareD (v j).re (projectD Complex.reCLM (A j)) +
    squareD (v j).im (projectD Complex.imCLM (A j)))

def sumNormSqD2 (v : J → ℂ) (A : J → E →L[ℂ] ℂ)
    (B : J → E →L[ℂ] (E →L[ℂ] ℂ)) : E →L[ℝ] (E →L[ℝ] ℝ) :=
  ∑ j, (squareD2 (v j).re (projectD Complex.reCLM (A j)) (projectD2 Complex.reCLM (B j)) +
    squareD2 (v j).im (projectD Complex.imCLM (A j)) (projectD2 Complex.imCLM (B j)))

lemma continuous_sumNormSq : Continuous (sumNormSq : (J → ℂ) → ℝ) := by
  unfold sumNormSq
  exact continuous_finsetSum _ (fun j _ => Complex.continuous_normSq.comp (continuous_apply j))

lemma continuous_sumNormSqD :
    Continuous (fun q : ComplexTwoJet E J => sumNormSqD q.1 q.2.1) := by
  apply continuous_finsetSum
  intro j _
  have hv : Continuous (fun q : ComplexTwoJet E J => q.1 j) :=
    (continuous_apply j).comp continuous_fst
  have ha : Continuous (fun q : ComplexTwoJet E J => q.2.1 j) :=
    (continuous_apply j).comp (continuous_fst.comp continuous_snd)
  exact ((continuous_const.mul (Complex.continuous_re.comp hv)).smul
    ((projectD Complex.reCLM).continuous.comp ha)).add
    ((continuous_const.mul (Complex.continuous_im.comp hv)).smul
    ((projectD Complex.imCLM).continuous.comp ha))

lemma continuous_sumNormSqD2 :
    Continuous (fun q : ComplexTwoJet E J => sumNormSqD2 q.1 q.2.1 q.2.2) := by
  have : ContinuousAdd (E →L[ℝ] (E →L[ℝ] ℝ)) :=
    (inferInstance : IsTopologicalAddGroup (E →L[ℝ] (E →L[ℝ] ℝ))).toContinuousAdd
  unfold sumNormSqD2
  apply continuous_finsetSum
  intro j _
  have hv : Continuous (fun q : ComplexTwoJet E J => q.1 j) :=
    (continuous_apply j).comp continuous_fst
  have ha : Continuous (fun q : ComplexTwoJet E J => q.2.1 j) :=
    (continuous_apply j).comp (continuous_fst.comp continuous_snd)
  have hb : Continuous (fun q : ComplexTwoJet E J => q.2.2 j) :=
    (continuous_apply j).comp (continuous_snd.comp continuous_snd)
  have hp (p : ℂ →L[ℝ] ℝ) : Continuous (fun q : ComplexTwoJet E J =>
      squareD2 (p (q.1 j)) (projectD p (q.2.1 j)) (projectD2 p (q.2.2 j))) := by
    have hpa := (projectD p).continuous.comp ha
    have hpb := (compL ℝ E (E →L[ℂ] ℂ) (E →L[ℝ] ℝ) (projectD p)).continuous.comp
      ((restrictScalarsL ℂ E (E →L[ℂ] ℂ) ℝ ℝ).continuous.comp hb)
    exact ((continuous_const.mul (p.continuous.comp hv)).smul hpb).add
      (((normedSmulRightL E (E →L[ℝ] ℝ)).continuous.comp
        ((continuous_const (y := (2 : ℝ))).smul hpa)).clm_apply hpa)
  exact (hp Complex.reCLM).add (hp Complex.imCLM)

lemma hasFDerivAt_sumNormSq {f : J → E → ℂ} {a : J → E →L[ℂ] ℂ} {x : E}
    (hf : ∀ j, HasFDerivAt (f j) (a j) x) :
    HasFDerivAt (fun y => sumNormSq (fun j => f j y))
      (sumNormSqD (fun j => f j x) a) x := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
    (hasFDerivAt_square (hasFDerivAt_project (hf j) Complex.reCLM)).fun_add
      (hasFDerivAt_square (hasFDerivAt_project (hf j) Complex.imCLM)))
  simpa [sumNormSq, sumNormSqD, Complex.normSq_apply, pow_two] using h

lemma hasFDerivAt_sumNormSqD {f : J → E → ℂ} {a : J → E → (E →L[ℂ] ℂ)}
    {b : J → E →L[ℂ] (E →L[ℂ] ℂ)} {x : E}
    (hf : ∀ j, HasFDerivAt (f j) (a j x) x)
    (ha : ∀ j, HasFDerivAt (a j) (b j) x) :
    HasFDerivAt (fun y => sumNormSqD (fun j => f j y) (fun j => a j y))
      (sumNormSqD2 (fun j => f j x) (fun j => a j x) b) x := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
    (hasFDerivAt_squareD (hasFDerivAt_project (hf j) Complex.reCLM)
      (hasFDerivAt_projectD (ha j) Complex.reCLM)).fun_add
    (hasFDerivAt_squareD (hasFDerivAt_project (hf j) Complex.imCLM)
      (hasFDerivAt_projectD (ha j) Complex.imCLM)))
  simpa [sumNormSqD, sumNormSqD2] using h

end
end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.LogScalarJet -/
section
namespace OAI

open Set Filter ContinuousLinearMap
open scoped Topology

namespace SymmetricMahler
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def logD (t : ℝ) (A : E →L[ℝ] ℝ) := t⁻¹ • A

def logD2 (t : ℝ) (A : E →L[ℝ] ℝ) (B : E →L[ℝ] (E →L[ℝ] ℝ)) :=
  t⁻¹ • B + (-(t^2)⁻¹ • A).smulRight A

lemma hasFDerivAt_logD {f : E → ℝ} {a : E → (E →L[ℝ] ℝ)}
    {b : E →L[ℝ] (E →L[ℝ] ℝ)} {x : E}
    (hf : HasFDerivAt f (a x) x) (ha : HasFDerivAt a b x) (hx : f x ≠ 0) :
    HasFDerivAt (fun y => logD (f y) (a y)) (logD2 (f x) (a x) b) x := by
  exact ((hasDerivAt_inv hx).comp_hasFDerivAt x hf).fun_smul ha

/-- Actual nested real derivative, from the local derivative field and the
inverse/product rule. Positivity is used locally, not assumed as a log jet. -/
lemma fderiv_log_twice {f : E → ℝ} {a : E → (E →L[ℝ] ℝ)}
    {b : E →L[ℝ] (E →L[ℝ] ℝ)} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, HasFDerivAt f (a y) y)
    (ha : HasFDerivAt a b x) (hx : f x ≠ 0) :
    fderiv ℝ (fderiv ℝ (fun y => Real.log (f y))) x = logD2 (f x) (a x) b := by
  have hfx := hf.self_of_nhds
  have he : (fun y => logD (f y) (a y)) =ᶠ[𝓝 x]
      fderiv ℝ (fun y => Real.log (f y)) := by
    filter_upwards [hf, hfx.continuousAt.eventually_ne hx] with y hy hne
    exact (hy.log hne).fderiv.symm
  exact ((hasFDerivAt_logD hfx ha hx).congr_of_eventuallyEq he.symm).fderiv

/-- Uniform convergence of the explicit logarithmic jets. The positive
cutoff makes each algebraic operation globally continuous; it agrees with
the actual formula on the limit and eventually on the entire compact set. -/
theorem uniform_log_jets [FiniteDimensional ℝ E]
    {I X : Type*} [TopologicalSpace X] {K : Set X} {l : Filter I}
    {u : I → X → ℝ} {a : I → X → (E →L[ℝ] ℝ)}
    {b : I → X → (E →L[ℝ] (E →L[ℝ] ℝ))}
    {t : X → ℝ} {A : X → (E →L[ℝ] ℝ)} {B : X → (E →L[ℝ] (E →L[ℝ] ℝ))}
    (hK : IsCompact K) (ht : ContinuousOn t K) (hA : ContinuousOn A K)
    (hB : ContinuousOn B K) (hp : ∀ x ∈ K, 0 < t x)
    (hu : TendstoUniformlyOn u t l K) (ha : TendstoUniformlyOn a A l K)
    (hb : TendstoUniformlyOn b B l K) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, ∀ x ∈ K, c ≤ u i x) ∧
    TendstoUniformlyOn (fun i x => Real.log (u i x)) (fun x => Real.log (t x)) l K ∧
    TendstoUniformlyOn (fun i x => logD (u i x) (a i x))
      (fun x => logD (t x) (A x)) l K ∧
    TendstoUniformlyOn (fun i x => logD2 (u i x) (a i x) (b i x))
      (fun x => logD2 (t x) (A x) (B x)) l K := by
  obtain ⟨c, hc, htc, huc⟩ := eventually_uniform_pos hK ht hp hu
  have htc' : ∀ x ∈ K, c ≤ t x := fun x hx => by linarith [htc x hx]
  have hab : TendstoUniformlyOn (fun i x => (a i x, b i x))
      (fun x => (A x, B x)) l K := uniform_pair ha hb
  have hq : TendstoUniformlyOn (fun i x => (u i x, a i x, b i x))
      (fun x => (t x, A x, B x)) l K := uniform_pair hu hab
  have hcont := ht.prodMk (hA.prodMk hB)
  have hg0 : Continuous (fun r : ℝ => Real.log (max c r)) := by
    apply Continuous.log (continuous_const.max continuous_id)
    intro r
    exact ne_of_gt (lt_of_lt_of_le hc (le_max_left _ _))
  have h0 := uniform_comp_of_compact hK ht hu hg0
  have hg1 : Continuous (fun q : ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] ℝ)) =>
      logD (max c q.1) q.2.1) := by
    have hv : Continuous (fun q : ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] ℝ)) => max c q.1) :=
      continuous_const.max continuous_fst
    exact (hv.inv₀ (fun q => ne_of_gt (lt_of_lt_of_le hc (le_max_left _ _)))).smul
      (continuous_fst.comp continuous_snd)
  have hg2 : Continuous (fun q : ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] ℝ)) =>
      logD2 (max c q.1) q.2.1 q.2.2) := by
    have : ContinuousAdd (E →L[ℝ] (E →L[ℝ] ℝ)) :=
      (inferInstance : IsTopologicalAddGroup (E →L[ℝ] (E →L[ℝ] ℝ))).toContinuousAdd
    have hv : Continuous (fun q : ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] ℝ)) => max c q.1) :=
      continuous_const.max continuous_fst
    have hn (q : ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] ℝ))) : max c q.1 ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le hc (le_max_left _ _))
    have hpa : Continuous (fun q : ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] ℝ)) => q.2.1) :=
      continuous_fst.comp continuous_snd
    have hpb : Continuous (fun q : ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] ℝ)) => q.2.2) :=
      continuous_snd.comp continuous_snd
    exact ((hv.inv₀ hn).smul hpb).add
      (((normedSmulRightL E (E →L[ℝ] ℝ)).continuous.comp
        ((((hv.pow 2).inv₀ (fun q => pow_ne_zero _ (hn q))).neg).smul hpa)).clm_apply hpa)
  have h1 := uniform_comp_of_compact (E := ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] ℝ))) (H := E →L[ℝ] ℝ) hK hcont hq hg1
  have h2 := uniform_comp_of_compact (E := ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] ℝ))) (H := E →L[ℝ] (E →L[ℝ] ℝ)) hK hcont hq hg2
  refine ⟨⟨c, hc, huc⟩, ?_, ?_, ?_⟩
  · apply (h0.congr_right (fun x hx => by rw [max_eq_right (htc' x hx)])).congr
    filter_upwards [huc] with i hi
    intro x hx
    simp only [max_eq_right (hi x hx)]
  · apply (h1.congr_right (fun x hx => by simp only [max_eq_right (htc' x hx)])).congr
    filter_upwards [huc] with i hi
    intro x hx
    dsimp only
    simp only [max_eq_right (hi x hx)]
  · apply (h2.congr_right (fun x hx => by simp only [max_eq_right (htc' x hx)])).congr
    filter_upwards [huc] with i hi
    intro x hx
    dsimp only
    simp only [max_eq_right (hi x hx)]

end
end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.LogNormSquare -/
section
namespace OAI

open Set Filter ContinuousLinearMap
open scoped Topology

namespace SymmetricMahler
noncomputable section
variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [normedSpaceRealE : NormedSpace ℝ E]
    [isScalarTowerRealComplexE : IsScalarTower ℝ ℂ E] [fintypeJ : Fintype J]

def actualComplexTwoJet (f : J → E → ℂ) (x : E) : ComplexTwoJet E J :=
  ((fun j => f j x), (fun j => fderiv ℂ (f j) x),
    (fun j => fderiv ℂ (fderiv ℂ (f j)) x))

lemma C2_log_normSq_derivatives {U : Set E} (hU : IsOpen U)
    {f : J → E → ℂ} (hf : ∀ j, ContDiffOn ℂ 2 (f j) U)
    {x : E} (hx : x ∈ U) (hp : sumNormSq (fun j => f j x) ≠ 0) :
    fderiv ℝ (fun y => Real.log (sumNormSq (fun j => f j y))) x =
      logD (sumNormSq (fun j => f j x))
        (sumNormSqD (fun j => f j x) (fun j => fderiv ℂ (f j) x)) ∧
    fderiv ℝ (fderiv ℝ (fun y => Real.log (sumNormSq (fun j => f j y)))) x =
      logD2 (sumNormSq (fun j => f j x))
        (sumNormSqD (fun j => f j x) (fun j => fderiv ℂ (f j) x))
        (sumNormSqD2 (fun j => f j x) (fun j => fderiv ℂ (f j) x)
          (fun j => fderiv ℂ (fderiv ℂ (f j)) x)) := by
  have hd (j) := (hf j).differentiableOn (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hv (y) (hy : y ∈ U) (j) := ((hd j y hy).differentiableAt (hU.mem_nhds hy)).hasFDerivAt
  refine ⟨(hasFDerivAt_sumNormSq (hv x hx) |>.log hp).fderiv, ?_⟩
  apply fderiv_log_twice
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact hasFDerivAt_sumNormSq (hv y hy)
  · exact hasFDerivAt_sumNormSqD (hv x hx)
      (fun j => ((((hf j).fderiv_of_isOpen (m := 1) hU (by norm_num)).differentiableOn
        (by norm_num : (1 : WithTop ℕ∞) ≠ 0) x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt)
  · exact hp

omit normedSpaceRealE isScalarTowerRealComplexE fintypeJ in
lemma continuousOn_actualComplexTwoJet [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [Fintype J] {U : Set E} (hU : IsOpen U) {f : J → E → ℂ}
    (hf : ∀ j, ContDiffOn ℂ 2 (f j) U) :
    ContinuousOn (actualComplexTwoJet f) U := by
  exact (continuousOn_pi.mpr (fun j => (hf j).continuousOn)).prodMk
    ((continuousOn_pi.mpr (fun j => (hf j).continuousOn_fderiv_of_isOpen hU (by norm_num))).prodMk
      (continuousOn_pi.mpr (fun j =>
        ((hf j).fderiv_of_isOpen (m := 1) hU (by norm_num)).continuousOn_fderiv_of_isOpen
          hU (by norm_num))))

omit normedSpaceRealE isScalarTowerRealComplexE in
lemma uniform_actualComplexTwoJet [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {I : Type*} {l : Filter I} {K : Set E}
    {f : I → J → E → ℂ} {g : J → E → ℂ}
    (h0 : ∀ j, TendstoUniformlyOn (fun i => f i j) (g j) l K)
    (h1 : ∀ j, TendstoUniformlyOn (fun i => fderiv ℂ (f i j)) (fderiv ℂ (g j)) l K)
    (h2 : ∀ j, TendstoUniformlyOn (fun i => fderiv ℂ (fderiv ℂ (f i j)))
      (fderiv ℂ (fderiv ℂ (g j))) l K) :
    TendstoUniformlyOn (fun i => actualComplexTwoJet (f i)) (actualComplexTwoJet g) l K := by
  have v0 := uniform_finite_pi (V := ℂ) h0
  have v1 := uniform_finite_pi (V := E →L[ℂ] ℂ) h1
  have v2 := uniform_finite_pi (V := E →L[ℂ] (E →L[ℂ] ℂ)) h2
  have v12 := uniform_pair v1 v2
  exact uniform_pair v0 v12

set_option maxHeartbeats 800000 in
/-- The analytic composition passage in the fixed-annulus argument.
Every convergence hypothesis concerns the original complex functions and
their actual complex derivatives. Every derivative in the conclusion is
an actual real Fréchet derivative of the logarithm of the finite norm sum. -/
theorem uniform_C2_log_sumNormSq [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
    {I : Type*} {l : Filter I} {K U : Set E} {f : I → J → E → ℂ} {g : J → E → ℂ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hg : ∀ j, ContDiffOn ℂ 2 (g j) U)
    (hf : ∀ᶠ i in l, ∀ j, ContDiffOn ℂ 2 (f i j) U)
    (hp : ∀ x ∈ K, 0 < ∑ j, Complex.normSq (g j x))
    (h0 : ∀ j, TendstoUniformlyOn (fun i => f i j) (g j) l K)
    (h1 : ∀ j, TendstoUniformlyOn (fun i => fderiv ℂ (f i j)) (fderiv ℂ (g j)) l K)
    (h2 : ∀ j, TendstoUniformlyOn (fun i => fderiv ℂ (fderiv ℂ (f i j)))
      (fderiv ℂ (fderiv ℂ (g j))) l K) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, ∀ x ∈ K, c ≤ ∑ j, Complex.normSq (f i j x)) ∧
    TendstoUniformlyOn (fun i x => Real.log (∑ j, Complex.normSq (f i j x)))
      (fun x => Real.log (∑ j, Complex.normSq (g j x))) l K ∧
    TendstoUniformlyOn
      (fun i => fderiv ℝ (fun x => Real.log (∑ j, Complex.normSq (f i j x))))
      (fderiv ℝ (fun x => Real.log (∑ j, Complex.normSq (g j x)))) l K ∧
    TendstoUniformlyOn
      (fun i => fderiv ℝ (fderiv ℝ (fun x => Real.log (∑ j, Complex.normSq (f i j x)))))
      (fderiv ℝ (fderiv ℝ (fun x => Real.log (∑ j, Complex.normSq (g j x))))) l K := by
  let : ProperSpace (ComplexTwoJet E J) := FiniteDimensional.proper ℂ (ComplexTwoJet E J)
  have hq := uniform_actualComplexTwoJet h0 h1 h2
  have hqc := (continuousOn_actualComplexTwoJet hU hg).mono hKU
  have c0 : Continuous (fun q : ComplexTwoJet E J => sumNormSq q.1) :=
    continuous_sumNormSq.comp continuous_fst
  have c1 := continuous_sumNormSqD (E := E) (J := J)
  have c2 := continuous_sumNormSqD2 (E := E) (J := J)
  have u0 := uniform_comp_of_compact (E := ComplexTwoJet E J) (H := ℝ) hK hqc hq c0
  have u1 := uniform_comp_of_compact (E := ComplexTwoJet E J) (H := E →L[ℝ] ℝ) hK hqc hq c1
  have u2 := uniform_comp_of_compact (E := ComplexTwoJet E J) (H := E →L[ℝ] (E →L[ℝ] ℝ)) hK hqc hq c2
  obtain ⟨⟨c, hc, hpos⟩, v0, v1, v2⟩ := uniform_log_jets hK
    (c0.comp_continuousOn hqc) (c1.comp_continuousOn hqc) (c2.comp_continuousOn hqc) hp u0 u1 u2
  have eg1 : ∀ x ∈ K,
      logD (sumNormSq (fun j => g j x))
        (sumNormSqD (fun j => g j x) (fun j => fderiv ℂ (g j) x)) =
      fderiv ℝ (fun y => Real.log (∑ j, Complex.normSq (g j y))) x := by
    intro x hx
    exact (C2_log_normSq_derivatives hU hg (hKU hx) (ne_of_gt (hp x hx))).1.symm
  have eg2 : ∀ x ∈ K,
      logD2 (sumNormSq (fun j => g j x))
        (sumNormSqD (fun j => g j x) (fun j => fderiv ℂ (g j) x))
        (sumNormSqD2 (fun j => g j x) (fun j => fderiv ℂ (g j) x)
          (fun j => fderiv ℂ (fderiv ℂ (g j)) x)) =
      fderiv ℝ (fderiv ℝ (fun y => Real.log (∑ j, Complex.normSq (g j y)))) x := by
    intro x hx
    exact (C2_log_normSq_derivatives hU hg (hKU hx) (ne_of_gt (hp x hx))).2.symm
  refine ⟨⟨c, hc, hpos⟩, v0, ?_, ?_⟩
  · apply (v1.congr_right eg1).congr
    filter_upwards [hf, hpos] with i hi hpi
    intro x hx
    exact (C2_log_normSq_derivatives hU hi (hKU hx)
      (ne_of_gt (lt_of_lt_of_le hc (hpi x hx)))).1.symm
  · apply (v2.congr_right eg2).congr
    filter_upwards [hf, hpos] with i hi hpi
    intro x hx
    exact (C2_log_normSq_derivatives hU hi (hKU hx)
      (ne_of_gt (lt_of_lt_of_le hc (hpi x hx)))).2.symm

end
end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.HolomorphicLogC2 -/
section
namespace OAI

open Set Filter Metric
open scoped Topology
namespace SymmetricMahler
noncomputable section
variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [Fintype J]

theorem uniform_C2_log_sumNormSq_of_holomorphic [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
    {I : Type*} {l : Filter I} {K U : Set E} {f : I → J → E → ℂ} {g : J → E → ℂ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hg : ∀ j, DifferentiableOn ℂ (g j) U)
    (hf : ∀ᶠ i in l, ∀ j, DifferentiableOn ℂ (f i j) U)
    (hp : ∀ x ∈ K, 0 < ∑ j, Complex.normSq (g j x))
    (h0 : ∀ j, TendstoUniformlyOn (fun i => f i j) (g j) l K)
    (h1 : ∀ j, TendstoUniformlyOn (fun i => fderiv ℂ (f i j)) (fderiv ℂ (g j)) l K)
    (h2 : ∀ j, TendstoUniformlyOn (fun i => fderiv ℂ (fderiv ℂ (f i j)))
      (fderiv ℂ (fderiv ℂ (g j))) l K) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, ∀ x ∈ K, c ≤ ∑ j, Complex.normSq (f i j x)) ∧
    TendstoUniformlyOn (fun i x => Real.log (∑ j, Complex.normSq (f i j x)))
      (fun x => Real.log (∑ j, Complex.normSq (g j x))) l K ∧
    TendstoUniformlyOn
      (fun i => fderiv ℝ (fun x => Real.log (∑ j, Complex.normSq (f i j x))))
      (fderiv ℝ (fun x => Real.log (∑ j, Complex.normSq (g j x)))) l K ∧
    TendstoUniformlyOn
      (fun i => fderiv ℝ (fderiv ℝ (fun x => Real.log (∑ j, Complex.normSq (f i j x)))))
      (fderiv ℝ (fderiv ℝ (fun x => Real.log (∑ j, Complex.normSq (g j x))))) l K := by
  apply uniform_C2_log_sumNormSq hK hU hKU
    (fun j => Mahler.contDiffOn_nat_of_differentiableOn_open hU 2 (hg j))
    (hf.mono (fun i hi j => Mahler.contDiffOn_nat_of_differentiableOn_open hU 2 (hi j)))
    hp h0 h1 h2

/-- A fixed closed annulus containing the unit sphere in its interior. -/
def logCompactAnnulus (n : ℕ) : Set (EuclideanSpace ℂ (Fin n)) :=
  closedBall 0 2 \ ball 0 (1/2)

lemma isCompact_logCompactAnnulus (n : ℕ) : IsCompact (logCompactAnnulus n) :=
  (isCompact_closedBall _ _).diff isOpen_ball

lemma logCompactAnnulus_subset_ball (n : ℕ) :
    logCompactAnnulus n ⊆ ball 0 4 :=
  sdiff_subset.trans (closedBall_subset_ball (by norm_num : (2 : ℝ) < 4))

lemma logCompactAnnulus_ne_zero {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ logCompactAnnulus n) : z ≠ 0 := by
  intro he
  exact hz.2 (he ▸ mem_ball_self (by norm_num : (0 : ℝ) < 1/2))

end
end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.RescalingEstimates -/
section
namespace OAI

namespace MahlerRescaling
open Set Metric Filter Asymptotics
open scoped Topology

section Schwarz
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A centered Schwarz bound with a uniform bound on values. -/
lemma fderiv_bound_of_ball_bound {f : E → F} {x : E} {R r C : ℝ}
    (hr : 0 < r) (hx : ‖x‖ + r ≤ R)
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hbound : ∀ z ∈ ball (0 : E) R, ‖f z‖ ≤ C) :
    ‖fderiv ℂ f x‖ ≤ 2*C/r := by
  have hsub : ball x r ⊆ ball (0 : E) R := by
    intro z hz
    have htri := norm_add_le (z-x) x
    have hdist : ‖z-x‖ < r := by simpa only [mem_ball,dist_eq_norm] using hz
    rw [sub_add_cancel] at htri
    rw [mem_ball,dist_zero_right]
    linarith
  have hxin : x ∈ ball (0 : E) R := hsub (mem_ball_self hr)
  apply Complex.norm_fderiv_le_div_of_mapsTo_ball (hf.mono hsub) _ hr
  intro z hz
  rw [mem_closedBall,dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [hbound z (hsub hz),hbound x hxin])

/-- Two nested Schwarz estimates give uniform first and second derivative
bounds on a fixed neighborhood of the unit sphere. -/
theorem two_derivative_bounds {f : E → F} {C : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 4))
    (hf' : DifferentiableOn ℂ (fderiv ℂ f) (ball 0 4))
    (hbound : ∀ z ∈ ball (0 : E) 4, ‖f z‖ ≤ C) :
    ∀ z ∈ closedBall (0 : E) 2,
      ‖f z‖ ≤ C ∧ ‖fderiv ℂ f z‖ ≤ 2*C ∧
        ‖fderiv ℂ (fderiv ℂ f) z‖ ≤ 4*C := by
  have hfirst : ∀ z ∈ ball (0 : E) 3, ‖fderiv ℂ f z‖ ≤ 2*C := by
    intro z hz
    have hz' : ‖z‖ < 3 := by simpa only [mem_ball,dist_zero_right] using hz
    simpa only [div_one] using fderiv_bound_of_ball_bound (r := 1) (by norm_num)
      (by linarith : ‖z‖+1 ≤ 4) hf hbound
  intro z hz
  have hz' : ‖z‖ ≤ 2 := by simpa only [mem_closedBall,dist_zero_right] using hz
  have hz3 : z ∈ ball (0 : E) 3 := by rw [mem_ball,dist_zero_right]; linarith
  refine ⟨hbound z (ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) hz3),hfirst z hz3,?_⟩
  have h := fderiv_bound_of_ball_bound (f := fderiv ℂ f) (r := 1) (by norm_num)
    (by linarith : ‖z‖+1 ≤ 3) (hf'.mono (ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4))) hfirst
  nlinarith
end Schwarz

section Remainder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The punctured Taylor estimate yields a uniform O(epsilon) bound after
rescaling on any prescribed bounded ball. This includes the center. -/
theorem rescaled_remainder_bound {f : E → F} {m : ℕ} (hf0 : f 0 = 0)
    (hf : f =O[𝓝[≠] 0] (fun z : E => ‖z‖^(m+1))) {B : ℝ} (hB : 0 < B) :
    ∃ C > 0, ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ z : E, ‖z‖ ≤ B → ‖(ε^m)⁻¹ • f (ε • z)‖ ≤ C*ε := by
  obtain ⟨c,hc,hcf⟩ := hf.exists_pos
  have hfull : IsBigOWith c (𝓝 (0 : E)) f (fun z : E => ‖z‖^(m+1)) := by
    have h := hcf.insert (by simp [hf0])
    have hs : insert (0 : E) ({0}ᶜ : Set E) = univ := by
      ext z
      simp
      tauto
    rw [hs,nhdsWithin_univ] at h
    exact h
  obtain ⟨r,hr,hrbound⟩ := Metric.eventually_nhds_iff.mp hfull.bound
  refine ⟨c*B^(m+1),by positivity,r/B,by positivity,?_⟩
  intro ε hε hεδ z hz
  have hzball : dist (ε • z) (0 : E) < r := by
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left hz hε.le).trans_lt ((lt_div_iff₀ hB).mp hεδ)
  have hb := hrbound hzball
  have hm : 0 < ε^m := pow_pos hε m
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hm)]
  calc
    _ ≤ (ε^m)⁻¹ * (c*‖ε • z‖^(m+1)) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hm.le)
      simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hb
    _ ≤ (ε^m)⁻¹ * (c*(ε*B)^(m+1)) := by
      gcongr
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left hz hε.le
    _ = c*B^(m+1)*ε := by
      rw [mul_pow,pow_succ ε m]
      field_simp
end Remainder

end MahlerRescaling

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.RescaledHolomorphic -/
section
namespace OAI

namespace MahlerRescaling
open Set Metric Filter Asymptotics
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]

noncomputable def rescale (f : E → ℂ) (m : ℕ) (ε : ℝ) (z : E) : ℂ :=
  (ε^m)⁻¹ • f (ε • z)

/-- Uniform control of the entire second-order jet of a holomorphic Taylor
remainder near the unit sphere, derived from the punctured bound. -/
theorem rescaled_holomorphic_remainder_C2_bound {f : E → ℂ} {m : ℕ} {U : Set E}
    (hU : IsOpen U) (hzero : (0 : E) ∈ U) (hf : DifferentiableOn ℂ f U)
    (hf0 : f 0 = 0) (hrem : f =O[𝓝[≠] 0] (fun z : E => ‖z‖^(m+1))) :
    ∃ C > 0, ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
      DifferentiableOn ℂ (rescale f m ε) (ball 0 4) ∧
      ∀ z ∈ closedBall (0 : E) 2,
        ‖rescale f m ε z‖ ≤ C*ε ∧
        ‖fderiv ℂ (rescale f m ε) z‖ ≤ C*ε ∧
        ‖fderiv ℂ (fderiv ℂ (rescale f m ε)) z‖ ≤ C*ε := by
  obtain ⟨C,hC,δ,hδ,hbound⟩ := rescaled_remainder_bound hf0 hrem (by norm_num : (0 : ℝ) < 4)
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hzero)
  refine ⟨4*C,by positivity,min δ (r/4),lt_min hδ (by positivity),?_⟩
  intro ε hε hεδ
  have hεδ' := (lt_min_iff.mp hεδ).1
  have hεr := (lt_min_iff.mp hεδ).2
  have hmaps : MapsTo (fun z : E => ε • z) (ball 0 4) U := by
    intro z hz
    apply hrU
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hε]
    have hz' : ‖z‖ < 4 := by simpa only [mem_ball,dist_zero_right] using hz
    have := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hεr
    nlinarith
  have hd : DifferentiableOn ℂ (rescale f m ε) (ball 0 4) :=
    (hf.comp ((differentiable_id.const_smul ε).differentiableOn) hmaps).const_smul (ε^m)⁻¹
  have hcd := Mahler.contDiffOn_nat_of_differentiableOn_open isOpen_ball 2 hd
  have hcd' : ContDiffOn ℂ 1 (fderiv ℂ (rescale f m ε)) (ball 0 4) :=
    hcd.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hdb := two_derivative_bounds hd (hcd'.differentiableOn (by norm_num))
    (fun z hz => hbound ε hε hεδ' z (by
      exact le_of_lt (by simpa only [mem_ball,dist_zero_right] using hz)))
  refine ⟨hd,?_⟩
  intro z hz
  obtain ⟨h0,h1,h2⟩ := hdb z hz
  exact ⟨h0.trans (by nlinarith),h1.trans (by nlinarith),by nlinarith⟩

/-- Quantitative uniform bounds tend to zero in all three jet norms. -/
theorem rescaled_holomorphic_remainder_uniform_C2 {f : E → ℂ} {m : ℕ} {U : Set E}
    (hU : IsOpen U) (hzero : (0 : E) ∈ U) (hf : DifferentiableOn ℂ f U)
    (hf0 : f 0 = 0) (hrem : f =O[𝓝[≠] 0] (fun z : E => ‖z‖^(m+1))) :
    TendstoUniformlyOn (fun ε : ℝ => rescale f m ε) (fun _ => 0) (𝓝[>] 0) (closedBall 0 2) ∧
    TendstoUniformlyOn (fun ε : ℝ => fderiv ℂ (rescale f m ε)) (fun _ => 0)
      (𝓝[>] 0) (closedBall 0 2) ∧
    TendstoUniformlyOn (fun ε : ℝ => fderiv ℂ (fderiv ℂ (rescale f m ε))) (fun _ => 0)
      (𝓝[>] 0) (closedBall 0 2) := by
  obtain ⟨C,hC,δ,hδ,hbound⟩ := rescaled_holomorphic_remainder_C2_bound hU hzero hf hf0 hrem
  have hevent : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < δ := by
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < δ from
        (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds)] with ε hpos hlt
    exact ⟨hpos,hlt⟩
  have hsmall (η : ℝ) (hη : 0 < η) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C*ε < η := by
    have hlim : Tendsto (fun ε : ℝ => C*ε) (𝓝[>] 0) (𝓝 0) := by
      have ht := (show Continuous (fun ε : ℝ => C*ε) from
        continuous_const.mul continuous_id).tendsto 0
      simpa only [mul_zero] using ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact hlim.eventually (eventually_lt_nhds hη)
  constructor
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro η hη
    filter_upwards [hevent,hsmall η hη] with ε hε hsmall'
    intro z hz
    simpa only [dist_zero_left] using ((hbound ε hε.1 hε.2).2 z hz).1.trans_lt hsmall'
  constructor
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro η hη
    filter_upwards [hevent,hsmall η hη] with ε hε hsmall'
    intro z hz
    simpa only [dist_zero_left] using ((hbound ε hε.1 hε.2).2 z hz).2.1.trans_lt hsmall'
  · have hmetric : ∀ η > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ z ∈ closedBall (0 : E) 2,
        dist (0 : E →L[ℂ] E →L[ℂ] ℂ) (fderiv ℂ (fderiv ℂ (rescale f m ε)) z) < η := by
      intro η hη
      filter_upwards [hevent,hsmall η hη] with ε hε hsmall'
      intro z hz
      have hdist : dist (0 : E →L[ℂ] E →L[ℂ] ℂ)
          (fderiv ℂ (fderiv ℂ (rescale f m ε)) z) =
            ‖fderiv ℂ (fderiv ℂ (rescale f m ε)) z‖ :=
        dist_zero_left (fderiv ℂ (fderiv ℂ (rescale f m ε)) z)
      rw [hdist]
      exact ((hbound ε hε.1 hε.2).2 z hz).2.2.trans_lt hsmall'
    exact (Metric.tendstoUniformlyOn_iff
      (F := fun ε : ℝ => fderiv ℂ (fderiv ℂ (rescale f m ε)))
      (f := fun _ : E => (0 : E →L[ℂ] E →L[ℂ] ℂ))
      (p := 𝓝[>] (0 : ℝ)) (s := closedBall (0 : E) 2)).mpr hmetric

end MahlerRescaling

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.RescaledMassMap -/
section
namespace OAI

namespace MahlerRescaling
open Set Metric Filter Asymptotics
open scoped Topology
variable {n N m : ℕ}

noncomputable def leadingComponent (G : Fin N → MvPolynomial (Fin n) ℂ)
    (j : Fin N) (z : Mahler.ComplexEuclidean n) : ℂ :=
  MvPolynomial.eval (fun i => z i) (G j)

lemma leadingComponent_differentiable (G : Fin N → MvPolynomial (Fin n) ℂ) (j : Fin N) :
    Differentiable ℂ (leadingComponent G j) := by
  intro x
  exact (AnalyticAt.aeval_mvPolynomial
    (fun i : Fin n => (EuclideanSpace.proj (𝕜 := ℂ) i).analyticAt x) (G j)).differentiableAt

lemma homogeneous_eval_scale {p : MvPolynomial (Fin n) ℂ} (hp : p.IsHomogeneous m)
    (z : Fin n → ℂ) (c : ℂ) :
    MvPolynomial.eval (fun i => c*z i) p = c^m * MvPolynomial.eval z p := by
  classical
  simp only [MvPolynomial.eval_eq]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← hp.degree_eq_sum_deg_support hd]
  ring

lemma leadingComponent_scale (G : Fin N → MvPolynomial (Fin n) ℂ) (j : Fin N)
    (hG : (G j).IsHomogeneous m) (ε : ℝ) (z : Mahler.ComplexEuclidean n) :
    leadingComponent G j (ε • z) = (ε^m) • leadingComponent G j z := by
  simpa only [leadingComponent,PiLp.smul_apply,Complex.real_smul,Complex.ofReal_pow] using!
    homogeneous_eval_scale hG (fun i => z i) (ε : ℂ)

lemma leadingComponent_zero (G : Fin N → MvPolynomial (Fin n) ℂ) (j : Fin N)
    (hG : (G j).IsHomogeneous m) (hm : 0 < m) : leadingComponent G j 0 = 0 := by
  simpa only [zero_smul,zero_pow (Nat.ne_of_gt hm)] using leadingComponent_scale G j hG 0 0

noncomputable def taylorRemainder (f : Fin N → Mahler.ComplexEuclidean n → ℂ)
    (G : Fin N → MvPolynomial (Fin n) ℂ) (j : Fin N) (z : Mahler.ComplexEuclidean n) : ℂ :=
  f j z - leadingComponent G j z

lemma source_remainder_bound {U : Set (Mahler.ComplexEuclidean n)}
    {f : Fin N → Mahler.ComplexEuclidean n → ℂ} {G : Fin N → MvPolynomial (Fin n) ℂ}
    (h : Mahler.MassHypotheses n N m U f G) (j : Fin N) :
    taylorRemainder f G j =O[𝓝[≠] 0] (fun z : Mahler.ComplexEuclidean n => ‖z‖^(m+1)) := by
  have hc := (EuclideanSpace.proj (𝕜 := ℂ) j).isBigO_comp
    (fun z => (WithLp.toLp 2 (fun j => f j z - MvPolynomial.eval (fun i => z i) (G j)) :
      Mahler.ComplexEuclidean N)) (𝓝[≠] (0 : Mahler.ComplexEuclidean n))
  exact hc.trans h.taylor_remainder

lemma source_remainder_zero {U : Set (Mahler.ComplexEuclidean n)}
    {f : Fin N → Mahler.ComplexEuclidean n → ℂ} {G : Fin N → MvPolynomial (Fin n) ℂ}
    (h : Mahler.MassHypotheses n N m U f G) (j : Fin N) : taylorRemainder f G j 0 = 0 := by
  have hf := (h.isolated_zero 0 h.zero_mem).mpr rfl
  simp only [taylorRemainder,hf j,leadingComponent_zero G j (h.homogeneous j) (by have hm := h.degree_pos; omega),sub_self]

/-- The literal mass hypotheses imply uniform convergence of every remainder
jet through order two on a fixed closed neighborhood of the unit sphere. -/
theorem source_remainder_uniform_C2 {U : Set (Mahler.ComplexEuclidean n)}
    {f : Fin N → Mahler.ComplexEuclidean n → ℂ} {G : Fin N → MvPolynomial (Fin n) ℂ}
    (h : Mahler.MassHypotheses n N m U f G) (j : Fin N) :
    TendstoUniformlyOn (fun ε : ℝ => rescale (taylorRemainder f G j) m ε) (fun _ => 0)
      (𝓝[>] 0) (closedBall 0 2) ∧
    TendstoUniformlyOn (fun ε : ℝ => fderiv ℂ (rescale (taylorRemainder f G j) m ε))
      (fun _ => 0) (𝓝[>] 0) (closedBall 0 2) ∧
    TendstoUniformlyOn (fun ε : ℝ => fderiv ℂ (fderiv ℂ (rescale (taylorRemainder f G j) m ε)))
      (fun _ => 0) (𝓝[>] 0) (closedBall 0 2) := by
  exact rescaled_holomorphic_remainder_uniform_C2 h.open_domain h.zero_mem
    ((h.holomorphic j).sub (leadingComponent_differentiable G j).differentiableOn)
    (source_remainder_zero h j) (source_remainder_bound h j)

lemma rescaled_source_remainder {f : Fin N → Mahler.ComplexEuclidean n → ℂ}
    {G : Fin N → MvPolynomial (Fin n) ℂ} (hG : ∀ j, (G j).IsHomogeneous m)
    {ε : ℝ} (hε : ε ≠ 0) (j : Fin N) :
    rescale (taylorRemainder f G j) m ε =
      fun z => rescale (f j) m ε z - leadingComponent G j z := by
  funext z
  simp only [rescale,taylorRemainder,smul_sub,leadingComponent_scale G j (hG j) ε z,
    inv_smul_smul₀ (pow_ne_zero m hε)]

end MahlerRescaling

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.UniformJet -/
section
namespace OAI

namespace MahlerRescaling
open Set Metric Filter
open scoped Topology

theorem uniform_of_linear_error {X H : Type*} [NormedAddCommGroup H]
    {F : ℝ → X → H} {g : X → H} {K : Set X} {C δ : ℝ}
    (hC : 0 < C) (hδ : 0 < δ)
    (hbound : ∀ ε : ℝ, 0 < ε → ε < δ → ∀ x ∈ K, ‖F ε x-g x‖ ≤ C*ε) :
    TendstoUniformlyOn F g (𝓝[>] 0) K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro η hη
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < min δ (η/C) :=
    (eventually_lt_nhds (lt_min hδ (div_pos hη hC))).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hsmall] with ε hε hsmall'
  intro x hx
  have hεpos : 0 < ε := hε
  have hb := hbound ε hεpos (lt_min_iff.mp hsmall').1 x hx
  rw [dist_eq_norm']
  exact hb.trans_lt (by
    have h := (lt_div_iff₀ hC).mp (lt_min_iff.mp hsmall').2
    nlinarith)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- Differentiating the actual first derivative on an open set preserves
subtraction through order two; holomorphicity supplies the required smoothness. -/
lemma second_fderiv_sub_of_open {f g : E → ℂ} {U : Set E} {x : E}
    (hU : IsOpen U) (hx : x ∈ U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) :
    fderiv ℂ (fderiv ℂ (fun y => f y-g y)) x =
      fderiv ℂ (fderiv ℂ f) x - fderiv ℂ (fderiv ℂ g) x := by
  have he : fderiv ℂ (fun y => f y-g y) =ᶠ[𝓝 x]
      fun y => fderiv ℂ f y - fderiv ℂ g y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact fderiv_fun_sub ((hf y hy).differentiableAt (hU.mem_nhds hy))
      ((hg y hy).differentiableAt (hU.mem_nhds hy))
  rw [he.fderiv_eq]
  have hfc : ContDiffOn ℂ 1 (fderiv ℂ f) U :=
    (Mahler.contDiffOn_nat_of_differentiableOn_open hU 2 hf).fderiv_of_isOpen hU (by norm_num)
  have hgc : ContDiffOn ℂ 1 (fderiv ℂ g) U :=
    (Mahler.contDiffOn_nat_of_differentiableOn_open hU 2 hg).fderiv_of_isOpen hU (by norm_num)
  exact fderiv_fun_sub ((hfc.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx))
    ((hgc.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx))

end MahlerRescaling

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SourceRescaling -/
section
namespace OAI

namespace MahlerRescaling
open Set Metric Filter
open scoped Topology
variable {n N m : ℕ} {U : Set (Mahler.ComplexEuclidean n)}
  {f : Fin N → Mahler.ComplexEuclidean n → ℂ}
  {G : Fin N → MvPolynomial (Fin n) ℂ}

/-- The rescaled functions themselves, with their actual Frechet derivatives,
converge at order epsilon to the stated homogeneous leading polynomial. -/
theorem source_rescaling_C2_bound (h : Mahler.MassHypotheses n N m U f G) (j : Fin N) :
    ∃ C > 0, ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
      DifferentiableOn ℂ (rescale (f j) m ε) (ball 0 4) ∧
      ∀ z ∈ closedBall (0 : Mahler.ComplexEuclidean n) 2,
        ‖rescale (f j) m ε z-leadingComponent G j z‖ ≤ C*ε ∧
        ‖fderiv ℂ (rescale (f j) m ε) z-fderiv ℂ (leadingComponent G j) z‖ ≤ C*ε ∧
        ‖fderiv ℂ (fderiv ℂ (rescale (f j) m ε)) z-
          fderiv ℂ (fderiv ℂ (leadingComponent G j)) z‖ ≤ C*ε := by
  obtain ⟨C,hC,δ,hδ,hb⟩ := rescaled_holomorphic_remainder_C2_bound
    (f := taylorRemainder f G j) h.open_domain h.zero_mem
    ((h.holomorphic j).sub (leadingComponent_differentiable G j).differentiableOn)
    (source_remainder_zero h j) (source_remainder_bound h j)
  refine ⟨C,hC,δ,hδ,?_⟩
  intro ε hε hεδ
  obtain ⟨hdr,hbound⟩ := hb ε hε hεδ
  have he := rescaled_source_remainder (f := f) h.homogeneous hε.ne' j
  have headd : rescale (f j) m ε =
      fun z => rescale (taylorRemainder f G j) m ε z+leadingComponent G j z := by
    funext z
    rw [he]
    exact (sub_add_cancel _ _).symm
  have hdf : DifferentiableOn ℂ (rescale (f j) m ε) (ball 0 4) := by
    rw [headd]
    exact hdr.add (leadingComponent_differentiable G j).differentiableOn
  refine ⟨hdf,?_⟩
  intro z hz
  have hz4 : z ∈ ball (0 : Mahler.ComplexEuclidean n) 4 :=
    closedBall_subset_ball (by norm_num : (2 : ℝ) < 4) hz
  have hd1 : fderiv ℂ (rescale (taylorRemainder f G j) m ε) z =
      fderiv ℂ (rescale (f j) m ε) z - fderiv ℂ (leadingComponent G j) z := by
    rw [he]
    exact fderiv_fun_sub ((hdf z hz4).differentiableAt (isOpen_ball.mem_nhds hz4))
      (leadingComponent_differentiable G j z)
  have hd2 : fderiv ℂ (fderiv ℂ (rescale (taylorRemainder f G j) m ε)) z =
      fderiv ℂ (fderiv ℂ (rescale (f j) m ε)) z-
        fderiv ℂ (fderiv ℂ (leadingComponent G j)) z := by
    rw [he]
    exact second_fderiv_sub_of_open isOpen_ball hz4 hdf
      (leadingComponent_differentiable G j).differentiableOn
  obtain ⟨h0,h1,h2⟩ := hbound z hz
  refine ⟨?_,?_,?_⟩
  · simpa only [he] using h0
  · rwa [hd1] at h1
  · rwa [hd2] at h2

/-- The exact C² convergence used at the small-sphere limit, expressed in
uniform convergence of the function and its first two complex derivatives. -/
theorem source_rescaling_uniform_C2 (h : Mahler.MassHypotheses n N m U f G) (j : Fin N) :
    TendstoUniformlyOn (fun ε : ℝ => rescale (f j) m ε) (leadingComponent G j)
      (𝓝[>] 0) (closedBall 0 2) ∧
    TendstoUniformlyOn (fun ε : ℝ => fderiv ℂ (rescale (f j) m ε))
      (fderiv ℂ (leadingComponent G j)) (𝓝[>] 0) (closedBall 0 2) ∧
    TendstoUniformlyOn (fun ε : ℝ => fderiv ℂ (fderiv ℂ (rescale (f j) m ε)))
      (fderiv ℂ (fderiv ℂ (leadingComponent G j))) (𝓝[>] 0) (closedBall 0 2) := by
  obtain ⟨C,hC,δ,hδ,hb⟩ := source_rescaling_C2_bound h j
  refine ⟨uniform_of_linear_error hC hδ ?_,uniform_of_linear_error hC hδ ?_,?_⟩
  · intro ε hε hεδ z hz
    exact ((hb ε hε hεδ).2 z hz).1
  · intro ε hε hεδ z hz
    exact ((hb ε hε hεδ).2 z hz).2.1
  · exact uniform_of_linear_error (F := fun ε : ℝ => fderiv ℂ (fderiv ℂ (rescale (f j) m ε)))
      (g := fderiv ℂ (fderiv ℂ (leadingComponent G j))) hC hδ
      (fun ε hε hεδ z hz => ((hb ε hε hεδ).2 z hz).2.2)

end MahlerRescaling

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SourceLogC2 -/
section
namespace OAI

open Set Filter Metric
open scoped Topology
namespace MahlerRescaling
noncomputable section
variable {n N m : ℕ} {U : Set (Mahler.ComplexEuclidean n)}
  {f : Fin N → Mahler.ComplexEuclidean n → ℂ}
  {G : Fin N → MvPolynomial (Fin n) ℂ}

/-- The exact logarithm in the rescaled mass argument. -/
def rescaledLogEnergy (f : Fin N → Mahler.ComplexEuclidean n → ℂ) (m : ℕ)
    (ε : ℝ) (z : Mahler.ComplexEuclidean n) : ℝ :=
  Real.log (∑ j, Complex.normSq (rescale (f j) m ε z))

def leadingLogEnergy (G : Fin N → MvPolynomial (Fin n) ℂ)
    (z : Mahler.ComplexEuclidean n) : ℝ :=
  Real.log (∑ j, Complex.normSq (leadingComponent G j z))

/-- The norm sum is the rescaled tau, with no
normalization factor omitted. This identity also holds at epsilon=0. -/
lemma rescaled_sumNormSq_eq_tau (ε : ℝ) (z : Mahler.ComplexEuclidean n) :
    (∑ j, Complex.normSq (rescale (f j) m ε z)) =
      (ε^(2*m))⁻¹ * Mahler.tau f (ε • z) := by
  simp only [rescale, Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal,
    ← pow_two, ← inv_pow, ← pow_mul, Nat.mul_comm m 2, Mahler.tau, Finset.mul_sum]

lemma rescaledLogEnergy_eq_log_tau (ε : ℝ) (z : Mahler.ComplexEuclidean n) :
    rescaledLogEnergy f m ε z = Real.log ((ε^(2*m))⁻¹ * Mahler.tau f (ε • z)) := by
  rw [rescaledLogEnergy, rescaled_sumNormSq_eq_tau]

theorem source_rescaling_log_uniform_C2 (h : Mahler.MassHypotheses n N m U f G) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ z ∈ SymmetricMahler.logCompactAnnulus n,
        c ≤ ∑ j, Complex.normSq (rescale (f j) m ε z)) ∧
    TendstoUniformlyOn (rescaledLogEnergy f m) (leadingLogEnergy G)
      (𝓝[>] 0) (SymmetricMahler.logCompactAnnulus n) ∧
    TendstoUniformlyOn (fun ε => fderiv ℝ (rescaledLogEnergy f m ε))
      (fderiv ℝ (leadingLogEnergy G)) (𝓝[>] 0) (SymmetricMahler.logCompactAnnulus n) ∧
    TendstoUniformlyOn (fun ε => fderiv ℝ (fderiv ℝ (rescaledLogEnergy f m ε)))
      (fderiv ℝ (fderiv ℝ (leadingLogEnergy G)))
      (𝓝[>] 0) (SymmetricMahler.logCompactAnnulus n) := by
  have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j,
      DifferentiableOn ℂ (rescale (f j) m ε) (ball 0 4) := by
    apply Filter.eventually_all.mpr
    intro j
    obtain ⟨C, hC, δ, hδ, hb⟩ := source_rescaling_C2_bound h j
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with ε hε hεδ
    exact (hb ε hε hεδ).1
  have hp : ∀ z ∈ SymmetricMahler.logCompactAnnulus n,
      0 < ∑ j, Complex.normSq (leadingComponent G j z) := by
    intro z hz
    obtain ⟨j, hj⟩ := h.leading_nonzero z (SymmetricMahler.logCompactAnnulus_ne_zero hz)
    exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
      ⟨j, Finset.mem_univ j, Complex.normSq_pos.mpr hj⟩
  have hk : SymmetricMahler.logCompactAnnulus n ⊆
      closedBall (0 : Mahler.ComplexEuclidean n) 2 := sdiff_subset
  exact SymmetricMahler.uniform_C2_log_sumNormSq_of_holomorphic
    (SymmetricMahler.isCompact_logCompactAnnulus n) isOpen_ball
    (SymmetricMahler.logCompactAnnulus_subset_ball n)
    (fun j => (leadingComponent_differentiable G j).differentiableOn) he hp
    (fun j => ((source_rescaling_uniform_C2 h j).1).mono hk)
    (fun j => ((source_rescaling_uniform_C2 h j).2.1).mono hk)
    (fun j => ((source_rescaling_uniform_C2 h j).2.2).mono hk)

/-- The logarithmic jet limit expressed through the rescaled tau. -/
theorem source_rescaling_log_tau_uniform_C2 (h : Mahler.MassHypotheses n N m U f G) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ z ∈ SymmetricMahler.logCompactAnnulus n,
        c ≤ (ε^(2*m))⁻¹ * Mahler.tau f (ε • z)) ∧
    TendstoUniformlyOn (fun ε z => Real.log ((ε^(2*m))⁻¹ * Mahler.tau f (ε • z)))
      (fun z => Real.log (Mahler.tau (leadingComponent G) z))
      (𝓝[>] 0) (SymmetricMahler.logCompactAnnulus n) ∧
    TendstoUniformlyOn (fun ε => fderiv ℝ (fun z => Real.log ((ε^(2*m))⁻¹ * Mahler.tau f (ε • z))))
      (fderiv ℝ (fun z => Real.log (Mahler.tau (leadingComponent G) z)))
      (𝓝[>] 0) (SymmetricMahler.logCompactAnnulus n) ∧
    TendstoUniformlyOn
      (fun ε => fderiv ℝ (fderiv ℝ (fun z => Real.log ((ε^(2*m))⁻¹ * Mahler.tau f (ε • z)))))
      (fderiv ℝ (fderiv ℝ (fun z => Real.log (Mahler.tau (leadingComponent G) z))))
      (𝓝[>] 0) (SymmetricMahler.logCompactAnnulus n) := by
  have he : rescaledLogEnergy f m =
      fun ε z => Real.log ((ε^(2*m))⁻¹ * Mahler.tau f (ε • z)) :=
    funext (fun ε => funext (rescaledLogEnergy_eq_log_tau ε))
  have hg : leadingLogEnergy G = fun z => Real.log (Mahler.tau (leadingComponent G) z) := rfl
  simpa only [he, hg, rescaled_sumNormSq_eq_tau]
    using source_rescaling_log_uniform_C2 h

end
end MahlerRescaling

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.RealLogBridge -/
section
namespace OAI

open Complex Filter Set
open scoped Topology

namespace Mahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def complexifyDerivative : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℂ) :=
  ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM
noncomputable def complexifySecondDerivative :
    (E →L[ℝ] (E →L[ℝ] ℝ)) →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℂ)) :=
  ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℂ) complexifyDerivative

lemma fderiv_ofReal_eq {u : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x) :
    fderiv ℝ (fun y => (u y : ℂ)) x = complexifyDerivative (fderiv ℝ u x) := by
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x hu.hasFDerivAt
  exact hd.fderiv

lemma fderiv_twice_ofReal_eq {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    fderiv ℝ (fderiv ℝ (fun y => (u y : ℂ))) x =
      complexifySecondDerivative (fderiv ℝ (fderiv ℝ u) x) := by
  have he : fderiv ℝ (fun y => (u y : ℂ)) =ᶠ[𝓝 x]
      (fun y => complexifyDerivative (fderiv ℝ u y)) := by
    filter_upwards [hu.eventually (by norm_num)] with y hy
    exact fderiv_ofReal_eq (hy.differentiableAt (by norm_num))
  have hd := complexifyDerivative.hasFDerivAt.comp x
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  rw [he.fderiv_eq]
  exact hd.fderiv

/-- Scalar extension from real log jets to complex-valued real differential forms. -/
theorem uniform_log_jets_ofReal [FiniteDimensional ℝ E]
    {I : Type*} {l : Filter I} {u : I → E → ℝ} {v : E → ℝ} {K : Set E}
    (hK : IsCompact K) (hv : ∀ x ∈ K, ContDiffAt ℝ 2 v x)
    (hu : ∀ᶠ i in l, ∀ x ∈ K, ContDiffAt ℝ 2 (u i) x)
    (h1 : TendstoUniformlyOn (fun i => fderiv ℝ (u i)) (fderiv ℝ v) l K)
    (h2 : TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ (u i))) (fderiv ℝ (fderiv ℝ v)) l K) :
    TendstoUniformlyOn (fun i => fderiv ℝ (fun x => (u i x : ℂ)))
      (fderiv ℝ (fun x => (v x : ℂ))) l K ∧
    TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ (fun x => (u i x : ℂ))))
      (fderiv ℝ (fderiv ℝ (fun x => (v x : ℂ)))) l K := by
  have hc1 : ContinuousOn (fderiv ℝ v) K := by
    intro x hx
    exact ((hv x hx).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn (fderiv ℝ (fderiv ℝ v)) K := by
    intro x hx
    exact (((hv x hx).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuousAt.continuousWithinAt
  have h1' := SymmetricMahler.uniform_comp_of_compact hK hc1 h1 complexifyDerivative.continuous
  have h2' := SymmetricMahler.uniform_comp_of_compact
    (E := E →L[ℝ] (E →L[ℝ] ℝ)) (H := E →L[ℝ] (E →L[ℝ] ℂ))
    hK hc2 h2 (complexifySecondDerivative (E := E)).continuous
  constructor
  · apply (h1'.congr_right (fun x hx => (fderiv_ofReal_eq
      ((hv x hx).differentiableAt (by norm_num))).symm)).congr
    filter_upwards [hu] with i hi
    intro x hx
    exact (fderiv_ofReal_eq ((hi x hx).differentiableAt (by norm_num))).symm
  · apply (h2'.congr_right (fun x hx => (fderiv_twice_ofReal_eq (hv x hx)).symm)).congr
    filter_upwards [hu] with i hi
    intro x hx
    exact (fderiv_twice_ofReal_eq (hi x hx)).symm

lemma sphereAnnulus_eq_logCompactAnnulus (n : ℕ) :
    sphereAnnulus n = SymmetricMahler.logCompactAnnulus n := by
  ext z
  simp [sphereAnnulus, SymmetricMahler.logCompactAnnulus, Metric.mem_ball, dist_zero_right]

theorem MassHypotheses.small_sphere_flux_limit {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+1))} {f : Fin N → ComplexEuclidean (k+1) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+1)) ℂ} (h : MassHypotheses (k+1) N m U f G) :
    Tendsto (smallSphereFlux k (logTau f)) (𝓝[>] 0)
      (𝓝 (unitSphereFlux k (logTau (polynomialMap G)))) := by
  let u := MahlerRescaling.rescaledLogEnergy f m
  let v := MahlerRescaling.leadingLogEnergy G
  have eu (r : ℝ) : (fun x => (u r x : ℂ)) = rescaledLog (tau f) m r := by
    funext x
    rw [show u r x = Real.log ((r^(2*m))⁻¹ * tau f (r • x)) from
      MahlerRescaling.rescaledLogEnergy_eq_log_tau r x]
    rfl
  have ev : (fun x => (v x : ℂ)) = logTau (polynomialMap G) := rfl
  have hvC : ∀ x ∈ sphereAnnulus (k+1), ContDiffAt ℝ 2 (logTau (polynomialMap G)) x := by
    intro x hx
    exact contDiffAt_logTau_of_open isOpen_univ (mem_univ x)
      (fun j => (polynomialMap_differentiable G j).differentiableOn)
      (tau_pos_of_component_ne_zero (h.leading_nonzero x (sphereAnnulus_ne_zero hx)))
  have hvR : ∀ x ∈ sphereAnnulus (k+1), ContDiffAt ℝ 2 v x := by
    intro x hx
    have hc := Complex.reCLM.contDiff.contDiffAt.comp x (hvC x hx)
    change ContDiffAt ℝ 2 (fun y => (logTau (polynomialMap G) y).re) x at hc
    simpa only [← ev, Complex.ofReal_re] using hc
  have huR : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ sphereAnnulus (k+1), ContDiffAt ℝ 2 (u r) x := by
    filter_upwards [h.eventually_rescaledLog_C2] with r hr
    intro x hx
    have hc := Complex.reCLM.contDiff.contDiffAt.comp x (hr x hx)
    change ContDiffAt ℝ 2 (fun y => (rescaledLog (tau f) m r y).re) x at hc
    simpa only [← eu r, Complex.ofReal_re] using hc
  obtain ⟨_, _, h1, h2⟩ := MahlerRescaling.source_rescaling_log_uniform_C2 h
  rw [← sphereAnnulus_eq_logCompactAnnulus] at h1 h2
  obtain ⟨hc1, hc2⟩ := uniform_log_jets_ofReal (isCompact_sphereAnnulus (k+1)) hvR huR h1 h2
  simp only [eu, ev] at hc1 hc2
  exact h.actual_small_sphere_limit hc1 hc2

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ConformalSeries -/
section
namespace OAI

/-! The conformal series and its logarithmic derivative. -/

noncomputable section
open Complex Set Metric
open scoped Topology
namespace MahlerConformal

def term (p k : ℕ) (w : ℂ) : ℂ := w ^ (2*k+1) / ((2*k+1 : ℕ) : ℂ)^p
def series (p : ℕ) (w : ℂ) : ℂ := ∑' k, term p k w
def F (w : ℂ) : ℂ := (8 / (Real.pi : ℂ)^2) * series 2 w
def H (w : ℂ) : ℂ := series 1 w

lemma odd_cast_ne (k : ℕ) : ((2*k+1 : ℕ) : ℂ) ≠ 0 := by
  exact_mod_cast (show 2*k+1 ≠ 0 by omega)

lemma term_bound (p k : ℕ) (w : ℂ) :
    ‖term p k w‖ ≤ ‖w‖ ^ (2*k+1) := by
  rw [term, norm_div, norm_pow, norm_pow, Complex.norm_natCast]
  apply div_le_self (by positivity)
  exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ 2*k+1 by omega))

theorem summable_series {w : ℂ} (hw : ‖w‖ < 1) (p : ℕ) :
    Summable (fun k => term p k w) := by
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg w) hw).comp_injective
      (show Function.Injective (fun k : ℕ => 2*k+1) by intro a b h; dsimp at h; omega))
  intro k
  exact term_bound p k w

lemma series_zero (p : ℕ) : series p 0 = 0 := by
  simp [series, term]

lemma term_deriv_one (k : ℕ) (w : ℂ) :
    HasDerivAt (term 1 k) (w^(2*k)) w := by
  have hd := (hasDerivAt_pow (2*k+1) w).div_const (((2*k+1 : ℕ) : ℂ)^1)
  change HasDerivAt (term 1 k) _ w at hd
  convert hd using 1
  simp only [Nat.add_sub_cancel, pow_one]
  field_simp [odd_cast_ne k]
  exact (mul_div_cancel_right₀ _ (odd_cast_ne k)).symm

lemma term_deriv_two (k : ℕ) (w : ℂ) :
    HasDerivAt (term 2 k) (w^(2*k) / ((2*k+1 : ℕ) : ℂ)) w := by
  have hd := (hasDerivAt_pow (2*k+1) w).div_const (((2*k+1 : ℕ) : ℂ)^2)
  change HasDerivAt (term 2 k) _ w at hd
  convert hd using 1
  simp only [Nat.add_sub_cancel]
  field_simp [odd_cast_ne k]

lemma derivative_bound (k : ℕ) {w : ℂ} {r : ℝ} (_hr : 0 ≤ r) (hw : ‖w‖ < r) :
    ‖w^(2*k) / ((2*k+1 : ℕ) : ℂ)‖ ≤ r^(2*k) := by
  rw [norm_div, norm_pow, Complex.norm_natCast]
  exact (div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ 2*k+1 by omega))).trans
    (pow_le_pow_left₀ (norm_nonneg _) hw.le _)

set_option maxHeartbeats 3200000 in
theorem hasDerivAt_series_two {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt (series 2) (∑' k : ℕ, w^(2*k) / ((2*k+1 : ℕ) : ℂ)) w := by
  obtain ⟨r, hwr, hr⟩ := exists_between hw
  have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg _) hwr
  have hu : Summable (fun k : ℕ => r^(2*k)) := by
    exact (summable_geometric_of_lt_one hr0.le hr).comp_injective
      (by intro a b h; omega)
  have hzero : (0 : ℂ) ∈ ball 0 r := by simpa using hr0
  have hwball : w ∈ ball (0 : ℂ) r := by simpa using hwr
  have hsum0 : Summable (fun k => term 2 k 0) := by simp [term]
  have hbound (k : ℕ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) :
      ‖z^(2*k) / ((2*k+1 : ℕ) : ℂ)‖ ≤ r^(2*k) :=
    derivative_bound k hr0.le (by simpa using hz)
  exact hasDerivAt_tsum_of_isPreconnected
    (g := term 2) (g' := fun k z => z^(2*k) / ((2*k+1 : ℕ) : ℂ))
    hu isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
    (fun k z _ => term_deriv_two k z) hbound hzero hsum0 hwball

theorem hasDerivAt_H {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt H (1-w^2)⁻¹ w := by
  obtain ⟨r, hwr, hr⟩ := exists_between hw
  have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg _) hwr
  have hu : Summable (fun k : ℕ => r^(2*k)) :=
    (summable_geometric_of_lt_one hr0.le hr).comp_injective (by intro a b h; omega)
  have hd : HasDerivAt H (∑' k : ℕ, w^(2*k)) w :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_ball
      (convex_ball (0 : ℂ) r).isPreconnected
      (fun k z _ => term_deriv_one k z)
      (fun k z hz => by
        change ‖z^(2*k)‖ ≤ r^(2*k)
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (show ‖z‖ ≤ r from (show ‖z‖ < r by simpa using hz).le) _)
      (show (0 : ℂ) ∈ ball 0 r by simpa using hr0)
      (by simp [term]) (by simpa using hwr)
  have hw2 : ‖w^2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg w]
  have hs : (∑' k : ℕ, w^(2*k)) = (1-w^2)⁻¹ := by
    simpa only [pow_mul] using tsum_geometric_of_norm_lt_one hw2
  rwa [hs] at hd

lemma one_sub_ne {w : ℂ} (hw : ‖w‖ < 1) : 1-w ≠ 0 := by
  intro h
  have he : w = 1 := (sub_eq_zero.mp h).symm
  simp [he] at hw

lemma one_add_ne {w : ℂ} (hw : ‖w‖ < 1) : 1+w ≠ 0 := by
  simpa using one_sub_ne (w := -w) (by simpa using hw)

lemma one_sub_sq_ne {w : ℂ} (hw : ‖w‖ < 1) : 1-w^2 ≠ 0 := by
  apply one_sub_ne
  rw [norm_pow]
  nlinarith [norm_nonneg w]

def cayley (w : ℂ) : ℂ := (1+w)/(1-w)

/-- The branch-domain assertion for the logarithmic derivative. -/
theorem cayley_re_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (cayley w).re := by
  have hn : w.re*w.re+w.im*w.im < 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  rw [cayley, Complex.div_re, ← add_div]
  apply div_pos _ (Complex.normSq_pos.mpr (one_sub_ne hw))
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re,
    Complex.add_im, Complex.sub_im, Complex.one_im]
  nlinarith

lemma hasDerivAt_log_cayley {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt (fun z => Complex.log (cayley z)) (2*(1-w^2)⁻¹) w := by
  have hq := ((hasDerivAt_const w (1 : ℂ)).add (hasDerivAt_id w)).div
    ((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w)) (one_sub_ne hw)
  have hd := (Complex.hasDerivAt_log (Or.inl (cayley_re_pos hw))).comp w hq
  change HasDerivAt (fun z => Complex.log (cayley z)) _ w at hd
  convert hd using 1
  dsimp [cayley]
  field_simp [one_sub_ne hw, one_add_ne hw, one_sub_sq_ne hw]
  ring

/-- Auxiliary logarithm identity, established without assuming a logarithmic series. -/
theorem two_H_eq_log {w : ℂ} (hw : ‖w‖ < 1) :
    2 * H w = Complex.log (cayley w) := by
  have h₁ : ∀ z ∈ ball (0 : ℂ) 1,
      HasDerivAt (fun t => 2*H t) (2*(1-z^2)⁻¹) z := by
    intro z hz
    exact (hasDerivAt_H (by simpa using hz)).const_mul 2
  have h₂ : ∀ z ∈ ball (0 : ℂ) 1,
      HasDerivAt (fun t => Complex.log (cayley t)) (2*(1-z^2)⁻¹) z := by
    intro z hz
    exact hasDerivAt_log_cayley (by simpa using hz)
  exact isOpen_ball.eqOn_of_deriv_eq (convex_ball (0 : ℂ) 1).isPreconnected
    (fun z hz => (h₁ z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h₂ z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h₁ z hz).deriv.trans (h₂ z hz).deriv.symm)
    (show (0 : ℂ) ∈ ball 0 1 by simp)
    (by simp [H, series_zero, cayley]) (by simpa using hw)

def D (w : ℂ) : ℂ := ∑' k : ℕ, w^(2*k) / ((2*k+1 : ℕ) : ℂ)

lemma w_mul_D (w : ℂ) : w * D w = H w := by
  unfold D H series term
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  simp only [pow_succ]
  ring

lemma D_zero : D 0 = 1 := by
  unfold D
  rw [tsum_eq_single 0]
  · norm_num
  · intro k hk
    have hp : 2*k ≠ 0 := by omega
    simp [zero_pow hp]

lemma pi_cast_ne : (Real.pi : ℂ) ≠ 0 := by
  exact_mod_cast Real.pi_ne_zero

/-- Termwise differentiation of the conformal series. -/
theorem hasDerivAt_F_series {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt F ((8/(Real.pi : ℂ)^2) * D w) w :=
  (hasDerivAt_series_two hw).const_mul _

/-- Holomorphicity on the open unit disk. -/
theorem differentiableOn_F : DifferentiableOn ℂ F (ball 0 1) := by
  intro w hw
  exact (hasDerivAt_F_series (by simpa using hw)).differentiableAt.differentiableWithinAt

theorem F_zero : F 0 = 0 := by simp [F, series_zero]

/-- The removable value of the derivative at zero. -/
theorem hasDerivAt_F_zero : HasDerivAt F (8/(Real.pi : ℂ)^2) 0 := by
  simpa [D_zero] using hasDerivAt_F_series (w := 0) (by norm_num)

/-- The derivative formula away from zero, with the principal logarithm. -/
theorem hasDerivAt_F_log {w : ℂ} (hw : ‖w‖ < 1) (hw0 : w ≠ 0) :
    HasDerivAt F (4/((Real.pi : ℂ)^2*w) * Complex.log ((1+w)/(1-w))) w := by
  have he : (8/(Real.pi : ℂ)^2) * D w =
      4/((Real.pi : ℂ)^2*w) * Complex.log ((1+w)/(1-w)) := by
    rw [show Complex.log ((1+w)/(1-w)) = 2*H w from (two_H_eq_log hw).symm, ← w_mul_D]
    field_simp
    ring
  exact he ▸ hasDerivAt_F_series hw

lemma log_cayley_ne_zero {w : ℂ} (hw : ‖w‖ < 1) (hw0 : w ≠ 0) :
    Complex.log (cayley w) ≠ 0 := by
  intro h
  have hq0 : cayley w ≠ 0 := div_ne_zero (one_add_ne hw) (one_sub_ne hw)
  have he : cayley w = 1 := by rw [← Complex.exp_log hq0, h, Complex.exp_zero]
  have hl : 1+w = 1-w := (div_eq_one_iff_eq (one_sub_ne hw)).mp he
  apply hw0
  linear_combination (1/2 : ℂ) * hl

/-- Nonvanishing of the derivative. -/
theorem deriv_F_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : deriv F w ≠ 0 := by
  by_cases hw0 : w = 0
  · subst w
    rw [hasDerivAt_F_zero.deriv]
    exact div_ne_zero (by norm_num) (pow_ne_zero _ pi_cast_ne)
  · rw [(hasDerivAt_F_log hw hw0).deriv]
    exact mul_ne_zero
      (div_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero _ pi_cast_ne) hw0))
      (log_cayley_ne_zero hw hw0)

/-- Convergence to the normalized conformal series. -/
theorem hasSum_F {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ => (8/(Real.pi : ℂ)^2) *
      (w^(2*k+1) / ((2*k+1 : ℕ) : ℂ)^2)) (F w) :=
  (summable_series hw 2).hasSum.mul_left _

/-- Oddness of the conformal map. -/
theorem F_odd (w : ℂ) : F (-w) = -F w := by
  have ht : ∀ k, term 2 k (-w) = -term 2 k w := by
    intro k
    simp [term, pow_add, pow_mul, neg_div]
  simp only [F, series, ht, tsum_neg, mul_neg]

/-- Conjugation symmetry of the conformal map. -/
theorem F_conj (w : ℂ) : F (starRingEnd ℂ w) = starRingEnd ℂ (F w) := by
  simp only [F, series, term, map_mul, map_div₀, map_pow, map_ofNat,
    map_natCast, Complex.conj_ofReal, Complex.conj_tsum]

/-- The logarithmic derivative formula has a removable limit at zero. -/
theorem log_formula_limit_zero :
    Filter.Tendsto (fun w : ℂ =>
      4/((Real.pi : ℂ)^2*w) * Complex.log ((1+w)/(1-w)))
      (𝓝[≠] 0) (𝓝 (8/(Real.pi : ℂ)^2)) := by
  have hh : Filter.Tendsto (fun w : ℂ => H w / w) (𝓝[≠] 0) (𝓝 1) := by
    simpa [H, series_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
      using (hasDerivAt_H (w := 0) (by simp)).tendsto_slope_zero
  have hl : Filter.Tendsto (fun w : ℂ => (8/(Real.pi : ℂ)^2) * (H w/w))
      (𝓝[≠] 0) (𝓝 (8/(Real.pi : ℂ)^2)) := by
    simpa using tendsto_const_nhds.mul hh
  have hdisk : ∀ᶠ w : ℂ in 𝓝[≠] 0, ‖w‖ < 1 := by
    have hb : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (by simp)
    exact Filter.mem_of_superset (nhdsWithin_le_nhds hb) (by intro w hw; simpa using hw)
  apply hl.congr'
  filter_upwards [hdisk] with w hw
  rw [show Complex.log ((1+w)/(1-w)) = 2*H w from (two_H_eq_log hw).symm]
  field_simp
  ring

/-- The conformal series, its derivative including zero,
nonvanishing, and the logarithm branch domain. -/
theorem conformal_series_main (w : ℂ) (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ => (8/(Real.pi : ℂ)^2) *
      (w^(2*k+1) / ((2*k+1 : ℕ) : ℂ)^2)) (F w) ∧
    HasDerivAt F (if w = 0 then 8/(Real.pi : ℂ)^2
      else 4/((Real.pi : ℂ)^2*w) * Complex.log ((1+w)/(1-w))) w ∧
    deriv F w ≠ 0 ∧ 0 < ((1+w)/(1-w)).re := by
  refine ⟨hasSum_F hw, ?_, deriv_F_ne_zero hw, cayley_re_pos hw⟩
  by_cases h : w = 0
  · subst w
    simpa using hasDerivAt_F_zero
  · simpa [h] using hasDerivAt_F_log hw h

end MahlerConformal

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.AngularGeometry -/
section
namespace OAI

/-! Angular geometry of the conformal series. -/

noncomputable section
open Complex Set Metric
open scoped Topology
namespace MahlerConformal

def polar (r θ : ℝ) : ℂ := r * Complex.exp (θ * I)
def Q (r θ : ℝ) : ℝ := (F (polar r θ)).re
def S (r θ : ℝ) : ℝ := (F (polar r θ)).im
def B (r θ : ℝ) : ℝ := 4 / Real.pi^2 * Real.arctan (2*r*Real.sin θ/(1-r^2))

lemma norm_polar {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polar r θ‖ = r := by
  simp [polar, Complex.norm_exp, abs_of_nonneg hr]

lemma polar_ne_zero {r : ℝ} (hr : 0 < r) (θ : ℝ) : polar r θ ≠ 0 := by
  exact norm_pos_iff.mp (by rw [norm_polar hr.le]; exact hr)

lemma polar_re (r θ : ℝ) : (polar r θ).re = r * Real.cos θ := by
  simp [polar]

lemma polar_im (r θ : ℝ) : (polar r θ).im = r * Real.sin θ := by
  simp [polar]

lemma hasDerivAt_polar_complex (r : ℝ) (z : ℂ) :
    HasDerivAt (fun t : ℂ => (r : ℂ) * Complex.exp (t * I))
      (I * ((r : ℂ) * Complex.exp (z * I))) z := by
  simpa only [id_eq, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm] using
    (((hasDerivAt_id z).mul_const I).cexp.const_mul (r : ℂ))

lemma hasDerivAt_Q_arg {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    HasDerivAt (Q r) (-(4 / Real.pi^2) * (cayley (polar r θ)).arg) θ := by
  have hw : ‖polar r θ‖ < 1 := by rwa [norm_polar hr.le]
  have hd := ((hasDerivAt_F_log hw (polar_ne_zero hr θ)).comp (θ : ℂ)
    (hasDerivAt_polar_complex r θ)).real_of_complex
  have he : (4 / ((Real.pi : ℂ)^2 * polar r θ) * Complex.log (cayley (polar r θ))) *
      (I * polar r θ) = (4 / (Real.pi : ℂ)^2) * I * Complex.log (cayley (polar r θ)) := by
    field_simp [polar_ne_zero hr θ]
  change HasDerivAt (Q r) _ θ at hd
  change HasDerivAt (Q r) ((4 / ((Real.pi : ℂ)^2 * polar r θ) *
    Complex.log (cayley (polar r θ))) * (I * polar r θ)).re θ at hd
  rw [he] at hd
  simpa [Complex.mul_re, Complex.log_im, ← Complex.ofReal_pow, ← Complex.ofReal_div] using hd

/-- The principal branch gives arctan, rather than an angle modulo pi. -/
lemma arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  rw [← Complex.tan_arg]
  exact (Real.arctan_tan
    (Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hz))
    (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hz))).symm

lemma cayley_im_div_re {w : ℂ} (hw : ‖w‖ < 1) :
    (cayley w).im / (cayley w).re = 2*w.im/(1-‖w‖^2) := by
  have hden : Complex.normSq (1-w) ≠ 0 :=
    (Complex.normSq_pos.mpr (one_sub_ne hw)).ne'
  have hs : ‖w‖^2 = w.re^2 + w.im^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hn : 1-‖w‖^2 ≠ 0 := by nlinarith [norm_nonneg w]
  have hre : (cayley w).re = (1-‖w‖^2)/Complex.normSq (1-w) := by
    simp only [cayley, Complex.div_re, Complex.add_re, Complex.sub_re,
      Complex.one_re, Complex.add_im, Complex.sub_im, Complex.one_im]
    rw [hs]
    ring
  have him : (cayley w).im = 2*w.im/Complex.normSq (1-w) := by
    simp only [cayley, Complex.div_im, Complex.add_re, Complex.sub_re,
      Complex.one_re, Complex.add_im, Complex.sub_im, Complex.one_im]
    ring
  rw [hre, him]
  field_simp

/-- The branch-sensitive angular identity. -/
theorem arg_cayley_polar {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    (cayley (polar r θ)).arg = Real.arctan (2*r*Real.sin θ/(1-r^2)) := by
  have hw : ‖polar r θ‖ < 1 := by rwa [norm_polar hr.le]
  rw [arg_eq_arctan_of_re_pos (cayley_re_pos hw), cayley_im_div_re hw,
    norm_polar hr.le, polar_im]
  congr 1
  ring

/-- The derivative of the series' real part is minus B. -/
theorem hasDerivAt_Q {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    HasDerivAt (Q r) (-B r θ) θ := by
  simpa only [arg_cayley_polar hr hr1, B, neg_mul] using hasDerivAt_Q_arg hr hr1 θ

theorem neg_deriv_Q_eq_B {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    -deriv (Q r) θ = B r θ := by rw [(hasDerivAt_Q hr hr1 θ).deriv, neg_neg]

theorem B_pos {r θ : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hθ : 0 < θ) (hθπ : θ < Real.pi) : 0 < B r θ := by
  unfold B
  apply mul_pos (div_pos (by norm_num) (sq_pos_of_pos Real.pi_pos))
  apply Real.arctan_pos.mpr
  exact div_pos (mul_pos (mul_pos (by norm_num) hr) (Real.sin_pos_of_pos_of_lt_pi hθ hθπ))
    (by nlinarith)

theorem B_lt_two_div_pi (r θ : ℝ) : B r θ < 2 / Real.pi := by
  have h := mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two (2*r*Real.sin θ/(1-r^2)))
    (show 0 < 4 / Real.pi^2 by positivity)
  have he : 4 / Real.pi^2 * (Real.pi/2) = 2/Real.pi := by field_simp; ring
  simpa only [B, he] using h

/-- Strict decrease includes the semicircle endpoints, whose derivatives vanish. -/
theorem Q_strictAntiOn {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    StrictAntiOn (Q r) (Icc 0 Real.pi) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun θ _ => (hasDerivAt_Q hr hr1 θ).continuousAt.continuousWithinAt)
  intro θ hθ
  rw [interior_Icc] at hθ
  rw [(hasDerivAt_Q hr hr1 θ).deriv]
  exact neg_neg_of_pos (B_pos hr hr1 hθ.1 hθ.2)

lemma polar_zero (r : ℝ) : polar r 0 = (r : ℂ) := by simp [polar]

lemma polar_pi (r : ℝ) : polar r Real.pi = -(r : ℂ) := by simp [polar]

lemma polar_pi_sub (r θ : ℝ) : polar r (Real.pi-θ) = -starRingEnd ℂ (polar r θ) := by
  apply Complex.ext <;> simp [polar_re, polar_im, Real.cos_pi_sub, Real.sin_pi_sub]

lemma F_real_im (r : ℝ) : (F (r : ℂ)).im = 0 := by
  have h := congrArg Complex.im (F_conj (r : ℂ))
  simp only [Complex.conj_ofReal, Complex.conj_im] at h
  linarith

theorem Q_zero (r : ℝ) : Q r 0 = (F (r : ℂ)).re := by rw [Q, polar_zero]

theorem Q_pi (r : ℝ) : Q r Real.pi = -(F (r : ℂ)).re := by
  rw [Q, polar_pi, F_odd, Complex.neg_re]

theorem Q_pi_sub (r θ : ℝ) : Q r (Real.pi-θ) = -Q r θ := by
  simp only [Q, polar_pi_sub, F_odd, F_conj, Complex.neg_re, Complex.conj_re]

theorem Q_pi_div_two (r : ℝ) : Q r (Real.pi/2) = 0 := by
  have h := Q_pi_sub r (Real.pi/2)
  rw [show Real.pi-Real.pi/2 = Real.pi/2 by ring] at h
  linarith

theorem S_zero (r : ℝ) : S r 0 = 0 := by rw [S, polar_zero, F_real_im]

theorem S_pi (r : ℝ) : S r Real.pi = 0 := by
  rw [S, polar_pi, F_odd, Complex.neg_im, F_real_im, neg_zero]

theorem Q_mem_Ioo {r θ : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    Q r θ ∈ Ioo (-(F (r : ℂ)).re) (F (r : ℂ)).re := by
  have ha := Q_strictAntiOn hr hr1
  constructor
  · simpa only [Q_pi] using ha ⟨hθ.le, hθπ.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθπ
  · simpa only [Q_zero] using ha ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.le, hθπ.le⟩ hθ

/-- Existence and uniqueness of the angle at a fixed radius.
The endpoint condition is stated with F(r) itself, with no radial theorem assumed. -/
theorem existsUnique_angle {r q : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hq : -(F (r : ℂ)).re < q) (hq' : q < (F (r : ℂ)).re) :
    ∃! θ : ℝ, θ ∈ Ioo 0 Real.pi ∧ Q r θ = q := by
  have hcont : ContinuousOn (Q r) (Icc 0 Real.pi) :=
    fun θ _ => (hasDerivAt_Q hr hr1 θ).continuousAt.continuousWithinAt
  obtain ⟨θ, hθ, he⟩ := intermediate_value_Icc' Real.pi_pos.le hcont
    (show q ∈ Icc (Q r Real.pi) (Q r 0) by simpa [Q_zero, Q_pi] using And.intro hq.le hq'.le)
  have hi : θ ∈ Ioo 0 Real.pi := by
    constructor
    · refine lt_of_le_of_ne hθ.1 ?_
      intro h
      subst θ
      rw [Q_zero] at he
      linarith
    · refine lt_of_le_of_ne hθ.2 ?_
      intro h
      subst θ
      rw [Q_pi] at he
      linarith
  refine ⟨θ, ⟨hi, he⟩, ?_⟩
  intro φ hφ
  exact (Q_strictAntiOn hr hr1).injOn ⟨hφ.1.1.le, hφ.1.2.le⟩ hθ (hφ.2.trans he.symm)

theorem Q_pos_iff {r θ : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hθ : θ ∈ Icc 0 Real.pi) : 0 < Q r θ ↔ θ < Real.pi/2 := by
  have hm : Real.pi/2 ∈ Icc (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  constructor
  · intro h
    by_contra hn
    have hle := (Q_strictAntiOn hr hr1).antitoneOn hm hθ (le_of_not_gt hn)
    rw [Q_pi_div_two] at hle
    linarith
  · intro h
    simpa only [Q_pi_div_two] using Q_strictAntiOn hr hr1 hθ hm h

/-- Reflection reduces an upper-semicircle angle to [0, pi/2], and Q to |Q|. -/
theorem Q_min_angle {r θ : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hθ : θ ∈ Icc 0 Real.pi) :
    Q r (min θ (Real.pi-θ)) = |Q r θ| := by
  by_cases h : θ ≤ Real.pi/2
  · rw [min_eq_left (by linarith)]
    apply (abs_of_nonneg _).symm
    have hh := (Q_strictAntiOn hr hr1).antitoneOn hθ
      (show Real.pi/2 ∈ Icc (0 : ℝ) Real.pi from ⟨by positivity, by linarith [Real.pi_pos]⟩) h
    simpa only [Q_pi_div_two] using hh
  · rw [min_eq_right (by linarith), Q_pi_sub]
    apply (abs_of_nonpos _).symm
    have hh := (Q_strictAntiOn hr hr1).antitoneOn
      (show Real.pi/2 ∈ Icc (0 : ℝ) Real.pi from ⟨by positivity, by linarith [Real.pi_pos]⟩)
      hθ (by linarith)
    simpa only [Q_pi_div_two] using hh

end MahlerConformal

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ConformalInjectivity -/
section
namespace OAI

noncomputable section
open Complex Set Metric
open scoped Topology
namespace MahlerConformal

lemma norm_add_sub_sq (w : ℂ) : ‖1+w‖^2 - ‖1-w‖^2 = 4*w.re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  ring

lemma re_mul_log_cayley_pos {w : ℂ} (hw : ‖w‖ < 1) (hx : w.re ≠ 0) :
    0 < w.re * (Complex.log (cayley w)).re := by
  have hnum : 0 < ‖1+w‖ := norm_pos_iff.mpr (one_add_ne hw)
  have hden : 0 < ‖1-w‖ := norm_pos_iff.mpr (one_sub_ne hw)
  have hn := norm_add_sub_sq w
  rw [Complex.log_re, cayley, norm_div]
  rcases lt_or_gt_of_ne hx with hx | hx
  · have hc : ‖1+w‖/‖1-w‖ < 1 := (div_lt_one hden).mpr (by nlinarith)
    exact mul_pos_of_neg_of_neg hx (Real.log_neg (div_pos hnum hden) hc)
  · have hc : 1 < ‖1+w‖/‖1-w‖ := (one_lt_div hden).mpr (by nlinarith)
    exact mul_pos hx (Real.log_pos hc)

lemma re_mul_log_cayley_nonneg {w : ℂ} (hw : ‖w‖ < 1) :
    0 ≤ w.re * (Complex.log (cayley w)).re := by
  by_cases hx : w.re = 0
  · simp [hx]
  · exact (re_mul_log_cayley_pos hw hx).le

lemma im_mul_arg_cayley_pos {w : ℂ} (hw : ‖w‖ < 1) (hy : w.im ≠ 0) :
    0 < w.im * (cayley w).arg := by
  have hd : 0 < 1-‖w‖^2 := by nlinarith [norm_nonneg w]
  rw [arg_eq_arctan_of_re_pos (cayley_re_pos hw), cayley_im_div_re hw]
  rcases lt_or_gt_of_ne hy with hy | hy
  · exact mul_pos_of_neg_of_neg hy
      (Real.arctan_lt_zero.mpr (div_neg_of_neg_of_pos (by linarith) hd))
  · exact mul_pos hy (Real.arctan_pos.mpr (div_pos (by linarith) hd))

lemma im_mul_arg_cayley_nonneg {w : ℂ} (hw : ‖w‖ < 1) :
    0 ≤ w.im * (cayley w).arg := by
  by_cases hy : w.im = 0
  · simp [hy]
  · exact (im_mul_arg_cayley_pos hw hy).le

/-- A consequence of the derivative formula on the full disk, used for injectivity.
This is not a formula for M'(r), nor does it assume univalence. -/
theorem deriv_F_re_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (deriv F w).re := by
  have hc : (4/(Real.pi : ℂ)^2) = ((4/Real.pi^2 : ℝ) : ℂ) := by push_cast; rfl
  by_cases hw0 : w = 0
  · subst w
    rw [hasDerivAt_F_zero.deriv]
    have he : (8/(Real.pi : ℂ)^2) = ((8/Real.pi^2 : ℝ) : ℂ) := by push_cast; rfl
    rw [he, Complex.ofReal_re]
    positivity
  have he : deriv F w = (4/(Real.pi : ℂ)^2)*(Complex.log (cayley w)/w) := by
    rw [(hasDerivAt_F_log hw hw0).deriv]
    dsimp [cayley]
    field_simp
  rw [he, hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  apply mul_pos (by positivity)
  rw [Complex.div_re, ← add_div]
  apply div_pos _ (Complex.normSq_pos.mpr hw0)
  have hx := re_mul_log_cayley_nonneg hw
  have hy := im_mul_arg_cayley_nonneg hw
  rw [Complex.log_im]
  by_cases hx0 : w.re = 0
  · have hy0 : w.im ≠ 0 := by
      intro hy0
      apply hw0
      apply Complex.ext <;> simp [hx0, hy0]
    have hp := im_mul_arg_cayley_pos hw hy0
    nlinarith
  · have hp := re_mul_log_cayley_pos hw hx0
    nlinarith

lemma segment_mem_disk {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    {t : ℝ} (ht : t ∈ Icc 0 1) : ‖a+(t : ℂ)*(b-a)‖ < 1 := by
  have hc := (convex_ball (0 : ℂ) (1 : ℝ)) (by simpa using ha) (by simpa using hb)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have he : (1-t) • a + t • b = a+(t : ℂ)*(b-a) := by
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [he] at hc
  simpa using hc

/-- Injectivity on the exact open unit disk, with no assumed inverse or central
univalence theorem. Positive real derivative makes the segment projection strict. -/
theorem F_injOn_disk : Set.InjOn F (ball (0 : ℂ) 1) := by
  intro a ha b hb hab
  by_contra hne
  have ha' : ‖a‖ < 1 := by simpa using ha
  have hb' : ‖b‖ < 1 := by simpa using hb
  have hd : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let g : ℝ → ℝ := fun t => (F (a+(t : ℂ)*(b-a))/(b-a)).re
  have hg : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g (deriv F (a+(t : ℂ)*(b-a))).re t := by
    intro t ht
    have hw := segment_mem_disk ha' hb' ht
    have hf := (hasDerivAt_F_series hw).differentiableAt.hasDerivAt
    have hline : HasDerivAt (fun z : ℂ => a+z*(b-a)) (b-a) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const (b-a)).const_add a
    have hs := ((hf.comp (t : ℂ) hline).div_const (b-a)).real_of_complex
    have he : (deriv F (a+(t : ℂ)*(b-a))*(b-a))/(b-a) =
        deriv F (a+(t : ℂ)*(b-a)) := mul_div_cancel_right₀ _ hd
    change HasDerivAt g _ t at hs
    rwa [he] at hs
  have hm : StrictMonoOn g (Icc (0 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hg t ht').deriv]
    exact deriv_F_re_pos (segment_mem_disk ha' hb' ht')
  have hlt := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  dsimp [g] at hlt
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at hlt
  rw [hab] at hlt
  exact lt_irrefl _ hlt

end MahlerConformal

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.AngularIntegrals -/
section
namespace OAI

/-! Angular integral and sine estimate. -/

noncomputable section
open Complex Set MeasureTheory
open scoped Topology
namespace MahlerConformal

lemma continuous_B (r : ℝ) : Continuous (B r) := by
  unfold B
  fun_prop

/-- Fundamental theorem of calculus for the actual angular derivative. -/
theorem integral_B {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (a b : ℝ) :
    (∫ θ in a..b, B r θ) = Q r a - Q r b := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun θ => -Q r θ) (f' := B r)
    (fun θ (_ : θ ∈ uIcc a b) => by
      convert (hasDerivAt_Q hr hr1 θ).neg using 1
      simp only [neg_neg])
    (show IntervalIntegrable (B r) volume a b from (continuous_B r).intervalIntegrable a b)
  simpa only [neg_neg, neg_sub_neg] using h

/-- The normalization identity for the angular integral. -/
theorem integral_B_semicircle {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (∫ θ in (0 : ℝ)..Real.pi, B r θ) = 2*(F (r : ℂ)).re := by
  rw [integral_B hr hr1, Q_zero, Q_pi]
  ring

lemma arctan_le_self_nonneg {v : ℝ} (hv : 0 ≤ v) : Real.arctan v ≤ v := by
  simpa only [Real.tan_arctan] using
    Real.le_tan (Real.arctan_nonneg.mpr hv) (Real.arctan_lt_pi_div_two v)

lemma B_le_linear {r θ : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hθ : θ ∈ Icc 0 Real.pi) :
    B r θ ≤ (8*r/(Real.pi^2*(1-r^2))) * θ := by
  have hd : 0 < 1-r^2 := by nlinarith
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hv : 0 ≤ 2*r*Real.sin θ/(1-r^2) := by positivity
  calc
    B r θ ≤ 4/Real.pi^2 * (2*r*Real.sin θ/(1-r^2)) :=
      mul_le_mul_of_nonneg_left (arctan_le_self_nonneg hv) (by positivity)
    _ ≤ 4/Real.pi^2 * (2*r*θ/(1-r^2)) := by
      gcongr
      exact Real.sin_le hθ.1
    _ = _ := by field_simp; ring

/-- The quadratic angular estimate, with C=4/pi². -/
theorem Q_drop_le_quadratic {r d : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hd : d ∈ Icc 0 Real.pi) :
    (F (r : ℂ)).re - Q r d ≤ 4*r*d^2/(Real.pi^2*(1-r^2)) := by
  let c : ℝ := 8*r/(Real.pi^2*(1-r^2))
  have hi : (∫ θ in (0 : ℝ)..d, c*θ) = c*d^2/2 := by
    have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ : ℝ => c*θ^2/2) (f' := fun θ => c*θ)
      (fun θ (_ : θ ∈ uIcc 0 d) => by
        convert ((hasDerivAt_pow 2 θ).const_mul c).div_const 2 using 1 ; first | rfl | ring)
      (show IntervalIntegrable (fun θ => c*θ) volume 0 d from
        (continuous_const.mul continuous_id).intervalIntegrable 0 d)
    simpa using ht
  have hle := intervalIntegral.integral_mono_on (μ := volume) hd.1
    ((continuous_B r).intervalIntegrable 0 d)
    ((continuous_const.mul continuous_id : Continuous (fun θ : ℝ => c*θ)).intervalIntegrable 0 d)
    (fun θ (hθ : θ ∈ Icc 0 d) => B_le_linear hr hr1 ⟨hθ.1, hθ.2.trans hd.2⟩)
  simp only [Pi.mul_apply] at hle
  change (∫ θ in (0 : ℝ)..d, B r θ) ≤ (∫ θ in (0 : ℝ)..d, c * θ) at hle
  rw [integral_B hr hr1, Q_zero, hi] at hle
  change (F (r : ℂ)).re - Q r d ≤ c*d^2/2 at hle
  have he : c*d^2/2 = 4*r*d^2/(Real.pi^2*(1-r^2)) := by dsimp [c]; ring
  rwa [he] at hle

/-- The reflected angle gives the sine estimate with the explicit
absolute constant c=1. This theorem is about F itself and assumes no inverse map. -/
theorem sine_bound {r θ : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hθ : θ ∈ Icc 0 Real.pi) :
    Real.sqrt ((1-r^2)*((F (r : ℂ)).re - |Q r θ|)/r) ≤ Real.sin θ := by
  let d := min θ (Real.pi-θ)
  have hd0 : 0 ≤ d := le_min hθ.1 (sub_nonneg.mpr hθ.2)
  have hdπ : d ≤ Real.pi/2 := by
    dsimp [d]
    by_cases h : θ ≤ Real.pi/2
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hd : d ∈ Icc 0 Real.pi := ⟨hd0, hdπ.trans (by linarith [Real.pi_pos])⟩
  have hsin : Real.sin d = Real.sin θ := by
    dsimp [d]
    rcases le_total θ (Real.pi-θ) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, Real.sin_pi_sub]
  have hdrop := Q_drop_le_quadratic hr hr1 hd
  rw [Q_min_angle hr hr1 hθ] at hdrop
  have hden : 0 < Real.pi^2*(1-r^2) := mul_pos (sq_pos_of_pos Real.pi_pos) (by nlinarith)
  have hsqrt : Real.sqrt ((1-r^2)*((F (r : ℂ)).re - |Q r θ|)/r) ≤ 2/Real.pi*d := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hh := (le_div_iff₀ hden).mp hdrop
    apply (div_le_iff₀ hr).mpr
    have he : (2/Real.pi*d)^2*r * Real.pi^2 = 4*r*d^2 := by field_simp; ring
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos Real.pi_pos)).mp
    nlinarith
  exact hsqrt.trans (hsin ▸ Real.mul_le_sin hd0 hdπ)

end MahlerConformal

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.AngularEndpoint -/
section
namespace OAI

/-! The bounded-convergence normalization M(r) → 1. -/

noncomputable section
open Complex Set MeasureTheory Filter
open scoped Topology
namespace MahlerConformal

lemma eventually_radius : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one

lemma B_nonneg {r θ : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hθ : θ ∈ Icc 0 Real.pi) : 0 ≤ B r θ := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hd : 0 < 1-r^2 := by nlinarith
  unfold B
  apply mul_nonneg (by positivity)
  apply Real.arctan_nonneg.mpr
  positivity

/-- Pointwise interior-angle limit; the endpoint angles are intentionally excluded. -/
theorem B_tendsto_one {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    Tendsto (fun r => B r θ) (𝓝[<] 1) (𝓝 (2/Real.pi)) := by
  have hid : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hd0 : Tendsto (fun r : ℝ => 1-r^2) (𝓝[<] 1) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hid.pow 2)
  have hd : Tendsto (fun r : ℝ => 1-r^2) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hd0, ?_⟩
    filter_upwards [eventually_radius] with r hr
    change 0 < 1-r^2
    nlinarith [hr.1, hr.2]
  have hn : Tendsto (fun r : ℝ => 2*r*Real.sin θ) (𝓝[<] 1) (𝓝 (2*Real.sin θ)) := by
    simpa using (tendsto_const_nhds.mul hid).mul_const (Real.sin θ)
  have hv : Tendsto (fun r : ℝ => 2*r*Real.sin θ/(1-r^2)) (𝓝[<] 1) atTop := by
    simpa only [div_eq_mul_inv, Pi.inv_apply] using hn.pos_mul_atTop
      (mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi hθ hθπ))
      hd.inv_tendsto_nhdsGT_zero
  have ha := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hv).const_mul
    (4/Real.pi^2)
  have he : 4/Real.pi^2*(Real.pi/2) = 2/Real.pi := by field_simp; ring
  simpa only [B, he, Function.comp_apply] using ha

/-- Bounded convergence applied to the actual angular speed of F. -/
theorem integral_B_tendsto_one :
    Tendsto (fun r => ∫ θ in (0 : ℝ)..Real.pi, B r θ) (𝓝[<] 1) (𝓝 2) := by
  have ht := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := 0) (b := Real.pi) (F := B) (f := fun _ => 2/Real.pi)
    (fun _ => 2/Real.pi)
    (Filter.Eventually.of_forall fun r => (continuous_B r).aestronglyMeasurable)
    (by
      filter_upwards [eventually_radius] with r hr
      exact Filter.Eventually.of_forall fun θ hθ => by
        rw [uIoc_of_le Real.pi_pos.le] at hθ
        rw [Real.norm_eq_abs, abs_of_nonneg (B_nonneg hr.1 hr.2 ⟨hθ.1.le, hθ.2⟩)]
        exact (B_lt_two_div_pi r θ).le)
    (intervalIntegrable_const)
    (by
      filter_upwards [(Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := Real.pi))] with θ heq
      intro hθ
      rw [uIoc_of_le Real.pi_pos.le] at hθ
      have hi : θ ∈ Ioo (0 : ℝ) Real.pi := heq.mpr hθ
      exact B_tendsto_one hi.1 hi.2)
  have he : (∫ _θ in (0 : ℝ)..Real.pi, 2/Real.pi) = 2 := by
    simp [intervalIntegral.integral_const, smul_eq_mul, Real.pi_ne_zero]
  rwa [he] at ht

/-- The real part of M(r)=F(r) tends to 1.
No radial derivative or assumed endpoint normalization is used. -/
theorem F_real_tendsto_one :
    Tendsto (fun r : ℝ => (F (r : ℂ)).re) (𝓝[<] 1) (𝓝 1) := by
  have ht := integral_B_tendsto_one.div_const 2
  have he : ∀ᶠ r : ℝ in 𝓝[<] 1,
      (∫ θ in (0 : ℝ)..Real.pi, B r θ)/2 = (F (r : ℂ)).re := by
    filter_upwards [eventually_radius] with r hr
    rw [integral_B_semicircle hr.1 hr.2]
    ring
  simpa using ht.congr' he

end MahlerConformal

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.AngularStrip -/
section
namespace OAI

/-! Real-part image and real preimages of the conformal map. -/

noncomputable section
open Complex Set MeasureTheory Filter Metric
open scoped Topology
namespace MahlerConformal

lemma F_real_pos {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : 0 < (F (r : ℂ)).re := by
  have h := Q_mem_Ioo hr hr1 Real.pi_div_two_pos (by linarith [Real.pi_pos])
  rw [Q_pi_div_two] at h
  exact h.2

lemma F_real_lt_one {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : (F (r : ℂ)).re < 1 := by
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := B r) (g := fun _ => 2/Real.pi) Real.pi_pos (continuous_B r).continuousOn
    continuous_const.continuousOn (fun θ _ => (B_lt_two_div_pi r θ).le)
    ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, B_lt_two_div_pi r 0⟩
  rw [integral_B_semicircle hr hr1] at hi
  have he : (∫ _θ in (0 : ℝ)..Real.pi, 2/Real.pi) = 2 := by
    simp [intervalIntegral.integral_const, smul_eq_mul, Real.pi_ne_zero]
  rw [he] at hi
  linarith

lemma polar_neg_angle (r θ : ℝ) : polar r (-θ) = starRingEnd ℂ (polar r θ) := by
  apply Complex.ext <;> simp [polar_re, polar_im, Real.cos_neg, Real.sin_neg]

lemma Q_neg_angle (r θ : ℝ) : Q r (-θ) = Q r θ := by
  simp only [Q, polar_neg_angle, F_conj, Complex.conj_re]

lemma Q_mem_Icc {r θ : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hθ : θ ∈ Icc 0 Real.pi) :
    Q r θ ∈ Icc (-(F (r : ℂ)).re) (F (r : ℂ)).re := by
  have ha := (Q_strictAntiOn hr hr1).antitoneOn
  exact ⟨by simpa only [Q_pi] using ha hθ ⟨Real.pi_pos.le, le_rfl⟩ hθ.2,
    by simpa only [Q_zero] using ha ⟨le_rfl, Real.pi_pos.le⟩ hθ hθ.1⟩

/-- Every image point has real part in the strip. -/
theorem F_re_mem_strip {w : ℂ} (hw : ‖w‖ < 1) : (F w).re ∈ Ioo (-1 : ℝ) 1 := by
  by_cases hw0 : w = 0
  · simp [hw0, F_zero]
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hp : polar ‖w‖ w.arg = w := Complex.norm_mul_exp_arg_mul_I w
  have hθ : |w.arg| ∈ Icc (0 : ℝ) Real.pi := by
    refine ⟨abs_nonneg _, abs_le.mpr ⟨?_, Complex.arg_le_pi w⟩⟩
    exact (Complex.neg_pi_lt_arg w).le
  have he : Q ‖w‖ |w.arg| = (F w).re := by
    rcases le_total 0 w.arg with h | h
    · rw [abs_of_nonneg h, Q, hp]
    · rw [abs_of_nonpos h, Q_neg_angle, Q, hp]
  have hb := Q_mem_Icc hr hw hθ
  rw [he] at hb
  have hm := F_real_lt_one hr hw
  constructor <;> linarith [hb.1, hb.2]

/-- Every strip real part has its unique angular preimage for all sufficiently
large radii below one. No radial monotonicity theorem is assumed. -/
theorem eventually_existsUnique_angle {q : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 1) :
    ∀ᶠ r : ℝ in 𝓝[<] 1, ∃! θ : ℝ, θ ∈ Ioo 0 Real.pi ∧ Q r θ = q := by
  have hqa : |q| < 1 := abs_lt.mpr ⟨by linarith [hq.1], hq.2⟩
  have he : ∀ᶠ r : ℝ in 𝓝[<] 1, |q| < (F (r : ℂ)).re :=
    F_real_tendsto_one.eventually (eventually_gt_nhds hqa)
  filter_upwards [eventually_radius, he] with r hr h
  exact existsUnique_angle hr.1 hr.2 (by linarith [neg_abs_le q]) (lt_of_le_of_lt (le_abs_self q) h)

lemma continuousOn_F_real {r : ℝ} (_hr0 : 0 ≤ r) (hr1 : r < 1) :
    ContinuousOn (fun t : ℝ => (F (t : ℂ)).re) (Icc 0 r) := by
  intro t ht
  have hw : ‖(t : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2.trans_lt hr1
  exact (hasDerivAt_F_series hw).real_of_complex.continuousAt.continuousWithinAt

/-- Every point on the real interval (-1,1) is the actual value F(t) at a real
point t in the disk. This is existence only; it does not assert univalence. -/
theorem exists_real_preimage {q : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 1) :
    ∃ t : ℝ, t ∈ Ioo (-1 : ℝ) 1 ∧ F (t : ℂ) = (q : ℂ) := by
  have hqa : |q| < 1 := abs_lt.mpr ⟨by linarith [hq.1], hq.2⟩
  have he : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo 0 1 ∧ |q| < (F (r : ℂ)).re :=
    eventually_radius.and (F_real_tendsto_one.eventually (eventually_gt_nhds hqa))
  obtain ⟨r, hr, hqr⟩ := he.exists
  obtain ⟨t, ht, hte⟩ := intermediate_value_Icc hr.1.le (continuousOn_F_real hr.1.le hr.2)
    (show |q| ∈ Icc (F (0 : ℂ)).re (F (r : ℂ)).re by simpa [F_zero] using And.intro (abs_nonneg q) hqr.le)
  have hF : F (t : ℂ) = ((|q| : ℝ) : ℂ) := by
    apply Complex.ext
    · exact hte
    · simpa using F_real_im t
  by_cases hq0 : 0 ≤ q
  · refine ⟨t, ⟨by linarith [ht.1], ht.2.trans_lt hr.2⟩, ?_⟩
    simpa only [abs_of_nonneg hq0] using hF
  · refine ⟨-t, ⟨by linarith [ht.2, hr.2], by linarith [ht.1]⟩, ?_⟩
    rw [Complex.ofReal_neg, F_odd, hF, abs_of_neg (lt_of_not_ge hq0)]
    simp

/-- The set of real parts of the image is exactly (-1,1).
This does not assert that each vertical fiber is an interval. -/
theorem image_re_F_disk : Complex.re '' (F '' ball (0 : ℂ) 1) = Ioo (-1 : ℝ) 1 := by
  ext q
  constructor
  · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩
    exact F_re_mem_strip (by simpa using hw)
  · intro hq
    obtain ⟨t, ht, hF⟩ := exists_real_preimage hq
    refine ⟨(q : ℂ), ⟨(t : ℂ), ?_, hF⟩, by simp⟩
    simp only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩

end MahlerConformal

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ConformalInverse -/
section
namespace OAI

/-! The biholomorphic map and its inverse.
The vertical interval property and P_m estimates are not asserted here. -/

noncomputable section
open Complex Set Metric Filter
open scoped Topology
namespace MahlerConformal

def Omega : Set ℂ := F '' ball (0 : ℂ) 1
def inverseF : ℂ → ℂ := Function.invFunOn F (ball (0 : ℂ) 1)

lemma inverseF_mem {u : ℂ} (hu : u ∈ Omega) : inverseF u ∈ ball (0 : ℂ) 1 :=
  Function.invFunOn_mem hu

lemma inverseF_right {u : ℂ} (hu : u ∈ Omega) : F (inverseF u) = u :=
  Function.invFunOn_eq hu

lemma inverseF_left {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : inverseF (F w) = w :=
  F_injOn_disk.leftInvOn_invFunOn hw

lemma hasStrictDerivAt_F {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    HasStrictDerivAt F (deriv F w) w :=
  (differentiableOn_F.analyticAt (isOpen_ball.mem_nhds hw)).hasStrictDerivAt

theorem isOpen_Omega : IsOpen Omega := by
  apply isOpen_iff_mem_nhds.mpr
  rintro u ⟨w, hw, rfl⟩
  rw [← (hasStrictDerivAt_F hw).map_nhds_eq (deriv_F_ne_zero (by simpa using hw))]
  change F ⁻¹' Omega ∈ 𝓝 w
  apply Filter.mem_of_superset (isOpen_ball.mem_nhds hw)
  intro z hz
  exact ⟨z, hz, rfl⟩

theorem isConnected_Omega : IsConnected Omega := by
  have hc : IsConnected (ball (0 : ℂ) 1) :=
    ⟨⟨0, by simp⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩
  exact hc.image F differentiableOn_F.continuousOn

/-- The selected inverse is holomorphic on its exact image domain, with the
reciprocal derivative. Its local inverse hypotheses follow from proved injectivity. -/
theorem hasDerivAt_inverseF {u : ℂ} (hu : u ∈ Omega) :
    HasDerivAt inverseF (deriv F (inverseF u))⁻¹ u := by
  have hw := inverseF_mem hu
  have hl : ∀ᶠ w in 𝓝 (inverseF u), inverseF (F w) = w := by
    filter_upwards [isOpen_ball.mem_nhds hw] with w hw
    exact inverseF_left hw
  have hd := (hasStrictDerivAt_F hw).to_local_left_inverse
    (deriv_F_ne_zero (by simpa using hw)) hl
  rw [inverseF_right hu] at hd
  exact hd.hasDerivAt

theorem differentiableOn_inverseF : DifferentiableOn ℂ inverseF Omega :=
  fun _ hu => (hasDerivAt_inverseF hu).differentiableAt.differentiableWithinAt

theorem inverseF_deriv_ne_zero {u : ℂ} (hu : u ∈ Omega) : deriv inverseF u ≠ 0 := by
  rw [(hasDerivAt_inverseF hu).deriv]
  exact inv_ne_zero (deriv_F_ne_zero (by simpa using inverseF_mem hu))

theorem Omega_conj {u : ℂ} (hu : u ∈ Omega) : starRingEnd ℂ u ∈ Omega := by
  obtain ⟨w, hw, rfl⟩ := hu
  refine ⟨starRingEnd ℂ w, ?_, F_conj w⟩
  simpa using hw

theorem inverseF_conj {u : ℂ} (hu : u ∈ Omega) :
    inverseF (starRingEnd ℂ u) = starRingEnd ℂ (inverseF u) := by
  apply F_injOn_disk (inverseF_mem (Omega_conj hu)) (by simpa using inverseF_mem hu)
  rw [inverseF_right (Omega_conj hu), F_conj, inverseF_right hu]

theorem zero_mem_Omega : (0 : ℂ) ∈ Omega := ⟨0, by simp, F_zero⟩

theorem inverseF_zero : inverseF 0 = 0 := by
  simpa only [F_zero] using inverseF_left (w := 0) (by simp)

theorem inverseF_eq_zero_iff {u : ℂ} (hu : u ∈ Omega) : inverseF u = 0 ↔ u = 0 := by
  constructor
  · intro h
    rw [← inverseF_right hu, h, F_zero]
  · intro h
    rw [h, inverseF_zero]

/-- The biholomorphic-map property of F.
No vertical fiber property or primitive estimate is hidden in this statement. -/
theorem conformal_biholomorphism :
    IsOpen Omega ∧ IsConnected Omega ∧
    Set.BijOn F (ball (0 : ℂ) 1) Omega ∧
    DifferentiableOn ℂ F (ball (0 : ℂ) 1) ∧
    DifferentiableOn ℂ inverseF Omega ∧
    Set.LeftInvOn inverseF F (ball (0 : ℂ) 1) ∧ Set.RightInvOn inverseF F Omega ∧
    F 0 = 0 ∧ deriv F 0 ≠ 0 ∧
    Complex.re '' Omega = Ioo (-1 : ℝ) 1 ∧ Set.MapsTo (starRingEnd ℂ) Omega Omega := by
  exact ⟨isOpen_Omega, isConnected_Omega,
    ⟨mapsTo_image _ _, F_injOn_disk, surjOn_image F _⟩,
    differentiableOn_F, differentiableOn_inverseF, fun _ => inverseF_left,
    fun _ => inverseF_right, F_zero, deriv_F_ne_zero (by simp), image_re_F_disk,
    fun _ => Omega_conj⟩

end MahlerConformal

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.VerticalRadius -/
section
namespace OAI

/-! Vertical geometry of the actual inverse. The squared inverse radius has
positive vertical derivative on the image of the upper half-disk. -/

noncomputable section
open Complex Set Metric
open scoped Topology
namespace MahlerConformal

def verticalRadiusSq (q ξ : ℝ) : ℝ := Complex.normSq (inverseF ((q : ℂ)+ξ*I))

lemma hasDerivAt_normSq {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun x => Complex.normSq (f x))
      (2*((f t).re*f'.re+(f t).im*f'.im)) t := by
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  convert (hre.mul hre).add (him.mul him) using 1 <;> (try rfl)
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, Function.comp_apply]
  ring

lemma im_polar_mul_deriv_F {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    (polar r θ * deriv F (polar r θ)).im = B r θ := by
  have hw : ‖polar r θ‖ < 1 := by rwa [norm_polar hr.le]
  rw [(hasDerivAt_F_log hw (polar_ne_zero hr θ)).deriv]
  have he : polar r θ * (4/((Real.pi : ℂ)^2*polar r θ)*Complex.log (cayley (polar r θ))) =
      ((4/Real.pi^2 : ℝ) : ℂ)*Complex.log (cayley (polar r θ)) := by
    push_cast
    field_simp [polar_ne_zero hr θ]
  change (polar r θ * (4/((Real.pi : ℂ)^2*polar r θ)*Complex.log (cayley (polar r θ)))).im = _
  rw [he, Complex.im_ofReal_mul, Complex.log_im, arg_cayley_polar hr hr1]
  rfl

/-- Differentiation in the actual vertical coordinate of Omega. -/
theorem hasDerivAt_verticalRadiusSq {q ξ : ℝ} (hu : (q : ℂ)+ξ*I ∈ Omega) :
    HasDerivAt (verticalRadiusSq q)
      (2*(inverseF ((q : ℂ)+ξ*I)*deriv F (inverseF ((q : ℂ)+ξ*I))).im /
        ‖deriv F (inverseF ((q : ℂ)+ξ*I))‖^2) ξ := by
  let w := inverseF ((q : ℂ)+ξ*I)
  let d := deriv F w
  have hl : HasDerivAt (fun z : ℂ => (q : ℂ)+z*I) I (ξ : ℂ) := by
    simpa using ((hasDerivAt_id (ξ : ℂ)).mul_const I).const_add (q : ℂ)
  have hf := ((hasDerivAt_inverseF hu).comp (ξ : ℂ) hl).comp_ofReal
  have hd : d⁻¹*I = I/d := by ring
  change HasDerivAt (fun t : ℝ => inverseF ((q : ℂ)+t*I)) (d⁻¹*I) ξ at hf
  rw [hd] at hf
  have hn := hasDerivAt_normSq hf
  change HasDerivAt (verticalRadiusSq q) (2*(w.re*(I/d).re+w.im*(I/d).im)) ξ at hn
  have he : 2*(w.re*(I/d).re+w.im*(I/d).im) = 2*(w*d).im/‖d‖^2 := by
    simp only [Complex.div_re, Complex.div_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_div, zero_add, sub_zero, Complex.mul_im,
      Complex.normSq_eq_norm_sq]
    ring
  rwa [he] at hn

lemma Q_add_S_I (r θ : ℝ) : (Q r θ : ℂ)+(S r θ : ℂ)*I = F (polar r θ) := by
  exact Complex.re_add_im _

/-- At each upper-semicircle image point, the inverse radius increases vertically.
This is the inverse differential form of the vertical-speed identity. -/
theorem hasDerivAt_verticalRadiusSq_polar {r θ : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    HasDerivAt (verticalRadiusSq (Q r θ))
      (2*B r θ/‖deriv F (polar r θ)‖^2) (S r θ) := by
  have hw : polar r θ ∈ ball (0 : ℂ) 1 := by simpa [norm_polar hr.le] using hr1
  have hu : (Q r θ : ℂ)+(S r θ : ℂ)*I ∈ Omega := by
    rw [Q_add_S_I]
    exact ⟨polar r θ, hw, rfl⟩
  have hd := hasDerivAt_verticalRadiusSq hu
  rw [Q_add_S_I, inverseF_left hw, im_polar_mul_deriv_F hr hr1] at hd
  exact hd

theorem verticalRadiusSq_polar {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    verticalRadiusSq (Q r θ) (S r θ) = r^2 := by
  unfold verticalRadiusSq
  rw [Q_add_S_I, inverseF_left (by simpa [norm_polar hr.le] using hr1),
    Complex.normSq_eq_norm_sq, norm_polar hr.le]

theorem verticalRadiusSq_deriv_pos {r θ : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    0 < deriv (verticalRadiusSq (Q r θ)) (S r θ) := by
  rw [(hasDerivAt_verticalRadiusSq_polar hr hr1).deriv]
  exact div_pos (mul_pos (by norm_num) (B_pos hr hr1 hθ hθπ))
    (sq_pos_of_pos (norm_pos_iff.mpr (deriv_F_ne_zero (by rwa [norm_polar hr.le]))))

end MahlerConformal

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ConformalRadialRegularity -/
section
namespace OAI

noncomputable section
open Complex Set Metric
open scoped Topology
namespace MahlerConformal

/-- The positive-real derivative yields a strictly positive projection on
any chord of the disk. -/
theorem F_chord_re_pos {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hab : a ≠ b) : 0 < ((F b - F a) / (b-a)).re := by
  have hd : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  let g : ℝ → ℝ := fun t => (F (a+(t : ℂ)*(b-a))/(b-a)).re
  have hg : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g (deriv F (a+(t : ℂ)*(b-a))).re t := by
    intro t ht
    have hf := (hasDerivAt_F_series (segment_mem_disk ha hb ht)).differentiableAt.hasDerivAt
    have hl : HasDerivAt (fun z : ℂ => a+z*(b-a)) (b-a) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const (b-a)).const_add a
    have h := ((hf.comp (t : ℂ) hl).div_const (b-a)).real_of_complex
    change HasDerivAt g _ t at h
    simpa only [mul_div_cancel_right₀ _ hd] using h
  have hm : StrictMonoOn g (Icc (0 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    intro t ht
    rw [(hg t (interior_subset ht)).deriv]
    exact deriv_F_re_pos (segment_mem_disk ha hb (interior_subset ht))
  have h := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  dsimp [g] at h
  simp only [zero_mul, add_zero,
    one_mul, add_sub_cancel] at h
  simpa only [sub_div, Complex.sub_re, sub_pos] using h

lemma F_re_mul_re_pos {w : ℂ} (hw : ‖w‖ < 1) (hx : w.re ≠ 0) :
    0 < (F w).re * w.re := by
  have hne : -starRingEnd ℂ w ≠ w := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.conj_re] at this
    exact hx (by linarith)
  have h := F_chord_re_pos (a := -starRingEnd ℂ w) (by simpa using hw) hw hne
  rw [F_odd, F_conj] at h
  simp only [Complex.div_re, Complex.sub_re, Complex.sub_im, Complex.neg_re,
    Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply] at h
  have hd : 0 < (w.re - -w.re) * (w.re - -w.re) + (w.im - - -w.im) * (w.im - - -w.im) := by
    nlinarith [sq_pos_of_ne_zero hx]
  rw [← add_div] at h
  have hp := (div_pos_iff.mp h)
  rcases hp with hp | hp
  · nlinarith [hp.1]
  · linarith [hp.2]

lemma F_im_mul_im_pos {w : ℂ} (hw : ‖w‖ < 1) (hy : w.im ≠ 0) :
    0 < (F w).im * w.im := by
  have hne : starRingEnd ℂ w ≠ w := by
    intro h
    have := congrArg Complex.im h
    simp only [Complex.conj_im] at this
    exact hy (by linarith)
  have h := F_chord_re_pos (a := starRingEnd ℂ w) (by simpa using hw) hw hne
  rw [F_conj] at h
  simp only [Complex.div_re, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, Complex.normSq_apply] at h
  have hd : 0 < (w.re-w.re)*(w.re-w.re)+(w.im- -w.im)*(w.im- -w.im) := by
    nlinarith [sq_pos_of_ne_zero hy]
  rw [← add_div] at h
  rcases div_pos_iff.mp h with hp | hp
  · nlinarith [hp.1]
  · linarith [hp.2]

lemma F_re_eq_zero_of_re_eq_zero {w : ℂ} (hx : w.re = 0) : (F w).re = 0 := by
  have he : -starRingEnd ℂ w = w := by apply Complex.ext <;> simp [hx]
  have h := congrArg Complex.re (F_odd (starRingEnd ℂ w))
  rw [he, F_conj] at h
  simp only [Complex.neg_re, Complex.conj_re] at h
  linarith

lemma F_im_eq_zero_of_im_eq_zero {w : ℂ} (hy : w.im = 0) : (F w).im = 0 := by
  have he : starRingEnd ℂ w = w := by apply Complex.ext <;> simp [hy]
  have h := congrArg Complex.im (F_conj w)
  rw [he] at h
  simp only [Complex.conj_im] at h
  linarith

lemma mul_pos_of_common_factor {a b c : ℝ} (ha : 0 < a*c) (hb : 0 < c*b) :
    0 < a*b := by
  have h := mul_pos ha hb
  have hc : 0 ≤ c*c := mul_self_nonneg c
  nlinarith [show (a*c)*(c*b) = (a*b)*(c*c) by ring]

/-- The actual F and its radial derivative have positive Euclidean pairing.
This gives radial regularity for its inverse without invoking Sard. -/
theorem F_radial_pairing_pos {w : ℂ} (hw : ‖w‖ < 1) (hw0 : w ≠ 0) :
    0 < (F w).re * (w * deriv F w).re + (F w).im * (w * deriv F w).im := by
  have he : w * deriv F w = ((4/Real.pi^2 : ℝ) : ℂ) * Complex.log (cayley w) := by
    rw [(hasDerivAt_F_log hw hw0).deriv]
    dsimp [cayley]
    push_cast
    field_simp
  rw [he, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  have hx : 0 ≤ (F w).re * (Complex.log (cayley w)).re := by
    by_cases hx : w.re = 0
    · simp [F_re_eq_zero_of_re_eq_zero hx]
    · exact (mul_pos_of_common_factor (F_re_mul_re_pos hw hx) (re_mul_log_cayley_pos hw hx)).le
  have hy : 0 ≤ (F w).im * (Complex.log (cayley w)).im := by
    rw [Complex.log_im]
    by_cases hy : w.im = 0
    · simp [F_im_eq_zero_of_im_eq_zero hy]
    · exact (mul_pos_of_common_factor (F_im_mul_im_pos hw hy) (im_mul_arg_cayley_pos hw hy)).le
  have hp : 0 < (F w).re * (Complex.log (cayley w)).re +
      (F w).im * (Complex.log (cayley w)).im := by
    by_cases hx0 : w.re = 0
    · have hy0 : w.im ≠ 0 := by
        intro hy0
        exact hw0 (Complex.ext (by simpa using hx0) (by simpa using hy0))
      have := mul_pos_of_common_factor (F_im_mul_im_pos hw hy0) (im_mul_arg_cayley_pos hw hy0)
      rw [← Complex.log_im] at this
      linarith
    · have := mul_pos_of_common_factor (F_re_mul_re_pos hw hx0) (re_mul_log_cayley_pos hw hx0)
      linarith
  nlinarith [mul_pos (show 0 < 4/Real.pi^2 by positivity) hp]

end MahlerConformal

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.InverseRadialRegularity -/
section
namespace OAI

noncomputable section
open Complex Set Metric
namespace MahlerConformal

def inverseRadiusRadialSlope (u : ℂ) : ℝ :=
  2 * (u.re * (inverseF u * deriv F (inverseF u)).re +
    u.im * (inverseF u * deriv F (inverseF u)).im) / ‖deriv F (inverseF u)‖^2

/-- The derivative in the outward radial direction, at a point of Omega. -/
theorem hasDerivAt_inverseRadius_radial {u : ℂ} (hu : u ∈ Omega) :
    HasDerivAt (fun t : ℝ => Complex.normSq (inverseF ((t : ℂ)*u)))
      (inverseRadiusRadialSlope u) 1 := by
  have hl : HasDerivAt (fun t : ℂ => t*u) u (1 : ℂ) := by
    simpa using (hasDerivAt_id (1 : ℂ)).mul_const u
  have hi : HasDerivAt inverseF (deriv F (inverseF u))⁻¹ ((fun t : ℂ => t*u) 1) := by
    simpa using hasDerivAt_inverseF hu
  have hf := (hi.comp (1 : ℂ) hl).comp_ofReal
  have hn := hasDerivAt_normSq hf
  simp only [Function.comp_apply, Complex.ofReal_one, one_mul] at hn
  convert hn using 1 ; try rfl
  unfold inverseRadiusRadialSlope
  rw [← div_eq_inv_mul]
  simp only [Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im,
    Complex.normSq_eq_norm_sq]
  ring

theorem inverseRadiusRadialSlope_pos {u : ℂ} (hu : u ∈ Omega) (hu0 : u ≠ 0) :
    0 < inverseRadiusRadialSlope u := by
  have hw := inverseF_mem hu
  have hw0 : inverseF u ≠ 0 := (inverseF_eq_zero_iff hu).not.mpr hu0
  have hp := F_radial_pairing_pos (by simpa using hw) hw0
  rw [inverseF_right hu] at hp
  exact div_pos (mul_pos (by norm_num) hp)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (deriv_F_ne_zero (by simpa using hw))))

@[simp] lemma inverseRadiusRadialSlope_zero : inverseRadiusRadialSlope 0 = 0 := by
  simp [inverseRadiusRadialSlope]

theorem inverseRadiusRadialSlope_nonneg {u : ℂ} (hu : u ∈ Omega) :
    0 ≤ inverseRadiusRadialSlope u := by
  by_cases h : u = 0
  · simp [h]
  · exact (inverseRadiusRadialSlope_pos hu h).le

end MahlerConformal

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.FiniteStrips -/
section
namespace OAI

/-! Finite-dimensional algebra for the finite-strip construction.
The image estimate and algebraic injectivity step do not require
the analytic mass inequality. -/

namespace SymmetricMahler

open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Apply the real matrix whose rows encode the strip constraints. -/
def measurement (A : J → I → ℝ) (v : I → ℝ) (j : J) : ℝ := ∑ i, A j i * v i

/-- Apply the transpose of the strip matrix to a vector of coefficients. -/
def push (A : J → I → ℝ) (p : J → ℝ) (i : I) : ℝ := ∑ j, A j i * p j

def stripBody (A : J → I → ℝ) : Set (I → ℝ) :=
  {v | ∀ j, |measurement A v j| ≤ 1}

/-- The transpose identity in the image bound. -/
theorem transpose_pairing (A : J → I → ℝ) (p : J → ℝ) (v : I → ℝ) :
    (∑ i, push A p i * v i) = ∑ j, p j * measurement A v j := by
  simp only [push, measurement, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

/-- Coefficients with bounded l1 norm define a bounded polar functional. -/
theorem image_bound (A : J → I → ℝ) (p : J → ℝ) (v : I → ℝ)
    (hv : v ∈ stripBody A) :
    (∑ i, push A p i * v i) ≤ ∑ j, |p j| := by
  rw [transpose_pairing]
  apply sum_le_sum
  intro j _
  calc
    p j * measurement A v j ≤ |p j * measurement A v j| := le_abs_self _
    _ = |p j| * |measurement A v j| := abs_mul _ _
    _ ≤ |p j| * 1 := mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = |p j| := mul_one _

/-- The scalar strict-monotonicity argument needs no derivative assumption. -/
theorem monotone_product_nonneg {f : ℝ → ℝ} (hf : StrictMono f) (a b : ℝ) :
    0 ≤ (f a - f b) * (a - b) := by
  rcases le_total a b with hab | hba
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf.monotone hab))
      (sub_nonpos.mpr hab)
  · exact mul_nonneg (sub_nonneg.mpr (hf.monotone hba)) (sub_nonneg.mpr hba)

theorem monotone_product_pos {f : ℝ → ℝ} (hf : StrictMono f) {a b : ℝ}
    (hab : a ≠ b) : 0 < (f a - f b) * (a - b) := by
  rcases lt_or_gt_of_ne hab with hab | hba
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hf hab)) (sub_neg.mpr hab)
  · exact mul_pos (sub_pos.mpr (hf hba)) (sub_pos.mpr hba)

/-- The positive sum in the injectivity argument. -/
theorem strict_pairing (A : J → I → ℝ)
    (hA : Function.Injective (measurement A))
    (f : J → ℝ → ℝ) (hf : ∀ j, StrictMono (f j))
    {y y' : I → ℝ} (hy : y ≠ y') :
    0 < ∑ j, (f j (measurement A y j) - f j (measurement A y' j)) *
      (measurement A y j - measurement A y' j) := by
  classical
  have hdiff : measurement A y ≠ measurement A y' := fun h => hy (hA h)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hdiff
  apply sum_pos'
  · intro k _
    exact monotone_product_nonneg (hf k) _ _
  · exact ⟨j, mem_univ j, monotone_product_pos (hf j) hj⟩

/-- Injectivity of the vertical map `y ↦ Aᵀ (P_j ((Ay)_j))`.
This is the algebraic injectivity step for the finite-strip construction. -/
theorem vertical_map_injective (A : J → I → ℝ)
    (hA : Function.Injective (measurement A))
    (f : J → ℝ → ℝ) (hf : ∀ j, StrictMono (f j)) :
    Function.Injective (fun y : I → ℝ => push A (fun j => f j (measurement A y j))) := by
  classical
  intro y y' h
  by_contra hne
  have hp := strict_pairing A hA f hf hne
  have hz : (∑ i, push A (fun j => f j (measurement A y j) -
      f j (measurement A y' j)) i * (y i - y' i)) = 0 := by
    apply sum_eq_zero
    intro i _
    have hi := congrFun h i
    simp only [push] at hi ⊢
    rw [show (∑ j, A j i * (f j (measurement A y j) - f j (measurement A y' j))) =
        (∑ j, A j i * f j (measurement A y j)) -
        (∑ j, A j i * f j (measurement A y' j)) by
      simp only [mul_sub, sum_sub_distrib]]
    rw [hi, sub_self, zero_mul]
  rw [transpose_pairing] at hz
  have hmeasurement : ∀ j, measurement A (fun i => y i - y' i) j =
      measurement A y j - measurement A y' j := by
    intro j
    simp only [measurement, mul_sub, sum_sub_distrib]
  simp only [hmeasurement] at hz
  linarith

end SymmetricMahler

namespace SymmetricMahler

open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- The relevant vertical fibers need only support strict monotonicity on
an interval, rather than on all of the real line. -/
theorem vertical_map_injOn (A : J → I → ℝ)
    (hA : Function.Injective (measurement A))
    (S : J → Set ℝ) (f : J → ℝ → ℝ)
    (hf : ∀ j, StrictMonoOn (f j) (S j)) :
    Set.InjOn (fun y : I → ℝ => push A (fun j => f j (measurement A y j)))
      {y | ∀ j, measurement A y j ∈ S j} := by
  classical
  intro y hy y' hy' hout
  by_contra hne
  have hnonneg : ∀ j, 0 ≤ (f j (measurement A y j) - f j (measurement A y' j)) *
      (measurement A y j - measurement A y' j) := by
    intro j
    rcases le_total (measurement A y j) (measurement A y' j) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr ((hf j).monotoneOn (hy j) (hy' j) h)) (sub_nonpos.mpr h)
    · exact mul_nonneg
        (sub_nonneg.mpr ((hf j).monotoneOn (hy' j) (hy j) h)) (sub_nonneg.mpr h)
  have hdiff : measurement A y ≠ measurement A y' := fun h => hne (hA h)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hdiff
  have hpos : 0 < (f j (measurement A y j) - f j (measurement A y' j)) *
      (measurement A y j - measurement A y' j) := by
    rcases lt_or_gt_of_ne hj with h | h
    · exact mul_pos_of_neg_of_neg
        (sub_neg.mpr (hf j (hy j) (hy' j) h)) (sub_neg.mpr h)
    · exact mul_pos (sub_pos.mpr (hf j (hy' j) (hy j) h)) (sub_pos.mpr h)
  have hp : 0 < ∑ k, (f k (measurement A y k) - f k (measurement A y' k)) *
      (measurement A y k - measurement A y' k) :=
    sum_pos' (fun k _ => hnonneg k) ⟨j, mem_univ j, hpos⟩
  have hz : (∑ i, push A (fun k => f k (measurement A y k) -
      f k (measurement A y' k)) i * (y i - y' i)) = 0 := by
    apply sum_eq_zero
    intro i _
    have hi := congrFun hout i
    simp only [push] at hi ⊢
    simp only [mul_sub, sum_sub_distrib, hi, sub_self, zero_mul]
  rw [transpose_pairing] at hz
  have hmeasurement : ∀ k, measurement A (fun i => y i - y' i) k =
      measurement A y k - measurement A y' k := by
    intro k
    simp only [measurement, mul_sub, sum_sub_distrib]
  simp only [hmeasurement] at hz
  linarith

/-- The full real map is injective when each vertical slice satisfies the
hypotheses proved above. This also permits the fiber interval to depend on x. -/
theorem full_map_injOn (A : J → I → ℝ)
    (hA : Function.Injective (measurement A))
    (S : (I → ℝ) → J → Set ℝ) (f : (I → ℝ) → J → ℝ → ℝ)
    (hf : ∀ x j, StrictMonoOn (f x j) (S x j)) :
    Set.InjOn
      (fun z : (I → ℝ) × (I → ℝ) =>
        (z.1, push A (fun j => f z.1 j (measurement A z.2 j))))
      {z | ∀ j, measurement A z.2 j ∈ S z.1 j} := by
  intro z hz w hw h
  have hx : z.1 = w.1 := by
    simpa only using congrArg (fun q : (I → ℝ) × (I → ℝ) => q.1) h
  change ∀ j, measurement A z.2 j ∈ S z.1 j at hz
  change ∀ j, measurement A w.2 j ∈ S w.1 j at hw
  have hv : push A (fun j => f z.1 j (measurement A z.2 j)) =
      push A (fun j => f z.1 j (measurement A w.2 j)) := by
    simpa only [hx] using congrArg Prod.snd h
  have hy := vertical_map_injOn A hA (S z.1) (f z.1) (hf z.1) hz
    (by simpa only [Set.mem_ofPred_eq, hx] using hw) hv
  exact Prod.ext hx hy

/-- The planar uniform error accumulates only by the number of rows. -/
theorem coefficient_bound (p t : J → ℝ) (ε : ℝ)
    (hp : ∀ j, |p j| ≤ t j + ε) (ht : (∑ j, t j) < 1) :
    (∑ j, |p j|) < 1 + Fintype.card J * ε := by
  calc
    (∑ j, |p j|) ≤ ∑ j, (t j + ε) := sum_le_sum (fun j _ => hp j)
    _ = (∑ j, t j) + Fintype.card J * ε := by simp [sum_add_distrib]
    _ < 1 + Fintype.card J * ε := by linarith

/-- The pointwise image estimate, including the planar error. -/
theorem image_bound_with_error (A : J → I → ℝ) (p t : J → ℝ) (ε : ℝ)
    (hp : ∀ j, |p j| ≤ t j + ε) (ht : (∑ j, t j) < 1)
    (v : I → ℝ) (hv : v ∈ stripBody A) :
    (∑ i, push A p i * v i) < 1 + Fintype.card J * ε :=
  lt_of_le_of_lt (image_bound A p v hv) (coefficient_bound p t ε hp ht)

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.PlanarEstimates -/
section
namespace OAI

/-! An elementary uniform reciprocal-arctangent estimate for the
planar construction, with the explicit absolute constant C=2. -/

namespace SymmetricMahler
open Real

lemma arctan_le_argument {x : ℝ} (hx : 0 ≤ x) : arctan x ≤ x := by
  simpa only [tan_arctan] using
    Real.le_tan (arctan_nonneg.mpr hx) (arctan_lt_pi_div_two x)

lemma half_argument_le_arctan {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ arctan x := by
  have hs : 0 < Real.sqrt (1 + x^2) := Real.sqrt_pos.2 (by positivity)
  have hs2 : Real.sqrt (1 + x^2) ≤ 2 := by
    apply Real.sqrt_le_iff.2
    constructor
    · norm_num
    · nlinarith [sq_nonneg x]
  calc
    x / 2 ≤ x / Real.sqrt (1 + x^2) :=
      div_le_div_of_nonneg_left hx hs hs2
    _ = sin (arctan x) := (sin_arctan x).symm
    _ ≤ arctan x := Real.sin_le (arctan_nonneg.mpr hx)

/-- A uniform reciprocal bound with the explicit absolute constant 2. -/
theorem reciprocal_arctan_bound {v : ℝ} (hv : 0 < v) :
    1 / arctan v ≤ 2 / Real.pi + 2 / v := by
  have ha : 0 < arctan v := arctan_pos.mpr hv
  rcases le_total v 1 with hv1 | h1v
  · have hlower := half_argument_le_arctan hv.le hv1
    have hrecip : 1 / arctan v ≤ 2 / v :=
      (div_le_div_iff₀ ha hv).2 (by nlinarith)
    have hnonneg : 0 ≤ 2 / Real.pi := by positivity
    linarith
  · have hquarter : Real.pi / 4 ≤ arctan v := by
      simpa only [arctan_one] using arctan_strictMono.monotone h1v
    have hcompl : Real.pi / 2 - arctan v ≤ 1 / v := by
      rw [← arctan_inv_of_pos hv, one_div]
      exact arctan_le_argument (inv_nonneg.mpr hv.le)
    have hcompl' : (Real.pi / 2 - arctan v) * v ≤ 1 :=
      (le_div_iff₀ hv).1 hcompl
    have hap : 1 ≤ arctan v * Real.pi := by
      nlinarith [Real.pi_gt_three]
    have hrearrange : 2 / Real.pi + 2 / v =
        (2 * v + 2 * Real.pi) / (Real.pi * v) := by
      field_simp
    rw [hrearrange]
    apply (div_le_div_iff₀ ha (mul_pos Real.pi_pos hv)).2
    nlinarith

end SymmetricMahler

namespace SymmetricMahler
open Real

/-- The angular-speed expression B as a real scalar function. -/
noncomputable def angularSpeed (r θ : ℝ) : ℝ :=
  (4 / Real.pi^2) * arctan (2 * r * sin θ / (1 - r^2))

/-- The reciprocal angular-speed estimate, with C = π²/4. -/
theorem angular_speed_inverse_bound {r θ : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hθ : 0 < sin θ) :
    1 / angularSpeed r θ ≤ Real.pi / 2 +
      (Real.pi^2 / 4) * ((1-r^2) / (r * sin θ)) := by
  have hden : 0 < 1-r^2 := by nlinarith
  have hv : 0 < 2*r*sin θ/(1-r^2) := by positivity
  have ha : arctan (2*r*sin θ/(1-r^2)) ≠ 0 := ne_of_gt (arctan_pos.mpr hv)
  have hp := mul_le_mul_of_nonneg_left (reciprocal_arctan_bound hv)
    (show 0 ≤ Real.pi^2/4 by positivity)
  calc
    1 / angularSpeed r θ = (Real.pi^2/4) *
        (1/arctan (2*r*sin θ/(1-r^2))) := by
      dsimp [angularSpeed]
      field_simp
    _ ≤ (Real.pi^2/4) * (2/Real.pi + 2/(2*r*sin θ/(1-r^2))) := hp
    _ = Real.pi / 2 + (Real.pi^2/4)*((1-r^2)/(r*sin θ)) := by
      field_simp
      ; ring

/-- The pointwise estimate on the first half of the tail integral. -/
theorem tail_first_half {L t : ℝ} (hL : 0 < L) (_ht : 0 ≤ t)
    (htL : t ≤ L/2) :
    exp (-t) * sqrt (t/(L-t)) ≤ exp (-t) := by
  have hden : 0 < L-t := by linarith
  have hr : t/(L-t) ≤ 1 := (div_le_one hden).2 (by linarith)
  have hs : sqrt (t/(L-t)) ≤ 1 := by
    apply sqrt_le_iff.2
    exact ⟨by norm_num, by simpa using hr⟩
  nlinarith [exp_pos (-t)]

/-- The pointwise integrable singular majorant on the second half. -/
theorem tail_second_half {L t : ℝ} (_hL : 0 < L)
    (ht : L/2 ≤ t) (htL : t < L) :
    exp (-t) * sqrt (t/(L-t)) ≤
      exp (-L/2) * sqrt L / sqrt (L-t) := by
  have ht0 : 0 ≤ t := by linarith
  have hden : 0 < sqrt (L-t) := sqrt_pos.2 (by linarith)
  have hexp : exp (-t) ≤ exp (-L/2) := exp_le_exp.mpr (by linarith)
  have hs : sqrt t / sqrt (L-t) ≤ sqrt L / sqrt (L-t) :=
    div_le_div_of_nonneg_right (sqrt_le_sqrt htL.le) hden.le
  rw [sqrt_div ht0]
  calc
    exp (-t) * (sqrt t / sqrt (L-t)) ≤ exp (-L/2) *
        (sqrt L / sqrt (L-t)) :=
      mul_le_mul hexp hs (by positivity) (by positivity)
    _ = exp (-L/2) * sqrt L / sqrt (L-t) := by ring

/-- The elementary maximization for the uniform-L bound. -/
theorem uniform_tail_constant (L : ℝ) :
    1 + 2*L*exp (-L/2) ≤ 1 + 4/exp 1 := by
  have h := mul_exp_neg_le_exp_neg_one (L/2)
  simp only [exp_neg, div_eq_mul_inv] at h
  have he : exp (-L/2) = (exp (L/2))⁻¹ := by rw [← exp_neg]; congr 1 ; ring
  rw [he]
  simp only [div_eq_mul_inv]
  nlinarith

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.TailIntegral -/
section
namespace OAI

namespace SymmetricMahler
open Real MeasureTheory Set

lemma inverse_sqrt_eq_rpow {x : ℝ} (hx : 0 ≤ x) :
    1 / sqrt x = x ^ (-(1/2 : ℝ)) := by
  rw [one_div, sqrt_eq_rpow, rpow_neg hx]

lemma inverse_sqrt_integrable {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (fun x : ℝ => 1 / sqrt x) volume 0 b := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b)
    (r := -(1/2 : ℝ)) (by norm_num)
  apply h.congr
  intro x hx
  rw [uIoc_of_le hb] at hx
  exact (inverse_sqrt_eq_rpow hx.1.le).symm

lemma inverse_sqrt_integral {b : ℝ} (hb : 0 ≤ b) :
    (∫ x in (0 : ℝ)..b, 1 / sqrt x) = 2 * sqrt b := by
  calc
    (∫ x in (0 : ℝ)..b, 1 / sqrt x) = ∫ x in (0 : ℝ)..b, x ^ (-(1/2 : ℝ)) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hb] at hx
      exact inverse_sqrt_eq_rpow hx.1
    _ = (b ^ (-(1/2 : ℝ)+1) - (0 : ℝ) ^ (-(1/2 : ℝ)+1)) / (-(1/2 : ℝ)+1) :=
      integral_rpow (Or.inl (by norm_num))
    _ = 2 * sqrt b := by
      norm_num [← sqrt_eq_rpow]
      ring

lemma shifted_inverse_sqrt_integrable {a L : ℝ} (haL : a ≤ L) :
    IntervalIntegrable (fun t : ℝ => 1 / sqrt (L-t)) volume a L := by
  have h := (inverse_sqrt_integrable (sub_nonneg.mpr haL)).comp_sub_left L
  convert h.symm using 1 <;> ring

lemma shifted_inverse_sqrt_integral {a L : ℝ} (haL : a ≤ L) :
    (∫ t in a..L, 1 / sqrt (L-t)) = 2 * sqrt (L-a) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => 1 / sqrt u) L]
  simpa using inverse_sqrt_integral (sub_nonneg.mpr haL)

/-- The singular tail integral is well-defined even at its upper endpoint. -/
theorem tail_integrable {L : ℝ} (hL : 0 < L) :
    IntervalIntegrable (fun t : ℝ => exp (-t) * sqrt (t/(L-t))) volume 0 L := by
  have h := (shifted_inverse_sqrt_integrable (a := 0) hL.le).continuousOn_mul
    (show ContinuousOn (fun t : ℝ => exp (-t) * sqrt t) (uIcc 0 L) from
      (by fun_prop : Continuous (fun t : ℝ => exp (-t) * sqrt t)).continuousOn)
  apply h.congr
  intro t ht
  rw [uIoc_of_le hL.le] at ht
  dsimp only
  rw [sqrt_div ht.1.le]
  ring

end SymmetricMahler

namespace SymmetricMahler
open Real MeasureTheory Set

/-- The uniform-L integral estimate,
including integrability at the singular endpoint. -/
theorem uniform_tail_integral {L : ℝ} (hL : 0 < L) :
    (∫ t in (0 : ℝ)..L, exp (-t) * sqrt (t/(L-t))) ≤ 1 + 4/exp 1 := by
  have hhalf : 0 ≤ L/2 := by linarith
  have hhalfL : L/2 ≤ L := by linarith
  have hfull := tail_integrable hL
  have hfirst : IntervalIntegrable (fun t : ℝ => exp (-t)*sqrt (t/(L-t))) volume 0 (L/2) :=
    hfull.mono_set (by
      intro t ht
      rw [uIcc_of_le hhalf] at ht
      rw [uIcc_of_le hL.le]
      exact ⟨ht.1, le_trans ht.2 hhalfL⟩)
  have hsecond : IntervalIntegrable (fun t : ℝ => exp (-t)*sqrt (t/(L-t))) volume (L/2) L :=
    hfull.mono_set (by
      intro t ht
      rw [uIcc_of_le hhalfL] at ht
      rw [uIcc_of_le hL.le]
      exact ⟨le_trans hhalf ht.1, ht.2⟩)
  have hexp : IntervalIntegrable (fun t : ℝ => exp (-t)) volume 0 (L/2) :=
    (by fun_prop : Continuous (fun t : ℝ => exp (-t))).intervalIntegrable _ _
  have hfirst_bound : (∫ t in (0 : ℝ)..L/2, exp (-t)*sqrt (t/(L-t))) ≤ 1 := by
    calc
      _ ≤ ∫ t in (0 : ℝ)..L/2, exp (-t) :=
        intervalIntegral.integral_mono_on hhalf hfirst hexp
          (fun t ht => tail_first_half hL ht.1 ht.2)
      _ = 1-exp (-(L/2)) := by
        rw [intervalIntegral.integral_comp_neg exp, integral_exp]
        simp
      _ ≤ 1 := by linarith [exp_pos (-(L/2))]
  have hinv := shifted_inverse_sqrt_integrable (a := L/2) hhalfL
  have hmajor := hinv.const_mul (exp (-L/2)*sqrt L)
  have hsecond_bound : (∫ t in L/2..L, exp (-t)*sqrt (t/(L-t))) ≤
      2*L*exp (-L/2) := by
    calc
      _ ≤ ∫ t in L/2..L, (exp (-L/2)*sqrt L)*(1/sqrt (L-t)) := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hhalfL hsecond hmajor
        intro t ht
        simpa only [mul_one_div] using tail_second_half hL ht.1.le ht.2
      _ = (exp (-L/2)*sqrt L)*(2*sqrt (L-L/2)) := by
        rw [intervalIntegral.integral_const_mul, shifted_inverse_sqrt_integral hhalfL]
      _ ≤ (exp (-L/2)*sqrt L)*(2*sqrt L) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hh : sqrt (L-L/2) ≤ sqrt L := sqrt_le_sqrt (by linarith)
        linarith
      _ = 2*L*exp (-L/2) := by
        calc
          _ = 2 * exp (-L/2) * (sqrt L)^2 := by ring
          _ = 2*L*exp (-L/2) := by rw [sq_sqrt hL.le]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hfirst hsecond]
  exact le_trans (add_le_add hfirst_bound hsecond_bound) (uniform_tail_constant L)

end SymmetricMahler

namespace SymmetricMahler
open Real MeasureTheory

lemma rescaled_tail_ratio {m b : ℝ} (hm : m ≠ 0) (r : ℝ) :
    (m-m*r)/(m*(1-b)-(m-m*r)) = (1-r)/(r-b) := by
  rw [show m*(1-b)-(m-m*r) = m*(r-b) by ring,
    show m-m*r = m*(1-r) by ring, mul_div_mul_left _ _ hm]

/-- The change of variables t=m(1-r) in the error tail, with
normalization factors and endpoint orientations. -/
theorem rescaled_tail_integral {m b : ℝ} (hm : 0 < m) :
    (∫ r in b..(1 : ℝ), m*exp (-m*(1-r))*sqrt ((1-r)/(r-b))) =
      ∫ t in (0 : ℝ)..m*(1-b), exp (-t)*sqrt (t/(m*(1-b)-t)) := by
  let K : ℝ → ℝ := fun t => exp (-t)*sqrt (t/(m*(1-b)-t))
  have hfun : (fun r : ℝ => m*K (m-m*r)) =
      (fun r : ℝ => m*exp (-m*(1-r))*sqrt ((1-r)/(r-b))) := by
    funext r
    dsimp [K]
    rw [rescaled_tail_ratio hm.ne', show -(m-m*r) = -m*(1-r) by ring]
    ring
  rw [← hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_mul K hm.ne' m]
  simp only [smul_eq_mul, mul_one, sub_self]
  rw [← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
  congr 1
  ring

/-- Integrability also survives the affine rescaling in the error estimate. -/
theorem rescaled_tail_integrable {m b : ℝ} (hm : 0 < m) (hb : b < 1) :
    IntervalIntegrable
      (fun r : ℝ => m*exp (-m*(1-r))*sqrt ((1-r)/(r-b))) volume b 1 := by
  have hL : 0 < m*(1-b) := mul_pos hm (sub_pos.mpr hb)
  have h := ((tail_integrable hL).comp_sub_left m).symm.comp_mul_left (c := m)
  have hlower : (m-m*(1-b))/m = b := by field_simp; ring
  simp only [sub_zero, hlower, div_self hm.ne'] at h
  have h' := h.const_mul m
  apply h'.congr
  intro r _
  dsimp only
  rw [rescaled_tail_ratio hm.ne', show -(m-m*r) = -m*(1-r) by ring]
  ring

/-- The uniform bound after substitution, independent of b and m. -/
theorem rescaled_tail_bound {m b : ℝ} (hm : 0 < m) (hb : b < 1) :
    (∫ r in b..(1 : ℝ), m*exp (-m*(1-r))*sqrt ((1-r)/(r-b))) ≤
      1 + 4/exp 1 := by
  rw [rescaled_tail_integral hm]
  exact uniform_tail_integral (mul_pos hm (sub_pos.mpr hb))

end SymmetricMahler

namespace SymmetricMahler
open Real MeasureTheory

lemma right_inverse_sqrt_integrable {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun r : ℝ => 1/sqrt (r-a)) volume a b := by
  have h := (inverse_sqrt_integrable (sub_nonneg.mpr hab)).comp_sub_right a
  convert h using 1 <;> ring

lemma right_inverse_sqrt_integral {a b : ℝ} (hab : a ≤ b) :
    (∫ r in a..b, 1/sqrt (r-a)) = 2*sqrt (b-a) := by
  rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ => 1/sqrt u) a]
  simpa using inverse_sqrt_integral (sub_nonneg.mpr hab)

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ErrorBound -/
section
namespace OAI

namespace SymmetricMahler
open Real MeasureTheory

/-- Exponential majorization on the outer interval. -/
theorem radial_power_bound {m r : ℝ} (hm : 2 ≤ m) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    r ^ (2*m-3/2 : ℝ) ≤ exp (-m*(1-r)) := by
  by_cases hz : r = 0
  · rw [hz, zero_rpow (show (2*m-3/2 : ℝ) ≠ 0 by linarith)]
    positivity
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
    rw [rpow_def_of_pos hrpos]
    apply exp_le_exp.mpr
    have hlog := log_le_sub_one_of_pos hrpos
    have hsign := log_nonpos hr hr1
    have hneg := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ m-3/2 by linarith) hsign
    have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ m by linarith)
    nlinarith

end SymmetricMahler

namespace SymmetricMahler
open Real

/-- The radial derivative formula on 0<r<1.
Its removable value at r=0 is not asserted by this definition. -/
noncomputable def radialDerivative (r : ℝ) : ℝ :=
  4 / (Real.pi^2*r) * log ((1+r)/(1-r))

lemma log_le_half {x : ℝ} (hx : 0 < x) : log x ≤ x/2 := by
  have h := log_le_sub_one_of_pos (show 0 < x/2 by positivity)
  rw [log_div hx.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h
  have h2 := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

lemma radial_log_lower {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    r ≤ log ((1+r)/(1-r)) := by
  have hd : 0 < 1-r := by linarith
  have hfrac : 1/(1-r) ≤ (1+r)/(1-r) :=
    div_le_div_of_nonneg_right (by linarith) hd.le
  have hlog := log_le_log (one_div_pos.mpr hd) hfrac
  rw [one_div, log_inv] at hlog
  have hlin := log_le_sub_one_of_pos hd
  linarith

/-- A concrete global positive lower bound for the radial derivative. -/
theorem radial_derivative_lower {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    4/Real.pi^2 ≤ radialDerivative r := by
  have hratio : 1 ≤ log ((1+r)/(1-r))/r :=
    (le_div_iff₀ hr).2 (by simpa using radial_log_lower hr hr1)
  have h := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 4/Real.pi^2 by positivity)
  calc
    4/Real.pi^2 = (4/Real.pi^2)*1 := (mul_one _).symm
    _ ≤ (4/Real.pi^2)*(log ((1+r)/(1-r))/r) := h
    _ = radialDerivative r := by dsimp [radialDerivative]; field_simp

/-- The logarithmic boundary layer starts at 1-log(m)/m. -/
lemma boundary_layer_log_lower {m r : ℝ} (hm : 1 < m)
    (hr : 0 < r) (hr1 : r < 1) (hlayer : 1-log m/m ≤ r) :
    log m/2 ≤ log ((1+r)/(1-r)) := by
  have hmpos : 0 < m := by linarith
  have hlm : 0 < log m := log_pos hm
  have hd : 0 < 1-r := by linarith
  have hgap : (1-r)*m ≤ log m := (le_div_iff₀ hmpos).1 (by linarith : 1-r ≤ log m/m)
  have hfrac : m/log m ≤ 1/(1-r) :=
    (div_le_div_iff₀ hlm hd).2 (by nlinarith)
  have hlog := log_le_log (div_pos hmpos hlm) hfrac
  rw [log_div hmpos.ne' hlm.ne', one_div, log_inv] at hlog
  have hh := log_le_half hlm
  have hfrac2 : 1/(1-r) ≤ (1+r)/(1-r) :=
    div_le_div_of_nonneg_right (by linarith) hd.le
  have hlog2 := log_le_log (one_div_pos.mpr hd) hfrac2
  rw [one_div, log_inv] at hlog2
  linarith

/-- The estimate M'≥c log m holds with c=2/π². -/
theorem boundary_layer_derivative_lower {m r : ℝ} (hm : 1 < m)
    (hr : 0 < r) (hr1 : r < 1) (hlayer : 1-log m/m ≤ r) :
    (2/Real.pi^2)*log m ≤ radialDerivative r := by
  have hlm : 0 < log m := log_pos hm
  have hlog := boundary_layer_log_lower hm hr hr1 hlayer
  have hratio : log m/2 ≤ log ((1+r)/(1-r))/r := by
    apply (le_div_iff₀ hr).2
    nlinarith
  have h := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 4/Real.pi^2 by positivity)
  calc
    (2/Real.pi^2)*log m = (4/Real.pi^2)*(log m/2) := by ring
    _ ≤ (4/Real.pi^2)*(log ((1+r)/(1-r))/r) := h
    _ = radialDerivative r := by dsimp [radialDerivative]; field_simp

end SymmetricMahler

namespace SymmetricMahler
open Real Set

/-- The global M-increment estimate obtained from the actual radial derivative,
with only open-interval derivatives required, including when the left endpoint is 0. -/
theorem radial_increment_lower {M : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1)
    (hcont : ContinuousOn M (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt M (radialDerivative x) x) :
    (4/Real.pi^2)*(b-a) ≤ M b-M a := by
  rcases hab.eq_or_lt with heq | hlt
  · subst b
    simp
  · obtain ⟨x, hx, heq⟩ := exists_hasDerivAt_eq_slope M radialDerivative hlt hcont hderiv
    have hlow := radial_derivative_lower (show 0 < x by linarith [hx.1])
      (show x < 1 by linarith [hx.2])
    rw [heq] at hlow
    exact (le_div_iff₀ (sub_pos.mpr hlt)).1 hlow

/-- The strengthened increment estimate inside the logarithmic boundary layer. -/
theorem boundary_layer_increment_lower {M : ℝ → ℝ} {m a b : ℝ}
    (hm : 1 < m) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1)
    (hlayer : 1-log m/m ≤ a)
    (hcont : ContinuousOn M (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt M (radialDerivative x) x) :
    ((2/Real.pi^2)*log m)*(b-a) ≤ M b-M a := by
  rcases hab.eq_or_lt with heq | hlt
  · subst b
    simp
  · obtain ⟨x, hx, heq⟩ := exists_hasDerivAt_eq_slope M radialDerivative hlt hcont hderiv
    have hlow := boundary_layer_derivative_lower hm
      (show 0 < x by linarith [hx.1]) (show x < 1 by linarith [hx.2])
      (show 1-log m/m ≤ x by linarith [hx.1])
    rw [heq] at hlow
    exact (le_div_iff₀ (sub_pos.mpr hlt)).1 hlow

end SymmetricMahler

namespace SymmetricMahler
open Real MeasureTheory Set

/-- The unscaled error integrand. -/
noncomputable def errorIntegrand (M : ℝ → ℝ) (r₀ m r : ℝ) : ℝ :=
  m * r^(2*m-3/2 : ℝ) * sqrt (1-r^2) / sqrt (M r-M r₀)

/-- Pointwise domination by the exactly integrated outer-tail kernel.
Here c is the lower slope for M on the boundary layer. -/
theorem error_integrand_outer_bound {M : ℝ → ℝ} {r₀ m c b r : ℝ}
    (hm : 2 ≤ m) (hc : 0 < c) (hr : 0 ≤ r) (hbr : b < r) (hr1 : r < 1)
    (hincrement : c*(r-b) ≤ M r-M r₀) :
    errorIntegrand M r₀ m r ≤ sqrt (2/c) *
      (m*exp (-m*(1-r))*sqrt ((1-r)/(r-b))) := by
  have hden : 0 < c*(r-b) := mul_pos hc (sub_pos.mpr hbr)
  have hM : 0 < M r-M r₀ := lt_of_lt_of_le hden hincrement
  have hnum : 0 ≤ 1-r^2 := by nlinarith
  have hratio : (1-r^2)/(M r-M r₀) ≤ (2/c)*((1-r)/(r-b)) := by
    calc
      _ ≤ (1-r^2)/(c*(r-b)) := div_le_div_of_nonneg_left hnum hden hincrement
      _ ≤ (2*(1-r))/(c*(r-b)) :=
        div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (1-r)]) hden.le
      _ = (2/c)*((1-r)/(r-b)) := by field_simp
  have hs := sqrt_le_sqrt hratio
  rw [sqrt_div hnum, sqrt_mul (show 0 ≤ 2/c by positivity)] at hs
  have hpow := radial_power_bound hm hr hr1.le
  calc
    errorIntegrand M r₀ m r = m *
        (r^(2*m-3/2 : ℝ) * (sqrt (1-r^2)/sqrt (M r-M r₀))) := by
      dsimp [errorIntegrand]
      ring
    _ ≤ m * (exp (-m*(1-r)) *
        (sqrt (2/c)*sqrt ((1-r)/(r-b)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hpow hs (by positivity) (exp_nonneg _)) (by linarith)
    _ = sqrt (2/c)*(m*exp (-m*(1-r))*sqrt ((1-r)/(r-b))) := by ring

end SymmetricMahler

namespace SymmetricMahler
open Real MeasureTheory Set Filter

/-- Integrability of the original outer error follows from the singular majorant;
measurability is explicit so no unproved integrability is hidden in the integral. -/
theorem outer_error_integrable {M : ℝ → ℝ} {r₀ m c b : ℝ}
    (hM : Measurable M) (hm : 2 ≤ m) (hc : 0 < c) (hb : 0 ≤ b) (hb1 : b < 1)
    (hincrement : ∀ r ∈ Ioo b 1, c*(r-b) ≤ M r-M r₀) :
    IntervalIntegrable (errorIntegrand M r₀ m) volume b 1 := by
  have hmpos : 0 < m := by linarith
  have hg := (rescaled_tail_integrable hmpos hb1).const_mul (sqrt (2/c))
  have hmeas : Measurable (errorIntegrand M r₀ m) := by
    change Measurable (fun r : ℝ => m * r^(2*m-3/2 : ℝ) * sqrt (1-r^2) / sqrt (M r-M r₀))
    fun_prop
  apply hg.mono_fun' hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [uIoc_of_le hb1.le] at hr
  have hr0 : 0 ≤ r := by linarith [hr.1]
  rcases hr.2.eq_or_lt with heq | hlt
  · subst r
    simp [errorIntegrand]
  · have hn : 0 ≤ errorIntegrand M r₀ m r := by
      dsimp [errorIntegrand]
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact error_integrand_outer_bound hm hc hr0 hr.1 hlt (hincrement r ⟨hr.1,hlt⟩)

/-- The outer portion of the error integral, with an explicit constant. -/
theorem outer_error_integral_bound {M : ℝ → ℝ} {r₀ m c b : ℝ}
    (hM : Measurable M) (hm : 2 ≤ m) (hc : 0 < c) (hb : 0 ≤ b) (hb1 : b < 1)
    (hincrement : ∀ r ∈ Ioo b 1, c*(r-b) ≤ M r-M r₀) :
    (∫ r in b..(1 : ℝ), errorIntegrand M r₀ m r) ≤
      sqrt (2/c)*(1+4/exp 1) := by
  have hmpos : 0 < m := by linarith
  have hf := outer_error_integrable hM hm hc hb hb1 hincrement
  have hg := (rescaled_tail_integrable hmpos hb1).const_mul (sqrt (2/c))
  calc
    _ ≤ ∫ r in b..(1 : ℝ), sqrt (2/c)*
        (m*exp (-m*(1-r))*sqrt ((1-r)/(r-b))) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hb1.le hf hg
      intro r hr
      exact error_integrand_outer_bound hm hc (by linarith [hr.1]) hr.1 hr.2
        (hincrement r hr)
    _ = sqrt (2/c)*(∫ r in b..(1 : ℝ),
        m*exp (-m*(1-r))*sqrt ((1-r)/(r-b))) := intervalIntegral.integral_const_mul _ _
    _ ≤ sqrt (2/c)*(1+4/exp 1) :=
      mul_le_mul_of_nonneg_left (rescaled_tail_bound hmpos hb1) (sqrt_nonneg _)

end SymmetricMahler

namespace SymmetricMahler
open Real MeasureTheory Set

/-- The inner error is controlled by an integrable square-root singularity. -/
theorem error_integrand_inner_bound {M : ℝ → ℝ} {r₀ m c b r : ℝ}
    (hm : 2 ≤ m) (hc : 0 < c) (hr : 0 ≤ r) (hr₀ : r₀ < r)
    (hrb : r ≤ b) (_hb1 : b ≤ 1)
    (hincrement : c*(r-r₀) ≤ M r-M r₀) :
    errorIntegrand M r₀ m r ≤
      (m*b^(2*m-3/2 : ℝ)/sqrt c)*(1/sqrt (r-r₀)) := by
  have hb : 0 ≤ b := le_trans hr hrb
  have hden : 0 < sqrt (c*(r-r₀)) := sqrt_pos.2 (mul_pos hc (sub_pos.mpr hr₀))
  have hM : sqrt (c*(r-r₀)) ≤ sqrt (M r-M r₀) := sqrt_le_sqrt hincrement
  have hpow : r^(2*m-3/2 : ℝ) ≤ b^(2*m-3/2 : ℝ) :=
    rpow_le_rpow hr hrb (by linarith)
  have hnum : sqrt (1-r^2) ≤ 1 := by
    apply sqrt_le_iff.2
    exact ⟨by norm_num, by nlinarith [sq_nonneg r]⟩
  have hprod : m*r^(2*m-3/2 : ℝ)*sqrt (1-r^2) ≤ m*b^(2*m-3/2 : ℝ) := by
    have h := mul_le_mul hpow hnum (sqrt_nonneg _) (rpow_nonneg hb _)
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ m by linarith)]
  calc
    errorIntegrand M r₀ m r ≤ m*b^(2*m-3/2 : ℝ)/sqrt (M r-M r₀) :=
      div_le_div_of_nonneg_right hprod (sqrt_nonneg _)
    _ ≤ m*b^(2*m-3/2 : ℝ)/sqrt (c*(r-r₀)) :=
      div_le_div_of_nonneg_left (by positivity) hden hM
    _ = (m*b^(2*m-3/2 : ℝ)/sqrt c)*(1/sqrt (r-r₀)) := by
      rw [sqrt_mul hc.le]
      field_simp

end SymmetricMahler

namespace SymmetricMahler
open Real MeasureTheory Set Filter

/-- Integrability of the inner portion follows from the square-root majorant. -/
theorem inner_error_integrable {M : ℝ → ℝ} {r₀ m c b : ℝ}
    (hM : Measurable M) (hm : 2 ≤ m) (hc : 0 < c)
    (hr₀ : 0 ≤ r₀) (hr₀b : r₀ ≤ b) (hb1 : b ≤ 1)
    (hincrement : ∀ r ∈ Ioc r₀ b, c*(r-r₀) ≤ M r-M r₀) :
    IntervalIntegrable (errorIntegrand M r₀ m) volume r₀ b := by
  have hb : 0 ≤ b := le_trans hr₀ hr₀b
  have hg := (right_inverse_sqrt_integrable hr₀b).const_mul
    (m*b^(2*m-3/2 : ℝ)/sqrt c)
  have hmeas : Measurable (errorIntegrand M r₀ m) := by
    change Measurable (fun r : ℝ => m * r^(2*m-3/2 : ℝ) * sqrt (1-r^2) / sqrt (M r-M r₀))
    fun_prop
  apply hg.mono_fun' hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [uIoc_of_le hr₀b] at hr
  have hr0 : 0 ≤ r := by linarith [hr.1]
  have hn : 0 ≤ errorIntegrand M r₀ m r := by
    dsimp [errorIntegrand]
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  exact error_integrand_inner_bound hm hc hr0 hr.1 hr.2 hb1 (hincrement r hr)

/-- The bound on the inner portion of the error integral, with its constant. -/
theorem inner_error_integral_bound {M : ℝ → ℝ} {r₀ m c b : ℝ}
    (hM : Measurable M) (hm : 2 ≤ m) (hc : 0 < c)
    (hr₀ : 0 ≤ r₀) (hr₀b : r₀ ≤ b) (hb1 : b ≤ 1)
    (hincrement : ∀ r ∈ Ioc r₀ b, c*(r-r₀) ≤ M r-M r₀) :
    (∫ r in r₀..b, errorIntegrand M r₀ m r) ≤ 2*m*b^(2*m-3/2 : ℝ)/sqrt c := by
  have hb : 0 ≤ b := le_trans hr₀ hr₀b
  have hf := inner_error_integrable hM hm hc hr₀ hr₀b hb1 hincrement
  have hg := (right_inverse_sqrt_integrable hr₀b).const_mul
    (m*b^(2*m-3/2 : ℝ)/sqrt c)
  have hcoeff : 0 ≤ m*b^(2*m-3/2 : ℝ)/sqrt c := by positivity
  calc
    _ ≤ ∫ r in r₀..b, (m*b^(2*m-3/2 : ℝ)/sqrt c)*(1/sqrt (r-r₀)) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hr₀b hf hg
      intro r hr
      exact error_integrand_inner_bound hm hc (by linarith [hr.1]) hr.1 hr.2.le hb1
        (hincrement r ⟨hr.1,hr.2.le⟩)
    _ = (m*b^(2*m-3/2 : ℝ)/sqrt c)*(2*sqrt (b-r₀)) := by
      rw [intervalIntegral.integral_const_mul, right_inverse_sqrt_integral hr₀b]
    _ ≤ (m*b^(2*m-3/2 : ℝ)/sqrt c)*2 := by
      apply mul_le_mul_of_nonneg_left _ hcoeff
      have hs : sqrt (b-r₀) ≤ 1 := sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
      linarith
    _ = 2*m*b^(2*m-3/2 : ℝ)/sqrt c := by ring

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.UniformError -/
section
namespace OAI

namespace SymmetricMahler
open Real MeasureTheory Set

noncomputable def radialCutoff (m : ℝ) : ℝ := 1-log m/m

lemma radial_cutoff_bounds {m : ℝ} (hm : 1 < m) :
    0 ≤ radialCutoff m ∧ radialCutoff m < 1 := by
  have hm0 : 0 < m := by linarith
  have hl := log_le_sub_one_of_pos hm0
  have hp : 0 < log m/m := div_pos (log_pos hm) hm0
  have hlt : log m/m < 1 := (div_lt_one hm0).2 (by linarith)
  dsimp [radialCutoff]
  constructor <;> linarith

/-- A uniform majorant for the unscaled E_m, independent of r₀. -/
noncomputable def errorEnvelope (m : ℝ) : ℝ :=
  2*m*(radialCutoff m)^(2*m-3/2 : ℝ)/sqrt (4/Real.pi^2) +
    sqrt (2/((2/Real.pi^2)*log m))*(1+4/exp 1)

/-- The whole singular error integral is bounded uniformly in its basepoint.
The only analytic premise about M is the radial derivative formula plus
continuity/measurability; every integral estimate and endpoint argument is proved. -/
theorem uniform_error_bound {M : ℝ → ℝ}
    (hM : Measurable M) (hcont : ContinuousOn M (Ico 0 1))
    (hderiv : ∀ r ∈ Ioo 0 1, HasDerivAt M (radialDerivative r) r)
    {m r₀ : ℝ} (hm : 2 ≤ m) (hr₀ : 0 ≤ r₀) (hr₀1 : r₀ < 1) :
    IntervalIntegrable (errorIntegrand M r₀ m) volume r₀ 1 ∧
      (∫ r in r₀..(1 : ℝ), errorIntegrand M r₀ m r) ≤ errorEnvelope m := by
  have hm1 : 1 < m := by linarith
  have hc0 : (0 : ℝ) < 4/Real.pi^2 := by positivity
  have hc1 : 0 < (2/Real.pi^2)*log m := mul_pos (by positivity) (log_pos hm1)
  have hcut := radial_cutoff_bounds hm1
  have hglobal : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < 1 →
      (4/Real.pi^2)*(b-a) ≤ M b-M a := by
    intro a b ha hab hb
    apply radial_increment_lower ha hab hb
    · apply hcont.mono
      intro x hx
      exact ⟨le_trans ha hx.1, lt_of_le_of_lt hx.2 hb⟩
    · intro x hx
      exact hderiv x ⟨lt_of_le_of_lt ha hx.1, lt_trans hx.2 hb⟩
  have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < 1 → M a ≤ M b := by
    intro a b ha hab hb
    have h := hglobal a b ha hab hb
    have hnonneg := mul_nonneg hc0.le (sub_nonneg.mpr hab)
    linarith
  have hboundary : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < 1 → radialCutoff m ≤ a →
      ((2/Real.pi^2)*log m)*(b-a) ≤ M b-M a := by
    intro a b ha hab hb hlayer
    apply boundary_layer_increment_lower hm1 ha hab hb hlayer
    · apply hcont.mono
      intro x hx
      exact ⟨le_trans ha hx.1, lt_of_le_of_lt hx.2 hb⟩
    · intro x hx
      exact hderiv x ⟨lt_of_le_of_lt ha hx.1, lt_trans hx.2 hb⟩
  have htail : ∀ b : ℝ, r₀ ≤ b → 0 ≤ b → b < 1 → radialCutoff m ≤ b →
      IntervalIntegrable (errorIntegrand M r₀ m) volume b 1 ∧
      (∫ r in b..(1 : ℝ), errorIntegrand M r₀ m r) ≤
        sqrt (2/((2/Real.pi^2)*log m))*(1+4/exp 1) := by
    intro b hr₀b hb hb1 hcb
    have hi : ∀ r ∈ Ioo b 1, ((2/Real.pi^2)*log m)*(r-b) ≤ M r-M r₀ := by
      intro r hr
      have h := hboundary b r hb hr.1.le hr.2 hcb
      have hmb := hmono r₀ b hr₀ hr₀b hb1
      linarith
    exact ⟨outer_error_integrable hM hm hc1 hb hb1 hi,
      outer_error_integral_bound hM hm hc1 hb hb1 hi⟩
  by_cases hsplit : r₀ ≤ radialCutoff m
  · have hi : ∀ r ∈ Ioc r₀ (radialCutoff m), (4/Real.pi^2)*(r-r₀) ≤ M r-M r₀ := by
      intro r hr
      exact hglobal r₀ r hr₀ hr.1.le (lt_of_le_of_lt hr.2 hcut.2)
    have hinner := inner_error_integrable hM hm hc0 hr₀ hsplit hcut.2.le hi
    have hinnerbound := inner_error_integral_bound hM hm hc0 hr₀ hsplit hcut.2.le hi
    have houter := htail (radialCutoff m) hsplit hcut.1 hcut.2 le_rfl
    constructor
    · exact hinner.trans houter.1
    · rw [← intervalIntegral.integral_add_adjacent_intervals hinner houter.1]
      exact add_le_add hinnerbound houter.2
  · have houter := htail r₀ le_rfl hr₀ hr₀1 (le_of_not_ge hsplit)
    refine ⟨houter.1, ?_⟩
    have hinnernonneg : 0 ≤ 2*m*(radialCutoff m)^(2*m-3/2 : ℝ)/sqrt (4/Real.pi^2) := by
      have := hcut.1
      have hm0 : 0 ≤ m := by linarith
      positivity
    exact le_trans houter.2 (by dsimp [errorEnvelope]; linarith)

end SymmetricMahler

namespace SymmetricMahler
open Real Filter
open scoped Topology

/-- A decaying bound for the inner term, weaker than O(m⁻¹)
but sufficient for uniform convergence. -/
theorem cutoff_power_bound {m : ℝ} (hm : 3 ≤ m) :
    m*(radialCutoff m)^(2*m-3/2 : ℝ) ≤ 1/sqrt m := by
  have hmpos : 0 < m := by linarith
  have hm1 : 1 < m := by linarith
  have hcut := radial_cutoff_bounds hm1
  have hlogm := log_le_sub_one_of_pos hmpos
  have hcutpos : 0 < radialCutoff m := by
    dsimp [radialCutoff]
    have hlt : log m/m < 1 := (div_lt_one hmpos).2 (by linarith)
    linarith
  have hpow : (radialCutoff m)^(2*m-3/2 : ℝ) ≤
      exp (-(3*m/2)*(1-radialCutoff m)) := by
    rw [rpow_def_of_pos hcutpos]
    apply exp_le_exp.mpr
    have hlog := log_le_sub_one_of_pos hcutpos
    have hsign := log_nonpos hcut.1 hcut.2.le
    have hneg := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ (2*m-3/2)-(3*m/2) by linarith) hsign
    have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 3*m/2 by linarith)
    nlinarith
  calc
    m*(radialCutoff m)^(2*m-3/2 : ℝ) ≤
        m*exp (-(3*m/2)*(1-radialCutoff m)) :=
      mul_le_mul_of_nonneg_left hpow hmpos.le
    _ = m*m^(-(3/2 : ℝ)) := by
      rw [rpow_def_of_pos hmpos]
      congr 1
      congr 1
      dsimp [radialCutoff]
      field_simp
      ring
    _ = m^(-(1/2 : ℝ)) := by
      conv_lhs => lhs; rw [← rpow_one m]
      rw [← rpow_add hmpos]
      norm_num
    _ = 1/sqrt m := (inverse_sqrt_eq_rpow hmpos.le).symm

/-- The uniform majorant tends to zero; its rate is enough for the planar lemma. -/
theorem error_envelope_tendsto_zero : Tendsto errorEnvelope atTop (𝓝 0) := by
  have hinvsqrt : Tendsto (fun m : ℝ => 1/sqrt m) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop
  have hinnerlim : Tendsto (fun m : ℝ =>
      (2/sqrt (4/Real.pi^2))*(1/sqrt m)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hinvsqrt
  have hinner : Tendsto (fun m : ℝ =>
      2*m*(radialCutoff m)^(2*m-3/2 : ℝ)/sqrt (4/Real.pi^2)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hinnerlim
    · filter_upwards [eventually_ge_atTop (3 : ℝ)] with m hm
      have hm1 : 1 < m := by linarith
      have hc := (radial_cutoff_bounds hm1).1
      have hm0 : 0 ≤ m := by linarith
      positivity
    · filter_upwards [eventually_ge_atTop (3 : ℝ)] with m hm
      have h := mul_le_mul_of_nonneg_left (cutoff_power_bound hm)
        (show 0 ≤ 2/sqrt (4/Real.pi^2) by positivity)
      calc
        _ = (2/sqrt (4/Real.pi^2))*(m*(radialCutoff m)^(2*m-3/2 : ℝ)) := by ring
        _ ≤ _ := h
  have hinvlog : Tendsto (fun m : ℝ => 1/log m) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_log_atTop
  have hbase : Tendsto (fun m : ℝ => 2/((2/Real.pi^2)*log m)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => 2/(2/Real.pi^2)) atTop
      (𝓝 (2/(2/Real.pi^2)))).mul hinvlog
    convert h using 1 <;> simp [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
  have hsqrt := continuous_sqrt.continuousAt.tendsto.comp hbase
  have houter : Tendsto (fun m : ℝ =>
      sqrt (2/((2/Real.pi^2)*log m))*(1+4/exp 1)) atTop (𝓝 0) := by
    simpa using hsqrt.mul_const (1+4/exp 1)
  change Tendsto (fun m : ℝ => 2*m*(radialCutoff m)^(2*m-3/2 : ℝ)/sqrt (4/Real.pi^2) +
    sqrt (2/((2/Real.pi^2)*log m))*(1+4/exp 1)) atTop (𝓝 0)
  simpa only [add_zero] using hinner.add houter

end SymmetricMahler

namespace SymmetricMahler
open Real MeasureTheory Set Filter
open scoped Topology

/-- The exact basepoint-uniform convergence needed in the planar lemma.
No fixed basepoint is chosen before the threshold m₀. -/
theorem uniform_error_small {M : ℝ → ℝ}
    (hM : Measurable M) (hcont : ContinuousOn M (Ico 0 1))
    (hderiv : ∀ r ∈ Ioo 0 1, HasDerivAt M (radialDerivative r) r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℝ, ∀ m : ℝ, m₀ ≤ m → ∀ r₀ ∈ Ico (0 : ℝ) 1,
      IntervalIntegrable (errorIntegrand M r₀ m) volume r₀ 1 ∧
      (∫ r in r₀..(1 : ℝ), errorIntegrand M r₀ m r) < ε := by
  have he : ∀ᶠ m : ℝ in atTop, errorEnvelope m < ε :=
    error_envelope_tendsto_zero.eventually (gt_mem_nhds hε)
  have hboth : ∀ᶠ m : ℝ in atTop, 2 ≤ m ∧ errorEnvelope m < ε :=
    (eventually_ge_atTop (2 : ℝ)).and he
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hboth
  refine ⟨m₀, ?_⟩
  intro m hmm r₀ hr₀
  have hm := hm₀ m hmm
  have h := uniform_error_bound hM hcont hderiv hm.1 hr₀.1 hr₀.2
  exact ⟨h.1, lt_of_le_of_lt h.2 hm.2⟩

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.RadialBridge -/
section
namespace OAI

namespace SymmetricMahler
open Real Complex MeasureTheory Set

/-- The actual M(r)=F(r) on the real diameter, taking its real part for a
real-valued function on all of ℝ. The estimates use only 0≤r<1. -/
noncomputable def radialMap (r : ℝ) : ℝ := (MahlerConformal.F (r : ℂ)).re

lemma measurable_conformal_F : Measurable MahlerConformal.F := by
  change Measurable (fun w : ℂ => (8/(Real.pi : ℂ)^2) *
    ∑' k : ℕ, MahlerConformal.term 2 k w)
  apply measurable_const.mul
  apply Measurable.tsum
  intro k
  change Measurable (fun w : ℂ => w^(2*k+1) / ((2*k+1 : ℕ) : ℂ)^2)
  fun_prop

lemma measurable_radialMap : Measurable radialMap := by
  change Measurable (fun r : ℝ => (MahlerConformal.F (r : ℂ)).re)
  exact Complex.measurable_re.comp (measurable_conformal_F.comp Complex.measurable_ofReal)

lemma continuousOn_radialMap : ContinuousOn radialMap (Ico 0 1) := by
  intro r hr
  have hw : ‖(r : ℂ)‖ < 1 := by simpa [Complex.norm_real, abs_of_nonneg hr.1] using hr.2
  have h := (MahlerConformal.hasDerivAt_F_series hw).real_of_complex
  exact h.continuousAt.continuousWithinAt

theorem hasDerivAt_radialMap {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    HasDerivAt radialMap (radialDerivative r) r := by
  have hw : ‖(r : ℂ)‖ < 1 := by simpa [Complex.norm_real, abs_of_pos hr] using hr1
  have hw0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h := (MahlerConformal.hasDerivAt_F_log hw hw0).real_of_complex
  have hq : 0 ≤ (1+r)/(1-r) := by positivity
  have hcast : (1+(r : ℂ))/(1-(r : ℂ)) = (((1+r)/(1-r) : ℝ) : ℂ) := by
    push_cast
    rfl
  have hd : 4/((Real.pi : ℂ)^2*(r : ℂ))*Complex.log ((1+(r : ℂ))/(1-(r : ℂ))) =
      (radialDerivative r : ℂ) := by
    rw [hcast, ← Complex.ofReal_log hq]
    dsimp [radialDerivative]
    push_cast
    rfl
  rw [hd, Complex.ofReal_re] at h
  exact h

theorem radialMap_zero : radialMap 0 = 0 := by
  simp [radialMap, MahlerConformal.F_zero]

/-- Conjugation symmetry makes the real diameter's image real. -/
theorem ofReal_radialMap (r : ℝ) : (radialMap r : ℂ) = MahlerConformal.F (r : ℂ) := by
  apply Complex.conj_eq_iff_re.mp
  simpa using (MahlerConformal.F_conj (r : ℂ)).symm

/-- The derivative formula has the claimed positive removable value at zero. -/
theorem hasDerivAt_radialMap_zero : HasDerivAt radialMap (8/Real.pi^2) 0 := by
  have h := MahlerConformal.hasDerivAt_F_zero.real_of_complex
  have hd : (8/(Real.pi : ℂ)^2) = ((8/Real.pi^2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hd, Complex.ofReal_re] at h
  exact h

/-- The actual series obeys the quantitative radial increment estimate. -/
theorem conformal_radial_increment {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    (4/Real.pi^2)*(b-a) ≤ radialMap b-radialMap a := by
  apply radial_increment_lower ha hab hb
  · exact continuousOn_radialMap.mono (fun x hx => ⟨ha.trans hx.1, hx.2.trans_lt hb⟩)
  · intro x hx
    exact hasDerivAt_radialMap (by linarith [hx.1]) (hx.2.trans hb)

/-- Strict radial monotonicity is proved on the entire positive real radius. -/
theorem strictMonoOn_radialMap : StrictMonoOn radialMap (Ico 0 1) := by
  intro a ha b hb hab
  have h := conformal_radial_increment ha.1 hab.le hb.2
  have hpos : 0 < (4/Real.pi^2)*(b-a) := by positivity
  linarith

theorem radialMap_pos {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : 0 < radialMap r := by
  have h := strictMonoOn_radialMap (show 0 ∈ Ico (0 : ℝ) 1 by simp) ⟨hr.le, hr1⟩ hr
  simpa [radialMap_zero] using h

/-- The actual series M has the required uniform small-error property.
This instantiates the full real error analysis; its derivative is not an assumption. -/
theorem conformal_radial_error_small {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℝ, ∀ m : ℝ, m₀ ≤ m → ∀ r₀ ∈ Ico (0 : ℝ) 1,
      IntervalIntegrable (errorIntegrand radialMap r₀ m) volume r₀ 1 ∧
      (∫ r in r₀..(1 : ℝ), errorIntegrand radialMap r₀ m r) < ε := by
  exact uniform_error_small measurable_radialMap continuousOn_radialMap
    (fun _ hr => hasDerivAt_radialMap hr.1 hr.2) hε

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.VerticalSpeed -/
section
namespace OAI

namespace SymmetricMahler
open Real Complex Set Filter
open scoped Topology

/-- The Cauchy--Riemann algebra on a real-level curve. -/
theorem vertical_speed_algebra {z : ℂ} {t : ℝ}
    (hreal : (z*(1+Complex.I*(t : ℂ))).re = 0) (him : 0 < z.im) :
    (z*(1+Complex.I*(t : ℂ))).im = Complex.normSq z/z.im := by
  simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.I_re,
    Complex.ofReal_re, Complex.mul_im, Complex.I_im, Complex.ofReal_im,
    Complex.add_im, Complex.one_im] at hreal ⊢
  have hmul := congrArg (fun x : ℝ => z.re*x) hreal
  rw [Complex.normSq_apply]
  field_simp
  nlinarith

theorem vertical_speed_algebra_pos {z : ℂ} {t : ℝ}
    (hreal : (z*(1+Complex.I*(t : ℂ))).re = 0) (him : 0 < z.im) :
    0 < (z*(1+Complex.I*(t : ℂ))).im := by
  rw [vertical_speed_algebra hreal him]
  apply div_pos _ him
  rw [Complex.normSq_apply]
  nlinarith [sq_nonneg z.re, sq_pos_of_pos him]

noncomputable def polarCurve (θ : ℝ → ℝ) (r : ℝ) : ℂ :=
  (r : ℂ)*Complex.exp ((θ r : ℂ)*Complex.I)

/-- The derivative of a polar curve with differentiable angle. -/
theorem hasDerivAt_polarCurve {θ : ℝ → ℝ} {r t : ℝ} (hθ : HasDerivAt θ t r) :
    HasDerivAt (polarCurve θ)
      (Complex.exp ((θ r : ℂ)*Complex.I)*(1+Complex.I*((r*t : ℝ) : ℂ))) r := by
  have hc := (Complex.hasDerivAt_exp ((θ r : ℂ)*Complex.I)).comp r
    (hθ.ofReal_comp.mul_const Complex.I)
  have h := (Complex.ofRealCLM.hasDerivAt (x := r)).mul hc
  have heq : Complex.exp ((θ r : ℂ)*Complex.I)*(1+Complex.I*((r*t : ℝ) : ℂ)) =
      Complex.ofRealCLM 1 * (Complex.exp ∘ fun y => (θ y : ℂ)*Complex.I) r +
      Complex.ofRealCLM r * (Complex.exp ((θ r : ℂ)*Complex.I)*((t : ℂ)*Complex.I)) := by
    dsimp only [Complex.ofRealCLM_apply, Function.comp_def]
    push_cast
    ring
  rw [← heq] at h
  exact h

/-- The image curve's derivative is obtained by the actual complex chain rule. -/
theorem hasDerivAt_image_polarCurve {F : ℂ → ℂ} {θ : ℝ → ℝ} {r t : ℝ} {g : ℂ}
    (hF : HasDerivAt F g (polarCurve θ r)) (hθ : HasDerivAt θ t r) :
    HasDerivAt (fun s => F (polarCurve θ s))
      ((g*Complex.exp ((θ r : ℂ)*Complex.I))*(1+Complex.I*((r*t : ℝ) : ℂ))) r := by
  have h := hF.comp r (hasDerivAt_polarCurve hθ)
  rw [mul_assoc]
  exact h

/-- Constancy of the real part forces the image curve to move upward
under the angular derivative sign condition. -/
theorem image_polarCurve_vertical_derivative {F : ℂ → ℂ} {θ : ℝ → ℝ}
    {r t q : ℝ} {g : ℂ}
    (hF : HasDerivAt F g (polarCurve θ r)) (hθ : HasDerivAt θ t r)
    (hlevel : ∀ᶠ s in 𝓝 r, (F (polarCurve θ s)).re = q)
    (him : 0 < (g*Complex.exp ((θ r : ℂ)*Complex.I)).im) :
    HasDerivAt (fun s => (F (polarCurve θ s)).im)
      (Complex.normSq (g*Complex.exp ((θ r : ℂ)*Complex.I)) /
        (g*Complex.exp ((θ r : ℂ)*Complex.I)).im) r := by
  have h := hasDerivAt_image_polarCurve hF hθ
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h
  have hconst : HasDerivAt (fun s => (F (polarCurve θ s)).re) 0 r :=
    (hasDerivAt_const r q).congr_of_eventuallyEq hlevel
  have hzero := hre.unique hconst
  have hreal : ((g*Complex.exp ((θ r : ℂ)*Complex.I))*(1+Complex.I*((r*t : ℝ) : ℂ))).re = 0 := hzero
  have himder := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r h
  simpa only [Complex.imCLM_apply, Function.comp_def, vertical_speed_algebra hreal him] using! himder

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ImplicitAngle -/
section
namespace OAI

namespace SymmetricMahler
open Real Complex Set Filter
open scoped Topology ContDiff

/-- The scalar implicit function theorem with the angular nonzero derivative
as its explicit hypothesis. -/
theorem exists_local_real_level {f : ℝ × ℝ → ℝ} {a b c : ℝ}
    (hC : ContDiffAt ℝ ∞ f (a,b))
    (hD : HasDerivAt (fun y => f (a,y)) c b) (hc : c ≠ 0) :
    ∃ θ : ℝ → ℝ, θ a = b ∧ ContDiffAt ℝ ∞ θ a ∧
      ∀ᶠ r in 𝓝 a, f (r,θ r) = f (a,b) := by
  let D := fderiv ℝ f (a,b) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hfd : HasFDerivAt (fun y => f (a,y)) D b :=
    (hC.differentiableAt (by norm_num)).hasFDerivAt.comp b (hasFDerivAt_prodMk_right a b)
  have heq := hfd.unique hD.hasFDerivAt
  have hval (x : ℝ) : D x = x*c := by
    rw [heq]
    simp
  have hinj : Function.Injective D := by
    intro x y h
    rw [hval, hval] at h
    exact mul_right_cancel₀ hc h
  have hsurj : Function.Surjective D := by
    intro x
    refine ⟨x/c, ?_⟩
    rw [hval]
    field_simp
  have hInv : D.IsInvertible := by
    refine ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr hsurj), ?_⟩
    rfl
  refine ⟨hC.implicitFunction (by norm_num) hInv, ?_, ?_, ?_⟩
  · exact hC.implicitFunction_apply_self (by norm_num) hInv
  · exact hC.contDiffAt_implicitFunction (by norm_num) hInv
  · exact hC.eventually_apply_implicitFunction (by norm_num) hInv

lemma contDiffAt_Q_uncurry {r θ : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => MahlerConformal.Q p.1 p.2) (r,θ) := by
  have hw : ‖MahlerConformal.polar r θ‖ < 1 := by
    rwa [MahlerConformal.norm_polar hr.le]
  have hF : ContDiffAt ℂ ∞ MahlerConformal.F (MahlerConformal.polar r θ) :=
    (MahlerConformal.differentiableOn_F.analyticAt (Metric.isOpen_ball.mem_nhds (by simpa using hw))).contDiffAt
  have hFR := hF.restrict_scalars ℝ
  have hp : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => MahlerConformal.polar p.1 p.2) (r,θ) := by
    have hfst : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (p.1 : ℂ)) (r,θ) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp (r,θ) contDiffAt_fst
    have hsnd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (p.2 : ℂ)) (r,θ) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp (r,θ) contDiffAt_snd
    exact hfst.mul ((hsnd.mul contDiffAt_const).cexp)
  have hcomp := hFR.comp (r,θ) hp
  exact Complex.reCLM.contDiff.contDiffAt.comp (r,θ) hcomp

lemma contDiffAt_S_uncurry {r θ : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => MahlerConformal.S p.1 p.2) (r,θ) := by
  have hw : ‖MahlerConformal.polar r θ‖ < 1 := by
    rwa [MahlerConformal.norm_polar hr.le]
  have hF : ContDiffAt ℂ ∞ MahlerConformal.F (MahlerConformal.polar r θ) :=
    (MahlerConformal.differentiableOn_F.analyticAt (Metric.isOpen_ball.mem_nhds (by simpa using hw))).contDiffAt
  have hFR := hF.restrict_scalars ℝ
  have hp : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => MahlerConformal.polar p.1 p.2) (r,θ) := by
    have hfst : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (p.1 : ℂ)) (r,θ) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp (r,θ) contDiffAt_fst
    have hsnd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (p.2 : ℂ)) (r,θ) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp (r,θ) contDiffAt_snd
    exact hfst.mul ((hsnd.mul contDiffAt_const).cexp)
  have hcomp := hFR.comp (r,θ) hp
  exact Complex.imCLM.contDiff.contDiffAt.comp (r,θ) hcomp

/-- A smooth local angular fiber exists at every point of the upper half-disk.
This instantiates the implicit theorem with the actual power-series real part. -/
theorem exists_local_angle {r θ : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    ∃ ψ : ℝ → ℝ, ψ r = θ ∧ ContDiffAt ℝ ∞ ψ r ∧
      ∀ᶠ s in 𝓝 r, MahlerConformal.Q s (ψ s) = MahlerConformal.Q r θ := by
  apply exists_local_real_level (contDiffAt_Q_uncurry hr hr1)
    (MahlerConformal.hasDerivAt_Q hr hr1 θ)
  exact neg_ne_zero.mpr (MahlerConformal.B_pos hr hr1 hθ hθπ).ne'

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SineBound -/
section
namespace OAI

namespace SymmetricMahler
open Real Set MeasureTheory

/-- The pointwise quadratic angular estimate. -/
theorem angular_speed_upper {r θ : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hθ : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    angularSpeed r θ ≤ (8*r/(Real.pi^2*(1-r^2)))*θ := by
  have hden : 0 < 1-r^2 := by nlinarith
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ hθπ
  have ha := arctan_le_argument (show 0 ≤ 2*r*sin θ/(1-r^2) by positivity)
  have hb : 2*r*sin θ/(1-r^2) ≤ 2*r*θ/(1-r^2) := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sin_le hθ) (by positivity)) hden.le
  dsimp [angularSpeed]
  calc
    _ ≤ (4/Real.pi^2)*(2*r*θ/(1-r^2)) := mul_le_mul_of_nonneg_left (ha.trans hb) (by positivity)
    _ = _ := by field_simp; ring

lemma angular_speed_integrable (r a b : ℝ) :
    IntervalIntegrable (angularSpeed r) volume a b := by
  apply Continuous.intervalIntegrable
  unfold angularSpeed
  fun_prop

/-- Integrating angular speed on an arc of length d gives a d² bound. -/
theorem angular_speed_integral_bound {r d : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hd : 0 ≤ d) (hdπ : d ≤ Real.pi) :
    (∫ θ in (0 : ℝ)..d, angularSpeed r θ) ≤ 4*r*d^2/(Real.pi^2*(1-r^2)) := by
  calc
    _ ≤ ∫ θ in (0 : ℝ)..d, (8*r/(Real.pi^2*(1-r^2)))*θ := by
      apply intervalIntegral.integral_mono_on hd (angular_speed_integrable r 0 d)
        ((continuous_const.mul continuous_id).intervalIntegrable 0 d)
      intro θ hθ
      exact angular_speed_upper hr hr1 hθ.1 (hθ.2.trans hdπ)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring

/-- The square-root sine lower bound, with the explicit constant c=1. -/
theorem sine_bound_of_increment {r d Δ : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hd : 0 ≤ d) (hdπ : d ≤ Real.pi/2)
    (hΔ : Δ ≤ 4*r*d^2/(Real.pi^2*(1-r^2))) :
    sqrt ((1-r^2)*Δ/r) ≤ sin d := by
  have hden : 0 < 1-r^2 := by nlinarith
  have hp : 0 < Real.pi^2 := by positivity
  have hsq : (1-r^2)*Δ/r ≤ ((2/Real.pi)*d)^2 := by
    have hh := mul_le_mul_of_nonneg_left hΔ (show 0 ≤ (1-r^2)/r by positivity)
    calc
      _ = ((1-r^2)/r)*Δ := by ring
      _ ≤ ((1-r^2)/r)*(4*r*d^2/(Real.pi^2*(1-r^2))) := hh
      _ = _ := by field_simp; ring
  have hsqrt : sqrt ((1-r^2)*Δ/r) ≤ (2/Real.pi)*d := by
    apply sqrt_le_iff.2
    exact ⟨by positivity, hsq⟩
  exact hsqrt.trans (Real.mul_le_sin hd hdπ)

/-- The sine estimate follows directly from the angular integral identity. -/
theorem sine_bound_of_angular_integral {r d Δ : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hd : 0 ≤ d) (hdπ : d ≤ Real.pi/2)
    (hΔ : Δ = ∫ θ in (0 : ℝ)..d, angularSpeed r θ) :
    sqrt ((1-r^2)*Δ/r) ≤ sin d := by
  apply sine_bound_of_increment hr hr1 hd hdπ
  rw [hΔ]
  exact angular_speed_integral_bound hr hr1 hd (by linarith [Real.pi_pos])

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.AngularFibers -/
section
namespace OAI

namespace SymmetricMahler
open Real Complex Set Filter
open scoped Topology ContDiff

noncomputable def fiberDomain (q : ℝ) : Set ℝ :=
  {r | 0 < r ∧ r < 1 ∧ |q| < radialMap r}

lemma fiberDomain_isOpen (q : ℝ) : IsOpen (fiberDomain q) := by
  apply isOpen_iff_mem_nhds.mpr
  intro r hr
  have hc := (hasDerivAt_radialMap hr.1 hr.2.1).continuousAt
  have hm := hc (Ioi_mem_nhds hr.2.2)
  filter_upwards [Ioo_mem_nhds hr.1 hr.2.1, hm] with s hs hms
  exact ⟨hs.1,hs.2,hms⟩

lemma exists_fiberAngle {q r : ℝ} (hr : r ∈ fiberDomain q) :
    ∃ θ : ℝ, θ ∈ Ioo 0 Real.pi ∧ MahlerConformal.Q r θ = q := by
  have hq := abs_lt.mp hr.2.2
  exact (MahlerConformal.existsUnique_angle hr.1 hr.2.1 hq.1 hq.2).exists

/-- The unique upper-half-disk angle, extended by zero outside its open radial domain. -/
noncomputable def fiberAngle (q r : ℝ) : ℝ := by
  classical
  exact if hr : r ∈ fiberDomain q then Classical.choose (exists_fiberAngle hr) else 0

lemma fiberAngle_spec {q r : ℝ} (hr : r ∈ fiberDomain q) :
    fiberAngle q r ∈ Ioo 0 Real.pi ∧ MahlerConformal.Q r (fiberAngle q r) = q := by
  unfold fiberAngle
  rw [dite_eq_left hr]
  exact Classical.choose_spec (exists_fiberAngle hr)

/-- Local implicit angles agree with the globally chosen fiber by uniqueness.
Thus the global choice is smooth at every point of its open domain. -/
theorem contDiffAt_fiberAngle {q r : ℝ} (hr : r ∈ fiberDomain q) :
    ContDiffAt ℝ ∞ (fiberAngle q) r := by
  have hs := fiberAngle_spec hr
  obtain ⟨ψ,hψr,hψC,hψQ⟩ := exists_local_angle hr.1 hr.2.1 hs.1.1 hs.1.2
  have hψcont := hψC.continuousAt
  have hψrange : ∀ᶠ s in 𝓝 r, ψ s ∈ Ioo (0 : ℝ) Real.pi := by
    apply hψcont
    rw [hψr]
    exact Ioo_mem_nhds hs.1.1 hs.1.2
  apply hψC.congr_of_eventuallyEq
  filter_upwards [(fiberDomain_isOpen q).mem_nhds hr, hψrange, hψQ] with s hsd hsp hsQ
  have hg := fiberAngle_spec hsd
  have heq : MahlerConformal.Q s (fiberAngle q s) = MahlerConformal.Q s (ψ s) := by
    rw [hg.2, hsQ, hs.2]
  exact (MahlerConformal.Q_strictAntiOn hsd.1 hsd.2.1).injOn
    ⟨hg.1.1.le,hg.1.2.le⟩ ⟨hsp.1.le,hsp.2.le⟩ heq

/-- Measurability of the actual fiber angle, including its zero extension. -/
theorem measurable_fiberAngle (q : ℝ) : Measurable (fiberAngle q) := by
  classical
  have hc : ContinuousOn (fiberAngle q) (fiberDomain q) :=
    fun _ hr => (contDiffAt_fiberAngle hr).continuousAt.continuousWithinAt
  have hmeas := hc.measurable_piecewise continuous_zero.continuousOn
    (fiberDomain_isOpen q).measurableSet
  convert hmeas using 1
  ext r
  by_cases hr : r ∈ fiberDomain q
  · simp [hr]
  · simp [fiberAngle, hr]

/-- Every radius after r0 has a unique fiber angle when M(r0)=|q|. -/
theorem mem_fiberDomain_of_basepoint {q r₀ r : ℝ} (hr₀ : 0 ≤ r₀)
    (hq : radialMap r₀ = |q|) (hr : r ∈ Ioo r₀ 1) : r ∈ fiberDomain q := by
  have hrpos : 0 < r := hr₀.trans_lt hr.1
  refine ⟨hrpos,hr.2,?_⟩
  rw [← hq]
  exact strictMonoOn_radialMap ⟨hr₀,hr.1.trans hr.2⟩ ⟨hrpos.le,hr.2⟩ hr.1

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.FiberHeight -/
section
namespace OAI

namespace SymmetricMahler
open Real Complex Set Filter
open scoped Topology ContDiff

/-- The angular function B gives the imaginary part of the rotated complex derivative. -/
theorem rotated_derivative_im {r θ : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    r*((deriv MahlerConformal.F (MahlerConformal.polar r θ))*
      Complex.exp ((θ : ℂ)*Complex.I)).im = MahlerConformal.B r θ := by
  have hw : ‖MahlerConformal.polar r θ‖ < 1 := by rwa [MahlerConformal.norm_polar hr.le]
  have hF := (MahlerConformal.hasDerivAt_F_series hw).differentiableAt.hasDerivAt
  have hQ := (hF.comp (θ : ℂ) (MahlerConformal.hasDerivAt_polar_complex r θ)).real_of_complex
  have hq : HasDerivAt (MahlerConformal.Q r)
      ((deriv MahlerConformal.F (MahlerConformal.polar r θ))*
        (Complex.I*MahlerConformal.polar r θ)).re θ := hQ
  have heq := hq.unique (MahlerConformal.hasDerivAt_Q hr hr1 θ)
  have halg : ((deriv MahlerConformal.F (MahlerConformal.polar r θ))*
        (Complex.I*MahlerConformal.polar r θ)).re =
      -r*((deriv MahlerConformal.F (MahlerConformal.polar r θ))*
        Complex.exp ((θ : ℂ)*Complex.I)).im := by
    simp only [MahlerConformal.polar, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [halg] at heq
  linarith

noncomputable def fiberHeight (q r : ℝ) : ℝ :=
  MahlerConformal.S r (fiberAngle q r)

/-- The actual chosen fiber has positive vertical derivative on its open domain. -/
theorem hasDerivAt_fiberHeight {q r : ℝ} (hr : r ∈ fiberDomain q) :
    HasDerivAt (fiberHeight q)
      (r*‖deriv MahlerConformal.F (MahlerConformal.polar r (fiberAngle q r))‖^2 /
        MahlerConformal.B r (fiberAngle q r)) r := by
  have hs := fiberAngle_spec hr
  have hθ := (contDiffAt_fiberAngle hr).differentiableAt (by norm_num) |>.hasDerivAt
  have hw : ‖MahlerConformal.polar r (fiberAngle q r)‖ < 1 := by
    simpa only [MahlerConformal.norm_polar hr.1.le] using hr.2.1
  have hF := (MahlerConformal.hasDerivAt_F_series hw).differentiableAt.hasDerivAt
  have hlevel : ∀ᶠ s in 𝓝 r,
      (MahlerConformal.F (polarCurve (fiberAngle q) s)).re = q := by
    filter_upwards [(fiberDomain_isOpen q).mem_nhds hr] with s hs
    exact (fiberAngle_spec hs).2
  have hB := MahlerConformal.B_pos hr.1 hr.2.1 hs.1.1 hs.1.2
  have hrot := rotated_derivative_im hr.1 hr.2.1 (θ := fiberAngle q r)
  have him : 0 < ((deriv MahlerConformal.F (MahlerConformal.polar r (fiberAngle q r)))*
      Complex.exp ((fiberAngle q r : ℂ)*Complex.I)).im := by nlinarith [hr.1]
  have hv := image_polarCurve_vertical_derivative hF hθ hlevel him
  have hn : Complex.normSq ((deriv MahlerConformal.F (MahlerConformal.polar r (fiberAngle q r)))*
      Complex.exp ((fiberAngle q r : ℂ)*Complex.I)) =
      ‖deriv MahlerConformal.F (MahlerConformal.polar r (fiberAngle q r))‖^2 := by
    rw [Complex.normSq_eq_norm_sq, norm_mul]
    simp [Complex.norm_exp]
  rw [hn] at hv
  have hquot : ‖deriv MahlerConformal.F (MahlerConformal.polar r (fiberAngle q r))‖^2 /
      ((deriv MahlerConformal.F (MahlerConformal.polar r (fiberAngle q r)))*
        Complex.exp ((fiberAngle q r : ℂ)*Complex.I)).im =
      r*‖deriv MahlerConformal.F (MahlerConformal.polar r (fiberAngle q r))‖^2 /
        MahlerConformal.B r (fiberAngle q r) := by
    rw [← hrot]
    field_simp [hr.1.ne']
  rw [hquot] at hv
  exact hv

theorem deriv_fiberHeight_pos {q r : ℝ} (hr : r ∈ fiberDomain q) :
    0 < deriv (fiberHeight q) r := by
  rw [(hasDerivAt_fiberHeight hr).deriv]
  have hs := fiberAngle_spec hr
  have hw : ‖MahlerConformal.polar r (fiberAngle q r)‖ < 1 := by
    simpa only [MahlerConformal.norm_polar hr.1.le] using hr.2.1
  exact div_pos (mul_pos hr.1 (sq_pos_of_pos (norm_pos_iff.mpr (MahlerConformal.deriv_F_ne_zero hw))))
    (MahlerConformal.B_pos hr.1 hr.2.1 hs.1.1 hs.1.2)

theorem contDiffAt_fiberHeight {q r : ℝ} (hr : r ∈ fiberDomain q) :
    ContDiffAt ℝ ∞ (fiberHeight q) r := by
  have hp := contDiffAt_id.prodMk (contDiffAt_fiberAngle hr)
  have hS := contDiffAt_S_uncurry (θ := fiberAngle q r) hr.1 hr.2.1
  have hc := hS.comp r hp
  exact hc

/-- Each constructed upper vertical fiber is traversed strictly upward. -/
theorem strictMonoOn_fiberHeight {q r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hq : radialMap r₀ = |q|) : StrictMonoOn (fiberHeight q) (Ioo r₀ 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro r hr
    exact (hasDerivAt_fiberHeight (mem_fiberDomain_of_basepoint hr₀ hq hr)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    exact deriv_fiberHeight_pos (mem_fiberDomain_of_basepoint hr₀ hq hr)

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.PrimitiveBound -/
section
namespace OAI

namespace SymmetricMahler
open Real Set MeasureTheory

/-- Dividing the sine lower bound yields the exact residual reciprocal estimate. -/
theorem sine_reciprocal_bound {r θ Δ : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hΔ : 0 < Δ) (hsine : sqrt ((1-r^2)*Δ/r) ≤ sin θ) :
    (1-r^2)/(r*sin θ) ≤ sqrt (1-r^2)/(sqrt r*sqrt Δ) := by
  have hden : 0 < 1-r^2 := by nlinarith
  have hroot : 0 < sqrt ((1-r^2)*Δ/r) := sqrt_pos.2 (by positivity)
  have hs : 0 < sin θ := hroot.trans_le hsine
  calc
    _ ≤ (1-r^2)/(r*sqrt ((1-r^2)*Δ/r)) := by
      apply div_le_div_of_nonneg_left hden.le (by positivity)
      exact mul_le_mul_of_nonneg_left hsine hr.le
    _ = sqrt (1-r^2)/(sqrt r*sqrt Δ) := by
      rw [sqrt_div (mul_nonneg hden.le hΔ.le), sqrt_mul hden.le]
      have hr2 := sq_sqrt hr.le
      have hd2 := sq_sqrt hden.le
      field_simp
      nlinarith

/-- The reciprocal angular-speed estimate converts to the
error-integral density, with the explicit coefficient π. -/
theorem radial_primitive_density_bound {r θ Δ m : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hm : 0 ≤ m) (hΔ : 0 < Δ)
    (hsine : sqrt ((1-r^2)*Δ/r) ≤ sin θ) :
    (4*m/Real.pi)*(r^(2*m-1 : ℝ)/angularSpeed r θ) ≤
      2*m*r^(2*m-1 : ℝ) +
      Real.pi*(m*r^(2*m-3/2 : ℝ)*sqrt (1-r^2)/sqrt Δ) := by
  have hden : 0 < 1-r^2 := by nlinarith
  have hs : 0 < sin θ := (sqrt_pos.2 (show 0 < (1-r^2)*Δ/r by positivity)).trans_le hsine
  have hi := angular_speed_inverse_bound hr hr1 hs
  have hi' := sine_reciprocal_bound hr hr1 hΔ hsine
  have hrecip : 1/angularSpeed r θ ≤ Real.pi/2 +
      (Real.pi^2/4)*(sqrt (1-r^2)/(sqrt r*sqrt Δ)) := by
    have hh := mul_le_mul_of_nonneg_left hi' (show 0 ≤ Real.pi^2/4 by positivity)
    linarith
  have hpow : r^(2*m-1 : ℝ)/sqrt r = r^(2*m-3/2 : ℝ) := by
    rw [sqrt_eq_rpow, ← rpow_sub hr]
    congr 1
    ring
  calc
    _ = ((4*m/Real.pi)*r^(2*m-1 : ℝ))*(1/angularSpeed r θ) := by ring
    _ ≤ ((4*m/Real.pi)*r^(2*m-1 : ℝ))*(Real.pi/2 +
        (Real.pi^2/4)*(sqrt (1-r^2)/(sqrt r*sqrt Δ))) :=
      mul_le_mul_of_nonneg_left hrecip (by positivity)
    _ = 2*m*r^(2*m-1 : ℝ) +
        Real.pi*m*(r^(2*m-1 : ℝ)/sqrt r)*sqrt (1-r^2)/sqrt Δ := by
      field_simp
      ; ring
    _ = _ := by rw [hpow]; ring

/-- The radial form of the vertical primitive, before proving its equality
with the integral in the image domain. -/
noncomputable def radialPrimitiveDensity (θ : ℝ → ℝ) (m r : ℝ) : ℝ :=
  (4*m/Real.pi)*(r^(2*m-1 : ℝ)/angularSpeed r (θ r))

lemma radial_error_integrable {m r₀ : ℝ} (hm : 2 ≤ m) (hr₀ : 0 ≤ r₀) (hr₀1 : r₀ < 1) :
    IntervalIntegrable (errorIntegrand radialMap r₀ m) volume r₀ 1 :=
  (uniform_error_bound measurable_radialMap continuousOn_radialMap
    (fun _ hr => hasDerivAt_radialMap hr.1 hr.2) hm hr₀ hr₀1).1

/-- The density is integrable through the potentially singular initial radius;
the square-root sine bound, rather than an assumed endpoint regularity, controls it. -/
theorem radial_primitive_integrable {θ : ℝ → ℝ} {m r₀ s : ℝ}
    (hθ : Measurable θ) (hm : 2 ≤ m) (hr₀ : 0 ≤ r₀) (hr₀s : r₀ ≤ s) (hs1 : s < 1)
    (hsine : ∀ r ∈ Ioo r₀ 1,
      sqrt ((1-r^2)*(radialMap r-radialMap r₀)/r) ≤ sin (θ r)) :
    IntervalIntegrable (radialPrimitiveDensity θ m) volume r₀ s := by
  have hr₀1 : r₀ < 1 := hr₀s.trans_lt hs1
  have herr := (radial_error_integrable hm hr₀ hr₀1).mono_set
    (show uIcc r₀ s ⊆ uIcc r₀ 1 by
      rw [uIcc_of_le hr₀s, uIcc_of_le hr₀1.le]
      exact Icc_subset_Icc le_rfl hs1.le)
  have hpow : IntervalIntegrable (fun r : ℝ => 2*m*r^(2*m-1 : ℝ)) volume r₀ s :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inl (by linarith))).const_mul (2*m)
  have hmajor := hpow.add (herr.const_mul Real.pi)
  have hmeas : Measurable (radialPrimitiveDensity θ m) := by
    unfold radialPrimitiveDensity angularSpeed
    fun_prop
  apply hmajor.mono_fun' hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [uIoc_of_le hr₀s] at hr
  have hrpos : 0 < r := hr₀.trans_lt hr.1
  have hr1 : r < 1 := hr.2.trans_lt hs1
  have hΔ : 0 < radialMap r-radialMap r₀ :=
    sub_pos.mpr (strictMonoOn_radialMap ⟨hr₀,hr₀1⟩ ⟨hrpos.le,hr1⟩ hr.1)
  have hs := hsine r ⟨hr.1,hr1⟩
  have hsin : 0 < sin (θ r) :=
    (sqrt_pos.2 (show 0 < (1-r^2)*(radialMap r-radialMap r₀)/r by
      have : 0 < 1-r^2 := by nlinarith
      positivity)).trans_le hs
  have hn : 0 ≤ radialPrimitiveDensity θ m r := by
    unfold radialPrimitiveDensity angularSpeed
    have : 0 < 1-r^2 := by nlinarith
    have : 0 < arctan (2*r*sin (θ r)/(1-r^2)) := arctan_pos.mpr (by positivity)
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  exact radial_primitive_density_bound hrpos hr1 (by linarith) hΔ hs

/-- The leading term of the radial primitive integrates with coefficient exactly one. -/
theorem integral_radial_leading {m a b : ℝ} (hm : 0 < m) :
    (∫ r in a..b, 2*m*r^(2*m-1 : ℝ)) = b^(2*m : ℝ)-a^(2*m : ℝ) := by
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
  have he : 2*m-1+1 = 2*m := by ring
  rw [he]
  field_simp

/-- The radial primitive is bounded by s^(2m) plus π times the
uniformly controlled error. This bound does not assert equality
with the image-domain primitive. -/
theorem radial_primitive_integral_bound {θ : ℝ → ℝ} {m r₀ s : ℝ}
    (hθ : Measurable θ) (hm : 2 ≤ m) (hr₀ : 0 ≤ r₀) (hr₀s : r₀ ≤ s) (hs1 : s < 1)
    (hsine : ∀ r ∈ Ioo r₀ 1,
      sqrt ((1-r^2)*(radialMap r-radialMap r₀)/r) ≤ sin (θ r)) :
    (∫ r in r₀..s, radialPrimitiveDensity θ m r) ≤
      s^(2*m : ℝ) + Real.pi*(∫ r in r₀..(1 : ℝ), errorIntegrand radialMap r₀ m r) := by
  have hr₀1 : r₀ < 1 := hr₀s.trans_lt hs1
  have herr := radial_error_integrable hm hr₀ hr₀1
  have herr' := herr.mono_set
    (show uIcc r₀ s ⊆ uIcc r₀ 1 by
      rw [uIcc_of_le hr₀s, uIcc_of_le hr₀1.le]
      exact Icc_subset_Icc le_rfl hs1.le)
  have hpow : IntervalIntegrable (fun r : ℝ => 2*m*r^(2*m-1 : ℝ)) volume r₀ s :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inl (by linarith))).const_mul (2*m)
  have hcompare : (∫ r in r₀..s, radialPrimitiveDensity θ m r) ≤
      (∫ r in r₀..s, 2*m*r^(2*m-1 : ℝ) + Real.pi*errorIntegrand radialMap r₀ m r) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hr₀s
      (radial_primitive_integrable hθ hm hr₀ hr₀s hs1 hsine) (hpow.add (herr'.const_mul Real.pi))
    intro r hr
    have hrpos : 0 < r := hr₀.trans_lt hr.1
    have hr1 : r < 1 := hr.2.trans hs1
    have hΔ : 0 < radialMap r-radialMap r₀ :=
      sub_pos.mpr (strictMonoOn_radialMap ⟨hr₀,hr₀1⟩ ⟨hrpos.le,hr1⟩ hr.1)
    exact radial_primitive_density_bound hrpos hr1 (by linarith) hΔ (hsine r ⟨hr.1,hr1⟩)
  rw [intervalIntegral.integral_add hpow (herr'.const_mul Real.pi),
    integral_radial_leading (show 0 < m by linarith), intervalIntegral.integral_const_mul] at hcompare
  have herrmono : (∫ r in r₀..s, errorIntegrand radialMap r₀ m r) ≤
      (∫ r in r₀..(1 : ℝ), errorIntegrand radialMap r₀ m r) := by
    apply intervalIntegral.integral_mono_interval le_rfl hr₀s hs1.le _ herr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    unfold errorIntegrand
    have hrpos : 0 ≤ r := hr₀.trans hr.1.le
    positivity
  have hnonneg : 0 ≤ r₀^(2*m : ℝ) := rpow_nonneg hr₀ _
  nlinarith [mul_le_mul_of_nonneg_left herrmono Real.pi_pos.le]

/-- Uniform small error for every measurable angular fiber satisfying the
proved sine condition. The threshold is independent of the basepoint and fiber. -/
theorem radial_primitive_uniform_small {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℝ, ∀ m : ℝ, m₀ ≤ m → ∀ r₀ ∈ Ico (0 : ℝ) 1,
      ∀ θ : ℝ → ℝ, Measurable θ →
        (∀ r ∈ Ioo r₀ 1,
          sqrt ((1-r^2)*(radialMap r-radialMap r₀)/r) ≤ sin (θ r)) →
        ∀ s ∈ Ico r₀ 1,
          IntervalIntegrable (radialPrimitiveDensity θ m) volume r₀ s ∧
          (∫ r in r₀..s, radialPrimitiveDensity θ m r) < s^(2*m : ℝ)+ε := by
  obtain ⟨m₀, hm₀⟩ := conformal_radial_error_small (show 0 < ε/Real.pi by positivity)
  refine ⟨max m₀ 2, ?_⟩
  intro m hm r₀ hr₀ θ hθ hsine s hs
  have hm2 : 2 ≤ m := (le_max_right m₀ 2).trans hm
  have he := (hm₀ m ((le_max_left m₀ 2).trans hm) r₀ hr₀).2
  have hp := radial_primitive_integral_bound hθ hm2 hr₀.1 hs.1 hs.2 hsine
  refine ⟨radial_primitive_integrable hθ hm2 hr₀.1 hs.1 hs.2 hsine, ?_⟩
  have he' : Real.pi*(∫ r in r₀..(1 : ℝ), errorIntegrand radialMap r₀ m r) < ε := by
    have h := mul_lt_mul_of_pos_left he Real.pi_pos
    have heq : Real.pi*(ε/Real.pi) = ε := by field_simp
    rwa [heq] at h
  linarith

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.FiberPrimitive -/
section
namespace OAI

namespace SymmetricMahler
open Real Set MeasureTheory

/-- The actual chosen angular fiber satisfies the singular sine estimate. -/
theorem fiberAngle_sine_bound {q r₀ r : ℝ} (hr₀ : 0 ≤ r₀)
    (hq : radialMap r₀ = |q|) (hr : r ∈ Ioo r₀ 1) :
    sqrt ((1-r^2)*(radialMap r-radialMap r₀)/r) ≤ sin (fiberAngle q r) := by
  have hmem := mem_fiberDomain_of_basepoint hr₀ hq hr
  have hs := fiberAngle_spec hmem
  have h := MahlerConformal.sine_bound hmem.1 hmem.2.1 ⟨hs.1.1.le,hs.1.2.le⟩
  rw [hs.2, ← hq] at h
  exact h

/-- The small-error estimate for the angular
fibers; measurability and the sine estimate are consequences, not premises. -/
theorem fiber_primitive_uniform_small {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℝ, ∀ m : ℝ, m₀ ≤ m → ∀ r₀ ∈ Ico (0 : ℝ) 1,
      ∀ q : ℝ, radialMap r₀ = |q| → ∀ s ∈ Ico r₀ 1,
        IntervalIntegrable (radialPrimitiveDensity (fiberAngle q) m) volume r₀ s ∧
        (∫ r in r₀..s, radialPrimitiveDensity (fiberAngle q) m r) < s^(2*m : ℝ)+ε := by
  obtain ⟨m₀,hm₀⟩ := radial_primitive_uniform_small hε
  refine ⟨m₀, ?_⟩
  intro m hm r₀ hr₀ q hq s hs
  exact hm₀ m hm r₀ hr₀ (fiberAngle q) (measurable_fiberAngle q)
    (fun r hr => fiberAngle_sine_bound hr₀.1 hq hr) s hs

/-- A concrete nonnegative error function, valid also for every smaller m≥2. -/
noncomputable def planarError (m : ℝ) : ℝ := max 0 (Real.pi*errorEnvelope m)

lemma planarError_nonneg (m : ℝ) : 0 ≤ planarError m := le_max_left _ _

lemma planarError_tendsto_zero : Filter.Tendsto planarError Filter.atTop (nhds 0) := by
  have h := error_envelope_tendsto_zero.const_mul Real.pi
  have hh := Filter.Tendsto.max (tendsto_const_nhds (x := (0 : ℝ))) h
  change Filter.Tendsto (fun m : ℝ => max 0 (Real.pi*errorEnvelope m)) Filter.atTop (nhds 0)
  simpa only [mul_zero, max_self] using! hh

/-- The actual radial primitive obeys the concrete error bound for every m≥2,
not only eventually large m. -/
theorem fiber_primitive_bound {q r₀ m s : ℝ} (hm : 2 ≤ m) (hr₀ : 0 ≤ r₀)
    (hq : radialMap r₀ = |q|) (hs : s ∈ Ico r₀ 1) :
    (∫ r in r₀..s, radialPrimitiveDensity (fiberAngle q) m r) ≤ s^(2*m : ℝ)+planarError m := by
  have hp := radial_primitive_integral_bound (measurable_fiberAngle q) hm hr₀ hs.1 hs.2
    (fun r hr => fiberAngle_sine_bound hr₀ hq hr)
  have he := (uniform_error_bound measurable_radialMap continuousOn_radialMap
    (fun _ hr => hasDerivAt_radialMap hr.1 hr.2) hm hr₀ (hs.1.trans_lt hs.2)).2
  have he' := mul_le_mul_of_nonneg_left he Real.pi_pos.le
  have hmax : Real.pi*errorEnvelope m ≤ planarError m := le_max_right _ _
  linarith

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.RadialPrimitiveDeriv -/
section
namespace OAI

namespace SymmetricMahler
open Real Complex Set Filter MeasureTheory
open scoped Topology

noncomputable def radialPrimitive (q r₀ m r : ℝ) : ℝ :=
  ∫ t in r₀..r, radialPrimitiveDensity (fiberAngle q) m t

lemma continuousAt_radialPrimitiveDensity {q m r : ℝ} (hr : r ∈ fiberDomain q) :
    ContinuousAt (radialPrimitiveDensity (fiberAngle q) m) r := by
  have hθ := (contDiffAt_fiberAngle hr).continuousAt
  have hs := fiberAngle_spec hr
  have hrpos : 0 < r := hr.1
  have hden : 1-r^2 ≠ 0 := ne_of_gt (by nlinarith [hr.2.1])
  have hB : angularSpeed r (fiberAngle q r) ≠ 0 :=
    (MahlerConformal.B_pos hr.1 hr.2.1 hs.1.1 hs.1.2).ne'
  have hbcont : ContinuousAt (fun t => angularSpeed t (fiberAngle q t)) r := by
    unfold angularSpeed
    fun_prop
  unfold radialPrimitiveDensity
  exact continuousAt_const.mul ((Real.continuousAt_rpow_const r (2*m-1) (Or.inl hrpos.ne')).div hbcont hB)

lemma measurable_radialPrimitiveDensity (q m : ℝ) :
    Measurable (radialPrimitiveDensity (fiberAngle q) m) := by
  have hθ := measurable_fiberAngle q
  unfold radialPrimitiveDensity angularSpeed
  fun_prop

/-- The radial primitive has its defining density as derivative, including
an integrable singular lower endpoint. -/
theorem hasDerivAt_radialPrimitive {q r₀ m r : ℝ} (hm : 2 ≤ m) (hr₀ : 0 ≤ r₀)
    (hq : radialMap r₀ = |q|) (hr : r ∈ Ioo r₀ 1) :
    HasDerivAt (radialPrimitive q r₀ m)
      (radialPrimitiveDensity (fiberAngle q) m r) r := by
  have hi := radial_primitive_integrable (measurable_fiberAngle q) hm hr₀ hr.1.le hr.2
    (fun s hs => fiberAngle_sine_bound hr₀ hq hs)
  exact intervalIntegral.integral_hasDerivAt_right hi
    (measurable_radialPrimitiveDensity q m).stronglyMeasurable.stronglyMeasurableAtFilter
    (continuousAt_radialPrimitiveDensity (mem_fiberDomain_of_basepoint hr₀ hq hr))

/-- Dividing radial density by vertical speed gives the prescribed vertical
derivative. -/
theorem radial_density_div_vertical_speed {q r m : ℝ} (hr : r ∈ fiberDomain q) :
    radialPrimitiveDensity (fiberAngle q) m r / deriv (fiberHeight q) r =
      (4*m/Real.pi)*r^(2*m-2 : ℝ) /
        ‖deriv MahlerConformal.F (MahlerConformal.polar r (fiberAngle q r))‖^2 := by
  have hs := fiberAngle_spec hr
  have hB : MahlerConformal.B r (fiberAngle q r) ≠ 0 :=
    (MahlerConformal.B_pos hr.1 hr.2.1 hs.1.1 hs.1.2).ne'
  have hrne : r ≠ 0 := hr.1.ne'
  have hp : r^(2*m-1 : ℝ)/r = r^(2*m-2 : ℝ) := by
    rw [← rpow_sub_one hrne]
    congr 1
    ring
  rw [(hasDerivAt_fiberHeight hr).deriv]
  change ((4*m/Real.pi)*(r^(2*m-1 : ℝ)/MahlerConformal.B r (fiberAngle q r))) /
      (r*‖deriv MahlerConformal.F (MahlerConformal.polar r (fiberAngle q r))‖^2 /
        MahlerConformal.B r (fiberAngle q r)) = _
  calc
    _ = (4*m/Real.pi)*(r^(2*m-1 : ℝ)/r) /
        ‖deriv MahlerConformal.F (MahlerConformal.polar r (fiberAngle q r))‖^2 := by
      field_simp
    _ = _ := by rw [hp]

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ActualVerticalPrimitive -/
section
namespace OAI

namespace SymmetricMahler
open Real Complex Set Filter MeasureTheory
open scoped Topology

/-- The actual inverse radius in a vertical line of Omega. -/
noncomputable def verticalRadius (q t : ℝ) : ℝ :=
  ‖MahlerConformal.inverseF ((q : ℂ)+(t : ℂ)*Complex.I)‖

lemma sqrt_verticalRadiusSq (q t : ℝ) :
    sqrt (MahlerConformal.verticalRadiusSq q t) = verticalRadius q t := by
  unfold MahlerConformal.verticalRadiusSq verticalRadius
  rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem verticalRadius_polar {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    verticalRadius (MahlerConformal.Q r θ) (MahlerConformal.S r θ) = r := by
  rw [← sqrt_verticalRadiusSq, MahlerConformal.verticalRadiusSq_polar hr hr1,
    Real.sqrt_sq hr.le]

theorem hasDerivAt_verticalRadius_polar {r θ : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    HasDerivAt (verticalRadius (MahlerConformal.Q r θ))
      (MahlerConformal.B r θ/(r*‖deriv MahlerConformal.F (MahlerConformal.polar r θ)‖^2))
      (MahlerConformal.S r θ) := by
  have hv := MahlerConformal.verticalRadiusSq_polar hr hr1 θ
  have hnonzero : MahlerConformal.verticalRadiusSq (MahlerConformal.Q r θ)
      (MahlerConformal.S r θ) ≠ 0 := by rw [hv]; positivity
  have h := (MahlerConformal.hasDerivAt_verticalRadiusSq_polar hr hr1).sqrt hnonzero
  simp only [sqrt_verticalRadiusSq, verticalRadius_polar hr hr1] at h
  convert h using 1
  field_simp

theorem verticalRadius_fiber {q r : ℝ} (hr : r ∈ fiberDomain q) :
    verticalRadius q (fiberHeight q r) = r := by
  have hs := fiberAngle_spec hr
  have h := verticalRadius_polar hr.1 hr.2.1 (fiberAngle q r)
  rw [hs.2] at h
  exact h

theorem hasDerivAt_verticalRadius_fiber {q r : ℝ} (hr : r ∈ fiberDomain q) :
    HasDerivAt (verticalRadius q) (deriv (fiberHeight q) r)⁻¹ (fiberHeight q r) := by
  have hs := fiberAngle_spec hr
  have h := hasDerivAt_verticalRadius_polar hr.1 hr.2.1 (θ := fiberAngle q r)
  rw [hs.2] at h
  rw [(hasDerivAt_fiberHeight hr).deriv, inv_div]
  exact h

/-- Composition with the actual inverse radius has the prescribed vertical
primitive derivative, before taking the endpoint limit and global integral. -/
theorem hasDerivAt_actual_vertical_primitive {q r₀ m r : ℝ} (hm : 2 ≤ m) (hr₀ : 0 ≤ r₀)
    (hq : radialMap r₀ = |q|) (hr : r ∈ Ioo r₀ 1) :
    HasDerivAt (fun t => radialPrimitive q r₀ m (verticalRadius q t))
      ((4*m/Real.pi)*r^(2*m-2 : ℝ) /
        ‖deriv MahlerConformal.F (MahlerConformal.polar r (fiberAngle q r))‖^2)
      (fiberHeight q r) := by
  have hmem := mem_fiberDomain_of_basepoint hr₀ hq hr
  have hρ := hasDerivAt_verticalRadius_fiber hmem
  have hP := hasDerivAt_radialPrimitive hm hr₀ hq hr
  have h := hP.comp_of_eq (fiberHeight q r) hρ (verticalRadius_fiber hmem).symm
  have hquot := radial_density_div_vertical_speed (m := m) hmem
  simpa only [Function.comp_def, ← div_eq_mul_inv, hquot] using h

lemma fiber_image_eq {q r : ℝ} (hr : r ∈ fiberDomain q) :
    (q : ℂ)+(fiberHeight q r : ℂ)*Complex.I =
      MahlerConformal.F (MahlerConformal.polar r (fiberAngle q r)) := by
  have h := MahlerConformal.Q_add_S_I r (fiberAngle q r)
  rw [(fiberAngle_spec hr).2] at h
  exact h

lemma fiber_image_mem {q r : ℝ} (hr : r ∈ fiberDomain q) :
    (q : ℂ)+(fiberHeight q r : ℂ)*Complex.I ∈ MahlerConformal.Omega := by
  rw [fiber_image_eq hr]
  refine ⟨MahlerConformal.polar r (fiberAngle q r), ?_, rfl⟩
  simpa [MahlerConformal.norm_polar hr.1.le] using hr.2.1

lemma inverseF_fiber {q r : ℝ} (hr : r ∈ fiberDomain q) :
    MahlerConformal.inverseF ((q : ℂ)+(fiberHeight q r : ℂ)*Complex.I) =
      MahlerConformal.polar r (fiberAngle q r) := by
  rw [fiber_image_eq hr]
  apply MahlerConformal.inverseF_left
  simpa [MahlerConformal.norm_polar hr.1.le] using hr.2.1

/-- The derivative along the upper fiber, with h and h'
being the constructed holomorphic inverse and its derivative. -/
theorem actual_vertical_primitive_derivative {q r₀ m r : ℝ} (hm : 2 ≤ m) (hr₀ : 0 ≤ r₀)
    (hq : radialMap r₀ = |q|) (hr : r ∈ Ioo r₀ 1) :
    HasDerivAt (fun t => radialPrimitive q r₀ m (verticalRadius q t))
      ((4*m/Real.pi)*
        ‖MahlerConformal.inverseF ((q : ℂ)+(fiberHeight q r : ℂ)*Complex.I)‖^(2*m-2 : ℝ)*
        ‖deriv MahlerConformal.inverseF ((q : ℂ)+(fiberHeight q r : ℂ)*Complex.I)‖^2)
      (fiberHeight q r) := by
  have hmem := mem_fiberDomain_of_basepoint hr₀ hq hr
  have h := hasDerivAt_actual_vertical_primitive hm hr₀ hq hr
  rw [(MahlerConformal.hasDerivAt_inverseF (fiber_image_mem hmem)).deriv,
    inverseF_fiber hmem, MahlerConformal.norm_polar hmem.1.le, norm_inv, inv_pow]
  simpa only [div_eq_mul_inv] using h

/-- The actual inverse-coordinate primitive has the concrete planar error bound. -/
theorem actual_vertical_primitive_bound {q r₀ m r : ℝ} (hm : 2 ≤ m) (hr₀ : 0 ≤ r₀)
    (hq : radialMap r₀ = |q|) (hr : r ∈ Ioo r₀ 1) :
    radialPrimitive q r₀ m (verticalRadius q (fiberHeight q r)) ≤
      ‖MahlerConformal.inverseF ((q : ℂ)+(fiberHeight q r : ℂ)*Complex.I)‖^(2*m : ℝ)+planarError m := by
  have hmem := mem_fiberDomain_of_basepoint hr₀ hq hr
  rw [verticalRadius_fiber hmem, inverseF_fiber hmem, MahlerConformal.norm_polar hmem.1.le]
  exact fiber_primitive_bound hm hr₀ hq ⟨hr.1.le,hr.2⟩

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.PlanarDensity -/
section
namespace OAI

namespace SymmetricMahler
open Real Complex Set Filter MeasureTheory
open scoped Topology ContDiff

/-- The vertical primitive density, written with squared norms
so smoothness at the zero is explicit for integral m. -/
noncomputable def planarDensity (m : ℕ) (u : ℂ) : ℝ :=
  (4*(m : ℝ)/Real.pi)*Complex.normSq (MahlerConformal.inverseF u)^(m-1)*
    Complex.normSq (deriv MahlerConformal.inverseF u)

lemma contDiffAt_normSq_comp {f : ℂ → ℂ} {u : ℂ}
    (hf : ContDiffAt ℝ ∞ f u) : ContDiffAt ℝ ∞ (fun z => Complex.normSq (f z)) u := by
  have hre := Complex.reCLM.contDiff.contDiffAt.comp u hf
  have him := Complex.imCLM.contDiff.contDiffAt.comp u hf
  convert (hre.mul hre).add (him.mul him) using 1 ; rfl

/-- Smoothness of the actual vertical density, including at the origin. -/
theorem contDiffAt_planarDensity (m : ℕ) {u : ℂ} (hu : u ∈ MahlerConformal.Omega) :
    ContDiffAt ℝ ∞ (planarDensity m) u := by
  have hA := MahlerConformal.differentiableOn_inverseF.analyticAt
    (MahlerConformal.isOpen_Omega.mem_nhds hu)
  have hh : ContDiffAt ℝ ∞ MahlerConformal.inverseF u := hA.contDiffAt.restrict_scalars ℝ
  have hhd : ContDiffAt ℝ ∞ (deriv MahlerConformal.inverseF) u := hA.deriv.contDiffAt.restrict_scalars ℝ
  exact (contDiffAt_const.mul ((contDiffAt_normSq_comp hh).pow (m-1))).mul
    (contDiffAt_normSq_comp hhd)

lemma planarDensity_nonneg (m : ℕ) (u : ℂ) : 0 ≤ planarDensity m u := by
  have hh := Complex.normSq_nonneg (MahlerConformal.inverseF u)
  have hd := Complex.normSq_nonneg (deriv MahlerConformal.inverseF u)
  unfold planarDensity
  positivity

lemma planarDensity_pos {m : ℕ} (hm : 0 < m) {u : ℂ}
    (hu : u ∈ MahlerConformal.Omega) (hu0 : u ≠ 0) : 0 < planarDensity m u := by
  have hh : 0 < Complex.normSq (MahlerConformal.inverseF u) :=
    Complex.normSq_pos.mpr (fun h => hu0 ((MahlerConformal.inverseF_eq_zero_iff hu).mp h))
  have hhd : 0 < Complex.normSq (deriv MahlerConformal.inverseF u) :=
    Complex.normSq_pos.mpr (MahlerConformal.inverseF_deriv_ne_zero hu)
  unfold planarDensity
  positivity

/-- The original vertical integral, before its equality with the radial integral. -/
noncomputable def planarPrimitive (m : ℕ) (q t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, planarDensity m ((q : ℂ)+(s : ℂ)*Complex.I)

lemma continuousAt_planarDensity_vertical (m : ℕ) {q t : ℝ}
    (hu : (q : ℂ)+(t : ℂ)*Complex.I ∈ MahlerConformal.Omega) :
    ContinuousAt (fun s : ℝ => planarDensity m ((q : ℂ)+(s : ℂ)*Complex.I)) t := by
  have hl : ContinuousAt (fun s : ℝ => (q : ℂ)+(s : ℂ)*Complex.I) t := by fun_prop
  have hd := (contDiffAt_planarDensity m hu).continuousAt
  have hc := hd.comp (f := fun s : ℝ => (q : ℂ)+(s : ℂ)*Complex.I) hl
  exact hc

/-- The fundamental theorem yields the vertical derivative whenever
the segment from zero lies in Omega.
Segment containment is an explicit geometric premise. -/
theorem hasDerivAt_planarPrimitive (m : ℕ) {q t : ℝ}
    (hseg : ∀ s ∈ uIcc (0 : ℝ) t, (q : ℂ)+(s : ℂ)*Complex.I ∈ MahlerConformal.Omega) :
    HasDerivAt (planarPrimitive m q) (planarDensity m ((q : ℂ)+(t : ℂ)*Complex.I)) t := by
  have hi : IntervalIntegrable (fun s : ℝ => planarDensity m ((q : ℂ)+(s : ℂ)*Complex.I)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    intro s hs
    exact (continuousAt_planarDensity_vertical m (hseg s hs)).continuousWithinAt
  have hopen : IsOpen {s : ℝ | (q : ℂ)+(s : ℂ)*Complex.I ∈ MahlerConformal.Omega} :=
    MahlerConformal.isOpen_Omega.preimage
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hmeas := ContinuousAt.stronglyMeasurableAtFilter (μ := volume) hopen
    (fun s hs => continuousAt_planarDensity_vertical m hs) t (hseg t (right_mem_uIcc))
  exact intervalIntegral.integral_hasDerivAt_right hi hmeas
    (continuousAt_planarDensity_vertical m (hseg t (right_mem_uIcc)))

/-- The polynomial expression equals the norm-power density. -/
theorem planarDensity_eq (m : ℕ) (hm : 1 ≤ m) (u : ℂ) :
    planarDensity m u = (4*(m : ℝ)/Real.pi)*
      ‖MahlerConformal.inverseF u‖^(2*(m : ℝ)-2 : ℝ)*
      ‖deriv MahlerConformal.inverseF u‖^2 := by
  have he : ((2*(m-1) : ℕ) : ℝ) = 2*(m : ℝ)-2 := by
    rw [Nat.cast_mul, Nat.cast_sub hm]
    norm_num
    ; ring
  have hp : ‖MahlerConformal.inverseF u‖^(2*(m-1) : ℕ) =
      ‖MahlerConformal.inverseF u‖^(2*(m : ℝ)-2 : ℝ) := by
    rw [← Real.rpow_natCast, he]
  unfold planarDensity
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← pow_mul, hp]

/-- Both the radial inverse-coordinate primitive and the original vertical
integral have the same density on each upper fiber. -/
theorem hasDerivAt_actual_primitive_density {q r₀ r : ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hr₀ : 0 ≤ r₀) (hq : radialMap r₀ = |q|) (hr : r ∈ Ioo r₀ 1) :
    HasDerivAt (fun t => radialPrimitive q r₀ (m : ℝ) (verticalRadius q t))
      (planarDensity m ((q : ℂ)+(fiberHeight q r : ℂ)*Complex.I)) (fiberHeight q r) := by
  rw [planarDensity_eq m (by omega)]
  exact actual_vertical_primitive_derivative (by exact_mod_cast hm) hr₀ hq hr

lemma planarPrimitive_zero (m : ℕ) (q : ℝ) : planarPrimitive m q 0 = 0 := by
  simp [planarPrimitive]

lemma planarPrimitive_nonneg (m : ℕ) (q : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ planarPrimitive m q t :=
  intervalIntegral.integral_nonneg_of_forall ht (fun _s => planarDensity_nonneg m _)

/-- Positivity away from the single zero is sufficient for strict increase on
an entire vertical interval, including intervals crossing the origin. -/
theorem strictMonoOn_planarPrimitive {m : ℕ} (hm : 0 < m) {q l u : ℝ}
    (hl : l < 0) (hu : 0 < u)
    (hOmega : ∀ t ∈ Ioo l u, (q : ℂ)+(t : ℂ)*Complex.I ∈ MahlerConformal.Omega) :
    StrictMonoOn (planarPrimitive m q) (Ioo l u) := by
  have hcont : ∀ a b : ℝ, a ∈ Ioo l u → b ∈ Ioo l u →
      ContinuousOn (fun s : ℝ => planarDensity m ((q : ℂ)+(s : ℂ)*Complex.I)) (uIcc a b) := by
    intro a b ha hb s hs
    have hmem : s ∈ Ioo l u := by
      rcases le_total a b with hab | hba
      · rw [uIcc_of_le hab] at hs
        exact ⟨ha.1.trans_le hs.1,hs.2.trans_lt hb.2⟩
      · rw [uIcc_of_ge hba] at hs
        exact ⟨hb.1.trans_le hs.1,hs.2.trans_lt ha.2⟩
    exact (continuousAt_planarDensity_vertical m (hOmega s hmem)).continuousWithinAt
  intro a ha b hb hab
  have h0 : (0 : ℝ) ∈ Ioo l u := ⟨hl,hu⟩
  have hia := (hcont 0 a h0 ha).intervalIntegrable (μ := volume)
  have hiab := (hcont a b ha hb).intervalIntegrable (μ := volume)
  have heq := intervalIntegral.integral_add_adjacent_intervals hia hiab
  have hpos : 0 < ∫ s in a..b, planarDensity m ((q : ℂ)+(s : ℂ)*Complex.I) := by
    apply intervalIntegral.integral_pos hab
    · simpa only [uIcc_of_le hab.le] using hcont a b ha hb
    · intro s _
      exact planarDensity_nonneg m _
    · by_cases ha0 : a = 0
      · refine ⟨b,⟨hab.le,le_rfl⟩,planarDensity_pos hm (hOmega b hb) ?_⟩
        intro hz
        have him := congrArg Complex.im hz
        simp at him
        linarith
      · refine ⟨a,⟨le_rfl,hab.le⟩,planarDensity_pos hm (hOmega a ha) ?_⟩
        intro hz
        have him := congrArg Complex.im hz
        simp at him
        exact ha0 him
  change (∫ s in (0 : ℝ)..a, planarDensity m ((q : ℂ)+(s : ℂ)*Complex.I)) <
    ∫ s in (0 : ℝ)..b, planarDensity m ((q : ℂ)+(s : ℂ)*Complex.I)
  linarith

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.FiberEndpoint -/
section
namespace OAI

/-! Endpoints of the selected global angular fibers. -/

noncomputable section
open Real Complex Set Filter Metric
open scoped Topology
namespace SymmetricMahler
open MahlerConformal

lemma eventually_fiberDomain {q r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : r₀ < 1)
    (hq : radialMap r₀ = |q|) : ∀ᶠ r in 𝓝[>] r₀, r ∈ fiberDomain q := by
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hr₁).filter_mono nhdsWithin_le_nhds]
    with r hr hr1
  exact mem_fiberDomain_of_basepoint hr₀ hq ⟨hr,hr1⟩

lemma fiberAngle_neg {q r : ℝ} (hr : r ∈ fiberDomain q) :
    fiberAngle (-q) r = Real.pi - fiberAngle q r := by
  have hn : r ∈ fiberDomain (-q) := by simpa [fiberDomain, abs_neg] using hr
  have hs := fiberAngle_spec hr
  have ht := fiberAngle_spec hn
  apply (Q_strictAntiOn hr.1 hr.2.1).injOn ⟨ht.1.1.le,ht.1.2.le⟩
    ⟨by linarith [hs.1.2],by linarith [hs.1.1]⟩
  rw [ht.2, Q_pi_sub, hs.2]

lemma fiberHeight_neg {q r : ℝ} (hr : r ∈ fiberDomain q) :
    fiberHeight (-q) r = fiberHeight q r := by
  rw [fiberHeight, fiberAngle_neg hr]
  simp only [S, polar_pi_sub, F_odd, F_conj, Complex.neg_im, Complex.conj_im, neg_neg,
    fiberHeight]

/-- On the actual selected angle, the positive real basepoint has angle limit zero. -/
theorem fiberAngle_tendsto_zero {q r₀ : ℝ} (hr₀ : 0 < r₀) (hr₁ : r₀ < 1)
    (hq0 : 0 ≤ q) (hq : radialMap r₀ = |q|) :
    Tendsto (fiberAngle q) (𝓝[>] r₀) (𝓝 0) := by
  have hd := eventually_fiberDomain hr₀.le hr₁ hq
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hd] with r hr
    exact ha.trans (fiberAngle_spec hr).1.1
  · intro b hb
    let t := min (b/2) (Real.pi/2)
    have ht : 0 < t := lt_min (by linarith) Real.pi_div_two_pos
    have htπ : t < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
    have htb : t < b := (min_le_left _ _).trans_lt (by linarith)
    have hQ : Q r₀ t < q := by
      have h := Q_strictAntiOn hr₀ hr₁
        (show 0 ∈ Icc (0 : ℝ) Real.pi from ⟨le_rfl,Real.pi_pos.le⟩) ⟨ht.le,htπ.le⟩ ht
      rw [Q_zero] at h
      change Q r₀ t < radialMap r₀ at h
      simpa only [hq, abs_of_nonneg hq0] using h
    have hc : ContinuousAt (fun r : ℝ => Q r t) r₀ := by
      have hp : ContinuousAt (fun r : ℝ => polar r t) r₀ := by
        unfold polar
        fun_prop
      have hf := (hasDerivAt_F_series (w := polar r₀ t)
        (by rwa [norm_polar hr₀.le])).continuousAt
      exact Complex.continuous_re.continuousAt.comp (hf.comp (f := fun r : ℝ => polar r t) hp)
    have he : ∀ᶠ r in 𝓝[>] r₀, Q r t < q := (hc.tendsto.eventually (eventually_lt_nhds hQ)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hd, he] with r hr hQr
    have hs := fiberAngle_spec hr
    have hθ : fiberAngle q r < t := by
      by_contra h
      have hh := (Q_strictAntiOn hr.1 hr.2.1).antitoneOn
        ⟨ht.le,htπ.le⟩ ⟨hs.1.1.le,hs.1.2.le⟩ (le_of_not_gt h)
      rw [hs.2] at hh
      linarith
    exact hθ.trans htb

/-- Zero radius is handled by the norm of the actual polar preimage; no
angle at the origin is imposed. -/
theorem fiberHeight_tendsto_at_zero (q : ℝ) :
    Tendsto (fiberHeight q) (𝓝 0) (𝓝 0) := by
  have hn : Tendsto (fun r : ℝ => ‖polar r (fiberAngle q r)‖) (𝓝 0) (𝓝 0) := by
    simpa [polar, Complex.norm_exp] using (continuous_abs.tendsto (0 : ℝ))
  have hp : Tendsto (fun r : ℝ => polar r (fiberAngle q r)) (𝓝 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hn
  have hF := (hasDerivAt_F_series (w := 0) (by simp)).continuousAt.tendsto.comp hp
  change Tendsto (fun r => (F (polar r (fiberAngle q r))).im) (𝓝 0) (𝓝 0)
  simpa only [F_zero, Complex.zero_im, Function.comp_def] using Complex.continuous_im.continuousAt.tendsto.comp hF

/-- The endpoint of the selected fiber, including q=0. -/
theorem fiberHeight_tendsto_basepoint {q r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : r₀ < 1)
    (hq : radialMap r₀ = |q|) :
    Tendsto (fiberHeight q) (𝓝[>] r₀) (𝓝 0) := by
  rcases hr₀.eq_or_lt with hzero | hpos
  · subst r₀
    exact (fiberHeight_tendsto_at_zero q).mono_left nhdsWithin_le_nhds
  have hnonneg (p : ℝ) (hp : 0 ≤ p) (he : radialMap r₀ = |p|) :
      Tendsto (fiberHeight p) (𝓝[>] r₀) (𝓝 0) := by
    have ht := fiberAngle_tendsto_zero hpos hr₁ hp he
    have hc := (contDiffAt_S_uncurry (θ := 0) hpos hr₁).continuousAt.tendsto
    have hp : Tendsto (fun r : ℝ => (r, fiberAngle p r)) (𝓝[>] r₀) (𝓝 (r₀,0)) :=
      (show Tendsto (fun r : ℝ => r) (𝓝[>] r₀) (𝓝 r₀) from nhdsWithin_le_nhds).prodMk_nhds ht
    change Tendsto (fun r => S r (fiberAngle p r)) (𝓝[>] r₀) (𝓝 0)
    simpa only [Function.comp_def, S_zero] using hc.comp hp
  by_cases hp : 0 ≤ q
  · exact hnonneg q hp hq
  · have hn := hnonneg (-q) (by linarith) (by simpa using hq)
    apply hn.congr'
    filter_upwards [eventually_fiberDomain hr₀ hr₁ hq] with r hr
    exact fiberHeight_neg hr

end SymmetricMahler

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.GlobalVerticalGeometry -/
section
namespace OAI

/-! Global vertical intervals of the conformal image. -/

noncomputable section
open Real Complex Set Filter Metric
open scoped Topology
namespace SymmetricMahler
open MahlerConformal

/-- Exact vertical section of the previously constructed conformal image. -/
def verticalFiber (q : ℝ) : Set ℝ := {y | (q : ℂ) + (y : ℂ)*I ∈ Omega}

lemma exists_radial_basepoint {q : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 1) :
    ∃ r₀ ∈ Ico (0 : ℝ) 1, radialMap r₀ = |q| := by
  have hqa : |q| < 1 := abs_lt.mpr ⟨by linarith [hq.1],hq.2⟩
  have he := eventually_radius.and (F_real_tendsto_one.eventually (eventually_gt_nhds hqa))
  obtain ⟨r,hr,hqr⟩ := he.exists
  obtain ⟨t,ht,hte⟩ := intermediate_value_Icc hr.1.le (continuousOn_F_real hr.1.le hr.2)
    (show |q| ∈ Icc (F (0 : ℂ)).re (F (r : ℂ)).re by
      simpa [F_zero] using And.intro (abs_nonneg q) hqr.le)
  exact ⟨t,⟨ht.1,ht.2.trans_lt hr.2⟩,hte⟩

lemma fiberHeight_basepoint {q r₀ : ℝ} (hq : radialMap r₀ = |q|) :
    fiberHeight q r₀ = 0 := by
  have hn : r₀ ∉ fiberDomain q := by simp [fiberDomain, hq]
  simp [fiberHeight, fiberAngle, hn, S_zero]

lemma continuousOn_fiberHeight_basepoint {q r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : r₀ < 1)
    (hq : radialMap r₀ = |q|) : ContinuousOn (fiberHeight q) (Ico r₀ 1) := by
  intro r hr
  rcases hr.1.eq_or_lt with he | hlt
  · subst r
    have hc : ContinuousWithinAt (fiberHeight q) (Ioi r₀) r₀ := by
      rw [ContinuousWithinAt, fiberHeight_basepoint hq]
      exact fiberHeight_tendsto_basepoint hr₀ hr₁ hq
    exact (continuousWithinAt_Ioi_iff_Ici.mp hc).mono (fun _ h => h.1)
  · exact (hasDerivAt_fiberHeight (mem_fiberDomain_of_basepoint hr₀ hq ⟨hlt,hr.2⟩)).continuousAt.continuousWithinAt

lemma strictMonoOn_fiberHeight_basepoint {q r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : r₀ < 1)
    (hq : radialMap r₀ = |q|) : StrictMonoOn (fiberHeight q) (Ico r₀ 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
    (continuousOn_fiberHeight_basepoint hr₀ hr₁ hq)
  intro r hr
  rw [interior_Ico] at hr
  exact deriv_fiberHeight_pos (mem_fiberDomain_of_basepoint hr₀ hq hr)

lemma fiberHeight_pos {q r₀ r : ℝ} (hr₀ : 0 ≤ r₀) (hq : radialMap r₀ = |q|)
    (hr : r ∈ Ioo r₀ 1) : 0 < fiberHeight q r := by
  have h := strictMonoOn_fiberHeight_basepoint hr₀ (hr.1.trans hr.2) hq
    ⟨le_rfl,hr.1.trans hr.2⟩ ⟨hr.1.le,hr.2⟩ hr.1
  simpa [fiberHeight_basepoint hq] using h

lemma fiberHeight_nonneg {q r₀ r : ℝ} (hr₀ : 0 ≤ r₀) (hq : radialMap r₀ = |q|)
    (hr : r ∈ Ico r₀ 1) : 0 ≤ fiberHeight q r := by
  rcases hr.1.eq_or_lt with he | hlt
  · subst r; rw [fiberHeight_basepoint hq]
  · exact (fiberHeight_pos hr₀ hq ⟨hlt,hr.2⟩).le

lemma zero_mem_verticalFiber {q : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 1) : 0 ∈ verticalFiber q := by
  obtain ⟨t,ht,hF⟩ := exists_real_preimage hq
  have hw : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
    simpa [Complex.norm_real, abs_lt] using ht
  simpa [verticalFiber] using (show (q : ℂ) ∈ Omega from ⟨t,hw,hF⟩)

lemma fiberHeight_mem_verticalFiber {q r : ℝ} (hr : r ∈ fiberDomain q) :
    fiberHeight q r ∈ verticalFiber q := by
  refine ⟨polar r (fiberAngle q r), ?_, ?_⟩
  · simpa [norm_polar hr.1.le] using hr.2.1
  · apply Complex.ext
    · simpa [Q] using (fiberAngle_spec hr).2
    · simp [fiberHeight, S]

lemma verticalFiber_neg {q y : ℝ} (hy : y ∈ verticalFiber q) : -y ∈ verticalFiber q := by
  have h := Omega_conj hy
  simpa [verticalFiber, map_add, map_mul] using h

lemma angular_height_mem_image {q r₀ r θ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : r₀ < 1)
    (hq : radialMap r₀ = |q|) (hr : 0 < r) (hr1 : r < 1)
    (hθ : θ ∈ Icc 0 Real.pi) (hQ : Q r θ = q) :
    S r θ ∈ fiberHeight q '' Ico r₀ 1 := by
  by_cases hz : θ = 0
  · exact ⟨r₀,⟨le_rfl,hr₁⟩,by rw [hz,S_zero,fiberHeight_basepoint hq]⟩
  by_cases hp : θ = Real.pi
  · exact ⟨r₀,⟨le_rfl,hr₁⟩,by rw [hp,S_pi,fiberHeight_basepoint hq]⟩
  have hi : θ ∈ Ioo 0 Real.pi := ⟨lt_of_le_of_ne hθ.1 (Ne.symm hz),lt_of_le_of_ne hθ.2 hp⟩
  have hm := Q_mem_Ioo hr hr1 hi.1 hi.2
  rw [hQ] at hm
  have habs : |q| < radialMap r := abs_lt.mpr hm
  have hrr : r₀ < r := by
    by_contra h
    have hb := strictMonoOn_radialMap.monotoneOn ⟨hr.le,hr1⟩ ⟨hr₀,hr₁⟩ (le_of_not_gt h)
    rw [hq] at hb
    linarith
  have hd : r ∈ fiberDomain q := ⟨hr,hr1,habs⟩
  have hs := fiberAngle_spec hd
  have he := (Q_strictAntiOn hr hr1).injOn ⟨hs.1.1.le,hs.1.2.le⟩ hθ (hs.2.trans hQ.symm)
  exact ⟨r,⟨hrr.le,hr1⟩,by simp only [fiberHeight,he]⟩

/-- Every image height belongs to the global increasing upper fiber or its reflection. -/
theorem verticalFiber_eq_images {q r₀ : ℝ} (hqstrip : q ∈ Ioo (-1 : ℝ) 1)
    (hr₀ : 0 ≤ r₀) (hr₁ : r₀ < 1) (hq : radialMap r₀ = |q|) :
    verticalFiber q = fiberHeight q '' Ico r₀ 1 ∪
      (fun r => -fiberHeight q r) '' Ico r₀ 1 := by
  ext y
  constructor
  · rintro ⟨w,hw,hF⟩
    have hn : ‖w‖ < 1 := by simpa using hw
    have hQw : (F w).re = q := by rw [hF]; simp
    have hSw : (F w).im = y := by rw [hF]; simp
    by_cases hw0 : w = 0
    · have hy : y = 0 := by simpa [hw0,F_zero] using hSw.symm
      exact Or.inl ⟨r₀,⟨le_rfl,hr₁⟩,by rw [hy,fiberHeight_basepoint hq]⟩
    have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have he : polar ‖w‖ w.arg = w := Complex.norm_mul_exp_arg_mul_I w
    by_cases ha : 0 ≤ w.arg
    · have h := angular_height_mem_image hr₀ hr₁ hq hr hn ⟨ha,Complex.arg_le_pi w⟩
        (show Q ‖w‖ w.arg = q by simpa [Q,he] using hQw)
      exact Or.inl (by simpa [S,he,hSw] using h)
    · have har : -w.arg ∈ Icc (0 : ℝ) Real.pi :=
        ⟨by linarith,by linarith [Complex.neg_pi_lt_arg w]⟩
      have hep : polar ‖w‖ (-w.arg) = starRingEnd ℂ w := by rw [polar_neg_angle,he]
      have h := angular_height_mem_image hr₀ hr₁ hq hr hn har
        (show Q ‖w‖ (-w.arg) = q by simpa [Q,hep,F_conj] using hQw)
      obtain ⟨r,hrt,heq⟩ := h
      refine Or.inr ⟨r,hrt,?_⟩
      simpa [S,hep,F_conj,hSw] using congrArg Neg.neg heq
  · intro hy
    have hmem {r : ℝ} (hr : r ∈ Ico r₀ 1) : fiberHeight q r ∈ verticalFiber q := by
      rcases hr.1.eq_or_lt with he | ht
      · subst r; rw [fiberHeight_basepoint hq]; exact zero_mem_verticalFiber hqstrip
      · exact fiberHeight_mem_verticalFiber (mem_fiberDomain_of_basepoint hr₀ hq ⟨ht,hr.2⟩)
    rcases hy with ⟨r,hr,rfl⟩ | ⟨r,hr,rfl⟩
    · exact hmem hr
    · exact verticalFiber_neg (hmem hr)

/-- The actual global vertical section is an open interval containing zero. -/
theorem verticalFiber_interval {q : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 1) :
    IsOpen (verticalFiber q) ∧ OrdConnected (verticalFiber q) ∧ 0 ∈ verticalFiber q := by
  obtain ⟨r₀,hr₀,hbase⟩ := exists_radial_basepoint hq
  have hc := continuousOn_fiberHeight_basepoint hr₀.1 hr₀.2 hbase
  have hp := isPreconnected_Ico.image (fiberHeight q) hc
  have hn := isPreconnected_Ico.image (fun r => -fiberHeight q r) hc.neg
  have hz : (0 : ℝ) ∈ fiberHeight q '' Ico r₀ 1 ∩ (fun r => -fiberHeight q r) '' Ico r₀ 1 :=
    ⟨⟨r₀,⟨le_rfl,hr₀.2⟩,fiberHeight_basepoint hbase⟩,
     ⟨r₀,⟨le_rfl,hr₀.2⟩,by dsimp only; rw [fiberHeight_basepoint hbase,neg_zero]⟩⟩
  refine ⟨isOpen_Omega.preimage (by fun_prop),?_,zero_mem_verticalFiber hq⟩
  rw [verticalFiber_eq_images hq hr₀.1 hr₀.2 hbase]
  exact (IsPreconnected.union' ⟨0,hz⟩ hp hn).ordConnected

end SymmetricMahler

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.FiberPreimageEndpoint -/
section
namespace OAI

/-! Polar preimage limits along the vertical fibers. -/

noncomputable section
open Real Complex Set Filter Metric
open scoped Topology
namespace SymmetricMahler
open MahlerConformal

theorem fiberAngle_tendsto_pi {q r₀ : ℝ} (hr₀ : 0 < r₀) (hr₁ : r₀ < 1)
    (hqneg : q < 0) (hq : radialMap r₀ = |q|) :
    Tendsto (fiberAngle q) (𝓝[>] r₀) (𝓝 Real.pi) := by
  have ht := fiberAngle_tendsto_zero (q := -q) hr₀ hr₁ (by linarith) (by simpa using hq)
  have hn : Tendsto (fun r => Real.pi - fiberAngle (-q) r) (𝓝[>] r₀) (𝓝 Real.pi) := by
    simpa using tendsto_const_nhds.sub ht
  apply hn.congr'
  filter_upwards [eventually_fiberDomain hr₀.le hr₁ hq] with r hr
  rw [fiberAngle_neg hr]
  ring

/-- The sign convention includes q=0 without imposing an angle at radius zero. -/
theorem fiberPreimage_tendsto_basepoint {q r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : r₀ < 1)
    (hq : radialMap r₀ = |q|) :
    Tendsto (fun r => polar r (fiberAngle q r)) (𝓝[>] r₀)
      (𝓝 (if 0 ≤ q then (r₀ : ℂ) else -(r₀ : ℂ))) := by
  have hrad : Tendsto (fun r : ℝ => r) (𝓝[>] r₀) (𝓝 r₀) := nhdsWithin_le_nhds
  rcases hr₀.eq_or_lt with hz | hrpos
  · subst r₀
    have hn : Tendsto (fun r : ℝ => ‖polar r (fiberAngle q r)‖) (𝓝[>] 0) (𝓝 0) := by
      simpa [polar, Complex.norm_exp] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using tendsto_zero_iff_norm_tendsto_zero.mpr hn
  have hc : Continuous (fun p : ℝ × ℝ => polar p.1 p.2) := by unfold polar; fun_prop
  by_cases hp : 0 ≤ q
  · rw [ite_eq_left hp]
    have ht := fiberAngle_tendsto_zero hrpos hr₁ hp hq
    simpa only [Function.comp_def, polar_zero] using
      (hc.tendsto (r₀,0)).comp (hrad.prodMk_nhds ht)
  · rw [ite_eq_right hp]
    have ht := fiberAngle_tendsto_pi hrpos hr₁ (lt_of_not_ge hp) hq
    simpa only [Function.comp_def, polar_pi] using
      (hc.tendsto (r₀,Real.pi)).comp (hrad.prodMk_nhds ht)

end SymmetricMahler

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.GlobalFiberParametrization -/
section
namespace OAI

noncomputable section
open Real Complex Set Filter Metric
open scoped Topology
namespace SymmetricMahler
open MahlerConformal

theorem fiberDomain_eq_Ioo {q r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : r₀ < 1)
    (hq : radialMap r₀ = |q|) : fiberDomain q = Ioo r₀ 1 := by
  ext r
  constructor
  · intro hr
    refine ⟨?_,hr.2.1⟩
    by_contra h
    have hm := strictMonoOn_radialMap.monotoneOn ⟨hr.1.le,hr.2.1⟩ ⟨hr₀,hr₁⟩ (le_of_not_gt h)
    rw [hq] at hm
    linarith [hr.2.2]
  · exact mem_fiberDomain_of_basepoint hr₀ hq

lemma F_polar_fiberAngle {q r : ℝ} (hr : r ∈ fiberDomain q) :
    F (polar r (fiberAngle q r)) = (q : ℂ) + (fiberHeight q r : ℂ)*I := by
  apply Complex.ext
  · simpa [Q] using (fiberAngle_spec hr).2
  · simp [fiberHeight,S]

/-- The already proved conformal inverse agrees with the actual global polar choice. -/
theorem inverseF_fiberHeight {q r : ℝ} (hr : r ∈ fiberDomain q) :
    inverseF ((q : ℂ) + (fiberHeight q r : ℂ)*I) = polar r (fiberAngle q r) := by
  rw [← F_polar_fiberAngle hr]
  apply inverseF_left
  simpa [norm_polar hr.1.le] using hr.2.1

theorem norm_inverseF_fiberHeight {q r : ℝ} (hr : r ∈ fiberDomain q) :
    ‖inverseF ((q : ℂ) + (fiberHeight q r : ℂ)*I)‖ = r := by
  rw [inverseF_fiberHeight hr,norm_polar hr.1.le]

/-- No positive heights are omitted, and no spurious positive heights are added. -/
theorem positive_verticalFiber_eq_image {q r₀ : ℝ} (hqstrip : q ∈ Ioo (-1 : ℝ) 1)
    (hr₀ : 0 ≤ r₀) (hr₁ : r₀ < 1) (hq : radialMap r₀ = |q|) :
    verticalFiber q ∩ Ioi 0 = fiberHeight q '' Ioo r₀ 1 := by
  ext y
  constructor
  · rintro ⟨hy,hpos⟩
    rw [verticalFiber_eq_images hqstrip hr₀ hr₁ hq] at hy
    rcases hy with ⟨r,hr,he⟩ | ⟨r,hr,he⟩
    · have hlt : r₀ < r := by
        rcases hr.1.eq_or_lt with hz | ht
        · subst r
          rw [fiberHeight_basepoint hq] at he
          exact False.elim (by simp [← he] at hpos)
        · exact ht
      exact ⟨r,⟨hlt,hr.2⟩,he⟩
    · have hn := fiberHeight_nonneg hr₀ hq hr
      dsimp only at he
      change 0 < y at hpos
      linarith
  · rintro ⟨r,hr,rfl⟩
    exact ⟨fiberHeight_mem_verticalFiber (mem_fiberDomain_of_basepoint hr₀ hq hr),
      fiberHeight_pos hr₀ hq hr⟩

theorem fiberHeight_bijOn {q r₀ : ℝ} (hqstrip : q ∈ Ioo (-1 : ℝ) 1)
    (hr₀ : 0 ≤ r₀) (hr₁ : r₀ < 1) (hq : radialMap r₀ = |q|) :
    BijOn (fiberHeight q) (Ioo r₀ 1) (verticalFiber q ∩ Ioi 0) := by
  rw [positive_verticalFiber_eq_image hqstrip hr₀ hr₁ hq]
  exact ⟨mapsTo_image _ _, (strictMonoOn_fiberHeight hr₀ hq).injOn,
    surjOn_image _ _⟩

/-- The whole integration segment for the vertical primitive belongs to Omega. -/
theorem vertical_segment_mem_Omega {u : ℂ} (hu : u ∈ Omega) {t : ℝ}
    (ht : t ∈ uIcc 0 u.im) : (u.re : ℂ) + (t : ℂ)*I ∈ Omega := by
  have hq : u.re ∈ Ioo (-1 : ℝ) 1 := by
    rw [← image_re_F_disk]
    exact ⟨u,hu,rfl⟩
  have hv := verticalFiber_interval hq
  have hy : u.im ∈ verticalFiber u.re := by
    simpa only [verticalFiber, mem_ofPred_eq, Complex.re_add_im] using hu
  exact hv.2.1.uIcc_subset hv.2.2 hy ht

/-- Global geometry of F, Omega, inverseF and fiberHeight.
The fiber endpoints and parametrization give the geometric prerequisites
for the radial primitive, without asserting its derivative or bound. -/
theorem global_vertical_geometry {q : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 1) :
    IsOpen (verticalFiber q) ∧ OrdConnected (verticalFiber q) ∧
    0 ∈ verticalFiber q ∧
    ∃ r₀ ∈ Ico (0 : ℝ) 1, radialMap r₀ = |q| ∧
      fiberDomain q = Ioo r₀ 1 ∧
      StrictMonoOn (fiberHeight q) (Ico r₀ 1) ∧
      BijOn (fiberHeight q) (Ioo r₀ 1) (verticalFiber q ∩ Ioi 0) ∧
      Tendsto (fiberHeight q) (𝓝[>] r₀) (𝓝 0) ∧
      Tendsto (fun r => polar r (fiberAngle q r)) (𝓝[>] r₀)
        (𝓝 (if 0 ≤ q then (r₀ : ℂ) else -(r₀ : ℂ))) ∧
      ∀ r ∈ Ioo r₀ 1, ‖inverseF ((q : ℂ) + (fiberHeight q r : ℂ)*I)‖ = r := by
  obtain ⟨ho,hi,hz⟩ := verticalFiber_interval hq
  obtain ⟨r₀,hr₀,hbase⟩ := exists_radial_basepoint hq
  exact ⟨ho,hi,hz,r₀,hr₀,hbase,
    fiberDomain_eq_Ioo hr₀.1 hr₀.2 hbase,
    strictMonoOn_fiberHeight_basepoint hr₀.1 hr₀.2 hbase,
    fiberHeight_bijOn hq hr₀.1 hr₀.2 hbase,
    fiberHeight_tendsto_basepoint hr₀.1 hr₀.2 hbase,
    fiberPreimage_tendsto_basepoint hr₀.1 hr₀.2 hbase,
    fun r hr => norm_inverseF_fiberHeight (mem_fiberDomain_of_basepoint hr₀.1 hbase hr)⟩

end SymmetricMahler

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.PrimitiveEquality -/
section
namespace OAI

namespace SymmetricMahler
open Real Complex Set Filter MeasureTheory
open scoped Topology

/-- Along the actual fiber, the original vertical primitive has exactly the
radial density as derivative. This proves the substitution locally without
assuming a change-of-variables identity. -/
theorem hasDerivAt_planarPrimitive_fiber {q r₀ r : ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hr₀ : 0 ≤ r₀) (hq : radialMap r₀ = |q|) (hr : r ∈ Ioo r₀ 1)
    (hseg : ∀ t ∈ uIcc (0 : ℝ) (fiberHeight q r),
      (q : ℂ)+(t : ℂ)*Complex.I ∈ MahlerConformal.Omega) :
    HasDerivAt (fun s => planarPrimitive m q (fiberHeight q s))
      (radialPrimitiveDensity (fiberAngle q) (m : ℝ) r) r := by
  have hmem := mem_fiberDomain_of_basepoint hr₀ hq hr
  have hH : HasDerivAt (fiberHeight q) (deriv (fiberHeight q) r) r :=
    (hasDerivAt_fiberHeight hmem).differentiableAt.hasDerivAt
  have hG := (hasDerivAt_planarPrimitive m hseg).comp r hH
  have hA := (hasDerivAt_actual_primitive_density hm hr₀ hq hr).comp r hH
  have hR : HasDerivAt (radialPrimitive q r₀ (m : ℝ))
      (planarDensity m ((q : ℂ)+(fiberHeight q r : ℂ)*Complex.I)*deriv (fiberHeight q) r) r := by
    apply hA.congr_of_eventuallyEq
    filter_upwards [(fiberDomain_isOpen q).mem_nhds hmem] with s hs
    simp only [Function.comp_def, verticalRadius_fiber hs]
  have heq := hR.unique (hasDerivAt_radialPrimitive (m := (m : ℝ)) (by exact_mod_cast hm) hr₀ hq hr)
  rw [heq] at hG
  exact hG

/-- Global radial substitution follows once the fiber's endpoint continuity
and vertical-segment geometry have been established. -/
theorem planarPrimitive_eq_radial_of_geometry {q r₀ r : ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hr₀ : 0 ≤ r₀) (hq : radialMap r₀ = |q|) (hr : r ∈ Ioo r₀ 1)
    (hheight : ContinuousOn (fiberHeight q) (Icc r₀ r))
    (hseg : ∀ s ∈ Icc r₀ r, ∀ t ∈ uIcc (0 : ℝ) (fiberHeight q s),
      (q : ℂ)+(t : ℂ)*Complex.I ∈ MahlerConformal.Omega) :
    planarPrimitive m q (fiberHeight q r) = radialPrimitive q r₀ (m : ℝ) r := by
  let G : ℝ → ℝ := fun s => planarPrimitive m q (fiberHeight q s) - radialPrimitive q r₀ (m : ℝ) s
  have hi := radial_primitive_integrable (m := (m : ℝ)) (measurable_fiberAngle q) (by exact_mod_cast hm)
    hr₀ hr.1.le hr.2 (fun s hs => fiberAngle_sine_bound hr₀ hq hs)
  have hRcont : ContinuousOn (radialPrimitive q r₀ (m : ℝ)) (Icc r₀ r) := by
    simpa only [radialPrimitive, uIcc_of_le hr.1.le] using!
      intervalIntegral.continuousOn_primitive_interval' hi (show r₀ ∈ uIcc r₀ r from left_mem_uIcc)
  have hGcont : ContinuousOn G (Icc r₀ r) := by
    apply ContinuousOn.sub _ hRcont
    intro s hs
    exact (hasDerivAt_planarPrimitive m (hseg s hs)).continuousAt.comp_continuousWithinAt (hheight s hs)
  have hGder : ∀ s ∈ Ioo r₀ r, HasDerivAt G 0 s := by
    intro s hs
    have hs1 : s ∈ Ioo r₀ 1 := ⟨hs.1,hs.2.trans hr.2⟩
    have hleft := hasDerivAt_planarPrimitive_fiber hm hr₀ hq hs1 (hseg s ⟨hs.1.le,hs.2.le⟩)
    have hright := hasDerivAt_radialPrimitive (m := (m : ℝ)) (by exact_mod_cast hm) hr₀ hq hs1
    simpa only [G, Pi.sub_apply, sub_self] using! hleft.sub hright
  obtain ⟨s,hs,heq⟩ := exists_hasDerivAt_eq_slope G (fun _ => 0) hr.1 hGcont hGder
  have hzero : G r₀ = 0 := by simp [G, fiberHeight_basepoint hq, planarPrimitive_zero, radialPrimitive]
  rw [hzero, sub_zero] at heq
  have hGr : G r = 0 := by
    have h := (eq_div_iff (sub_pos.mpr hr.1).ne').mp heq
    simpa using h.symm
  exact sub_eq_zero.mp hGr

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.PlanarSymmetry -/
section
namespace OAI

namespace SymmetricMahler
open Real Complex Set Filter MeasureTheory
open scoped Topology

lemma inverseF_deriv_conj {u : ℂ} (hu : u ∈ MahlerConformal.Omega) :
    deriv MahlerConformal.inverseF (starRingEnd ℂ u) =
      starRingEnd ℂ (deriv MahlerConformal.inverseF u) := by
  have h := ((MahlerConformal.hasDerivAt_inverseF hu).differentiableAt.hasDerivAt).conj_conj
  have hd : HasDerivAt MahlerConformal.inverseF
      (starRingEnd ℂ (deriv MahlerConformal.inverseF u)) (starRingEnd ℂ u) := by
    apply h.congr_of_eventuallyEq
    filter_upwards [MahlerConformal.isOpen_Omega.mem_nhds (MahlerConformal.Omega_conj hu)] with v hv
    change MahlerConformal.inverseF v = starRingEnd ℂ (MahlerConformal.inverseF (starRingEnd ℂ v))
    rw [MahlerConformal.inverseF_conj hv]
    simp
  exact hd.deriv

lemma planarDensity_conj (m : ℕ) {u : ℂ} (hu : u ∈ MahlerConformal.Omega) :
    planarDensity m (starRingEnd ℂ u) = planarDensity m u := by
  unfold planarDensity
  rw [MahlerConformal.inverseF_conj hu, inverseF_deriv_conj hu]
  simp

/-- Conjugation changes the sign of the original vertical primitive. -/
theorem planarPrimitive_neg (m : ℕ) {q t : ℝ}
    (hseg : ∀ s ∈ uIcc (0 : ℝ) t, (q : ℂ)+(s : ℂ)*Complex.I ∈ MahlerConformal.Omega) :
    planarPrimitive m q (-t) = -planarPrimitive m q t := by
  have heq : (∫ s in (0 : ℝ)..t, planarDensity m ((q : ℂ)+((-s : ℝ) : ℂ)*Complex.I)) =
      planarPrimitive m q t := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hc : (q : ℂ)+((-s : ℝ) : ℂ)*Complex.I =
        starRingEnd ℂ ((q : ℂ)+(s : ℂ)*Complex.I) := by simp
    dsimp only
    rw [hc]
    exact planarDensity_conj m (hseg s hs)
  have hchange : (∫ s in (0 : ℝ)..t, planarDensity m ((q : ℂ)+((-s : ℝ) : ℂ)*Complex.I)) =
      -planarPrimitive m q (-t) := by
    change (∫ s in (0 : ℝ)..t, (fun x : ℝ => planarDensity m ((q : ℂ)+(x : ℂ)*Complex.I)) (-s)) = _
    have hc := intervalIntegral.integral_comp_neg
      (f := fun x : ℝ => planarDensity m ((q : ℂ)+(x : ℂ)*Complex.I)) (a := 0) (b := t)
    calc
      _ = ∫ s in (-t)..(0 : ℝ), planarDensity m ((q : ℂ)+(s : ℂ)*Complex.I) := by
        simpa only [neg_zero] using hc
      _ = _ := intervalIntegral.integral_symm 0 (-t)
  linarith

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.GlobalPlanarBound -/
section
namespace OAI

namespace SymmetricMahler
open Real Complex Set Filter MeasureTheory
open scoped Topology
open MahlerConformal

/-- The vertical integral is the radial primitive, with endpoint
continuity and every integration segment contained in the actual domain. -/
theorem planarPrimitive_eq_radial {q r₀ r : ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hr₀ : 0 ≤ r₀) (hq : radialMap r₀ = |q|) (hr : r ∈ Ioo r₀ 1) :
    planarPrimitive m q (fiberHeight q r) = radialPrimitive q r₀ (m : ℝ) r := by
  have hr₁ := hr.1.trans hr.2
  have hstrip : q ∈ Ioo (-1 : ℝ) 1 := by
    have hab : |q| < 1 := by
      rw [← hq]
      exact (F_re_mem_strip (w := (r₀ : ℂ)) (by simpa [Complex.norm_real,abs_of_nonneg hr₀] using hr₁)).2
    exact ⟨by linarith [(abs_lt.mp hab).1],(abs_lt.mp hab).2⟩
  apply planarPrimitive_eq_radial_of_geometry hm hr₀ hq hr
  · exact (continuousOn_fiberHeight_basepoint hr₀ hr₁ hq).mono
      (fun s hs => ⟨hs.1,hs.2.trans_lt hr.2⟩)
  · intro s hs t ht
    have hu : (q : ℂ)+(fiberHeight q s : ℂ)*I ∈ Omega := by
      rcases hs.1.eq_or_lt with he | hlt
      · subst s
        simpa [fiberHeight_basepoint hq, verticalFiber] using zero_mem_verticalFiber hstrip
      · exact fiberHeight_mem_verticalFiber (mem_fiberDomain_of_basepoint hr₀ hq ⟨hlt,hs.2.trans_lt hr.2⟩)
    simpa only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
      Complex.ofReal_im,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero,
      Complex.add_im,Complex.mul_im,zero_add,mul_one] using vertical_segment_mem_Omega hu (t := t) (by simpa using ht)

/-- The FTC applies at every point of Omega, including the real axis. -/
theorem hasDerivAt_planarPrimitive_global (m : ℕ) {q t : ℝ}
    (hu : (q : ℂ)+(t : ℂ)*I ∈ Omega) :
    HasDerivAt (planarPrimitive m q) (planarDensity m ((q : ℂ)+(t : ℂ)*I)) t := by
  apply hasDerivAt_planarPrimitive
  intro s hs
  simpa using vertical_segment_mem_Omega hu (t := s) (by simpa using hs)

/-- Uniform bound for the vertical integral on the upper section. -/
theorem planarPrimitive_upper_bound {m : ℕ} (hm : 2 ≤ m) {q t : ℝ}
    (hu : (q : ℂ)+(t : ℂ)*I ∈ Omega) (ht : 0 ≤ t) :
    planarPrimitive m q t ≤ ‖inverseF ((q : ℂ)+(t : ℂ)*I)‖^(2*(m : ℝ) : ℝ)+planarError m := by
  rcases ht.eq_or_lt with hz | hp
  · subst t
    rw [planarPrimitive_zero]
    exact add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (planarError_nonneg _)
  have hstrip : q ∈ Ioo (-1 : ℝ) 1 := by
    have h := F_re_mem_strip (w := inverseF ((q : ℂ)+(t : ℂ)*I)) (by simpa using inverseF_mem hu)
    rw [inverseF_right hu] at h
    simpa using h
  obtain ⟨r₀,hr₀,hq⟩ := exists_radial_basepoint hstrip
  have htmem : t ∈ verticalFiber q ∩ Ioi 0 := ⟨hu,hp⟩
  rw [positive_verticalFiber_eq_image hstrip hr₀.1 hr₀.2 hq] at htmem
  obtain ⟨r,hr,rfl⟩ := htmem
  rw [planarPrimitive_eq_radial hm hr₀.1 hq hr,
    norm_inverseF_fiberHeight (mem_fiberDomain_of_basepoint hr₀.1 hq hr)]
  exact fiber_primitive_bound (by exact_mod_cast hm) hr₀.1 hq ⟨hr.1.le,hr.2⟩

/-- Uniform bound for F, inverseF and the vertical integral:
one nonnegative error tends to zero and controls every point of Omega. -/
theorem planarPrimitive_abs_bound {m : ℕ} (hm : 2 ≤ m) {u : ℂ} (hu : u ∈ Omega) :
    |planarPrimitive m u.re u.im| ≤ ‖inverseF u‖^(2*(m : ℝ) : ℝ)+planarError m := by
  have he : (u.re : ℂ)+(u.im : ℂ)*I = u := Complex.re_add_im u
  have hseg : ∀ s ∈ uIcc (0 : ℝ) u.im, (u.re : ℂ)+(s : ℂ)*I ∈ Omega :=
    fun s hs => vertical_segment_mem_Omega hu hs
  by_cases ht : 0 ≤ u.im
  · rw [abs_of_nonneg (planarPrimitive_nonneg m u.re ht)]
    have hb := planarPrimitive_upper_bound hm (q := u.re) (t := u.im) (by simpa only [Complex.re_add_im] using hu) ht
    simpa only [Complex.re_add_im] using! hb
  · have hc := Omega_conj hu
    have hcp : (u.re : ℂ)+((-u.im : ℝ) : ℂ)*I = starRingEnd ℂ u := by
      apply Complex.ext <;> simp
    have hb := planarPrimitive_upper_bound hm (hcp ▸ hc) (neg_nonneg.mpr (le_of_not_ge ht))
    rw [planarPrimitive_neg m hseg,hcp,inverseF_conj hu] at hb
    have hn : planarPrimitive m u.re u.im ≤ 0 := by
      have hp := planarPrimitive_nonneg m u.re (neg_nonneg.mpr (le_of_not_ge ht))
      rw [planarPrimitive_neg m hseg] at hp
      linarith
    simpa only [abs_of_nonpos hn,Complex.norm_conj] using hb

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.GlobalPlanarMonotonicity -/
section
namespace OAI

namespace SymmetricMahler
open Real Complex Set Filter MeasureTheory
open scoped Topology

/-- The original primitive is strictly increasing on every entire actual
vertical section, including across its possible zero derivative at the origin. -/
theorem strictMonoOn_planarPrimitive_global {m : ℕ} (hm : 0 < m) {q : ℝ}
    (hq : q ∈ Ioo (-1 : ℝ) 1) :
    StrictMonoOn (planarPrimitive m q) (verticalFiber q) := by
  have hv := verticalFiber_interval hq
  have hcont : ∀ a b : ℝ, a ∈ verticalFiber q → b ∈ verticalFiber q →
      ContinuousOn (fun s : ℝ => planarDensity m ((q : ℂ)+(s : ℂ)*Complex.I)) (uIcc a b) := by
    intro a b ha hb s hs
    have hmem : s ∈ verticalFiber q := hv.2.1.uIcc_subset ha hb hs
    exact (continuousAt_planarDensity_vertical m hmem).continuousWithinAt
  intro a ha b hb hab
  have h0 : (0 : ℝ) ∈ verticalFiber q := hv.2.2
  have hia := (hcont 0 a h0 ha).intervalIntegrable (μ := volume)
  have hiab := (hcont a b ha hb).intervalIntegrable (μ := volume)
  have heq := intervalIntegral.integral_add_adjacent_intervals hia hiab
  have hpos : 0 < ∫ s in a..b, planarDensity m ((q : ℂ)+(s : ℂ)*Complex.I) := by
    apply intervalIntegral.integral_pos hab
    · simpa only [uIcc_of_le hab.le] using hcont a b ha hb
    · intro s _
      exact planarDensity_nonneg m _
    · by_cases ha0 : a = 0
      · refine ⟨b,⟨hab.le,le_rfl⟩,planarDensity_pos hm hb ?_⟩
        intro hz
        have him := congrArg Complex.im hz
        simp at him
        linarith
      · refine ⟨a,⟨le_rfl,hab.le⟩,planarDensity_pos hm ha ?_⟩
        intro hz
        have him := congrArg Complex.im hz
        simp at him
        exact ha0 him
  change (∫ s in (0 : ℝ)..a, planarDensity m ((q : ℂ)+(s : ℂ)*Complex.I)) <
    ∫ s in (0 : ℝ)..b, planarDensity m ((q : ℂ)+(s : ℂ)*Complex.I)
  linarith

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ActualFiniteStrips -/
section
namespace OAI

namespace SymmetricMahler
open Real Complex Set Finset
open MahlerConformal
variable {I J : Type*} [Fintype I] [fintypeJ : Fintype J]

noncomputable def stripCoordinate (A : J → I → ℝ) (z : (I → ℝ) × (I → ℝ)) (j : J) : ℂ :=
  (measurement A z.1 j : ℂ)+(measurement A z.2 j : ℂ)*Complex.I

noncomputable def stripDomain (A : J → I → ℝ) : Set ((I → ℝ) × (I → ℝ)) :=
  {z | ∀ j, stripCoordinate A z j ∈ Omega}

noncomputable def stripTau (A : J → I → ℝ) (m : ℕ) (z : (I → ℝ) × (I → ℝ)) : ℝ :=
  ∑ j, ‖inverseF (stripCoordinate A z j)‖^(2*(m : ℝ) : ℝ)

noncomputable def stripMap (A : J → I → ℝ) (m : ℕ) (z : (I → ℝ) × (I → ℝ)) :
    (I → ℝ) × (I → ℝ) :=
  (z.1,push A (fun j => planarPrimitive m (measurement A z.1 j) (measurement A z.2 j)))

lemma verticalFiber_realPart {q t : ℝ} (ht : t ∈ verticalFiber q) : q ∈ Ioo (-1 : ℝ) 1 := by
  have hu : (q : ℂ)+(t : ℂ)*Complex.I ∈ Omega := ht
  have h := F_re_mem_strip (w := inverseF ((q : ℂ)+(t : ℂ)*Complex.I))
    (by simpa using inverseF_mem hu)
  rw [inverseF_right hu] at h
  simpa using h

lemma strictMonoOn_planarPrimitive_any {m : ℕ} (hm : 0 < m) (q : ℝ) :
    StrictMonoOn (planarPrimitive m q) (verticalFiber q) := by
  intro a ha b hb hab
  exact strictMonoOn_planarPrimitive_global hm (verticalFiber_realPart ha) ha hb hab

/-- The finite-strip map is injective on its entire complex strip domain. -/
theorem stripMap_injOn (A : J → I → ℝ) (hA : Function.Injective (measurement A))
    {m : ℕ} (hm : 0 < m) : InjOn (stripMap A m) (stripDomain A) := by
  exact full_map_injOn A hA (fun x j => verticalFiber (measurement A x j))
    (fun x j => planarPrimitive m (measurement A x j))
    (fun x j => strictMonoOn_planarPrimitive_any hm _)

omit fintypeJ in
lemma stripDomain_realPart [Fintype J] (A : J → I → ℝ) {z : (I → ℝ) × (I → ℝ)}
    (hz : z ∈ stripDomain A) : z.1 ∈ stripBody A := by
  intro j
  exact (abs_lt.mpr (verticalFiber_realPart (hz j))).le

/-- The image functional bound uses the literal P and tau, with the
uniform analytic estimate proved rather than supplied as a premise. -/
theorem stripMap_pairing_bound (A : J → I → ℝ) {m : ℕ} (hm : 2 ≤ m)
    {z : (I → ℝ) × (I → ℝ)} (hz : z ∈ stripDomain A) (hτ : stripTau A m z < 1)
    {v : I → ℝ} (hv : v ∈ stripBody A) :
    (∑ i, (stripMap A m z).2 i*v i) < 1+Fintype.card J*planarError m := by
  apply image_bound_with_error A
    (fun j => planarPrimitive m (measurement A z.1 j) (measurement A z.2 j))
    (fun j => ‖inverseF (stripCoordinate A z j)‖^(2*(m : ℝ) : ℝ)) (planarError m)
    _ hτ v hv
  intro j
  simpa [stripCoordinate] using planarPrimitive_abs_bound hm (hz j)

/-- Polar body for the coordinate pairing. -/
def coordinatePolar (K : Set (I → ℝ)) : Set (I → ℝ) :=
  {p | ∀ v ∈ K, (∑ i, p i*v i) ≤ 1}

/-- Dividing the image's vertical component by 1+N epsilon places it in the
literal polar body of the strip intersection. -/
theorem normalized_stripMap_mem_polar (A : J → I → ℝ) {m : ℕ} (hm : 2 ≤ m)
    {z : (I → ℝ) × (I → ℝ)} (hz : z ∈ stripDomain A) (hτ : stripTau A m z < 1) :
    (fun i => (stripMap A m z).2 i/(1+Fintype.card J*planarError m)) ∈
      coordinatePolar (stripBody A) := by
  have hc : 0 < 1+Fintype.card J*planarError m := by
    have := planarError_nonneg (m : ℝ)
    positivity
  intro v hv
  have h := (stripMap_pairing_bound A hm hz hτ hv).le
  calc
    _ = (∑ i, (stripMap A m z).2 i*v i)/(1+Fintype.card J*planarError m) := by
      simp only [div_mul_eq_mul_div, sum_div]
    _ ≤ 1 := (div_le_one hc).mpr h

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.StripRankGeometry -/
section
namespace OAI

noncomputable section
namespace SymmetricMahler
open Set Finset Complex
open MahlerConformal
variable {I J : Type*} [Fintype I] [fintypeJ : Fintype J]

/-- The complexification of the real strip matrix, in real pair coordinates. -/
def stripCoordinateLinear (A : J → I → ℝ) :
    ((I → ℝ) × (I → ℝ)) →ₗ[ℝ] (J → ℂ) where
  toFun := stripCoordinate A
  map_add' z w := by
    ext j ; simp [stripCoordinate, measurement, mul_add, sum_add_distrib] ; ring
  map_smul' c z := by
    ext j ; simp [stripCoordinate, measurement, Finset.mul_sum, mul_left_comm, mul_comm]

omit fintypeJ in
lemma stripCoordinate_injective [Fintype J] (A : J → I → ℝ)
    (hA : Function.Injective (measurement A)) : Function.Injective (stripCoordinate A) := by
  intro z w h
  apply Prod.ext
  · apply hA
    funext j
    have := congrArg Complex.re (congrFun h j)
    simpa [stripCoordinate] using this
  · apply hA
    funext j
    have := congrArg Complex.im (congrFun h j)
    simpa [stripCoordinate] using this

omit fintypeJ in
lemma continuous_stripCoordinate [Fintype J] (A : J → I → ℝ) : Continuous (stripCoordinate A) :=
  (stripCoordinateLinear A).continuous_of_finiteDimensional

/-- Rank n implies properness of the full complexified matrix. -/
theorem stripCoordinate_isClosedEmbedding (A : J → I → ℝ)
    (hA : Function.Injective (measurement A)) :
    Topology.IsClosedEmbedding (stripCoordinate A) :=
  (stripCoordinateLinear A).isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr (stripCoordinate_injective A hA))

/-- Compact coordinate constraints have compact inverse image, with no
additional boundedness assumption on z. -/
theorem stripCoordinate_compact_preimage (A : J → I → ℝ)
    (hA : Function.Injective (measurement A)) {K : Set (J → ℂ)} (hK : IsCompact K) :
    IsCompact (stripCoordinate A ⁻¹' K) :=
  (stripCoordinate_isClosedEmbedding A hA).isCompact_preimage hK

omit fintypeJ in
@[simp] lemma stripCoordinate_zero [Fintype J] (A : J → I → ℝ) : stripCoordinate A 0 = 0 := by
  ext j ; simp [stripCoordinate, measurement]

lemma stripCoordinate_eq_zero_iff (A : J → I → ℝ)
    (hA : Function.Injective (measurement A)) {z : (I → ℝ) × (I → ℝ)} :
    stripCoordinate A z = 0 ↔ z = 0 := by
  rw [← stripCoordinate_zero A]
  exact (stripCoordinate_injective A hA).eq_iff

lemma stripGeometry_isOpen_domain (A : J → I → ℝ) : IsOpen (stripDomain A) := by
  have heq : stripDomain A = ⋂ j, (fun z => stripCoordinate A z j) ⁻¹' Omega := by
    ext z; simp [stripDomain]
  rw [heq]
  exact isOpen_iInter_of_finite fun j => isOpen_Omega.preimage
    ((continuous_apply j).comp (continuous_stripCoordinate A))

@[simp] lemma zero_mem_stripDomain (A : J → I → ℝ) :
    (0 : (I → ℝ) × (I → ℝ)) ∈ stripDomain A := by
  intro j
  simpa only [stripCoordinate_zero, Pi.zero_apply] using zero_mem_Omega

/-- The literal holomorphic map used in the mass application has only the
origin as a common zero. -/
theorem strip_power_common_zero (A : J → I → ℝ)
    (hA : Function.Injective (measurement A)) {m : ℕ} (hm : 0 < m)
    {z : (I → ℝ) × (I → ℝ)} (hz : z ∈ stripDomain A) :
    (∀ j, inverseF (stripCoordinate A z j) ^ m = 0) ↔ z = 0 := by
  constructor
  · intro h
    apply (stripCoordinate_eq_zero_iff A hA).mp
    funext j
    exact (inverseF_eq_zero_iff (hz j)).mp (eq_zero_of_pow_eq_zero (h j))
  · rintro rfl j
    simp [stripCoordinate_zero, inverseF_zero, hm.ne']

/-- The displayed leading homogeneous map also has no nonzero common zero. -/
theorem strip_leading_common_zero (A : J → I → ℝ)
    (hA : Function.Injective (measurement A)) {m : ℕ} (hm : 0 < m)
    {c : ℂ} (hc : c ≠ 0) {z : (I → ℝ) × (I → ℝ)} :
    (∀ j, (c * stripCoordinate A z j) ^ m = 0) ↔ z = 0 := by
  constructor
  · intro h
    apply (stripCoordinate_eq_zero_iff A hA).mp
    funext j
    exact (mul_eq_zero.mp (eq_zero_of_pow_eq_zero (h j))).resolve_left hc
  · rintro rfl j
    simp [stripCoordinate_zero, hm.ne']

end SymmetricMahler

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.StripCompactSublevels -/
section
namespace OAI

/-! The compact-sublevel property, with no regular-value
or compactness premise, for stripTau and stripDomain. -/
noncomputable section
namespace SymmetricMahler
open Set Finset Complex Metric Real
open MahlerConformal
variable {I J : Type*} [Fintype I] [Fintype J]

lemma stripTau_term_le (A : J → I → ℝ) (m : ℕ)
    (z : (I → ℝ) × (I → ℝ)) (j : J) :
    ‖inverseF (stripCoordinate A z j)‖ ^ (2 * (m : ℝ)) ≤ stripTau A m z := by
  unfold stripTau
  exact single_le_sum (fun k _ => Real.rpow_nonneg (norm_nonneg (inverseF (stripCoordinate A z k))) _) (mem_univ j)

/-- The coordinate bound using a closed disk
of radius R^(1/(2m)). -/
theorem strip_sublevel_coordinate_bound (A : J → I → ℝ) {m : ℕ} (hm : 0 < m)
    {R : ℝ} (hR : 0 ≤ R) {z : (I → ℝ) × (I → ℝ)}
    (hz : z ∈ stripDomain A) (hτ : stripTau A m z ≤ R) (j : J) :
    stripCoordinate A z j ∈ F '' closedBall (0 : ℂ) (R ^ (2 * (m : ℝ))⁻¹) := by
  refine ⟨inverseF (stripCoordinate A z j), ?_, inverseF_right (hz j)⟩
  rw [mem_closedBall_zero_iff]
  exact (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) hR (by positivity)).mpr
    ((stripTau_term_le A m z j).trans hτ)

lemma strip_radius_lt_one {m : ℕ} (hm : 0 < m) {R : ℝ} (hR : 0 ≤ R) (hR1 : R < 1) :
    R ^ (2 * (m : ℝ))⁻¹ < 1 := by
  exact (Real.rpow_lt_one_iff' hR (by positivity)).mpr hR1

lemma strip_disk_compact {m : ℕ} (hm : 0 < m) {R : ℝ}
    (hR : 0 ≤ R) (hR1 : R < 1) :
    IsCompact (F '' closedBall (0 : ℂ) (R ^ (2 * (m : ℝ))⁻¹)) ∧
    F '' closedBall (0 : ℂ) (R ^ (2 * (m : ℝ))⁻¹) ⊆ Omega := by
  have hs : closedBall (0 : ℂ) (R ^ (2 * (m : ℝ))⁻¹) ⊆ ball (0 : ℂ) 1 :=
    closedBall_subset_ball (strip_radius_lt_one hm hR hR1)
  exact ⟨(isCompact_closedBall _ _).image_of_continuousOn (differentiableOn_F.continuousOn.mono hs),
    image_mono hs⟩

/-- Rank gives a compact subset of U containing the closed
R-sublevel. The compact set is the inverse image of the product
of the F-images of closed disks. -/
theorem strip_sublevel_compact_container (A : J → I → ℝ)
    (hA : Function.Injective (measurement A)) {m : ℕ} (hm : 0 < m)
    {R : ℝ} (hR : 0 ≤ R) (hR1 : R < 1) :
    ∃ K : Set ((I → ℝ) × (I → ℝ)), IsCompact K ∧ K ⊆ stripDomain A ∧
      {z | z ∈ stripDomain A ∧ stripTau A m z ≤ R} ⊆ K := by
  let C := F '' closedBall (0 : ℂ) (R ^ (2 * (m : ℝ))⁻¹)
  have hC := strip_disk_compact hm hR hR1
  refine ⟨stripCoordinate A ⁻¹' {u : J → ℂ | ∀ j, u j ∈ C},
    stripCoordinate_compact_preimage A hA (isCompact_pi_infinite (fun _ => hC.1)), ?_, ?_⟩
  · intro z hz j
    exact hC.2 (hz j)
  · intro z hz j
    exact strip_sublevel_coordinate_bound A hm hR hz.1 hz.2 j

/-- The compact-sublevel mass hypothesis holds for the
finite-strip construction for every 0<R<1. Closure is ambient closure,
and is contained in the open domain. -/
theorem strip_sublevel_compact_closure (A : J → I → ℝ)
    (hA : Function.Injective (measurement A)) {m : ℕ} (hm : 0 < m)
    {R : ℝ} (hR : 0 < R) (hR1 : R < 1) :
    IsCompact (closure {z | z ∈ stripDomain A ∧ stripTau A m z < R}) ∧
      closure {z | z ∈ stripDomain A ∧ stripTau A m z < R} ⊆ stripDomain A := by
  obtain ⟨K, hK, hKU, hsub⟩ := strip_sublevel_compact_container A hA hm hR.le hR1
  have hs : {z | z ∈ stripDomain A ∧ stripTau A m z < R} ⊆ K :=
    fun z hz => hsub ⟨hz.1, hz.2.le⟩
  have hc := closure_minimal hs hK.isClosed
  exact ⟨hK.of_isClosed_subset isClosed_closure hc, hc.trans hKU⟩

end SymmetricMahler

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.StripSublevelTopology -/
section
namespace OAI

/-! Topological and rank properties of the finite-strip
sublevels. No differential, Jacobian or change-of-variables result is assumed. -/
noncomputable section
namespace SymmetricMahler
open Set Finset Complex Metric Real
open scoped Topology
open MahlerConformal
variable {I J : Type*} [Fintype I] [fintypeJ : Fintype J]

def measurementLinear (A : J → I → ℝ) : (I → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun := measurement A
  map_add' x y := by ext j; simp [measurement, mul_add, sum_add_distrib]
  map_smul' c x := by ext j; simp [measurement, Finset.mul_sum, mul_left_comm]

omit fintypeJ in
/-- The rank-n premise is exactly injectivity of measurement. -/
theorem measurement_full_rank_iff [Fintype J] (A : J → I → ℝ) :
    Module.finrank ℝ (LinearMap.range (measurementLinear A)) = Fintype.card I ↔
      Function.Injective (measurement A) := by
  have hd : Module.finrank ℝ (I → ℝ) = Fintype.card I := by simp
  constructor
  · intro h
    have hr := (measurementLinear A).finrank_range_add_finrank_ker
    rw [h, hd] at hr
    have hk : Module.finrank ℝ (LinearMap.ker (measurementLinear A)) = 0 := by omega
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk)
  · intro h
    exact (LinearMap.finrank_range_of_inj (f := measurementLinear A) h).trans hd

lemma stripTau_eq_sum_pow (A : J → I → ℝ) (m : ℕ) (z : (I → ℝ) × (I → ℝ)) :
    stripTau A m z = ∑ j, ‖inverseF (stripCoordinate A z j)‖ ^ (2*m) := by
  simp only [stripTau, show 2 * (m : ℝ) = ((2*m : ℕ) : ℝ) by norm_cast,
    Real.rpow_natCast]

/-- The literal tau is exactly the squared Euclidean norm of the displayed
holomorphic vector f_j = h((Az)_j)^m, expressed as a coordinate sum. -/
theorem stripTau_eq_sum_norm_sq (A : J → I → ℝ) (m : ℕ)
    (z : (I → ℝ) × (I → ℝ)) :
    stripTau A m z = ∑ j, ‖inverseF (stripCoordinate A z j) ^ m‖ ^ 2 := by
  simp [stripTau_eq_sum_pow, norm_pow, ← pow_mul, Nat.mul_comm]

lemma stripGeometry_continuousOn_tau (A : J → I → ℝ) (m : ℕ) :
    ContinuousOn (stripTau A m) (stripDomain A) := by
  simp_rw [show stripTau A m = fun z => ∑ j, ‖inverseF (stripCoordinate A z j)‖ ^ (2*m)
    from funext (stripTau_eq_sum_pow A m)]
  apply continuousOn_finsetSum
  intro j _
  exact ((differentiableOn_inverseF.continuousOn.comp
    ((continuous_apply j).comp (continuous_stripCoordinate A)).continuousOn
    (fun z (hz : z ∈ stripDomain A) => hz j)).norm).pow _

/-- Every strict sublevel is open in the ambient real 2n-space. -/
theorem isOpen_strip_sublevel (A : J → I → ℝ) (m : ℕ) (R : ℝ) :
    IsOpen {z | z ∈ stripDomain A ∧ stripTau A m z < R} := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hU := (stripGeometry_isOpen_domain A).mem_nhds hz.1
  have ht := ((stripGeometry_continuousOn_tau A m z hz.1).continuousAt hU).preimage_mem_nhds
    (isOpen_Iio.mem_nhds hz.2)
  exact Filter.inter_mem hU ht

/-- Closed R-sublevels are themselves compact for R<1, not merely bounded. -/
theorem isCompact_strip_closed_sublevel (A : J → I → ℝ)
    (hA : Function.Injective (measurement A)) {m : ℕ} (hm : 0 < m)
    {R : ℝ} (hR : 0 ≤ R) (hR1 : R < 1) :
    IsCompact {z | z ∈ stripDomain A ∧ stripTau A m z ≤ R} := by
  obtain ⟨K, hK, hKU, hs⟩ := strip_sublevel_compact_container A hA hm hR hR1
  have heq : {z | z ∈ stripDomain A ∧ stripTau A m z ≤ R} =
      K ∩ (stripTau A m) ⁻¹' Iic R := by
    ext z
    exact ⟨fun hz => ⟨hs hz, hz.2⟩, fun hz => ⟨hKU hz.1, hz.2⟩⟩
  rw [heq]
  exact hK.of_isClosed_subset
    (((stripGeometry_continuousOn_tau A m).mono hKU).preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic)
    inter_subset_left

end SymmetricMahler

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.StripGeometry -/
section
namespace OAI

noncomputable section
namespace SymmetricMahler
open Set Finset Complex Metric Real
open MahlerConformal
variable {I J : Type*} [Fintype I] [Fintype J]

lemma stripTau_nonneg (A : J → I → ℝ) (m : ℕ) (z : (I → ℝ) × (I → ℝ)) :
    0 ≤ stripTau A m z := by
  rw [stripTau_eq_sum_pow]
  exact sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _

lemma stripTau_zero (A : J → I → ℝ) {m : ℕ} (hm : 0 < m) :
    stripTau A m 0 = 0 := by
  simp [stripTau_eq_sum_pow, stripCoordinate_zero, inverseF_zero, hm.ne']

/-- No hidden zero away from the origin occurs in the literal tau. -/
theorem stripTau_eq_zero_iff (A : J → I → ℝ)
    (hA : Function.Injective (measurement A)) {m : ℕ} (hm : 0 < m)
    {z : (I → ℝ) × (I → ℝ)} (hz : z ∈ stripDomain A) :
    stripTau A m z = 0 ↔ z = 0 := by
  constructor
  · intro h
    apply (strip_power_common_zero A hA hm hz).mp
    intro j
    have hj : ‖inverseF (stripCoordinate A z j)‖ ^ (2*m) ≤ stripTau A m z := by
      rw [stripTau_eq_sum_pow]
      exact single_le_sum (fun k _ => pow_nonneg (norm_nonneg
        (inverseF (stripCoordinate A z k))) _) (mem_univ j)
    rw [h] at hj
    have hn := eq_zero_of_pow_eq_zero (le_antisymm hj (pow_nonneg (norm_nonneg _) _))
    rw [norm_eq_zero.mp hn]
    exact zero_pow hm.ne'
  · rintro rfl
    exact stripTau_zero A hm

theorem manuscript_finite_strip_geometry (A : J → I → ℝ)
    (hRank : Module.finrank ℝ (LinearMap.range (measurementLinear A)) = Fintype.card I)
    {m : ℕ} (hm : 2 ≤ m) :
    IsOpen (stripDomain A) ∧
    (0 : (I → ℝ) × (I → ℝ)) ∈ stripDomain A ∧
    (∀ z ∈ stripDomain A, (∀ j, inverseF (stripCoordinate A z j) ^ m = 0) ↔ z = 0) ∧
    deriv inverseF 0 ≠ 0 ∧
    (∀ z : (I → ℝ) × (I → ℝ),
      (∀ j, (deriv inverseF 0 * stripCoordinate A z j) ^ m = 0) ↔ z = 0) ∧
    (∀ R : ℝ, 0 < R → R < 1 →
      IsCompact (closure {z | z ∈ stripDomain A ∧ stripTau A m z < R}) ∧
      closure {z | z ∈ stripDomain A ∧ stripTau A m z < R} ⊆ stripDomain A) ∧
    IsOpen {z | z ∈ stripDomain A ∧ stripTau A m z < 1} := by
  have hA := (measurement_full_rank_iff A).mp hRank
  have hm0 : 0 < m := by omega
  have hc := inverseF_deriv_ne_zero zero_mem_Omega
  exact ⟨stripGeometry_isOpen_domain A, zero_mem_stripDomain A,
    fun _ hz => strip_power_common_zero A hA hm0 hz, hc,
    fun _ => strip_leading_common_zero A hA hm0 hc,
    fun _ hR hR1 => strip_sublevel_compact_closure A hA hm0 hR hR1,
    isOpen_strip_sublevel A m 1⟩

end SymmetricMahler

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.StripRegularValues -/
section
namespace OAI

/-! Regular positive levels of the literal strip tau. This specializes the
regular-value step to the actual conformal map; it is not a general Sard theorem. -/
noncomputable section
namespace SymmetricMahler
open Set Finset Complex
open MahlerConformal
variable {I J : Type*} [Fintype I] [fintypeJ : Fintype J]

lemma stripTau_eq_sum_normSq_pow (A : J → I → ℝ) (m : ℕ)
    (z : (I → ℝ) × (I → ℝ)) :
    stripTau A m z = ∑ j, Complex.normSq (inverseF (stripCoordinate A z j)) ^ m := by
  simp [stripTau_eq_sum_pow, pow_mul, Complex.normSq_eq_norm_sq]

omit fintypeJ in
lemma stripCoordinate_real_smul [Fintype J] (A : J → I → ℝ) (t : ℝ)
    (z : (I → ℝ) × (I → ℝ)) (j : J) :
    stripCoordinate A (t • z) j = (t : ℂ) * stripCoordinate A z j := by
  have h := congrFun ((stripCoordinateLinear A).map_smul t z) j
  change stripCoordinate A (t • z) j = t • stripCoordinate A z j at h
  simpa only [Complex.real_smul] using h

def stripTauRadialSlope (A : J → I → ℝ) (m : ℕ)
    (z : (I → ℝ) × (I → ℝ)) : ℝ :=
  ∑ j, (m : ℝ) * Complex.normSq (inverseF (stripCoordinate A z j)) ^ (m-1) *
    inverseRadiusRadialSlope (stripCoordinate A z j)

theorem hasDerivAt_stripTau_radial (A : J → I → ℝ) (m : ℕ)
    {z : (I → ℝ) × (I → ℝ)} (hz : z ∈ stripDomain A) :
    HasDerivAt (fun t : ℝ => stripTau A m (t • z)) (stripTauRadialSlope A m z) 1 := by
  simp_rw [stripTau_eq_sum_normSq_pow, stripCoordinate_real_smul]
  unfold stripTauRadialSlope
  convert (HasDerivAt.sum (u := Finset.univ) (fun j _ => by
    simpa using (hasDerivAt_inverseRadius_radial (hz j)).pow m)) using 1 ; try rfl
  ext t
  simp

theorem stripTauRadialSlope_pos (A : J → I → ℝ)
    (hA : Function.Injective (measurement A)) {m : ℕ} (hm : 0 < m)
    {z : (I → ℝ) × (I → ℝ)} (hz : z ∈ stripDomain A) (hz0 : z ≠ 0) :
    0 < stripTauRadialSlope A m z := by
  have hn : ∃ j, stripCoordinate A z j ≠ 0 := by
    by_contra h
    push Not at h
    exact hz0 ((stripCoordinate_eq_zero_iff A hA).mp (funext h))
  obtain ⟨j, hj⟩ := hn
  apply Finset.sum_pos'
  · intro k _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Complex.normSq_nonneg _) _))
      (inverseRadiusRadialSlope_nonneg (hz k))
  · refine ⟨j, Finset.mem_univ j, ?_⟩
    exact mul_pos (mul_pos (by exact_mod_cast hm)
      (pow_pos (Complex.normSq_pos.mpr ((inverseF_eq_zero_iff (hz j)).not.mpr hj)) _))
      (inverseRadiusRadialSlope_pos (hz j) hj)

theorem differentiableAt_stripTau (A : J → I → ℝ) (m : ℕ)
    {z : (I → ℝ) × (I → ℝ)} (hz : z ∈ stripDomain A) :
    DifferentiableAt ℝ (stripTau A m) z := by
  have hcoord : DifferentiableAt ℝ (stripCoordinate A) z :=
    (stripCoordinateLinear A).toContinuousLinearMap.differentiableAt
  have hinv : ∀ j, DifferentiableAt ℝ (fun z => inverseF (stripCoordinate A z j)) z := by
    intro j
    exact ((hasDerivAt_inverseF (hz j)).differentiableAt.restrictScalars ℝ).comp z
      ((ContinuousLinearMap.proj j : (J → ℂ) →L[ℝ] ℂ).differentiableAt.comp z hcoord)
  have heq : stripTau A m = fun z =>
      ∑ j, Complex.normSq (inverseF (stripCoordinate A z j)) ^ m := by
    funext z
    exact stripTau_eq_sum_normSq_pow A m z
  rw [heq]
  have hs : ∀ j, DifferentiableAt ℝ
      (fun z => Complex.normSq (inverseF (stripCoordinate A z j)) ^ m) z := by
    intro j
    have h := hinv j
    simp only [Complex.normSq_apply]
    fun_prop
  convert (DifferentiableAt.sum (u := Finset.univ) (fun j _ => hs j)) using 1 ; try rfl
  ext x
  simp

/-- Every positive value of the actual tau is regular. The derivative is
surjective onto the real scalars, the standard regular-value condition. -/
theorem stripTau_positive_regular (A : J → I → ℝ)
    (hA : Function.Injective (measurement A)) {m : ℕ} (hm : 0 < m)
    {R : ℝ} (hR : 0 < R) {z : (I → ℝ) × (I → ℝ)}
    (hz : z ∈ stripDomain A) (hlevel : stripTau A m z = R) :
    Function.Surjective (fderiv ℝ (stripTau A m) z) := by
  have hz0 : z ≠ 0 := by
    intro h
    subst z
    rw [stripTau_zero A hm] at hlevel
    linarith
  have hl : HasDerivAt (fun t : ℝ => t • z) z 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).smul_const z)
  have hf : HasFDerivAt (stripTau A m) (fderiv ℝ (stripTau A m) z) ((1 : ℝ) • z) := by
    simpa using (differentiableAt_stripTau A m hz).hasFDerivAt
  have hd := hf.comp_hasDerivAt 1 hl
  have he : (fderiv ℝ (stripTau A m) z) z = stripTauRadialSlope A m z := by
    simpa using hd.unique (hasDerivAt_stripTau_radial A m hz)
  have hp := stripTauRadialSlope_pos A hA hm hz hz0
  intro y
  refine ⟨(y / stripTauRadialSlope A m z) • z, ?_⟩
  rw [map_smul, he]
  change y / stripTauRadialSlope A m z * stripTauRadialSlope A m z = y
  exact div_mul_cancel₀ y hp.ne'

end SymmetricMahler

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.StripMassExhaustion -/
section
namespace OAI

/-! An explicit regular-level exhaustion and
continuity from below for arbitrary nonnegative mass densities. -/
noncomputable section
namespace SymmetricMahler
open Set Filter MeasureTheory
open scoped Topology ENNReal
variable {I J : Type*} [Fintype I] [Fintype J]

def stripRegularLevel (k : ℕ) : ℝ := 1 - (1/2 : ℝ) * (1/2 : ℝ)^k

lemma stripRegularLevel_mem (k : ℕ) : stripRegularLevel k ∈ Ioo (0 : ℝ) 1 := by
  have hp : 0 < (1/2 : ℝ)^k := pow_pos (by norm_num) _
  have hle : (1/2 : ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  constructor <;> dsimp [stripRegularLevel] <;> nlinarith

lemma strictMono_stripRegularLevel : StrictMono stripRegularLevel := by
  apply strictMono_nat_of_lt_succ
  intro k
  have hp : 0 < (1/2 : ℝ)^k := pow_pos (by norm_num) _
  simp only [stripRegularLevel, pow_succ]
  nlinarith

lemma tendsto_stripRegularLevel : Tendsto stripRegularLevel atTop (𝓝 1) := by
  have hp : Tendsto (fun k : ℕ => (1/2 : ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  change Tendsto (fun k : ℕ => 1 - (1/2 : ℝ) * (1/2 : ℝ)^k) atTop (𝓝 1)
  simpa only [mul_zero, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hp.const_mul (1/2 : ℝ))

/-- Explicit sequence for the actual tau, with no regular-value premise. -/
theorem strip_regular_value_sequence (A : J → I → ℝ)
    (hA : Function.Injective (measurement A)) {m : ℕ} (hm : 0 < m) :
    StrictMono stripRegularLevel ∧
    (∀ k, stripRegularLevel k ∈ Ioo (0 : ℝ) 1) ∧
    Tendsto stripRegularLevel atTop (𝓝 1) ∧
    ∀ k z, z ∈ stripDomain A → stripTau A m z = stripRegularLevel k →
      Function.Surjective (fderiv ℝ (stripTau A m) z) := by
  exact ⟨strictMono_stripRegularLevel, stripRegularLevel_mem, tendsto_stripRegularLevel,
    fun k _ hz he => stripTau_positive_regular A hA hm (stripRegularLevel_mem k).1 hz he⟩

lemma strip_regular_sublevels_monotone (A : J → I → ℝ) (m : ℕ) :
    Monotone (fun k => {z | z ∈ stripDomain A ∧ stripTau A m z < stripRegularLevel k}) := by
  intro a b hab z hz
  exact ⟨hz.1, hz.2.trans_le (strictMono_stripRegularLevel.monotone hab)⟩

lemma strip_regular_sublevels_union (A : J → I → ℝ) (m : ℕ) :
    (⋃ k, {z | z ∈ stripDomain A ∧ stripTau A m z < stripRegularLevel k}) =
      {z | z ∈ stripDomain A ∧ stripTau A m z < 1} := by
  ext z
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨k, hz, ht⟩
    exact ⟨hz, ht.trans (stripRegularLevel_mem k).2⟩
  · rintro ⟨hz, ht⟩
    have h : ∀ᶠ k in atTop, stripTau A m z < stripRegularLevel k :=
      tendsto_stripRegularLevel.eventually (Ioi_mem_nhds ht)
    obtain ⟨k, hk⟩ := h.exists
    exact ⟨k, hz, hk⟩

/-- Continuity from below of nonnegative mass on the actual sublevels. No
finiteness of the mass over the limiting open set is imposed. -/
theorem strip_mass_exhaustion_iSup (A : J → I → ℝ) (m : ℕ)
    (μ : Measure ((I → ℝ) × (I → ℝ))) (ρ : ((I → ℝ) × (I → ℝ)) → ℝ≥0∞) :
    (∫⁻ z in {z | z ∈ stripDomain A ∧ stripTau A m z < 1}, ρ z ∂μ) =
      ⨆ k, ∫⁻ z in {z | z ∈ stripDomain A ∧ stripTau A m z < stripRegularLevel k}, ρ z ∂μ := by
  rw [← strip_regular_sublevels_union A m]
  exact setLIntegral_iUnion_of_directed ρ
    (strip_regular_sublevels_monotone A m).directed_le

end SymmetricMahler

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.StripLevelGeometry -/
section
namespace OAI

/-! Positive levels of the literal strip tau are the compact boundaries of its
strict sublevels. This supplies set geometry, not boundary-chart integration. -/
noncomputable section
namespace SymmetricMahler
open Set Filter
open scoped Topology
variable {I J : Type*} [Fintype I] [Fintype J]

/-- The actual level set is compact in the ambient real 2n-space. -/
theorem isCompact_strip_level (A : J → I → ℝ)
    (hA : Function.Injective (measurement A)) {m : ℕ} (hm : 0 < m)
    {R : ℝ} (hR : 0 ≤ R) (hR1 : R < 1) :
    IsCompact {z | z ∈ stripDomain A ∧ stripTau A m z = R} := by
  have hK := isCompact_strip_closed_sublevel A hA hm hR hR1
  have hKU : {z | z ∈ stripDomain A ∧ stripTau A m z ≤ R} ⊆ stripDomain A :=
    fun _ hz => hz.1
  have hc := ((stripGeometry_continuousOn_tau A m).mono hKU).preimage_isClosed_of_isClosed
    hK.isClosed (isClosed_singleton (x := R))
  have he : {z | z ∈ stripDomain A ∧ stripTau A m z = R} =
      {z | z ∈ stripDomain A ∧ stripTau A m z ≤ R} ∩ (stripTau A m) ⁻¹' {R} := by
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨hz, ht⟩
      exact ⟨⟨hz, ht.le⟩, ht⟩
    · rintro ⟨⟨hz, _⟩, ht⟩
      exact ⟨hz, ht⟩
  rw [he]
  exact hK.of_isClosed_subset hc inter_subset_left

/-- The boundary used in Stokes is exactly tau=R, with no boundary-identification premise. -/
theorem frontier_strip_sublevel (A : J → I → ℝ)
    (hA : Function.Injective (measurement A)) {m : ℕ} (hm : 0 < m)
    {R : ℝ} (hR : 0 < R) (hR1 : R < 1) :
    frontier {z | z ∈ stripDomain A ∧ stripTau A m z < R} =
      {z | z ∈ stripDomain A ∧ stripTau A m z = R} := by
  let S := {z | z ∈ stripDomain A ∧ stripTau A m z < R}
  have hS : IsOpen S := isOpen_strip_sublevel A m R
  have hclosed := (isCompact_strip_closed_sublevel A hA hm hR.le hR1).isClosed
  have hclosure : closure S ⊆ {z | z ∈ stripDomain A ∧ stripTau A m z ≤ R} :=
    closure_minimal (fun _ hz => ⟨hz.1, hz.2.le⟩) hclosed
  change frontier S = _
  rw [frontier, hS.interior_eq]
  ext z
  constructor
  · rintro ⟨hz, hn⟩
    have hc := hclosure hz
    exact ⟨hc.1, le_antisymm hc.2 (le_of_not_gt (fun ht => hn ⟨hc.1, ht⟩))⟩
  · rintro ⟨hz, ht⟩
    refine ⟨?_, fun hs => (ne_of_lt hs.2) ht⟩
    by_contra hn
    have hmin : IsLocalMin (stripTau A m) z := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn,
        (stripGeometry_isOpen_domain A).mem_nhds hz] with w hw hwu
      rw [ht]
      exact le_of_not_gt (fun hwlt => hw (subset_closure (show w ∈ S from ⟨hwu, hwlt⟩)))
    have he := hmin.fderiv_eq_zero
    obtain ⟨v, hv⟩ := stripTau_positive_regular A hA hm hR hz ht (1 : ℝ)
    rw [he] at hv
    norm_num at hv

end SymmetricMahler

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.StripRegularLevels -/
section
namespace OAI

noncomputable section
namespace SymmetricMahler
open Set Filter MeasureTheory
open scoped Topology ENNReal
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Continuity from below, stated as convergence in the extended nonnegative reals. -/
theorem tendsto_strip_sublevel_mass (A : J → I → ℝ) (m : ℕ)
    (μ : Measure ((I → ℝ) × (I → ℝ))) (ρ : ((I → ℝ) × (I → ℝ)) → ℝ≥0∞) :
    Tendsto (fun k => ∫⁻ z in {z | z ∈ stripDomain A ∧ stripTau A m z < stripRegularLevel k}, ρ z ∂μ)
      atTop (𝓝 (∫⁻ z in {z | z ∈ stripDomain A ∧ stripTau A m z < 1}, ρ z ∂μ)) := by
  rw [strip_mass_exhaustion_iSup A m μ ρ]
  apply tendsto_atTop_iSup
  intro a b hab
  exact lintegral_mono_set (strip_regular_sublevels_monotone A m hab)

/-- The rank and exponent hypotheses yield an increasing
regular exhaustion with compact boundaries, without a regular-value premise. -/
theorem manuscript_strip_regular_exhaustion (A : J → I → ℝ)
    (hRank : Module.finrank ℝ (LinearMap.range (measurementLinear A)) = Fintype.card I)
    {m : ℕ} (hm : 2 ≤ m) :
    StrictMono stripRegularLevel ∧
    (∀ k, stripRegularLevel k ∈ Ioo (0 : ℝ) 1) ∧
    Tendsto stripRegularLevel atTop (𝓝 1) ∧
    (∀ k z, z ∈ stripDomain A → stripTau A m z = stripRegularLevel k →
      Function.Surjective (fderiv ℝ (stripTau A m) z)) ∧
    (∀ k, IsCompact {z | z ∈ stripDomain A ∧ stripTau A m z = stripRegularLevel k}) ∧
    (∀ k, frontier {z | z ∈ stripDomain A ∧ stripTau A m z < stripRegularLevel k} =
      {z | z ∈ stripDomain A ∧ stripTau A m z = stripRegularLevel k}) ∧
    (⋃ k, {z | z ∈ stripDomain A ∧ stripTau A m z < stripRegularLevel k}) =
      {z | z ∈ stripDomain A ∧ stripTau A m z < 1} := by
  have hA := (measurement_full_rank_iff A).mp hRank
  have hm0 : 0 < m := by omega
  obtain ⟨hs, hi, ht, hr⟩ := strip_regular_value_sequence A hA hm0
  exact ⟨hs, hi, ht, hr,
    fun k => isCompact_strip_level A hA hm0 (hi k).1.le (hi k).2,
    fun k => frontier_strip_sublevel A hA hm0 (hi k).1 (hi k).2,
    strip_regular_sublevels_union A m⟩

end SymmetricMahler

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SmallSphereLimits -/
section
namespace OAI

open MeasureTheory Metric Filter
open scoped Topology
namespace Mahler

/-- The small-sphere limit of Bochner integrals
on varying radius spheres, under the mass hypotheses alone. -/
theorem MassHypotheses.small_sphere_surface_integral_limit {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+1))} {f : Fin N → ComplexEuclidean (k+1) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+1)) ℂ} (h : MassHypotheses (k+1) N m U f G) :
    Tendsto (radiusSphereFlux k (logTau f)) (𝓝[>] 0)
      (𝓝 (unitSphereFlux k (logTau (polynomialMap G)))) := by
  apply h.small_sphere_flux_limit.congr'
  filter_upwards [self_mem_nhdsWithin, h.eventually_sphereAnnulus_log_regular] with r hr hreg
  symm
  apply radiusSphereFlux_eq_small r hr
  intro z
  obtain ⟨w, hw⟩ := sphereDilation_surjective r hr z
  have he : r • (w : ComplexEuclidean (k+1)) = z := congrArg Subtype.val hw
  rw [← he]
  exact (hreg w (sphere_subset_annulus _ w.property)).2.2

/-- Dimension-indexed surface flux, including an irrelevant zero-dimensional branch. -/
noncomputable def massSphereFlux : (n : ℕ) → (ComplexEuclidean n → ℂ) → ℝ → ℂ
  | 0, _, _ => 0
  | k+1, u, r => radiusSphereFlux k u r

noncomputable def massUnitSphereFlux : (n : ℕ) → (ComplexEuclidean n → ℂ) → ℂ
  | 0, _ => 0
  | k+1, u => unitSphereFlux k u

/-- The small-sphere limit in the full dimension variable, with the
mass hypotheses and no added analytic convergence assumptions. -/
theorem MassHypotheses.mass_small_sphere_limit {n N m : ℕ}
    {U : Set (ComplexEuclidean n)} {f : Fin N → ComplexEuclidean n → ℂ}
    {G : Fin N → MvPolynomial (Fin n) ℂ} (h : MassHypotheses n N m U f G) :
    Tendsto (massSphereFlux n (logTau f)) (𝓝[>] 0)
      (𝓝 (massUnitSphereFlux n (logTau (polynomialMap G)))) := by
  cases n with
  | zero => have hn := h.dimension_pos; omega
  | succ k => exact h.small_sphere_surface_integral_limit

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SphereDensityBridge -/
section
namespace OAI

open scoped BigOperators TensorProduct
open MeasureTheory Metric

namespace Mahler

private def restMap {κ : Type*} (σ : Equiv.Perm (Fin 1 ⊕ κ))
    (h : σ (Sum.inl 0) = Sum.inl 0) (j : κ) : κ :=
  match he : σ (Sum.inr j) with
  | .inl i => False.elim (by
      have hi : i = 0 := Subsingleton.elim _ _
      have hh := σ.injective (he.trans (by simpa [hi] using h.symm))
      cases hh)
  | .inr k => k

private lemma restMap_spec {κ : Type*} (σ : Equiv.Perm (Fin 1 ⊕ κ))
    (h : σ (Sum.inl 0) = Sum.inl 0) (j : κ) :
    Sum.inr (restMap σ h j) = σ (Sum.inr j) := by
  unfold restMap
  split
  · rename_i i he
    have hi : i = 0 := Subsingleton.elim _ _
    have hh := σ.injective (he.trans (by simpa [hi] using h.symm))
    cases hh
  · rename_i k he
    exact he.symm

private lemma perm_fixed_first_mem {κ : Type*} (σ : Equiv.Perm (Fin 1 ⊕ κ))
    (h : σ (Sum.inl 0) = Sum.inl 0) :
    σ ∈ (Equiv.Perm.sumCongrHom (Fin 1) κ).range := by
  have hs : σ.symm (Sum.inl 0) = Sum.inl 0 := by
    apply σ.injective
    simpa using h.symm
  let e : Equiv.Perm κ :=
    { toFun := restMap σ h
      invFun := restMap σ.symm hs
      left_inv := by
        intro j
        apply Sum.inr_injective (α := Fin 1)
        rw [restMap_spec, restMap_spec, σ.symm_apply_apply]
      right_inv := by
        intro j
        apply Sum.inr_injective (α := Fin 1)
        rw [restMap_spec, restMap_spec, σ.apply_symm_apply] }
  refine ⟨(Equiv.refl _, e), ?_⟩
  ext s
  cases s with
  | inl i =>
    have hi : i = 0 := Subsingleton.elim _ _
    simpa [hi] using h.symm
  | inr j => exact restMap_spec σ h j

/-- The shuffle product has coefficient one on an outward normal followed
by tangent vectors. This includes its normalization, in arbitrary degree. -/
lemma wedge_one_outward {T κ : Type*} [AddCommGroup T] [Module ℝ T]
    [Fintype κ] [DecidableEq κ]
    (a : T [⋀^Fin 1]→ₗ[ℝ] ℂ) (B : T [⋀^κ]→ₗ[ℝ] ℂ)
    (x : T) (v : κ → T) (hx : a (fun _ => x) = 1)
    (hv : ∀ j, a (fun _ => v j) = 0) :
    wedge a B (Sum.elim (fun _ => x) v) = B v := by
  classical
  let q0 : Equiv.Perm.ModSumCongr (Fin 1) κ := Quotient.mk'' (1 : Equiv.Perm (Fin 1 ⊕ κ))
  change (LinearMap.mul' ℝ ℂ) (a.domCoprod B (Sum.elim (fun _ => x) v)) = _
  simp only [AlternatingMap.domCoprod_apply, sum_apply, map_sum]
  rw [Finset.sum_eq_single q0]
  · simp [q0, AlternatingMap.domCoprod.summand_mk'', hx,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply]
  · intro q hq hne
    induction q using Quotient.inductionOn' with
    | h σ =>
      have hn : σ (Sum.inl 0) ≠ Sum.inl 0 := by
        intro he
        apply hne
        apply QuotientGroup.eq.mpr
        simpa using perm_fixed_first_mem σ he
      obtain ⟨j, hj⟩ : ∃ j, σ (Sum.inl 0) = Sum.inr j := by
        cases he : σ (Sum.inl 0) with
        | inl i => exact False.elim (hn (he.trans (congrArg Sum.inl (Subsingleton.elim i 0))))
        | inr j => exact ⟨j, rfl⟩
      have hz : a (fun i => Sum.elim (fun _ => x) v (σ (Sum.inl i))) = 0 := by
        convert hv j using 1
        congr 1
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        simp [hi, hj]
      simp [AlternatingMap.domCoprod.summand_mk'',
        MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, hz]
  · simp

/-- Ordered identification of the normal slot and recursive boundary slots. -/
def densityBridgeSlots (k : ℕ) :
    (Fin 1 ⊕ (Fin 1 ⊕ WedgePowerSlots k)) ≃ Fin ((2*k+1)+1) :=
  (sphereFrameSlots k).trans (ambientFinEquiv k)

lemma densityBridgeSlots_normal (k : ℕ) (i : Fin 1) :
    densityBridgeSlots k (Sum.inl i) = 0 := by
  exact ambientFinEquiv_real_zero k

lemma densityBridgeSlots_tangent (k : ℕ) (j : Fin 1 ⊕ WedgePowerSlots k) :
    densityBridgeSlots k (Sum.inr j) = (boundaryFinEquiv k j).succ := by
  cases j with
  | inl i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact ambientFinEquiv_imag_zero k
  | inr j => exact ambientFinEquiv_tail k j

lemma densityBridgeSlots_frame (k : ℕ) :
    sphereFrame k ∘ densityBridgeSlots k = sphereFluxFrame k := by
  funext s
  exact sphereFrame_interleaved k (sphereFrameSlots k s)

lemma densityBridgeSlots_cons (k : ℕ) (x : ComplexEuclidean (k+1))
    (v : Fin (2*k+1) → ComplexEuclidean (k+1)) :
    Matrix.vecCons x v ∘ densityBridgeSlots k =
      Sum.elim (fun _ => x) (v ∘ boundaryFinEquiv k) := by
  funext s
  cases s with
  | inl i => simp [Function.comp_def, densityBridgeSlots_normal]
  | inr j => simp [Function.comp_def, densityBridgeSlots_tangent]

/-- The recursive shuffle density is the normalized outward cofactor
coefficient. The slot equivalence preserves its positive orientation. -/
theorem sphereDensity_eq_orientedDensity {k : ℕ} {x : ComplexEuclidean (k+1)}
    (hx : ‖x‖ = 1)
    (B : ComplexEuclidean (k+1) [⋀^Fin 1 ⊕ WedgePowerSlots k]→ₗ[ℝ] ℂ) :
    sphereDensity k x B = orientedDensity (sphereFrame k) (sphereVolume k)
      (B.domDomCongr (boundaryFinEquiv k)) x := by
  classical
  let A := (wedge (sphereNormal x) B).domDomCongr (densityBridgeSlots k)
  have hframe : A (sphereFrame k) = sphereDensity k x B := by
    change wedge (sphereNormal x) B (sphereFrame k ∘ densityBridgeSlots k) = _
    rw [densityBridgeSlots_frame]
    rfl
  have hA : A = A (sphereFrame k) • sphereVolume k := by
    apply topForm_ext_on_basis (sphereFrame k).toBasis
    change A (sphereFrame k) = A (sphereFrame k) * sphereVolume k (sphereFrame k)
    rw [sphereVolume_orthonormalFrame, mul_one]
  obtain ⟨v, hv, hvol⟩ := exists_outward_tangent_frame hx
  have hnormal : sphereNormal x (fun _ => x) = 1 := by
    change (inner ℝ x x : ℂ) = 1
    simp [hx]
  have hav : A (Matrix.vecCons x v) = B (v ∘ boundaryFinEquiv k) := by
    change wedge (sphereNormal x) B (Matrix.vecCons x v ∘ densityBridgeSlots k) = _
    rw [densityBridgeSlots_cons]
    apply wedge_one_outward _ _ _ _ hnormal
    intro j
    change (inner ℝ x (v (boundaryFinEquiv k j)) : ℂ) = 0
    simp [hv]
  have he := congrArg (fun C => C (Matrix.vecCons x v)) hA
  change A (Matrix.vecCons x v) = A (sphereFrame k) * sphereVolume k (Matrix.vecCons x v) at he
  rw [hav, hframe, hvol, mul_one] at he
  have hd := orientedDensity_spec (sphereFrame k) (sphereVolume k)
    (sphereVolume_frame_ne_zero k) (B.domDomCongr (boundaryFinEquiv k)) hx v hv
  rw [hvol, mul_one] at hd
  exact he.symm.trans hd

/-- The area integrals agree pointwise for an arbitrary boundary form field.
No integrability hypothesis is needed for this real-valued identity. -/
theorem sphereFlux_eq_integral_sphereDensity (k : ℕ)
    (B : ComplexEuclidean (k+1) →
      ComplexEuclidean (k+1) [⋀^Fin 1 ⊕ WedgePowerSlots k]→ₗ[ℝ] ℂ) :
    sphereFlux k (fun x => (B x).domDomCongr (boundaryFinEquiv k)) =
      ∫ z : sphere (0 : ComplexEuclidean (k+1)) 1,
        (sphereDensity k z (B z)).re ∂sphereArea (k+1) := by
  apply integral_congr_ae
  filter_upwards [] with z
  have hz : ‖(z : ComplexEuclidean (k+1))‖ = 1 := by simp
  exact congrArg Complex.re (sphereDensity_eq_orientedDensity hz (B z)).symm

/-- The actual boundary density is integrable: C2 regularity and compactness
supply this premise, rather than assuming an integral exists. -/
lemma integrable_sphereBoundaryDensity {k : ℕ} {u : ComplexEuclidean (k+1) → ℂ}
    (hu : ∀ z : sphere (0 : ComplexEuclidean (k+1)) 1,
      ContDiffAt ℝ 2 u (z : ComplexEuclidean (k+1))) :
    Integrable (fun z : sphere (0 : ComplexEuclidean (k+1)) 1 =>
      sphereDensity k z (boundaryForm u k z)) (sphereArea (k+1)) := by
  let : IsFiniteMeasure (sphereArea (k+1)) := by unfold sphereArea; infer_instance
  let : CompactSpace (sphere (0 : ComplexEuclidean (k+1)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ComplexEuclidean (k+1)) 1)
  have hc : Continuous (fun z : sphere (0 : ComplexEuclidean (k+1)) 1 =>
      sphereDensity k z (boundaryForm u k z)) := by
    simpa using continuous_radiusFluxDensity 1 hu
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The complex flux used for the rescaling limit and the real cofactor flux
used for homogeneous deformation have exactly the same real part. -/
theorem unitSphereFlux_re_eq_sphereFlux {k : ℕ} {u : ComplexEuclidean (k+1) → ℂ}
    (hu : ∀ z : sphere (0 : ComplexEuclidean (k+1)) 1,
      ContDiffAt ℝ 2 u (z : ComplexEuclidean (k+1))) :
    (unitSphereFlux k u).re = sphereFlux k (boundaryFormFin (dcLinear u)) := by
  unfold unitSphereFlux sphereFlux
  have hi := integral_re (integrable_sphereBoundaryDensity hu)
  simp only [RCLike.re_eq_complex_re] at hi
  rw [← hi]
  apply integral_congr_ae
  filter_upwards [] with z
  have hz : ‖(z : ComplexEuclidean (k+1))‖ = 1 := by simp
  exact congrArg Complex.re (sphereDensity_eq_orientedDensity hz (boundaryForm u k z))

/-- For the homogeneous polynomial, the endpoint equality
requires only the mass hypotheses. -/
theorem MassHypotheses.unitSphereFlux_re_eq_homogeneousSphereFlux {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+1))} {f : Fin N → ComplexEuclidean (k+1) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+1)) ℂ} (h : MassHypotheses (k+1) N m U f G) :
    (unitSphereFlux k (logTau (polynomialMap G))).re = homogeneousSphereFlux k N G := by
  apply unitSphereFlux_re_eq_sphereFlux
  intro z
  apply contDiffAt_logTau_of_open isOpen_univ (Set.mem_univ (z : ComplexEuclidean (k+1)))
    (fun j => (polynomialMap_differentiable G j).differentiableOn)
  have hz : (z : ComplexEuclidean (k+1)) ≠ 0 := by
    intro he
    have hh : ‖(z : ComplexEuclidean (k+1))‖ = 1 := by simp
    simp [he] at hh
  exact tau_pos_of_component_ne_zero (h.leading_nonzero z hz)

/-- The varying-radius surface integrals converge to the actual homogeneous
cofactor endpoint. No unproved homogeneous-flux constancy is used here. -/
theorem MassHypotheses.small_sphere_real_flux_limit {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+1))} {f : Fin N → ComplexEuclidean (k+1) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+1)) ℂ} (h : MassHypotheses (k+1) N m U f G) :
    Filter.Tendsto (fun r => (radiusSphereFlux k (logTau f) r).re)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (homogeneousSphereFlux k N G)) := by
  rw [← h.unitSphereFlux_re_eq_homogeneousSphereFlux]
  exact Complex.continuous_re.continuousAt.tendsto.comp h.small_sphere_surface_integral_limit

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.HomogeneousCircleIntegral -/
section
namespace OAI

open Complex MeasureTheory Metric

namespace Mahler

lemma wedge_zero_right {T ι κ : Type*} [AddCommGroup T] [Module ℝ T]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (a : T [⋀^ι]→ₗ[ℝ] ℂ) : wedge a (0 : T [⋀^κ]→ₗ[ℝ] ℂ) = 0 := by
  have h := wedge_sum_right (∅ : Finset ℕ) a (fun _ => (0 : T [⋀^κ]→ₗ[ℝ] ℂ))
  simpa only [Finset.sum_empty] using h

lemma boundaryResidualFin_zero_dim
    (a b : ComplexEuclidean 1 → ComplexEuclidean 1 →L[ℝ] ℂ) (x : ComplexEuclidean 1) :
    boundaryResidualFin (k := 0) a b x = 0 := by
  simp [boundaryResidualFin, wedgePowerVariation, wedge_zero_right]

/-- In complex dimension one there is no residual term. This is actual
pointwise constancy of the oriented density, not an integral assumption. -/
theorem MassHypotheses.circle_density_const {N m : ℕ}
    {U : Set (ComplexEuclidean 1)} {f : Fin N → ComplexEuclidean 1 → ℂ}
    {G : Fin N → MvPolynomial (Fin 1) ℂ} (h : MassHypotheses 1 N m U f G)
    {x : ComplexEuclidean 1} (hx : ‖x‖ = 1) (s t : ℝ) :
    orientedDensity (sphereFrame 0) (sphereVolume 0)
      (boundaryFormFin (alphaPath (polynomialMap G) (coordinateMap 1) m s) x) x =
    orientedDensity (sphereFrame 0) (sphereVolume 0)
      (boundaryFormFin (alphaPath (polynomialMap G) (coordinateMap 1) m t) x) x := by
  have hd (r : ℝ) : HasDerivAt
      (fun q => orientedDensity (sphereFrame 0) (sphereVolume 0)
        (boundaryFormFin (alphaPath (polynomialMap G) (coordinateMap 1) m q) x) x) 0 r := by
    simpa only [boundaryResidualFin_zero_dim, orientedDensity_zero] using h.sphere_density_derivative hx r
  exact is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) s t

/-- Actual homogeneous flux constancy in dimension one, proved without
integration by parts because the residual degree is zero. The higher-
dimensional residual is not eliminated by this theorem. -/
theorem MassHypotheses.circle_flux_const {N m : ℕ}
    {U : Set (ComplexEuclidean 1)} {f : Fin N → ComplexEuclidean 1 → ℂ}
    {G : Fin N → MvPolynomial (Fin 1) ℂ} (h : MassHypotheses 1 N m U f G)
    (s t : ℝ) : homogeneousPathFlux 0 N m G s = homogeneousPathFlux 0 N m G t := by
  unfold homogeneousPathFlux sphereFlux
  apply integral_congr_ae
  filter_upwards [] with x
  apply congrArg Complex.re
  exact h.circle_density_const (by simpa only [mem_sphere_iff_norm, sub_zero] using x.property) s t

/-- Full homogeneous sphere normalization for complex dimension one. -/
theorem MassHypotheses.homogeneousCircle_flux {N m : ℕ}
    {U : Set (ComplexEuclidean 1)} {f : Fin N → ComplexEuclidean 1 → ℂ}
    {G : Fin N → MvPolynomial (Fin 1) ℂ} (h : MassHypotheses 1 N m U f G) :
    homogeneousSphereFlux 0 N G = Real.pi * (m : ℝ) := by
  rw [← homogeneousPathFlux_one 0 N m G, h.circle_flux_const 1 0, homogeneousPathFlux_zero]
  simp

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.HomogeneousTransgressionFTC -/
section
namespace OAI

open Complex Set Metric
open scoped Topology

noncomputable section
namespace Mahler

theorem MassHypotheses.homogeneousResidualFlux_eq_zero_of_transgression {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+2))} {f : Fin N → ComplexEuclidean (k+2) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+2)) ℂ} (h : MassHypotheses (k+2) N m U f G)
    (t : ℝ)
    (ht : ∀ x : ComplexEuclidean (k+2), ‖x‖ = 1 →
      ∀ v : Fin (2*(k+1)+1) → ComplexEuclidean (k+2),
      (∀ i, inner ℝ x (v i) = 0) →
      boundaryResidualFin (alphaPath (polynomialMap G) (coordinateMap (k+2)) m t)
        (betaLinear (polynomialMap G) (coordinateMap (k+2)) m) x v =
        -((k+1 : ℕ) : ℂ) * extDeriv (sourceHomogeneousPrimitive (m := m) G t) x v) :
    sphereFlux (k+1) (boundaryResidualFin
      (alphaPath (polynomialMap G) (coordinateMap (k+2)) m t)
      (betaLinear (polynomialMap G) (coordinateMap (k+2)) m)) = 0 := by
  apply sphereFlux_eq_zero_of_tangent_exact_C2 _
    (sourceHomogeneousPrimitive (m := m) G t) (-((k+1 : ℕ) : ℝ))
    (h.sourceHomogeneousPrimitive_C2 t)
  simpa only [Complex.ofReal_neg, Complex.ofReal_natCast] using ht

/-- The fundamental theorem of calculus with an explicit local transgression formula.
The local algebraic identity is retained as a conditional premise. -/
theorem MassHypotheses.homogeneousPathFlux_constant_of_transgression {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+2))} {f : Fin N → ComplexEuclidean (k+2) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+2)) ℂ} (h : MassHypotheses (k+2) N m U f G)
    (ht : ∀ (t : ℝ) (x : ComplexEuclidean (k+2)), ‖x‖ = 1 →
      ∀ v : Fin (2*(k+1)+1) → ComplexEuclidean (k+2),
      (∀ i, inner ℝ x (v i) = 0) →
      boundaryResidualFin (alphaPath (polynomialMap G) (coordinateMap (k+2)) m t)
        (betaLinear (polynomialMap G) (coordinateMap (k+2)) m) x v =
        -((k+1 : ℕ) : ℂ) * extDeriv (sourceHomogeneousPrimitive (m := m) G t) x v)
    (a b : ℝ) : homogeneousPathFlux (k+1) N m G b = homogeneousPathFlux (k+1) N m G a := by
  have he := h.homogeneousPathFlux_sub_eq_integral (k := k+1) a b
  have hz (t : ℝ) := h.homogeneousResidualFlux_eq_zero_of_transgression t (ht t)
  simp_rw [hz] at he
  exact sub_eq_zero.mp (by simpa using he)

/-- Both flux endpoints follow from the explicit local formula.
This theorem retains the local transgression identity as a hypothesis. -/
theorem MassHypotheses.homogeneousFlux_endpoints_of_transgression {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+2))} {f : Fin N → ComplexEuclidean (k+2) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+2)) ℂ} (h : MassHypotheses (k+2) N m U f G)
    (ht : ∀ (t : ℝ) (x : ComplexEuclidean (k+2)), ‖x‖ = 1 →
      ∀ v : Fin (2*(k+1)+1) → ComplexEuclidean (k+2),
      (∀ i, inner ℝ x (v i) = 0) →
      boundaryResidualFin (alphaPath (polynomialMap G) (coordinateMap (k+2)) m t)
        (betaLinear (polynomialMap G) (coordinateMap (k+2)) m) x v =
        -((k+1 : ℕ) : ℂ) * extDeriv (sourceHomogeneousPrimitive (m := m) G t) x v) :
    homogeneousSphereFlux (k+1) N G = (Real.pi * (m : ℝ))^(k+2) ∧
    Filter.Tendsto (fun r => (radiusSphereFlux (k+1) (logTau f) r).re)
      (nhdsWithin 0 (Ioi 0)) (nhds ((Real.pi * (m : ℝ))^(k+2))) := by
  have hv : homogeneousSphereFlux (k+1) N G = (Real.pi * (m : ℝ))^(k+2) := by
    simpa only [homogeneousPathFlux_one, homogeneousPathFlux_zero] using
      h.homogeneousPathFlux_constant_of_transgression ht 0 1
  exact ⟨hv, by simpa only [hv] using h.small_sphere_real_flux_limit (k := k+1)⟩

theorem MassHypotheses.small_sphere_real_flux_limit_one {N m : ℕ}
    {U : Set (ComplexEuclidean 1)} {f : Fin N → ComplexEuclidean 1 → ℂ}
    {G : Fin N → MvPolynomial (Fin 1) ℂ} (h : MassHypotheses 1 N m U f G) :
    Filter.Tendsto (fun r => (radiusSphereFlux 0 (logTau f) r).re)
      (nhdsWithin 0 (Ioi 0)) (nhds (Real.pi * (m : ℝ))) := by
  simpa only [h.homogeneousCircle_flux] using h.small_sphere_real_flux_limit (k := 0)

end Mahler

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.HomogeneousEndpoint -/
section
namespace OAI

noncomputable section
open Set Filter Metric
open scoped Topology

namespace Mahler

/-- The two independent continuous primitive constructions use the same
ordered slots: alpha, beta, followed by the interleaved d-alpha factors. -/
lemma sourcePrimitiveSlots_eq_primitiveFinEquiv (k : ℕ) :
    sourcePrimitiveSlots k = primitiveFinEquiv k := by
  ext i
  rcases i with i | (i | i)
  · fin_cases i; rfl
  · fin_cases i; rfl
  · rfl

/-- Equality of the actual continuous fields identifies their exterior
 derivatives; no additional integration or regularity premise is introduced. -/
lemma sourceHomogeneousPrimitive_eq_homogeneousPrimitive {k N m : ℕ}
    (G : Fin N → MvPolynomial (Fin (k+2)) ℂ) (t : ℝ) :
    sourceHomogeneousPrimitive (m := m) G t = homogeneousPrimitive (m := m) G t := by
  funext x
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [sourceHomogeneousPrimitive_eq, homogeneousPrimitive_is_wedge]
  unfold sourcePrimitiveFin
  rw [sourcePrimitiveSlots_eq_primitiveFinEquiv]

/-- The homogeneous value and radius-sphere limit in all complex
dimensions at least two, from the mass hypotheses alone. -/
theorem MassHypotheses.homogeneous_flux_endpoints {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+2))} {f : Fin N → ComplexEuclidean (k+2) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+2)) ℂ} (h : MassHypotheses (k+2) N m U f G) :
    homogeneousSphereFlux (k+1) N G = (Real.pi*(m:ℝ))^(k+2) ∧
    Tendsto (fun r => (radiusSphereFlux (k+1) (logTau f) r).re)
      (𝓝[>] (0:ℝ)) (𝓝 ((Real.pi*(m:ℝ))^(k+2))) := by
  apply h.homogeneousFlux_endpoints_of_transgression
  intro t x hx v hv
  have hn : x ≠ 0 := by intro he; simp [he] at hx
  have ht := h.sphere_residual_transgression hn t v hv
  rwa [← sourceHomogeneousPrimitive_eq_homogeneousPrimitive G t] at ht

/-- The numerical homogeneous flux in every positive complex dimension.
Dimension one is handled by the already proved circle calculation. -/
theorem MassHypotheses.homogeneousSphereFlux_value {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+1))} {f : Fin N → ComplexEuclidean (k+1) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+1)) ℂ} (h : MassHypotheses (k+1) N m U f G) :
    homogeneousSphereFlux k N G = (Real.pi*(m:ℝ))^(k+1) := by
  cases k with
  | zero => simpa only [Nat.zero_add, pow_one] using h.homogeneousCircle_flux
  | succ k => exact h.homogeneous_flux_endpoints.1

end Mahler

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ExteriorAlternatization -/
section
namespace OAI

open Equiv Fin
namespace Mahler
noncomputable section

/-- Insert the distinguished derivative slot at p, preserving the order of
all remaining slots before applying their permutation. -/
def orderedInsertPermutation {n : ℕ} (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n+1)) :=
  (Equiv.Perm.decomposeFin.symm (0, σ)).trans p.cycleRange.symm

@[simp] lemma orderedInsertPermutation_zero {n : ℕ} (p : Fin (n+1))
    (σ : Equiv.Perm (Fin n)) : orderedInsertPermutation p σ 0 = p := by
  simp [orderedInsertPermutation]

@[simp] lemma orderedInsertPermutation_succ {n : ℕ} (p : Fin (n+1))
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    orderedInsertPermutation p σ i.succ = p.succAbove (σ i) := by
  simp [orderedInsertPermutation, Equiv.Perm.decomposeFin_symm_apply_succ,
    Fin.cycleRange_symm_succ]

lemma orderedInsertPermutation_sign {n : ℕ} (p : Fin (n+1))
    (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (orderedInsertPermutation p σ) = (-1)^p.val * Equiv.Perm.sign σ := by
  simp [orderedInsertPermutation, Equiv.Perm.sign_trans, Equiv.Perm.decomposeFin.symm_sign,
    Fin.sign_cycleRange]

/-- An order-preserving decomposition of every permutation into its first
image and a permutation of the remaining slots. -/
def orderedPermutationEquiv (n : ℕ) :
    (Fin (n+1) × Equiv.Perm (Fin n)) ≃ Equiv.Perm (Fin (n+1)) where
  toFun q := orderedInsertPermutation q.1 q.2
  invFun σ := (σ 0, (Equiv.Perm.decomposeFin (σ.trans (σ 0).cycleRange)).2)
  left_inv := by
    rintro ⟨p,σ⟩
    simp only [orderedInsertPermutation_zero]
    have he : (orderedInsertPermutation p σ).trans p.cycleRange =
        Equiv.Perm.decomposeFin.symm (0,σ) := by
      ext i
      simp [orderedInsertPermutation]
    rw [he]
    simp
  right_inv := by
    intro σ
    have hz : (Equiv.Perm.decomposeFin (σ.trans (σ 0).cycleRange)).1 = 0 := by
      simp [Equiv.Perm.decomposeFin]
    have he : Equiv.Perm.decomposeFin (σ.trans (σ 0).cycleRange) =
        (0, (Equiv.Perm.decomposeFin (σ.trans (σ 0).cycleRange)).2) :=
      Prod.ext hz rfl
    have hi := congrArg Equiv.Perm.decomposeFin.symm he
    simp only [Equiv.symm_apply_apply] at hi
    dsimp only
    unfold orderedInsertPermutation
    rw [← hi]
    ext i
    simp

@[simp] lemma orderedPermutationEquiv_apply (n : ℕ)
    (p : Fin (n+1) × Equiv.Perm (Fin n)) :
    orderedPermutationEquiv n p = orderedInsertPermutation p.1 p.2 := rfl

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def rawUncurry {n : ℕ} (D : E →ₗ[ℝ] E [⋀^Fin n]→ₗ[ℝ] ℂ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin (n+1) => E) ℂ :=
  LinearMap.uncurryLeft
    { toFun := fun v => (D v).toMultilinearMap
      map_add' := fun _ _ => by ext w; simp
      map_smul' := fun _ _ => by ext w; simp }

@[simp] lemma rawUncurry_apply {n : ℕ} (D : E →ₗ[ℝ] E [⋀^Fin n]→ₗ[ℝ] ℂ)
    (v : Fin (n+1) → E) : rawUncurry D v = D (v 0) (fun i => v i.succ) := rfl

/-- Full alternatization of a distinguished derivative slot contains each
term of the usual exterior derivative exactly n! times. -/
theorem alternatization_rawUncurry {n : ℕ} (D : E →ₗ[ℝ] E [⋀^Fin n]→ₗ[ℝ] ℂ) :
    (rawUncurry D).alternatization = n.factorial • AlternatingMap.alternatizeUncurryFin D := by
  ext v
  rw [MultilinearMap.alternatization_apply]
  simp only [MultilinearMap.domDomCongr_apply, rawUncurry_apply]
  rw [← Equiv.sum_comp (orderedPermutationEquiv n), Fintype.sum_prod_type]
  simp only [orderedPermutationEquiv_apply, orderedInsertPermutation_zero,
    orderedInsertPermutation_succ, orderedInsertPermutation_sign]
  have hp (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
      ((-1 : ℤˣ)^p.val * Equiv.Perm.sign σ) •
        D (v p) (fun i => v (p.succAbove (σ i))) =
      (-1 : ℤ)^p.val • D (v p) (p.removeNth v) := by
    have he := (D (v p)).map_perm (p.removeNth v) σ
    change D (v p) (fun i => v (p.succAbove (σ i))) =
      Equiv.Perm.sign σ • D (v p) (p.removeNth v) at he
    rw [he, smul_smul, mul_assoc, Int.units_mul_self, mul_one]
    simp [Units.smul_def]
  simp_rw [hp]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    AlternatingMap.smul_apply, AlternatingMap.alternatizeUncurryFin_apply, Finset.smul_sum]

/-- General expansion: alternating all slots of an uncurried multilinear
map is the signed sum of the alternatizations in its trailing slots. -/
theorem alternatization_uncurryLeft_apply {n : ℕ}
    (D : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => E) ℂ) (v : Fin (n+1) → E) :
    D.uncurryLeft.alternatization v =
      ∑ p : Fin (n+1), (-1 : ℤ)^p.val • (D (v p)).alternatization (p.removeNth v) := by
  rw [MultilinearMap.alternatization_apply]
  simp only [MultilinearMap.domDomCongr_apply, LinearMap.uncurryLeft_apply]
  rw [← Equiv.sum_comp (orderedPermutationEquiv n), Fintype.sum_prod_type]
  simp only [orderedPermutationEquiv_apply, orderedInsertPermutation_zero,
    orderedInsertPermutation_sign, MultilinearMap.alternatization_apply, Finset.smul_sum,
    MultilinearMap.domDomCongr_apply]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro σ _
  change ((-1 : ℤˣ)^p.val * Equiv.Perm.sign σ) •
    D (v p) (fun i => v (orderedInsertPermutation p σ i.succ)) =
      (-1 : ℤ)^p.val • Equiv.Perm.sign σ • D (v p) (fun i => v (p.succAbove (σ i)))
  simp [Units.smul_def, mul_assoc]

end
end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.RawExteriorPower -/
section
namespace OAI

open scoped TensorProduct

namespace Mahler
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Tensor product of scalar multilinear forms before alternatization. -/
def rawProduct (a : MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ)
    (b : MultilinearMap (RingHom.id ℝ) (fun _ : κ => E) ℂ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : ι ⊕ κ => E) ℂ :=
  (LinearMap.mul' ℝ ℂ).compMultilinearMap (a.domCoprod b)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
@[simp] lemma rawProduct_apply [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (a : MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ)
    (b : MultilinearMap (RingHom.id ℝ) (fun _ : κ => E) ℂ) (v : ι ⊕ κ → E) :
    rawProduct a b v = a (fun i => v (Sum.inl i)) * b (fun i => v (Sum.inr i)) := rfl

/-- The actual shuffle normalization is exactly full alternatization of a
raw tensor product; no factorial is silently inserted. -/
theorem rawProduct_alternatization (a : MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ)
    (b : MultilinearMap (RingHom.id ℝ) (fun _ : κ => E) ℂ) :
    (rawProduct a b).alternatization = wedge a.alternatization b.alternatization := by
  unfold rawProduct wedge
  rw [← MultilinearMap.domCoprod_alternization,
    ← LinearMap.compMultilinearMap_alternatization]

/-- The raw ordered product of k bilinear factors. -/
def rawPower (B : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 => E) ℂ) :
    (k : ℕ) → MultilinearMap (RingHom.id ℝ) (fun _ : WedgePowerSlots k => E) ℂ
  | 0 => MultilinearMap.constOfIsEmpty (RingHom.id ℝ) (fun _ : Fin 0 => E) (1 : ℂ)
  | k+1 => rawProduct B (rawPower B k)

theorem rawPower_alternatization (B : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 => E) ℂ) (k : ℕ) :
    (rawPower B k).alternatization = wedgePower B.alternatization k := by
  induction k with
  | zero =>
    change ((AlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℂ)).toMultilinearMap).alternatization =
      AlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℂ)
    rw [AlternatingMap.coe_alternatization]
    exact one_nsmul _
  | succ k ih =>
    rw [show wedgePowerSlotsDecidableEq (k+1) =
      (inferInstance : DecidableEq (Fin 2 ⊕ WedgePowerSlots k)) from Subsingleton.elim _ _]
    change (rawProduct B (rawPower B k)).alternatization = _
    rw [rawProduct_alternatization, ih]
    rfl

def rawCovector (a : E →ₗ[ℝ] ℂ) : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 1 => E) ℂ :=
  MultilinearMap.ofSubsingleton (RingHom.id ℝ) E ℂ (0 : Fin 1) a

@[simp] lemma rawCovector_apply (a : E →ₗ[ℝ] ℂ) (v : Fin 1 → E) : rawCovector a v = a (v 0) := rfl

lemma rawCovector_alternatization (a : E →ₗ[ℝ] ℂ) :
    (rawCovector a).alternatization = AlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1) a := by
  ext v
  simp [MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply]

def rawBoundary (a : E →ₗ[ℝ] ℂ) (B : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 => E) ℂ) (k : ℕ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 1 ⊕ WedgePowerSlots k => E) ℂ :=
  rawProduct (rawCovector a) (rawPower B k)

theorem rawBoundary_alternatization (a : E →ₗ[ℝ] ℂ)
    (B : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 => E) ℂ) (k : ℕ) :
    (rawBoundary a B k).alternatization =
      wedge (AlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1) a)
        (wedgePower B.alternatization k) := by
  rw [rawBoundary, rawProduct_alternatization, rawCovector_alternatization, rawPower_alternatization]

end
end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.RawAlternatingCalculus -/
section
namespace OAI

open Equiv
namespace Mahler
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Full alternatization commutes with any explicit slot identification. -/
theorem raw_alternatization_reindex
    (a : MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ) (e : ι ≃ κ) :
    (a.domDomCongr e).alternatization = a.alternatization.domDomCongr e := by
  ext v
  rw [MultilinearMap.alternatization_apply]
  rw [← Equiv.sum_comp e.permCongr]
  simp only [AlternatingMap.domDomCongr_apply, MultilinearMap.alternatization_apply]
  apply Finset.sum_congr rfl
  intro σ _
  simp [Equiv.Perm.sign_permCongr, MultilinearMap.domDomCongr_apply,
    Equiv.permCongr_apply, Function.comp_def]

/-- A symmetric pair of raw slots contributes zero to an exterior form. -/
theorem raw_alternatization_zero_of_swap
    (a : MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ) {i j : ι} (hij : i ≠ j)
    (h : a.domDomCongr (Equiv.swap i j) = a) : a.alternatization = 0 := by
  have he := raw_alternatization_reindex a (Equiv.swap i j)
  rw [h, AlternatingMap.domDomCongr_perm, Equiv.Perm.sign_swap hij] at he
  ext v
  have hv := congrArg (fun b => b v) he
  simp only [Units.smul_def, Units.val_neg, Units.val_one,
    neg_smul, one_smul, AlternatingMap.neg_apply] at hv
  change a.alternatization v = 0
  linear_combination (1/2 : ℂ) * hv

end
end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.RawClosedProduct -/
section
namespace OAI

namespace Mahler
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

@[simp] lemma raw_wedge_zero_left (b : E [⋀^κ]→ₗ[ℝ] ℂ) :
    wedge (0 : E [⋀^ι]→ₗ[ℝ] ℂ) b = 0 := by
  simpa only [zero_smul] using wedge_smul_left (0 : ℂ) (0 : E [⋀^ι]→ₗ[ℝ] ℂ) b

@[simp] lemma raw_wedge_zero_right (a : E [⋀^ι]→ₗ[ℝ] ℂ) :
    wedge a (0 : E [⋀^κ]→ₗ[ℝ] ℂ) = 0 := by
  simpa only [zero_smul] using wedge_smul_right (0 : ℂ) a (0 : E [⋀^κ]→ₗ[ℝ] ℂ)

/-- Adjoin the actual directional derivative as the first raw slot. -/
def rawPrefix (D : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 1 ⊕ ι => E) ℂ :=
  (MultilinearMap.ofSubsingleton (RingHom.id ℝ) E _ (0 : Fin 1) D).uncurrySum

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma rawPrefix_apply [Fintype ι] [DecidableEq ι] (D : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ)
    (v : Fin 1 ⊕ ι → E) :
    rawPrefix D v = D (v (Sum.inl 0)) (fun i => v (Sum.inr i)) := rfl

def rawProductVariation (a : MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ)
    (Da : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ)
    (b : MultilinearMap (RingHom.id ℝ) (fun _ : κ => E) ℂ)
    (Db : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : κ => E) ℂ) :
    E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : ι ⊕ κ => E) ℂ where
  toFun v := rawProduct (Da v) b + rawProduct a (Db v)
  map_add' v w := by ext z; simp [rawProduct_apply]; ring
  map_smul' r v := by ext z; simp [rawProduct_apply]; ring

/-- Move a distinguished derivative slot past the left factor without
changing the order within either factor. -/
def rawMoveDerivative (ι κ : Type*) : ι ⊕ (Fin 1 ⊕ κ) ≃ Fin 1 ⊕ (ι ⊕ κ) :=
  (Equiv.sumAssoc ι (Fin 1) κ).symm |>.trans
    ((Equiv.sumCongr (Equiv.sumComm ι (Fin 1)) (Equiv.refl κ)).trans
      (Equiv.sumAssoc (Fin 1) ι κ))

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- Every product-rule term, with its explicit slot placement. -/
theorem rawPrefix_productVariation [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (a : MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ)
    (Da : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ)
    (b : MultilinearMap (RingHom.id ℝ) (fun _ : κ => E) ℂ)
    (Db : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : κ => E) ℂ) :
    rawPrefix (rawProductVariation a Da b Db) =
      (rawProduct (rawPrefix Da) b).domDomCongr (Equiv.sumAssoc (Fin 1) ι κ) +
      (rawProduct a (rawPrefix Db)).domDomCongr (rawMoveDerivative ι κ) := by
  ext v
  rfl

/-- If both factors are closed after alternation, their full product-rule
variation is closed. This retains both placement terms before cancelling. -/
theorem rawPrefix_productVariation_closed
    (a : MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ)
    (Da : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ)
    (b : MultilinearMap (RingHom.id ℝ) (fun _ : κ => E) ℂ)
    (Db : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : κ => E) ℂ)
    (ha : (rawPrefix Da).alternatization = 0)
    (hb : (rawPrefix Db).alternatization = 0) :
    (rawPrefix (rawProductVariation a Da b Db)).alternatization = 0 := by
  rw [rawPrefix_productVariation, map_add, raw_alternatization_reindex,
    raw_alternatization_reindex, rawProduct_alternatization, rawProduct_alternatization,
    ha, hb]
  simp

/-- If only the right factor is closed, the entire derivative is exactly
the left-factor term, with its reassociation shown. -/
theorem rawPrefix_productVariation_right_closed
    (a : MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ)
    (Da : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ)
    (b : MultilinearMap (RingHom.id ℝ) (fun _ : κ => E) ℂ)
    (Db : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : κ => E) ℂ)
    (hb : (rawPrefix Db).alternatization = 0) :
    (rawPrefix (rawProductVariation a Da b Db)).alternatization =
      (wedge (rawPrefix Da).alternatization b.alternatization).domDomCongr
        (Equiv.sumAssoc (Fin 1) ι κ) := by
  rw [rawPrefix_productVariation, map_add, raw_alternatization_reindex,
    raw_alternatization_reindex, rawProduct_alternatization, rawProduct_alternatization, hb]
  simp

end
end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.RawClosedPower -/
section
namespace OAI

namespace Mahler
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def rawPowerVariation (B : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 => E) ℂ)
    (DB : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 => E) ℂ) :
    (k : ℕ) → E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : WedgePowerSlots k => E) ℂ
  | 0 => 0
  | k+1 => rawProductVariation B DB (rawPower B k) (rawPowerVariation B DB k)

/-- All derivative placements in the k-fold product vanish after
alternation when the actual two-form derivative is closed. -/
theorem rawPowerVariation_closed (B : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 => E) ℂ)
    (DB : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 => E) ℂ)
    (hB : (rawPrefix DB).alternatization = 0) (k : ℕ) :
    (rawPrefix (rawPowerVariation B DB k)).alternatization = 0 := by
  induction k with
  | zero =>
    have hz : rawPrefix (rawPowerVariation B DB 0) = 0 := by ext v; rfl
    rw [hz, map_zero]
  | succ k ih =>
    rw [show wedgePowerSlotsDecidableEq (k+1) =
      (inferInstance : DecidableEq (Fin 2 ⊕ WedgePowerSlots k)) from Subsingleton.elim _ _]
    exact rawPrefix_productVariation_closed B DB (rawPower B k)
      (rawPowerVariation B DB k) hB ih

/-- The uncurried derivative of a covector field, before alternation. -/
def rawCovectorVariation (Da : E →ₗ[ℝ] E →ₗ[ℝ] ℂ) :
    E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : Fin 1 => E) ℂ where
  toFun v := rawCovector (Da v)
  map_add' v w := by ext z; simp
  map_smul' r v := by ext z; simp

/-- Full raw product-rule identity underlying d(alpha wedge B^k), with
all right-factor contributions proved zero and the surviving order explicit. -/
theorem rawBoundaryVariation_closed (a : E →ₗ[ℝ] ℂ)
    (Da : E →ₗ[ℝ] E →ₗ[ℝ] ℂ)
    (B : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 => E) ℂ)
    (DB : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 => E) ℂ)
    (hB : (rawPrefix DB).alternatization = 0) (k : ℕ) :
    (rawPrefix (rawProductVariation (rawCovector a) (rawCovectorVariation Da)
      (rawPower B k) (rawPowerVariation B DB k))).alternatization =
      (wedge (rawPrefix (rawCovectorVariation Da)).alternatization
        (wedgePower B.alternatization k)).domDomCongr
          (Equiv.sumAssoc (Fin 1) (Fin 1) (WedgePowerSlots k)) := by
  rw [rawPrefix_productVariation_right_closed _ _ _ _ (rawPowerVariation_closed B DB hB k),
    rawPower_alternatization]

end
end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ContinuousWedge -/
section
namespace OAI

open ContinuousAlternatingMap
open scoped TensorProduct

namespace Mahler
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The shuffle product bundled with its actual joint-vector continuity. -/
def continuousWedge (a : E [⋀^ι]→L[ℝ] ℂ) (b : E [⋀^κ]→L[ℝ] ℂ) :
    E [⋀^ι ⊕ κ]→L[ℝ] ℂ :=
  { wedge a.toAlternatingMap b.toAlternatingMap with
    cont := by
      change Continuous (fun v => wedge a.toAlternatingMap b.toAlternatingMap v)
      have ht (σ : Equiv.Perm.ModSumCongr ι κ) : Continuous
          (fun v : ι ⊕ κ → E => (LinearMap.mul' ℝ ℂ)
            (AlternatingMap.domCoprod.summand a.toAlternatingMap b.toAlternatingMap σ v)) := by
        induction σ using Quotient.inductionOn' with
        | h σ =>
          simp only [wedge_summand_eval]
          exact continuous_const.mul
            ((a.cont.comp (continuous_pi (fun i => continuous_apply _))).mul
              (b.cont.comp (continuous_pi (fun i => continuous_apply _))))
      simpa only [wedge, LinearMap.compAlternatingMap_apply, AlternatingMap.domCoprod_apply,
        _root_.sum_apply, _root_.map_sum] using
          continuous_finsetSum Finset.univ (fun σ _ => ht σ) }

@[simp] lemma continuousWedge_apply (a : E [⋀^ι]→L[ℝ] ℂ)
    (b : E [⋀^κ]→L[ℝ] ℂ) (v : ι ⊕ κ → E) :
    continuousWedge a b v = wedge a.toAlternatingMap b.toAlternatingMap v := rfl

instance finiteDimensional_continuousAlternatingMap [FiniteDimensional ℝ E] :
    FiniteDimensional ℝ (E [⋀^ι]→L[ℝ] ℂ) := by
  let L : (E [⋀^ι]→L[ℝ] ℂ) →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ :=
    { toFun := fun a => a.toAlternatingMap.toMultilinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective L (fun a b h => by
    ext v
    exact congrArg (fun c : MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ => c v) h)

lemma continuousWedge_add_left (a a' : E [⋀^ι]→L[ℝ] ℂ) (b : E [⋀^κ]→L[ℝ] ℂ) :
    continuousWedge (a+a') b = continuousWedge a b + continuousWedge a' b := by
  ext v
  change wedge (a.toAlternatingMap + a'.toAlternatingMap) b.toAlternatingMap v =
    wedge a.toAlternatingMap b.toAlternatingMap v + wedge a'.toAlternatingMap b.toAlternatingMap v
  simp only [wedge, ← AlternatingMap.domCoprod'_apply,
    ← LinearMap.compAlternatingMapₗ_apply ℝ, TensorProduct.add_tmul, map_add]
  rfl

lemma continuousWedge_add_right (a : E [⋀^ι]→L[ℝ] ℂ) (b b' : E [⋀^κ]→L[ℝ] ℂ) :
    continuousWedge a (b+b') = continuousWedge a b + continuousWedge a b' := by
  ext v
  change wedge a.toAlternatingMap (b.toAlternatingMap + b'.toAlternatingMap) v =
    wedge a.toAlternatingMap b.toAlternatingMap v + wedge a.toAlternatingMap b'.toAlternatingMap v
  simp only [wedge, ← AlternatingMap.domCoprod'_apply,
    ← LinearMap.compAlternatingMapₗ_apply ℝ, TensorProduct.tmul_add, map_add]
  rfl

lemma continuousWedge_smul_left (r : ℝ) (a : E [⋀^ι]→L[ℝ] ℂ) (b : E [⋀^κ]→L[ℝ] ℂ) :
    continuousWedge (r • a) b = r • continuousWedge a b := by
  have he : (r • a).toAlternatingMap = (r : ℂ) • a.toAlternatingMap := by
    ext v; simp [Complex.real_smul]
  ext v
  simp only [continuousWedge_apply, he, wedge_smul_left, AlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply, Complex.real_smul, smul_eq_mul]

lemma continuousWedge_smul_right (r : ℝ) (a : E [⋀^ι]→L[ℝ] ℂ) (b : E [⋀^κ]→L[ℝ] ℂ) :
    continuousWedge a (r • b) = r • continuousWedge a b := by
  have he : (r • b).toAlternatingMap = (r : ℂ) • b.toAlternatingMap := by
    ext v; simp [Complex.real_smul]
  ext v
  simp only [continuousWedge_apply, he, wedge_smul_right, AlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply, Complex.real_smul, smul_eq_mul]

/-- Exterior multiplication is an actual continuous bilinear map. -/
def continuousWedgeCLM [FiniteDimensional ℝ E] :
    (E [⋀^ι]→L[ℝ] ℂ) →L[ℝ] (E [⋀^κ]→L[ℝ] ℂ) →L[ℝ] E [⋀^ι ⊕ κ]→L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => LinearMap.toContinuousLinearMap
        { toFun := continuousWedge a
          map_add' := continuousWedge_add_right a
          map_smul' := fun r b => continuousWedge_smul_right r a b }
      map_add' := fun a a' => by ext b v; exact congrArg (fun c => c v) (continuousWedge_add_left a a' b)
      map_smul' := fun r a => by ext b v; exact congrArg (fun c => c v) (continuousWedge_smul_left r a b) }

lemma contDiffAt_continuousWedge [FiniteDimensional ℝ E]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {r : WithTop ℕ∞}
    {a : X → E [⋀^ι]→L[ℝ] ℂ} {b : X → E [⋀^κ]→L[ℝ] ℂ} {x : X}
    (ha : ContDiffAt ℝ r a x) (hb : ContDiffAt ℝ r b x) :
    ContDiffAt ℝ r (fun y => continuousWedge (a y) (b y)) x := by
  let W := continuousWedgeCLM (E := E) (ι := ι) (κ := κ)
  have hw := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := r)
    (E := E [⋀^ι]→L[ℝ] ℂ)
    (F := (E [⋀^κ]→L[ℝ] ℂ) →L[ℝ] E [⋀^ι ⊕ κ]→L[ℝ] ℂ) W
  have hw' := hw.contDiffAt.comp x ha
  exact hw'.clm_apply hb

end
end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.MatrixExteriorPower -/
section
namespace OAI

open Complex
open scoped BigOperators

namespace Mahler

def pairSplitEquiv (n : ℕ) : WedgePowerSlots n ≃ Fin n ⊕ Fin n :=
  (pairSlotEquiv n).trans
    { toFun := fun p => if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
      invFun := Sum.elim (fun i => (i,0)) (fun i => (i,1))
      left_inv := by rintro ⟨i,j⟩; fin_cases j <;> simp
      right_inv := by intro s; cases s <;> simp }

/-- The complex-coordinate coefficient matrix, in split real/imaginary order. -/
noncomputable def hessianCovectorMatrix {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 1 (I • 1) H ((-I) • H)

lemma hessianCovectorMatrix_det {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    (hessianCovectorMatrix H).det = (-2 * I) ^ n * H.det := by
  rw [hessianCovectorMatrix, Matrix.det_fromBlocks_one₁₁]
  have hm : (-I) • H - H * (I • (1 : Matrix (Fin n) (Fin n) ℂ)) = (-2 * I) • H := by
    simp only [Matrix.mul_smul, Matrix.mul_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hm, Matrix.det_smul, Fintype.card_fin]

noncomputable def splitCoordinates (n : ℕ) : (Fin n ⊕ Fin n) → ComplexEuclidean n →ₗ[ℝ] ℂ :=
  Sum.elim realCoordinate imagCoordinate

lemma pairedCoordinates_split (n : ℕ) : pairedCovectors (coordinatePair (n := n)) =
    splitCoordinates n ∘ pairSplitEquiv n := by
  funext s
  obtain ⟨i,j,h⟩ : ∃ i j, pairSlotEquiv n s = (i,j) := ⟨_,_,rfl⟩
  fin_cases j <;> simp [pairedCovectors, coordinatePair, pairSplitEquiv, splitCoordinates, h]

/-- Coordinate two-form associated with a complex Hessian. This is the
standard (i/2) sum H_ij dz_i wedge dbar(z_j), represented by covectors. -/
noncomputable def hessianPair {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    Fin 2 → ComplexEuclidean n →ₗ[ℝ] ℂ :=
  ![realCoordinate i + I • imagCoordinate i,
    ∑ j, H i j • (realCoordinate j - I • imagCoordinate j)]

noncomputable def matrixTwoForm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    ComplexEuclidean n [⋀^Fin 2]→ₗ[ℝ] ℂ :=
  (I/2) • ∑ i, covectorVolume (hessianPair H i)

lemma hessianPair_split {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    pairedCovectors (hessianPair H) =
      (fun i => ∑ j, hessianCovectorMatrix H i j • splitCoordinates n j) ∘ pairSplitEquiv n := by
  funext s
  obtain ⟨i,j,h⟩ : ∃ i j, pairSlotEquiv n s = (i,j) := ⟨_,_,rfl⟩
  fin_cases j <;>
    simp [pairedCovectors, hessianPair, pairSplitEquiv, hessianCovectorMatrix,
      splitCoordinates, h, Fintype.sum_sum_type, Matrix.one_apply, sub_eq_add_neg,
      Finset.sum_add_distrib, smul_smul, mul_comm]

lemma hessianPair_volume {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    covectorVolume (pairedCovectors (hessianPair H)) =
      ((-2 * I)^n * H.det) • interleavedVolume n := by
  ext v
  rw [hessianPair_split, covectorVolume_reindex_apply, covectorVolume_linearCombination]
  change (hessianCovectorMatrix H).det *
    covectorVolume (splitCoordinates n) (v ∘ (pairSplitEquiv n).symm) = _
  rw [← covectorVolume_reindex_apply, ← pairedCoordinates_split, hessianCovectorMatrix_det]
  rfl

/-- The full n! det(H) normalization, with the i/2 convention and the
positively oriented interleaved real volume form. -/
theorem matrixTwoForm_top {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    wedgePower (matrixTwoForm H) n =
      ((n.factorial : ℂ) * H.det) • interleavedVolume n := by
  rw [matrixTwoForm, wedgePower_smul, wedgePower_sum_pairs_top, hessianPair_volume,
    smul_smul, smul_smul]
  have hc : (I/2) * (-2*I) = 1 := by linear_combination -I_mul_I
  congr 1
  calc
    (I/2)^n * (n.factorial : ℂ) * ((-2*I)^n * H.det) =
        (n.factorial : ℂ) * H.det * ((I/2)*(-2*I))^n := by rw [mul_pow (I/2) (-2*I)]; ac_rfl
    _ = (n.factorial : ℂ) * H.det := by rw [hc, one_pow, mul_one]

noncomputable def matrixPairing {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (w v : ComplexEuclidean n) : ℂ := ∑ i, ∑ j, v i * star (w j) * H i j

lemma hessianPair_zero {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (i : Fin n)
    (v : ComplexEuclidean n) : hessianPair H i 0 v = v i := by
  change ((v i).re : ℂ) + I * ((v i).im : ℂ) = v i
  apply Complex.ext <;> simp

lemma hessianPair_one {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (i : Fin n)
    (v : ComplexEuclidean n) : hessianPair H i 1 v = ∑ j, H i j * star (v j) := by
  change (∑ j, H i j • (realCoordinate j - I • imagCoordinate j)) v = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    realCoordinate_apply, imagCoordinate_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  apply Complex.ext <;> simp

lemma matrixTwoForm_apply {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (v w : ComplexEuclidean n) :
    matrixTwoForm H ![v,w] = (I/2) * (matrixPairing H w v - matrixPairing H v w) := by
  simp only [matrixTwoForm, AlternatingMap.smul_apply, smul_eq_mul, alternatingMap_sum_apply,
    covectorVolume_apply, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    hessianPair_zero, hessianPair_one, matrixPairing]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.OpenExteriorNormalization -/
section
namespace OAI

open Complex
open scoped BigOperators

namespace Mahler

noncomputable def coordinateDirection {n : ℕ} (i : Fin n) : ComplexEuclidean n :=
  EuclideanSpace.single i 1

lemma linearMap_coordinate_expansion {n : ℕ} (A : ComplexEuclidean n →L[ℂ] ℂ)
    (v : ComplexEuclidean n) : A v = ∑ i, v i * A (coordinateDirection i) := by
  have hv : v = ∑ i, v i • coordinateDirection i := by
    ext j
    simp [coordinateDirection, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  simp [map_smul, smul_eq_mul]

lemma pairing_coordinate_expansion {n : ℕ} {J : Type*} [Fintype J]
    (A : J → ComplexEuclidean n →L[ℂ] ℂ) (w v : ComplexEuclidean n) :
    pairing (fun j => A j w) (fun j => A j v) =
      matrixPairing (fun i j => pairing (fun a => A a (coordinateDirection j))
        (fun a => A a (coordinateDirection i))) w v := by
  have he (z : ComplexEuclidean n) : (fun j => A j z) =
      (fun j => ∑ i, z i * A j (coordinateDirection i)) :=
    funext (fun j => linearMap_coordinate_expansion (A j) z)
  rw [he w, he v, pairing_sum_left]
  simp_rw [pairing_mul_left, pairing_sum_right, pairing_mul_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold matrixPairing
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [show (starRingEnd ℂ) (w j) = star (w j) from rfl]
  ring

lemma logKernel_coordinate_expansion {n : ℕ} {J : Type*} [Fintype J]
    (a : J → ℂ) (A : J → ComplexEuclidean n →L[ℂ] ℂ) (w v : ComplexEuclidean n) :
    logKernel a (fun j => A j w) (fun j => A j v) =
      matrixPairing (fun i j => logKernel a (fun b => A b (coordinateDirection j))
        (fun b => A b (coordinateDirection i))) w v := by
  have he (z : ComplexEuclidean n) : (fun j => A j z) =
      (fun j => ∑ i, z i * A j (coordinateDirection i)) :=
    funext (fun j => linearMap_coordinate_expansion (A j) z)
  rw [he w, he v, logKernel_sum_left]
  simp_rw [logKernel_mul_left, logKernel_sum_right, logKernel_mul_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold matrixPairing
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [show (starRingEnd ℂ) (w j) = star (w j) from rfl]
  ring

variable {n : ℕ} {J : Type*} [Fintype J] {f : J → ComplexEuclidean n → ℂ}
  {U : Set (ComplexEuclidean n)} {x : ComplexEuclidean n}

lemma extDeriv_energy_matrix_of_open (hU : IsOpen U) (hx : x ∈ U)
    (hf : ∀ j, DifferentiableOn ℂ (f j) U) :
    (extDeriv (oneForm (dcLinear (energy f))) x).toAlternatingMap =
      matrixTwoForm (sourceHessian (energy f) x coordinateDirection) := by
  have hmat : sourceHessian (energy f) x coordinateDirection =
      (fun i j => pairing (fun a => fderiv ℂ (f a) x (coordinateDirection j))
        (fun a => fderiv ℂ (f a) x (coordinateDirection i))) := by
    ext i j
    exact mixed_energy_of_open hU hx hf
  ext v
  have hv : v = ![v 0,v 1] := by ext i; fin_cases i <;> rfl
  change extDeriv (oneForm (dcLinear (energy f))) x v = _
  rw [hv, extDeriv_dc_mixed (contDiffAt_energy_of_open hU hx hf), matrixTwoForm_apply, hmat,
    mixed_energy_of_open hU hx hf, mixed_energy_of_open hU hx hf]
  change (I/2) * (pairing (fun j => fderiv ℂ (f j) x (v 1)) (fun j => fderiv ℂ (f j) x (v 0)) -
    pairing (fun j => fderiv ℂ (f j) x (v 0)) (fun j => fderiv ℂ (f j) x (v 1))) = _
  rw [pairing_coordinate_expansion, pairing_coordinate_expansion]

lemma extDeriv_logTau_matrix_of_open (hU : IsOpen U) (hx : x ∈ U)
    (hf : ∀ j, DifferentiableOn ℂ (f j) U) (ht : 0 < tau f x) :
    (extDeriv (oneForm (dcLinear (logTau f))) x).toAlternatingMap =
      matrixTwoForm (sourceHessian (logTau f) x coordinateDirection) := by
  have hmat : sourceHessian (logTau f) x coordinateDirection =
      (fun i j => logKernel (fun a => f a x)
        (fun a => fderiv ℂ (f a) x (coordinateDirection j))
        (fun a => fderiv ℂ (f a) x (coordinateDirection i))) := by
    ext i j
    exact mixed_logTau_of_open hU hx hf ht
  ext v
  have hv : v = ![v 0,v 1] := by ext i; fin_cases i <;> rfl
  change extDeriv (oneForm (dcLinear (logTau f))) x v = _
  rw [hv, extDeriv_dc_logTau_of_open hU hx hf ht, matrixTwoForm_apply, hmat,
    logKernel_coordinate_expansion, logKernel_coordinate_expansion]

/-- The top exterior normalization, under
open-domain first-order holomorphicity, with no additional smoothness premise. -/
theorem extDeriv_energy_top_of_open (hU : IsOpen U) (hx : x ∈ U)
    (hf : ∀ j, DifferentiableOn ℂ (f j) U) :
    wedgePower (extDeriv (oneForm (dcLinear (energy f))) x).toAlternatingMap n =
      ((n.factorial : ℂ) * (sourceHessian (energy f) x coordinateDirection).det) • interleavedVolume n := by
  rw [extDeriv_energy_matrix_of_open hU hx hf, matrixTwoForm_top]

theorem extDeriv_logTau_top_of_open (hU : IsOpen U) (hx : x ∈ U)
    (hf : ∀ j, DifferentiableOn ℂ (f j) U) (ht : 0 < tau f x) :
    wedgePower (extDeriv (oneForm (dcLinear (logTau f))) x).toAlternatingMap n =
      ((n.factorial : ℂ) * (sourceHessian (logTau f) x coordinateDirection).det) • interleavedVolume n := by
  rw [extDeriv_logTau_matrix_of_open hU hx hf ht, matrixTwoForm_top]

/-- The density already used by the exact mass target is the real coefficient
of the actual top exterior form in the positive Euclidean coordinate frame. -/
theorem MassHypotheses.massDensity_eq_topForm {N m : ℕ}
    {f : Fin N → ComplexEuclidean n → ℂ} {G : Fin N → MvPolynomial (Fin n) ℂ}
    (h : MassHypotheses n N m U f G) (hx : x ∈ U) :
    massDensity f x =
      (wedgePower (extDeriv (oneForm (dcLinear (energy f))) x).toAlternatingMap n
        interleavedBasis).re := by
  rw [extDeriv_energy_top_of_open h.open_domain hx h.holomorphic]
  simp only [AlternatingMap.smul_apply, smul_eq_mul, interleavedVolume_basis, mul_one]
  simp only [massDensity, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  rfl

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.DCRegularity -/
section
namespace OAI

noncomputable section
open Set Filter
open scoped Topology
namespace MahlerStokes
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- The normalized d^c form of a C2 real potential is C1. -/
theorem contDiffAt_dcForm {τ : E → ℝ} {x : E} (hτ : ContDiffAt ℝ 2 τ x) :
    ContDiffAt ℝ 1 (dcForm τ) x := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ τ) x := hτ.fderiv_right (by norm_num)
  have hC : ContDiffAt ℝ 1 (fun y => (fderiv ℝ τ y).comp complexStructure) x :=
    hD.clm_comp contDiffAt_const
  have hS : ContDiffAt ℝ 1 (fun y => (-(1/4 : ℝ)) • (fderiv ℝ τ y).comp complexStructure) x :=
    (contDiffAt_const (c := -(1/4 : ℝ))).smul hC
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).contDiff.contDiffAt.comp x hS

 theorem contDiffAt_dcForm_log {τ : E → ℝ} {x : E}
    (hτ : ContDiffAt ℝ 2 τ x) (hp : 0 < τ x) :
    ContDiffAt ℝ 1 (dcForm (fun y => Real.log (τ y))) x :=
  contDiffAt_dcForm (hτ.log hp.ne')

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.LevelFace -/
section
namespace OAI

noncomputable section
open Set Filter
open scoped Topology
namespace MahlerStokes

def coordinateFace {n : ℕ} (k : Fin (n+1)) (R : ℝ) (y : Fin n → ℝ) : Fin (n+1) → ℝ :=
  k.insertNth R y

lemma contDiff_coordinateFace {n : ℕ} (k : Fin (n+1)) (R : ℝ) :
    ContDiff ℝ 2 (coordinateFace k R) := by
  apply contDiff_pi.mpr
  rw [k.forall_iff_succAbove]
  constructor
  · simpa [coordinateFace] using (contDiff_const (c := R) : ContDiff ℝ 2 (fun _ : Fin n → ℝ => R))
  · intro j
    simpa [coordinateFace] using (contDiff_apply ℝ (fun _ : Fin n => ℝ) j : ContDiff ℝ 2 (fun y : Fin n → ℝ => y j))

def faceLinear {n : ℕ} (k : Fin (n+1)) : (Fin n → ℝ) →L[ℝ] (Fin (n+1) → ℝ) :=
  ContinuousLinearMap.pi (k.insertNth (0 : (Fin n → ℝ) →L[ℝ] ℝ)
    (fun j : Fin n => ContinuousLinearMap.proj j))

lemma hasFDerivAt_coordinateFace {n : ℕ} (k : Fin (n+1)) (R : ℝ) (y : Fin n → ℝ) :
    HasFDerivAt (coordinateFace k R) (faceLinear k) y := by
  apply hasFDerivAt_pi.mpr
  rw [k.forall_iff_succAbove]
  constructor
  · simpa [coordinateFace, faceLinear] using (hasFDerivAt_const R y)
  · intro j
    simpa [coordinateFace, faceLinear] using (hasFDerivAt_apply j y)

lemma faceLinear_basis {n : ℕ} (k : Fin (n+1)) (j : Fin n) :
    faceLinear k (coordinateBasis n j) = k.removeNth (coordinateBasis (n+1)) j := by
  ext i
  revert i
  rw [k.forall_iff_succAbove]
  constructor
  · simp [faceLinear, coordinateBasis, Fin.removeNth]
  · intro i
    simp [faceLinear, coordinateBasis, Fin.removeNth, Pi.single_apply]

/-- The coefficient on a coordinate boundary face equals the actual
pullback coefficient of its lower-dimensional parametrization. -/
theorem pullback_coordinateFace_coefficient {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : Fin (n+1)) (R : ℝ) (ψ : (Fin (n+1) → ℝ) → E)
    (ω : E → E [⋀^Fin n]→L[ℝ] ℝ) (y : Fin n → ℝ)
    (hψ : DifferentiableAt ℝ ψ (coordinateFace k R y)) :
    pullbackForm (fun z => ψ (coordinateFace k R z)) ω y (coordinateBasis n) =
      pullbackForm ψ ω (coordinateFace k R y) (k.removeNth (coordinateBasis (n+1))) := by
  have hd := hψ.hasFDerivAt.comp y (hasFDerivAt_coordinateFace k R y)
  change HasFDerivAt (fun z => ψ (coordinateFace k R z)) _ y at hd
  unfold pullbackForm
  rw [hd.fderiv]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
    ContinuousLinearMap.comp_apply, faceLinear_basis]

namespace RegularBoundaryPatch
variable {n : ℕ} {U : Set (Fin (n+1) → ℝ)} {g : (Fin (n+1) → ℝ) → ℝ}

def faceParam (p : RegularBoundaryPatch (n+1) U g) (R : ℝ) (y : Fin n → ℝ) :=
  p.chart.symm (coordinateFace p.coordinate R y)

def faceDomain (p : RegularBoundaryPatch (n+1) U g) (R : ℝ) : Set (Fin n → ℝ) :=
  (coordinateFace p.coordinate R) ⁻¹' (p.chart.target ∩ p.chart.symm ⁻¹' p.domain)

 theorem isOpen_faceDomain (p : RegularBoundaryPatch (n+1) U g) (R : ℝ) : IsOpen (p.faceDomain R) :=
  ((p.chart.symm.continuousOn.isOpen_inter_preimage p.chart.open_target p.open_domain).preimage
    (contDiff_coordinateFace p.coordinate R).continuous)

 theorem faceParam_mem (p : RegularBoundaryPatch (n+1) U g) (R : ℝ)
    {y : Fin n → ℝ} (hy : y ∈ p.faceDomain R) : p.faceParam R y ∈ p.domain := hy.2

 theorem contDiffAt_faceParam (p : RegularBoundaryPatch (n+1) U g) (R : ℝ)
    {y : Fin n → ℝ} (hy : y ∈ p.faceDomain R) : ContDiffAt ℝ 2 (p.faceParam R) y :=
  (p.smooth_inverse.contDiffAt (p.chart.open_target.mem_nhds hy.1)).comp y
    (contDiff_coordinateFace p.coordinate R).contDiffAt

/-- This parametrizes the actual regular level; the level equation is
proved from the inverse chart identity. -/
theorem level_faceParam (p : RegularBoundaryPatch (n+1) U g) (R : ℝ)
    {y : Fin n → ℝ} (hy : y ∈ p.faceDomain R) : g (p.faceParam R y) = R := by
  have h := congrFun (p.chart.right_inv hy.1) p.coordinate
  rw [p.chart_eq] at h
  simpa [faceParam, levelCoordinates, coordinateFace] using h
end RegularBoundaryPatch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- Real-coordinate regular charts supply actual complex-valued level
parametrizations, for any chosen real continuous linear coordinate equivalence. -/
theorem pullback_dc_log_regular_face {n : ℕ} {U : Set (Fin (n+1) → ℝ)}
    (Ψ : (Fin (n+1) → ℝ) ≃L[ℝ] E) (τ : E → ℝ)
    (p : RegularBoundaryPatch (n+1) U (fun x => τ (Ψ x))) {R : ℝ} (hR : 0 < R)
    {y : Fin n → ℝ} (hy : y ∈ p.faceDomain R)
    (hτ : ∀ x ∈ Ψ '' U, DifferentiableAt ℝ τ x) :
    pullbackForm (fun z => Ψ (p.faceParam R z)) (dcForm (fun x => Real.log (τ x))) y =
      R⁻¹ • pullbackForm (fun z => Ψ (p.faceParam R z)) (dcForm τ) y := by
  apply pullback_dc_log_level hR
  · exact hτ _ ⟨p.faceParam R y, p.domain_U (p.faceParam_mem R hy), rfl⟩
  · exact p.level_faceParam R hy

 theorem pullback_ddc_log_regular_face {n : ℕ} {U : Set (Fin (n+1) → ℝ)}
    (Ψ : (Fin (n+1) → ℝ) ≃L[ℝ] E) (τ : E → ℝ)
    (p : RegularBoundaryPatch (n+1) U (fun x => τ (Ψ x))) {R : ℝ} (hR : 0 < R)
    {y : Fin n → ℝ} (hy : y ∈ p.faceDomain R)
    (hU : IsOpen U) (hτ : ContDiffOn ℝ 2 τ (Ψ '' U)) :
    pullbackForm (fun z => Ψ (p.faceParam R z)) (extDeriv (dcForm (fun x => Real.log (τ x)))) y =
      R⁻¹ • pullbackForm (fun z => Ψ (p.faceParam R z)) (extDeriv (dcForm τ)) y := by
  have hIU : IsOpen (Ψ '' U) := Ψ.toHomeomorph.isOpenMap _ hU
  have hτat (z : Fin n → ℝ) (hz : z ∈ p.faceDomain R) :
      ContDiffAt ℝ 2 τ (Ψ (p.faceParam R z)) :=
    hτ.contDiffAt (hIU.mem_nhds ⟨p.faceParam R z, p.domain_U (p.faceParam_mem R hz), rfl⟩)
  apply pullback_ddc_log_level (p.isOpen_faceDomain R) hy hR
  · intro z hz
    exact (hτat z hz).differentiableAt (by simp)
  · intro z hz
    exact p.level_faceParam R hz
  · exact Ψ.contDiff.contDiffAt.comp y (p.contDiffAt_faceParam R hy)
  · exact (contDiffAt_dcForm (hτat y hy)).differentiableAt one_ne_zero
  · exact (contDiffAt_dcForm_log (hτat y hy)
      ((p.level_faceParam R hy).symm ▸ hR)).differentiableAt one_ne_zero

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SourceLevelFlux -/
section
namespace OAI

open Complex ContinuousAlternatingMap Set Filter
open scoped Topology

namespace Mahler
noncomputable section
variable {n N m : ℕ} {U : Set (ComplexEuclidean n)}
  {f : Fin N → ComplexEuclidean n → ℂ} {G : Fin N → MvPolynomial (Fin n) ℂ}

/-- Smoothness of the literal energy, at any finite order, is derived from
first-order holomorphicity on the open source domain. -/
theorem MassHypotheses.contDiffAt_energy (h : MassHypotheses n N m U f G)
    {x : ComplexEuclidean n} (hx : x ∈ U) (r : ℕ) :
    ContDiffAt ℝ r (energy f) x := by
  apply ContDiffAt.sum
  intro j _
  have hj : ContDiffAt ℝ r (f j) x :=
    ((contDiffOn_nat_of_differentiableOn_open h.open_domain r (h.holomorphic j)).contDiffAt
      (h.open_domain.mem_nhds hx)).restrict_scalars ℝ
  exact (Complex.conjCLE.contDiff.contDiffAt.comp x hj).mul hj

theorem MassHypotheses.tau_pos (h : MassHypotheses n N m U f G)
    {x : ComplexEuclidean n} (hx : x ∈ U) (hne : x ≠ 0) : 0 < tau f x := by
  have hnot : ¬∀ j, f j x = 0 := fun hz => hne ((h.isolated_zero x hx).mp hz)
  obtain ⟨j, hj⟩ := not_forall.mp hnot
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
    ⟨j, Finset.mem_univ j, Complex.normSq_pos.mpr hj⟩

theorem MassHypotheses.contDiffAt_logTau (h : MassHypotheses n N m U f G)
    {x : ComplexEuclidean n} (hx : x ∈ U) (hne : x ≠ 0) (r : ℕ) :
    ContDiffAt ℝ r (logTau f) x := by
  rw [logTau_eq]
  exact ((Complex.contDiffAt_log (x := energy f x) (n := r) (by
    rw [energy_eq_tau]; exact Complex.ofReal_mem_slitPlane.mpr (h.tau_pos hx hne))).restrict_scalars ℝ).comp x
    (h.contDiffAt_energy hx r)

/-- The finite shuffle form used in both Stokes equations. -/
def sourceBoundaryForm (u : ComplexEuclidean n → ℂ) (k : ℕ) (x : ComplexEuclidean n) :
    ComplexEuclidean n [⋀^Fin 1 ⊕ WedgePowerSlots k]→ₗ[ℝ] ℂ :=
  wedge (oneForm (dcLinear u) x).toAlternatingMap
    (wedgePower (extDeriv (oneForm (dcLinear u)) x).toAlternatingMap k)

/-- Full scaling on any parametrization of a positive level.
The tangent condition follows by differentiating its level equation. -/
theorem sourceBoundaryForm_level_pullback {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {φ : V → ComplexEuclidean n} {y : V} {R : ℝ}
    (h : MassHypotheses n N m U f G) (hR : 0 < R) (hx : φ y ∈ U)
    (hφ : DifferentiableAt ℝ φ y)
    (hlevel : (fun z => tau f (φ z)) =ᶠ[𝓝 y] (fun _ => R)) (k : ℕ) :
    (sourceBoundaryForm (logTau f) k (φ y)).compLinearMap (fderiv ℝ φ y).toLinearMap =
      ((R : ℂ)⁻¹)^(k+1) •
        (sourceBoundaryForm (energy f) k (φ y)).compLinearMap (fderiv ℝ φ y).toLinearMap := by
  have hval : tau f (φ y) = R := hlevel.self_of_nhds
  have he : (energy f ∘ φ) =ᶠ[𝓝 y] (fun _ => (R : ℂ)) := by
    filter_upwards [hlevel] with z hz
    simp [energy_eq_tau, hz]
  have hd := (h.contDiffAt_energy hx 1).differentiableAt (by simp)
  have hz := congrArg (fun L : V →L[ℝ] ℂ => L)
    ((hd.hasFDerivAt.comp y hφ.hasFDerivAt).fderiv.symm.trans he.fderiv_eq)
  rw [(hasFDerivAt_const (R : ℂ) y).fderiv] at hz
  let S := LinearMap.range (fderiv ℝ φ y).toLinearMap
  have ht (v : S) : fderiv ℝ (energy f) (φ y) v = 0 := by
    obtain ⟨w, hw⟩ := v.property
    change (fderiv ℝ φ y) w = (v : ComplexEuclidean n) at hw
    have hv := congrArg (fun L : V →L[ℝ] ℂ => L w) hz
    change fderiv ℝ (energy f) (φ y) ((fderiv ℝ φ y) w) = 0 at hv
    rw [hw] at hv
    exact hv
  have hs := level_boundaryForm_scaling h.open_domain hx h.holomorphic
    (hval.symm ▸ hR) S ht k
  have hs' : (sourceBoundaryForm (logTau f) k (φ y)).compLinearMap S.subtype =
      ((R : ℂ)⁻¹)^(k+1) •
        (sourceBoundaryForm (energy f) k (φ y)).compLinearMap S.subtype := by
    unfold sourceBoundaryForm
    simp only [wedge_compLinearMap, wedgePower_compLinearMap]
    simpa only [energy_eq_tau, hval] using hs
  have htup (v : Fin 1 ⊕ WedgePowerSlots k → V) :
      ∀ i, (fderiv ℝ φ y) (v i) ∈ S := fun i => ⟨v i, rfl⟩
  ext v
  have hv := congrArg (fun a => a (fun i => (⟨(fderiv ℝ φ y) (v i), htup v i⟩ : S))) hs'
  exact hv

/-- Instantiation on the actual regular boundary charts constructed by Stokes. -/
theorem sourceBoundaryForm_regular_face {d : ℕ}
    (h : MassHypotheses n N m U f G)
    (Ψ : (Fin (d+1) → ℝ) ≃L[ℝ] ComplexEuclidean n)
    (p : MahlerStokes.RegularBoundaryPatch (d+1) (Ψ ⁻¹' U) (fun x => tau f (Ψ x)))
    {R : ℝ} (hR : 0 < R) {y : Fin d → ℝ} (hy : y ∈ p.faceDomain R) (k : ℕ) :
    (sourceBoundaryForm (logTau f) k (Ψ (p.faceParam R y))).compLinearMap
      (fderiv ℝ (fun z => Ψ (p.faceParam R z)) y).toLinearMap =
      ((R : ℂ)⁻¹)^(k+1) •
        (sourceBoundaryForm (energy f) k (Ψ (p.faceParam R y))).compLinearMap
          (fderiv ℝ (fun z => Ψ (p.faceParam R z)) y).toLinearMap := by
  have hφ : DifferentiableAt ℝ (fun z => Ψ (p.faceParam R z)) y :=
    Ψ.differentiableAt.comp y
      ((p.contDiffAt_faceParam R hy).differentiableAt (by norm_num))
  have he : (fun z => tau f (Ψ (p.faceParam R z))) =ᶠ[𝓝 y] (fun _ => R) := by
    filter_upwards [(p.isOpen_faceDomain R).mem_nhds hy] with z hz
    exact p.level_faceParam R hz
  exact sourceBoundaryForm_level_pullback (φ := fun z => Ψ (p.faceParam R z))
    (y := y) h hR (p.domain_U (p.faceParam_mem R hy)) hφ he k

/-- The existing Stokes coordinates carry the wedge slots to the exact
positive interleaved frame used by the Hessian normalization. -/
theorem complexCoordinates_wedge_basis (s : WedgePowerSlots n) :
    MahlerStokes.complexCoordinates n
      (MahlerStokes.coordinateBasis (n*2) (finProdFinEquiv (pairSlotEquiv n s))) =
      interleavedBasis s := by
  exact MahlerStokes.complexCoordinates_basis n (pairSlotEquiv n s).1 (pairSlotEquiv n s).2

/-- Actual logarithmic top-form density is nonnegative in the positive
Stokes coordinate frame, with no positivity assumption. -/
theorem source_log_top_coefficient_nonneg (h : MassHypotheses n N m U f G)
    {x : ComplexEuclidean n} (hx : x ∈ U) (hne : x ≠ 0) :
    0 ≤ (wedgePower (extDeriv (oneForm (dcLinear (logTau f))) x).toAlternatingMap n
      (fun s => MahlerStokes.complexCoordinates n
        (MahlerStokes.coordinateBasis (n*2) (finProdFinEquiv (pairSlotEquiv n s))))).re := by
  simp only [complexCoordinates_wedge_basis]
  rw [extDeriv_logTau_top_of_open h.open_domain hx h.holomorphic (h.tau_pos hx hne)]
  simp only [AlternatingMap.smul_apply, smul_eq_mul, interleavedVolume_basis, mul_one,
    Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (Complex.nonneg_iff.mp
    (sourceHessian_logTau_det_nonneg_of_open coordinateDirection h.open_domain hx h.holomorphic
      (h.tau_pos hx hne))).1

/-- The mass coefficient in Stokes coordinates, with scale one. -/
theorem source_massDensity_coordinate_coefficient (h : MassHypotheses n N m U f G)
    {x : ComplexEuclidean n} (hx : x ∈ U) :
    massDensity f x =
      (wedgePower (extDeriv (oneForm (dcLinear (energy f))) x).toAlternatingMap n
        (fun s => MahlerStokes.complexCoordinates n
          (MahlerStokes.coordinateBasis (n*2) (finProdFinEquiv (pairSlotEquiv n s))))).re := by
  simp only [complexCoordinates_wedge_basis]
  exact h.massDensity_eq_topForm hx

end
end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SourceFluxRegularity -/
section
namespace OAI

open ContinuousAlternatingMap
open scoped Topology

namespace Mahler
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]

/-- Linear jet operator for the normalization -D(u)(iv)/4. -/
def sourceDCOperator : (E →L[ℝ] ℂ) →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℂ :=
  (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((-1/4 : ℂ) • (ContinuousLinearMap.compL ℝ E E ℂ).flip complexStructure)

omit [FiniteDimensional ℝ E] in
lemma contDiffAt_sourceDC [FiniteDimensional ℝ E] {u : E → ℂ} {x : E} {r : ℕ}
    (hu : ContDiffAt ℝ (r+1) u x) : ContDiffAt ℝ r (oneForm (dcLinear u)) x := by
  have hd : ContDiffAt ℝ r (fderiv ℝ u) x := hu.fderiv_right (by norm_num)
  exact sourceDCOperator.contDiff.contDiffAt.comp x hd

lemma contDiffAt_sourceDDC {u : E → ℂ} {x : E} {r : ℕ}
    (hu : ContDiffAt ℝ (r+2) u x) :
    ContDiffAt ℝ r (extDeriv (oneForm (dcLinear u))) x := by
  have hd : ContDiffAt ℝ (r+1) (oneForm (dcLinear u)) x :=
    contDiffAt_sourceDC (by convert hu using 1 ; norm_num [add_assoc])
  have hdd : ContDiffAt ℝ r (fderiv ℝ (oneForm (dcLinear u))) x :=
    hd.fderiv_right (by norm_num)
  exact (alternatizeUncurryFinCLM ℝ E ℂ).contDiff.contDiffAt.comp x hdd

/-- The recursive shuffle power as a continuous form. -/
def continuousWedgePower (a : E [⋀^Fin 2]→L[ℝ] ℂ) :
    (k : ℕ) → E [⋀^WedgePowerSlots k]→L[ℝ] ℂ
  | 0 => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1
  | k+1 => continuousWedge a (continuousWedgePower a k)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
lemma continuousWedgePower_toAlternatingMap [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] (a : E [⋀^Fin 2]→L[ℝ] ℂ) (k : ℕ) :
    (continuousWedgePower a k).toAlternatingMap = wedgePower a.toAlternatingMap k := by
  induction k with
  | zero => rfl
  | succ k ih => change wedge _ _ = _; rw [ih]; rfl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
lemma contDiffAt_continuousWedgePower [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : X → E [⋀^Fin 2]→L[ℝ] ℂ} {x : X} {r : WithTop ℕ∞}
    (ha : ContDiffAt ℝ r a x) (k : ℕ) :
    ContDiffAt ℝ r (fun y => continuousWedgePower (a y) k) x := by
  induction k with
  | zero => exact contDiffAt_const
  | succ k ih => exact contDiffAt_continuousWedge ha ih

def continuousSourceBoundaryForm (u : E → ℂ) (k : ℕ) (x : E) :
    E [⋀^Fin 1 ⊕ WedgePowerSlots k]→L[ℝ] ℂ :=
  continuousWedge (oneForm (dcLinear u) x)
    (continuousWedgePower (extDeriv (oneForm (dcLinear u)) x) k)

lemma continuousSourceBoundaryForm_eq {n : ℕ} (u : ComplexEuclidean n → ℂ)
    (k : ℕ) (x : ComplexEuclidean n) :
    (continuousSourceBoundaryForm u k x).toAlternatingMap = sourceBoundaryForm u k x := by
  unfold continuousSourceBoundaryForm sourceBoundaryForm
  change wedge _ _ = _
  rw [continuousWedgePower_toAlternatingMap]

lemma continuousSourceBoundaryForm_apply {n : ℕ} (u : ComplexEuclidean n → ℂ)
    (k : ℕ) (x : ComplexEuclidean n) (v : Fin 1 ⊕ WedgePowerSlots k → ComplexEuclidean n) :
    continuousSourceBoundaryForm u k x v = sourceBoundaryForm u k x v :=
  congrArg (fun a => a v) (continuousSourceBoundaryForm_eq u k x)

/-- C1 regularity of the whole actual flux form uses C3 of its potential. -/
theorem contDiffAt_sourceBoundaryForm {u : E → ℂ} {x : E}
    (hu : ContDiffAt ℝ 3 u x) (k : ℕ) :
    ContDiffAt ℝ 1 (continuousSourceBoundaryForm u k) x := by
  exact contDiffAt_continuousWedge
    (contDiffAt_sourceDC (hu.of_le (by norm_num) : ContDiffAt ℝ (1+1) u x))
    (contDiffAt_continuousWedgePower
      (contDiffAt_sourceDDC (hu : ContDiffAt ℝ (1+2) u x)) k)

variable {n N m : ℕ} {U : Set (ComplexEuclidean n)}
  {f : Fin N → ComplexEuclidean n → ℂ} {G : Fin N → MvPolynomial (Fin n) ℂ}

theorem MassHypotheses.contDiffOn_energyBoundaryForm (h : MassHypotheses n N m U f G) (k : ℕ) :
    ContDiffOn ℝ 1 (continuousSourceBoundaryForm (energy f) k) U := by
  intro x hx
  exact (contDiffAt_sourceBoundaryForm (h.contDiffAt_energy hx 3) k).contDiffWithinAt

theorem MassHypotheses.contDiffOn_logBoundaryForm (h : MassHypotheses n N m U f G) (k : ℕ) :
    ContDiffOn ℝ 1 (continuousSourceBoundaryForm (logTau f) k) (U \ {0}) := by
  intro x hx
  exact (contDiffAt_sourceBoundaryForm
    (h.contDiffAt_logTau hx.1 (by simpa using hx.2) 3) k).contDiffWithinAt

end
end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SourceExteriorDerivative -/
section
namespace OAI

open ContinuousAlternatingMap
open scoped Topology

namespace Mahler
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma continuousWedgeCLM_apply (a : E [⋀^ι]→L[ℝ] ℂ) (b : E [⋀^κ]→L[ℝ] ℂ) :
    continuousWedgeCLM a b = continuousWedge a b := rfl

/-- Actual real Frechet differentiation of the whole shuffle product. -/
theorem fderiv_continuousWedge_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : X → E [⋀^ι]→L[ℝ] ℂ} {b : X → E [⋀^κ]→L[ℝ] ℂ} {x : X}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (v : X) :
    fderiv ℝ (fun y => continuousWedge (a y) (b y)) x v =
      continuousWedge (fderiv ℝ a x v) (b x) + continuousWedge (a x) (fderiv ℝ b x v) := by
  let W := continuousWedgeCLM (E := E) (ι := ι) (κ := κ)
  have hW : HasFDerivAt (fun z : E [⋀^ι]→L[ℝ] ℂ => W z) W (a x) :=
    ContinuousLinearMap.hasFDerivAt (E := E [⋀^ι]→L[ℝ] ℂ)
      (F := (E [⋀^κ]→L[ℝ] ℂ) →L[ℝ] E [⋀^ι ⊕ κ]→L[ℝ] ℂ) W
  have hWa : HasFDerivAt (fun y => W (a y)) (W.comp (fderiv ℝ a x)) x :=
    HasFDerivAt.comp (E := X) (F := E [⋀^ι]→L[ℝ] ℂ)
      (G := (E [⋀^κ]→L[ℝ] ℂ) →L[ℝ] E [⋀^ι ⊕ κ]→L[ℝ] ℂ) x hW ha.hasFDerivAt
  have hd := HasFDerivAt.clm_apply (E := X) (G := E [⋀^κ]→L[ℝ] ℂ)
    (H := E [⋀^ι ⊕ κ]→L[ℝ] ℂ) hWa hb.hasFDerivAt
  change HasFDerivAt (fun y => continuousWedge (a y) (b y)) _ x at hd
  rw [hd.fderiv]
  exact add_comm _ _

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- The exact finite product-rule variation of a bundled exterior power. -/
def continuousWedgePowerVariation (a da : E [⋀^Fin 2]→L[ℝ] ℂ) :
    (k : ℕ) → E [⋀^WedgePowerSlots k]→L[ℝ] ℂ
  | 0 => 0
  | k+1 => continuousWedge da (continuousWedgePower a k) +
      continuousWedge a (continuousWedgePowerVariation a da k)

theorem fderiv_continuousWedgePower_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : X → E [⋀^Fin 2]→L[ℝ] ℂ} {x : X}
    (ha : ContDiffAt ℝ 1 a x) (k : ℕ) (v : X) :
    fderiv ℝ (fun y => continuousWedgePower (a y) k) x v =
      continuousWedgePowerVariation (a x) (fderiv ℝ a x v) k := by
  induction k with
  | zero =>
    change fderiv ℝ (fun _ : X => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℂ)) x v = 0
    rw [(hasFDerivAt_const _ x).fderiv]
    rfl
  | succ k ih =>
    change fderiv ℝ (fun y => continuousWedge (a y) (continuousWedgePower (a y) k)) x v = _
    rw [fderiv_continuousWedge_apply (ha.differentiableAt one_ne_zero)
      ((contDiffAt_continuousWedgePower ha k).differentiableAt one_ne_zero), ih]
    rfl

/-- Closedness of the actual dd^c field is a consequence of symmetric second
derivatives, through d²=0. -/
theorem extDeriv_sourceDDC_zero {u : E → ℂ} {x : E}
    (hu : ContDiffAt ℝ 3 u x) :
    extDeriv (extDeriv (oneForm (dcLinear u))) x = 0 := by
  have hd : ContDiffAt ℝ 2 (oneForm (dcLinear u)) x :=
    contDiffAt_sourceDC (hu : ContDiffAt ℝ (2+1) u x)
  exact extDeriv_extDeriv_apply hd (by norm_num)

variable {n N m : ℕ} {U : Set (ComplexEuclidean n)}
  {f : Fin N → ComplexEuclidean n → ℂ} {G : Fin N → MvPolynomial (Fin n) ℂ}

theorem MassHypotheses.extDeriv_energyDDC_zero (h : MassHypotheses n N m U f G)
    {x : ComplexEuclidean n} (hx : x ∈ U) :
    extDeriv (extDeriv (oneForm (dcLinear (energy f)))) x = 0 :=
  extDeriv_sourceDDC_zero (h.contDiffAt_energy hx 3)

theorem MassHypotheses.extDeriv_logDDC_zero (h : MassHypotheses n N m U f G)
    {x : ComplexEuclidean n} (hx : x ∈ U) (hne : x ≠ 0) :
    extDeriv (extDeriv (oneForm (dcLinear (logTau f)))) x = 0 :=
  extDeriv_sourceDDC_zero (h.contDiffAt_logTau hx hne 3)

end
end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SourceRawJets -/
section
namespace OAI

open ContinuousAlternatingMap

namespace Mahler
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Forget continuity only after taking the actual bundled derivative. -/
def rawCovectorJet (A : E →L[ℝ] E →L[ℝ] ℂ) : E →ₗ[ℝ] E [⋀^Fin 1]→ₗ[ℝ] ℂ where
  toFun v := AlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1) (A v).toLinearMap
  map_add' v w := by ext z; simp
  map_smul' r v := by ext z; simp

def rawFirstJet (A : E →L[ℝ] E →L[ℝ] ℂ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 => E) ℂ := rawUncurry (rawCovectorJet A)

@[simp] lemma rawFirstJet_apply (A : E →L[ℝ] E →L[ℝ] ℂ) (v : Fin 2 → E) :
    rawFirstJet A v = A (v 0) (v 1) := rfl

def rawSecondJet (H : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℂ) :
    E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 => E) ℂ where
  toFun v := rawFirstJet (H v)
  map_add' v w := by ext z; simp
  map_smul' r v := by ext z; simp

@[simp] lemma rawSecondJet_apply (H : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℂ)
    (v : E) (z : Fin 2 → E) : rawSecondJet H v z = H v (z 0) (z 1) := rfl

/-- Actual symmetry of the second Frechet derivative kills its full
alternatization, including the covector-evaluation slot. -/
theorem rawSecondJet_closed {a : E → E →L[ℝ] ℂ} {x : E}
    (ha : ContDiffAt ℝ 2 a x) :
    (rawPrefix (rawSecondJet (E := E) (fderiv ℝ (fderiv ℝ a) x))).alternatization = 0 := by
  apply raw_alternatization_zero_of_swap _ (i := Sum.inl (0 : Fin 1))
    (j := Sum.inr (0 : Fin 2)) (by simp)
  ext v
  simp only [MultilinearMap.domDomCongr_apply, rawPrefix_apply, rawSecondJet_apply]
  exact congrArg (fun L : E →L[ℝ] ℂ => L (v (Sum.inr 1)))
    (ha.isSymmSndFDerivAt (by norm_num) (v (Sum.inr 0)) (v (Sum.inl 0)))

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- The raw first jet alternates to the exterior derivative. -/
theorem rawFirstJet_alternatization {a : E → E →L[ℝ] ℂ} {x : E}
    (ha : DifferentiableAt ℝ a x) :
    (rawFirstJet (fderiv ℝ a x)).alternatization = (extDeriv (oneForm a) x).toAlternatingMap := by
  rw [rawFirstJet, alternatization_rawUncurry]
  simp only [Nat.factorial_one, one_nsmul]
  ext v
  have hev (z w : E) : fderiv ℝ (fun y => a y z) x w = fderiv ℝ a x w z := by
    simpa using congrArg (fun L : E →L[ℝ] ℂ => L w)
      (ha.hasFDerivAt.clm_apply (hasFDerivAt_const z x)).fderiv
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  change _ = extDeriv (oneForm a) x ![v 0, v 1]
  rw [extDeriv_oneForm ha, hev, hev]
  simp [AlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
    rawCovectorJet, Fin.removeNth, sub_eq_add_neg]

end
end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.RawCoefficientDerivative -/
section
namespace OAI

namespace Mahler
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def rawCoefficientDerivative (D : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ)
    (v : ι → E) : E →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun w := D w v
    map_add' w z := by simp
    map_smul' r w := by simp }

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma rawCoefficientDerivative_apply [Fintype ι] [DecidableEq ι]
    (D : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ) (v : ι → E) (w : E) :
    rawCoefficientDerivative D v w = D w v := rfl

/-- A coefficientwise derivative records actual HasFDerivAt proofs for
all tuples. It adds no differentiability or exterior-calculus assumptions. -/
def HasRawFDerivAt (a : E → MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ)
    (D : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ) (x : E) : Prop :=
  ∀ v, HasFDerivAt (fun y => a y v) (rawCoefficientDerivative D v) x

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem HasRawFDerivAt.product [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {a : E → MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ}
    {Da : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ}
    {b : E → MultilinearMap (RingHom.id ℝ) (fun _ : κ => E) ℂ}
    {Db : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : κ => E) ℂ} {x : E}
    (ha : HasRawFDerivAt a Da x) (hb : HasRawFDerivAt b Db x) :
    HasRawFDerivAt (fun y => rawProduct (a y) (b y))
      (rawProductVariation (a x) Da (b x) Db) x := by
  intro v
  have hd := (ha (fun i => v (Sum.inl i))).mul (hb (fun i => v (Sum.inr i)))
  apply hd.congr_fderiv
  ext w
  simp [rawCoefficientDerivative_apply, rawProductVariation, rawProduct_apply,
    smul_eq_mul]
  ring

theorem HasRawFDerivAt.power {B : E → MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 => E) ℂ}
    {DB : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 => E) ℂ} {x : E}
    (hB : HasRawFDerivAt B DB x) (k : ℕ) :
    HasRawFDerivAt (fun y => rawPower (B y) k) (rawPowerVariation (B x) DB k) x := by
  induction k with
  | zero =>
    intro v
    have hz : rawCoefficientDerivative (rawPowerVariation (B x) DB 0) v = 0 := by ext w; rfl
    rw [hz]
    exact hasFDerivAt_const (𝕜 := ℝ) (1 : ℂ) x
  | succ k ih => exact hB.product ih

end
end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.RawAlternationDerivative -/
section
namespace OAI

open ContinuousAlternatingMap Filter
open scoped Topology

namespace Mahler
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

def rawAlternatedCoefficientDerivative
    (D : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ) (v : ι → E) : E →L[ℝ] ℂ :=
  ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • rawCoefficientDerivative D (v ∘ σ)

lemma rawAlternatedCoefficientDerivative_apply
    (D : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ) (v : ι → E) (w : E) :
    rawAlternatedCoefficientDerivative D v w = (D w).alternatization v := by
  simp [rawAlternatedCoefficientDerivative, MultilinearMap.alternatization_apply,
    MultilinearMap.domDomCongr_apply, Function.comp_def]

theorem HasRawFDerivAt.alternatization
    {a : E → MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ}
    {D : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ} {x : E}
    (ha : HasRawFDerivAt a D x) (v : ι → E) :
    HasFDerivAt (fun y => (a y).alternatization v)
      (rawAlternatedCoefficientDerivative D v) x := by
  simp only [MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply]
  have hd : HasFDerivAt
      (∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • (fun y => a y (v ∘ σ)))
      (rawAlternatedCoefficientDerivative D v) x :=
    HasFDerivAt.sum (u := Finset.univ)
      (fun (σ : Equiv.Perm ι) _ => (ha (v ∘ σ)).const_smul (Equiv.Perm.sign σ))
  apply hd.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun y => by simp [Finset.sum_apply, Function.comp_def])

/-- Differentiating an actual continuous form presented as a full
alternatization is full alternatization of its raw coefficient derivative.
The normalization is exactly the exterior derivative, with no factor. -/
theorem extDeriv_of_raw_alternatization {n : ℕ}
    {a : E → MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => E) ℂ}
    {D : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => E) ℂ}
    {ω : E → E [⋀^Fin n]→L[ℝ] ℂ} {x : E}
    (hω : DifferentiableAt ℝ ω x)
    (heq : ∀ᶠ y in 𝓝 x, (ω y).toAlternatingMap = (a y).alternatization)
    (ha : HasRawFDerivAt a D x) :
    (extDeriv ω x).toAlternatingMap = D.uncurryLeft.alternatization := by
  ext v
  change extDeriv ω x v = _
  rw [extDeriv_apply hω, alternatization_uncurryLeft_apply]
  apply Finset.sum_congr rfl
  intro p _
  have he : (fun y => ω y (p.removeNth v)) =ᶠ[𝓝 x]
      (fun y => (a y).alternatization (p.removeNth v)) :=
    heq.mono (fun y hy => congrArg (fun b => b (p.removeNth v)) hy)
  rw [he.fderiv_eq, (ha.alternatization (p.removeNth v)).fderiv,
    rawAlternatedCoefficientDerivative_apply]

end
end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SourceRawCoefficient -/
section
namespace OAI

namespace Mahler
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def rawLinearJet (A : E →L[ℝ] E →L[ℝ] ℂ) : E →ₗ[ℝ] E →ₗ[ℝ] ℂ where
  toFun v := (A v).toLinearMap
  map_add' v w := by ext z; simp
  map_smul' r v := by ext z; simp

lemma rawCovector_hasRawFDerivAt {a : E → E →L[ℝ] ℂ} {x : E}
    (ha : DifferentiableAt ℝ a x) :
    HasRawFDerivAt (fun y => rawCovector (a y).toLinearMap)
      (rawCovectorVariation (rawLinearJet (fderiv ℝ a x))) x := by
  intro v
  have hd := ha.hasFDerivAt.clm_apply (hasFDerivAt_const (v 0) x)
  apply hd.congr_fderiv
  ext w
  simp [rawCoefficientDerivative_apply, rawCovectorVariation, rawLinearJet]

lemma rawFirstJet_hasRawFDerivAt {A : E → E →L[ℝ] E →L[ℝ] ℂ} {x : E}
    (hA : DifferentiableAt ℝ A x) :
    HasRawFDerivAt (fun y => rawFirstJet (A y)) (rawSecondJet (fderiv ℝ A x)) x := by
  intro v
  have hd := (hA.hasFDerivAt.clm_apply (hasFDerivAt_const (v 0) x)).clm_apply
    (hasFDerivAt_const (v 1) x)
  apply hd.congr_fderiv
  ext w
  simp [rawCoefficientDerivative_apply]

/-- The coefficientwise derivative of the full raw
form, including every derivative of every first-jet factor. -/
theorem rawBoundary_hasRawFDerivAt {a : E → E →L[ℝ] ℂ} {x : E}
    (ha : ContDiffAt ℝ 2 a x) (k : ℕ) :
    HasRawFDerivAt
      (fun y => rawBoundary (a y).toLinearMap (rawFirstJet (fderiv ℝ a y)) k)
      (rawProductVariation (rawCovector (a x).toLinearMap)
        (rawCovectorVariation (rawLinearJet (fderiv ℝ a x)))
        (rawPower (rawFirstJet (fderiv ℝ a x)) k)
        (rawPowerVariation (rawFirstJet (fderiv ℝ a x))
          (rawSecondJet (fderiv ℝ (fderiv ℝ a) x)) k)) x := by
  have hda : ContDiffAt ℝ 1 (fderiv ℝ a) x := ha.fderiv_right (by norm_num)
  exact (rawCovector_hasRawFDerivAt (ha.differentiableAt (by norm_num))).product
    ((rawFirstJet_hasRawFDerivAt (hda.differentiableAt one_ne_zero)).power k)

end
end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.RawReindexedDerivative -/
section
namespace OAI

open ContinuousAlternatingMap Filter
open scoped Topology
namespace Mahler
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The derivative slot is numbered zero; all old slots follow in order. -/
def rawFrontFin (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n+1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))

@[simp] lemma rawFrontFin_inl (n : ℕ) (i : Fin 1) : rawFrontFin n (Sum.inl i) = 0 := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

@[simp] lemma rawFrontFin_inr {n : ℕ} (i : Fin n) :
    rawFrontFin n (Sum.inr i) = i.succ := by
  apply Fin.ext
  simp [rawFrontFin]

def rawReindexDerivative {n : ℕ} (e : ι ≃ Fin n)
    (D : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ) :
    E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => E) ℂ where
  toFun w := (D w).domDomCongr e
  map_add' w z := by ext v; simp [MultilinearMap.domDomCongr_apply]
  map_smul' r w := by ext v; simp [MultilinearMap.domDomCongr_apply]

omit [Fintype ι] [DecidableEq ι] in
lemma HasRawFDerivAt.reindex [Fintype ι] [DecidableEq ι] {n : ℕ} (e : ι ≃ Fin n)
    {a : E → MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ}
    {D : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ} {x : E}
    (ha : HasRawFDerivAt a D x) :
    HasRawFDerivAt (fun y => (a y).domDomCongr e) (rawReindexDerivative e D) x := by
  intro v
  exact ha (v ∘ e)

omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
lemma rawPrefix_uncurry_reindex [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] {n : ℕ} (e : ι ≃ Fin n)
    (D : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ) :
    (rawPrefix D).domDomCongr ((Equiv.sumCongr (Equiv.refl (Fin 1)) e).trans (rawFrontFin n)) =
      (rawReindexDerivative e D).uncurryLeft := by
  ext v
  change D (v (rawFrontFin n (Sum.inl 0)))
      (fun i => v (rawFrontFin n (Sum.inr (e i)))) = D (v 0) (fun i => v (e i).succ)
  have h0 : rawFrontFin n (Sum.inl (0 : Fin 1)) = 0 := rawFrontFin_inl n 0
  have htail : (fun i => v (rawFrontFin n (Sum.inr (e i)))) = (fun i => v (e i).succ) :=
    funext (fun i => congrArg v (rawFrontFin_inr (e i)))
  rw [h0, htail]

/-- Exterior differentiation with an arbitrary explicit ordering of raw
slots, retaining the order of the distinguished derivative slot. -/
theorem extDeriv_of_reindexed_raw {n : ℕ} (e : ι ≃ Fin n)
    {a : E → MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ}
    {D : E →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ}
    {ω : E → E [⋀^Fin n]→L[ℝ] ℂ} {x : E}
    (hω : DifferentiableAt ℝ ω x)
    (heq : ∀ᶠ y in 𝓝 x, (ω y).toAlternatingMap = (a y).alternatization.domDomCongr e)
    (ha : HasRawFDerivAt a D x) :
    (extDeriv ω x).toAlternatingMap = (rawPrefix D).alternatization.domDomCongr
      ((Equiv.sumCongr (Equiv.refl (Fin 1)) e).trans (rawFrontFin n)) := by
  rw [← raw_alternatization_reindex, rawPrefix_uncurry_reindex]
  apply extDeriv_of_raw_alternatization hω _ (ha.reindex e)
  exact heq.mono (fun y hy => hy.trans (raw_alternatization_reindex (a y) e).symm)

end
end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.PuncturedSublevelStokes -/
section
namespace OAI

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold
namespace MahlerStokes

/-- Punctured Stokes for a fixed atlas and partition, allowing comparison
with another form on the very same oriented boundary representation. -/
theorem punctured_sublevel_stokes_of_partition {n : ℕ} {U : Set (Fin (n+1) → ℝ)}
    {g : (Fin (n+1) → ℝ) → ℝ} {R r : ℝ}
    (hU : IsOpen U) (hg : ContinuousOn g U)
    (hc : IsCompact (closure (regularSublevel U g R)))
    (hcl : closure (regularSublevel U g R) ⊆ U)
    (hr : 0 < r) (hB : coordClosedBall (n+1) r ⊆ regularSublevel U g R)
    (a : RegularBoundaryAtlas (n+1) U g (frontier (regularSublevel U g R)))
    {W : Set (Fin (n+1) → ℝ)}
    (ρ : SmoothPartitionOfUnity (Option a.Index) 𝓘(ℝ, Fin (n+1) → ℝ)
      (Fin (n+1) → ℝ) (closure W))
    (hWo : IsOpen W) (hCW : closure (regularSublevel U g R) ⊆ W)
    (hρc : ∀ i, HasCompactSupport (ρ i)) (hρsub : ρ.IsSubordinate (sublevelPatchDomain a))
    (hsum : ∀ x ∈ W, ∑ i, ρ i x = 1)
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hω : ContDiffOn ℝ 1 ω (U \ {0})) :
    (∑ i : a.Index, chartBoundaryFlux (a.patch i).chart (a.patch i).coordinate R
      (fun z => ρ (some i) z • ω z)) - sphereFlux r ω =
      ∫ x in regularSublevel U g R \ coordClosedBall (n+1) r,
        extDeriv ω x (coordinateBasis (n+1)) := by
  obtain ⟨η, hη, hηeq⟩ := exists_puncture_regularization hU hr ω hω
  have hstokes := integral_extDeriv_regular_partition hU hg a ρ hWo hCW hρc hρsub hsum η hη
  have hD : MeasurableSet (regularSublevel U g R) :=
    (isOpen_regularSublevel hU hg).measurableSet
  have hCB : MeasurableSet (coordClosedBall (n+1) r) :=
    (isCompact_coordClosedBall (n+1) r).measurableSet
  have htrace (i : a.Index) :
      chartBoundaryFlux (a.patch i).chart (a.patch i).coordinate R (fun z => ρ (some i) z • η z) =
      chartBoundaryFlux (a.patch i).chart (a.patch i).coordinate R (fun z => ρ (some i) z • ω z) := by
    apply chartBoundaryFlux_congr
    intro x _ hxlevel
    by_cases hz : ρ (some i) x = 0
    · simp [hz]
    · have hxU : x ∈ U := (a.patch i).domain_U (hρsub (some i) (subset_tsupport (ρ (some i)) hz))
      have hxg : g x = R := by
        simpa [RegularBoundaryPatch.chart_eq, levelCoordinates] using hxlevel
      have hxB : x ∉ coordBall (n+1) r := by
        intro h
        have hlt := (hB (show x ∈ coordClosedBall (n+1) r from (show radiusSq x < r^2 from h).le)).2
        exact (ne_of_lt hlt) hxg
      rw [(hηeq x hxB).self_of_nhds]
  have hsphere : sphereFlux r η = sphereFlux r ω := by
    apply sphereFlux_congr
    intro x hx
    exact (hηeq x (by change ¬radiusSq x < r^2; rw [hx]; exact lt_irrefl _)).self_of_nhds
  have hball : (∫ x in coordClosedBall (n+1) r, extDeriv η x (coordinateBasis (n+1))) =
      sphereFlux r η := by
    rw [integral_closedBall_eq_ball]
    exact integral_extDeriv_ball_local r η hU hη (hB.trans inter_subset_left)
  have hvolume :
      (∫ x in regularSublevel U g R \ coordClosedBall (n+1) r,
        extDeriv ω x (coordinateBasis (n+1))) =
      (∫ x in regularSublevel U g R, extDeriv η x (coordinateBasis (n+1))) - sphereFlux r η := by
    calc
      _ = ∫ x in regularSublevel U g R \ coordClosedBall (n+1) r,
          extDeriv η x (coordinateBasis (n+1)) := by
        apply setIntegral_congr_fun (hD.diff hCB)
        intro x hx
        have hxB : x ∉ coordBall (n+1) r := fun h => hx.2 (show x ∈ coordClosedBall (n+1) r from (show radiusSq x < r^2 from h).le)
        dsimp only
        rw [(hηeq x hxB).extDeriv_eq]
      _ = _ := (setIntegral_sdiff hCB
        (integrableOn_extDeriv_compact_closure hU hη hc hcl) hB).trans (by rw [hball])
  rw [hstokes, hsphere] at hvolume
  simp_rw [htrace] at hvolume
  exact hvolume.symm

/-- General punctured regular-sublevel Stokes. The original form is C1 only
away from zero. The inner sphere is oriented outward from the ball and is
subtracted exactly once. All terms are actual Lebesgue chart integrals. -/
theorem exists_punctured_sublevel_stokes {n : ℕ} {U : Set (Fin (n+1) → ℝ)}
    {g : (Fin (n+1) → ℝ) → ℝ} {R r : ℝ}
    (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U)
    (hc : IsCompact (closure (regularSublevel U g R)))
    (hcl : closure (regularSublevel U g R) ⊆ U)
    (hreg : ∀ x ∈ U, g x = R → fderiv ℝ g x ≠ 0)
    (hr : 0 < r) (hB : coordClosedBall (n+1) r ⊆ regularSublevel U g R)
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hω : ContDiffOn ℝ 1 ω (U \ {0})) :
    ∃ (a : RegularBoundaryAtlas (n+1) U g (frontier (regularSublevel U g R)))
      (W : Set (Fin (n+1) → ℝ))
      (ρ : SmoothPartitionOfUnity (Option a.Index) 𝓘(ℝ, Fin (n+1) → ℝ)
        (Fin (n+1) → ℝ) (closure W)),
      IsOpen W ∧ closure (regularSublevel U g R) ⊆ W ∧
      (∀ i, HasCompactSupport (ρ i)) ∧
      (∀ i, tsupport (ρ (some i)) ⊆ (a.patch i).domain) ∧
      (∀ x ∈ W, ∑ i, ρ i x = 1) ∧
      (∑ i : a.Index, chartBoundaryFlux (a.patch i).chart (a.patch i).coordinate R
        (fun z => ρ (some i) z • ω z)) - sphereFlux r ω =
        ∫ x in regularSublevel U g R \ coordClosedBall (n+1) r,
          extDeriv ω x (coordinateBasis (n+1)) := by
  obtain ⟨a⟩ := exists_sublevelBoundaryAtlas hU hg hc hcl hreg
  obtain ⟨W, ρ, hWo, hCW, _, hρsub, hρc, hsum⟩ :=
    exists_sublevel_partition hU hg.continuousOn hc a
  exact ⟨a, W, ρ, hWo, hCW, hρc, (fun i => hρsub (some i)), hsum,
    punctured_sublevel_stokes_of_partition hU hg.continuousOn hc hcl hr hB
      a ρ hWo hCW hρc hρsub hsum ω hω⟩

end MahlerStokes

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SourceCoordinateForms -/
section
namespace OAI

open ContinuousAlternatingMap Set Filter MeasureTheory
open scoped Topology Manifold

namespace Mahler
noncomputable section

/-- The leading one-form slot precedes the interleaved two-form slots. -/
def sourceBoundarySlots (k : ℕ) : Fin 1 ⊕ WedgePowerSlots k ≃ Fin (2*k+1) :=
  ((Equiv.sumCongr (Equiv.refl (Fin 1)) ((pairSlotEquiv k).trans finProdFinEquiv)).trans
    finSumFinEquiv).trans (finCongr (by omega))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def sourceReindex (e : ι ≃ κ) (a : E [⋀^ι]→L[ℝ] ℂ) : E [⋀^κ]→L[ℝ] ℂ :=
  { a.toAlternatingMap.domDomCongr e with
    cont := a.cont.comp (continuous_pi (fun i => continuous_apply (e i))) }

def sourceReindexCLM (e : ι ≃ κ) : (E [⋀^ι]→L[ℝ] ℂ) →L[ℝ] E [⋀^κ]→L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := sourceReindex e
      map_add' := fun _ _ => by ext v; rfl
      map_smul' := fun _ _ => by ext v; rfl }

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

def sourceRealBoundaryForm (u : E → ℂ) (k : ℕ) (x : E) :
    E [⋀^Fin (2*k+1)]→L[ℝ] ℝ :=
  Complex.reCLM.compContinuousAlternatingMap
    (sourceReindex (sourceBoundarySlots k) (continuousSourceBoundaryForm u k x))

omit [FiniteDimensional ℝ E] in
lemma sourceRealBoundaryForm_apply [FiniteDimensional ℝ E] (u : E → ℂ) (k : ℕ) (x : E)
    (v : Fin (2*k+1) → E) :
    sourceRealBoundaryForm u k x v =
      (continuousSourceBoundaryForm u k x (fun s => v (sourceBoundarySlots k s))).re := rfl

lemma contDiffAt_sourceRealBoundaryForm {u : E → ℂ} {x : E}
    (hu : ContDiffAt ℝ 3 u x) (k : ℕ) :
    ContDiffAt ℝ 1 (sourceRealBoundaryForm u k) x := by
  exact ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℝ (Fin (2*k+1))
      Complex.reCLM).contDiff.contDiffAt.comp x
    ((sourceReindexCLM (E := E) (sourceBoundarySlots k)).contDiff.contDiffAt.comp x
      (contDiffAt_sourceBoundaryForm hu k)))

def sourceCoordinateForm {d : ℕ} (Ψ : (Fin d → ℝ) ≃L[ℝ] E)
    (u : E → ℂ) (k : ℕ) (x : Fin d → ℝ) :
    (Fin d → ℝ) [⋀^Fin (2*k+1)]→L[ℝ] ℝ :=
  (sourceRealBoundaryForm u k (Ψ x)).compContinuousLinearMap Ψ.toContinuousLinearMap

lemma contDiffAt_sourceCoordinateForm {d : ℕ}
    (Ψ : (Fin d → ℝ) ≃L[ℝ] E) {u : E → ℂ} {x : Fin d → ℝ}
    (hu : ContDiffAt ℝ 3 u (Ψ x)) (k : ℕ) :
    ContDiffAt ℝ 1 (sourceCoordinateForm Ψ u k) x := by
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM Ψ.toContinuousLinearMap).contDiff.contDiffAt.comp x
    ((contDiffAt_sourceRealBoundaryForm hu k).comp x Ψ.contDiff.contDiffAt)

variable {n N m : ℕ} {U : Set (ComplexEuclidean n)}
  {f : Fin N → ComplexEuclidean n → ℂ} {G : Fin N → MvPolynomial (Fin n) ℂ}

theorem MassHypotheses.contDiffOn_coordinateEnergy (h : MassHypotheses n N m U f G)
    {d : ℕ} (Ψ : (Fin d → ℝ) ≃L[ℝ] ComplexEuclidean n) (k : ℕ) :
    ContDiffOn ℝ 1 (sourceCoordinateForm Ψ (energy f) k) (Ψ ⁻¹' U) := by
  intro x hx
  exact (contDiffAt_sourceCoordinateForm Ψ (h.contDiffAt_energy hx 3) k).contDiffWithinAt

theorem MassHypotheses.contDiffOn_coordinateLog (h : MassHypotheses n N m U f G)
    {d : ℕ} (Ψ : (Fin d → ℝ) ≃L[ℝ] ComplexEuclidean n) (k : ℕ) :
    ContDiffOn ℝ 1 (sourceCoordinateForm Ψ (logTau f) k) ((Ψ ⁻¹' U) \ {0}) := by
  intro x hx
  have hn : Ψ x ≠ 0 := by
    intro hz
    have : x = 0 := Ψ.injective (by simpa using hz)
    exact hx.2 (by simpa using this)
  exact (contDiffAt_sourceCoordinateForm Ψ (h.contDiffAt_logTau hx.1 hn 3) k).contDiffWithinAt

/-- The level equation holds on the open chart-face domain;
this theorem applies the full R^(-(k+1)) law to the real Stokes form. -/
theorem sourceCoordinateForm_regular_face {d : ℕ}
    (h : MassHypotheses n N m U f G)
    (Ψ : (Fin (d+1) → ℝ) ≃L[ℝ] ComplexEuclidean n)
    (p : MahlerStokes.RegularBoundaryPatch (d+1) (Ψ ⁻¹' U) (fun x => tau f (Ψ x)))
    {R : ℝ} (hR : 0 < R) {y : Fin d → ℝ} (hy : y ∈ p.faceDomain R) (k : ℕ) :
    MahlerStokes.pullbackForm (p.faceParam R) (sourceCoordinateForm Ψ (logTau f) k) y =
      (R⁻¹)^(k+1) •
        MahlerStokes.pullbackForm (p.faceParam R) (sourceCoordinateForm Ψ (energy f) k) y := by
  have hd := Ψ.hasFDerivAt.comp y
    ((p.contDiffAt_faceParam R hy).differentiableAt (by norm_num)).hasFDerivAt
  change HasFDerivAt (fun z => Ψ (p.faceParam R z)) _ y at hd
  have hs := sourceBoundaryForm_regular_face h Ψ p hR hy k
  rw [hd.fderiv] at hs
  ext v
  have he := congrArg (fun a => (a (fun s => v (sourceBoundarySlots k s))).re) hs
  simpa only [MahlerStokes.pullbackForm, sourceCoordinateForm, sourceRealBoundaryForm_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousLinearMap.comp_apply, Function.comp_def, continuousSourceBoundaryForm_apply, ContinuousLinearMap.coe_coe,
    AlternatingMap.compLinearMap_apply, AlternatingMap.smul_apply, ← Complex.ofReal_inv,
    ← Complex.ofReal_pow, Complex.real_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using he

end
end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SourceRawOrientation -/
section
namespace OAI

open ContinuousAlternatingMap
namespace Mahler
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma rawPrefix_firstJet [FiniteDimensional ℝ E] (A : E →L[ℝ] E →L[ℝ] ℂ) :
    (rawPrefix (rawCovectorVariation (rawLinearJet A))).domDomCongr
      (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2) = rawFirstJet A := by
  ext v
  rfl

omit [FiniteDimensional ℝ E] in
lemma rawProduct_reindex_left [FiniteDimensional ℝ E] {ι κ ι' : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ι']
    (a : MultilinearMap (RingHom.id ℝ) (fun _ : ι => E) ℂ)
    (b : MultilinearMap (RingHom.id ℝ) (fun _ : κ => E) ℂ) (e : ι ≃ ι') :
    (rawProduct a b).domDomCongr (Equiv.sumCongr e (Equiv.refl κ)) =
      rawProduct (a.domDomCongr e) b := by
  ext v
  rfl

lemma rawMain_firstJet (A : E →L[ℝ] E →L[ℝ] ℂ) (k : ℕ) :
    (wedge (rawPrefix (rawCovectorVariation (rawLinearJet A))).alternatization
      (wedgePower (rawFirstJet A).alternatization k)).domDomCongr
      (Equiv.sumCongr (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
        (Equiv.refl (WedgePowerSlots k))) =
    wedgePower (rawFirstJet A).alternatization (k+1) := by
  rw [← rawPower_alternatization, ← rawProduct_alternatization,
    ← raw_alternatization_reindex, rawProduct_reindex_left, rawPrefix_firstJet,
    rawProduct_alternatization, rawPower_alternatization]
  rfl

/-- Explicit order of the differentiated top form: first the two slots
created from derivative and one-form, then all existing interleaved pairs. -/
def sourceTopSlots (k : ℕ) : WedgePowerSlots (k+1) ≃ Fin ((2*k+1)+1) :=
  ((Equiv.sumCongr (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
      (Equiv.refl (WedgePowerSlots k))).symm.trans
    (Equiv.sumAssoc (Fin 1) (Fin 1) (WedgePowerSlots k))).trans
      ((Equiv.sumCongr (Equiv.refl (Fin 1)) (sourceBoundarySlots k)).trans
        (rawFrontFin (2*k+1)))

end
end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SourceCoordinateMeasure -/
section

end

/- Upstream module: OAI.Analysis.Mahler.SourceTopCoordinates -/
section
namespace OAI

namespace Mahler
noncomputable section

/-- The calculated top-slot order is the positive
interleaved real/imaginary order. -/
theorem sourceTopSlots_interleaved (k : ℕ) (s : WedgePowerSlots (k+1)) :
    (sourceTopSlots k s).val = (finProdFinEquiv (pairSlotEquiv (k+1) s)).val := by
  cases s with
  | inl b => fin_cases b <;> rfl
  | inr s =>
    change 1 + (1 + ((pairSlotEquiv k s).2.val + 2 * (pairSlotEquiv k s).1.val)) =
      (pairSlotEquiv k s).2.val + 2 * ((pairSlotEquiv k s).1.val + 1)
    omega

def coordinateCast {a b : ℕ} (h : a = b) : (Fin a → ℝ) ≃L[ℝ] (Fin b → ℝ) := by
  subst b
  exact ContinuousLinearEquiv.refl ℝ _

lemma coordinateCast_basis {a b : ℕ} (h : a = b) (i : Fin a) :
    coordinateCast h (MahlerStokes.coordinateBasis a i) =
      MahlerStokes.coordinateBasis b (finCongr h i) := by
  subst b
  rfl

def sourceCoordinates (k : ℕ) : (Fin ((2*k+1)+1) → ℝ) ≃L[ℝ] ComplexEuclidean (k+1) :=
  (coordinateCast (show (2*k+1)+1 = (k+1)*2 by omega)).trans
    (MahlerStokes.complexCoordinates (k+1))

/-- No unproved orientation factor remains in the coordinate frame. -/
theorem sourceCoordinates_top_basis (k : ℕ) (s : WedgePowerSlots (k+1)) :
    sourceCoordinates k (MahlerStokes.coordinateBasis ((2*k+1)+1) (sourceTopSlots k s)) =
      interleavedBasis s := by
  change MahlerStokes.complexCoordinates (k+1)
    (coordinateCast _ (MahlerStokes.coordinateBasis _ (sourceTopSlots k s))) = _
  rw [coordinateCast_basis]
  have hi : finCongr (show (2*k+1)+1 = (k+1)*2 by omega) (sourceTopSlots k s) =
      finProdFinEquiv (pairSlotEquiv (k+1) s) :=
    Fin.ext (sourceTopSlots_interleaved k s)
  rw [hi]
  exact complexCoordinates_wedge_basis s

end
end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SourceFluxCoordinates -/
section
namespace OAI

noncomputable section
open Set Metric MeasureTheory
namespace Mahler

lemma powerFinEquiv_interleaved (k : ℕ) (s : WedgePowerSlots k) :
    (powerFinEquiv k s).val = (finProdFinEquiv (pairSlotEquiv k s)).val := by
  induction k with
  | zero => exact Fin.elim0 s
  | succ k ih =>
    cases s with
    | inl b => fin_cases b <;> rfl
    | inr s =>
      change 2 + (powerFinEquiv k s).val =
        (pairSlotEquiv k s).2.val + 2 * ((pairSlotEquiv k s).1.val + 1)
      rw [ih]
      change 2 + ((pairSlotEquiv k s).2.val + 2 * (pairSlotEquiv k s).1.val) = _
      omega

lemma sourceBoundarySlots_eq_boundaryFinEquiv (k : ℕ) :
    sourceBoundarySlots k = boundaryFinEquiv k := by
  ext s
  cases s with
  | inl i => rfl
  | inr s =>
    change 1 + (finProdFinEquiv (pairSlotEquiv k s)).val = 1 + (powerFinEquiv k s).val
    rw [powerFinEquiv_interleaved]

lemma sourceTopSlots_eq_ambientFinEquiv (k : ℕ) :
    sourceTopSlots k = ambientFinEquiv k := by
  ext s
  exact (sourceTopSlots_interleaved k s).trans (powerFinEquiv_interleaved (k+1) s).symm

/-- Coordinate Stokes and cofactor sphere integration use the
positive interleaved coordinate map, including the ambient degree cast. -/
theorem sourceCoordinates_eq_fluxCoordinates (k : ℕ) :
    sourceCoordinates k = fluxCoordinates k := by
  apply ContinuousLinearEquiv.toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun ℝ (Fin ((2*k+1)+1))).ext
  intro i
  obtain ⟨s, rfl⟩ := (sourceTopSlots k).surjective i
  simp only [Pi.basisFun_apply]
  change sourceCoordinates k (MahlerStokes.coordinateBasis _ (sourceTopSlots k s)) =
    fluxCoordinates k (MahlerStokes.coordinateBasis _ (sourceTopSlots k s))
  rw [sourceCoordinates_top_basis, fluxCoordinates_basis,
    sourceTopSlots_eq_ambientFinEquiv, sphereFrame_interleaved]

/-- The bundled complex form, with its specified boundary slot order. -/
def sourceFluxForm {k : ℕ} (u : ComplexEuclidean (k+1) → ℂ)
    (x : ComplexEuclidean (k+1)) :
    ComplexEuclidean (k+1) [⋀^Fin (2*k+1)]→L[ℝ] ℂ :=
  sourceReindex (sourceBoundarySlots k) (continuousSourceBoundaryForm u k x)

lemma sourceCoordinateForm_eq_fluxPullback {k : ℕ} (u : ComplexEuclidean (k+1) → ℂ) :
    sourceCoordinateForm (sourceCoordinates k) u k = fluxPullback (sourceFluxForm u) := by
  rw [sourceCoordinates_eq_fluxCoordinates]
  rfl

lemma sourceFluxForm_toAlternatingMap {k : ℕ} (u : ComplexEuclidean (k+1) → ℂ)
    (x : ComplexEuclidean (k+1)) :
    (sourceFluxForm u x).toAlternatingMap = boundaryFormFin (dcLinear u) x := by
  change (continuousSourceBoundaryForm u k x).toAlternatingMap.domDomCongr
    (sourceBoundarySlots k) = _
  rw [continuousSourceBoundaryForm_eq, sourceBoundarySlots_eq_boundaryFinEquiv]
  rfl

lemma contDiffAt_sourceFluxForm {k : ℕ} {u : ComplexEuclidean (k+1) → ℂ}
    {x : ComplexEuclidean (k+1)} (hu : ContDiffAt ℝ 3 u x) :
    ContDiffAt ℝ 1 (sourceFluxForm u) x :=
  (sourceReindexCLM (E := ComplexEuclidean (k+1)) (sourceBoundarySlots k)).contDiff.contDiffAt.comp x
    (contDiffAt_sourceBoundaryForm hu k)

end Mahler

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SourceRadiusFlux -/
section
namespace OAI

noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology
namespace Mahler

lemma continuousOn_sourceFluxForm_sphere {k : ℕ} {u : ComplexEuclidean (k+1) → ℂ}
    {r : ℝ} (hu : ∀ z ∈ sphere (0 : ComplexEuclidean (k+1)) r, ContDiffAt ℝ 3 u z) :
    ContinuousOn (sourceFluxForm u) (sphere 0 r) :=
  fun z hz => (contDiffAt_sourceFluxForm (hu z hz)).continuousAt.continuousWithinAt

set_option maxHeartbeats 3200000 in
/-- Positive dilation of the coordinate integral uses the tangential degree
2k+1, with no change in the outward orientation. -/
theorem sphereFlux_pos_eq_coordinateFlux {k : ℕ} {r : ℝ} (hr : 0 < r)
    (B : ComplexEuclidean (k+1) → ComplexEuclidean (k+1) [⋀^Fin (2*k+1)]→L[ℝ] ℂ)
    (hB : ContinuousOn B (sphere 0 r)) :
    MahlerStokes.sphereFlux r (fluxPullback B) =
      r^(2*k+1) * sphereFlux k (fun x => (B (r • x)).toAlternatingMap) := by
  have hscale : Continuous (fun x : ComplexEuclidean (k+1) => r • x) :=
    continuous_const_smul r
  have hmap : MapsTo (fun x : ComplexEuclidean (k+1) => r • x) (sphere 0 1) (sphere 0 r) := by
    intro x hx
    have hx' : ‖x‖ = 1 := by simpa using hx
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hx']
  have hc : ContinuousOn (fun x => B (r • x)) (sphere 0 1) := by
    exact hB.comp hscale.continuousOn hmap
  let scaled (x : ComplexEuclidean (k+1)) := B (r • x)
  have hcoord :
      (fun x : Fin ((2*k+1)+1) → ℝ => fluxPullback B (r • x)) = fluxPullback scaled := by
    funext x
    simp only [fluxPullback, scaled, map_smul]
  calc
    MahlerStokes.sphereFlux r (fluxPullback B) =
        r^(2*k+1) * MahlerStokes.sphereFlux 1 (fun x => fluxPullback B (r • x)) :=
      MahlerStokes.sphereFlux_pos_scale (n := 2*k+1) hr (fluxPullback B)
    _ = r^(2*k+1) * MahlerStokes.sphereFlux 1 (fluxPullback scaled) := by rw [hcoord]
    _ = r^(2*k+1) * sphereFlux k (fun x => (B (r • x)).toAlternatingMap) :=
      congrArg (fun t : ℝ => r^(2*k+1) * t) (sphereFlux_eq_coordinateFlux scaled hc).symm

/-- The coordinate Stokes flux equals the real part of the
radius-sphere area integral. C3 is required only at the radius sphere. -/
theorem sourceCoordinateFlux_eq_radiusSphereFlux {k : ℕ}
    {u : ComplexEuclidean (k+1) → ℂ} {r : ℝ} (hr : 0 < r)
    (hu : ∀ z ∈ sphere (0 : ComplexEuclidean (k+1)) r, ContDiffAt ℝ 3 u z) :
    MahlerStokes.sphereFlux r (sourceCoordinateForm (sourceCoordinates k) u k) =
      (radiusSphereFlux k u r).re := by
  rw [sourceCoordinateForm_eq_fluxPullback,
    sphereFlux_pos_eq_coordinateFlux hr _ (continuousOn_sourceFluxForm_sphere hu)]
  simp only [sourceFluxForm_toAlternatingMap]
  have hu2 : ∀ z : sphere (0 : ComplexEuclidean (k+1)) r,
      ContDiffAt ℝ 2 u (z : ComplexEuclidean (k+1)) :=
    fun z => (hu z z.property).of_le (by norm_num)
  have hsmall := radiusSphereFlux_eq_small (k := k) (u := u) r hr hu2
  conv_rhs => rw [hsmall]
  let : IsFiniteMeasure (sphereArea (k+1)) := by unfold sphereArea; infer_instance
  let : CompactSpace (sphere (0 : ComplexEuclidean (k+1)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hc : Continuous (fun z : sphere (0 : ComplexEuclidean (k+1)) 1 =>
      sphereDensity k z (boundaryForm u k (r • (z : ComplexEuclidean (k+1))))) := by
    convert (continuous_radiusFluxDensity (k := k) (u := u) r hu2).comp
      (continuous_sphereDilation (n := k+1) r hr) using 1
    funext z
    simp [sphereDilation, smul_smul, hr.ne']
  have hi : Integrable (fun z : sphere (0 : ComplexEuclidean (k+1)) 1 =>
      sphereDensity k z (boundaryForm u k (r • (z : ComplexEuclidean (k+1)))))
      (sphereArea (k+1)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold smallSphereFlux
  rw [integral_const_mul]
  have hp : (r : ℂ)^(2*k+1) = ((r^(2*k+1) : ℝ) : ℂ) := by simp
  rw [hp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  have hre := integral_re hi
  simp only [RCLike.re_eq_complex_re] at hre
  rw [← hre]
  unfold sphereFlux
  apply integral_congr_ae
  filter_upwards [] with z
  have hz : ‖(z : ComplexEuclidean (k+1))‖ = 1 := by simp
  exact congrArg Complex.re (sphereDensity_eq_orientedDensity hz
    (boundaryForm u k (r • (z : ComplexEuclidean (k+1))))).symm

/-- The mass hypotheses supply every regularity premise. Only the
positive radius and inclusion of its sphere in the source domain remain. -/
theorem MassHypotheses.sourceCoordinateFlux_eq_radiusSphereFlux {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+1))} {f : Fin N → ComplexEuclidean (k+1) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+1)) ℂ} (h : MassHypotheses (k+1) N m U f G)
    {r : ℝ} (hr : 0 < r) (hSU : sphere (0 : ComplexEuclidean (k+1)) r ⊆ U) :
    MahlerStokes.sphereFlux r (sourceCoordinateForm (sourceCoordinates k) (logTau f) k) =
      (radiusSphereFlux k (logTau f) r).re := by
  apply Mahler.sourceCoordinateFlux_eq_radiusSphereFlux hr
  intro z hz
  apply h.contDiffAt_logTau (hSU hz) _ 3
  intro he
  have hn : ‖z‖ = r := by simpa using hz
  simp [he] at hn
  linarith

/-- The coordinate small-sphere limit, with no flux-bridge premise. -/
theorem MassHypotheses.sourceCoordinateFlux_limit {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+1))} {f : Fin N → ComplexEuclidean (k+1) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+1)) ℂ} (h : MassHypotheses (k+1) N m U f G) :
    Tendsto (fun r => MahlerStokes.sphereFlux r
      (sourceCoordinateForm (sourceCoordinates k) (logTau f) k))
      (𝓝[>] 0) (𝓝 (homogeneousSphereFlux k N G)) := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp h.open_domain 0 h.zero_mem
  apply h.small_sphere_real_flux_limit.congr'
  filter_upwards [self_mem_nhdsWithin, (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ) : Iio δ ∈ 𝓝[>] (0 : ℝ))] with r hr hrδ
  symm
  apply h.sourceCoordinateFlux_eq_radiusSphereFlux hr
  intro z hz
  apply hδU
  have hn : ‖z‖ = r := by simpa using hz
  simpa [mem_ball, dist_zero_right, hn] using hrδ

end Mahler

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SourceFullExterior -/
section
namespace OAI

open ContinuousAlternatingMap Filter
open scoped Topology
namespace Mahler
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

def sourceComplexBoundaryForm (u : E → ℂ) (k : ℕ) (x : E) : E [⋀^Fin (2*k+1)]→L[ℝ] ℂ :=
  sourceReindex (sourceBoundarySlots k) (continuousSourceBoundaryForm u k x)

omit [FiniteDimensional ℝ E] in
lemma contDiffAt_dcLinear_source [FiniteDimensional ℝ E] {u : E → ℂ} {x : E}
    (hu : ContDiffAt ℝ 3 u x) : ContDiffAt ℝ 2 (dcLinear u) x := by
  have hd : ContDiffAt ℝ 2 (fderiv ℝ u) x := hu.fderiv_right (by norm_num)
  exact (((-1/4 : ℂ) • (ContinuousLinearMap.compL ℝ E E ℂ).flip complexStructure).contDiff.contDiffAt.comp x hd)

lemma sourceComplexBoundaryForm_raw {u : E → ℂ} {y : E}
    (ha : DifferentiableAt ℝ (dcLinear u) y) (k : ℕ) :
    (sourceComplexBoundaryForm u k y).toAlternatingMap =
      (rawBoundary (dcLinear u y).toLinearMap (rawFirstJet (fderiv ℝ (dcLinear u) y)) k).alternatization.domDomCongr
        (sourceBoundarySlots k) := by
  rw [rawBoundary_alternatization, rawFirstJet_alternatization ha]
  change (wedge _ _).domDomCongr _ = _
  rw [continuousWedgePower_toAlternatingMap]
  rfl

/-- The exterior derivative identity in every degree.
C3 of the potential supplies all product rules and the symmetric second
jet of dc; neither closedness nor a Stokes identity is assumed. -/
theorem extDeriv_sourceComplexBoundaryForm {u : E → ℂ} {x : E}
    (hu : ContDiffAt ℝ 3 u x) (k : ℕ) :
    (extDeriv (sourceComplexBoundaryForm u k) x).toAlternatingMap =
      (wedgePower (extDeriv (oneForm (dcLinear u)) x).toAlternatingMap (k+1)).domDomCongr
        (sourceTopSlots k) := by
  have ha := contDiffAt_dcLinear_source hu
  have hω : DifferentiableAt ℝ (sourceComplexBoundaryForm u k) x :=
    ((sourceReindexCLM (E := E) (sourceBoundarySlots k)).contDiff.contDiffAt.comp x
      (contDiffAt_sourceBoundaryForm hu k)).differentiableAt one_ne_zero
  have heq : ∀ᶠ y in 𝓝 x, (sourceComplexBoundaryForm u k y).toAlternatingMap =
      (rawBoundary (dcLinear u y).toLinearMap (rawFirstJet (fderiv ℝ (dcLinear u) y)) k).alternatization.domDomCongr
        (sourceBoundarySlots k) :=
    (ha.eventually (by norm_num)).mono (fun y hy => sourceComplexBoundaryForm_raw
      (hy.differentiableAt (by norm_num)) k)
  have hd := extDeriv_of_reindexed_raw (sourceBoundarySlots k) hω heq
    (rawBoundary_hasRawFDerivAt ha k)
  rw [rawBoundaryVariation_closed _ _ _ _ (rawSecondJet_closed ha) k] at hd
  calc
    (extDeriv (sourceComplexBoundaryForm u k) x).toAlternatingMap = _ := hd
    _ = (wedgePower (rawFirstJet (fderiv ℝ (dcLinear u) x)).alternatization (k+1)).domDomCongr
        (sourceTopSlots k) := by
      let reindexPair := Equiv.sumCongr (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
        (Equiv.refl (WedgePowerSlots k))
      have slots : reindexPair.trans (sourceTopSlots k) =
          (Equiv.sumAssoc (Fin 1) (Fin 1) (WedgePowerSlots k)).trans
            ((Equiv.sumCongr (Equiv.refl (Fin 1)) (sourceBoundarySlots k)).trans
              (rawFrontFin (2*k+1))) := by
        ext index
        simp only [sourceTopSlots, Equiv.trans_apply, reindexPair,
          Equiv.symm_apply_apply]
      let baseForm := wedge
        (rawPrefix (rawCovectorVariation (rawLinearJet (fderiv ℝ (dcLinear u) x)))).alternatization
        (wedgePower (rawFirstJet (fderiv ℝ (dcLinear u) x)).alternatization k)
      exact (congrArg (fun equivalence => baseForm.domDomCongr equivalence) slots.symm).trans
        (congrArg (fun form : E [⋀^WedgePowerSlots (k+1)]→ₗ[ℝ] ℂ =>
          form.domDomCongr (sourceTopSlots k))
          (rawMain_firstJet (fderiv ℝ (dcLinear u) x) k))
    _ = _ := by rw [rawFirstJet_alternatization (ha.differentiableAt (by norm_num))]

end
end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SourceRealExterior -/
section
namespace OAI

open ContinuousAlternatingMap
namespace Mahler
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Taking the real part commutes with the actual exterior derivative. -/
theorem extDeriv_realPart {n : ℕ} {ω : E → E [⋀^Fin n]→L[ℝ] ℂ} {x : E}
    (hω : DifferentiableAt ℝ ω x) :
    extDeriv (fun y => Complex.reCLM.compContinuousAlternatingMap (ω y)) x =
      Complex.reCLM.compContinuousAlternatingMap (extDeriv ω x) := by
  have hr : DifferentiableAt ℝ (fun y => Complex.reCLM.compContinuousAlternatingMap (ω y)) x :=
    (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℝ (Fin n)
      Complex.reCLM).differentiableAt.comp x hω
  ext v
  rw [extDeriv_apply hr]
  change _ = Complex.reCLM (extDeriv ω x v)
  rw [extDeriv_apply hω, _root_.map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [map_zsmul]
  congr 1
  have hd := Complex.reCLM.hasFDerivAt.comp x
    (hω.hasFDerivAt.continuousAlternatingMap_apply_const (p.removeNth v))
  rw [fderiv_continuousAlternatingMap_apply_const hω]
  exact congrArg (fun L : E →L[ℝ] ℝ => L (v p)) hd.fderiv

variable [FiniteDimensional ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

theorem extDeriv_sourceRealBoundaryForm {u : E → ℂ} {x : E}
    (hu : ContDiffAt ℝ 3 u x) (k : ℕ) (v : Fin ((2*k+1)+1) → E) :
    extDeriv (sourceRealBoundaryForm u k) x v =
      (wedgePower (extDeriv (oneForm (dcLinear u)) x).toAlternatingMap (k+1)
        (fun s => v (sourceTopSlots k s))).re := by
  have hω : DifferentiableAt ℝ (sourceComplexBoundaryForm u k) x :=
    ((sourceReindexCLM (E := E) (sourceBoundarySlots k)).contDiff.contDiffAt.comp x
      (contDiffAt_sourceBoundaryForm hu k)).differentiableAt one_ne_zero
  change extDeriv (fun y => Complex.reCLM.compContinuousAlternatingMap
    (sourceComplexBoundaryForm u k y)) x v = _
  rw [extDeriv_realPart hω]
  exact congrArg (fun a => (a v).re) (extDeriv_sourceComplexBoundaryForm hu k)

end
end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SourceCoordinateExterior -/
section
namespace OAI

open ContinuousAlternatingMap
namespace Mahler
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

theorem extDeriv_sourceCoordinateForm {d : ℕ}
    (Ψ : (Fin d → ℝ) ≃L[ℝ] E) {u : E → ℂ} {x : Fin d → ℝ}
    (hu : ContDiffAt ℝ 3 u (Ψ x)) (k : ℕ) (v : Fin ((2*k+1)+1) → (Fin d → ℝ)) :
    extDeriv (sourceCoordinateForm Ψ u k) x v =
      (wedgePower (extDeriv (oneForm (dcLinear u)) (Ψ x)).toAlternatingMap (k+1)
        (fun s => Ψ (v (sourceTopSlots k s)))).re := by
  have hω := (contDiffAt_sourceRealBoundaryForm hu k).differentiableAt one_ne_zero
  have hp := extDeriv_pullback hω (Ψ.contDiff.contDiffAt : ContDiffAt ℝ 2 Ψ x) (by norm_num)
  have hd (y : Fin d → ℝ) : fderiv ℝ Ψ y = Ψ.toContinuousLinearMap := Ψ.hasFDerivAt.fderiv
  simp only [hd] at hp
  change extDeriv (fun y => (sourceRealBoundaryForm u k (Ψ y)).compContinuousLinearMap
    Ψ.toContinuousLinearMap) x v = _
  rw [hp]
  exact extDeriv_sourceRealBoundaryForm hu k (fun i => Ψ (v i))

variable {k N m : ℕ} {U : Set (ComplexEuclidean (k+1))}
  {f : Fin N → ComplexEuclidean (k+1) → ℂ} {G : Fin N → MvPolynomial (Fin (k+1)) ℂ}

theorem MassHypotheses.coordinate_energy_extDeriv (h : MassHypotheses (k+1) N m U f G)
    {x : Fin ((2*k+1)+1) → ℝ} (hx : sourceCoordinates k x ∈ U) :
    extDeriv (sourceCoordinateForm (sourceCoordinates k) (energy f) k) x
      (MahlerStokes.coordinateBasis ((2*k+1)+1)) = massDensity f (sourceCoordinates k x) := by
  rw [extDeriv_sourceCoordinateForm _ (h.contDiffAt_energy hx 3)]
  simp only [sourceCoordinates_top_basis]
  exact (h.massDensity_eq_topForm hx).symm

/-- The punctured Stokes integrand is nonnegative, using
the nonnegative logarithmic complex Hessian in the positive frame. -/
theorem MassHypotheses.coordinate_log_extDeriv_nonneg (h : MassHypotheses (k+1) N m U f G)
    {x : Fin ((2*k+1)+1) → ℝ} (hx : sourceCoordinates k x ∈ U) (hne : x ≠ 0) :
    0 ≤ extDeriv (sourceCoordinateForm (sourceCoordinates k) (logTau f) k) x
      (MahlerStokes.coordinateBasis ((2*k+1)+1)) := by
  have hz : sourceCoordinates k x ≠ 0 := by
    intro he
    apply hne
    exact (sourceCoordinates k).injective (by simpa using he)
  rw [extDeriv_sourceCoordinateForm _ (h.contDiffAt_logTau hx hz 3)]
  simp only [sourceCoordinates_top_basis]
  simpa only [complexCoordinates_wedge_basis] using source_log_top_coefficient_nonneg h hx hz

end
end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SourceCanonicalMeasure -/
section
namespace OAI

open MeasureTheory Set
namespace Mahler
noncomputable section

lemma measurePreserving_coordinateCast {a b : ℕ} (h : a = b) :
    MeasurePreserving (coordinateCast h) volume volume := by
  subst b
  exact MeasurePreserving.id _

lemma measurePreserving_sourceCoordinates (k : ℕ) :
    MeasurePreserving (sourceCoordinates k) volume volume :=
  (MahlerStokes.measurePreserving_complexCoordinates (k+1)).comp
    (measurePreserving_coordinateCast _)

theorem setIntegral_sourceCoordinates (k : ℕ) (S : Set (ComplexEuclidean (k+1)))
    (f : ComplexEuclidean (k+1) → ℝ) :
    (∫ x in (sourceCoordinates k) ⁻¹' S, f (sourceCoordinates k x)) = ∫ z in S, f z :=
  (measurePreserving_sourceCoordinates k).setIntegral_preimage_emb
    (sourceCoordinates k).toHomeomorph.toMeasurableEquiv.measurableEmbedding f S

lemma radiusSq_coordinateCast {a b : ℕ} (h : a = b) (x : Fin a → ℝ) :
    MahlerStokes.radiusSq (coordinateCast h x) = MahlerStokes.radiusSq x := by
  subst b
  rfl

lemma norm_sourceCoordinates_sq (k : ℕ) (x : Fin ((2*k+1)+1) → ℝ) :
    ‖sourceCoordinates k x‖^2 = MahlerStokes.radiusSq x := by
  change ‖MahlerStokes.complexCoordinates (k+1) (coordinateCast _ x)‖^2 = _
  rw [MahlerStokes.norm_complexCoordinates_sq, radiusSq_coordinateCast]

end
end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SourceStokes -/
section
namespace OAI

open Set Filter MeasureTheory ContinuousAlternatingMap MahlerStokes
open scoped Topology Manifold

namespace Mahler
noncomputable section
variable {n N m : ℕ} {U : Set (ComplexEuclidean n)}
  {f : Fin N → ComplexEuclidean n → ℂ} {G : Fin N → MvPolynomial (Fin n) ℂ}

theorem MassHypotheses.contDiffAt_tau (h : MassHypotheses n N m U f G)
    {x : ComplexEuclidean n} (hx : x ∈ U) (r : ℕ) : ContDiffAt ℝ r (tau f) x := by
  have he : (fun z => (energy f z).re) = tau f := by
    funext z; simp only [energy_eq_tau, Complex.ofReal_re]
  rw [← he]
  exact Complex.reCLM.contDiff.contDiffAt.comp x (h.contDiffAt_energy hx r)

theorem MassHypotheses.contDiffOn_coordinateTau (h : MassHypotheses n N m U f G)
    {d : ℕ} (Ψ : (Fin d → ℝ) ≃L[ℝ] ComplexEuclidean n) (r : ℕ) :
    ContDiffOn ℝ r (fun x => tau f (Ψ x)) (Ψ ⁻¹' U) := by
  intro x hx
  exact ((h.contDiffAt_tau hx r).comp x Ψ.contDiff.contDiffAt).contDiffWithinAt

lemma source_sublevel_preimage {d : ℕ} (Ψ : (Fin d → ℝ) ≃L[ℝ] ComplexEuclidean n) (R : ℝ) :
    regularSublevel (Ψ ⁻¹' U) (fun x => tau f (Ψ x)) R =
      Ψ ⁻¹' (U ∩ {x | tau f x < R}) := rfl

theorem MassHypotheses.coordinate_compact_sublevels (h : MassHypotheses n N m U f G)
    {d : ℕ} (Ψ : (Fin d → ℝ) ≃L[ℝ] ComplexEuclidean n)
    {R : ℝ} (hR : 0 < R) (hR1 : R < 1) :
    IsCompact (closure (regularSublevel (Ψ ⁻¹' U) (fun x => tau f (Ψ x)) R)) ∧
      closure (regularSublevel (Ψ ⁻¹' U) (fun x => tau f (Ψ x)) R) ⊆ Ψ ⁻¹' U := by
  have he : closure (Ψ ⁻¹' (U ∩ {x | tau f x < R})) =
      Ψ ⁻¹' closure (U ∩ {x | tau f x < R}) :=
    (Ψ.toHomeomorph.preimage_closure (U ∩ {x | tau f x < R})).symm
  rw [source_sublevel_preimage, he]
  obtain ⟨hc, hs⟩ := h.compact_sublevels R hR hR1
  exact ⟨Ψ.toHomeomorph.isCompact_preimage.mpr hc, preimage_mono hs⟩

theorem MassHypotheses.coordinate_regular (h : MassHypotheses n N m U f G)
    {d : ℕ} (Ψ : (Fin d → ℝ) ≃L[ℝ] ComplexEuclidean n) {R : ℝ}
    (hreg : ∀ x ∈ U, tau f x = R → fderiv ℝ (tau f) x ≠ 0) :
    ∀ x ∈ Ψ ⁻¹' U, tau f (Ψ x) = R → fderiv ℝ (fun y => tau f (Ψ y)) x ≠ 0 := by
  intro x hx he hz
  have hd := ((h.contDiffAt_tau hx 1).differentiableAt (by norm_num)).hasFDerivAt.comp x Ψ.hasFDerivAt
  change HasFDerivAt (fun y => tau f (Ψ y)) _ x at hd
  rw [hd.fderiv] at hz
  apply hreg (Ψ x) hx he
  ext v
  have hv := congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ => L (Ψ.symm v)) hz
  simpa using hv

/-- A single regular-level atlas and partition yield
Stokes identities for both coordinate forms. The punctured identity holds for every
admissible inner radius with that same outer representation. No differential
identity or positivity is a premise. Identification of the
integrands with top wedge powers is not asserted here. -/
theorem exists_source_stokes_partition (h : MassHypotheses n N m U f G) (k : ℕ)
    (Ψ : (Fin ((2*k+1)+1) → ℝ) ≃L[ℝ] ComplexEuclidean n)
    {R : ℝ} (hR : 0 < R) (hR1 : R < 1)
    (hreg : ∀ x ∈ U, tau f x = R → fderiv ℝ (tau f) x ≠ 0) :
    ∃ (a : RegularBoundaryAtlas ((2*k+1)+1) (Ψ ⁻¹' U) (fun x => tau f (Ψ x))
        (frontier (regularSublevel (Ψ ⁻¹' U) (fun x => tau f (Ψ x)) R)))
      (W : Set (Fin ((2*k+1)+1) → ℝ))
      (ρ : SmoothPartitionOfUnity (Option a.Index) 𝓘(ℝ, Fin ((2*k+1)+1) → ℝ)
        (Fin ((2*k+1)+1) → ℝ) (closure W)),
      IsOpen W ∧ closure (regularSublevel (Ψ ⁻¹' U) (fun x => tau f (Ψ x)) R) ⊆ W ∧
      (∀ i, HasCompactSupport (ρ i)) ∧ ρ.IsSubordinate (sublevelPatchDomain a) ∧
      (∀ x ∈ W, ∑ i, ρ i x = 1) ∧
      (∫ x in regularSublevel (Ψ ⁻¹' U) (fun x => tau f (Ψ x)) R,
        extDeriv (sourceCoordinateForm Ψ (energy f) k) x (coordinateBasis ((2*k+1)+1))) =
        (∑ i : a.Index, chartBoundaryFlux (a.patch i).chart (a.patch i).coordinate R
          (fun z => ρ (some i) z • sourceCoordinateForm Ψ (energy f) k z)) ∧
      (∀ r : ℝ, 0 < r →
        coordClosedBall ((2*k+1)+1) r ⊆ regularSublevel (Ψ ⁻¹' U) (fun x => tau f (Ψ x)) R →
        (∑ i : a.Index, chartBoundaryFlux (a.patch i).chart (a.patch i).coordinate R
          (fun z => ρ (some i) z • sourceCoordinateForm Ψ (logTau f) k z)) -
            MahlerStokes.sphereFlux r (sourceCoordinateForm Ψ (logTau f) k) =
          ∫ x in regularSublevel (Ψ ⁻¹' U) (fun x => tau f (Ψ x)) R \ coordClosedBall ((2*k+1)+1) r,
            extDeriv (sourceCoordinateForm Ψ (logTau f) k) x (coordinateBasis ((2*k+1)+1))) := by
  have ho : IsOpen (Ψ ⁻¹' U) := h.open_domain.preimage Ψ.continuous
  have hg := h.contDiffOn_coordinateTau Ψ 2
  obtain ⟨hc, hcl⟩ := h.coordinate_compact_sublevels Ψ hR hR1
  obtain ⟨a⟩ := exists_sublevelBoundaryAtlas ho hg hc hcl (h.coordinate_regular Ψ hreg)
  obtain ⟨W, ρ, hWo, hCW, _, hρsub, hρc, hsum⟩ :=
    exists_sublevel_partition ho hg.continuousOn hc a
  refine ⟨a, W, ρ, hWo, hCW, hρc, hρsub, hsum, ?_, ?_⟩
  · exact integral_extDeriv_regular_partition ho hg.continuousOn a ρ hWo hCW hρc hρsub hsum
      (sourceCoordinateForm Ψ (energy f) k) (h.contDiffOn_coordinateEnergy Ψ k)
  · intro r hr hB
    exact punctured_sublevel_stokes_of_partition ho hg.continuousOn hc hcl hr hB
      a ρ hWo hCW hρc hρsub hsum (sourceCoordinateForm Ψ (logTau f) k)
      (h.contDiffOn_coordinateLog Ψ k)

end
end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SourceBoundaryIntegral -/
section
namespace OAI

open Set Filter MeasureTheory ContinuousAlternatingMap MahlerStokes
open scoped Topology Manifold

namespace Mahler
noncomputable section
variable {n N m : ℕ} {U : Set (ComplexEuclidean n)}
  {f : Fin N → ComplexEuclidean n → ℂ} {G : Fin N → MvPolynomial (Fin n) ℂ}

/-- The R^(-(k+1)) boundary restriction survives the actual oriented chart
integral, including its compact cutoff and its zero extension. -/
theorem chartBoundaryFlux_source_scaling (h : MassHypotheses n N m U f G) (k : ℕ)
    (Ψ : (Fin ((2*k+1)+1) → ℝ) ≃L[ℝ] ComplexEuclidean n)
    (p : RegularBoundaryPatch ((2*k+1)+1) (Ψ ⁻¹' U) (fun x => tau f (Ψ x)))
    {R : ℝ} (hR : 0 < R) (ρ : (Fin ((2*k+1)+1) → ℝ) → ℝ)
    (hρ : tsupport ρ ⊆ p.domain) :
    chartBoundaryFlux p.chart p.coordinate R (fun z => ρ z • sourceCoordinateForm Ψ (logTau f) k z) =
      (R⁻¹)^(k+1) * chartBoundaryFlux p.chart p.coordinate R
        (fun z => ρ z • sourceCoordinateForm Ψ (energy f) k z) := by
  have he (y : Fin (2*k+1) → ℝ) :
      extendedChartForm p.chart (fun z => ρ z • sourceCoordinateForm Ψ (logTau f) k z)
        (p.coordinate.insertNth R y) (p.coordinate.removeNth (coordinateBasis ((2*k+1)+1))) =
      (R⁻¹)^(k+1) * extendedChartForm p.chart
        (fun z => ρ z • sourceCoordinateForm Ψ (energy f) k z)
          (p.coordinate.insertNth R y) (p.coordinate.removeNth (coordinateBasis ((2*k+1)+1))) := by
    by_cases hy : p.coordinate.insertNth R y ∈ p.chart.target
    · by_cases hz : ρ (p.chart.symm (p.coordinate.insertNth R y)) = 0
      · simp [extendedChartForm, hy, pullbackForm, hz]
      · have hdom : p.chart.symm (p.coordinate.insertNth R y) ∈ p.domain :=
          hρ (subset_tsupport ρ hz)
        have hface : y ∈ p.faceDomain R := ⟨hy, hdom⟩
        have hψ : DifferentiableAt ℝ p.chart.symm (coordinateFace p.coordinate R y) :=
          (p.smooth_inverse.contDiffAt (p.chart.open_target.mem_nhds hy)).differentiableAt (by norm_num)
        have hf := congrArg (fun a => a (coordinateBasis (2*k+1)))
          (sourceCoordinateForm_regular_face h Ψ p hR hface k)
        simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hf
        unfold RegularBoundaryPatch.faceParam at hf
        rw [pullback_coordinateFace_coefficient p.coordinate R p.chart.symm _ y hψ,
          pullback_coordinateFace_coefficient p.coordinate R p.chart.symm _ y hψ] at hf
        simp only [pullbackForm, ContinuousAlternatingMap.compContinuousLinearMap_apply] at hf
        simp only [extendedChartForm, indicator_of_mem hy, pullbackForm,
          ContinuousAlternatingMap.compContinuousLinearMap_apply,
          ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        unfold coordinateFace at hf
        rw [hf]
        ring
    · simp [extendedChartForm, hy]
  unfold chartBoundaryFlux
  simp_rw [he]
  rw [integral_const_mul]
  ring

/-- The Stokes identity for coordinate flux forms, with all charts
eliminated from the conclusion. The volume integrands are
exterior derivatives of those forms; equality to Hessian top
powers is not asserted by this theorem. -/
theorem source_punctured_scaled_extDeriv (h : MassHypotheses n N m U f G) (k : ℕ)
    (Ψ : (Fin ((2*k+1)+1) → ℝ) ≃L[ℝ] ComplexEuclidean n)
    {R r : ℝ} (hR : 0 < R) (hR1 : R < 1)
    (hreg : ∀ x ∈ U, tau f x = R → fderiv ℝ (tau f) x ≠ 0)
    (hr : 0 < r)
    (hB : coordClosedBall ((2*k+1)+1) r ⊆ regularSublevel (Ψ ⁻¹' U) (fun x => tau f (Ψ x)) R) :
    (R⁻¹)^(k+1) *
      (∫ x in regularSublevel (Ψ ⁻¹' U) (fun x => tau f (Ψ x)) R,
        extDeriv (sourceCoordinateForm Ψ (energy f) k) x (coordinateBasis ((2*k+1)+1))) -
      MahlerStokes.sphereFlux r (sourceCoordinateForm Ψ (logTau f) k) =
      ∫ x in regularSublevel (Ψ ⁻¹' U) (fun x => tau f (Ψ x)) R \ coordClosedBall ((2*k+1)+1) r,
        extDeriv (sourceCoordinateForm Ψ (logTau f) k) x (coordinateBasis ((2*k+1)+1)) := by
  obtain ⟨a, W, ρ, _, _, _, hρsub, _, hE, hL⟩ :=
    exists_source_stokes_partition h k Ψ hR hR1 hreg
  have hs :
      (∑ i : a.Index, chartBoundaryFlux (a.patch i).chart (a.patch i).coordinate R
        (fun z => ρ (some i) z • sourceCoordinateForm Ψ (logTau f) k z)) =
      (R⁻¹)^(k+1) *
        (∑ i : a.Index, chartBoundaryFlux (a.patch i).chart (a.patch i).coordinate R
          (fun z => ρ (some i) z • sourceCoordinateForm Ψ (energy f) k z)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact chartBoundaryFlux_source_scaling h k Ψ (a.patch i) hR (ρ (some i)) (hρsub (some i))
  have hl := hL r hr hB
  rw [hs, ← hE] at hl
  exact hl

end
end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SourceRegularFlux -/
section
namespace OAI

open ContinuousAlternatingMap MahlerStokes Set MeasureTheory
open scoped Topology
namespace Mahler
noncomputable section
variable {k N m : ℕ} {U : Set (ComplexEuclidean (k+1))}
  {f : Fin N → ComplexEuclidean (k+1) → ℂ} {G : Fin N → MvPolynomial (Fin (k+1)) ℂ}

/-- The punctured Stokes inequality for the coordinate forms,
Hessian mass density, outward inner sphere, and ordinary complex volume.
Only the geometric inclusion of the small closed ball is a premise. -/
theorem source_regular_flux_le_mass (h : MassHypotheses (k+1) N m U f G)
    {R r : ℝ} (hR : 0 < R) (hR1 : R < 1)
    (hreg : ∀ z ∈ U, tau f z = R → fderiv ℝ (tau f) z ≠ 0)
    (hr : 0 < r)
    (hB : coordClosedBall ((2*k+1)+1) r ⊆
      regularSublevel ((sourceCoordinates k) ⁻¹' U) (fun x => tau f (sourceCoordinates k x)) R) :
    MahlerStokes.sphereFlux r (sourceCoordinateForm (sourceCoordinates k) (logTau f) k) ≤
      (R⁻¹)^(k+1) * (∫ z in U ∩ {z | tau f z < R}, massDensity f z) := by
  let D := regularSublevel ((sourceCoordinates k) ⁻¹' U)
    (fun x => tau f (sourceCoordinates k x)) R
  have hD : IsOpen D := isOpen_regularSublevel
    (h.open_domain.preimage (sourceCoordinates k).continuous)
    (h.contDiffOn_coordinateTau (sourceCoordinates k) 1).continuousOn
  have hs := source_punctured_scaled_extDeriv h k (sourceCoordinates k) hR hR1 hreg hr hB
  have hi : (∫ x in D,
      extDeriv (sourceCoordinateForm (sourceCoordinates k) (energy f) k) x
        (coordinateBasis ((2*k+1)+1))) =
      ∫ z in U ∩ {z | tau f z < R}, massDensity f z := by
    calc
      _ = ∫ x in D, massDensity f (sourceCoordinates k x) :=
        setIntegral_congr_fun hD.measurableSet (fun x hx => h.coordinate_energy_extDeriv hx.1)
      _ = _ := setIntegral_sourceCoordinates k (U ∩ {z | tau f z < R}) (massDensity f)
  have hp : 0 ≤ ∫ x in D \ coordClosedBall ((2*k+1)+1) r,
      extDeriv (sourceCoordinateForm (sourceCoordinates k) (logTau f) k) x
        (coordinateBasis ((2*k+1)+1)) := by
    apply integral_nonneg_of_ae
    apply ae_restrict_of_forall_mem (hD.measurableSet.diff (isCompact_coordClosedBall _ _).measurableSet)
    intro x hx
    apply h.coordinate_log_extDeriv_nonneg hx.1.1
    intro hz
    apply hx.2
    subst x
    change radiusSq (0 : Fin ((2*k+1)+1) → ℝ) ≤ r^2
    simpa [radiusSq] using sq_nonneg r
  change (R⁻¹)^(k+1) * (∫ x in D, _) - _ = _ at hs
  rw [hi] at hs
  exact sub_nonneg.mp (hs ▸ hp)

end
end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SourceRegularLimit -/
section
namespace OAI

open Set MeasureTheory Filter MahlerStokes
open scoped Topology
namespace Mahler
noncomputable section
variable {k N m : ℕ} {U : Set (ComplexEuclidean (k+1))}
  {f : Fin N → ComplexEuclidean (k+1) → ℂ} {G : Fin N → MvPolynomial (Fin (k+1)) ℂ}

/-- Small balls really lie in the source sublevel eventually; this is
derived from the isolated zero and local continuity, not assumed. -/
theorem source_eventually_ball_subset_sublevel (h : MassHypotheses (k+1) N m U f G)
    {R : ℝ} (hR : 0 < R) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), coordClosedBall ((2*k+1)+1) r ⊆
      regularSublevel ((sourceCoordinates k) ⁻¹' U) (fun x => tau f (sourceCoordinates k x)) R := by
  have hc : ContinuousOn (tau f) U := fun z hz => (h.contDiffAt_tau hz 0).continuousAt.continuousWithinAt
  have hD : IsOpen (U ∩ {z | tau f z < R}) := hc.isOpen_inter_preimage h.open_domain isOpen_Iio
  have hf0 : ∀ j, f j 0 = 0 := (h.isolated_zero 0 h.zero_mem).2 rfl
  have ht0 : tau f 0 = 0 := by simp [tau, hf0]
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hD 0 ⟨h.zero_mem, by simpa [ht0] using hR⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  intro x hx
  have hs : ‖sourceCoordinates k x‖^2 ≤ r^2 := by
    rw [norm_sourceCoordinates_sq]
    exact hx
  have hn : ‖sourceCoordinates k x‖ < δ :=
    ((sq_le_sq₀ (norm_nonneg _) hr.1.le).mp hs).trans_lt hr.2
  exact hsub (by simpa using hn)

/-- A limit L of outward Stokes sphere flux
gives a regular-level mass bound R^n L.
No Stokes identity, positivity, or ball-inclusion premise remains. -/
theorem source_regular_mass_lower_of_flux_limit (h : MassHypotheses (k+1) N m U f G)
    {R L : ℝ} (hR : 0 < R) (hR1 : R < 1)
    (hreg : ∀ z ∈ U, tau f z = R → fderiv ℝ (tau f) z ≠ 0)
    (hlimit : Tendsto
      (fun r => MahlerStokes.sphereFlux r (sourceCoordinateForm (sourceCoordinates k) (logTau f) k))
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    R^(k+1) * L ≤ ∫ z in U ∩ {z | tau f z < R}, massDensity f z := by
  have hle : L ≤ (R⁻¹)^(k+1) * (∫ z in U ∩ {z | tau f z < R}, massDensity f z) := by
    apply le_of_tendsto hlimit
    filter_upwards [source_eventually_ball_subset_sublevel h hR, self_mem_nhdsWithin] with r hB hr
    exact source_regular_flux_le_mass h hR hR1 hreg hr hB
  have hmul := mul_le_mul_of_nonneg_left hle (pow_nonneg hR.le (k+1))
  simpa only [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hR.ne', one_pow, one_mul] using hmul

end
end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.MassLimit -/
section
namespace OAI

namespace Mahler
open Set MeasureTheory Filter
open scoped Topology ENNReal
variable {n N : ℕ}

noncomputable def massBelow (U : Set (ComplexEuclidean n))
    (f : Fin N → ComplexEuclidean n → ℂ) (R : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in U ∩ {z | tau f z < R}, ENNReal.ofReal (massDensity f z)

lemma massBelow_mono (U : Set (ComplexEuclidean n))
    (f : Fin N → ComplexEuclidean n → ℂ) : Monotone (massBelow U f) := by
  intro R S hRS
  apply lintegral_mono_set
  intro z hz
  exact ⟨hz.1,hz.2.trans_le hRS⟩

lemma massBelow_one (U : Set (ComplexEuclidean n))
    (f : Fin N → ComplexEuclidean n → ℂ) : massBelow U f 1 = massIntegral U f := rfl

/-- Lower bounds on a sublevel sequence tending to one
imply the mass bound, even if the final integral is infinite.
The sublevel bounds are explicit hypotheses. -/
theorem massIntegral_lower_of_sublevels (U : Set (ComplexEuclidean n))
    (f : Fin N → ComplexEuclidean n → ℂ) (m : ℕ) {R : ℕ → ℝ}
    (hR : Tendsto R atTop (𝓝 1)) (hR1 : ∀ k, R k ≤ 1)
    (hbound : ∀ k, ENNReal.ofReal ((R k)^n * (Real.pi * (m : ℝ))^n) ≤ massBelow U f (R k)) :
    ENNReal.ofReal ((Real.pi * (m : ℝ))^n) ≤ massIntegral U f := by
  have hlim : Tendsto (fun k => ENNReal.ofReal ((R k)^n * (Real.pi * (m : ℝ))^n))
      atTop (𝓝 (ENNReal.ofReal ((Real.pi * (m : ℝ))^n))) := by
    simpa only [one_pow,one_mul] using ENNReal.tendsto_ofReal
      ((hR.pow n).mul_const ((Real.pi * (m : ℝ))^n))
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro k
  exact (hbound k).trans ((massBelow_mono U f (hR1 k)).trans_eq (massBelow_one U f))

end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SourceRegularMass -/
section
namespace OAI

open Set MeasureTheory Filter MahlerStokes
open scoped Topology ENNReal
namespace Mahler
noncomputable section
variable {k N m : ℕ} {U : Set (ComplexEuclidean (k+1))}
  {f : Fin N → ComplexEuclidean (k+1) → ℂ} {G : Fin N → MvPolynomial (Fin (k+1)) ℂ}

theorem source_integral_le_massBelow (h : MassHypotheses (k+1) N m U f G) (R : ℝ) :
    ENNReal.ofReal (∫ z in U ∩ {z | tau f z < R}, massDensity f z) ≤ massBelow U f R := by
  let D := U ∩ {z | tau f z < R}
  have hc : ContinuousOn (tau f) U := fun z hz => (h.contDiffAt_tau hz 0).continuousAt.continuousWithinAt
  have hD : IsOpen D := hc.isOpen_inter_preimage h.open_domain isOpen_Iio
  by_cases hi : IntegrableOn (massDensity f) D
  · have hp : 0 ≤ᵐ[volume.restrict D] massDensity f :=
      ae_restrict_of_forall_mem hD.measurableSet (fun z hz => h.massDensity_nonneg hz.1)
    exact le_of_eq (ofReal_integral_eq_lintegral_ofReal hi hp)
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact bot_le

theorem source_regular_massBelow_of_flux_limit (h : MassHypotheses (k+1) N m U f G)
    {R L : ℝ} (hR : 0 < R) (hR1 : R < 1)
    (hreg : ∀ z ∈ U, tau f z = R → fderiv ℝ (tau f) z ≠ 0)
    (hlimit : Tendsto
      (fun r => MahlerStokes.sphereFlux r (sourceCoordinateForm (sourceCoordinates k) (logTau f) k))
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    ENNReal.ofReal (R^(k+1) * L) ≤ massBelow U f R :=
  (ENNReal.ofReal_le_ofReal (source_regular_mass_lower_of_flux_limit h hR hR1 hreg hlimit)).trans
    (source_integral_le_massBelow h R)

end
end Mahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.CompactIntegral -/
section
namespace OAI

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

namespace CompactIntegral

def tube (U : Set (ℂ × ℝ)) : Set ℂ := {z | ∀ t ∈ Icc (0 : ℝ) 1, (z,t) ∈ U}

lemma isOpen_tube {U : Set (ℂ × ℝ)} (hU : IsOpen U) : IsOpen (tube U) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨V,W,hV,hW,hzV,hKW,hVW⟩ := generalized_tube_lemma
    (isCompact_singleton : IsCompact {z}) isCompact_Icc hU (by
      rintro ⟨x,t⟩ ⟨hx,ht⟩
      rcases mem_singleton_iff.mp hx with rfl
      exact hz t ht)
  apply Filter.mem_of_superset (hV.mem_nhds (hzV (mem_singleton z)))
  intro x hx t ht
  exact hVW ⟨hx,hKW ht⟩

variable {E : Type*} [NormedAddCommGroup E] [normedSpaceRealE : NormedSpace ℝ E]

omit normedSpaceRealE in
lemma local_bound [NormedSpace ℝ E] {U : Set (ℂ × ℝ)} (hU : IsOpen U)
    {F : ℂ × ℝ → E} (hF : ContinuousOn F U) {z : ℂ} (hz : z ∈ tube U) :
    ∃ V ∈ 𝓝 z, V ⊆ tube U ∧ ∃ C : ℝ, ∀ x ∈ V, ∀ t ∈ Icc (0 : ℝ) 1, ‖F (x,t)‖ ≤ C := by
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp ((isOpen_tube hU).mem_nhds hz)
  have hsub : closedBall z (r/2) ×ˢ Icc (0 : ℝ) 1 ⊆ U := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact hrV (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith))) t ht
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z (r/2)).prod isCompact_Icc).bddAbove_image
    ((hF.mono hsub).norm)
  refine ⟨ball z (r/2),ball_mem_nhds z (by linarith),?_,C,?_⟩
  · intro x hx
    exact hrV (mem_ball.mpr ((mem_ball.mp hx).trans (by linarith)))
  · intro x hx t ht
    exact hC (mem_image_of_mem _ ⟨mem_closedBall.mpr (mem_ball.mp hx).le,ht⟩)

omit normedSpaceRealE in
lemma integrable_slice [NormedSpace ℝ E] {U : Set (ℂ × ℝ)} {F : ℂ × ℝ → E}
    (hF : ContinuousOn F U) {x : ℂ} (hx : x ∈ tube U) :
    IntegrableOn (fun t => F (x,t)) (Icc (0 : ℝ) 1) := by
  apply ContinuousOn.integrableOn_Icc
  exact hF.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun t ht => hx t ht)

lemma continuousOn_integral {U : Set (ℂ × ℝ)} (hU : IsOpen U)
    {F : ℂ × ℝ → E} (hF : ContinuousOn F U) :
    ContinuousOn (fun x => ∫ t in Icc (0 : ℝ) 1, F (x,t)) (tube U) := by
  intro x hx
  obtain ⟨V,hV,hVU,C,hC⟩ := local_bound hU hF hx
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_of_dominated (bound := fun _ => C)
  · filter_upwards [hV] with y hy
    exact (integrable_slice hF (hVU hy)).aestronglyMeasurable
  · filter_upwards [hV] with y hy
    exact (ae_restrict_mem measurableSet_Icc).mono (fun t ht => hC y hy t ht)
  · exact integrableOn_const (isCompact_Icc.measure_ne_top)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hF.continuousAt (hU.mem_nhds (hx t ht))).comp
      (f := fun y : ℂ => (y,t)) (continuousAt_id.prodMk continuousAt_const)

variable [completeSpaceE : CompleteSpace E]

omit completeSpaceE in
lemma hasFDerivAt_integral [CompleteSpace E] {U : Set (ℂ × ℝ)} (hU : IsOpen U)
    {F : ℂ × ℝ → E} {G : ℂ × ℝ → ℂ →L[ℝ] E}
    (hF : ContinuousOn F U) (hG : ContinuousOn G U)
    (hd : ∀ p ∈ U, HasFDerivAt (fun x => F (x,p.2)) (G p) p.1)
    {x : ℂ} (hx : x ∈ tube U) :
    HasFDerivAt (fun y => ∫ t in Icc (0 : ℝ) 1, F (y,t))
      (∫ t in Icc (0 : ℝ) 1, G (x,t)) x := by
  obtain ⟨V,hV,hVU,C,hC⟩ := local_bound hU hG hx
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := V)
    (bound := fun _ => C) hV
  · filter_upwards [hV] with y hy
    exact (integrable_slice hF (hVU hy)).aestronglyMeasurable
  · exact integrable_slice hF hx
  · exact (integrable_slice hG hx).aestronglyMeasurable
  · exact (ae_restrict_mem measurableSet_Icc).mono (fun t ht y hy => hC y hy t ht)
  · exact integrableOn_const (isCompact_Icc.measure_ne_top)
  · exact (ae_restrict_mem measurableSet_Icc).mono (fun t ht y hy => hd (y,t) (hVU hy t ht))

/-- Integration over a fixed compact interval preserves every finite smoothness order.
The domain consists of the parameters whose whole compact fiber is in U. -/
theorem contDiffOn_integral_nat (n : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {U : Set (ℂ × ℝ)} (hU : IsOpen U)
    {F : ℂ × ℝ → E} (hF : ContDiffOn ℝ n F U) :
    ContDiffOn ℝ n (fun x => ∫ t in Icc (0 : ℝ) 1, F (x,t)) (tube U) := by
  induction n generalizing E with
  | zero => exact contDiffOn_zero.mpr (continuousOn_integral hU hF.continuousOn)
  | succ n ih =>
    let G : ℂ × ℝ → ℂ →L[ℝ] E := fun p =>
      (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)
    have hG : ContDiffOn ℝ n G U :=
      (hF.fderiv_of_isOpen hU (by simp)).clm_comp contDiffOn_const
    have hd : ∀ p ∈ U, HasFDerivAt (fun x => F (x,p.2)) (G p) p.1 := by
      intro p hp
      have hf := (hF.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hp)
      exact hf.hasFDerivAt.comp p.1 ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
    have hI := fun x hx => hasFDerivAt_integral hU hF.continuousOn hG.continuousOn hd (x := x) hx
    rw [show ((n+1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω)+1 by simp,
      contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_tube hU)]
    refine ⟨fun x hx => (hI x hx).differentiableAt.differentiableWithinAt, ?_, ?_⟩
    · simp
    · exact (ih hG).congr (fun x hx => (hI x hx).fderiv)

/-- Full joint C∞ regularity, with no domination assumption. -/
theorem contDiffOn_integral {U : Set (ℂ × ℝ)} (hU : IsOpen U)
    {F : ℂ × ℝ → E} (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in Icc (0 : ℝ) 1, F (x,t)) (tube U) := by
  rw [contDiffOn_infty]
  intro n
  exact contDiffOn_integral_nat n hU (hF.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))

end CompactIntegral

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.PlanarIntegralRegularity -/
section
namespace OAI

namespace SymmetricMahler
open Real Complex Set Filter MeasureTheory
open scoped Topology ContDiff

/-- The fixed-interval parametrization of the entire vertical segment. -/
def segmentPoint (p : ℂ × ℝ) : ℂ := (p.1.re : ℂ) + (p.2 * p.1.im : ℝ) * I

noncomputable def segmentParameterDomain : Set (ℂ × ℝ) := segmentPoint ⁻¹' MahlerConformal.Omega

noncomputable def planarSegmentDomain : Set ℂ := CompactIntegral.tube segmentParameterDomain

lemma contDiff_segmentPoint : ContDiff ℝ ∞ segmentPoint := by
  exact (Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp contDiff_fst)).add
    ((Complex.ofRealCLM.contDiff.comp
      (contDiff_snd.mul (Complex.imCLM.contDiff.comp contDiff_fst))).mul contDiff_const)

lemma isOpen_segmentParameterDomain : IsOpen segmentParameterDomain :=
  MahlerConformal.isOpen_Omega.preimage contDiff_segmentPoint.continuous

lemma isOpen_planarSegmentDomain : IsOpen planarSegmentDomain :=
  CompactIntegral.isOpen_tube isOpen_segmentParameterDomain

/-- The exact original integral under t=s*xi; the equality also holds at xi=0
and for negative xi, using oriented interval integration. -/
theorem planarPrimitive_eq_fixedIntegral (m : ℕ) (u : ℂ) :
    planarPrimitive m u.re u.im =
      u.im * ∫ s in Icc (0 : ℝ) 1, planarDensity m (segmentPoint (u,s)) := by
  have h := intervalIntegral.smul_integral_comp_mul_right
    (fun t : ℝ => planarDensity m ((u.re : ℂ)+(t : ℂ)*I)) (a := 0) (b := 1) u.im
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc] at h
  simpa [planarPrimitive,segmentPoint,smul_eq_mul] using h.symm

/-- The density on the fixed interval is jointly smooth on its actual open domain. -/
lemma contDiffOn_segmentDensity (m : ℕ) :
    ContDiffOn ℝ ∞ (fun p => planarDensity m (segmentPoint p)) segmentParameterDomain := by
  intro p hp
  exact ((contDiffAt_planarDensity m hp).comp p contDiff_segmentPoint.contDiffAt).contDiffWithinAt

/-- Joint C∞ regularity of the primitive on the open
segment-containment domain, including its real diameter. -/
theorem contDiffOn_planarPrimitive_segment (m : ℕ) :
    ContDiffOn ℝ ∞ (fun u : ℂ => planarPrimitive m u.re u.im) planarSegmentDomain := by
  have hi := CompactIntegral.contDiffOn_integral isOpen_segmentParameterDomain
    (contDiffOn_segmentDensity m)
  have him : ContDiffOn ℝ ∞ (fun u : ℂ => u.im) planarSegmentDomain :=
    Complex.imCLM.contDiff.contDiffOn
  exact (him.mul hi).congr (fun u _ => planarPrimitive_eq_fixedIntegral m u)

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.PlanarRegularity -/
section
namespace OAI

namespace SymmetricMahler
open Real Complex Set Filter MeasureTheory
open scoped Topology ContDiff
open MahlerConformal

lemma vertical_segment_mem_Omega_regularity {u : ℂ} (hu : u ∈ Omega) {t : ℝ}
    (ht : t ∈ uIcc 0 u.im) : (u.re : ℂ) + (t : ℂ)*I ∈ Omega := by
  have hq : u.re ∈ Ioo (-1 : ℝ) 1 := by
    rw [← image_re_F_disk]
    exact ⟨u,hu,rfl⟩
  have hv := verticalFiber_interval hq
  have hy : u.im ∈ verticalFiber u.re := by
    simpa only [verticalFiber, mem_ofPred_eq, Complex.re_add_im] using hu
  exact hv.2.1.uIcc_subset hv.2.2 hy ht

/-- The open domain used for parameter integration is exactly Omega. -/
theorem planarSegmentDomain_eq_Omega : planarSegmentDomain = Omega := by
  ext u
  constructor
  · intro hu
    have h := hu 1 (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
    simpa [segmentParameterDomain,segmentPoint] using h
  · intro hu s hs
    apply vertical_segment_mem_Omega_regularity hu
    have h : s*u.im ∈ (fun x : ℝ => x*u.im) '' uIcc (0 : ℝ) 1 :=
      ⟨s,by simpa using hs,rfl⟩
    simpa only [image_mul_const_uIcc,zero_mul,one_mul] using h

/-- Full joint real C∞ regularity of P_m on
all of Omega. In particular, no exclusion of the zero or xi=0 is needed. -/
theorem contDiffOn_planarPrimitive (m : ℕ) :
    ContDiffOn ℝ ∞ (fun u : ℂ => planarPrimitive m u.re u.im) Omega := by
  rw [← planarSegmentDomain_eq_Omega]
  exact contDiffOn_planarPrimitive_segment m

theorem contDiffAt_planarPrimitive (m : ℕ) {u : ℂ} (hu : u ∈ Omega) :
    ContDiffAt ℝ ∞ (fun z : ℂ => planarPrimitive m z.re z.im) u :=
  (contDiffOn_planarPrimitive m u hu).contDiffAt (isOpen_Omega.mem_nhds hu)

theorem contDiffOn_one_planarPrimitive (m : ℕ) :
    ContDiffOn ℝ 1 (fun u : ℂ => planarPrimitive m u.re u.im) Omega :=
  (contDiffOn_planarPrimitive m).of_le (by norm_num)

theorem differentiableOn_planarPrimitive (m : ℕ) :
    DifferentiableOn ℝ (fun u : ℂ => planarPrimitive m u.re u.im) Omega :=
  (contDiffOn_one_planarPrimitive m).differentiableOn (by norm_num)

/-- Continuity of the full real Frechet derivative, for the
real Jacobian and chain rule. -/
theorem continuousOn_fderiv_planarPrimitive (m : ℕ) :
    ContinuousOn (fderiv ℝ (fun u : ℂ => planarPrimitive m u.re u.im)) Omega :=
  (contDiffOn_one_planarPrimitive m).continuousOn_fderiv_of_isOpen isOpen_Omega le_rfl

theorem hasFDerivAt_planarPrimitive (m : ℕ) {u : ℂ} (hu : u ∈ Omega) :
    HasFDerivAt (fun z : ℂ => planarPrimitive m z.re z.im)
      (fderiv ℝ (fun z : ℂ => planarPrimitive m z.re z.im) u) u :=
  ((differentiableOn_planarPrimitive m).differentiableAt (isOpen_Omega.mem_nhds hu)).hasFDerivAt

/-- The exact vertical FTC derivative on Omega, with no remaining segment premise. -/
theorem hasDerivAt_planarPrimitive_Omega (m : ℕ) {q t : ℝ}
    (hu : (q : ℂ)+(t : ℂ)*I ∈ Omega) :
    HasDerivAt (planarPrimitive m q)
      (planarDensity m ((q : ℂ)+(t : ℂ)*I)) t := by
  apply hasDerivAt_planarPrimitive
  intro s hs
  simpa using vertical_segment_mem_Omega_regularity hu (by simpa using hs)

/-- The vertical derivative formula for the planar primitive. -/
theorem hasDerivAt_planarPrimitive_source {m : ℕ} (hm : 2 ≤ m) {q t : ℝ}
    (hu : (q : ℂ)+(t : ℂ)*I ∈ Omega) :
    HasDerivAt (planarPrimitive m q)
      ((4*(m : ℝ)/Real.pi)*‖inverseF ((q : ℂ)+(t : ℂ)*I)‖^(2*(m : ℝ)-2 : ℝ)*
        ‖deriv inverseF ((q : ℂ)+(t : ℂ)*I)‖^2) t := by
  simpa only [planarDensity_eq m (by omega)] using hasDerivAt_planarPrimitive_Omega m hu

/-- Joint smoothness in the two real coordinates. -/
theorem contDiffOn_planarPrimitive_coordinates (m : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => planarPrimitive m p.1 p.2)
      {p : ℝ × ℝ | (p.1 : ℂ)+(p.2 : ℂ)*I ∈ Omega} := by
  have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1 : ℂ)+(p.2 : ℂ)*I) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  intro p hp
  have h := (contDiffAt_planarPrimitive m hp).comp p hc.contDiffAt
  simpa [Function.comp_def] using h.contDiffWithinAt (s := {p : ℝ × ℝ | (p.1 : ℂ)+(p.2 : ℂ)*I ∈ Omega})

/-- Smoothness and the vertical derivative formula, for m >= 2. -/
theorem planar_primitive_regularity {m : ℕ} (hm : 2 ≤ m) :
    ContDiffOn ℝ ∞ (fun u : ℂ => planarPrimitive m u.re u.im) Omega ∧
    ContDiffOn ℝ 1 (fun u : ℂ => planarPrimitive m u.re u.im) Omega ∧
    (∀ q t : ℝ, (q : ℂ)+(t : ℂ)*I ∈ Omega →
      HasDerivAt (planarPrimitive m q)
        ((4*(m : ℝ)/Real.pi)*‖inverseF ((q : ℂ)+(t : ℂ)*I)‖^(2*(m : ℝ)-2 : ℝ)*
          ‖deriv inverseF ((q : ℂ)+(t : ℂ)*I)‖^2) t) :=
  ⟨contDiffOn_planarPrimitive m,contDiffOn_one_planarPrimitive m,
    fun _ _ hu => hasDerivAt_planarPrimitive_source hm hu⟩

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.StripDifferential -/
section
namespace OAI

namespace SymmetricMahler
open Real Complex Set Finset
open scoped Topology ContDiff
open MahlerConformal

variable {n N : ℕ}

noncomputable def rowCLM (A : Matrix (Fin N) (Fin n) ℝ) (j : Fin N) :
    (Fin n → ℝ) →L[ℝ] ℝ := ∑ i, A j i • ContinuousLinearMap.proj i

lemma rowCLM_apply (A : Matrix (Fin N) (Fin n) ℝ) (j : Fin N) (x : Fin n → ℝ) :
    rowCLM A j x = measurement A x j := by
  simp [rowCLM,measurement]

noncomputable def stripCoordinateCLM (A : Matrix (Fin N) (Fin n) ℝ) (j : Fin N) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((rowCLM A j).comp (ContinuousLinearMap.fst ℝ _ _)) +
  Complex.I • Complex.ofRealCLM.comp ((rowCLM A j).comp (ContinuousLinearMap.snd ℝ _ _))

lemma stripCoordinateCLM_apply (A : Matrix (Fin N) (Fin n) ℝ) (j : Fin N)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : stripCoordinateCLM A j z = stripCoordinate A z j := by
  simp [stripCoordinateCLM,stripCoordinate,rowCLM_apply,mul_comm]

noncomputable def planarDifferential (m : ℕ) (u : ℂ) : ℂ →L[ℝ] ℝ :=
  fderiv ℝ (fun z : ℂ => planarPrimitive m z.re z.im) u

lemma planarDifferential_I (m : ℕ) {q t : ℝ} (hu : (q : ℂ)+(t : ℂ)*I ∈ Omega) :
    planarDifferential m ((q : ℂ)+(t : ℂ)*I) I = planarDensity m ((q : ℂ)+(t : ℂ)*I) := by
  have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
    simpa using! Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
  have hl : HasDerivAt (fun s : ℝ => (q : ℂ)+(s : ℂ)*I) I t := by
    simpa using (hid.mul_const I).const_add (q : ℂ)
  have hp := (hasFDerivAt_planarPrimitive m hu).comp_hasDerivAt t hl
  have he : HasDerivAt (planarPrimitive m q) (planarDifferential m ((q : ℂ)+(t : ℂ)*I) I) t := by
    simpa [Function.comp_def,planarDifferential] using hp
  exact he.unique (hasDerivAt_planarPrimitive_global m hu)

noncomputable def stripDerivative (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.pi fun i =>
    ∑ j, A j i • (planarDifferential m (stripCoordinate A z j)).comp (stripCoordinateCLM A j))

/-- The full actual real derivative; its mixed x-derivative is retained. -/
theorem hasFDerivAt_stripMap (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ)
    {z : (Fin n → ℝ) × (Fin n → ℝ)} (hz : z ∈ stripDomain A) :
    HasFDerivAt (stripMap A m) (stripDerivative A m z) z := by
  have hp : ∀ j, HasFDerivAt
      (fun w => planarPrimitive m (measurement A w.1 j) (measurement A w.2 j))
      ((planarDifferential m (stripCoordinate A z j)).comp (stripCoordinateCLM A j)) z := by
    intro j
    have hc : HasFDerivAt (fun w => stripCoordinate A w j) (stripCoordinateCLM A j) z := by
      apply (stripCoordinateCLM A j).hasFDerivAt.congr_of_eventuallyEq
      exact Filter.Eventually.of_forall (fun w => (stripCoordinateCLM_apply A j w).symm)
    have h := (hasFDerivAt_planarPrimitive m (hz j)).comp z hc
    simpa [Function.comp_def,stripCoordinateCLM_apply,stripCoordinate,planarDifferential] using h
  have hb : HasFDerivAt
      (fun w => push A (fun j => planarPrimitive m (measurement A w.1 j) (measurement A w.2 j)))
      (ContinuousLinearMap.pi fun i =>
        ∑ j, A j i • (planarDifferential m (stripCoordinate A z j)).comp (stripCoordinateCLM A j)) z := by
    apply hasFDerivAt_pi.mpr
    intro i
    exact HasFDerivAt.fun_sum (fun j _ => (hp j).const_mul (A j i))
  exact (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.prodMk hb

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.Jacobian -/
section
namespace OAI

namespace SymmetricMahler
open Matrix Real

noncomputable def weightedGram {n N : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) (c : Fin N → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := A.transpose * Matrix.diagonal c * A

lemma weightedGram_posSemidef {n N : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    {c : Fin N → ℝ} (hc : ∀ j, 0 ≤ c j) : (weightedGram A c).PosSemidef := by
  have h := (Matrix.posSemidef_diagonal_iff.mpr hc).conjTranspose_mul_mul_same A
  simpa only [weightedGram, Matrix.conjTranspose_eq_transpose_of_trivial] using h

lemma weightedGram_det_nonneg {n N : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    {c : Fin N → ℝ} (hc : ∀ j, 0 ≤ c j) : 0 ≤ (weightedGram A c).det :=
  (weightedGram_posSemidef A hc).det_nonneg

lemma weightedGram_apply {n N : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (c : Fin N → ℝ) (i k : Fin n) :
    weightedGram A c i k = ∑ j : Fin N, A j i*c j*A j k := by
  unfold weightedGram
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]

lemma weightedGram_smul {n N : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (c : Fin N → ℝ) (a : ℝ) : weightedGram A (fun j => a*c j) = a • weightedGram A c := by
  ext i k
  simp only [weightedGram_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The x-component is the identity, so arbitrary mixed derivatives in C do
not enter the real determinant. -/
theorem finite_strip_block_jacobian {n N : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) {c : Fin N → ℝ} (hc : ∀ j, 0 ≤ c j)
    {m : ℝ} (hm : 0 < m) :
    |(Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 C
      ((4/(Real.pi*m)) • weightedGram A c)).det| =
      (4/(Real.pi*m))^n*(weightedGram A c).det := by
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_smul, Fintype.card_fin]
  apply abs_of_nonneg
  exact mul_nonneg (pow_nonneg (by positivity) _) (weightedGram_det_nonneg A hc)

noncomputable def hessianWeight (m : ℝ) (f d : ℂ) : ℝ :=
  m^2*‖f‖^(2*m-2 : ℝ)*‖d‖^2

noncomputable def verticalWeight (m : ℝ) (f d : ℂ) : ℝ :=
  (4*m/Real.pi)*‖f‖^(2*m-2 : ℝ)*‖d‖^2

lemma hessianWeight_nonneg (m : ℝ) (f d : ℂ) : 0 ≤ hessianWeight m f d := by
  unfold hessianWeight
  positivity

lemma verticalWeight_eq_scaled_hessianWeight {m : ℝ} (hm : m ≠ 0) (f d : ℂ) :
    verticalWeight m f d = (4/(Real.pi*m))*hessianWeight m f d := by
  unfold verticalWeight hessianWeight
  field_simp

/-- The Jacobian coefficient for the weights from h and h'.
The only analytic input to this identity is that these are the derivative weights;
positivity and the absolute determinant follow. -/
theorem finite_strip_weighted_jacobian {n N : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (f d : Fin N → ℂ) {m : ℝ} (hm : 0 < m) :
    |(Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 C
      (weightedGram A (fun j => verticalWeight m (f j) (d j)))).det| =
      (4/(Real.pi*m))^n*(weightedGram A (fun j => hessianWeight m (f j) (d j))).det := by
  have hw : (fun j => verticalWeight m (f j) (d j)) =
      fun j => (4/(Real.pi*m))*hessianWeight m (f j) (d j) := by
    funext j
    exact verticalWeight_eq_scaled_hessianWeight hm.ne' _ _
  rw [hw, weightedGram_smul]
  exact finite_strip_block_jacobian A C (fun j => hessianWeight_nonneg _ _ _) hm

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.StripJacobian -/
section
namespace OAI

namespace SymmetricMahler
open Real Complex Matrix
open MahlerConformal
variable {n N : ℕ}

/-- Determinant of a real linear map that fixes its first coordinate and has
vertical block G; arbitrary mixed derivatives do not affect the determinant. -/
lemma det_eq_vertical_block
    (L : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)))
    (G : Matrix (Fin n) (Fin n) ℝ)
    (hfst : ∀ z, (L z).1 = z.1)
    (hvertical : ∀ y, (L (0,y)).2 = G.mulVec y) : L.det = G.det := by
  let b := (Pi.basisFun ℝ (Fin n)).prod (Pi.basisFun ℝ (Fin n))
  let C : Matrix (Fin n) (Fin n) ℝ := fun i j => (L (Pi.single j 1,0)).2 i
  have he : LinearMap.toMatrix b b L = Matrix.fromBlocks 1 0 C G := by
    ext (i | i) (j | j) <;>
      simp [b,C,LinearMap.toMatrix_apply,Module.Basis.prod_apply,Pi.basisFun_apply,hfst,hvertical,
        Matrix.fromBlocks,Matrix.one_apply,Pi.single_apply]
  rw [← LinearMap.det_toMatrix b,he,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul]

lemma stripDerivative_fst (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ)
    (z w : (Fin n → ℝ) × (Fin n → ℝ)) : (stripDerivative A m z w).1 = w.1 := rfl

lemma stripDerivative_vertical (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ)
    {z : (Fin n → ℝ) × (Fin n → ℝ)} (hz : z ∈ stripDomain A) (y : Fin n → ℝ) :
    (stripDerivative A m z (0,y)).2 =
      (weightedGram A (fun j => planarDensity m (stripCoordinate A z j))).mulVec y := by
  funext i
  have hcoord : ∀ j, stripCoordinateCLM A j (0,y) = measurement A y j • (I : ℂ) := by
    intro j
    simp [stripCoordinateCLM_apply,stripCoordinate,measurement,Complex.real_smul]
  have hP : ∀ j, planarDifferential m (stripCoordinate A z j) I =
      planarDensity m (stripCoordinate A z j) := fun j => planarDifferential_I m (hz j)
  simp only [stripDerivative,ContinuousLinearMap.prod_apply,ContinuousLinearMap.pi_apply,
    _root_.sum_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply,
    hcoord,map_smul,hP,smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct, weightedGram_apply,measurement,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The exact Jacobian identity for the actual derivative of the actual map. -/
theorem abs_det_stripDerivative (A : Matrix (Fin N) (Fin n) ℝ) {m : ℕ} (hm : 2 ≤ m)
    {z : (Fin n → ℝ) × (Fin n → ℝ)} (hz : z ∈ stripDomain A) :
    |(stripDerivative A m z).det| = (4/(Real.pi*(m : ℝ)))^n*
      (weightedGram A (fun j => hessianWeight m (inverseF (stripCoordinate A z j))
        (deriv inverseF (stripCoordinate A z j)))).det := by
  have hdet := det_eq_vertical_block (stripDerivative A m z).toLinearMap
    (weightedGram A (fun j => planarDensity m (stripCoordinate A z j)))
    (stripDerivative_fst A m z) (stripDerivative_vertical A m hz)
  change |(stripDerivative A m z).toLinearMap.det| = _
  rw [hdet]
  have hw : (fun j => planarDensity m (stripCoordinate A z j)) =
      fun j => (4/(Real.pi*(m : ℝ)))*hessianWeight m (inverseF (stripCoordinate A z j))
        (deriv inverseF (stripCoordinate A z j)) := by
    funext j
    rw [planarDensity_eq m (by omega)]
    exact verticalWeight_eq_scaled_hessianWeight (by exact_mod_cast (show m ≠ 0 by omega)) _ _
  rw [hw,weightedGram_smul,Matrix.det_smul,Fintype.card_fin]
  apply abs_of_nonneg
  exact mul_nonneg (pow_nonneg (by positivity) _) (weightedGram_det_nonneg A
    (fun j => hessianWeight_nonneg _ _ _))

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.StripVolume -/
section
namespace OAI

namespace SymmetricMahler
open Real Complex Set Finset MeasureTheory
open scoped Topology ENNReal Pointwise
open MahlerConformal
variable {n N : ℕ}

noncomputable def stripSublevel (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ) :
    Set ((Fin n → ℝ) × (Fin n → ℝ)) := stripDomain A ∩ {z | stripTau A m z < 1}

lemma isOpen_stripDomain (A : Matrix (Fin N) (Fin n) ℝ) : IsOpen (stripDomain A) := by
  have he : stripDomain A = ⋂ j, (stripCoordinateCLM A j) ⁻¹' Omega := by
    ext z
    simp only [stripDomain, mem_ofPred_eq, mem_iInter, Set.mem_preimage,stripCoordinateCLM_apply]
  rw [he]
  exact isOpen_iInter_of_finite (fun j => isOpen_Omega.preimage (stripCoordinateCLM A j).continuous)

lemma continuousOn_stripTau (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ) :
    ContinuousOn (stripTau A m) (stripDomain A) := by
  have hc : ∀ j, ContinuousOn (fun z => ‖inverseF (stripCoordinate A z j)‖^(2*m : ℕ)) (stripDomain A) := by
    intro j
    have hi : ContinuousOn (fun z => inverseF (stripCoordinate A z j)) (stripDomain A) := by
      apply differentiableOn_inverseF.continuousOn.comp
      · have h : ContinuousOn (stripCoordinateCLM A j) (stripDomain A) := (stripCoordinateCLM A j).continuous.continuousOn
        exact h.congr (fun z _ => (stripCoordinateCLM_apply A j z).symm)
      · intro z hz
        exact hz j
    exact hi.norm.pow _
  have h := continuousOn_finsetSum (univ : Finset (Fin N)) (fun j _ => hc j)
  convert h using 1
  funext z
  unfold stripTau
  apply sum_congr rfl
  intro j _
  rw [show 2*(m : ℝ) = ((2*m : ℕ) : ℝ) by norm_cast,Real.rpow_natCast]

lemma isOpen_stripSublevel (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ) :
    IsOpen (stripSublevel A m) :=
  (continuousOn_stripTau A m).isOpen_inter_preimage (isOpen_stripDomain A) isOpen_Iio

noncomputable def stripHessianDet (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  (weightedGram A (fun j => hessianWeight m (inverseF (stripCoordinate A z j))
    (deriv inverseF (stripCoordinate A z j)))).det

/-- Change of variables for the literal finite-strip map, allowing vanishing
Jacobian values. Neither local invertibility nor a change-of-variables premise
is assumed. -/
theorem stripMap_volume_eq (A : Matrix (Fin N) (Fin n) ℝ)
    (hA : Function.Injective (measurement A)) {m : ℕ} (hm : 2 ≤ m) :
    volume (stripMap A m '' stripSublevel A m) =
      ∫⁻ z in stripSublevel A m,
        ENNReal.ofReal ((4/(Real.pi*(m : ℝ)))^n*stripHessianDet A m z) := by
  let : (volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))).IsAddHaarMeasure := by
    simpa only [Measure.volume_eq_prod] using!
      (Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin n → ℝ)) (volume : Measure (Fin n → ℝ)))
  have hder : ∀ z ∈ stripSublevel A m,
      HasFDerivWithinAt (stripMap A m) (stripDerivative A m z) (stripSublevel A m) z :=
    fun z hz => (hasFDerivAt_stripMap A m hz.1).hasFDerivWithinAt
  have hinj : InjOn (stripMap A m) (stripSublevel A m) :=
    (stripMap_injOn A hA (show 0 < m by omega)).mono inter_subset_left
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume (isOpen_stripSublevel A m).measurableSet hder hinj]
  apply setLIntegral_congr_fun (isOpen_stripSublevel A m).measurableSet
  intro z hz
  dsimp only
  rw [abs_det_stripDerivative A hm hz.1]
  rfl

/-- Pointwise containment in K times a scaled polar body. -/
theorem stripMap_image_subset_product (A : Matrix (Fin N) (Fin n) ℝ)
    {m : ℕ} (hm : 2 ≤ m) :
    stripMap A m '' stripSublevel A m ⊆ stripBody A ×ˢ
      ((1+(N : ℝ)*planarError m) • coordinatePolar (stripBody A)) := by
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨?_,?_⟩
  · exact stripDomain_realPart A (z := z) hz.1
  · have hc : 0 < 1+(N : ℝ)*planarError m := by
      have := planarError_nonneg (m : ℝ)
      positivity
    refine ⟨fun i => (stripMap A m z).2 i/(1+(N : ℝ)*planarError m),?_,?_⟩
    · simpa only [Fintype.card_fin] using normalized_stripMap_mem_polar A hm hz.1 hz.2
    · funext i
      simp only [Pi.smul_apply,smul_eq_mul]
      field_simp
/-- The image-volume upper bound from the actual polar containment. -/
theorem stripMap_volume_le_product (A : Matrix (Fin N) (Fin n) ℝ)
    {m : ℕ} (hm : 2 ≤ m) :
    volume (stripMap A m '' stripSublevel A m) ≤
      volume (stripBody A) * (ENNReal.ofReal ((1+(N : ℝ)*planarError m)^n)*
        volume (coordinatePolar (stripBody A))) := by
  have hc : 0 ≤ 1+(N : ℝ)*planarError m := by
    have := planarError_nonneg (m : ℝ)
    positivity
  have h := measure_mono (μ := volume) (stripMap_image_subset_product A hm)
  rw [Measure.volume_eq_prod,Measure.prod_prod,
    Measure.addHaar_smul_of_nonneg volume hc] at h
  simpa only [Module.finrank_pi,Module.finrank_self,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one, ← Measure.volume_eq_prod] using! h

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ComplexStripMap -/
section
namespace OAI

namespace SymmetricMahler
open Real Complex Set Finset MeasureTheory
open scoped Topology
open MahlerConformal
variable {n N : ℕ}

def complexToReal (z : Fin n → ℂ) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun i => (z i).re,fun i => (z i).im)

def realToComplex (z : (Fin n → ℝ) × (Fin n → ℝ)) : Fin n → ℂ :=
  fun i => (z.1 i : ℂ)+(z.2 i : ℂ)*I

lemma realToComplex_complexToReal (z : Fin n → ℂ) : realToComplex (complexToReal z) = z := by
  funext i
  exact Complex.re_add_im (z i)

lemma complexToReal_realToComplex (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    complexToReal (realToComplex z) = z := by
  apply Prod.ext <;> funext i <;> simp [complexToReal,realToComplex]

noncomputable def complexRealLinearEquiv : (Fin n → ℂ) ≃ₗ[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) where
  toFun := complexToReal
  invFun := realToComplex
  left_inv := realToComplex_complexToReal
  right_inv := complexToReal_realToComplex
  map_add' z w := by apply Prod.ext <;> funext i <;> simp [complexToReal]
  map_smul' c z := by apply Prod.ext <;> funext i <;> simp [complexToReal]

noncomputable def complexRealEquiv : (Fin n → ℂ) ≃L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) :=
  complexRealLinearEquiv.toContinuousLinearEquiv

/-- The explicit separation of real and imaginary coordinates preserves
standard Lebesgue measure exactly, with no normalization factor. -/
lemma volume_preserving_complexToReal : MeasurePreserving (complexToReal (n := n)) := by
  have hp := volume_preserving_pi (ι := Fin n) (fun _ => Complex.volume_preserving_equiv_real_prod)
  have h := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)).comp hp
  simpa [Function.comp_def,complexToReal,MeasurableEquiv.arrowProdEquivProdArrow,
    Equiv.arrowProdEquivProdArrow] using! h

noncomputable def complexRow (A : Matrix (Fin N) (Fin n) ℝ) (j : Fin N) :
    (Fin n → ℂ) →L[ℂ] ℂ := ∑ i, (A j i : ℂ) • ContinuousLinearMap.proj i

lemma complexRow_apply (A : Matrix (Fin N) (Fin n) ℝ) (j : Fin N) (z : Fin n → ℂ) :
    complexRow A j z = ∑ i, (A j i : ℂ)*z i := by simp [complexRow]

lemma complexRow_re (A : Matrix (Fin N) (Fin n) ℝ) (j : Fin N) (z : Fin n → ℂ) :
    (complexRow A j z).re = measurement A (complexToReal z).1 j := by
  simp [complexRow_apply,measurement,complexToReal]

lemma complexRow_im (A : Matrix (Fin N) (Fin n) ℝ) (j : Fin N) (z : Fin n → ℂ) :
    (complexRow A j z).im = measurement A (complexToReal z).2 j := by
  simp [complexRow_apply,measurement,complexToReal]

lemma complexRow_eq_stripCoordinate (A : Matrix (Fin N) (Fin n) ℝ) (j : Fin N) (z : Fin n → ℂ) :
    complexRow A j z = stripCoordinate A (complexToReal z) j := by
  apply Complex.ext <;> simp [stripCoordinate,complexRow_re,complexRow_im]

noncomputable def complexStripDomain (A : Matrix (Fin N) (Fin n) ℝ) : Set (Fin n → ℂ) :=
  {z | ∀ j, complexRow A j z ∈ Omega}

lemma complexStripDomain_eq_preimage (A : Matrix (Fin N) (Fin n) ℝ) :
    complexStripDomain A = complexToReal ⁻¹' stripDomain A := by
  ext z
  simp only [complexStripDomain,stripDomain,mem_ofPred_eq,Set.mem_preimage,complexRow_eq_stripCoordinate]

lemma isOpen_complexStripDomain (A : Matrix (Fin N) (Fin n) ℝ) : IsOpen (complexStripDomain A) := by
  rw [complexStripDomain_eq_preimage]
  exact (isOpen_stripDomain A).preimage complexRealEquiv.continuous

lemma zero_mem_complexStripDomain (A : Matrix (Fin N) (Fin n) ℝ) : 0 ∈ complexStripDomain A := by
  intro j
  simpa using zero_mem_Omega

noncomputable def specialMap (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ) (z : Fin n → ℂ) : Fin N → ℂ :=
  fun j => inverseF (complexRow A j z)^m

/-- The holomorphic map used in the mass inequality. -/
theorem differentiableOn_specialMap (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ) :
    DifferentiableOn ℂ (specialMap A m) (complexStripDomain A) := by
  apply differentiableOn_pi.mpr
  intro j
  have hr : DifferentiableOn ℂ (complexRow A j) (complexStripDomain A) :=
    (complexRow A j).differentiable.differentiableOn
  have hmaps : MapsTo (complexRow A j) (complexStripDomain A) Omega := fun z hz => hz j
  exact (differentiableOn_inverseF.comp hr hmaps).pow m

lemma complexRow_injective (A : Matrix (Fin N) (Fin n) ℝ)
    (hA : Function.Injective (measurement A)) :
    Function.Injective (fun z : Fin n → ℂ => fun j => complexRow A j z) := by
  intro z w h
  have hre : (complexToReal z).1 = (complexToReal w).1 := by
    apply hA
    funext j
    simpa [complexRow_re] using congrArg Complex.re (congrFun h j)
  have him : (complexToReal z).2 = (complexToReal w).2 := by
    apply hA
    funext j
    simpa [complexRow_im] using congrArg Complex.im (congrFun h j)
  have he := Prod.ext hre him
  exact complexRealLinearEquiv.injective he

/-- The actual map has precisely one common zero on its actual domain. -/
theorem specialMap_eq_zero_iff (A : Matrix (Fin N) (Fin n) ℝ)
    (hA : Function.Injective (measurement A)) {m : ℕ} (hm : 0 < m)
    {z : Fin n → ℂ} (hz : z ∈ complexStripDomain A) : specialMap A m z = 0 ↔ z = 0 := by
  constructor
  · intro hf
    apply complexRow_injective A hA
    funext j
    have hp : inverseF (complexRow A j z)^m = 0 := congrFun hf j
    have h0 : inverseF (complexRow A j z) = 0 := by
      by_contra hn
      exact (pow_ne_zero m hn) hp
    simpa using (inverseF_eq_zero_iff (hz j)).mp h0
  · rintro rfl
    funext j
    simp [specialMap,inverseF_zero,hm.ne']

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SpecialLeadingTerm -/
section
namespace OAI

namespace SymmetricMahler
open Real Complex Set Filter Finset Asymptotics
open scoped Topology
open MahlerConformal
variable {n N : ℕ}

noncomputable def inverseLinearCoefficient : ℂ := deriv inverseF 0

lemma inverseLinearCoefficient_ne_zero : inverseLinearCoefficient ≠ 0 :=
  inverseF_deriv_ne_zero zero_mem_Omega

lemma analyticAt_inverseF_zero : AnalyticAt ℂ inverseF 0 :=
  differentiableOn_inverseF.analyticAt (isOpen_Omega.mem_nhds zero_mem_Omega)

lemma analyticAt_inverseF_dslope : AnalyticAt ℂ (dslope inverseF 0) 0 := by
  obtain ⟨p,hp⟩ := analyticAt_inverseF_zero
  exact ⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩

lemma inverseF_factor (w : ℂ) : w*dslope inverseF 0 w = inverseF w := by
  simpa [smul_eq_mul,inverseF_zero] using sub_smul_dslope inverseF (0 : ℂ) w

/-- The exact univariate power has its asserted degree-m leading term and
an order-(m+1) remainder. The divided difference handles the origin. -/
theorem inverseF_power_leading (m : ℕ) :
    (fun w : ℂ => inverseF w^m-(inverseLinearCoefficient*w)^m) =O[𝓝 0]
      (fun w : ℂ => ‖w‖^(m+1)) := by
  have hd := (analyticAt_inverseF_dslope.pow m).differentiableAt.isBigO_sub
  have hm := (isBigO_refl (fun w : ℂ => w^m) (𝓝 0)).mul hd
  have he : ∀ w : ℂ, w^m*((dslope inverseF 0 w)^m-(dslope inverseF 0 0)^m) =
      inverseF w^m-(inverseLinearCoefficient*w)^m := by
    intro w
    rw [mul_sub,← mul_pow,inverseF_factor,dslope_same]
    simp only [inverseLinearCoefficient,mul_pow]
    ring
  simpa only [Pi.pow_apply,he,sub_zero,norm_mul,norm_pow,pow_succ] using hm.norm_right

noncomputable def specialLeadingMap (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ)
    (z : Fin n → ℂ) : Fin N → ℂ := fun j => (inverseLinearCoefficient*complexRow A j z)^m

noncomputable def specialLeadingPolynomial (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ)
    (j : Fin N) : MvPolynomial (Fin n) ℂ :=
  (∑ i, MvPolynomial.C (inverseLinearCoefficient*(A j i : ℂ))*MvPolynomial.X i)^m

lemma specialLeadingPolynomial_eval (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ)
    (j : Fin N) (z : Fin n → ℂ) :
    MvPolynomial.eval z (specialLeadingPolynomial A m j) = specialLeadingMap A m z j := by
  simp [specialLeadingPolynomial,specialLeadingMap,complexRow_apply,Finset.mul_sum,mul_assoc]

lemma specialLeadingPolynomial_homogeneous (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ) (j : Fin N) :
    (specialLeadingPolynomial A m j).IsHomogeneous m := by
  have h : (∑ i : Fin n, MvPolynomial.C (inverseLinearCoefficient*(A j i : ℂ))*MvPolynomial.X i).IsHomogeneous 1 := by
    exact MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ _)
  simpa only [specialLeadingPolynomial,one_mul] using h.pow m

/-- The leading homogeneous map is nonzero away from zero whenever the rows
have full rank. This includes every coordinate, rather than a scalar slice. -/
theorem specialLeadingMap_eq_zero_iff (A : Matrix (Fin N) (Fin n) ℝ)
    (hA : Function.Injective (measurement A)) {m : ℕ} (hm : 0 < m)
    (z : Fin n → ℂ) : specialLeadingMap A m z = 0 ↔ z = 0 := by
  constructor
  · intro h
    apply complexRow_injective A hA
    funext j
    have hp : (inverseLinearCoefficient*complexRow A j z)^m = 0 := congrFun h j
    have hr : complexRow A j z = 0 := by
      by_contra hn
      exact (pow_ne_zero m (mul_ne_zero inverseLinearCoefficient_ne_zero hn)) hp
    simpa using hr
  · rintro rfl
    funext j
    simp [specialLeadingMap,hm.ne']

/-- The special holomorphic map has the homogeneous leading
map, with a norm-controlled order-(m+1) error in all complex variables. -/
theorem specialMap_leading_remainder (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ) :
    (fun z : Fin n → ℂ => specialMap A m z-specialLeadingMap A m z) =O[𝓝 0]
      (fun z : Fin n → ℂ => ‖z‖^(m+1)) := by
  apply isBigO_pi.mpr
  intro j
  have hrow : Tendsto (complexRow A j) (𝓝 0) (𝓝 0) := by
    simpa using (complexRow A j).continuous.tendsto (0 : Fin n → ℂ)
  have h := (inverseF_power_leading m).comp_tendsto hrow
  have hr := ((complexRow A j).isBigO_id (𝓝 (0 : Fin n → ℂ))).norm_norm.pow (m+1)
  exact h.trans hr

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SpecialMassHypotheses -/
section
namespace OAI

namespace SymmetricMahler
open Real Complex Set Filter Finset Asymptotics
open scoped Topology
open MahlerConformal
variable {n N : ℕ}

/-- Squared Euclidean norm of the actual holomorphic vector, in coordinates. -/
noncomputable def specialTau (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ) (z : Fin n → ℂ) : ℝ :=
  ∑ j, ‖specialMap A m z j‖^2

lemma specialTau_eq_stripTau (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ) (z : Fin n → ℂ) :
    specialTau A m z = stripTau A m (complexToReal z) := by
  simpa only [specialTau,specialMap,complexRow_eq_stripCoordinate] using!
    (stripTau_eq_sum_norm_sq (fun j i => A j i) m (complexToReal z)).symm

/-- The compact-closure premise transfers to actual complex coordinates. -/
theorem specialTau_compact_closure (A : Matrix (Fin N) (Fin n) ℝ)
    (hA : Function.Injective (measurement A)) {m : ℕ} (hm : 0 < m)
    {R : ℝ} (hR : 0 < R) (hR1 : R < 1) :
    IsCompact (closure {z | z ∈ complexStripDomain A ∧ specialTau A m z < R}) ∧
      closure {z | z ∈ complexStripDomain A ∧ specialTau A m z < R} ⊆ complexStripDomain A := by
  have h := strip_sublevel_compact_closure A hA hm hR hR1
  let S := {z | z ∈ stripDomain A ∧ stripTau A m z < R}
  let K := (complexRealEquiv (n := n)) ⁻¹' closure S
  have hK : IsCompact K := complexRealEquiv.toHomeomorph.isCompact_preimage.mpr h.1
  have hs : {z | z ∈ complexStripDomain A ∧ specialTau A m z < R} ⊆ K := by
    intro z hz
    apply subset_closure
    have hu := hz.1
    rw [complexStripDomain_eq_preimage] at hu
    exact ⟨hu,by
      change stripTau A m (complexToReal z) < R
      simpa only [specialTau_eq_stripTau] using hz.2⟩
  have hclosure := closure_minimal hs hK.isClosed
  refine ⟨hK.of_isClosed_subset isClosed_closure hclosure,?_⟩
  intro z hz
  have hmem : complexToReal z ∈ closure S := hclosure hz
  rw [complexStripDomain_eq_preimage]
  exact h.2 hmem

theorem specialMap_mass_hypotheses (A : Matrix (Fin N) (Fin n) ℝ)
    (hA : Function.Injective (measurement A)) {m : ℕ} (hm : 2 ≤ m) :
    IsOpen (complexStripDomain A) ∧ (0 : Fin n → ℂ) ∈ complexStripDomain A ∧
    DifferentiableOn ℂ (specialMap A m) (complexStripDomain A) ∧
    (∀ z ∈ complexStripDomain A, specialMap A m z = 0 ↔ z = 0) ∧
    (∀ j : Fin N, (specialLeadingPolynomial A m j).IsHomogeneous m) ∧
    (∀ z : Fin n → ℂ, ∀ j : Fin N,
      MvPolynomial.eval z (specialLeadingPolynomial A m j) = specialLeadingMap A m z j) ∧
    (∀ z : Fin n → ℂ, specialLeadingMap A m z = 0 ↔ z = 0) ∧
    ((fun z : Fin n → ℂ => specialMap A m z-specialLeadingMap A m z) =O[𝓝 0]
      (fun z : Fin n → ℂ => ‖z‖^(m+1))) ∧
    (∀ R : ℝ, 0 < R → R < 1 →
      IsCompact (closure {z | z ∈ complexStripDomain A ∧ (∑ j, ‖specialMap A m z j‖^2) < R}) ∧
      closure {z | z ∈ complexStripDomain A ∧ (∑ j, ‖specialMap A m z j‖^2) < R} ⊆ complexStripDomain A) := by
  have hm0 : 0 < m := by omega
  exact ⟨isOpen_complexStripDomain A,zero_mem_complexStripDomain A,
    differentiableOn_specialMap A m,fun _ hz => specialMap_eq_zero_iff A hA hm0 hz,
    specialLeadingPolynomial_homogeneous A m,fun z j => specialLeadingPolynomial_eval A m j z,
    specialLeadingMap_eq_zero_iff A hA hm0,specialMap_leading_remainder A m,
    fun _ hR hR1 => specialTau_compact_closure A hA hm0 hR hR1⟩

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.EuclideanSpecialMap -/
section
namespace OAI

namespace SymmetricMahler
open Real Complex Set Filter Finset Asymptotics
open scoped Topology
variable {n N : ℕ}

noncomputable def euclideanCoordinates : Mahler.ComplexEuclidean n ≃L[ℂ] (Fin n → ℂ) :=
  PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)

noncomputable def euclideanStripDomain (A : Matrix (Fin N) (Fin n) ℝ) :
    Set (Mahler.ComplexEuclidean n) := euclideanCoordinates ⁻¹' complexStripDomain A

noncomputable def euclideanSpecialMap (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ)
    (j : Fin N) (z : Mahler.ComplexEuclidean n) : ℂ :=
  specialMap A m (euclideanCoordinates z) j

lemma euclideanSpecialTau (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ)
    (z : Mahler.ComplexEuclidean n) :
    Mahler.tau (euclideanSpecialMap A m) z = specialTau A m (euclideanCoordinates z) := by
  simp only [Mahler.tau,euclideanSpecialMap,specialTau,Complex.normSq_eq_norm_sq]

lemma differentiableOn_euclideanSpecialMap (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ)
    (j : Fin N) : DifferentiableOn ℂ (euclideanSpecialMap A m j) (euclideanStripDomain A) := by
  have h := differentiableOn_pi.mp (differentiableOn_specialMap A m) j
  exact h.comp euclideanCoordinates.differentiable.differentiableOn (fun z hz => hz)

lemma euclideanSpecial_remainder (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ) :
    IsBigO (𝓝[≠] (0 : Mahler.ComplexEuclidean n))
      (fun z => (WithLp.toLp 2 (fun j => euclideanSpecialMap A m j z -
        MvPolynomial.eval (fun i => z i) (specialLeadingPolynomial A m j)) :
          Mahler.ComplexEuclidean N)) (fun z => ‖z‖ ^ (m + 1)) := by
  have ht : Tendsto (euclideanCoordinates (n := n)) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [map_zero] using
      ((euclideanCoordinates (n := n)).continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hcomp := (specialMap_leading_remainder A m).comp_tendsto ht
  have hnorm := (euclideanCoordinates.toContinuousLinearMap.isBigO_id
    (𝓝[≠] (0 : Mahler.ComplexEuclidean n))).norm_norm.pow (m+1)
  have hout := (euclideanCoordinates (n := N)).symm.isBigO_comp
    (fun z : Mahler.ComplexEuclidean n => specialMap A m (euclideanCoordinates z) -
      specialLeadingMap A m (euclideanCoordinates z)) (𝓝[≠] 0)
  have h := hout.trans (hcomp.trans hnorm)
  simpa only [euclideanSpecialMap,specialLeadingPolynomial_eval,euclideanCoordinates,
    PiLp.coe_continuousLinearEquiv,PiLp.coe_symm_continuousLinearEquiv,Pi.sub_apply] using! h

lemma euclideanSpecial_compact_closure (A : Matrix (Fin N) (Fin n) ℝ)
    (hA : Function.Injective (measurement A)) {m : ℕ} (hm : 0 < m)
    {R : ℝ} (hR : 0 < R) (hR1 : R < 1) :
    IsCompact (closure (euclideanStripDomain A ∩ {z | Mahler.tau (euclideanSpecialMap A m) z < R})) ∧
      closure (euclideanStripDomain A ∩ {z | Mahler.tau (euclideanSpecialMap A m) z < R}) ⊆
        euclideanStripDomain A := by
  have h := specialTau_compact_closure A hA hm hR hR1
  let S := {z | z ∈ complexStripDomain A ∧ specialTau A m z < R}
  let K := (euclideanCoordinates (n := n)) ⁻¹' closure S
  have hK : IsCompact K := euclideanCoordinates.toHomeomorph.isCompact_preimage.mpr h.1
  have hs : euclideanStripDomain A ∩ {z | Mahler.tau (euclideanSpecialMap A m) z < R} ⊆ K := by
    intro z hz
    apply subset_closure
    exact ⟨hz.1,by simpa only [euclideanSpecialTau,mem_ofPred_eq] using hz.2⟩
  have hclosure := closure_minimal hs hK.isClosed
  exact ⟨hK.of_isClosed_subset isClosed_closure hclosure,fun z hz => h.2 (hclosure hz)⟩

/-- The mass hypotheses hold
for the special map, including the Euclidean Taylor estimate. -/
theorem euclideanSpecial_massHypotheses (A : Matrix (Fin N) (Fin n) ℝ)
    (hn : 1 ≤ n) (hA : Function.Injective (measurement A)) {m : ℕ} (hm : 2 ≤ m) :
    Mahler.MassHypotheses n N m (euclideanStripDomain A)
      (euclideanSpecialMap A m) (specialLeadingPolynomial A m) := by
  have hm0 : 0 < m := by omega
  refine ⟨hn,by omega,?_,?_,differentiableOn_euclideanSpecialMap A m,?_,
    specialLeadingPolynomial_homogeneous A m,?_,euclideanSpecial_remainder A m,?_⟩
  · exact (isOpen_complexStripDomain A).preimage euclideanCoordinates.continuous
  · change euclideanCoordinates 0 ∈ complexStripDomain A
    simpa only [map_zero] using zero_mem_complexStripDomain A
  · intro z hz
    have h := specialMap_eq_zero_iff A hA hm0 hz
    constructor
    · intro hf
      have he := h.mp (funext hf)
      exact euclideanCoordinates.injective (he.trans (map_zero _).symm)
    · intro hz0 j
      have he := h.mpr (by simp only [hz0,map_zero])
      exact congrFun he j
  · intro z hz
    by_contra h
    push Not at h
    have he : specialLeadingMap A m (euclideanCoordinates z) = 0 := by
      funext j
      simpa only [specialLeadingPolynomial_eval,euclideanCoordinates,PiLp.coe_continuousLinearEquiv,Pi.zero_apply] using! h j
    have hz0 := (specialLeadingMap_eq_zero_iff A hA hm0 _).mp he
    exact hz (euclideanCoordinates.injective (hz0.trans (map_zero _).symm))
  · intro R hR hR1
    exact euclideanSpecial_compact_closure A hA hm0 hR hR1

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.EuclideanRegularLevels -/
section
namespace OAI

namespace SymmetricMahler
open Set Filter
open scoped Topology
variable {n N : ℕ}

noncomputable def euclideanRealCoordinates : Mahler.ComplexEuclidean n ≃L[ℝ]
    ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℂ)).trans complexRealEquiv

lemma euclideanTau_eq_real (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ)
    (z : Mahler.ComplexEuclidean n) :
    Mahler.tau (euclideanSpecialMap A m) z = stripTau A m (euclideanRealCoordinates z) := by
  rw [euclideanSpecialTau,specialTau_eq_stripTau]
  rfl

lemma euclideanDomain_eq_real (A : Matrix (Fin N) (Fin n) ℝ) :
    euclideanStripDomain A = euclideanRealCoordinates ⁻¹' stripDomain A := by
  ext z
  change euclideanCoordinates z ∈ complexStripDomain A ↔ _
  rw [complexStripDomain_eq_preimage]
  rfl

/-- Every positive level remains regular in the exact Euclidean coordinates
used by the mass theorem. This uses the actual special map, without Sard. -/
theorem euclideanSpecial_positive_regular (A : Matrix (Fin N) (Fin n) ℝ)
    (hA : Function.Injective (measurement A)) {m : ℕ} (hm : 0 < m)
    {R : ℝ} (hR : 0 < R) {z : Mahler.ComplexEuclidean n}
    (hz : z ∈ euclideanStripDomain A) (hlevel : Mahler.tau (euclideanSpecialMap A m) z = R) :
    Function.Surjective (fderiv ℝ (Mahler.tau (euclideanSpecialMap A m)) z) := by
  have hzr : euclideanRealCoordinates z ∈ stripDomain A := by
    simpa only [euclideanDomain_eq_real,mem_preimage] using hz
  have hder := (differentiableAt_stripTau A m hzr).hasFDerivAt.comp z
    euclideanRealCoordinates.hasFDerivAt
  have he : Mahler.tau (euclideanSpecialMap A m) =
      fun w => stripTau A m (euclideanRealCoordinates w) := funext (euclideanTau_eq_real A m)
  have hder' : HasFDerivAt (Mahler.tau (euclideanSpecialMap A m))
      ((fderiv ℝ (stripTau A m) (euclideanRealCoordinates z)).comp
        euclideanRealCoordinates.toContinuousLinearMap) z := by
    simpa only [Function.comp_def,← euclideanTau_eq_real] using! hder
  rw [hder'.fderiv]
  have hr := stripTau_positive_regular A hA hm hR hzr
    (by simpa only [euclideanTau_eq_real] using hlevel)
  exact hr.comp euclideanRealCoordinates.surjective

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SpecialJacobian -/
section
namespace OAI

namespace SymmetricMahler
open Real Complex Matrix Set Finset
open scoped Topology
open MahlerConformal
variable {n N : ℕ}

noncomputable def specialRowFactor (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ)
    (z : Fin n → ℂ) (j : Fin N) : ℂ :=
  (m : ℂ)*inverseF (complexRow A j z)^(m-1)*deriv inverseF (complexRow A j z)

noncomputable def specialDerivative (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ)
    (z : Fin n → ℂ) : (Fin n → ℂ) →L[ℂ] (Fin N → ℂ) :=
  ContinuousLinearMap.pi fun j => specialRowFactor A m z j • complexRow A j

/-- The actual holomorphic derivative, with its full m and h' factors. -/
theorem hasFDerivAt_specialMap (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ)
    {z : Fin n → ℂ} (hz : z ∈ complexStripDomain A) :
    HasFDerivAt (specialMap A m) (specialDerivative A m z) z := by
  apply hasFDerivAt_pi.mpr
  intro j
  have hh : HasDerivAt inverseF (deriv inverseF (complexRow A j z)) (complexRow A j z) :=
    (hasDerivAt_inverseF (hz j)).differentiableAt.hasDerivAt
  have h := (hh.pow m).hasFDerivAt.comp z (complexRow A j).hasFDerivAt
  have hc : (ContinuousLinearMap.toSpanSingleton ℂ (specialRowFactor A m z j)).comp (complexRow A j) =
      specialRowFactor A m z j • complexRow A j := by
    ext v
    simp [smul_eq_mul,mul_comm]
  change HasFDerivAt (fun x => inverseF (complexRow A j x)^m)
    (specialRowFactor A m z j • complexRow A j) z
  rw [← hc]
  simpa only [Function.comp_def,Pi.pow_apply,specialRowFactor] using h

noncomputable def specialJacobianMatrix (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ)
    (z : Fin n → ℂ) : Matrix (Fin N) (Fin n) ℂ := fun j k => specialRowFactor A m z j*(A j k : ℂ)

lemma specialJacobianMatrix_derivative (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ)
    (z : Fin n → ℂ) (j : Fin N) (k : Fin n) :
    specialDerivative A m z (Pi.single k 1) j = specialJacobianMatrix A m z j k := by
  simp [specialDerivative,specialJacobianMatrix,complexRow_apply,Pi.single_apply]

lemma specialRowFactor_normSq (A : Matrix (Fin N) (Fin n) ℝ) {m : ℕ} (hm : 1 ≤ m)
    (z : Fin n → ℂ) (j : Fin N) :
    Complex.normSq (specialRowFactor A m z j) =
      hessianWeight m (inverseF (complexRow A j z)) (deriv inverseF (complexRow A j z)) := by
  have he : ((2*(m-1) : ℕ) : ℝ) = 2*(m : ℝ)-2 := by
    rw [Nat.cast_mul,Nat.cast_sub hm]
    norm_num
    ; ring
  unfold specialRowFactor hessianWeight
  rw [Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_natCast,
    map_pow,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,← pow_mul,
    ← Real.rpow_natCast,he]
  ring

theorem specialJacobian_gram (A : Matrix (Fin N) (Fin n) ℝ) {m : ℕ} (hm : 1 ≤ m)
    (z : Fin n → ℂ) :
    (specialJacobianMatrix A m z).conjTranspose * specialJacobianMatrix A m z =
      (weightedGram A (fun j => hessianWeight m (inverseF (complexRow A j z))
        (deriv inverseF (complexRow A j z)))).map (algebraMap ℝ ℂ) := by
  ext i k
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,specialJacobianMatrix,map_mul,
    Matrix.map_apply,weightedGram_apply,map_sum,map_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← specialRowFactor_normSq A hm z j]
  change star (specialRowFactor A m z j*(A j i : ℂ)) *
      (specialRowFactor A m z j*(A j k : ℂ)) =
      (A j i : ℂ)*(Complex.normSq (specialRowFactor A m z j) : ℂ)*(A j k : ℂ)
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [star_mul,Complex.star_def,Complex.conj_ofReal]
  ring

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.PlanarErrorRate -/
section
namespace OAI

namespace SymmetricMahler
open Real Filter
open scoped Topology

noncomputable def planarErrorConstant : ℝ :=
  Real.pi*(2/sqrt (4/Real.pi^2)+sqrt (2/(2/Real.pi^2))*(1+4/exp 1))

lemma planarErrorConstant_pos : 0 < planarErrorConstant := by
  unfold planarErrorConstant
  positivity

/-- The explicit uniform error has inverse-square-root-log
rate, with a constant independent of the point and the vertical section. -/
theorem planarError_rate {m : ℝ} (hm : 3 ≤ m) :
    planarError m ≤ planarErrorConstant/sqrt (log m) := by
  have hm0 : 0 < m := by linarith
  have hl0 : 0 < log m := log_pos (by linarith)
  have hlog : log m ≤ m := (log_le_sub_one_of_pos hm0).trans (by linarith)
  have hi : 1/sqrt m ≤ 1/sqrt (log m) := by
    exact one_div_le_one_div_of_le (sqrt_pos.mpr hl0) (sqrt_le_sqrt hlog)
  have hp := (cutoff_power_bound hm).trans hi
  have hs := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2/sqrt (4/Real.pi^2) by positivity)
  have houter : sqrt (2/((2/Real.pi^2)*log m)) = sqrt (2/(2/Real.pi^2))/sqrt (log m) := by
    rw [← sqrt_div (show 0 ≤ 2/(2/Real.pi^2) by positivity)]
    congr 1
    field_simp
  have henv : errorEnvelope m ≤
      (2/sqrt (4/Real.pi^2)+sqrt (2/(2/Real.pi^2))*(1+4/exp 1))/sqrt (log m) := by
    unfold errorEnvelope
    rw [houter]
    calc
      _ = (2/sqrt (4/Real.pi^2))*(m*(radialCutoff m)^(2*m-3/2 : ℝ)) +
          sqrt (2/(2/Real.pi^2))/sqrt (log m)*(1+4/exp 1) := by ring
      _ ≤ (2/sqrt (4/Real.pi^2))*(1/sqrt (log m)) +
          sqrt (2/(2/Real.pi^2))/sqrt (log m)*(1+4/exp 1) := add_le_add hs le_rfl
      _ = _ := by ring
  unfold planarError
  apply max_le
  · exact div_nonneg planarErrorConstant_pos.le (sqrt_nonneg _)
  · have h := mul_le_mul_of_nonneg_left henv Real.pi_pos.le
    simpa only [planarErrorConstant,mul_div_assoc] using h

lemma planarError_nat_tendsto_zero :
    Tendsto (fun m : ℕ => planarError (m : ℝ)) atTop (𝓝 0) :=
  planarError_tendsto_zero.comp tendsto_natCast_atTop_atTop

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.FiniteStripReduction -/
section
namespace OAI

namespace SymmetricMahler
open Real Complex Set Filter MeasureTheory
open scoped Topology ENNReal
variable {n N : ℕ}

def StripMassBound (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ) : Prop :=
  ENNReal.ofReal ((Real.pi*(m : ℝ))^n/(Nat.factorial n : ℝ)) ≤
    ∫⁻ z in stripSublevel A m, ENNReal.ofReal (stripHessianDet A m z)

/-- Finite-m normalization and polar-volume bound. Construction,
Jacobian, change-of-variables and image estimates follow from the hypotheses;
the only analytic premise is the mass lower bound. -/
theorem finite_strip_product_of_mass (A : Matrix (Fin N) (Fin n) ℝ)
    (hA : Function.Injective (measurement A)) {m : ℕ} (hm : 2 ≤ m)
    (hmass : StripMassBound A m) :
    ENNReal.ofReal ((4 : ℝ)^n/(Nat.factorial n : ℝ)) ≤
      ENNReal.ofReal ((1+(N : ℝ)*planarError m)^n)*
        (volume (stripBody A)*volume (coordinatePolar (stripBody A))) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hpm : 0 < Real.pi*(m : ℝ) := mul_pos Real.pi_pos hm0
  have hc : 0 ≤ (4/(Real.pi*(m : ℝ)))^n := pow_nonneg (by positivity) _
  have he : (4/(Real.pi*(m : ℝ)))^n*((Real.pi*(m : ℝ))^n/(Nat.factorial n : ℝ)) =
      (4 : ℝ)^n/(Nat.factorial n : ℝ) := by
    rw [← mul_div_assoc,← mul_pow,div_mul_cancel₀ _ hpm.ne']
  have himage : ENNReal.ofReal ((4/(Real.pi*(m : ℝ)))^n)*
      (∫⁻ z in stripSublevel A m, ENNReal.ofReal (stripHessianDet A m z)) =
      volume (stripMap A m '' stripSublevel A m) := by
    rw [stripMap_volume_eq A hA hm]
    simp_rw [ENNReal.ofReal_mul hc]
    exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  calc
    _ = ENNReal.ofReal ((4/(Real.pi*(m : ℝ)))^n)*
        ENNReal.ofReal ((Real.pi*(m : ℝ))^n/(Nat.factorial n : ℝ)) := by
      rw [← ENNReal.ofReal_mul hc,he]
    _ ≤ ENNReal.ofReal ((4/(Real.pi*(m : ℝ)))^n)*
        (∫⁻ z in stripSublevel A m, ENNReal.ofReal (stripHessianDet A m z)) :=
      mul_le_mul_of_nonneg_left hmass zero_le
    _ = volume (stripMap A m '' stripSublevel A m) := himage
    _ ≤ volume (stripBody A)*(ENNReal.ofReal ((1+(N : ℝ)*planarError m)^n)*
        volume (coordinatePolar (stripBody A))) := stripMap_volume_le_product A hm
    _ = _ := by ac_rfl

/-- The finite-strip symmetric Mahler inequality follows from the exact
isolated-zero mass bound. No finiteness assumption on either volume is needed
for this extended-nonnegative-real formulation. -/
theorem finite_strip_mahler_of_mass (A : Matrix (Fin N) (Fin n) ℝ)
    (hA : Function.Injective (measurement A))
    (hmass : ∀ m : ℕ, 2 ≤ m → StripMassBound A m) :
    ENNReal.ofReal ((4 : ℝ)^n/(Nat.factorial n : ℝ)) ≤
      volume (stripBody A)*volume (coordinatePolar (stripBody A)) := by
  have hr : Tendsto (fun m : ℕ => (1+(N : ℝ)*planarError m)^n) atTop (𝓝 (1 : ℝ)) := by
    convert (tendsto_const_nhds.add (tendsto_const_nhds.mul planarError_nat_tendsto_zero)).pow n
      using 1 ; norm_num
  have he : Tendsto (fun m : ℕ => ENNReal.ofReal ((1+(N : ℝ)*planarError m)^n)) atTop (𝓝 1) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal hr
  have hlim := ENNReal.Tendsto.mul he (Or.inl one_ne_zero)
    (tendsto_const_nhds (x := volume (stripBody A)*volume (coordinatePolar (stripBody A))))
    (Or.inr ENNReal.one_ne_top)
  simp only [one_mul] at hlim
  exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨2,fun m hm =>
    finite_strip_product_of_mass A hA hm (hmass m hm)⟩)

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SpecialMassBridge -/
section
namespace OAI

namespace SymmetricMahler
open Real Complex Matrix Set Filter Finset MeasureTheory
open scoped Topology ENNReal
open MahlerConformal
variable {n N : ℕ}

/-- Real determinant of the actual holomorphic derivative's Hermitian Gram matrix. -/
noncomputable def specialGramDet (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ) (z : Fin n → ℂ) : ℝ :=
  ((specialJacobianMatrix A m z).conjTranspose * specialJacobianMatrix A m z).det.re

lemma specialGramDet_eq_stripHessianDet (A : Matrix (Fin N) (Fin n) ℝ) {m : ℕ}
    (hm : 1 ≤ m) (z : Fin n → ℂ) :
    specialGramDet A m z = stripHessianDet A m (complexToReal z) := by
  unfold specialGramDet
  rw [specialJacobian_gram A hm z]
  have hd := (algebraMap ℝ ℂ).map_det
    (weightedGram A (fun j => hessianWeight m (inverseF (complexRow A j z))
      (deriv inverseF (complexRow A j z))))
  have hd' := congrArg Complex.re hd.symm
  simpa only [stripHessianDet,complexRow_eq_stripCoordinate,Complex.ofReal_re] using! hd'

noncomputable def specialSublevel (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ) : Set (Fin n → ℂ) :=
  {z | z ∈ complexStripDomain A ∧ specialTau A m z < 1}

lemma specialSublevel_eq_preimage (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ) :
    specialSublevel A m = complexToReal ⁻¹' stripSublevel A m := by
  ext z
  simp only [specialSublevel,stripSublevel,complexStripDomain_eq_preimage,
    specialTau_eq_stripTau,mem_ofPred_eq,Set.mem_preimage,mem_inter_iff]

lemma measurableEmbedding_complexToReal : MeasurableEmbedding (complexToReal (n := n)) :=
  complexRealEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding

theorem specialGram_integral_eq (A : Matrix (Fin N) (Fin n) ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (∫⁻ z in specialSublevel A m, ENNReal.ofReal (specialGramDet A m z)) =
      ∫⁻ z in stripSublevel A m, ENNReal.ofReal (stripHessianDet A m z) := by
  rw [specialSublevel_eq_preimage]
  simp_rw [specialGramDet_eq_stripHessianDet A hm]
  simpa using! (volume_preserving_complexToReal (n := n)).setLIntegral_comp_preimage_emb
    (measurableEmbedding_complexToReal (n := n))
    (fun z => ENNReal.ofReal (stripHessianDet A m z)) (stripSublevel A m)

/-- The n! factor converts the complex mass inequality into
the mass premise for the finite-strip reduction. -/
theorem stripMassBound_of_special_gram_mass (A : Matrix (Fin N) (Fin n) ℝ)
    {m : ℕ} (hm : 2 ≤ m)
    (hmass : ENNReal.ofReal ((Real.pi*(m : ℝ))^n) ≤
      ∫⁻ z in specialSublevel A m, ENNReal.ofReal ((Nat.factorial n : ℝ)*specialGramDet A m z)) :
    StripMassBound A m := by
  have hf : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have hI : (∫⁻ z in specialSublevel A m, ENNReal.ofReal ((Nat.factorial n : ℝ)*specialGramDet A m z)) =
      ENNReal.ofReal (Nat.factorial n : ℝ)*
        (∫⁻ z in stripSublevel A m, ENNReal.ofReal (stripHessianDet A m z)) := by
    simp_rw [ENNReal.ofReal_mul hf.le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,specialGram_integral_eq A (by omega)]
  rw [hI] at hmass
  apply (ENNReal.mul_le_mul_iff_right (show ENNReal.ofReal (Nat.factorial n : ℝ) ≠ 0 by positivity)
    ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul hf.le]
  have he : (Nat.factorial n : ℝ)*((Real.pi*(m : ℝ))^n/(Nat.factorial n : ℝ)) =
      (Real.pi*(m : ℝ))^n := by field_simp
  rw [he]
  exact hmass

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.EuclideanMassDensity -/
section
namespace OAI

namespace SymmetricMahler
open Real Complex Matrix Set MeasureTheory
open scoped Topology ENNReal
variable {n N : ℕ}

lemma euclideanSpecial_jacobian (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ)
    {z : Mahler.ComplexEuclidean n} (hz : z ∈ euclideanStripDomain A) :
    Mahler.jacobian (euclideanSpecialMap A m) z
      (fun i => EuclideanSpace.single i (1 : ℂ)) =
        specialJacobianMatrix A m (euclideanCoordinates z) := by
  ext j k
  have hj := hasFDerivAt_pi.mp (hasFDerivAt_specialMap A m hz) j
  have hd := hj.comp z euclideanCoordinates.hasFDerivAt
  change HasFDerivAt (euclideanSpecialMap A m j) _ z at hd
  change fderiv ℂ (euclideanSpecialMap A m j) z (EuclideanSpace.single k 1) = _
  rw [hd.fderiv]
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    euclideanCoordinates,PiLp.coe_continuousLinearEquiv,PiLp.ofLp_single] using!
      specialJacobianMatrix_derivative A m (euclideanCoordinates z) j k

/-- The complex Hessian has precisely the
n! times Gram-determinant density used in the finite-strip mass bridge. -/
theorem euclideanSpecial_massDensity (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ)
    {z : Mahler.ComplexEuclidean n} (hz : z ∈ euclideanStripDomain A) :
    Mahler.massDensity (euclideanSpecialMap A m) z =
      (Nat.factorial n : ℝ) * specialGramDet A m (euclideanCoordinates z) := by
  unfold Mahler.massDensity Mahler.sourceHessian
  rw [Matrix.det_transpose,Mahler.complexHessian_energy_eq_gram_of_open
    (fun i => EuclideanSpace.single i (1 : ℂ))
    ((isOpen_complexStripDomain A).preimage euclideanCoordinates.continuous) hz
    (differentiableOn_euclideanSpecialMap A m),euclideanSpecial_jacobian A m hz]
  rfl

/-- Measure transport converts the complex Euclidean mass integral
to the real-coordinate integral. The integrands and domains are
those of the general mass theorem and the finite-strip construction. -/
theorem euclideanSpecial_massIntegral
    (hvolume : MeasurePreserving (euclideanCoordinates (n := n)))
    (A : Matrix (Fin N) (Fin n) ℝ) (m : ℕ) :
    Mahler.massIntegral (euclideanStripDomain A) (euclideanSpecialMap A m) =
      ∫⁻ z in specialSublevel A m,
        ENNReal.ofReal ((Nat.factorial n : ℝ) * specialGramDet A m z) := by
  have hset : euclideanStripDomain A ∩ {z | Mahler.tau (euclideanSpecialMap A m) z < 1} =
      euclideanCoordinates ⁻¹' specialSublevel A m := by
    ext z
    simp only [euclideanStripDomain,specialSublevel,euclideanSpecialTau,
      mem_inter_iff,Set.mem_preimage,mem_ofPred_eq]
  have hmeas : MeasurableSet (euclideanStripDomain A ∩
      {z | Mahler.tau (euclideanSpecialMap A m) z < 1}) := by
    rw [hset,specialSublevel_eq_preimage]
    exact (isOpen_stripSublevel A m).measurableSet.preimage
      (complexRealEquiv.continuous.comp euclideanCoordinates.continuous).measurable
  unfold Mahler.massIntegral
  calc
    _ = ∫⁻ z in euclideanStripDomain A ∩ {z | Mahler.tau (euclideanSpecialMap A m) z < 1},
        ENNReal.ofReal ((Nat.factorial n : ℝ) * specialGramDet A m (euclideanCoordinates z)) := by
      apply setLIntegral_congr_fun hmeas
      intro z hz
      dsimp only
      rw [euclideanSpecial_massDensity A m hz.1]
    _ = _ := by
      rw [hset]
      simpa using! hvolume.setLIntegral_comp_preimage_emb
        euclideanCoordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun z => ENNReal.ofReal ((Nat.factorial n : ℝ) * specialGramDet A m z))
        (specialSublevel A m)

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ComplexVolume -/
section
namespace OAI

open MeasureTheory WithLp
open scoped ENNReal
namespace SymmetricMahler

variable (n : ℕ)

/-- Realification with the Euclidean norm on both groups of real coordinates. -/
noncomputable def complexEuclideanRealification :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  toFun z := toLp 2 (toLp 2 (fun i => (z i).re), toLp 2 (fun i => (z i).im))
  invFun z := toLp 2 (fun i => ⟨(ofLp z).1 i, (ofLp z).2 i⟩)
  left_inv z := by ext i; rfl
  right_inv z := by rfl
  map_add' z w := by rfl
  map_smul' c z := by
    apply ofLp_injective 2
    apply Prod.ext <;> ext i <;> simp
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (z i).re ^ 2 + (z i).im ^ 2 = ‖z i‖ ^ 2
    simpa only [Complex.normSq_apply, pow_two] using (Complex.sq_norm (z i)).symm

/-- Euclidean complex coordinates to separated real coordinates, with exact volume. -/
theorem volume_preserving_complexEuclidean_split :
    MeasurePreserving (fun z : EuclideanSpace ℂ (Fin n) =>
      ((fun i => (z i).re), (fun i => (z i).im))) := by
  have h := ((PiLp.volume_preserving_ofLp (Fin n)).prod
      (PiLp.volume_preserving_ofLp (Fin n))).comp
    ((WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).comp
      (complexEuclideanRealification n).measurePreserving)
  exact h

/-- Forgetting the L2 wrapper on complex coordinates preserves standard volume. -/
theorem volume_preserving_complex_ofLp :
    MeasurePreserving (@WithLp.ofLp 2 (Fin n → ℂ)) := by
  have hsplit := volume_preserving_complexEuclidean_split n
  have hjoin := (volume_preserving_pi (ι := Fin n)
    (fun _ => Complex.volume_preserving_equiv_real_prod.symm)).comp
      (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm
  convert hjoin.comp hsplit using 1
  ext z i
  rfl

/-- The inverse transport from coordinate product volume to Euclidean volume. -/
theorem volume_preserving_complex_toLp :
    MeasurePreserving (@WithLp.toLp 2 (Fin n → ℂ)) :=
  (show MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm volume volume from
    volume_preserving_complex_ofLp n).symm

/-- Explicit equality of the two measures, with scale factor exactly one. -/
theorem map_volume_complex_ofLp :
    Measure.map (@WithLp.ofLp 2 (Fin n → ℂ))
      (volume : Measure (EuclideanSpace ℂ (Fin n))) =
        (volume : Measure (Fin n → ℂ)) :=
  (volume_preserving_complex_ofLp n).map_eq

/-- Arbitrary nonnegative densities transport without finiteness assumptions. -/
theorem lintegral_complex_ofLp (g : (Fin n → ℂ) → ℝ≥0∞) :
    (∫⁻ z : EuclideanSpace ℂ (Fin n), g (WithLp.ofLp z)) = ∫⁻ z, g z :=
  (volume_preserving_complex_ofLp n).lintegral_comp_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm.measurableEmbedding g

/-- Restricted density integrals agree on the literal preimage domain.
No measurability or finite-mass premise is needed because this is an equivalence. -/
theorem setLIntegral_complex_ofLp (S : Set (Fin n → ℂ))
    (g : (Fin n → ℂ) → ℝ≥0∞) :
    (∫⁻ z in (@WithLp.ofLp 2 (Fin n → ℂ)) ⁻¹' S, g (WithLp.ofLp z)) =
      ∫⁻ z in S, g z :=
  (volume_preserving_complex_ofLp n).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm.measurableEmbedding g S

/-- The opposite direction lets a Euclidean density be integrated in coordinates. -/
theorem setLIntegral_complex_toLp (S : Set (EuclideanSpace ℂ (Fin n)))
    (g : EuclideanSpace ℂ (Fin n) → ℝ≥0∞) :
    (∫⁻ z in (@WithLp.toLp 2 (Fin n → ℂ)) ⁻¹' S, g (WithLp.toLp 2 z)) =
      ∫⁻ z in S, g z :=
  (volume_preserving_complex_toLp n).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℂ)).measurableEmbedding g S

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ConvexApproximation -/
section
namespace OAI

/-! Finite-strip approximation with coordinate definitions of the convex body and its polar. -/
namespace SymmetricMahler
open Set Finset MeasureTheory Filter
open scoped Topology
variable {I J : Type*} [Fintype I] [Fintype J]

lemma continuous_pairing (x : I → ℝ) : Continuous (fun p : I → ℝ => ∑ i, p i * x i) := by
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const)

lemma coordinatePolar_antitone {K L : Set (I → ℝ)} (h : K ⊆ L) :
    coordinatePolar L ⊆ coordinatePolar K := fun _ hp x hx => hp x (h hx)

lemma zero_mem_coordinatePolar (K : Set (I → ℝ)) : (0 : I → ℝ) ∈ coordinatePolar K := by
  intro x hx
  simp

lemma isClosed_coordinatePolar (K : Set (I → ℝ)) : IsClosed (coordinatePolar K) := by
  have heq : coordinatePolar K = ⋂ x ∈ K, {p | (∑ i, p i*x i) ≤ 1} := by
    ext p
    simp [coordinatePolar]
  rw [heq]
  exact isClosed_biInter (fun x hx => isClosed_le (continuous_pairing x) continuous_const)

lemma pairing_of_dual [DecidableEq I] (f : (I → ℝ) →L[ℝ] ℝ) (x : I → ℝ) :
    (∑ i, f (Pi.single i 1) * x i) = f x := by
  have hx : (∑ i, x i • Pi.single i (1 : ℝ)) = x := by
    ext j
    simp [Pi.single_apply]
  conv_rhs => rw [← hx, map_sum]
  apply sum_congr rfl
  intro i hi
  rw [map_smul]
  simp only [smul_eq_mul]
  rw [mul_comm]

/-- Strict separation normalized by a positive separator level. The origin
membership makes that level positive, without assuming a supporting maximum. -/
theorem exists_coordinatePolar_separator [DecidableEq I] {K : Set (I → ℝ)}
    (hconv : Convex ℝ K) (hclosed : IsClosed K) (hzero : (0 : I → ℝ) ∈ K)
    {x : I → ℝ} (hx : x ∉ K) :
    ∃ p ∈ coordinatePolar K, 1 < ∑ i, p i * x i := by
  obtain ⟨f, u, hu, hux⟩ := geometric_hahn_banach_closed_point hconv hclosed hx
  have hu0 : 0 < u := by simpa using hu 0 hzero
  refine ⟨fun i => f (Pi.single i 1) / u, ?_, ?_⟩
  · intro v hv
    simp only [div_mul_eq_mul_div, ← sum_div, pairing_of_dual]
    exact (div_le_one hu0).mpr (hu v hv).le
  · simp only [div_mul_eq_mul_div, ← sum_div, pairing_of_dual]
    exact (one_lt_div hu0).mpr hux

lemma polar_pairing_abs {K : Set (I → ℝ)} (hsym : ∀ x ∈ K, -x ∈ K)
    {p : I → ℝ} (hp : p ∈ coordinatePolar K) {x : I → ℝ} (hx : x ∈ K) :
    |∑ i, p i * x i| ≤ 1 := by
  refine abs_le.mpr ⟨?_, hp x hx⟩
  have h := hp (-x) (hsym x hx)
  simp only [Pi.neg_apply, mul_neg, sum_neg_distrib] at h
  linarith

/-- Dense polar constraints recover the original closed convex set. -/
theorem dense_polar_strips_intersection [DecidableEq I] {K : Set (I → ℝ)}
    (hconv : Convex ℝ K) (hclosed : IsClosed K) (hzero : (0 : I → ℝ) ∈ K)
    (hsym : ∀ x ∈ K, -x ∈ K)
    (a : ℕ → coordinatePolar K) (ha : DenseRange a) :
    {x : I → ℝ | ∀ j, |∑ i, (a j).val i * x i| ≤ 1} = K := by
  ext x
  constructor
  · intro hx
    by_contra hxK
    obtain ⟨p, hp, hpx⟩ := exists_coordinatePolar_separator hconv hclosed hzero hxK
    let C : Set (coordinatePolar K) := {q | (∑ i, q.val i * x i) ≤ 1}
    have hC : IsClosed C :=
      isClosed_le ((continuous_pairing x).comp continuous_subtype_val) continuous_const
    have hr : Set.range a ⊆ C := by
      rintro _ ⟨j, rfl⟩
      exact (le_abs_self _).trans (hx j)
    have hpC : (⟨p, hp⟩ : coordinatePolar K) ∈ C := by
      rw [← hC.closure_eq]
      exact closure_mono hr (ha ⟨p, hp⟩)
    exact (not_le_of_gt hpx) hpC
  · intro hx j
    exact polar_pairing_abs hsym (a j).property hx

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ConvexGeometry -/
section
namespace OAI

namespace SymmetricMahler
open Set Finset MeasureTheory Filter
open scoped Topology
variable {I J : Type*} [fintypeI : Fintype I] [fintypeJ : Fintype J] [decidableEqI : DecidableEq I]

omit fintypeI decidableEqI in
/-- The center of an origin-symmetric convex set with interior is interior. -/
theorem zero_mem_interior_of_symmetric [Fintype I] [DecidableEq I] {K : Set (I → ℝ)} (hconv : Convex ℝ K)
    (hsym : ∀ x ∈ K, -x ∈ K) (hint : (interior K).Nonempty) :
    (0 : I → ℝ) ∈ interior K := by
  obtain ⟨x, hx⟩ := hint
  have h := hconv.combo_interior_self_mem_interior hx (hsym x (interior_subset hx))
    (a := (1/2 : ℝ)) (b := (1/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  simpa using h

/-- Compactness supplies small nonzero coordinate rows in the polar. -/
theorem exists_coordinate_rows {K : Set (I → ℝ)} (hK : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ i : I, Pi.single i c ∈ coordinatePolar K := by
  obtain ⟨R, hR, hb⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨R⁻¹, inv_pos.mpr hR, ?_⟩
  intro i x hx
  have hxi : x i ≤ R := (le_abs_self _).trans ((norm_le_pi_norm x i).trans (hb x hx))
  have hbound : R⁻¹ * x i ≤ (1 : ℝ) := by
    rw [inv_mul_le_iff₀ hR]
    simpa using hxi
  simpa [Pi.single_apply] using hbound

omit fintypeJ decidableEqI in
/-- Finite strip constraints form a closed set. -/
theorem isClosed_stripBody [Fintype J] [DecidableEq I] (A : J → I → ℝ) : IsClosed (stripBody A) := by
  have he : stripBody A = ⋂ j, {x | |measurement A x j| ≤ 1} := by
    ext x
    simp [stripBody]
  rw [he]
  refine isClosed_iInter (fun j => isClosed_le ?_ continuous_const)
  exact (continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))).abs

/-- Independent coordinate rows followed by a finite prefix of polar rows. -/
def approximationRows (c : ℝ) (a : ℕ → I → ℝ) (N : ℕ) : (I ⊕ Fin N) → I → ℝ :=
  Sum.elim (fun i => Pi.single i c) (fun j => a j)

lemma approximationRows_basis (c : ℝ) (a : ℕ → I → ℝ) (N : ℕ) (x : I → ℝ) (i : I) :
    measurement (approximationRows c a N) x (.inl i) = c * x i := by
  simp [measurement, approximationRows, Pi.single_apply]

lemma approximationRows_sequence (c : ℝ) (a : ℕ → I → ℝ) (N : ℕ) (x : I → ℝ) (j : Fin N) :
    measurement (approximationRows c a N) x (.inr j) = ∑ i, a j i * x i := rfl

/-- The first rows alone ensure full rank of every finite matrix. -/
theorem approximationRows_injective (c : ℝ) (hc : c ≠ 0) (a : ℕ → I → ℝ) (N : ℕ) :
    Function.Injective (measurement (approximationRows c a N)) := by
  intro x y h
  ext i
  have hi := congrFun h (.inl i)
  simp only [approximationRows_basis] at hi
  exact mul_left_cancel₀ hc hi

lemma stripBody_approximationRows_mem (c : ℝ) (a : ℕ → I → ℝ) (N : ℕ) (x : I → ℝ) :
    x ∈ stripBody (approximationRows c a N) ↔
      (∀ i, |c*x i| ≤ 1) ∧ (∀ j < N, |∑ i, a j i*x i| ≤ 1) := by
  constructor
  · intro hx
    refine ⟨fun i => ?_, fun j hj => ?_⟩
    · simpa only [approximationRows_basis] using hx (.inl i)
    · exact hx (.inr ⟨j, hj⟩)
  · rintro ⟨hb, hs⟩ (i | j)
    · simpa only [approximationRows_basis] using hb i
    · exact hs j j.isLt

/-- A single fixed coordinate box bounds every approximating strip body. -/
theorem approximation_subset_box {c : ℝ} (hc : 0 < c) (a : ℕ → I → ℝ) (N : ℕ) :
    stripBody (approximationRows c a N) ⊆ Icc (fun _ => -c⁻¹) (fun _ => c⁻¹) := by
  intro x hx
  have hb := (stripBody_approximationRows_mem c a N x).mp hx |>.1
  have hi : ∀ i, |x i| ≤ c⁻¹ := by
    intro i
    have h := hb i
    rw [abs_mul, abs_of_pos hc] at h
    simpa using (le_inv_mul_iff₀ hc).mpr h
  exact ⟨fun i => (abs_le.mp (hi i)).1, fun i => (abs_le.mp (hi i)).2⟩

theorem isCompact_approximation {c : ℝ} (hc : 0 < c) (a : ℕ → I → ℝ) (N : ℕ) :
    IsCompact (stripBody (approximationRows c a N)) :=
  isCompact_Icc.of_isClosed_subset (isClosed_stripBody _) (approximation_subset_box hc a N)

lemma approximation_antitone (c : ℝ) (a : ℕ → I → ℝ) :
    Antitone (fun N => stripBody (approximationRows c a N)) := by
  intro M N hMN x hx
  rw [stripBody_approximationRows_mem] at hx ⊢
  exact ⟨hx.1, fun j hj => hx.2 j (lt_of_lt_of_le hj hMN)⟩

/-- The polar of a symmetric body is bounded because K contains a ball. -/
theorem isCompact_coordinatePolar {K : Set (I → ℝ)}
    (hsym : ∀ x ∈ K, -x ∈ K) (hzero : (0 : I → ℝ) ∈ interior K) :
    IsCompact (coordinatePolar K) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzero)
  have hb : ∀ i : I, Pi.single i (r/2) ∈ K := by
    intro i
    apply hball
    simp only [Metric.mem_ball, dist_zero_right, Pi.norm_single, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]
    linarith
  apply (isCompact_Icc : IsCompact
    (Icc (fun _ : I => -(r/2)⁻¹) (fun _ => (r/2)⁻¹))).of_isClosed_subset
    (isClosed_coordinatePolar K)
  intro p hp
  have hpi : ∀ i, |p i| ≤ (r/2)⁻¹ := by
    intro i
    have h := polar_pairing_abs hsym hp (hb i)
    simp [Pi.single_apply, abs_mul, abs_of_pos (half_pos hr)] at h
    have h' : (r/2)*|p i| ≤ 1 := by nlinarith
    simpa using (le_inv_mul_iff₀ (half_pos hr)).mpr h'
  exact ⟨fun i => (abs_le.mp (hpi i)).1, fun i => (abs_le.mp (hpi i)).2⟩

lemma subset_approximation {K : Set (I → ℝ)} (hsym : ∀ x ∈ K, -x ∈ K)
    (c : ℝ) (hcK : ∀ i, Pi.single i c ∈ coordinatePolar K)
    (a : ℕ → coordinatePolar K) (N : ℕ) :
    K ⊆ stripBody (approximationRows c (fun j => (a j).val) N) := by
  intro x hx j
  cases j with
  | inl i => exact polar_pairing_abs hsym (hcK i) hx
  | inr j => exact polar_pairing_abs hsym (a j).property hx

/-- The common intersection is literally K, including the fixed initial rows. -/
theorem iInter_approximation {K : Set (I → ℝ)} (hconv : Convex ℝ K)
    (hclosed : IsClosed K) (hzero : (0 : I → ℝ) ∈ K) (hsym : ∀ x ∈ K, -x ∈ K)
    (c : ℝ) (hcK : ∀ i, Pi.single i c ∈ coordinatePolar K)
    (a : ℕ → coordinatePolar K) (ha : DenseRange a) :
    (⋂ N, stripBody (approximationRows c (fun j => (a j).val) N)) = K := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [← dense_polar_strips_intersection hconv hclosed hzero hsym a ha]
    intro j
    have h := mem_iInter.mp hx (j+1)
    exact h (.inr ⟨j, Nat.lt_succ_self j⟩)
  · exact subset_iInter (fun N => subset_approximation hsym c hcK a N)

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ConvexTransfer -/
section
namespace OAI

namespace SymmetricMahler
open Set Finset MeasureTheory Filter
open scoped Topology
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Continuity from above applies to the actual decreasing strip bodies. -/
theorem tendsto_volume_approximation {K : Set (I → ℝ)} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hzero : (0 : I → ℝ) ∈ K) (hsym : ∀ x ∈ K, -x ∈ K)
    {c : ℝ} (hc : 0 < c) (hcK : ∀ i, Pi.single i c ∈ coordinatePolar K)
    (a : ℕ → coordinatePolar K) (ha : DenseRange a) :
    Tendsto (fun N => (volume (stripBody (approximationRows c (fun j => (a j).val) N))).toReal)
      atTop (𝓝 (volume K).toReal) := by
  have hlim := tendsto_measure_iInter_atTop (μ := (volume : Measure (I → ℝ)))
    (fun N => (isClosed_stripBody (approximationRows c (fun j => (a j).val) N)).measurableSet.nullMeasurableSet)
    (approximation_antitone c (fun j => (a j).val))
    ⟨0, (isCompact_approximation hc (fun j => (a j).val) 0).measure_ne_top⟩
  rw [iInter_approximation hconv hK.isClosed hzero hsym c hcK a ha] at hlim
  exact (ENNReal.tendsto_toReal hK.measure_ne_top).comp hlim

theorem arbitrary_body_bound_of_finite_strips {K : Set (I → ℝ)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hsym : ∀ x ∈ K, -x ∈ K)
    (hint : (interior K).Nonempty) (C : ℝ)
    (hfinite : ∀ N (A : (I ⊕ Fin N) → I → ℝ), Function.Injective (measurement A) →
      C ≤ (volume (stripBody A)).toReal * (volume (coordinatePolar (stripBody A))).toReal) :
    C ≤ (volume K).toReal * (volume (coordinatePolar K)).toReal := by
  have hz := zero_mem_interior_of_symmetric hconv hsym hint
  have hpol := isCompact_coordinatePolar hsym hz
  obtain ⟨c, hc, hcK⟩ := exists_coordinate_rows hK
  let : Nonempty (coordinatePolar K) := ⟨⟨0, zero_mem_coordinatePolar K⟩⟩
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq (coordinatePolar K)
  have hlim := tendsto_volume_approximation hK hconv (interior_subset hz) hsym hc hcK a ha
  apply ge_of_tendsto (hlim.mul_const (volume (coordinatePolar K)).toReal)
  apply Eventually.of_forall
  intro N
  have hsub := subset_approximation hsym c hcK a N
  have hmono : (volume (coordinatePolar (stripBody (approximationRows c (fun j => (a j).val) N)))).toReal
      ≤ (volume (coordinatePolar K)).toReal :=
    ENNReal.toReal_mono hpol.measure_ne_top (measure_mono (coordinatePolar_antitone hsub))
  exact (hfinite N _ (approximationRows_injective c hc.ne' _ N)).trans
    (mul_le_mul_of_nonneg_left hmono ENNReal.toReal_nonneg)

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ConvexCompletion -/
section
namespace OAI

namespace SymmetricMahler
open Set Finset MeasureTheory Filter
open scoped Topology
variable {I J J' : Type*} [Fintype I] [fintypeJ : Fintype J] [fintypeJPrime : Fintype J'] [decidableEqI : DecidableEq I]

omit fintypeJ decidableEqI in
lemma convex_stripBody [Fintype J] [DecidableEq I] (A : J → I → ℝ) : Convex ℝ (stripBody A) := by
  intro x hx y hy a b ha hb hab j
  have he : measurement A (a • x + b • y) j =
      a * measurement A x j + b * measurement A y j := by
    simp only [measurement, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      sum_add_distrib, mul_sum]
    apply congrArg₂ (· + ·) <;> apply sum_congr rfl <;> intros <;> ring
  rw [he]
  calc
    |a * measurement A x j + b * measurement A y j| ≤
        |a * measurement A x j| + |b * measurement A y j| := abs_add_le _ _
    _ = a * |measurement A x j| + b * |measurement A y j| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add
      (mul_le_mul_of_nonneg_left (hx j) ha) (mul_le_mul_of_nonneg_left (hy j) hb)
    _ = 1 := by linarith

omit fintypeJ decidableEqI in
lemma symmetric_stripBody [Fintype J] [DecidableEq I] (A : J → I → ℝ) : ∀ x ∈ stripBody A, -x ∈ stripBody A := by
  intro x hx j
  simpa [measurement, mul_neg, sum_neg_distrib] using hx j

omit fintypeJ fintypeJPrime decidableEqI in
lemma stripBody_reindex [Fintype J] [Fintype J'] [DecidableEq I] (A : J → I → ℝ) (e : J' ≃ J) :
    stripBody (fun j => A (e j)) = stripBody A := by
  ext x
  constructor
  · intro hx j
    simpa only [measurement, e.apply_symm_apply] using hx (e.symm j)
  · intro hx j
    exact hx (e j)

omit fintypeJ fintypeJPrime decidableEqI in
lemma measurement_reindex_injective [Fintype J] [Fintype J'] [DecidableEq I] (A : J → I → ℝ) (e : J' ≃ J)
    (hA : Function.Injective (measurement A)) :
    Function.Injective (measurement (fun j => A (e j))) := by
  intro x y h
  apply hA
  funext j
  simpa only [measurement, e.apply_symm_apply] using congrFun h (e.symm j)

/-- The arbitrary-body bound follows from finite-matrix bounds indexed by Fin N rows. -/
theorem arbitrary_body_bound_of_fin_matrices {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hsym : ∀ x ∈ K, -x ∈ K)
    (hint : (interior K).Nonempty) (C : ℝ)
    (hfinite : ∀ N (A : Fin N → Fin n → ℝ), Function.Injective (measurement A) →
      C ≤ (volume (stripBody A)).toReal * (volume (coordinatePolar (stripBody A))).toReal) :
    C ≤ (volume K).toReal * (volume (coordinatePolar K)).toReal := by
  apply arbitrary_body_bound_of_finite_strips hK hconv hsym hint C
  intro N A hA
  let e := (Fintype.equivFin (Fin n ⊕ Fin N)).symm
  have h := hfinite _ (fun j => A (e j)) (measurement_reindex_injective A e hA)
  rwa [stripBody_reindex] at h

theorem symmetric_mahler_of_finite_strips {n : ℕ} (_hn : 1 ≤ n)
    (hfinite : ∀ N (A : Fin N → Fin n → ℝ), Function.Injective (measurement A) →
      (4 : ℝ)^n / (Nat.factorial n : ℝ) ≤
        (volume (stripBody A)).toReal * (volume (coordinatePolar (stripBody A))).toReal)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hsym : ∀ x ∈ K, -x ∈ K) (hint : (interior K).Nonempty) :
    (4 : ℝ)^n / (Nat.factorial n : ℝ) ≤
      (volume K).toReal * (volume (coordinatePolar K)).toReal :=
  arbitrary_body_bound_of_fin_matrices hK hconv hsym hint _ hfinite

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ConvexSequence -/
section
namespace OAI

namespace SymmetricMahler
open Set Finset MeasureTheory Filter
open scoped Topology
variable {n : ℕ} {K : Set (Fin n → ℝ)}

def prependPolarBasis (c : ℝ) (hcK : ∀ i : Fin n, Pi.single i c ∈ coordinatePolar K)
    (a : ℕ → coordinatePolar K) (j : ℕ) : coordinatePolar K :=
  if h : j < n then ⟨Pi.single ⟨j, h⟩ c, hcK ⟨j, h⟩⟩ else a (j-n)

lemma prependPolarBasis_first (c : ℝ) (hcK : ∀ i : Fin n, Pi.single i c ∈ coordinatePolar K)
    (a : ℕ → coordinatePolar K) (i : Fin n) :
    (prependPolarBasis c hcK a i).val = Pi.single i c := by
  simp [prependPolarBasis, i.isLt]

lemma prependPolarBasis_tail (c : ℝ) (hcK : ∀ i : Fin n, Pi.single i c ∈ coordinatePolar K)
    (a : ℕ → coordinatePolar K) (j : ℕ) :
    prependPolarBasis c hcK a (n+j) = a j := by
  simp [prependPolarBasis, show ¬n+j < n by omega]

lemma denseRange_prependPolarBasis (c : ℝ) (hcK : ∀ i : Fin n, Pi.single i c ∈ coordinatePolar K)
    (a : ℕ → coordinatePolar K) (ha : DenseRange a) :
    DenseRange (prependPolarBasis c hcK a) := by
  apply ha.mono
  rintro p ⟨j, rfl⟩
  exact ⟨n+j, prependPolarBasis_tail c hcK a j⟩

/-- The first n terms of the sequence are linearly independent. -/
lemma linearIndependent_prependPolarBasis (c : ℝ) (hc : c ≠ 0)
    (hcK : ∀ i : Fin n, Pi.single i c ∈ coordinatePolar K) (a : ℕ → coordinatePolar K) :
    LinearIndependent ℝ (fun i : Fin n => (prependPolarBasis c hcK a i).val) := by
  simp only [prependPolarBasis_first]
  exact Pi.linearIndependent_single_of_ne_zero (fun _ => hc)

/-- The literal first n+N rows describe exactly the previously constructed compact approximants. -/
lemma prefix_stripBody_eq (c : ℝ) (hcK : ∀ i : Fin n, Pi.single i c ∈ coordinatePolar K)
    (a : ℕ → coordinatePolar K) (N : ℕ) :
    stripBody (fun j : Fin (n+N) => (prependPolarBasis c hcK a j).val) =
      stripBody (approximationRows c (fun j => (a j).val) N) := by
  ext x
  rw [stripBody_approximationRows_mem]
  constructor
  · intro hx
    constructor
    · intro i
      have h := hx ⟨i.val, by omega⟩
      change |∑ k, (prependPolarBasis c hcK a i.val).val k * x k| ≤ 1 at h
      simpa [prependPolarBasis_first, Pi.single_apply] using h
    · intro j hj
      have h := hx ⟨n+j, by omega⟩
      simpa only [measurement, prependPolarBasis_tail] using h
  · rintro ⟨hb, hs⟩ j
    by_cases hj : j.val < n
    · change |∑ k, (prependPolarBasis c hcK a j.val).val k*x k| ≤ 1
      simpa [prependPolarBasis, hj, Pi.single_apply] using hb ⟨j.val, hj⟩
    · have hnj : n ≤ j.val := by omega
      have he : j.val = n + (j.val-n) := by omega
      change |∑ k, (prependPolarBasis c hcK a j.val).val k*x k| ≤ 1
      rw [he, prependPolarBasis_tail]
      exact hs (j.val-n) (by omega)

/-- Dense sequence with independent first rows exists for every compact set;
no unproved polar-body theorem or density premise is supplied. -/
theorem exists_dense_polar_sequence (hK : IsCompact K) :
    ∃ a : ℕ → coordinatePolar K, DenseRange a ∧
      LinearIndependent ℝ (fun i : Fin n => (a i).val) := by
  obtain ⟨c, hc, hcK⟩ := exists_coordinate_rows hK
  let : Nonempty (coordinatePolar K) := ⟨⟨0, zero_mem_coordinatePolar K⟩⟩
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq (coordinatePolar K)
  exact ⟨prependPolarBasis c hcK a, denseRange_prependPolarBasis c hcK a ha,
    linearIndependent_prependPolarBasis c hc.ne' hcK a⟩

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ConvexMain -/
section
namespace OAI

namespace SymmetricMahler
open Set Finset MeasureTheory Filter
open scoped Topology
variable {n : ℕ} {K : Set (Fin n → ℝ)}

lemma measurement_prefix_injective (c : ℝ) (hc : c ≠ 0)
    (hcK : ∀ i : Fin n, Pi.single i c ∈ coordinatePolar K) (a : ℕ → coordinatePolar K)
    (N : ℕ) :
    Function.Injective (measurement (fun j : Fin (n+N) => (prependPolarBasis c hcK a j).val)) := by
  intro x y h
  ext i
  have hi := congrFun h ⟨i.val, by omega⟩
  have hi' : c*x i = c*y i := by
    simpa [measurement, prependPolarBasis, i.isLt, Pi.single_apply] using hi
  exact mul_left_cancel₀ hc hi'

/-- An approximation certificate for an arbitrary symmetric convex body.
The sequence and every geometric and measure property are
constructed from exactly the body hypotheses; no approximation premise remains.
Each prefix has N+n rows and contains the
independent first n rows. -/
theorem exists_finite_strip_approximation (_hn : 1 ≤ n) (hK : IsCompact K)
    (hconv : Convex ℝ K) (hsym : ∀ x ∈ K, -x ∈ K) (hint : (interior K).Nonempty) :
    ∃ a : ℕ → coordinatePolar K,
      DenseRange a ∧
      LinearIndependent ℝ (fun i : Fin n => (a i).val) ∧
      (∀ N, Function.Injective (measurement (fun j : Fin (n+N) => (a j).val))) ∧
      (∀ N, IsCompact (stripBody (fun j : Fin (n+N) => (a j).val)) ∧
        Convex ℝ (stripBody (fun j : Fin (n+N) => (a j).val)) ∧
        (∀ x ∈ stripBody (fun j : Fin (n+N) => (a j).val),
          -x ∈ stripBody (fun j : Fin (n+N) => (a j).val)) ∧
        (interior (stripBody (fun j : Fin (n+N) => (a j).val))).Nonempty) ∧
      Antitone (fun N => stripBody (fun j : Fin (n+N) => (a j).val)) ∧
      (∀ N, K ⊆ stripBody (fun j : Fin (n+N) => (a j).val)) ∧
      (⋂ N, stripBody (fun j : Fin (n+N) => (a j).val)) = K ∧
      Tendsto (fun N => (volume (stripBody (fun j : Fin (n+N) => (a j).val))).toReal)
        atTop (𝓝 (volume K).toReal) ∧
      (∀ N, coordinatePolar (stripBody (fun j : Fin (n+N) => (a j).val)) ⊆ coordinatePolar K) := by
  have hz := zero_mem_interior_of_symmetric hconv hsym hint
  obtain ⟨c, hc, hcK⟩ := exists_coordinate_rows hK
  let : Nonempty (coordinatePolar K) := ⟨⟨0, zero_mem_coordinatePolar K⟩⟩
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq (coordinatePolar K)
  refine ⟨prependPolarBasis c hcK a, denseRange_prependPolarBasis c hcK a ha,
    linearIndependent_prependPolarBasis c hc.ne' hcK a,
    measurement_prefix_injective c hc.ne' hcK a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N
    rw [prefix_stripBody_eq]
    refine ⟨isCompact_approximation hc _ N, convex_stripBody _, symmetric_stripBody _, ?_⟩
    exact hint.mono (interior_mono (subset_approximation hsym c hcK a N))
  · simpa only [prefix_stripBody_eq] using approximation_antitone c (fun j => (a j).val)
  · intro N
    rw [prefix_stripBody_eq]
    exact subset_approximation hsym c hcK a N
  · simp only [prefix_stripBody_eq]
    exact iInter_approximation hconv hK.isClosed (interior_subset hz) hsym c hcK a ha
  · simp only [prefix_stripBody_eq]
    exact tendsto_volume_approximation hK hconv (interior_subset hz) hsym hc hcK a ha
  · intro N
    rw [prefix_stripBody_eq]
    exact coordinatePolar_antitone (subset_approximation hsym c hcK a N)

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ConvexENNRealTransfer -/
section
namespace OAI

namespace SymmetricMahler
open Set Finset MeasureTheory Filter
open scoped Topology ENNReal

theorem symmetric_mahler_of_finite_strips_ennreal {n : ℕ} (hn : 1 ≤ n)
    (hfinite : ∀ N (A : Fin N → Fin n → ℝ), Function.Injective (measurement A) →
      ENNReal.ofReal ((4 : ℝ)^n / (Nat.factorial n : ℝ)) ≤
        volume (stripBody A) * volume (coordinatePolar (stripBody A)))
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hsym : ∀ x ∈ K, -x ∈ K) (hint : (interior K).Nonempty) :
    (4 : ℝ)^n / (Nat.factorial n : ℝ) ≤
      (volume K).toReal * (volume (coordinatePolar K)).toReal := by
  obtain ⟨a, _, _, hrank, hbodies, _, _, _, hlim, hpolar⟩ :=
    exists_finite_strip_approximation hn hK hconv hsym hint
  have hpK := isCompact_coordinatePolar hsym (zero_mem_interior_of_symmetric hconv hsym hint)
  apply ge_of_tendsto (hlim.mul_const (volume (coordinatePolar K)).toReal)
  apply Eventually.of_forall
  intro N
  have hpfin : volume (coordinatePolar (stripBody (fun j : Fin (n+N) => (a j).val))) ≠ ∞ :=
    ne_top_of_le_ne_top hpK.measure_ne_top (measure_mono (hpolar N))
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (hbodies N).1.measure_ne_top hpfin)
    (hfinite (n+N) _ (hrank N))
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono hpK.measure_ne_top (measure_mono (hpolar N))) ENNReal.toReal_nonneg)

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ConvexPolarBody -/
section
namespace OAI

namespace SymmetricMahler
open Set Finset
variable {I : Type*} [Fintype I] [decidableEqI : DecidableEq I]

omit decidableEqI in
lemma convex_coordinatePolar [DecidableEq I] (K : Set (I → ℝ)) : Convex ℝ (coordinatePolar K) := by
  intro p hp q hq a b ha hb hab x hx
  calc
    (∑ i, (a • p + b • q) i * x i) =
        a * (∑ i, p i*x i) + b * (∑ i, q i*x i) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        sum_add_distrib, mul_sum]
      apply congrArg₂ (· + ·) <;> apply sum_congr rfl <;> intros <;> ring
    _ ≤ a*1+b*1 := add_le_add
      (mul_le_mul_of_nonneg_left (hp x hx) ha) (mul_le_mul_of_nonneg_left (hq x hx) hb)
    _ = 1 := by linarith

omit decidableEqI in
lemma symmetric_coordinatePolar [DecidableEq I] {K : Set (I → ℝ)} (hsym : ∀ x ∈ K, -x ∈ K) :
    ∀ p ∈ coordinatePolar K, -p ∈ coordinatePolar K := by
  intro p hp x hx
  have h := (abs_le.mp (polar_pairing_abs hsym hp hx)).1
  simp only [Pi.neg_apply, neg_mul, sum_neg_distrib]
  linarith

omit decidableEqI in
/-- A compact K gives an open l1 neighborhood of zero inside the literal polar. -/
theorem zero_mem_interior_coordinatePolar [DecidableEq I] {K : Set (I → ℝ)} (hK : IsCompact K) :
    (0 : I → ℝ) ∈ interior (coordinatePolar K) := by
  obtain ⟨R, hR, hb⟩ := hK.isBounded.exists_pos_norm_le
  let S : Set (I → ℝ) := {p | (∑ i, |p i|) < R⁻¹}
  have hS : IsOpen S := isOpen_lt
    (continuous_finsetSum _ (fun i _ => (continuous_apply i).abs)) continuous_const
  have hz : (0 : I → ℝ) ∈ S := by simpa [S] using inv_pos.mpr hR
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (hS.mem_nhds hz)
  intro p hp x hx
  calc
    (∑ i, p i*x i) ≤ ∑ i, |p i| * R := by
      apply sum_le_sum
      intro i _
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm x i).trans (hb x hx)) (abs_nonneg _)
    _ = (∑ i, |p i|)*R := by rw [sum_mul]
    _ ≤ 1 := by
      have h : (∑ i, |p i|) < 1/R := by simpa only [S, Set.mem_ofPred_eq, one_div] using hp
      exact ((lt_div_iff₀ hR).mp h).le

/-- The polar of an origin-symmetric convex body is again such a body. -/
theorem coordinatePolar_is_symmetric_convex_body {K : Set (I → ℝ)} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hsym : ∀ x ∈ K, -x ∈ K) (hint : (interior K).Nonempty) :
    IsCompact (coordinatePolar K) ∧ Convex ℝ (coordinatePolar K) ∧
      (∀ p ∈ coordinatePolar K, -p ∈ coordinatePolar K) ∧
      (interior (coordinatePolar K)).Nonempty :=
  ⟨isCompact_coordinatePolar hsym (zero_mem_interior_of_symmetric hconv hsym hint),
    convex_coordinatePolar K, symmetric_coordinatePolar hsym,
    ⟨0, zero_mem_interior_coordinatePolar hK⟩⟩

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.ConvexMassReduction -/
section
namespace OAI

namespace SymmetricMahler
open Set MeasureTheory
open scoped ENNReal

/-- Reduction of the full symmetric convex-body theorem to the exact complex
mass inequality. The remaining analytic premise is displayed explicitly. -/
theorem symmetric_mahler_of_special_gram_mass {n : ℕ} (hn : 1 ≤ n)
    (hmass : ∀ N (A : Matrix (Fin N) (Fin n) ℝ), Function.Injective (measurement A) →
      ∀ m : ℕ, 2 ≤ m →
        ENNReal.ofReal ((Real.pi * (m : ℝ)) ^ n) ≤
          ∫⁻ z in specialSublevel A m,
            ENNReal.ofReal ((Nat.factorial n : ℝ) * specialGramDet A m z))
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hsym : ∀ x ∈ K, -x ∈ K) (hint : (interior K).Nonempty) :
    (4 : ℝ) ^ n / (Nat.factorial n : ℝ) ≤
      (volume K).toReal * (volume (coordinatePolar K)).toReal := by
  apply symmetric_mahler_of_finite_strips_ennreal hn _ hK hconv hsym hint
  intro N A hA
  apply finite_strip_mahler_of_mass A hA
  intro m hm
  exact stripMassBound_of_special_gram_mass A hm (hmass N A hA m hm)

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.RegularMassReduction -/
section
namespace OAI

namespace SymmetricMahler
open Set MeasureTheory

/-- The regular-level mass bound for the finite-strip map. -/
def SpecialRegularMassBound {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) (m k : ℕ) : Prop :=
  ENNReal.ofReal ((stripRegularLevel k)^n * (Real.pi*(m : ℝ))^n) ≤
    Mahler.massBelow (euclideanStripDomain A) (euclideanSpecialMap A m) (stripRegularLevel k)

/-- The full body inequality follows from regular-level mass estimates for
the actual special maps alone. General Sard and a general mass theorem are
not needed by this reduction. -/
theorem symmetric_mahler_from_regular_special_mass {n : ℕ} (hn : 1 ≤ n)
    (hmass : ∀ N (A : Matrix (Fin N) (Fin n) ℝ), Function.Injective (measurement A) →
      ∀ m : ℕ, 2 ≤ m → ∀ k, SpecialRegularMassBound A m k)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hsym : ∀ x ∈ K, -x ∈ K) (hint : (interior K).Nonempty) :
    (4 : ℝ)^n/(Nat.factorial n : ℝ) ≤
      (volume K).toReal*(volume (coordinatePolar K)).toReal := by
  apply symmetric_mahler_of_special_gram_mass hn _ hK hconv hsym hint
  intro N A hA m hm
  have h := Mahler.massIntegral_lower_of_sublevels (euclideanStripDomain A)
    (euclideanSpecialMap A m) m tendsto_stripRegularLevel
    (fun k => (stripRegularLevel_mem k).2.le) (hmass N A hA m hm)
  rwa [euclideanSpecial_massIntegral (volume_preserving_complex_ofLp n) A m] at h

end SymmetricMahler

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.SpecialSourceMass -/
section
namespace OAI

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace SymmetricMahler

/-- The Stokes regularity condition holds for every positive level
of the finite-strip special map. -/
theorem euclideanSpecial_positive_regular_nonzero {n N m : ℕ}
    (A : Matrix (Fin N) (Fin n) ℝ) (hA : Function.Injective (measurement A))
    (hm : 0 < m) {R : ℝ} (hR : 0 < R)
    {z : Mahler.ComplexEuclidean n} (hz : z ∈ euclideanStripDomain A)
    (hlevel : Mahler.tau (euclideanSpecialMap A m) z = R) :
    fderiv ℝ (Mahler.tau (euclideanSpecialMap A m)) z ≠ 0 := by
  intro he
  obtain ⟨v,hv⟩ := euclideanSpecial_positive_regular A hA hm hR hz hlevel (1:ℝ)
  rw [he] at hv
  simp at hv

theorem special_regular_mass_of_source_flux_limit {n N m : ℕ}
    (A : Matrix (Fin N) (Fin (n+1)) ℝ) (hA : Function.Injective (measurement A))
    (hm : 2 ≤ m) (k : ℕ)
    (hlimit : Tendsto
      (fun r => MahlerStokes.sphereFlux r
        (Mahler.sourceCoordinateForm (Mahler.sourceCoordinates n)
          (Mahler.logTau (euclideanSpecialMap A m)) n))
      (𝓝[>] (0:ℝ)) (𝓝 ((Real.pi*(m:ℝ))^(n+1)))) :
    SpecialRegularMassBound A m k := by
  exact Mahler.source_regular_massBelow_of_flux_limit
    (euclideanSpecial_massHypotheses A (by omega) hA hm)
    (stripRegularLevel_mem k).1 (stripRegularLevel_mem k).2
    (fun z hz he => euclideanSpecial_positive_regular_nonzero A hA (by omega)
      (stripRegularLevel_mem k).1 hz he) hlimit

/-- The arbitrary-body inequality conditional on the numerical coordinate
small-sphere limit. The general-dimensional homogeneous flux
value is retained as a hypothesis. -/
theorem symmetric_mahler_from_special_source_flux_limits (n : ℕ)
    (hlimit : ∀ N (A : Matrix (Fin N) (Fin (n+1)) ℝ),
      Function.Injective (measurement A) → ∀ m : ℕ, 2 ≤ m → Tendsto
      (fun r => MahlerStokes.sphereFlux r
        (Mahler.sourceCoordinateForm (Mahler.sourceCoordinates n)
          (Mahler.logTau (euclideanSpecialMap A m)) n))
      (𝓝[>] (0:ℝ)) (𝓝 ((Real.pi*(m:ℝ))^(n+1))))
    {K : Set (Fin (n+1) → ℝ)} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hsym : ∀ x ∈ K, -x ∈ K) (hint : (interior K).Nonempty) :
    (4:ℝ)^(n+1)/(Nat.factorial (n+1):ℝ) ≤
      (volume K).toReal*(volume (coordinatePolar K)).toReal := by
  apply symmetric_mahler_from_regular_special_mass (by omega) _ hK hconv hsym hint
  intro N A hA m hm k
  exact special_regular_mass_of_source_flux_limit A hA hm k (hlimit N A hA m hm)

end SymmetricMahler

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.HomogeneousMassAssembly -/
section
namespace OAI

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Mahler

/-- Stokes and the sphere limit reduce the mass inequality
to the numerical homogeneous sphere flux. -/
theorem MassHypotheses.regular_massBelow_of_homogeneous_value {k N m : ℕ}
    {U : Set (ComplexEuclidean (k+1))} {f : Fin N → ComplexEuclidean (k+1) → ℂ}
    {G : Fin N → MvPolynomial (Fin (k+1)) ℂ} (h : MassHypotheses (k+1) N m U f G)
    {R : ℝ} (hR : 0 < R) (hR1 : R < 1)
    (hreg : ∀ z ∈ U, tau f z = R → fderiv ℝ (tau f) z ≠ 0)
    (hvalue : homogeneousSphereFlux k N G = (Real.pi*(m:ℝ))^(k+1)) :
    ENNReal.ofReal (R^(k+1)*(Real.pi*(m:ℝ))^(k+1)) ≤ massBelow U f R := by
  apply source_regular_massBelow_of_flux_limit h hR hR1 hreg
  simpa only [hvalue] using h.sourceCoordinateFlux_limit

end Mahler
namespace SymmetricMahler

/-- The final body theorem needs the homogeneous value only for the actual
finite-strip polynomial family. A general isolated-zero mass theorem or
Sard theorem is not an additional premise. -/
theorem symmetric_mahler_from_special_homogeneous_values (n : ℕ)
    (hvalue : ∀ N (A : Matrix (Fin N) (Fin (n+1)) ℝ),
      Function.Injective (measurement A) → ∀ m : ℕ, 2 ≤ m →
      Mahler.homogeneousSphereFlux n N (specialLeadingPolynomial A m) =
        (Real.pi*(m:ℝ))^(n+1))
    {K : Set (Fin (n+1) → ℝ)} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hsym : ∀ x ∈ K, -x ∈ K) (hint : (interior K).Nonempty) :
    (4:ℝ)^(n+1)/(Nat.factorial (n+1):ℝ) ≤
      (volume K).toReal*(volume (coordinatePolar K)).toReal := by
  apply symmetric_mahler_from_special_source_flux_limits n _ hK hconv hsym hint
  intro N A hA m hm
  have h := euclideanSpecial_massHypotheses A (by omega) hA hm
  simpa only [hvalue N A hA m hm] using h.sourceCoordinateFlux_limit

end SymmetricMahler

end

end OAI
end

/- Upstream module: OAI.Analysis.Mahler.MainTheorem -/
section
namespace OAI

noncomputable section
open Set MeasureTheory
namespace SymmetricMahler

/-- The symmetric Mahler inequality in every positive
dimension, for ordinary Lebesgue volume and the coordinate polar. -/
theorem symmetric_mahler {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hsym : ∀ x ∈ K, -x ∈ K) (hint : (interior K).Nonempty) :
    (4:ℝ)^n/(Nat.factorial n:ℝ) ≤
      (volume K).toReal*(volume (coordinatePolar K)).toReal := by
  cases n with
  | zero => omega
  | succ k =>
    apply symmetric_mahler_from_special_homogeneous_values k _ hK hconv hsym hint
    intro N A hA m hm
    exact (euclideanSpecial_massHypotheses A (by omega) hA hm).homogeneousSphereFlux_value

end SymmetricMahler

end

end OAI
end

/- CrowdSharp Constructive Sub-DAG Sink Module: `MahlerVolumeProductDag.ApexClosure`
   Role: Top-level .olean assembly sink importing MahlerVolumeProductDag building blocks to close summit-mahler-volume-product-conjecture
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/



open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (d : ℕ) (K : Set (Fin d → ℝ)),
    4 ≤ d → IsCompact K → Convex ℝ K → (0 : Fin d → ℝ) ∈ interior K →
    (∀ x ∈ K, (-x) ∈ K) →
    (((4 : ℝ) ^ d) / (Nat.factorial d : ℝ)) ≤
      (MeasureTheory.volume K).toReal *
      (MeasureTheory.volume {y : Fin d → ℝ | ∀ x ∈ K, (∑ i : Fin d, x i * y i) ≤ 1}).toReal

theorem target_theorem : target_conjecture := by
  intro d K hd hK hconv hzero hsym
  have h := OAI.SymmetricMahler.symmetric_mahler (by omega : 1 ≤ d)
    hK hconv hsym ⟨0, hzero⟩
  simpa only [OAI.SymmetricMahler.coordinatePolar, mul_comm] using h

end SharpBounds

#print axioms SharpBounds.target_theorem

/-
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
