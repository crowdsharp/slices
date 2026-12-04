import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Local orthogonality over nonzero frequencies. For prime moduli these are
precisely the primitive frequencies. General composite primitive-frequency
Möbius decomposition is not claimed here. The Fourier coefficient has the
positive exponential convention of the manuscript. -/
namespace TwinBrunSieve
open scoped BigOperators
open Finset AddChar

/-- Standard exp(2πia/q), assembled without unrelated finite-field imports. -/
noncomputable def residueChar {q : ℕ} [NeZero q] : AddChar (ZMod q) ℂ where
  toFun a := (AddCircle.toCircle (ZMod.toAddCircle a) : ℂ)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by simp [map_add, AddCircle.toCircle_add]

theorem residueChar_injective {q : ℕ} [NeZero q] :
    Function.Injective (residueChar : ZMod q → ℂ) :=
  Subtype.coe_injective.comp
    ((AddCircle.injective_toCircle one_ne_zero).comp (ZMod.toAddCircle_injective q))

noncomputable def localCoeff {q : ℕ} [NeZero q] (K : Finset (ZMod q)) (a : ZMod q) : ℂ :=
  (K.card : ℂ)⁻¹ * ∑ c ∈ K, residueChar (a*c)

theorem stdAddChar_conj {q : ℕ} [NeZero q] (a : ZMod q) :
    starRingEnd ℂ (residueChar a) = residueChar (-a) := by
  rw [AddChar.map_neg_eq_inv]
  exact (Complex.inv_eq_conj (Circle.norm_coe (AddCircle.toCircle (ZMod.toAddCircle a)))).symm

end TwinBrunSieve
