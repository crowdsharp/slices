import Lib.Adelic.Adeles.AdditiveCharBasic

/-! Part of: Self-duality of a number field in its adeles; strong approximation; Poisson inequality
(known result; see Lib.Adelic.Adeles.OneSidedPoisson).

This file: Rational scalars and matrices are their own annihilators in the adeles. -/

open NumberField Matrix Circle


variable {E m n : Type _} [Field E] [NumberField E]
attribute [local simp] AddChar.map_add_eq_mul norm_coe coe_eq_one add_mul mul_add ratAdeles
  ratMatrices trace single_apply ite_and
attribute [local simp ←] map_mul map_sum
seal stdAddChar

lemma ψf_half [IsCMField E] x : ψf E ((2⁻¹ : E) * (x + star x)) = ψf E x := by
  simpa [ψf_star (_ * star _)] using congr(ψf E ($(add_halves (1 : E)) * x))

lemma stdAddChar_half {E : Type _} [Field E] [CMType E]
    x : stdAddChar E (toAdele 2⁻¹ * (x + star x)) =
  stdAddChar E x := by simp [stdAddChar, ψf_half, -mul_add, ← two_mul, map_ofNat]

variable [IsTotallyComplex E] [PlaceEmbedding E] [Fintype m] [Fintype n]

/-- Self-duality of the adeles (Tate): a ↦ (x ↦ ψ(ax)) is an injective homomorphism from E to
continuous unitary characters of the adeles trivial on E, and the common kernel lies in E.

Known result: self-duality of a number field in its adeles. -/
instance isDualFamily_ratAdeles : IsDualFamily (ratAdeles E) (stdAddChar E <| toAdele · * ·) := by
  refine' {eq_zero_of_forall_eq_one a h := (map_eq_zero
    toAdele).1 (eq_zero_of_forall_stdAddChar_eq_one _), periodic _ := ⟨by fun_prop, _⟩, ..}
    <;> simp_all [↓mem_ratAdeles_of_psi, mul_comm]

instance isDualFamily_ratMatrices :
  IsDualFamily (ratMatrices E m n) (stdAddChar E <| trace <| @map n m E _ · toAdele * ·) := by
  have hψ (a : Matrix n m E) (b : Matrix m n E) :
      stdAddChar E (Matrix.trace (a.map toAdele * b.map toAdele)) = 1 := by
    rw [← Matrix.map_mul (f := toAdele)]
    change stdAddChar E (∑ i, toAdele ((a * b) i i)) = 1
    rw [← map_sum]
    exact psi_toAdele _
  have hadd (a b : Matrix n m E) :
      (a + b).map toAdele = a.map toAdele + b.map toAdele :=
    Matrix.map_add _ (map_add toAdele) a b
  refine
    { periodic := fun _ ↦ ⟨by fun_prop, ?_⟩
      add_left := ?_
      add_right := ?_
      norm_eq_one := ?_
      mem_of_forall_eq_one := ?mem
      eq_zero_of_forall_eq_one := ?sep }
  case mem =>
    intro x h
    refine mem_ratMatrices.2 fun i j ↦ mem_ratAdeles_of_psi ?_
    intro a
    simpa only [Matrix.map_single, map_zero, trace_single_mul, smul_eq_mul, Circle.coe_eq_one] using
      h (Matrix.single j i a)
  case sep =>
    intro a h
    refine ext fun i j ↦ isDualFamily_ratAdeles.6 _ ?_
    intro x
    simpa only [trace_mul_single, op_smul_eq_mul, Matrix.map_apply] using
      h (Matrix.single j i x)
  all_goals simp [-trace, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, hadd, hψ]
