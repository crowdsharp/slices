import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec: for every odd prime `p` and `a` with `¬ p ∣ a`,
    the quadratic Gauss sum satisfies `‖∑_{n=0}^{p-1} exp(2πi a n² / p)‖ ≤ C * √p` (`C = 1` exact). -/
def B23WeylGaussSumModulusSqrtBound (C : ℝ) : Prop :=
  ∀ p a : ℕ, p.Prime → Odd p → ¬ p ∣ a →
    ‖∑ n ∈ Finset.range p, Complex.exp (2 * Real.pi * Complex.I * ((a * n ^ 2 : ℕ) : ℂ) / (p : ℂ))‖ ≤
      C * Real.sqrt (p : ℝ)

end SharpBounds

namespace SharpBounds
open scoped ComplexConjugate
private theorem quadraticNorm (p : ℕ) [Fact p.Prime] (hp : Odd p)
    (a : ZMod p) (ha : a ≠ 0) :
    ‖∑ x : ZMod p, ZMod.stdAddChar (a*x^2)‖ = Real.sqrt p := by
  classical
  let χ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  have two : (2 : ZMod p) ≠ 0 := by
    intro e
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp e
    have he : p = 2 := (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hd
    subst p
    exact (by decide : ¬ Odd 2) hp
  have cc (v : ZMod p) : conj (χ v) = χ (-v) := by
    change conj (ZMod.toCircle v : ℂ) = (ZMod.toCircle (-v) : ℂ)
    rw [← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv]
  have orth (t : ZMod p) : ∑ y, χ (t*y) = if t=0 then (p : ℂ) else 0 := by
    split_ifs with h
    · simp [h, ZMod.card]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)
  let S := ∑ x : ZMod p, χ (a*x^2)
  have e : S * conj S = (p : ℂ) := by
    change (∑ x, χ (a*x^2)) * conj (∑ y, χ (a*y^2)) = _
    rw [map_sum, Finset.mul_sum]
    simp only [Finset.sum_mul,cc,← AddChar.map_add_eq_mul]
    calc
      _ = ∑ y : ZMod p, ∑ h : ZMod p, χ (a*(h+y)^2 + -(a*y^2)) := by
        apply Finset.sum_congr rfl
        intro y _
        refine (Fintype.sum_equiv (Equiv.addRight y) _ _ ?_).symm
        intro h
        rfl
      _ = ∑ h : ZMod p, χ (a*h^2) * ∑ y : ZMod p, χ ((2*a*h)*y) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro h _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      _ = _ := by simp [orth,mul_eq_zero,two,ha,mul_ite]
  rw [Complex.mul_conj'] at e
  have hn : ‖S‖ ^ 2 = (p:ℝ) := by exact_mod_cast e
  change ‖S‖ = _
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg p : (0:ℝ) ≤ p), Real.sqrt_nonneg (p:ℝ), norm_nonneg S]

private theorem rangeChar (p : ℕ) [NeZero p] (f : ZMod p → ℂ) :
    (∑ i ∈ Finset.range p, f i) = ∑ x : ZMod p, f x := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv (ZMod.finEquiv p).toEquiv _ _ ?_
  intro i
  congr 1
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k => exact Fin.cast_val_eq_self i

set_option maxHeartbeats 800000 in
private theorem gaussInt (p : ℕ) (a : ℤ) (hp : p.Prime) (ho : Odd p) (ha : ¬ (p:ℤ) ∣ a) :
    ‖∑ n ∈ Finset.range p, Complex.exp (2 * Real.pi * Complex.I * ((a:ℂ) * (n:ℂ)^2) / (p:ℂ))‖ = Real.sqrt p := by
  letI : Fact p.Prime := ⟨hp⟩
  have h (n : ℕ) : Complex.exp (2 * Real.pi * Complex.I * ((a:ℂ) * (n:ℂ)^2) / (p:ℂ)) =
      ZMod.stdAddChar ((a:ZMod p)*(n:ZMod p)^2) := by
    have h := (ZMod.stdAddChar_coe (N:=p) (a*(n:ℤ)^2)).symm
    push_cast at h
    exact h
  simp_rw [h]
  rw [rangeChar p (fun x => ZMod.stdAddChar ((a:ZMod p)*x^2))]
  exact quadraticNorm p ho _ (fun e => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp e))

set_option maxHeartbeats 800000 in
theorem target_bound : B23WeylGaussSumModulusSqrtBound (1) := by
  intro p a hp ho ha
  have h := gaussInt p a hp ho (by exact_mod_cast ha)
  simpa using h.le
end SharpBounds

#print axioms SharpBounds.target_bound
