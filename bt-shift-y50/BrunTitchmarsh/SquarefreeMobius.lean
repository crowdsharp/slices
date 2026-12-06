import BrunTitchmarsh.SquareLift

/-! Möbius inclusion-exclusion for squarefree numbers, first as an exact
Dirichlet convolution. This identity is independent of analytic estimates.
-/
namespace BrunTitchmarsh
open Finset ArithmeticFunction

theorem squareLift_moebius_prime_pow {p k : ℕ} (hp : p.Prime) :
    squareLift (moebius : ArithmeticFunction ℝ) (p ^ (k + 1)) =
      if k = 1 then -1 else 0 := by
  classical
  by_cases hs : IsSquare (p ^ (k + 1))
  · obtain ⟨b, hb⟩ := hs.exists_sq
    have hbdiv : b ∣ p ^ (k + 1) := by rw [hb, pow_two]; exact dvd_mul_right _ _
    obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hbdiv
    have hk : k + 1 = j * 2 := Nat.pow_right_injective hp.one_lt (by simpa [pow_mul] using hb)
    have hj : j ≠ 0 := by omega
    rw [hb, squareLift_sq]
    change (moebius (p ^ j) : ℝ) = _
    rw [moebius_apply_prime_pow hp hj]
    by_cases hj1 : j = 1
    · have hk1 : k = 1 := by omega
      simp [hj1, hk1]
    · have hk1 : k ≠ 1 := by omega
      simp [hj1, hk1]
  · rw [squareLift_eq_zero hs, if_neg]
    intro hk
    subst k
    exact hs ((isSquare_iff_exists_sq _).mpr ⟨p, rfl⟩)

/-- The square-lift of μ convolved with ζ is μ². -/
theorem squareLift_moebius_convolution :
    squareLift (moebius : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ) =
      (moebius : ArithmeticFunction ℝ).pmul moebius := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((squareLift_multiplicative isMultiplicative_moebius.intCast).mul
      isMultiplicative_zeta.natCast) _
    (isMultiplicative_moebius.intCast.pmul isMultiplicative_moebius.intCast)).mpr
  intro p k hp
  cases k with
  | zero =>
    simp only [pow_zero, mul_apply_one, zeta_apply, Nat.one_ne_zero, if_false,
      natCoe_apply, pmul_apply, intCoe_apply, moebius_apply_one, Int.cast_one, mul_one]
    simpa using squareLift_sq (moebius : ArithmeticFunction ℝ) 1
  | succ k =>
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, sum_range_succ']
    simp only [squareLift_moebius_prime_pow hp, pow_zero]
    have h1 : squareLift (moebius : ArithmeticFunction ℝ) 1 = 1 := by
      simpa using squareLift_sq (moebius : ArithmeticFunction ℝ) 1
    rw [h1, sum_ite_eq']
    simp only [mem_range, pmul_apply, intCoe_apply, moebius_apply_prime_pow (k := k + 1) hp (Nat.succ_ne_zero k)]
    by_cases hk : k = 0
    · subst k
      norm_num
    · have hk' : 1 < k + 1 := by omega
      have hk'' : k + 1 ≠ 1 := by omega
      simp [hk, hk', hk'']

/-- Restriction to integers coprime to M preserves Dirichlet convolution. -/
theorem coprimeRestriction_convolution (M : ℕ) (f g : ArithmeticFunction ℝ) :
    coprimeRestriction M (f * g) = coprimeRestriction M f * coprimeRestriction M g := by
  classical
  ext n
  rw [coprimeRestriction_apply, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  by_cases hn : n.Coprime M
  · rw [if_pos hn]
    apply sum_congr rfl
    rintro ⟨a, b⟩ hab
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hab).1
    have hc : a.Coprime M ∧ b.Coprime M := Nat.coprime_mul_iff_left.mp (hprod ▸ hn)
    rw [coprimeRestriction_apply, coprimeRestriction_apply, if_pos hc.1, if_pos hc.2]
  · rw [if_neg hn]
    symm
    apply sum_eq_zero
    rintro ⟨a, b⟩ hab
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hab).1
    rw [coprimeRestriction_apply, coprimeRestriction_apply]
    split_ifs with ha hb
    · exact False.elim (hn (hprod ▸ Nat.coprime_mul_iff_left.mpr ⟨ha, hb⟩))
    all_goals simp

noncomputable def wheelKernel (M : ℕ) : ArithmeticFunction ℝ :=
  coprimeRestriction M (zeta : ArithmeticFunction ℝ)

noncomputable def wheelMoebius (M : ℕ) : ArithmeticFunction ℝ :=
  coprimeRestriction M (moebius : ArithmeticFunction ℝ)

/-- The wheel-restricted squarefree indicator equals square-lift(μ_M) * ζ_M. -/
theorem squarefreeKernel_moebius_convolution (M : ℕ) :
    squareLift (wheelMoebius M) * wheelKernel M = squarefreeKernel M := by
  rw [wheelMoebius, wheelKernel, ← coprimeRestriction_squareLift,
    ← coprimeRestriction_convolution, squareLift_moebius_convolution]
  rfl

end BrunTitchmarsh
