import CasasAlveroDag.Specs

namespace CasasAlveroDag.PurePowerCommonDerivativeRootsWitness

theorem pure_power_common_roots_ok : Specs.PurePowerCommonDerivativeRootsWitnessSpec := by
  intro n a c hn hc k hk hkn
  let Q := Polynomial.X - Polynomial.C a
  have hQ : Polynomial.derivative Q = 1 := by simp [Q]
  have hQa : Q.eval a = 0 := by simp [Q]
  have iter (j : ℕ) (hj : j ≤ n) :
      ∃ b : ℂ, Polynomial.derivative^[j] (Polynomial.C c * Q ^ n) =
        Polynomial.C b * Q^(n-j) := by
    induction j with
    | zero => exact ⟨c,by simp⟩
    | succ j ih =>
      obtain ⟨b,hb⟩ := ih (by omega)
      refine ⟨b * ((n-j : ℕ) : ℂ), ?_⟩
      rw [Function.iterate_succ_apply',hb,Polynomial.derivative_C_mul,Polynomial.derivative_pow,
        hQ,mul_one,← mul_assoc,← Polynomial.C_mul,show n-j-1 = n-(j+1) by omega]
  obtain ⟨b,hb⟩ := iter k hkn.le
  constructor
  · simp [zero_pow (by omega : n ≠ 0)]
  · change (Polynomial.derivative^[k] (Polynomial.C c * Q^n)).eval a = 0
    rw [hb]
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,hQa,
      zero_pow (by omega : n-k ≠ 0),mul_zero]

#print axioms pure_power_common_roots_ok
end CasasAlveroDag.PurePowerCommonDerivativeRootsWitness
