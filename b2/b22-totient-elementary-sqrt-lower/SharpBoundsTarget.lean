import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Airtight Mathlib-bound spec: for every `n ≥ 1`, `φ(n) ≥ c · √n` (exact optimal `c = 1/√2` at `n = 2`). -/
def B22TotientElementarySqrtLowerBound (c : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → c * Real.sqrt (n : ℝ) ≤ (Nat.totient n : ℝ)

end SharpBounds

namespace SharpBounds
private theorem phi_sq (n : ℕ) :
    n ≤ 2 * n.totient^2 ∧ (¬ 2 ∣ n → n ≤ n.totient^2) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => norm_num
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.totient_prime_pow_succ hp]
      have hsq : p^k ≤ (p^k)^2 := Nat.le_self_pow (by decide) _
      by_cases ht : p=2
      · subst p
        constructor
        · simp only [pow_succ (2:ℕ) k]
          simp only [Nat.reduceSub,mul_one]
          omega
        · intro h
          exact False.elim (h (dvd_pow_self _ (by omega)))
      · have hge := hp.two_le
        have hsub : p ≤ (p-1)^2 := by
          nlinarith [Nat.sub_add_cancel (show 1≤p by omega),
            Nat.mul_le_mul_right (p-1) (show 2≤p-1 by omega)]
        have h : p^(k+1) ≤ (p^k * (p-1))^2 := by
          rw [pow_succ p k,mul_pow]
          exact Nat.mul_le_mul hsq hsub
        exact ⟨by omega,fun _ => h⟩
  | coprime a b _ _ hab ha hb =>
    rw [Nat.totient_mul hab]
    have combine (ca cb : ℕ) (xx : a ≤ ca*a.totient^2) (yy : b ≤ cb*b.totient^2) :
        a*b ≤ (ca*cb)*(a.totient*b.totient)^2 := by
      calc
        _ ≤ (ca*a.totient^2)*(cb*b.totient^2) := Nat.mul_le_mul xx yy
        _ = _ := by ring
    constructor
    · by_cases h : 2 ∣ a
      · have h' : ¬ 2 ∣ b := by
          intro he
          have bad := Nat.dvd_gcd h he
          rw [hab.gcd_eq_one] at bad
          norm_num at bad
        simpa using combine 2 1 ha.1 (by simpa using hb.2 h')
      · simpa using combine 1 2 (by simpa using ha.2 h) hb.1
    · intro odd
      have xa : ¬ 2 ∣ a := fun h => odd (dvd_mul_of_dvd_left h b)
      have xb : ¬ 2 ∣ b := fun h => odd (dvd_mul_of_dvd_right h a)
      simpa using combine 1 1 (by simpa using ha.2 xa) (by simpa using hb.2 xb)

theorem target_bound : B22TotientElementarySqrtLowerBound (353553390593/500000000000) := by
  intro n _
  have h : (n:ℝ) ≤ 2*(n.totient:ℝ)^2 := by exact_mod_cast (phi_sq n).1
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]
end SharpBounds

#print axioms SharpBounds.target_bound
