/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-sophie-germain-aurifeuillean-quartic-factorization`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-sophie-germain-aurifeuillean-quartic-factorization/ (exclude .lake/) -/

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Specification — Sophie Germain's Algebraic Quartic Identity (a⁴ + 4 b⁴ = ((a−b)² + b²)((a+b)² + b²)) & Compositeness of n⁴ + 4^n (`summit-sophie-germain-aurifeuillean-quartic-factorization`):
    Sophie Germain's identity a⁴ + 4 b⁴ = (a² − 2ab + 2b²)(a² + 2ab + 2b²) proves in five lines that n⁴ + 4^n is COMPOSITE for EVERY integer n ≥ 2 (even n gives 2 ∣ (n⁴ + 4^n) > 2; odd n = 2k + 1 gives b = 2^k ≥ 2 so both Sophie Germain factors exceed 1)!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-sophie-germain-aurifeuillean-quartic-factorization/`. -/
def target_conjecture : Prop :=
  Nat.Prime (1 ^ 4 + 4 ^ 1) ∧
  ∀ n : ℕ, 2 ≤ n → ¬ Nat.Prime (n ^ 4 + 4 ^ n)

private theorem quartic_factorization {R : Type} [CommRing R] (a b : R) :
    a^4+4*b^4 = ((a-b)^2+b^2)*((a+b)^2+b^2) := by ring

private theorem composite_quartic_exp (n : ℕ) (hn : 2≤n) : ¬ Nat.Prime (n^4+4^n) := by
  by_cases he : 2 ∣ n
  · have hdiv : 2 ∣ n^4+4^n :=
      Nat.dvd_add (dvd_pow he (by decide)) (dvd_pow (by decide : 2∣(4:ℕ)) (by omega))
    have hbig : 2 < n^4+4^n := by
      have h : 16 ≤ n^4 := by simpa using Nat.pow_le_pow_left hn 4
      exact (show 2<16 by decide).trans_le (h.trans (Nat.le_add_right _ _))
    exact Nat.not_prime_of_dvd_of_lt hdiv (by decide) hbig
  · let k := n/2
    have hnodd : n = 2*k+1 := by dsimp [k]; omega
    have hk : 1≤k := by omega
    let b : ℤ := (2:ℤ)^k
    have hb : 2≤b := by
      change (2:ℤ)^1 ≤ (2:ℤ)^k
      exact pow_le_pow_right₀ (by norm_num) hk
    have heq : (n^4+4^n : ℕ) = (((n:ℤ)-b)^2+b^2).toNat*(((n:ℤ)+b)^2+b^2).toNat := by
      have hpow : (4:ℤ)^n = 4*b^4 := by
        calc
          _ = ((4:ℤ)^2)^k * 4 := by rw [hnodd, pow_succ, pow_mul]
          _ = _ := by
            have hp : b^4=(16:ℤ)^k := by
              dsimp [b]
              rw [← pow_mul, Nat.mul_comm k 4, pow_mul]
              rfl
            rw [hp, mul_comm]
            rfl
      have h0 : (0:ℤ) ≤ ((n:ℤ)-b)^2+b^2 := by positivity
      have h1 : (0:ℤ) ≤ ((n:ℤ)+b)^2+b^2 := by positivity
      apply Int.ofNat_inj.mp
      push_cast
      rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1, hpow]
      exact quartic_factorization (n:ℤ) b
    have hl : 2≤(((n:ℤ)-b)^2+b^2).toNat := by
      have hl' : (2:ℤ) ≤ ((n:ℤ)-b)^2+b^2 :=
        by nlinarith [sq_nonneg ((n:ℤ)-b), sq_nonneg (b-2)]
      exact Int.toNat_le_toNat hl'
    have hr : 2≤(((n:ℤ)+b)^2+b^2).toNat := by
      have hr' : (2:ℤ) ≤ ((n:ℤ)+b)^2+b^2 :=
        by nlinarith [sq_nonneg ((n:ℤ)+b), sq_nonneg (b-2)]
      exact Int.toNat_le_toNat hr'
    rw [heq]
    have hl0 : 0 < (((n:ℤ)-b)^2+b^2).toNat := by omega
    have hr1 : 1 < (((n:ℤ)+b)^2+b^2).toNat := by omega
    exact Nat.not_prime_of_dvd_of_lt (dvd_mul_right _ _) hl
      (by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hr1 hl0)

theorem target_theorem : target_conjecture := by
  exact ⟨by decide, composite_quartic_exp⟩

end SharpBounds

#print axioms SharpBounds.target_theorem
