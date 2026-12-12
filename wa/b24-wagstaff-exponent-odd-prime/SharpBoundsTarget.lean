/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B24WagstaffExponentOddPrimeBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B24WagstaffExponentOddPrimeBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under wa/b24-wagstaff-exponent-odd-prime/ (exclude .lake/) -/

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Ring.GeomSum

namespace SharpBounds

/-- Airtight Mathlib-bound spec: if `n ≥ 3`, `Odd n`, and `(2^n + 1) / 3` is prime, then `n` is prime. -/
def B24WagstaffExponentOddPrimeBound (C : ℝ) : Prop :=
  C = 1 ∧ ∀ n : ℕ, 3 ≤ n → Odd n → ((2 ^ n + 1) / 3).Prime → n.Prime

theorem target_bound : B24WagstaffExponentOddPrimeBound (1 : ℝ) := by
  refine ⟨rfl, ?_⟩
  intro n hn hodd hp
  apply Nat.prime_def_lt'.mpr
  refine ⟨by omega, ?_⟩
  intro d hd hdlt hdn
  obtain ⟨m, rfl⟩ := hdn
  have hm := Nat.odd_mul.mp hodd
  have hd3 : 3 ≤ d := by obtain ⟨c,hc⟩ := hm.1; omega
  have hdiv : 2 ^ d + 1 ∣ 2 ^ (d * m) + 1 := by
    simpa [pow_mul] using hm.2.nat_add_dvd_pow_add_pow (x := 2 ^ d) (y := 1)
  have div3 {k : ℕ} (hk : Odd k) : 3 ∣ 2 ^ k + 1 := by
    simpa using hk.nat_add_dvd_pow_add_pow (x := 2) (y := 1)
  obtain ⟨a, ha⟩ := div3 hm.1
  obtain ⟨b, hb⟩ := hdiv
  have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) hdlt
  have hbase : 2 ^ 3 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) hd3
  have hprod : 2 ^ (d*m) + 1 = 3 * (a*b) := by rw [hb, ha, Nat.mul_assoc]
  have hq : (2 ^ (d*m) + 1) / 3 = a*b := by omega
  exact (Nat.not_prime_of_dvd_of_lt (by rw [hq]; exact dvd_mul_right a b)
    (by omega : 2 ≤ a) (by omega)) hp

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
