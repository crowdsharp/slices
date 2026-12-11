/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-kummer-central-binomial-even-power-two`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-kummer-central-binomial-even-power-two/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Specification — Kummer's 2-Adic Central Binomial Parity Theorem (2 ∣ C(2n, n) ∀ n ≥ 1 & C(2^{k+1}, 2^k) / 2 Is Odd ∀ k ∈ ℕ) (`summit-kummer-central-binomial-even-power-two`):
    Every central binomial coefficient C(2n, n) for n ≥ 1 is even (since C(2n, n) = 2 C(2n − 1, n − 1)), and by Kummer's binary-digit-sum theorem v₂(C(2n, n)) = s₂(n), C(2n, n) / 2 is ODD if and only if n = 2^k is a power of two!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-kummer-central-binomial-even-power-two/`. -/
def target_conjecture : Prop :=
  (∀ n : ℕ, 1 ≤ n → Nat.choose (2 * n) n = 2 * Nat.choose (2 * n - 1) (n - 1)) ∧
  (∀ k : ℕ, (Nat.choose (2 ^ (k + 1)) (2 ^ k) / 2) % 2 = 1)

private theorem central_double (n : ℕ) (hn : 1 ≤ n) :
    (2*n).choose n = 2*((2*n-1).choose (n-1)) := by
  cases n with
  | zero => omega
  | succ n =>
    have he : (2*n+1).choose (n+1) = (2*n+1).choose n := by
      simpa only [show 2*n+1-n=n+1 by omega] using Nat.choose_symm (show n ≤ 2*n+1 by omega)
    rw [show 2*(n+1)=(2*n+1)+1 by omega, Nat.choose_succ_succ', he,
      show 2*n+1+1-1=2*n+1 by omega, Nat.succ_sub_one]
    omega

theorem target_theorem : target_conjecture := by
  refine ⟨central_double, ?_⟩
  intro k
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let n : ℕ := 2^k
  have hn : 0 < n := Nat.pow_pos (by decide)
  have hn' : 2^(k+1)=2*n := by dsimp [n]; rw [pow_succ, mul_comm]
  have hds (j : ℕ) : (Nat.digits 2 (2^j)).sum = 1 := by
    rw [← mul_one (2^j), Nat.digits_base_pow_mul (by decide) (by decide), List.sum_append]
    have h1 : (Nat.digits 2 1).sum = 1 := by decide
    simp [h1]
  have hv := sub_one_mul_multiplicity_choose_eq_sub_sum_digits (p := 2)
    (show n ≤ 2^(k+1) by rw [hn']; omega)
  have hsub : 2^(k+1)-n=n := by rw [hn']; omega
  rw [hsub, show (2:ℕ)-1=1 by decide, one_mul, hds (k+1)] at hv
  change multiplicity 2 ((2^(k+1)).choose n) = (Nat.digits 2 (2^k)).sum +
    (Nat.digits 2 (2^k)).sum - 1 at hv
  rw [hds k] at hv
  have hN : (2^(k+1)).choose n ≠ 0 := Nat.choose_ne_zero (by rw [hn']; omega)
  have hnot : ¬ (2:ℕ)^2 ∣ (2^(k+1)).choose n := by
    intro h
    have hx := (multiplicity_dvd_iff_le (p := 2) hN).mp h
    omega
  have htwo : 2 ∣ (2^(k+1)).choose n := by
    rw [hn',central_double n hn]
    exact dvd_mul_right 2 _
  change ((2^(k+1)).choose n / 2)%2=1
  by_contra! h
  apply hnot
  change 4 ∣ (2^(k+1)).choose n
  omega

end SharpBounds



#print axioms SharpBounds.target_theorem
