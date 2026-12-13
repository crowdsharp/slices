import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B14SzpiroRatioRecordBound (S : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B14SzpiroRatioRecordBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under sz/b14-szpiro-ratio-record/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: record Szpiro ratio `σ(E) = log|Δ_min| / log(N_E) ≥ S`
    (Nitaj / de Weger record `S = 9.575`): there exists a nonsingular integer Weierstrass curve
    `y² = x³ + A x + B` with `Δ = -16(4 A³ + 27 B²) ≠ 0` and `rad(Δ)` small enough that
    `log |Δ| / log (rad Δ) ≥ S`. -/
def B14SzpiroRatioRecordBound (S : ℝ) : Prop :=
  ∃ A B : ℤ,
    let Δ : ℤ := -16 * (4 * A ^ 3 + 27 * B ^ 2)
    Δ ≠ 0 ∧
    let radΔ : ℕ := ∏ p ∈ Δ.natAbs.primeFactors, p
    2 ≤ radΔ ∧ S ≤ Real.log (Δ.natAbs : ℝ) / Real.log (radΔ : ℝ)

theorem target_bound : B14SzpiroRatioRecordBound (383/40) := by
  refine ⟨0, 6^5, ?_⟩
  dsimp only []
  have hmag : (-16 * (4 * (0 : ℤ)^3 + 27 * (6^5 : ℤ)^2)).natAbs =
      (6 : ℕ)^10 * (2^4 * 3^3) := by norm_num
  refine ⟨by norm_num, ?_⟩
  rw [hmag]
  have h6 : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2*3 from rfl, Nat.primeFactors_mul (by decide) (by decide),
      (show Nat.Prime 2 by norm_num).primeFactors, (show Nat.Prime 3 by norm_num).primeFactors]
    decide
  have hpf : ((6 : ℕ)^10 * (2^4 * 3^3)).primeFactors = {2,3} := by
    rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_pow _ (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by decide) (by norm_num : Nat.Prime 2),
      Nat.primeFactors_prime_pow (by decide) (by norm_num : Nat.Prime 3), h6]
    decide
  rw [hpf, show (∏ p ∈ ({2,3} : Finset ℕ), p) = 6 by decide]
  refine ⟨by norm_num, ?_⟩
  have hR : (6 : ℝ) ^ (10 : ℕ) ≤ (((6 : ℕ)^10 * (2^4 * 3^3)) : ℝ) := by norm_num
  have hlog := Real.log_le_log (by positivity) hR
  rw [Real.log_pow] at hlog
  have hp : 0 < Real.log 6 := Real.log_pos (by norm_num)
  apply (le_div_iff₀ hp).2
  norm_num only [Nat.cast_ofNat] at hlog ⊢
  linarith only [hlog, hp]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
