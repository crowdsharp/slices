/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B24FermatPepinPrimalityTestBound (N₀ : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B24FermatPepinPrimalityTestBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fe/b24-fermat-pepin-primality-test/ (exclude .lake/) -/

import Mathlib.NumberTheory.Fermat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Pépin's theorem (1877) — for every `n ≥ N₀` (`N₀ = 1`),
    `F_n = 2^(2^n) + 1` is prime iff `3^((F_n - 1)/2) ≡ -1 (mod F_n)`. -/
def B24FermatPepinPrimalityTestBound (N₀ : ℝ) : Prop :=
  1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ (n : ℝ) →
    let F := 2 ^ (2 ^ n) + 1
    F.Prime ↔ ((3 : ZMod F) ^ ((F - 1) / 2) = -1)

private theorem pepinNecessity (n : ℕ) (hn : 1 ≤ n) (hp : (Nat.fermatNumber n).Prime) :
    (3 : ZMod (Nat.fermatNumber n)) ^ ((Nat.fermatNumber n - 1)/2) = -1 := by
  let F := Nat.fermatNumber n
  letI : Fact (Nat.Prime F) := ⟨hp⟩
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hntwo : 2 ≤ (2 : ℕ)^n := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn
  have hd₄ : 4 ∣ (2 : ℕ)^(2^n) := by
    rw [show (2 : ℕ)^n = 2 + (2^n - 2) by omega, pow_add]
    exact dvd_mul_right _ _
  have h₄ : F % 4 = 1 := by
    change (2^(2^n) + 1) % 4 = 1
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd₄] <;> decide
  have h₃ : F % 3 = 2 := by
    obtain ⟨k,hk⟩ := (even_two.pow_of_ne_zero (by omega : n ≠ 0) : Even ((2 : ℕ)^n))
    change (2^(2^n) + 1) % 3 = 2
    rw [show (2 : ℕ)^n = 2*k by omega, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  have hleg : legendreSym F 3 = -1 := by
    change legendreSym F ((3 : ℕ) : ℤ) = -1
    rw [← legendreSym.quadratic_reciprocity_one_mod_four (p := F) (q := 3) h₄ (by decide)]
    apply (legendreSym.eq_neg_one_iff' 3).2
    rw [← ZMod.natCast_mod F 3, h₃]
    rintro ⟨a,ha⟩
    have hnot : ∀ z : ZMod 3, z*z ≠ 2 := by decide +kernel
    exact hnot a (by simpa [eq_comm] using ha)
  have hpow := legendreSym.eq_pow (p := F) (3 : ℤ)
  rw [hleg] at hpow
  have hhalf : F/2 = (F-1)/2 := by omega
  simpa [hhalf] using hpow.symm

theorem target_bound : B24FermatPepinPrimalityTestBound 1 := by
  refine ⟨le_rfl, ?_⟩
  intro n hn
  have h : 1 ≤ n := by exact_mod_cast hn
  exact ⟨pepinNecessity n h, Nat.pepin_primality' n⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
