/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b22-carmichael-totient-divisibility-4/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Totient
namespace SharpBounds

/-- Airtight Mathlib-bound spec: any counterexample `n` to Carmichael's totient conjecture
    (`∀ m, φ(m) = φ(n) → m = n`) is divisible by `4`. -/
def B22CarmichaelTotientDivisibility4Bound (D : ℝ) : Prop :=
  D = 4 ∧ ∀ n : ℕ, 1 ≤ n → (∀ m : ℕ, Nat.totient m = Nat.totient n → m = n) → 4 ∣ n

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B22CarmichaelTotientDivisibility4Bound (4 : ℝ) := by
  refine ⟨rfl, ?_⟩
  intro n hn hunique
  have hdouble (m : ℕ) (h : Odd m) : (2*m).totient = m.totient := by
    rw [Nat.totient_mul (Nat.coprime_two_left.mpr h), Nat.totient_prime Nat.prime_two]
    simp
  by_contra hn4
  rw [Nat.dvd_iff_mod_eq_zero] at hn4
  by_cases h : n % 2 = 1
  · have hodd : Odd n := ⟨n/2, by omega⟩
    have hh := hunique (2*n) (hdouble n hodd)
    omega
  · let m := n / 2
    have hm : n = 2*m := by dsimp [m]; omega
    have hodd : Odd m := ⟨m/2, by dsimp [m]; omega⟩
    have ht := hdouble m hodd
    rw [← hm] at ht
    have hh := hunique m ht.symm
    omega

#print axioms SharpBounds.target_bound
