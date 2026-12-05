/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b24-cullen-small-primes-c1-c141/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.LucasPrimality
namespace SharpBounds

/-- Airtight Mathlib-bound spec: at least `K` distinct Cullen/Woodall prime witnesses
    (`n·2^n + 1` or `n·2^n - 1` prime; e.g. `C₁=3, W₂=7, W₃=23, W₆=383, W₃₀=32212254719`). -/
def B24CullenSmallPrimesC1C141Bound (K : ℝ) : Prop :=
  ∃ S : Finset (ℕ × Bool), K ≤ (S.card : ℝ) ∧
    ∀ p ∈ S, 1 ≤ p.1 ∧
      (if p.2 then (p.1 * 2 ^ p.1 + 1).Prime else (p.1 * 2 ^ p.1 - 1).Prime)

end SharpBounds

private theorem certPrime_3 : Nat.Prime 3 := by decide

private theorem certPrime_7 : Nat.Prime 7 := by decide

private theorem certPrime_23 : Nat.Prime 23 := by decide

private theorem certPrime_383 : Nat.Prime 383 := by decide

private theorem certPrime_2 : Nat.Prime 2 := by decide

private theorem certPrime_47 : Nat.Prime 47 := by decide

private theorem certPrime_393050634124102232869567034555427371542904833 : Nat.Prime 393050634124102232869567034555427371542904833 := by
  apply lucas_primality 393050634124102232869567034555427371542904833 ((15 : ℕ) : ZMod 393050634124102232869567034555427371542904833)
  · change (15 : ZMod 393050634124102232869567034555427371542904833) ^ 393050634124102232869567034555427371542904832 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show (393050634124102232869567034555427371542904833 : ℕ) - 1 = 2 ^ 141 * (3 ^ 1 * (47 ^ 1)) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with h0 | h1 | h2
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_2 h0
      subst q
      change (15 : ZMod 393050634124102232869567034555427371542904833) ^ 196525317062051116434783517277713685771452416 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_3 h1
      subst q
      change (15 : ZMod 393050634124102232869567034555427371542904833) ^ 131016878041367410956522344851809123847634944 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_47 h2
      subst q
      change (15 : ZMod 393050634124102232869567034555427371542904833) ^ 8362779449448983678075894352243135564742656 ≠ 1
      reduce_mod_char <;> decide

theorem SharpBounds.target_bound : SharpBounds.B24CullenSmallPrimesC1C141Bound (5 : ℝ) := by
  refine ⟨({(1, true), (2, false), (3, false), (6, false), (141, true)} : Finset (ℕ × Bool)), ?_, ?_⟩
  · have hc : ({(1, true), (2, false), (3, false), (6, false), (141, true)} : Finset (ℕ × Bool)).card = 5 := by decide
    rw [hc]
    norm_num
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, certPrime_3⟩
    · exact ⟨by decide, certPrime_7⟩
    · exact ⟨by decide, certPrime_23⟩
    · exact ⟨by decide, certPrime_383⟩
    · exact ⟨by decide, certPrime_393050634124102232869567034555427371542904833⟩

#print axioms SharpBounds.target_bound
