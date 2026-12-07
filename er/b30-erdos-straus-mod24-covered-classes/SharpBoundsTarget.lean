/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b30-erdos-straus-mod24-covered-classes/ (or sharded slices/er/b30-erdos-straus-mod24-covered-classes/; exclude .lake/) -/

module

public import Mathlib

@[expose] public section

namespace SharpBounds

/-- Count `K` of residue classes `r ∈ Fin 24` for which every `n ≥ 2` with `n % 24 = r` satisfies Erdős–Straus (`K = 23` achievable elementarily). -/
def target_pred (K : ℝ) : Prop :=
  ∃ R : Finset (Fin 24), K ≤ (R.card : ℝ) ∧
    ∀ r ∈ R, ∀ n : ℕ, 2 ≤ n → n % 24 = r.1 →
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z

/-- Clear the four positive denominators to verify a proposed decomposition in ℕ. -/
private theorem of_product_identity (n x y z : ℕ)
    (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : 4 * x * y * z = n * (y * z + x * z + x * y)) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / n = 1 / x + 1 / y + 1 / z := by
  refine ⟨x, y, z, hx, hy, hz, ?_⟩
  have hq : (4 : ℚ) * x * y * z = n * ((y : ℚ) * z + x * z + x * y) := by
    exact_mod_cast h
  field_simp
  linear_combination hq

private theorem residue_cases : ∀ r : Fin 24, r ≠ 1 →
    r.val % 2 = 0 ∨ r.val % 3 = 0 ∨ r.val % 3 = 2 ∨
    r.val % 4 = 3 ∨ r.val % 8 = 5 := by decide

theorem target_bound : target_pred 23 := by
  refine ⟨Finset.univ.erase (1 : Fin 24), ?_, ?_⟩
  · norm_num [Finset.card_erase_of_mem]
  intro r hr n hn hres
  have hn₀ : 0 < n := by omega
  have cover := residue_cases r (Finset.mem_erase.mp hr).1
  rw [← hres] at cover
  simp only [Nat.mod_mod_of_dvd n (by decide : 2 ∣ 24),
    Nat.mod_mod_of_dvd n (by decide : 3 ∣ 24),
    Nat.mod_mod_of_dvd n (by decide : 4 ∣ 24),
    Nat.mod_mod_of_dvd n (by decide : 8 ∣ 24)] at cover
  rcases cover with h | h | h | h | h
  · obtain ⟨k, e⟩ : ∃ k, n = 2 * (k + 1) := ⟨n / 2 - 1, by omega⟩
    apply of_product_identity n (k + 1) n n <;> first | positivity | (rw [e]; ring)
  · obtain ⟨k, e⟩ : ∃ k, n = 3 * (k + 1) := ⟨n / 3 - 1, by omega⟩
    apply of_product_identity n (k + 1) (2 * n) (2 * n) <;> first | positivity | (rw [e]; ring)
  · obtain ⟨k, e⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    apply of_product_identity n n (k + 1) (n * (k + 1)) <;> first | positivity | (rw [e]; ring)
  · obtain ⟨k, e⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
    apply of_product_identity n (k + 1) (2 * n * (k + 1)) (2 * n * (k + 1)) <;>
      first | positivity | (rw [e]; ring)
  · obtain ⟨k, e⟩ : ∃ k, n = 8 * k + 5 := ⟨n / 8, by omega⟩
    apply of_product_identity n (2 * (k + 1)) (n * (k + 1)) (2 * n * (k + 1)) <;>
      first | positivity | (rw [e]; ring)

end SharpBounds

#print axioms SharpBounds.target_bound
