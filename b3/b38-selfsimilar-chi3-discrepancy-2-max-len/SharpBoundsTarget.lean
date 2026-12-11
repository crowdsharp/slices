/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/se/b38-selfsimilar-chi3-discrepancy-2-max-len/ (exclude .lake/) -/

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Discrepancy-2 Survival Length N ≥ C of Completely Multiplicative Self-Similar χ₃ (`max{N : forall d, k >= 1, k*d <= N -> |sum_{j=1}^k f_3(j*d)| <= 2} >= C  (sharp N = 12 for f_3(3^a m) = chi_3(m))`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ f : ℕ → ℤ, (∀ n ≥ 1, f n = 1 ∨ f n = -1) ∧ (∀ m n : ℕ, 1 ≤ m ∧ 1 ≤ n → f (m * n) = f m * f n) ∧ (∀ m : ℕ, m % 3 = 1 → f m = 1) ∧ (∀ m : ℕ, m % 3 = 2 → f m = -1) ∧ f 3 = 1 ∧ ∃ N : ℕ, C ≤ (N : ℝ) ∧ ∀ d k : ℕ, 1 ≤ d ∧ 1 ≤ k ∧ k * d ≤ N → |(((Finset.Icc 1 k).sum (fun j => f (j * d)) : ℤ) : ℝ)| ≤ 2

private def chi (n : ℕ) : ℤ :=
  if (ordCompl[3] n) % 3 = 1 then 1 else -1

private theorem chi_mod_cases (n : ℕ) (hn : n ≠ 0) :
    (ordCompl[3] n) % 3 = 1 ∨ (ordCompl[3] n) % 3 = 2 := by
  have hd := Nat.not_dvd_ordCompl (p := 3) (by decide) hn
  have hmod := Nat.mod_lt (ordCompl[3] n) (by decide : 0 < 3)
  have hne : (ordCompl[3] n) % 3 ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
  omega

private theorem chi_mul (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) : chi (m * n) = chi m * chi n := by
  unfold chi
  rw [Nat.ordCompl_mul, Nat.mul_mod]
  rcases chi_mod_cases m (by omega) with h | h <;>
    rcases chi_mod_cases n (by omega) with h' | h' <;>
    norm_num [h, h']

private theorem chi_fixed (m : ℕ) (h : m % 3 ≠ 0) : ordCompl[3] m = m := by
  exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd m (by decide : Nat.Prime 3)).2
    (Or.inr (fun hd => h (Nat.mod_eq_zero_of_dvd hd)))

theorem target_bound : target_pred 12 := by
  refine ⟨chi, ?_, fun m n h => chi_mul m n h.1 h.2, ?_, ?_, by decide +kernel, 12, by norm_num, ?_⟩
  · intro n _
    unfold chi
    split <;> simp
  · intro m hm
    simp [chi, chi_fixed m (by omega), hm]
  · intro m hm
    simp [chi, chi_fixed m (by omega), hm]
  · intro d k hk
    obtain ⟨hd, hk, hb⟩ := hk
    have hd' : d < 13 := by
      have h := Nat.mul_le_mul_right d hk
      simp only [Nat.one_mul] at h
      omega
    have hk' : k < 13 := by
      have h := Nat.mul_le_mul_left k hd
      simp only [Nat.mul_one] at h
      omega
    have hfin : ∀ d k : Fin 13, 1 ≤ d.val → 1 ≤ k.val → k.val * d.val ≤ 12 →
        |∑ j ∈ Finset.Icc 1 k.val, chi (j * d.val)| ≤ 2 := by
      decide +kernel
    have h := hfin ⟨d, hd'⟩ ⟨k, hk'⟩ hd hk hb
    change |((∑ j ∈ Finset.Icc 1 k, chi (j * d) : ℤ) : ℝ)| ≤ 2
    exact_mod_cast h

#print axioms target_bound

end SharpBounds
