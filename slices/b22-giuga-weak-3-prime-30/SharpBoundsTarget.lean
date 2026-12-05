/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b22-giuga-weak-3-prime-30/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
namespace SharpBounds

/-- Airtight Mathlib-bound spec: `n = 30` is composite and satisfies the weak Giuga condition
    `∀ p ∣ n, p.Prime → p ∣ (n / p - 1)`, with no smaller composite doing so (`C = 30` exact). -/
def B22GiugaWeak3Prime30Bound (C : ℝ) : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ ¬ n.Prime ∧
    (∀ p : ℕ, p.Prime → p ∣ n → p ∣ (n / p - 1)) ∧
    (∀ m : ℕ, 2 ≤ m → m < n → ¬ m.Prime → ¬ ∀ p : ℕ, p.Prime → p ∣ m → p ∣ (m / p - 1)) ∧
    (n : ℝ) ≤ C

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B22GiugaWeak3Prime30Bound (30 : ℝ) := by
  refine ⟨30, by decide, by decide, ?_, ?_, by norm_num⟩
  · have cert : ∀ p : Fin 31, p.val.Prime → p.val ∣ 30 → p.val ∣ (30 / p.val - 1) := by decide
    intro p hp hd
    exact cert ⟨p, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hp hd
  · have cert : ∀ m : Fin 30, 2 ≤ m.val → ¬m.val.Prime →
        ∃ p : Fin 30, p.val.Prime ∧ p.val ∣ m.val ∧ ¬p.val ∣ (m.val / p.val - 1) := by decide
    intro m hm hlt hnot hclaim
    obtain ⟨p, hp, hd, hn⟩ := cert ⟨m, hlt⟩ hm hnot
    exact hn (hclaim p.val hp hd)

#print axioms SharpBounds.target_bound
