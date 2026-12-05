/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b23-sophie-germain-cunningham-len/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
namespace SharpBounds

/-- Airtight Mathlib-bound spec: every Sophie Germain prime `p > 3` satisfies `p % 6 = 5`
    (modulus `M = 6`). -/
def B23SophieGermainCunninghamLenBound (M : ℝ) : Prop :=
  M = 6 ∧ ∀ p : ℕ, p.Prime → (2 * p + 1).Prime → 3 < p → p % 6 = 5

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B23SophieGermainCunninghamLenBound (6 : ℝ) := by
  refine ⟨rfl, ?_⟩
  intro p hp hq hp3
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hpnd : ¬ 3 ∣ p := by
    intro h
    exact (by decide : (3 : ℕ) ≠ 1) ((hp.eq_one_or_self_of_dvd 3 h).resolve_right (by omega))
  have hqnd : ¬ 3 ∣ (2*p+1) := by
    intro h
    exact (by decide : (3 : ℕ) ≠ 1) ((hq.eq_one_or_self_of_dvd 3 h).resolve_right (by omega))
  rw [Nat.dvd_iff_mod_eq_zero] at hpnd hqnd
  have hp3r : p % 3 = 2 := by
    by_contra! hf
    have h1 : p % 3 = 1 := by omega
    apply hqnd
    rw [Nat.add_mod (2*p) 1 3, Nat.mul_mod 2 p 3, h1]
  have h2 : p % 6 % 2 = 1 := (Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)).trans hodd
  have h3 : p % 6 % 3 = 2 := (Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)).trans hp3r
  omega

#print axioms SharpBounds.target_bound
