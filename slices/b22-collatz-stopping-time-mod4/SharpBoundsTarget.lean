/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b22-collatz-stopping-time-mod4/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
namespace SharpBounds

/-- Airtight Mathlib-bound spec: among residues `r ∈ {0,1,2,3} mod 4`, at least fraction `c`
    satisfy `T^k(n) < n` within 4 Collatz steps for all `n ≥ 2` (`c = 3/4` exact). -/
def B22CollatzStoppingTimeMod4Bound (c : ℝ) : Prop :=
  let collatz : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else 3 * n + 1
  ∃ S : Finset (Fin 4),
    c ≤ (S.card : ℝ) / 4 ∧
    ∀ r ∈ S, ∀ n : ℕ, 2 ≤ n → n % 4 = r.1 →
      ∃ k : ℕ, k ≤ 4 ∧ collatz^[k] n < n

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B22CollatzStoppingTimeMod4Bound (3/4 : ℝ) := by
  unfold SharpBounds.B22CollatzStoppingTimeMod4Bound
  refine ⟨({0, 1, 2} : Finset (Fin 4)), ?_, ?_⟩
  · rw [show ({0, 1, 2} : Finset (Fin 4)).card = 3 by decide]
    norm_num
  · intro r hr n hn hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · refine ⟨1, by decide, ?_⟩
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Fin.val_zero] at hm ⊢
      split_ifs <;> omega
    · refine ⟨3, by decide, ?_⟩
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at *
      change n % 4 = 1 at hm
      split_ifs <;> omega
    · refine ⟨1, by decide, ?_⟩
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      change n % 4 = 2 at hm
      split_ifs <;> omega

#print axioms SharpBounds.target_bound
