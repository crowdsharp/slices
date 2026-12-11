import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/le/b32-least-quad-nonresidue-le-100/ (exclude .lake/) -/


namespace SharpBounds

/-- Upper bound `C` (`C = 7` exact) on the least quadratic non-residue modulo odd primes `p ≤ 100`. -/
def target_pred (C : ℝ) : Prop :=
  2 ≤ C ∧ ∀ p : ℕ, Nat.Prime p → Odd p → p ≤ 100 →
    ∃ a : ℕ, 1 ≤ a ∧ (a : ℝ) ≤ C ∧ ¬ IsSquare (a : ZMod p)

theorem target_bound : target_pred (7) := by
  refine ⟨by norm_num, ?_⟩
  intro p hp ho hp100
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨k,hk⟩ := ho
    omega
  have cert {a : ℕ} (ha : a % p ≠ 0) (ht : a ^ ((p-1)/2) % p ≠ 1) :
      ¬ IsSquare (a : ZMod p) := by
    letI : Fact p.Prime := ⟨hp⟩
    rintro ⟨x,hx⟩
    have hnon : (a : ZMod p) ≠ 0 := by
      intro h
      have he := congrArg ZMod.val h
      exact ha (by simpa only [ZMod.val_natCast, ZMod.val_zero] using he)
    have hx₀ : x ≠ 0 := by
      intro h
      exact hnon (by rw [hx,h,zero_mul])
    have he : 2*((p-1)/2) = p-1 := by
      obtain ⟨k,hk⟩ := ho
      omega
    have hF : (a : ZMod p)^((p-1)/2) = 1 := by
      rw [hx, ← pow_two, ← pow_mul, he]
      exact ZMod.pow_card_sub_one_eq_one hx₀
    have hv := congrArg ZMod.val hF
    rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one] at hv
    exact ht hv
  interval_cases p <;> norm_num at hp
  all_goals
    first
    | refine ⟨2, by decide, by norm_num, cert ?_ ?_⟩ <;> decide
    | refine ⟨3, by decide, by norm_num, cert ?_ ?_⟩ <;> decide
    | refine ⟨5, by decide, by norm_num, cert ?_ ?_⟩ <;> decide
    | refine ⟨7, by decide, by norm_num, cert ?_ ?_⟩ <;> decide

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
