import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ei/b46-eisenstein-split-primes-count-le-200-exact-21/ (exclude .lake/) -/


namespace SharpBounds

/-- Count of Rational Primes 5 ≤ p ≤ 200 Splitting Completely in Eisenstein Integers ℤ[ω] (p ≡ 1 mod 3, ≥ C) (`|{5 <= p <= 200 prime : p == 1 (mod 3)}| >= C  (18 -> sharp 21)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 5 200).filter (fun p => Nat.Prime p ∧ p % 3 = 1)).card : ℕ) : ℝ)

theorem target_bound : target_pred (21) := by
  let good : Finset ℕ := {7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199}
  have hsub : good ⊆ (Finset.Icc 5 200).filter (fun p : ℕ => Nat.Prime p ∧ p % 3 = 1) := by
    intro p hp
    simp only [good, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by decide⟩,
        by constructor <;> norm_num⟩
  have hcard := (show 21 ≤ good.card by decide).trans (Finset.card_le_card hsub)
  unfold target_pred
  exact_mod_cast hcard

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
