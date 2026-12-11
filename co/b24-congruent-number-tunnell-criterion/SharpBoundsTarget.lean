import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B24CongruentNumberTunnellCriterionBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B24CongruentNumberTunnellCriterionBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under co/b24-congruent-number-tunnell-criterion/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: verify Tunnell's ternary quadratic identity
    `#{2x² + y² + 8z² = n} = 2 * #{2x² + y² + 32z² = n}` for odd congruent witnesses `n = 5, 7`
    (exact factor `C = 2`). -/
def B24CongruentNumberTunnellCriterionBound (C : ℝ) : Prop :=
  let cnt : ℕ → ℕ → ℕ := fun n c =>
    ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
      (fun t => 2 * t.1 ^ 2 + t.2.1 ^ 2 + (c : ℤ) * t.2.2 ^ 2 = (n : ℤ))).card
  C = 2 ∧ cnt 5 8 = 2 * cnt 5 32 ∧ cnt 7 8 = 2 * cnt 7 32 ∧ cnt 1 8 ≠ 2 * cnt 1 32

theorem target_bound : B24CongruentNumberTunnellCriterionBound (2) := by
  let cnt : ℕ → ℕ → ℕ := fun n c =>
    ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
      (fun t => 2 * t.1 ^ 2 + t.2.1 ^ 2 + (c : ℤ) * t.2.2 ^ 2 = (n : ℤ))).card
  change (2 : ℝ) = 2 ∧ cnt 5 8 = 2 * cnt 5 32 ∧ cnt 7 8 = 2 * cnt 7 32 ∧
    cnt 1 8 ≠ 2 * cnt 1 32
  have residues : ∀ x y : ZMod 8, 2*x^2+y^2 ≠ 5 ∧ 2*x^2+y^2 ≠ 7 := by decide
  have zero_count (n c : ℕ) (hn : (n : ZMod 8) = 5 ∨ (n : ZMod 8) = 7)
      (hc : (c : ZMod 8) = 0) : cnt n c = 0 := by
    simp only [cnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨x,y,z⟩ _ h
    have hm := congrArg (fun t : ℤ => (t : ZMod 8)) h
    push_cast at hm
    rw [hc, zero_mul, add_zero] at hm
    rcases hn with hn | hn
    · exact (residues _ _).1 (hm.trans hn)
    · exact (residues _ _).2 (hm.trans hn)
  have h58 : cnt 5 8 = 0 := zero_count 5 8 (Or.inl rfl) rfl
  have h532 : cnt 5 32 = 0 := zero_count 5 32 (Or.inl rfl) rfl
  have h78 : cnt 7 8 = 0 := zero_count 7 8 (Or.inr rfl) rfl
  have h732 : cnt 7 32 = 0 := zero_count 7 32 (Or.inr rfl) rfl
  have h18 : cnt 1 8 = 2 := rfl
  have h132 : cnt 1 32 = 2 := rfl
  rw [h58, h532, h78, h732, h18, h132]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
