import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pa/b72-padic-val-mult-p5/ (exclude .lake/) -/


namespace SharpBounds

/-- 5-adic valuation multiplicativity `|v5(a*b) - (v5 a + v5 b)| ≤ C` for `a, b ≥ 1` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    |(padicValNat 5 (a * b) : ℝ) - ((padicValNat 5 a : ℝ) + (padicValNat 5 b : ℝ))| ≤ C

theorem target_bound : target_pred (0) := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro a b ha hb
  simp only [Nat.padicValNat_def]
  rw [Nat.multiplicity_mul (p := 5) (by omega) (by omega), Nat.cast_add, sub_self, abs_zero]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
