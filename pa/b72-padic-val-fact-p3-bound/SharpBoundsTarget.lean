import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pa/b72-padic-val-fact-p3-bound/ (exclude .lake/) -/


namespace SharpBounds

/-- Legendre's 3-adic factorial bound `padicValNat 3 (Nat.factorial n) ≤ C * n` for `n ≥ 1` (`C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, 1 ≤ n → (padicValNat 3 (Nat.factorial n) : ℝ) ≤ C * (n : ℝ)

theorem target_bound : target_pred (1/2) := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨by norm_num, ?_⟩
  intro n hn
  have h := sub_one_mul_multiplicity_factorial_lt_of_ne_zero 3 (show n ≠ 0 by omega)
  have hc : (2 : ℝ) * (padicValNat 3 n.factorial : ℝ) < (n : ℝ) := by
    rw [Nat.padicValNat_def]
    exact_mod_cast h
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
