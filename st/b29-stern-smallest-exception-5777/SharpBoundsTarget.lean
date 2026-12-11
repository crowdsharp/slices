module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

set_option maxHeartbeats 400000 in
private theorem sternNonrepresentation5777 {p b : ℕ} (hp : p.Prime) : p + 2*b^2 ≠ 5777 := by
  intro he
  have hb : b < 54 := by
    by_contra! h
    have hbig := Nat.pow_le_pow_left h 2
    norm_num at hbig
    omega
  have hnp : ¬ (5777 - 2*b^2).Prime := by
    interval_cases b <;> norm_num
  exact hnp (by rwa [show 5777 - 2*b^2 = p by omega])

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/b29-stern-smallest-exception-5777/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest odd composite integer `n ≤ C` not expressible as `p + 2b²` (`C = 5777` exact). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n : ℕ, 9 ≤ n ∧ Odd n ∧ ¬ Nat.Prime n ∧ (n : ℝ) ≤ C ∧
    ∀ (p b : ℕ), Nat.Prime p → p + 2 * b ^ 2 ≠ n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (5777) := by
  unfold target_pred
  exact ⟨5777, by norm_num, ⟨2888, by norm_num⟩, by norm_num, by norm_num,
    fun _ _ => sternNonrepresentation5777⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
