module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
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

set_option maxHeartbeats 400000 in
private theorem sternNonrepresentation5993 {p b : ℕ} (hp : p.Prime) : p + 2*b^2 ≠ 5993 := by
  intro he
  have hb : b < 55 := by
    by_contra! h
    have hbig := Nat.pow_le_pow_left h 2
    norm_num at hbig
    omega
  have hnp : ¬ (5993 - 2*b^2).Prime := by
    interval_cases b <;> norm_num
  exact hnp (by rwa [show 5993 - 2*b^2 = p by omega])

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B23SternGoldbachExceptions2Bound (K : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B23SternGoldbachExceptions2Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/b23-stern-goldbach-exceptions-2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: at least `K` distinct odd composite integers `n` cannot be written
    as `p + 2*b²` with `p` prime and `b : ℕ` (`K = 2` for `{5777, 5993}`). -/
def B23SternGoldbachExceptions2Bound (K : ℝ) : Prop :=
  ∃ S : Finset ℕ, K ≤ (S.card : ℝ) ∧
    ∀ n ∈ S, Odd n ∧ 3 ≤ n ∧ ¬ n.Prime ∧
      ∀ p b : ℕ, p.Prime → p + 2 * b ^ 2 ≠ n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : B23SternGoldbachExceptions2Bound (2) := by
  unfold B23SternGoldbachExceptions2Bound
  refine ⟨{5777,5993}, by norm_num [Finset.card_insert_of_notMem], ?_⟩
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl
  · exact ⟨⟨2888, by norm_num⟩, by norm_num, by norm_num, fun _ _ => sternNonrepresentation5777⟩
  · exact ⟨⟨2996, by norm_num⟩, by norm_num, by norm_num, fun _ _ => sternNonrepresentation5993⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
