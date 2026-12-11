module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
private theorem statementRange2889To2913 (k : ℕ) (hl : 2889 ≤ k) (hr : k < 2913) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2913To2937 (k : ℕ) (hl : 2913 ≤ k) (hr : k < 2937) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2889To2937 (k : ℕ) (hl : 2889 ≤ k) (hr : k < 2937) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2913
  · exact statementRange2889To2913 k hl h
  · exact statementRange2913To2937 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2937To2961 (k : ℕ) (hl : 2937 ≤ k) (hr : k < 2961) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2961To2985 (k : ℕ) (hl : 2961 ≤ k) (hr : k < 2985) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2985To2996 (k : ℕ) (hl : 2985 ≤ k) (hr : k < 2996) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2961To2996 (k : ℕ) (hl : 2961 ≤ k) (hr : k < 2996) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2985
  · exact statementRange2961To2985 k hl h
  · exact statementRange2985To2996 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2937To2996 (k : ℕ) (hl : 2937 ≤ k) (hr : k < 2996) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2961
  · exact statementRange2937To2961 k hl h
  · exact statementRange2961To2996 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2889To2996 (k : ℕ) (hl : 2889 ≤ k) (hr : k < 2996) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2937
  · exact statementRange2889To2937 k hl h
  · exact statementRange2937To2996 k (by omega) hr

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
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/b34-stern-second-exception-5993/ (exclude .lake/) -/


namespace SharpBounds

/-- Stern (1856) Second Odd Composite Counterexample to Goldbach's Other Conjecture (5,993 = 13 × 461) (`min {n > 5777 odd composite : forall b, not Prime (n - 2*b^2)} = C = 5993`). -/
def target_pred (C : ℝ) : Prop :=
  (∀ n : ℕ, 5778 ≤ n → n % 2 = 1 → ¬ n.Prime → (n : ℝ) < C → ∃ b ∈ Finset.range n, 2 * b ^ 2 < n ∧ Nat.Prime (n - 2 * b ^ 2)) ∧ ∃ n : ℕ, 5778 ≤ n ∧ n % 2 = 1 ∧ ¬ n.Prime ∧ (n : ℝ) ≤ C ∧ ∀ b ∈ Finset.range n, 2 * b ^ 2 < n → ¬ Nat.Prime (n - 2 * b ^ 2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (5993) := by
  unfold target_pred
  constructor
  · intro m hlo hodd hn hhi
    have hmax : m < 5993 := by exact_mod_cast hhi
    let k := m/2
    have he : m = 2*k+1 := by dsimp only [k]; omega
    have hl : 2889 ≤ k := by omega
    have hr : k < 2996 := by omega
    rw [he] at hn ⊢
    exact statementRange2889To2996 k hl hr hn
  · refine ⟨5993, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro b _ hb hp
    exact sternNonrepresentation5993 (p:=5993-2*b^2) (b:=b) hp (by omega)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
