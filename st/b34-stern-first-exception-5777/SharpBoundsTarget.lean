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
private theorem statementRange4To28 (k : ℕ) (hl : 4 ≤ k) (hr : k < 28) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange28To52 (k : ℕ) (hl : 28 ≤ k) (hr : k < 52) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange52To76 (k : ℕ) (hl : 52 ≤ k) (hr : k < 76) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange28To76 (k : ℕ) (hl : 28 ≤ k) (hr : k < 76) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 52
  · exact statementRange28To52 k hl h
  · exact statementRange52To76 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange4To76 (k : ℕ) (hl : 4 ≤ k) (hr : k < 76) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 28
  · exact statementRange4To28 k hl h
  · exact statementRange28To76 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange76To100 (k : ℕ) (hl : 76 ≤ k) (hr : k < 100) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange100To124 (k : ℕ) (hl : 100 ≤ k) (hr : k < 124) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange76To124 (k : ℕ) (hl : 76 ≤ k) (hr : k < 124) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 100
  · exact statementRange76To100 k hl h
  · exact statementRange100To124 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange124To148 (k : ℕ) (hl : 124 ≤ k) (hr : k < 148) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange148To172 (k : ℕ) (hl : 148 ≤ k) (hr : k < 172) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange124To172 (k : ℕ) (hl : 124 ≤ k) (hr : k < 172) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 148
  · exact statementRange124To148 k hl h
  · exact statementRange148To172 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange76To172 (k : ℕ) (hl : 76 ≤ k) (hr : k < 172) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 124
  · exact statementRange76To124 k hl h
  · exact statementRange124To172 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange4To172 (k : ℕ) (hl : 4 ≤ k) (hr : k < 172) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 76
  · exact statementRange4To76 k hl h
  · exact statementRange76To172 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange172To196 (k : ℕ) (hl : 172 ≤ k) (hr : k < 196) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange196To220 (k : ℕ) (hl : 196 ≤ k) (hr : k < 220) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange172To220 (k : ℕ) (hl : 172 ≤ k) (hr : k < 220) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 196
  · exact statementRange172To196 k hl h
  · exact statementRange196To220 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange220To244 (k : ℕ) (hl : 220 ≤ k) (hr : k < 244) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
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
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange244To268 (k : ℕ) (hl : 244 ≤ k) (hr : k < 268) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange220To268 (k : ℕ) (hl : 220 ≤ k) (hr : k < 268) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 244
  · exact statementRange220To244 k hl h
  · exact statementRange244To268 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange172To268 (k : ℕ) (hl : 172 ≤ k) (hr : k < 268) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 220
  · exact statementRange172To220 k hl h
  · exact statementRange220To268 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange268To292 (k : ℕ) (hl : 268 ≤ k) (hr : k < 292) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange292To316 (k : ℕ) (hl : 292 ≤ k) (hr : k < 316) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange268To316 (k : ℕ) (hl : 268 ≤ k) (hr : k < 316) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 292
  · exact statementRange268To292 k hl h
  · exact statementRange292To316 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange316To340 (k : ℕ) (hl : 316 ≤ k) (hr : k < 340) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange340To364 (k : ℕ) (hl : 340 ≤ k) (hr : k < 364) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange316To364 (k : ℕ) (hl : 316 ≤ k) (hr : k < 364) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 340
  · exact statementRange316To340 k hl h
  · exact statementRange340To364 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange268To364 (k : ℕ) (hl : 268 ≤ k) (hr : k < 364) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 316
  · exact statementRange268To316 k hl h
  · exact statementRange316To364 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange172To364 (k : ℕ) (hl : 172 ≤ k) (hr : k < 364) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 268
  · exact statementRange172To268 k hl h
  · exact statementRange268To364 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange4To364 (k : ℕ) (hl : 4 ≤ k) (hr : k < 364) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 172
  · exact statementRange4To172 k hl h
  · exact statementRange172To364 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange364To388 (k : ℕ) (hl : 364 ≤ k) (hr : k < 388) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange388To412 (k : ℕ) (hl : 388 ≤ k) (hr : k < 412) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange412To436 (k : ℕ) (hl : 412 ≤ k) (hr : k < 436) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange388To436 (k : ℕ) (hl : 388 ≤ k) (hr : k < 436) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 412
  · exact statementRange388To412 k hl h
  · exact statementRange412To436 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange364To436 (k : ℕ) (hl : 364 ≤ k) (hr : k < 436) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 388
  · exact statementRange364To388 k hl h
  · exact statementRange388To436 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange436To460 (k : ℕ) (hl : 436 ≤ k) (hr : k < 460) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange460To484 (k : ℕ) (hl : 460 ≤ k) (hr : k < 484) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange436To484 (k : ℕ) (hl : 436 ≤ k) (hr : k < 484) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 460
  · exact statementRange436To460 k hl h
  · exact statementRange460To484 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange484To508 (k : ℕ) (hl : 484 ≤ k) (hr : k < 508) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange508To532 (k : ℕ) (hl : 508 ≤ k) (hr : k < 532) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange484To532 (k : ℕ) (hl : 484 ≤ k) (hr : k < 532) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 508
  · exact statementRange484To508 k hl h
  · exact statementRange508To532 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange436To532 (k : ℕ) (hl : 436 ≤ k) (hr : k < 532) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 484
  · exact statementRange436To484 k hl h
  · exact statementRange484To532 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange364To532 (k : ℕ) (hl : 364 ≤ k) (hr : k < 532) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 436
  · exact statementRange364To436 k hl h
  · exact statementRange436To532 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange532To556 (k : ℕ) (hl : 532 ≤ k) (hr : k < 556) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange556To580 (k : ℕ) (hl : 556 ≤ k) (hr : k < 580) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange532To580 (k : ℕ) (hl : 532 ≤ k) (hr : k < 580) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 556
  · exact statementRange532To556 k hl h
  · exact statementRange556To580 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange580To604 (k : ℕ) (hl : 580 ≤ k) (hr : k < 604) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange604To628 (k : ℕ) (hl : 604 ≤ k) (hr : k < 628) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange580To628 (k : ℕ) (hl : 580 ≤ k) (hr : k < 628) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 604
  · exact statementRange580To604 k hl h
  · exact statementRange604To628 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange532To628 (k : ℕ) (hl : 532 ≤ k) (hr : k < 628) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 580
  · exact statementRange532To580 k hl h
  · exact statementRange580To628 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange628To652 (k : ℕ) (hl : 628 ≤ k) (hr : k < 652) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange652To676 (k : ℕ) (hl : 652 ≤ k) (hr : k < 676) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange628To676 (k : ℕ) (hl : 628 ≤ k) (hr : k < 676) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 652
  · exact statementRange628To652 k hl h
  · exact statementRange652To676 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange676To700 (k : ℕ) (hl : 676 ≤ k) (hr : k < 700) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange700To724 (k : ℕ) (hl : 700 ≤ k) (hr : k < 724) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨24, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange676To724 (k : ℕ) (hl : 676 ≤ k) (hr : k < 724) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 700
  · exact statementRange676To700 k hl h
  · exact statementRange700To724 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange628To724 (k : ℕ) (hl : 628 ≤ k) (hr : k < 724) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 676
  · exact statementRange628To676 k hl h
  · exact statementRange676To724 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange532To724 (k : ℕ) (hl : 532 ≤ k) (hr : k < 724) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 628
  · exact statementRange532To628 k hl h
  · exact statementRange628To724 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange364To724 (k : ℕ) (hl : 364 ≤ k) (hr : k < 724) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 532
  · exact statementRange364To532 k hl h
  · exact statementRange532To724 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange4To724 (k : ℕ) (hl : 4 ≤ k) (hr : k < 724) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 364
  · exact statementRange4To364 k hl h
  · exact statementRange364To724 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange724To748 (k : ℕ) (hl : 724 ≤ k) (hr : k < 748) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange748To772 (k : ℕ) (hl : 748 ≤ k) (hr : k < 772) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange772To796 (k : ℕ) (hl : 772 ≤ k) (hr : k < 796) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange748To796 (k : ℕ) (hl : 748 ≤ k) (hr : k < 796) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 772
  · exact statementRange748To772 k hl h
  · exact statementRange772To796 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange724To796 (k : ℕ) (hl : 724 ≤ k) (hr : k < 796) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 748
  · exact statementRange724To748 k hl h
  · exact statementRange748To796 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange796To820 (k : ℕ) (hl : 796 ≤ k) (hr : k < 820) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange820To844 (k : ℕ) (hl : 820 ≤ k) (hr : k < 844) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange796To844 (k : ℕ) (hl : 796 ≤ k) (hr : k < 844) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 820
  · exact statementRange796To820 k hl h
  · exact statementRange820To844 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange844To868 (k : ℕ) (hl : 844 ≤ k) (hr : k < 868) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨21, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange868To892 (k : ℕ) (hl : 868 ≤ k) (hr : k < 892) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange844To892 (k : ℕ) (hl : 844 ≤ k) (hr : k < 892) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 868
  · exact statementRange844To868 k hl h
  · exact statementRange868To892 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange796To892 (k : ℕ) (hl : 796 ≤ k) (hr : k < 892) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 844
  · exact statementRange796To844 k hl h
  · exact statementRange844To892 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange724To892 (k : ℕ) (hl : 724 ≤ k) (hr : k < 892) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 796
  · exact statementRange724To796 k hl h
  · exact statementRange796To892 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange892To916 (k : ℕ) (hl : 892 ≤ k) (hr : k < 916) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange916To940 (k : ℕ) (hl : 916 ≤ k) (hr : k < 940) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨21, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange892To940 (k : ℕ) (hl : 892 ≤ k) (hr : k < 940) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 916
  · exact statementRange892To916 k hl h
  · exact statementRange916To940 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange940To964 (k : ℕ) (hl : 940 ≤ k) (hr : k < 964) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange964To988 (k : ℕ) (hl : 964 ≤ k) (hr : k < 988) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange940To988 (k : ℕ) (hl : 940 ≤ k) (hr : k < 988) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 964
  · exact statementRange940To964 k hl h
  · exact statementRange964To988 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange892To988 (k : ℕ) (hl : 892 ≤ k) (hr : k < 988) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 940
  · exact statementRange892To940 k hl h
  · exact statementRange940To988 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange988To1012 (k : ℕ) (hl : 988 ≤ k) (hr : k < 1012) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1012To1036 (k : ℕ) (hl : 1012 ≤ k) (hr : k < 1036) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange988To1036 (k : ℕ) (hl : 988 ≤ k) (hr : k < 1036) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1012
  · exact statementRange988To1012 k hl h
  · exact statementRange1012To1036 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1036To1060 (k : ℕ) (hl : 1036 ≤ k) (hr : k < 1060) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1060To1084 (k : ℕ) (hl : 1060 ≤ k) (hr : k < 1084) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨24, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1036To1084 (k : ℕ) (hl : 1036 ≤ k) (hr : k < 1084) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1060
  · exact statementRange1036To1060 k hl h
  · exact statementRange1060To1084 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange988To1084 (k : ℕ) (hl : 988 ≤ k) (hr : k < 1084) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1036
  · exact statementRange988To1036 k hl h
  · exact statementRange1036To1084 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange892To1084 (k : ℕ) (hl : 892 ≤ k) (hr : k < 1084) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 988
  · exact statementRange892To988 k hl h
  · exact statementRange988To1084 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange724To1084 (k : ℕ) (hl : 724 ≤ k) (hr : k < 1084) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 892
  · exact statementRange724To892 k hl h
  · exact statementRange892To1084 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1084To1108 (k : ℕ) (hl : 1084 ≤ k) (hr : k < 1108) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1108To1132 (k : ℕ) (hl : 1108 ≤ k) (hr : k < 1132) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1132To1156 (k : ℕ) (hl : 1132 ≤ k) (hr : k < 1156) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange1108To1156 (k : ℕ) (hl : 1108 ≤ k) (hr : k < 1156) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1132
  · exact statementRange1108To1132 k hl h
  · exact statementRange1132To1156 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1084To1156 (k : ℕ) (hl : 1084 ≤ k) (hr : k < 1156) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1108
  · exact statementRange1084To1108 k hl h
  · exact statementRange1108To1156 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1156To1180 (k : ℕ) (hl : 1156 ≤ k) (hr : k < 1180) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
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
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1180To1204 (k : ℕ) (hl : 1180 ≤ k) (hr : k < 1204) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1156To1204 (k : ℕ) (hl : 1156 ≤ k) (hr : k < 1204) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1180
  · exact statementRange1156To1180 k hl h
  · exact statementRange1180To1204 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1204To1228 (k : ℕ) (hl : 1204 ≤ k) (hr : k < 1228) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1228To1252 (k : ℕ) (hl : 1228 ≤ k) (hr : k < 1252) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨17, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange1204To1252 (k : ℕ) (hl : 1204 ≤ k) (hr : k < 1252) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1228
  · exact statementRange1204To1228 k hl h
  · exact statementRange1228To1252 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1156To1252 (k : ℕ) (hl : 1156 ≤ k) (hr : k < 1252) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1204
  · exact statementRange1156To1204 k hl h
  · exact statementRange1204To1252 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1084To1252 (k : ℕ) (hl : 1084 ≤ k) (hr : k < 1252) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1156
  · exact statementRange1084To1156 k hl h
  · exact statementRange1156To1252 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1252To1276 (k : ℕ) (hl : 1252 ≤ k) (hr : k < 1276) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨27, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange1276To1300 (k : ℕ) (hl : 1276 ≤ k) (hr : k < 1300) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1252To1300 (k : ℕ) (hl : 1252 ≤ k) (hr : k < 1300) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1276
  · exact statementRange1252To1276 k hl h
  · exact statementRange1276To1300 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1300To1324 (k : ℕ) (hl : 1300 ≤ k) (hr : k < 1324) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange1324To1348 (k : ℕ) (hl : 1324 ≤ k) (hr : k < 1348) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1300To1348 (k : ℕ) (hl : 1300 ≤ k) (hr : k < 1348) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1324
  · exact statementRange1300To1324 k hl h
  · exact statementRange1324To1348 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1252To1348 (k : ℕ) (hl : 1252 ≤ k) (hr : k < 1348) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1300
  · exact statementRange1252To1300 k hl h
  · exact statementRange1300To1348 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1348To1372 (k : ℕ) (hl : 1348 ≤ k) (hr : k < 1372) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1372To1396 (k : ℕ) (hl : 1372 ≤ k) (hr : k < 1396) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange1348To1396 (k : ℕ) (hl : 1348 ≤ k) (hr : k < 1396) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1372
  · exact statementRange1348To1372 k hl h
  · exact statementRange1372To1396 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1396To1420 (k : ℕ) (hl : 1396 ≤ k) (hr : k < 1420) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1420To1444 (k : ℕ) (hl : 1420 ≤ k) (hr : k < 1444) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange1396To1444 (k : ℕ) (hl : 1396 ≤ k) (hr : k < 1444) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1420
  · exact statementRange1396To1420 k hl h
  · exact statementRange1420To1444 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1348To1444 (k : ℕ) (hl : 1348 ≤ k) (hr : k < 1444) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1396
  · exact statementRange1348To1396 k hl h
  · exact statementRange1396To1444 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1252To1444 (k : ℕ) (hl : 1252 ≤ k) (hr : k < 1444) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1348
  · exact statementRange1252To1348 k hl h
  · exact statementRange1348To1444 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1084To1444 (k : ℕ) (hl : 1084 ≤ k) (hr : k < 1444) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1252
  · exact statementRange1084To1252 k hl h
  · exact statementRange1252To1444 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange724To1444 (k : ℕ) (hl : 724 ≤ k) (hr : k < 1444) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1084
  · exact statementRange724To1084 k hl h
  · exact statementRange1084To1444 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange4To1444 (k : ℕ) (hl : 4 ≤ k) (hr : k < 1444) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 724
  · exact statementRange4To724 k hl h
  · exact statementRange724To1444 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1444To1468 (k : ℕ) (hl : 1444 ≤ k) (hr : k < 1468) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1468To1492 (k : ℕ) (hl : 1468 ≤ k) (hr : k < 1492) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1492To1516 (k : ℕ) (hl : 1492 ≤ k) (hr : k < 1516) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1468To1516 (k : ℕ) (hl : 1468 ≤ k) (hr : k < 1516) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1492
  · exact statementRange1468To1492 k hl h
  · exact statementRange1492To1516 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1444To1516 (k : ℕ) (hl : 1444 ≤ k) (hr : k < 1516) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1468
  · exact statementRange1444To1468 k hl h
  · exact statementRange1468To1516 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1516To1540 (k : ℕ) (hl : 1516 ≤ k) (hr : k < 1540) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨24, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange1540To1564 (k : ℕ) (hl : 1540 ≤ k) (hr : k < 1564) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1516To1564 (k : ℕ) (hl : 1516 ≤ k) (hr : k < 1564) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1540
  · exact statementRange1516To1540 k hl h
  · exact statementRange1540To1564 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1564To1588 (k : ℕ) (hl : 1564 ≤ k) (hr : k < 1588) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1588To1612 (k : ℕ) (hl : 1588 ≤ k) (hr : k < 1612) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1564To1612 (k : ℕ) (hl : 1564 ≤ k) (hr : k < 1612) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1588
  · exact statementRange1564To1588 k hl h
  · exact statementRange1588To1612 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1516To1612 (k : ℕ) (hl : 1516 ≤ k) (hr : k < 1612) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1564
  · exact statementRange1516To1564 k hl h
  · exact statementRange1564To1612 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1444To1612 (k : ℕ) (hl : 1444 ≤ k) (hr : k < 1612) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1516
  · exact statementRange1444To1516 k hl h
  · exact statementRange1516To1612 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1612To1636 (k : ℕ) (hl : 1612 ≤ k) (hr : k < 1636) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨21, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange1636To1660 (k : ℕ) (hl : 1636 ≤ k) (hr : k < 1660) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange1612To1660 (k : ℕ) (hl : 1612 ≤ k) (hr : k < 1660) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1636
  · exact statementRange1612To1636 k hl h
  · exact statementRange1636To1660 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1660To1684 (k : ℕ) (hl : 1660 ≤ k) (hr : k < 1684) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1684To1708 (k : ℕ) (hl : 1684 ≤ k) (hr : k < 1708) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1660To1708 (k : ℕ) (hl : 1660 ≤ k) (hr : k < 1708) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1684
  · exact statementRange1660To1684 k hl h
  · exact statementRange1684To1708 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1612To1708 (k : ℕ) (hl : 1612 ≤ k) (hr : k < 1708) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1660
  · exact statementRange1612To1660 k hl h
  · exact statementRange1660To1708 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1708To1732 (k : ℕ) (hl : 1708 ≤ k) (hr : k < 1732) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange1732To1756 (k : ℕ) (hl : 1732 ≤ k) (hr : k < 1756) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨21, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange1708To1756 (k : ℕ) (hl : 1708 ≤ k) (hr : k < 1756) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1732
  · exact statementRange1708To1732 k hl h
  · exact statementRange1732To1756 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1756To1780 (k : ℕ) (hl : 1756 ≤ k) (hr : k < 1780) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨21, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange1780To1804 (k : ℕ) (hl : 1780 ≤ k) (hr : k < 1804) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange1756To1804 (k : ℕ) (hl : 1756 ≤ k) (hr : k < 1804) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1780
  · exact statementRange1756To1780 k hl h
  · exact statementRange1780To1804 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1708To1804 (k : ℕ) (hl : 1708 ≤ k) (hr : k < 1804) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1756
  · exact statementRange1708To1756 k hl h
  · exact statementRange1756To1804 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1612To1804 (k : ℕ) (hl : 1612 ≤ k) (hr : k < 1804) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1708
  · exact statementRange1612To1708 k hl h
  · exact statementRange1708To1804 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1444To1804 (k : ℕ) (hl : 1444 ≤ k) (hr : k < 1804) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1612
  · exact statementRange1444To1612 k hl h
  · exact statementRange1612To1804 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1804To1828 (k : ℕ) (hl : 1804 ≤ k) (hr : k < 1828) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1828To1852 (k : ℕ) (hl : 1828 ≤ k) (hr : k < 1852) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨21, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1852To1876 (k : ℕ) (hl : 1852 ≤ k) (hr : k < 1876) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨21, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1828To1876 (k : ℕ) (hl : 1828 ≤ k) (hr : k < 1876) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1852
  · exact statementRange1828To1852 k hl h
  · exact statementRange1852To1876 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1804To1876 (k : ℕ) (hl : 1804 ≤ k) (hr : k < 1876) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1828
  · exact statementRange1804To1828 k hl h
  · exact statementRange1828To1876 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1876To1900 (k : ℕ) (hl : 1876 ≤ k) (hr : k < 1900) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨11, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1900To1924 (k : ℕ) (hl : 1900 ≤ k) (hr : k < 1924) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange1876To1924 (k : ℕ) (hl : 1876 ≤ k) (hr : k < 1924) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1900
  · exact statementRange1876To1900 k hl h
  · exact statementRange1900To1924 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1924To1948 (k : ℕ) (hl : 1924 ≤ k) (hr : k < 1948) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1948To1972 (k : ℕ) (hl : 1948 ≤ k) (hr : k < 1972) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange1924To1972 (k : ℕ) (hl : 1924 ≤ k) (hr : k < 1972) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1948
  · exact statementRange1924To1948 k hl h
  · exact statementRange1948To1972 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1876To1972 (k : ℕ) (hl : 1876 ≤ k) (hr : k < 1972) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1924
  · exact statementRange1876To1924 k hl h
  · exact statementRange1924To1972 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1804To1972 (k : ℕ) (hl : 1804 ≤ k) (hr : k < 1972) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1876
  · exact statementRange1804To1876 k hl h
  · exact statementRange1876To1972 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1972To1996 (k : ℕ) (hl : 1972 ≤ k) (hr : k < 1996) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1996To2020 (k : ℕ) (hl : 1996 ≤ k) (hr : k < 2020) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1972To2020 (k : ℕ) (hl : 1972 ≤ k) (hr : k < 2020) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1996
  · exact statementRange1972To1996 k hl h
  · exact statementRange1996To2020 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2020To2044 (k : ℕ) (hl : 2020 ≤ k) (hr : k < 2044) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2044To2068 (k : ℕ) (hl : 2044 ≤ k) (hr : k < 2068) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨21, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2020To2068 (k : ℕ) (hl : 2020 ≤ k) (hr : k < 2068) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2044
  · exact statementRange2020To2044 k hl h
  · exact statementRange2044To2068 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1972To2068 (k : ℕ) (hl : 1972 ≤ k) (hr : k < 2068) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2020
  · exact statementRange1972To2020 k hl h
  · exact statementRange2020To2068 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2068To2092 (k : ℕ) (hl : 2068 ≤ k) (hr : k < 2092) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2092To2116 (k : ℕ) (hl : 2092 ≤ k) (hr : k < 2116) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨24, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange2068To2116 (k : ℕ) (hl : 2068 ≤ k) (hr : k < 2116) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2092
  · exact statementRange2068To2092 k hl h
  · exact statementRange2092To2116 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2116To2140 (k : ℕ) (hl : 2116 ≤ k) (hr : k < 2140) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2140To2164 (k : ℕ) (hl : 2140 ≤ k) (hr : k < 2164) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange2116To2164 (k : ℕ) (hl : 2116 ≤ k) (hr : k < 2164) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2140
  · exact statementRange2116To2140 k hl h
  · exact statementRange2140To2164 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2068To2164 (k : ℕ) (hl : 2068 ≤ k) (hr : k < 2164) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2116
  · exact statementRange2068To2116 k hl h
  · exact statementRange2116To2164 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1972To2164 (k : ℕ) (hl : 1972 ≤ k) (hr : k < 2164) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2068
  · exact statementRange1972To2068 k hl h
  · exact statementRange2068To2164 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1804To2164 (k : ℕ) (hl : 1804 ≤ k) (hr : k < 2164) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1972
  · exact statementRange1804To1972 k hl h
  · exact statementRange1972To2164 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1444To2164 (k : ℕ) (hl : 1444 ≤ k) (hr : k < 2164) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1804
  · exact statementRange1444To1804 k hl h
  · exact statementRange1804To2164 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2164To2188 (k : ℕ) (hl : 2164 ≤ k) (hr : k < 2188) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2188To2212 (k : ℕ) (hl : 2188 ≤ k) (hr : k < 2212) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨20, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨27, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange2212To2236 (k : ℕ) (hl : 2212 ≤ k) (hr : k < 2236) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2188To2236 (k : ℕ) (hl : 2188 ≤ k) (hr : k < 2236) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2212
  · exact statementRange2188To2212 k hl h
  · exact statementRange2212To2236 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2164To2236 (k : ℕ) (hl : 2164 ≤ k) (hr : k < 2236) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2188
  · exact statementRange2164To2188 k hl h
  · exact statementRange2188To2236 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2236To2260 (k : ℕ) (hl : 2236 ≤ k) (hr : k < 2260) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange2260To2284 (k : ℕ) (hl : 2260 ≤ k) (hr : k < 2284) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange2236To2284 (k : ℕ) (hl : 2236 ≤ k) (hr : k < 2284) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2260
  · exact statementRange2236To2260 k hl h
  · exact statementRange2260To2284 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2284To2308 (k : ℕ) (hl : 2284 ≤ k) (hr : k < 2308) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2308To2332 (k : ℕ) (hl : 2308 ≤ k) (hr : k < 2332) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨36, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange2284To2332 (k : ℕ) (hl : 2284 ≤ k) (hr : k < 2332) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2308
  · exact statementRange2284To2308 k hl h
  · exact statementRange2308To2332 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2236To2332 (k : ℕ) (hl : 2236 ≤ k) (hr : k < 2332) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2284
  · exact statementRange2236To2284 k hl h
  · exact statementRange2284To2332 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2164To2332 (k : ℕ) (hl : 2164 ≤ k) (hr : k < 2332) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2236
  · exact statementRange2164To2236 k hl h
  · exact statementRange2236To2332 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2332To2356 (k : ℕ) (hl : 2332 ≤ k) (hr : k < 2356) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2356To2380 (k : ℕ) (hl : 2356 ≤ k) (hr : k < 2380) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨16, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨27, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange2332To2380 (k : ℕ) (hl : 2332 ≤ k) (hr : k < 2380) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2356
  · exact statementRange2332To2356 k hl h
  · exact statementRange2356To2380 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2380To2404 (k : ℕ) (hl : 2380 ≤ k) (hr : k < 2404) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2404To2428 (k : ℕ) (hl : 2404 ≤ k) (hr : k < 2428) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨21, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2380To2428 (k : ℕ) (hl : 2380 ≤ k) (hr : k < 2428) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2404
  · exact statementRange2380To2404 k hl h
  · exact statementRange2404To2428 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2332To2428 (k : ℕ) (hl : 2332 ≤ k) (hr : k < 2428) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2380
  · exact statementRange2332To2380 k hl h
  · exact statementRange2380To2428 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2428To2452 (k : ℕ) (hl : 2428 ≤ k) (hr : k < 2452) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange2452To2476 (k : ℕ) (hl : 2452 ≤ k) (hr : k < 2476) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange2428To2476 (k : ℕ) (hl : 2428 ≤ k) (hr : k < 2476) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2452
  · exact statementRange2428To2452 k hl h
  · exact statementRange2452To2476 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2476To2500 (k : ℕ) (hl : 2476 ≤ k) (hr : k < 2500) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange2500To2524 (k : ℕ) (hl : 2500 ≤ k) (hr : k < 2524) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2476To2524 (k : ℕ) (hl : 2476 ≤ k) (hr : k < 2524) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2500
  · exact statementRange2476To2500 k hl h
  · exact statementRange2500To2524 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2428To2524 (k : ℕ) (hl : 2428 ≤ k) (hr : k < 2524) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2476
  · exact statementRange2428To2476 k hl h
  · exact statementRange2476To2524 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2332To2524 (k : ℕ) (hl : 2332 ≤ k) (hr : k < 2524) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2428
  · exact statementRange2332To2428 k hl h
  · exact statementRange2428To2524 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2164To2524 (k : ℕ) (hl : 2164 ≤ k) (hr : k < 2524) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2332
  · exact statementRange2164To2332 k hl h
  · exact statementRange2332To2524 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2524To2548 (k : ℕ) (hl : 2524 ≤ k) (hr : k < 2548) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨24, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2548To2572 (k : ℕ) (hl : 2548 ≤ k) (hr : k < 2572) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2524To2572 (k : ℕ) (hl : 2524 ≤ k) (hr : k < 2572) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2548
  · exact statementRange2524To2548 k hl h
  · exact statementRange2548To2572 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2572To2596 (k : ℕ) (hl : 2572 ≤ k) (hr : k < 2596) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2596To2620 (k : ℕ) (hl : 2596 ≤ k) (hr : k < 2620) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2572To2620 (k : ℕ) (hl : 2572 ≤ k) (hr : k < 2620) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2596
  · exact statementRange2572To2596 k hl h
  · exact statementRange2596To2620 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2524To2620 (k : ℕ) (hl : 2524 ≤ k) (hr : k < 2620) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2572
  · exact statementRange2524To2572 k hl h
  · exact statementRange2572To2620 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2620To2644 (k : ℕ) (hl : 2620 ≤ k) (hr : k < 2644) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2644To2668 (k : ℕ) (hl : 2644 ≤ k) (hr : k < 2668) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2620To2668 (k : ℕ) (hl : 2620 ≤ k) (hr : k < 2668) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2644
  · exact statementRange2620To2644 k hl h
  · exact statementRange2644To2668 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2668To2692 (k : ℕ) (hl : 2668 ≤ k) (hr : k < 2692) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨21, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2692To2716 (k : ℕ) (hl : 2692 ≤ k) (hr : k < 2716) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨14, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨21, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange2668To2716 (k : ℕ) (hl : 2668 ≤ k) (hr : k < 2716) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2692
  · exact statementRange2668To2692 k hl h
  · exact statementRange2692To2716 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2620To2716 (k : ℕ) (hl : 2620 ≤ k) (hr : k < 2716) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2668
  · exact statementRange2620To2668 k hl h
  · exact statementRange2668To2716 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2524To2716 (k : ℕ) (hl : 2524 ≤ k) (hr : k < 2716) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2620
  · exact statementRange2524To2620 k hl h
  · exact statementRange2620To2716 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2716To2740 (k : ℕ) (hl : 2716 ≤ k) (hr : k < 2740) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange2740To2764 (k : ℕ) (hl : 2740 ≤ k) (hr : k < 2764) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange2716To2764 (k : ℕ) (hl : 2716 ≤ k) (hr : k < 2764) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2740
  · exact statementRange2716To2740 k hl h
  · exact statementRange2740To2764 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2764To2788 (k : ℕ) (hl : 2764 ≤ k) (hr : k < 2788) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2788To2812 (k : ℕ) (hl : 2788 ≤ k) (hr : k < 2812) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim

set_option maxHeartbeats 400000 in
private theorem statementRange2764To2812 (k : ℕ) (hl : 2764 ≤ k) (hr : k < 2812) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2788
  · exact statementRange2764To2788 k hl h
  · exact statementRange2788To2812 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2716To2812 (k : ℕ) (hl : 2716 ≤ k) (hr : k < 2812) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2764
  · exact statementRange2716To2764 k hl h
  · exact statementRange2764To2812 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2812To2836 (k : ℕ) (hl : 2812 ≤ k) (hr : k < 2836) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨33, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2836To2860 (k : ℕ) (hl : 2836 ≤ k) (hr : k < 2860) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2812To2860 (k : ℕ) (hl : 2812 ≤ k) (hr : k < 2860) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2836
  · exact statementRange2812To2836 k hl h
  · exact statementRange2836To2860 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2860To2884 (k : ℕ) (hl : 2860 ≤ k) (hr : k < 2884) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact (hn (by norm_num)).elim
  · exact ⟨1, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2884To2888 (k : ℕ) (hl : 2884 ≤ k) (hr : k < 2888) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  intro hn
  interval_cases k
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num [Finset.mem_range], by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2860To2888 (k : ℕ) (hl : 2860 ≤ k) (hr : k < 2888) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2884
  · exact statementRange2860To2884 k hl h
  · exact statementRange2884To2888 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2812To2888 (k : ℕ) (hl : 2812 ≤ k) (hr : k < 2888) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2860
  · exact statementRange2812To2860 k hl h
  · exact statementRange2860To2888 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2716To2888 (k : ℕ) (hl : 2716 ≤ k) (hr : k < 2888) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2812
  · exact statementRange2716To2812 k hl h
  · exact statementRange2812To2888 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2524To2888 (k : ℕ) (hl : 2524 ≤ k) (hr : k < 2888) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2716
  · exact statementRange2524To2716 k hl h
  · exact statementRange2716To2888 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2164To2888 (k : ℕ) (hl : 2164 ≤ k) (hr : k < 2888) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2524
  · exact statementRange2164To2524 k hl h
  · exact statementRange2524To2888 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1444To2888 (k : ℕ) (hl : 1444 ≤ k) (hr : k < 2888) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 2164
  · exact statementRange1444To2164 k hl h
  · exact statementRange2164To2888 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange4To2888 (k : ℕ) (hl : 4 ≤ k) (hr : k < 2888) :
    ¬ (2*k+1).Prime → ∃ b ∈ Finset.range (2*k+1), 2*b^2 < 2*k+1 ∧ (2*k+1-2*b^2).Prime := by
  by_cases h : k < 1444
  · exact statementRange4To1444 k hl h
  · exact statementRange1444To2888 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem sternNonrepresentation5777 {p b : ℕ} (hp : p.Prime) : p + 2*b^2 ≠ 5777 := by
  intro he
  have hb : b < 54 := by
    by_contra! h
    have hbig : (54:ℕ)^2 ≤ b^2 := Nat.pow_le_pow_left h 2
    norm_num at hbig
    omega
  interval_cases b
  · have e : p = 5777 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5775 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5769 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5759 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5745 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5727 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5705 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5679 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5649 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5615 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5577 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5535 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5489 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5439 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5385 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5327 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5265 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5199 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5129 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5055 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4977 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4895 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4809 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4719 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4625 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4527 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4425 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4319 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4209 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4095 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 3977 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 3855 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 3729 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 3599 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 3465 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 3327 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 3185 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 3039 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 2889 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 2735 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 2577 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 2415 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 2249 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 2079 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 1905 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 1727 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 1545 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 1359 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 1169 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 975 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 777 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 575 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 369 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 159 := by norm_num at he; omega
    subst p
    norm_num at hp

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/b34-stern-first-exception-5777/ (exclude .lake/) -/


namespace SharpBounds

/-- Stern (1856) First Odd Composite Counterexample to Goldbach's Other Conjecture (n ≠ p + 2b²) (`min {n >= 9 odd composite : forall b, not Prime (n - 2*b^2)} = C = 5777`). -/
def target_pred (C : ℝ) : Prop :=
  (∀ n : ℕ, 9 ≤ n → n % 2 = 1 → ¬ n.Prime → (n : ℝ) < C → ∃ b ∈ Finset.range n, 2 * b ^ 2 < n ∧ Nat.Prime (n - 2 * b ^ 2)) ∧ ∃ n : ℕ, 9 ≤ n ∧ n % 2 = 1 ∧ ¬ n.Prime ∧ (n : ℝ) ≤ C ∧ ∀ b ∈ Finset.range n, 2 * b ^ 2 < n → ¬ Nat.Prime (n - 2 * b ^ 2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (5777) := by
  unfold target_pred
  constructor
  · intro m hlo hodd hn hhi
    have hmax : m < 5777 := by exact_mod_cast hhi
    let k := m/2
    have he : m = 2*k+1 := by dsimp only [k]; omega
    have hl : 4 ≤ k := by omega
    have hr : k < 2888 := by omega
    rw [he] at hn ⊢
    exact statementRange4To2888 k hl hr hn
  · refine ⟨5777, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro b _ hb hp
    exact sternNonrepresentation5777 (p:=5777-2*b^2) (b:=b) hp (by omega)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
