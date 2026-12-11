import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

open Classical

namespace SharpBounds

/-- Minimum Quasiperfect Defect min_{1 ≤ m ≤ 99 Odd} |σ(m²) − (2m² + 1)| ≥ C (`min_{1 <= m <= 99 odd} |sigma(m^2) - (2 * m^2 + 1)| >= C  (1 -> sharp 2, parity + small-square exclusion)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ m ∈ (Finset.Icc 1 99).filter (fun m => m % 2 = 1), C ≤ |(((((Finset.Icc 1 (m ^ 2)).filter (fun d => d ∣ m ^ 2)).sum id : ℕ) : ℝ) - ((2 * m ^ 2 + 1 : ℕ) : ℝ))|

end SharpBounds

namespace SharpBounds

private def divisorSum (z : ℕ) : ℕ → ℕ → ℕ
  | 0, s => s
  | n+1, s => divisorSum z n (s + if n+1 ∣ z then n+1 else 0)

private theorem divisorSum_eq (z n s : ℕ) : divisorSum z n s =
    s + ∑ d ∈ Finset.Icc 1 n, if d ∣ z then d else 0 := by
  induction n generalizing s with
  | zero => simp [divisorSum]
  | succ n ih =>
    rw [divisorSum, ih, Finset.sum_Icc_succ_top (by omega)]
    ac_rfl

private theorem divisorSum_finset (z n : ℕ) : divisorSum z n 0 =
    ((Finset.Icc 1 n).filter (fun d => d ∣ z)).sum id := by
  rw [divisorSum_eq, zero_add, Finset.sum_filter]
  rfl
private abbrev awayFromEquality (n : ℕ) : Prop :=
  n % 2 = 1 →
    divisorSum (n ^ 2) (n ^ 2) 0 + 2 ≤ 2 * n ^ 2 + 1 ∨
      2 * n ^ 2 + 1 + 2 ≤ divisorSum (n ^ 2) (n ^ 2) 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range1 : ∀ i : Fin 12, awayFromEquality (1 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range13 : ∀ i : Fin 12, awayFromEquality (13 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range25 : ∀ i : Fin 12, awayFromEquality (25 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range37 : ∀ i : Fin 12, awayFromEquality (37 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range49 : ∀ i : Fin 12, awayFromEquality (49 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range61 : ∀ i : Fin 12, awayFromEquality (61 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range73 : ∀ i : Fin 12, awayFromEquality (73 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range85 : ∀ i : Fin 12, awayFromEquality (85 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range97 : ∀ i : Fin 3, awayFromEquality (97 + (i : ℕ)) := by
  decide +kernel

private theorem checkWithin {lo len n : ℕ}
    (check : ∀ i : Fin len, awayFromEquality (lo + (i : ℕ)))
    (hl : lo ≤ n) (hu : n < lo + len) : awayFromEquality n := by
  have h := check ⟨n - lo, by omega⟩
  change awayFromEquality (lo + (n - lo)) at h
  rwa [show lo + (n - lo) = n by omega] at h

set_option maxHeartbeats 1200000 in
private theorem checked (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 99) : awayFromEquality n := by
  by_cases h : n ≤ 12
  · exact checkWithin range1 (by omega) (by omega)
  by_cases h : n ≤ 24
  · exact checkWithin range13 (by omega) (by omega)
  by_cases h : n ≤ 36
  · exact checkWithin range25 (by omega) (by omega)
  by_cases h : n ≤ 48
  · exact checkWithin range37 (by omega) (by omega)
  by_cases h : n ≤ 60
  · exact checkWithin range49 (by omega) (by omega)
  by_cases h : n ≤ 72
  · exact checkWithin range61 (by omega) (by omega)
  by_cases h : n ≤ 84
  · exact checkWithin range73 (by omega) (by omega)
  by_cases h : n ≤ 96
  · exact checkWithin range85 (by omega) (by omega)
  exact checkWithin range97 (by omega) (by omega)

theorem target_bound : target_pred (2 : ℝ) := by
  intro m hm
  obtain ⟨hr,ho⟩ := Finset.mem_filter.mp hm
  obtain ⟨h1,h99⟩ := Finset.mem_Icc.mp hr
  rw [← divisorSum_finset]
  rcases checked m h1 h99 ho with h | h
  · have hr : ((divisorSum (m^2) (m^2) 0 : ℕ) : ℝ) + 2 ≤ ((2*m^2+1 : ℕ) : ℝ) := by
      exact_mod_cast h
    exact (show (2:ℝ) ≤ -((divisorSum (m^2) (m^2) 0 : ℝ)-((2*m^2+1 : ℕ) : ℝ)) by linarith).trans
      (neg_le_abs _)
  · have hr : ((2*m^2+1 : ℕ) : ℝ) + 2 ≤ (divisorSum (m^2) (m^2) 0 : ℝ) := by
      exact_mod_cast h
    exact (show (2:ℝ) ≤ (divisorSum (m^2) (m^2) 0 : ℝ)-((2*m^2+1 : ℕ) : ℝ) by linarith).trans
      (le_abs_self _)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
