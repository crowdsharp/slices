import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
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
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range1 : ∀ i : Fin 12, (1+(i:ℕ))%2=1 → divisorSum ((1+(i:ℕ))^2) ((1+(i:ℕ))^2) 0 + 2 ≤ 2*(1+(i:ℕ))^2+1 ∨ 2*(1+(i:ℕ))^2+1+2 ≤ divisorSum ((1+(i:ℕ))^2) ((1+(i:ℕ))^2) 0 := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range13 : ∀ i : Fin 12, (13+(i:ℕ))%2=1 → divisorSum ((13+(i:ℕ))^2) ((13+(i:ℕ))^2) 0 + 2 ≤ 2*(13+(i:ℕ))^2+1 ∨ 2*(13+(i:ℕ))^2+1+2 ≤ divisorSum ((13+(i:ℕ))^2) ((13+(i:ℕ))^2) 0 := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range25 : ∀ i : Fin 12, (25+(i:ℕ))%2=1 → divisorSum ((25+(i:ℕ))^2) ((25+(i:ℕ))^2) 0 + 2 ≤ 2*(25+(i:ℕ))^2+1 ∨ 2*(25+(i:ℕ))^2+1+2 ≤ divisorSum ((25+(i:ℕ))^2) ((25+(i:ℕ))^2) 0 := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range37 : ∀ i : Fin 12, (37+(i:ℕ))%2=1 → divisorSum ((37+(i:ℕ))^2) ((37+(i:ℕ))^2) 0 + 2 ≤ 2*(37+(i:ℕ))^2+1 ∨ 2*(37+(i:ℕ))^2+1+2 ≤ divisorSum ((37+(i:ℕ))^2) ((37+(i:ℕ))^2) 0 := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range49 : ∀ i : Fin 12, (49+(i:ℕ))%2=1 → divisorSum ((49+(i:ℕ))^2) ((49+(i:ℕ))^2) 0 + 2 ≤ 2*(49+(i:ℕ))^2+1 ∨ 2*(49+(i:ℕ))^2+1+2 ≤ divisorSum ((49+(i:ℕ))^2) ((49+(i:ℕ))^2) 0 := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range61 : ∀ i : Fin 12, (61+(i:ℕ))%2=1 → divisorSum ((61+(i:ℕ))^2) ((61+(i:ℕ))^2) 0 + 2 ≤ 2*(61+(i:ℕ))^2+1 ∨ 2*(61+(i:ℕ))^2+1+2 ≤ divisorSum ((61+(i:ℕ))^2) ((61+(i:ℕ))^2) 0 := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range73 : ∀ i : Fin 12, (73+(i:ℕ))%2=1 → divisorSum ((73+(i:ℕ))^2) ((73+(i:ℕ))^2) 0 + 2 ≤ 2*(73+(i:ℕ))^2+1 ∨ 2*(73+(i:ℕ))^2+1+2 ≤ divisorSum ((73+(i:ℕ))^2) ((73+(i:ℕ))^2) 0 := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range85 : ∀ i : Fin 12, (85+(i:ℕ))%2=1 → divisorSum ((85+(i:ℕ))^2) ((85+(i:ℕ))^2) 0 + 2 ≤ 2*(85+(i:ℕ))^2+1 ∨ 2*(85+(i:ℕ))^2+1+2 ≤ divisorSum ((85+(i:ℕ))^2) ((85+(i:ℕ))^2) 0 := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range97 : ∀ i : Fin 3, (97+(i:ℕ))%2=1 → divisorSum ((97+(i:ℕ))^2) ((97+(i:ℕ))^2) 0 + 2 ≤ 2*(97+(i:ℕ))^2+1 ∨ 2*(97+(i:ℕ))^2+1+2 ≤ divisorSum ((97+(i:ℕ))^2) ((97+(i:ℕ))^2) 0 := by
  decide +kernel

set_option maxHeartbeats 1200000 in
private theorem checked (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 99) : n%2=1 → divisorSum (n^2) (n^2) 0 + 2 ≤ 2*n^2+1 ∨ 2*n^2+1+2 ≤ divisorSum (n^2) (n^2) 0 := by
  by_cases h : n ≤ 12
  · skip
    have hh := range1 ⟨n-1, by omega⟩
    change (1+(n-1))%2=1 → divisorSum ((1+(n-1))^2) ((1+(n-1))^2) 0 + 2 ≤ 2*(1+(n-1))^2+1 ∨ 2*(1+(n-1))^2+1+2 ≤ divisorSum ((1+(n-1))^2) ((1+(n-1))^2) 0 at hh
    simpa only [show 1+(n-1) = n by omega] using hh
  by_cases h : n ≤ 24
  · skip
    have hh := range13 ⟨n-13, by omega⟩
    change (13+(n-13))%2=1 → divisorSum ((13+(n-13))^2) ((13+(n-13))^2) 0 + 2 ≤ 2*(13+(n-13))^2+1 ∨ 2*(13+(n-13))^2+1+2 ≤ divisorSum ((13+(n-13))^2) ((13+(n-13))^2) 0 at hh
    simpa only [show 13+(n-13) = n by omega] using hh
  by_cases h : n ≤ 36
  · skip
    have hh := range25 ⟨n-25, by omega⟩
    change (25+(n-25))%2=1 → divisorSum ((25+(n-25))^2) ((25+(n-25))^2) 0 + 2 ≤ 2*(25+(n-25))^2+1 ∨ 2*(25+(n-25))^2+1+2 ≤ divisorSum ((25+(n-25))^2) ((25+(n-25))^2) 0 at hh
    simpa only [show 25+(n-25) = n by omega] using hh
  by_cases h : n ≤ 48
  · skip
    have hh := range37 ⟨n-37, by omega⟩
    change (37+(n-37))%2=1 → divisorSum ((37+(n-37))^2) ((37+(n-37))^2) 0 + 2 ≤ 2*(37+(n-37))^2+1 ∨ 2*(37+(n-37))^2+1+2 ≤ divisorSum ((37+(n-37))^2) ((37+(n-37))^2) 0 at hh
    simpa only [show 37+(n-37) = n by omega] using hh
  by_cases h : n ≤ 60
  · skip
    have hh := range49 ⟨n-49, by omega⟩
    change (49+(n-49))%2=1 → divisorSum ((49+(n-49))^2) ((49+(n-49))^2) 0 + 2 ≤ 2*(49+(n-49))^2+1 ∨ 2*(49+(n-49))^2+1+2 ≤ divisorSum ((49+(n-49))^2) ((49+(n-49))^2) 0 at hh
    simpa only [show 49+(n-49) = n by omega] using hh
  by_cases h : n ≤ 72
  · skip
    have hh := range61 ⟨n-61, by omega⟩
    change (61+(n-61))%2=1 → divisorSum ((61+(n-61))^2) ((61+(n-61))^2) 0 + 2 ≤ 2*(61+(n-61))^2+1 ∨ 2*(61+(n-61))^2+1+2 ≤ divisorSum ((61+(n-61))^2) ((61+(n-61))^2) 0 at hh
    simpa only [show 61+(n-61) = n by omega] using hh
  by_cases h : n ≤ 84
  · skip
    have hh := range73 ⟨n-73, by omega⟩
    change (73+(n-73))%2=1 → divisorSum ((73+(n-73))^2) ((73+(n-73))^2) 0 + 2 ≤ 2*(73+(n-73))^2+1 ∨ 2*(73+(n-73))^2+1+2 ≤ divisorSum ((73+(n-73))^2) ((73+(n-73))^2) 0 at hh
    simpa only [show 73+(n-73) = n by omega] using hh
  by_cases h : n ≤ 96
  · skip
    have hh := range85 ⟨n-85, by omega⟩
    change (85+(n-85))%2=1 → divisorSum ((85+(n-85))^2) ((85+(n-85))^2) 0 + 2 ≤ 2*(85+(n-85))^2+1 ∨ 2*(85+(n-85))^2+1+2 ≤ divisorSum ((85+(n-85))^2) ((85+(n-85))^2) 0 at hh
    simpa only [show 85+(n-85) = n by omega] using hh
  have hh := range97 ⟨n-97, by omega⟩
  change (97+(n-97))%2=1 → divisorSum ((97+(n-97))^2) ((97+(n-97))^2) 0 + 2 ≤ 2*(97+(n-97))^2+1 ∨ 2*(97+(n-97))^2+1+2 ≤ divisorSum ((97+(n-97))^2) ((97+(n-97))^2) 0 at hh
  simpa only [show 97+(n-97) = n by omega] using hh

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
