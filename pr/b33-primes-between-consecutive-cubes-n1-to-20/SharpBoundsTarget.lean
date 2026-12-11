module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.IntervalCases

@[expose] public section
open Classical

namespace SharpBounds

/-- Minimum Number of Primes in [n³, (n + 1)³] Across All 1 ≤ n ≤ 20 (`min_{1 <= n <= 20} #{p in [n^3, (n+1)^3] : p prime} = C = 4`). -/
def target_pred (C : ℝ) : Prop :=
  (∀ n ∈ Finset.Icc 1 20, C ≤ (((Finset.Icc (n ^ 3) ((n + 1) ^ 3)).filter Nat.Prime).card : ℝ)) ∧ ∃ n ∈ Finset.Icc 1 20, (((Finset.Icc (n ^ 3) ((n + 1) ^ 3)).filter Nat.Prime).card : ℝ) ≤ C

/-- The rows extend the interval witnesses of CrowdSharp record #26099 (albenweeks). -/
private def witnesses : ℕ → Finset ℕ
  | 1 => {2, 3, 5, 7}
  | 2 => {11, 13, 17, 19}
  | 3 => {29, 31, 37, 41}
  | 4 => {67, 71, 73, 79}
  | 5 => {127, 131, 137, 139}
  | 6 => {223, 227, 229, 233}
  | 7 => {347, 349, 353, 359}
  | 8 => {521, 523, 541, 547}
  | 9 => {733, 739, 743, 751}
  | 10 => {1009, 1013, 1019, 1021}
  | 11 => {1361, 1367, 1373, 1381}
  | 12 => {1733, 1741, 1747, 1753}
  | 13 => {2203, 2207, 2213, 2221}
  | 14 => {2749, 2753, 2767, 2777}
  | 15 => {3389, 3391, 3407, 3413}
  | 16 => {4099, 4111, 4127, 4129}
  | 17 => {4919, 4931, 4933, 4937}
  | 18 => {5839, 5843, 5849, 5851}
  | 19 => {6863, 6869, 6871, 6883}
  | 20 => {8009, 8011, 8017, 8039}
  | _ => ∅

private theorem four_witnesses {n : ℕ} (hn : n ∈ Finset.Icc 1 20) :
    (witnesses n).card = 4 ∧
      ∀ p ∈ witnesses n, n ^ 3 ≤ p ∧ p ≤ (n + 1) ^ 3 ∧ p.Prime := by
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hn
  interval_cases n <;>
    exact ⟨by decide, by norm_num [witnesses, Finset.forall_mem_insert]⟩

theorem target_bound : target_pred (4 / 1) := by
  rw [div_one]
  constructor
  · intro n hn
    obtain ⟨size, valid⟩ := four_witnesses hn
    have sub : witnesses n ⊆ (Finset.Icc (n^3) ((n+1)^3)).filter Nat.Prime := by
      intro p hp
      obtain ⟨lo, hi, prime⟩ := valid p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo, hi⟩, prime⟩
    have bound := Finset.card_le_card sub
    rw [size] at bound
    exact_mod_cast bound
  · refine ⟨1, by decide, ?_⟩
    exact_mod_cast (show ((Finset.Icc (1^3) ((1+1)^3)).filter Nat.Prime).card ≤ 4 by decide)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
