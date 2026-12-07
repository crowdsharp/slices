import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Minimum Prime Count in Oppermann's Lower Half-Interval (n(n − 1), n²) for 2 ≤ n ≤ 50 (`min_{2 <= n <= 50} |{n*(n-1) < p < n^2 : Prime(p)}| >= C  (0 -> sharp 1)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n ∈ Finset.Icc 2 50, C ≤ ((((Finset.Icc (n * (n - 1) + 1) (n ^ 2 - 1)).filter Nat.Prime).card : ℕ) : ℝ)

end SharpBounds
namespace SharpBounds
private def witnesses : ℕ → Finset ℕ
  | 2 => {3}
  | 3 => {7}
  | 4 => {13}
  | 5 => {23}
  | 6 => {31}
  | 7 => {43}
  | 8 => {59}
  | 9 => {73}
  | 10 => {97}
  | 11 => {113}
  | 12 => {137}
  | 13 => {157}
  | 14 => {191}
  | 15 => {211}
  | 16 => {241}
  | 17 => {277}
  | 18 => {307}
  | 19 => {347}
  | 20 => {383}
  | 21 => {421}
  | 22 => {463}
  | 23 => {509}
  | 24 => {557}
  | 25 => {601}
  | 26 => {653}
  | 27 => {709}
  | 28 => {757}
  | 29 => {821}
  | 30 => {877}
  | 31 => {937}
  | 32 => {997}
  | 33 => {1061}
  | 34 => {1123}
  | 35 => {1193}
  | 36 => {1277}
  | 37 => {1361}
  | 38 => {1409}
  | 39 => {1483}
  | 40 => {1567}
  | 41 => {1657}
  | 42 => {1723}
  | 43 => {1811}
  | 44 => {1901}
  | 45 => {1987}
  | 46 => {2081}
  | 47 => {2179}
  | 48 => {2267}
  | 49 => {2357}
  | 50 => {2459}
  | _ => ∅

set_option maxRecDepth 65536 in
theorem lower_half_count : ∀ n ∈ Finset.Icc 2 50, 1 ≤ ((Finset.Icc (n * (n - 1) + 1) (n ^ 2 - 1)).filter Nat.Prime).card := by
  have cert : ∀ n ∈ Finset.Icc 2 50, (witnesses n).card = 1 ∧ ∀ p ∈ witnesses n,
      n*(n-1)+1 ≤ p ∧ p ≤ n^2-1 ∧ Nat.Prime p := by decide +kernel
  intro n hn
  apply le_trans (le_of_eq (cert n hn).1.symm)
  exact Finset.card_le_card (fun p hp => by
    obtain ⟨hl,hu,pp⟩ := (cert n hn).2 p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl,hu⟩,pp⟩)

theorem target_bound : target_pred 1 := by
  intro n hn
  exact_mod_cast lower_half_count n hn
end SharpBounds
#print axioms SharpBounds.target_bound
