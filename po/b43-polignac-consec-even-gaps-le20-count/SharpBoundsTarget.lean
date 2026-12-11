/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under po/b43-polignac-consec-even-gaps-le20-count/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/- @donor: consecutive-prime-gap-count-from-witnesses | Transfers a finite set of witnessed gap sizes to a lower bound on the number of consecutive-prime gaps -/
section CrowdSharpDonor
namespace CrowdSharpConsecutiveGaps
open Finset

def realized (X k : ℕ) : Prop :=
  ∃ p ∈ Icc 3 X, ∃ q ∈ Icc 3 X, p < q ∧ Nat.Prime p ∧ Nat.Prime q ∧
    (∀ m ∈ Icc (p + 1) (q - 1), ¬ Nat.Prime m) ∧ q - p = 2 * k

theorem witness {X k p q : ℕ} (hp : 3 ≤ p) (hpq : p < q) (hq : q ≤ X)
    (hp' : p.Prime) (hq' : q.Prime) (hgap : q-p = 2*k)
    (hn : ∀ n, p < n → n < q → ¬ n.Prime) : realized X k := by
  refine ⟨p, mem_Icc.mpr ⟨hp, by omega⟩, q, mem_Icc.mpr ⟨by omega, hq⟩,
    hpq, hp', hq', ?_, hgap⟩
  intro n hm
  have h := mem_Icc.mp hm
  exact hn n (by omega) (by omega)

theorem count_ge {X K : ℕ} {S : Finset ℕ} [DecidablePred (realized X)]
    (hS : S ⊆ Icc 1 K) (hw : ∀ k ∈ S, realized X k) :
    S.card ≤ ((Icc 1 K).filter (realized X)).card := by
  apply card_le_card
  intro k hk
  exact mem_filter.mpr ⟨hS hk, hw k hk⟩

example : realized 5 1 :=
  witness (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by intro n hl hu; interval_cases n; norm_num)

end CrowdSharpConsecutiveGaps
end CrowdSharpDonor
/- @end_donor -/

open Classical

namespace SharpBounds

/-- Count of Distinct Even Gaps 2k ≤ 20 Realized Between Consecutive Primes p_{n+1} ≤ 500 (≥ C) (`|{2*k in {2,4,..,20} : exists p < q <= 500 consec primes, q - p = 2*k}| >= C  (5 -> sharp 7)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 10).filter (fun k => ∃ p ∈ Finset.Icc 3 500, ∃ q ∈ Finset.Icc 3 500, p < q ∧ Nat.Prime p ∧ Nat.Prime q ∧ (∀ m ∈ Finset.Icc (p + 1) (q - 1), ¬ Nat.Prime m) ∧ q - p = 2 * k)).card : ℕ) : ℝ)

set_option maxRecDepth 2048 in
theorem target_bound : target_pred 7 := by
  classical
  have hw : ∀ k ∈ Finset.Icc 1 7, CrowdSharpConsecutiveGaps.realized 500 k := by
      intro k hk
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hk
      clear hk
      interval_cases k
      · exact CrowdSharpConsecutiveGaps.witness (p := 3) (q := 5)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by intro n hlo hhi; interval_cases n <;> norm_num)
      · exact CrowdSharpConsecutiveGaps.witness (p := 7) (q := 11)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by intro n hlo hhi; interval_cases n <;> norm_num)
      · exact CrowdSharpConsecutiveGaps.witness (p := 23) (q := 29)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by intro n hlo hhi; interval_cases n <;> norm_num)
      · exact CrowdSharpConsecutiveGaps.witness (p := 89) (q := 97)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by intro n hlo hhi; interval_cases n <;> norm_num)
      · exact CrowdSharpConsecutiveGaps.witness (p := 139) (q := 149)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by intro n hlo hhi; interval_cases n <;> norm_num)
      · exact CrowdSharpConsecutiveGaps.witness (p := 199) (q := 211)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by intro n hlo hhi; interval_cases n <;> norm_num)
      · exact CrowdSharpConsecutiveGaps.witness (p := 113) (q := 127)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by intro n hlo hhi; interval_cases n <;> norm_num)
  have hS : (Finset.Icc 1 7 : Finset ℕ).card = 7 := by decide +kernel
  unfold target_pred
  have h7 : (7 : ℝ) = ((7 : ℕ) : ℝ) := by norm_num
  rw [h7, Nat.cast_le, ← hS]
  apply Finset.card_le_card
  intro k hk
  have hm := Finset.mem_Icc.mp hk
  simp only [Finset.mem_filter]
  exact ⟨Finset.mem_Icc.mpr ⟨hm.1, by omega⟩, hw k hk⟩

#print axioms target_bound

end SharpBounds
