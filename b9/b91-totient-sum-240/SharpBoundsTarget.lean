/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/to/b91-totient-sum-240/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Totient Summatory Function Φ(240) = ∑_{k≤240} φ(k) ≥ C (Exact 17544) (Exact Farey-sequence count Φ(240) = 17544). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 240, Nat.totient k : ℕ) : ℝ)

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

private def countCoprime (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countCoprime n k + (if n.gcd k = 1 then 1 else 0)

private theorem countCoprime_spec (n k : ℕ) :
    countCoprime n k = ((Finset.range k).filter (Nat.Coprime n)).card := by
  induction k with
  | zero => simp only [countCoprime, Finset.range_zero, Finset.filter_empty, Finset.card_empty]
  | succ k ih =>
    have hr : Finset.range (k + 1) = insert k (Finset.range k) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert]
      omega
    have hn : k ∉ (Finset.range k).filter (Nat.Coprime n) :=
      fun h => (Nat.lt_irrefl k) (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
    rw [countCoprime, ih, hr, Finset.filter_insert]
    by_cases h : n.Coprime k
    · have hg : n.gcd k = 1 := h
      rw [ite_eq_left hg, ite_eq_left h, Finset.card_insert_of_notMem hn]
    · have hg : n.gcd k ≠ 1 := h
      rw [ite_eq_right hg, ite_eq_right h, Nat.add_zero]

private def totientPrefix : ℕ → ℕ
  | 0 => 0
  | n + 1 => totientPrefix n + countCoprime (n + 1) (n + 1)

private theorem totientPrefix_spec (n : ℕ) :
    totientPrefix n = ∑ k ∈ Finset.Icc 1 n, k.totient := by
  induction n with
  | zero => rw [totientPrefix, Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1), Finset.sum_empty]
  | succ n ih =>
    have hs : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hn : n + 1 ∉ Finset.Icc 1 n := by
      intro h
      have := (Finset.mem_Icc.mp h).2
      omega
    rw [totientPrefix, ih, countCoprime_spec, ← Nat.totient_eq_card_coprime,
      hs, Finset.sum_insert hn, Nat.add_comm]

theorem target_bound : target_pred 17544 := by
  unfold target_pred
  have h := (totientPrefix_spec 240).symm.trans (show totientPrefix 240 = 17544 from rfl)
  exact_mod_cast h.ge

#print axioms target_bound

end SharpBounds
