/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sq/b91-squarefree-count-280/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Squarefree Integer Count Q(280) ≥ C (Exact 171) (Squarefree density checkpoint Q(280)/280 ≈ 0.6107 (vs 6/π² ≈ 0.6079)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.filter Squarefree (Finset.Icc 1 280)).card : ℝ)

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

private def noSquare (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if n < d * d then true else (n % (d * d) != 0) && noSquare n fuel (d + 1)

private theorem noSquare_spec {n : ℕ} (hn : 0 < n) (fuel d : ℕ) :
    noSquare n fuel d = true ↔ ∀ e, d ≤ e → e < d + fuel → ¬e * e ∣ n := by
  induction fuel generalizing d with
  | zero => simp only [noSquare, true_iff]; omega
  | succ k ih =>
    rw [noSquare]
    split
    · rename_i hs
      simp only [true_iff]
      intro e hde _ hdvd
      have := Nat.mul_le_mul hde hde
      have := Nat.le_of_dvd hn hdvd
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ih, Nat.dvd_iff_mod_eq_zero]
      constructor
      · rintro ⟨hd, rest⟩ e hde hek
        by_cases h : e = d
        · simpa only [h] using hd
        · exact rest e (by omega) (by omega)
      · intro h
        exact ⟨h d (by omega) (by omega), fun e hde hek => h e (by omega) (by omega)⟩

private def squarefreeTest (n : ℕ) : Bool :=
  decide (0 < n) && noSquare n n 2

private theorem squarefreeTest_spec (n : ℕ) : squarefreeTest n = true ↔ Squarefree n := by
  by_cases hn : 0 < n
  · rw [squarefreeTest, Bool.and_eq_true, decide_eq_true_eq, noSquare_spec hn]
    constructor
    · rintro ⟨_, h⟩
      apply Nat.squarefree_iff_prime_squarefree.mpr
      intro p hp hd
      have hp2 := hp.two_le
      have hmul := Nat.mul_le_mul_left p (show 1 ≤ p by omega)
      simp only [Nat.mul_one] at hmul
      have hle := Nat.le_of_dvd hn hd
      exact h p hp2 (by omega) hd
    · intro hm
      refine ⟨hn, ?_⟩
      intro d hd _ hdv
      have he := Nat.isUnit_iff.mp (hm d hdv)
      omega
  · have hzero : n = 0 := by omega
    subst n
    simp only [squarefreeTest, Nat.reduceLT, decide_false, Bool.false_and,
      Bool.false_eq_true, not_squarefree_zero]

private def squarefreeCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => squarefreeCount n + if squarefreeTest (n + 1) then 1 else 0

private theorem squarefreeCount_spec (n : ℕ) :
    squarefreeCount n = ((Finset.Icc 1 n).filter Squarefree).card := by
  induction n with
  | zero =>
    rw [squarefreeCount, Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1),
      Finset.filter_empty, Finset.card_empty]
  | succ n ih =>
    have hs : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hn : n + 1 ∉ (Finset.Icc 1 n).filter Squarefree := by
      intro h
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
      omega
    rw [squarefreeCount, ih, hs, Finset.filter_insert]
    by_cases h : Squarefree (n + 1)
    · have htest := (squarefreeTest_spec _).mpr h
      simp only [htest, ite_true, h, Finset.card_insert_of_notMem hn]
    · have htest := Bool.eq_false_of_not_eq_true (fun hp => h ((squarefreeTest_spec _).mp hp))
      simp only [htest, Bool.false_eq_true, ite_false, h, Nat.add_zero]
theorem target_bound : target_pred 171 := by
  unfold target_pred
  have h := (squarefreeCount_spec 280).symm.trans (show squarefreeCount 280 = 171 from rfl)
  exact_mod_cast h.ge

#print axioms target_bound

end SharpBounds
