/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/di/b37-dirichlet-mod8-residue-spread-500-upper/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Dirichlet mod-8 Residue-Class Prime Spread max_{a,b∈{1,3,5,7}} |π(500; 8, a) − π(500; 8, b)| ≤ C (`max_{a, b in {1, 3, 5, 7}} |pi(500; 8, a) - pi(500; 8, b)| <= C  (25 - 20 = 5)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b : ℕ, a ∈ ({1, 3, 5, 7} : Finset ℕ) ∧ b ∈ ({1, 3, 5, 7} : Finset ℕ) → |((((Finset.Icc 3 500).filter (fun p => Nat.Prime p ∧ p % 8 = a)).card : ℝ) - (((Finset.Icc 3 500).filter (fun p => Nat.Prime p ∧ p % 8 = b)).card : ℝ))| ≤ C


set_option maxRecDepth 8192
set_option maxHeartbeats 300000

private def noDivisor (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d =>
    if n < d * d then true else (n % d != 0) && noDivisor n k (d + 1)

private theorem noDivisor_spec (n k d : ℕ) :
    noDivisor n k d = true ↔ ∀ e, d ≤ e → e < d + k → e ≤ n.sqrt → ¬ e ∣ n := by
  induction k generalizing d with
  | zero => simp only [noDivisor, true_iff]; omega
  | succ k ih =>
    rw [noDivisor]
    split
    · rename_i hs
      simp only [true_iff]
      intro e hde _ hes
      have := Nat.le_sqrt.mp hes
      have := Nat.mul_le_mul hde hde
      omega
    · rename_i hs
      have hds : d ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
      simp only [Bool.and_eq_true, bne_iff_ne, ih, Nat.dvd_iff_mod_eq_zero]
      constructor
      · rintro ⟨last, rest⟩ e hde hek hes
        by_cases h : e = d
        · simpa only [h] using last
        · exact rest e (by omega) (by omega) hes
      · intro h
        exact ⟨h d (by omega) (by omega) hds,
          fun e hde hek hes => h e (by omega) (by omega) hes⟩

private def primeTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivisor n n 2

private theorem primeTest_spec (n : ℕ) : primeTest n = true ↔ n.Prime := by
  rw [primeTest, Bool.and_eq_true, decide_eq_true_eq, noDivisor_spec, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h, fun d hd hd' => h' d hd (by have := Nat.sqrt_le_self n; omega) hd'⟩
  · rintro ⟨h, h'⟩
    exact ⟨h, fun d hd _ hd' => h' d hd hd'⟩

private def hit (lo m r p : ℕ) : ℕ :=
  if decide (lo ≤ p) && primeTest p && decide (p % m = r) then 1 else 0

private def count (lo m r x : ℕ) : ℕ :=
  ((Finset.Icc lo x).filter (fun p => Nat.Prime p ∧ p % m = r)).card

private theorem count_zero (lo m r : ℕ) : count lo m r 0 = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have ⟨hi, hprime, _⟩ := Finset.mem_filter.mp hp
  have := (Finset.mem_Icc.mp hi).2
  have := hprime.two_le
  omega

private theorem count_succ (lo m r n : ℕ) :
    count lo m r (n + 1) = count lo m r n + hit lo m r (n + 1) := by
  by_cases hlo : lo ≤ n + 1
  · have hmem : n + 1 ∉ Finset.Icc lo n := fun h => by
      have := (Finset.mem_Icc.mp h).2
      omega
    have hins : insert (n + 1) (Finset.Icc lo n) = Finset.Icc lo (n + 1) :=
      by
        ext p
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
    unfold count hit
    rw [← hins, Finset.filter_insert]
    simp only [Bool.and_eq_true, decide_eq_true_eq, primeTest_spec, hlo, true_and]
    split
    · rw [Finset.card_insert_of_notMem (fun h => hmem (Finset.mem_filter.mp h).1)]
    · rw [Nat.add_zero]
  · have h₁ : Finset.Icc lo (n + 1) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    have h₂ : Finset.Icc lo n = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simp [count, hit, h₁, h₂, hlo]

private def tally (lo m r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => tally lo m r n + hit lo m r (n + 1)

private theorem tally_eq_count (lo m r n : ℕ) : tally lo m r n = count lo m r n := by
  induction n with
  | zero => exact (count_zero lo m r).symm
  | succ n ih => rw [tally, ih, count_succ]

theorem target_bound : target_pred 5 := by
  intro a b h
  obtain ⟨ha, hb⟩ := h
  change |(count 3 8 a 500 : ℝ) - (count 3 8 b 500 : ℝ)| ≤ 5
  have h₁ : count 3 8 1 500 = 20 := (tally_eq_count 3 8 1 500).symm.trans (by rfl)
  have h₃ : count 3 8 3 500 = 25 := (tally_eq_count 3 8 3 500).symm.trans (by rfl)
  have h₅ : count 3 8 5 500 = 24 := (tally_eq_count 3 8 5 500).symm.trans (by rfl)
  have h₇ : count 3 8 7 500 = 25 := (tally_eq_count 3 8 7 500).symm.trans (by rfl)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    norm_num [h₁, h₃, h₅, h₇]

#print axioms target_bound
end SharpBounds
