/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/di/b40-dirichlet-mod8-max-class-imbalance-x200/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Maximum Modulo-8 Prime-Race Imbalance max_{1≤x≤200} max_{a,b∈{1,3,5,7}} |π(x;8,a) − π(x;8,b)| ≤ C (`max_{1 <= x <= 200} max_{a, b in {1,3,5,7}} |pi(x; 8, a) - pi(x; 8, b)| <= C  (8 -> sharp 5)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x ∈ Finset.Icc 1 200, ∀ a ∈ ({1, 3, 5, 7} : Finset ℕ), ∀ b ∈ ({1, 3, 5, 7} : Finset ℕ), |((((Finset.Icc 2 x).filter (fun p => Nat.Prime p ∧ p % 8 = a)).card : ℕ) : ℝ) - ((((Finset.Icc 2 x).filter (fun p => Nat.Prime p ∧ p % 8 = b)).card : ℕ) : ℝ)| ≤ C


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

private def audit (lo m a b cap : ℕ) : ℕ → ℕ × ℕ × Bool
  | 0 => (0, 0, true)
  | n + 1 =>
    let prev := audit lo m a b cap n
    let u := prev.1 + hit lo m a (n + 1)
    let v := prev.2.1 + hit lo m b (n + 1)
    (u, v, prev.2.2 && decide (u ≤ v + cap) && decide (v ≤ u + cap))

private theorem audit_spec (lo m a b cap n : ℕ) :
    (audit lo m a b cap n).1 = count lo m a n ∧
    (audit lo m a b cap n).2.1 = count lo m b n ∧
    ((audit lo m a b cap n).2.2 = true →
      ∀ x ≤ n, count lo m a x ≤ count lo m b x + cap ∧
               count lo m b x ≤ count lo m a x + cap) := by
  induction n with
  | zero =>
    simp only [audit, count_zero, true_and, true_implies]
    intro x hx
    have : x = 0 := by omega
    subst x
    simp only [count_zero, Nat.zero_add, Nat.zero_le, and_self]
  | succ n ih =>
    obtain ⟨ha, hb, ih⟩ := ih
    simp only [audit, ha, hb, ← count_succ, Bool.and_eq_true, decide_eq_true_eq, true_and]
    rintro ⟨⟨ok, hab⟩, hba⟩ x hx
    rcases Nat.eq_or_lt_of_le hx with rfl | hlt
    · exact ⟨hab, hba⟩
    · exact ih ok x (by omega)

private theorem abs_count_le {lo m a b cap n : ℕ}
    (ok : (audit lo m a b cap n).2.2 = true) {x : ℕ} (hx : x ≤ n) :
    |(count lo m a x : ℝ) - (count lo m b x : ℝ)| ≤ (cap : ℝ) := by
  obtain ⟨hab, hba⟩ := (audit_spec lo m a b cap n).2.2 ok x hx
  apply abs_le.mpr
  constructor
  · have h : (count lo m b x : ℝ) ≤ (count lo m a x : ℝ) + (cap : ℝ) := by
      exact_mod_cast hba
    linarith
  · have h : (count lo m a x : ℝ) ≤ (count lo m b x : ℝ) + (cap : ℝ) := by
      exact_mod_cast hab
    linarith


theorem target_bound : target_pred 5 := by
  intro x hx a ha b hb
  change |(count 2 8 a x : ℝ) - (count 2 8 b x : ℝ)| ≤ 5
  have hx' : x ≤ 200 := (Finset.mem_Icc.mp hx).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl
  all_goals first
    | (rw [sub_self, abs_zero]; norm_num)
    | exact abs_count_le (cap := 5) (by rfl) hx'

#print axioms target_bound
end SharpBounds
