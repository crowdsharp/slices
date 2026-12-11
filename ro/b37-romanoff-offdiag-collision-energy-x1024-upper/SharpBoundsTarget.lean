/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ro/b37-romanoff-offdiag-collision-energy-x1024-upper/ (exclude .lake/) -/

import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.List.Range
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Normalized Off-Diagonal Romanoff Collision Energy #{p + 2ʲ = q + 2ᵏ, j ≠ k, p,q ≤ 1024} / 1024 ≤ C (`|{(j, k, p) : 1<=j!=k<=10, p<=1024 prime, 2<=p+2^j-2^k<=1024 prime}| / 1024 <= C  (3722 / 1024 = 3.634766)`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 1 10 ×ˢ (Finset.Icc 1 10 ×ˢ (Finset.Icc 2 1024).filter Nat.Prime)).filter (fun t => t.1 ≠ t.2.1 ∧ 2 ^ t.2.1 ≤ t.2.2 + 2 ^ t.1 ∧ t.2.2 + 2 ^ t.1 - 2 ^ t.2.1 ≤ 1024 ∧ Nat.Prime (t.2.2 + 2 ^ t.1 - 2 ^ t.2.1))).card : ℕ) : ℝ) ≤ C * 1024

set_option maxRecDepth 8192

private def primeFast (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 31).all (fun d => decide (n ≤ d ∨ ¬ d ∣ n))

private theorem primeFast_correct {n : ℕ} (hn : n ≤ 1024) :
    primeFast n = true ↔ Nat.Prime n := by
  simp only [primeFast, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range'_1]
  constructor
  · rintro ⟨h₂, hcheck⟩
    by_contra hcomp
    have hmf₂ := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    have hmflt := (Nat.not_prime_iff_minFac_lt h₂).mp hcomp
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hcomp
    have hmf₃₃ : n.minFac < 33 := by
      by_contra hlarge
      have hmono : (33 : ℕ)^2 ≤ n.minFac^2 := Nat.pow_le_pow_left (by omega) 2
      omega
    exact (hcheck n.minFac ⟨hmf₂, hmf₃₃⟩).elim (by omega) (fun h => h (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro d hd
    by_cases h : n ≤ d
    · exact Or.inl h
    · exact Or.inr ((Nat.prime_def_lt'.mp hp).2 d hd.1 (by omega))

private def primeBits (n : ℕ) : Bool :=
  Nat.testBit 28182220701789888395583957103943461995072211371276093773394817721037389106417790289438866172148017890126699187951566217096374886743849126609848603256611393349762448412894354026274823266364850803975048664927981519480733916067958742502208862794925131816984549797804572040263242686667790100524637178534164048044 n

private theorem bit_table :
    (List.range' 0 1025).all (fun n => primeBits n == primeFast n) = true := rfl

private theorem primeBits_correct {n : ℕ} (hn : n ≤ 1024) :
    primeBits n = true ↔ Nat.Prime n := by
  have hm : n ∈ List.range' 0 1025 := List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩
  have he := List.all_eq_true.mp bit_table n hm
  have he' : primeBits n = primeFast n := beq_iff_eq.mp he
  rw [he']
  exact primeFast_correct hn

private def primeList : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021]

private def primes : Finset ℕ := ⟨primeList, by decide +kernel⟩

private theorem exact_primes :
    (Finset.Icc 2 1024).filter Nat.Prime = primes := by
  have h : (Finset.Icc 2 1024).filter Nat.Prime =
      (Finset.Icc 2 1024).filter (fun n => primeFast n = true) := by
    ext n
    simp only [Finset.mem_filter]
    exact and_congr_right (fun hn => (primeFast_correct (Finset.mem_Icc.mp hn).2).symm)
  exact h.trans (show (Finset.Icc 2 1024).filter (fun n => primeFast n = true) = primes from rfl)

private def hit (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 ≠ t.2.1 ∧ 2 ^ t.2.1 ≤ t.2.2 + 2 ^ t.1 ∧
    t.2.2 + 2 ^ t.1 - 2 ^ t.2.1 ≤ 1024 ∧ primeBits (t.2.2 + 2 ^ t.1 - 2 ^ t.2.1) = true

private instance : DecidablePred hit := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ = true))

private def count (a b : ℕ) : ℕ :=
  ((Finset.Icc a b ×ˢ (Finset.Icc 1 10 ×ˢ primes)).filter hit).card

private theorem split_count (a b c : ℕ) (hab : a ≤ b) (h : b < c) :
    count a c = count a b + count (b + 1) c := by
  have hu : Finset.Icc a b ∪ Finset.Icc (b + 1) c = Finset.Icc a c := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hd : Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) := by
    apply Finset.disjoint_left.mpr
    intro n h₁ h₂
    have h₁' := Finset.mem_Icc.mp h₁
    have h₂' := Finset.mem_Icc.mp h₂
    omega
  unfold count
  rw [← hu, Finset.union_product, Finset.filter_union]
  apply Finset.card_union_of_disjoint
  apply Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact Finset.disjoint_left.mp hd (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hy).1

private theorem row_1 : count 1 1 = 446 := rfl

private theorem row_2 : count 2 2 = 401 := rfl

private theorem row_3 : count 3 3 = 446 := rfl

private theorem row_4 : count 4 4 = 401 := rfl

private theorem row_5 : count 5 5 = 456 := rfl

private theorem row_6 : count 6 6 = 406 := rfl

private theorem row_7 : count 7 7 = 423 := rfl

private theorem row_8 : count 8 8 = 372 := rfl

private theorem row_9 : count 9 9 = 309 := rfl

private theorem row_10 : count 10 10 = 62 := rfl

private theorem exact_count : count 1 10 = 3722 := by
  rw [split_count 1 1 10 (by decide) (by decide), row_1]
  rw [split_count 2 2 10 (by decide) (by decide), row_2]
  rw [split_count 3 3 10 (by decide) (by decide), row_3]
  rw [split_count 4 4 10 (by decide) (by decide), row_4]
  rw [split_count 5 5 10 (by decide) (by decide), row_5]
  rw [split_count 6 6 10 (by decide) (by decide), row_6]
  rw [split_count 7 7 10 (by decide) (by decide), row_7]
  rw [split_count 8 8 10 (by decide) (by decide), row_8]
  rw [split_count 9 9 10 (by decide) (by decide), row_9]
  rw [row_10]

private def originalHit (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 ≠ t.2.1 ∧ 2 ^ t.2.1 ≤ t.2.2 + 2 ^ t.1 ∧
    t.2.2 + 2 ^ t.1 - 2 ^ t.2.1 ≤ 1024 ∧ Nat.Prime (t.2.2 + 2 ^ t.1 - 2 ^ t.2.1)

private instance : DecidablePred originalHit := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ Nat.Prime _))

private theorem hit_iff (t : ℕ × ℕ × ℕ) : originalHit t ↔ hit t := by
  unfold originalHit hit
  exact and_congr_right (fun _ => and_congr_right (fun _ =>
    and_congr_right (fun hq => (primeBits_correct hq).symm)))

private theorem exact_locked_count :
    ((Finset.Icc 1 10 ×ˢ (Finset.Icc 1 10 ×ˢ (Finset.Icc 2 1024).filter Nat.Prime)).filter
      originalHit).card = 3722 := by
  let score (ps : Finset ℕ) : ℕ :=
    ((Finset.Icc 1 10 ×ˢ (Finset.Icc 1 10 ×ˢ ps)).filter originalHit).card
  have h : (Finset.Icc 1 10 ×ˢ (Finset.Icc 1 10 ×ˢ primes)).filter originalHit =
      (Finset.Icc 1 10 ×ˢ (Finset.Icc 1 10 ×ˢ primes)).filter hit :=
    Finset.filter_congr (fun t _ => hit_iff t)
  exact (congrArg score exact_primes).trans ((congrArg Finset.card h).trans exact_count)

theorem target_bound : target_pred (1861 / 512) := by
  have hNum : (3722 : ℝ) ≤ (1861 / 512) * 1024 := by norm_num
  exact (le_of_eq (congrArg (fun n : ℕ => (n : ℝ)) exact_locked_count)).trans hNum

#print axioms target_bound

end SharpBounds
