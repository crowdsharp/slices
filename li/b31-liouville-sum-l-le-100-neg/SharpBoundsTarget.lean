/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under li/b31-liouville-sum-l-le-100-neg/ (exclude .lake/) -/

import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.Nodup
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Ineq

/-!
  CrowdSharp Wildcard Donor `finite-prime-counting-by-trial-division` (verified_donor, reused 12x)
  Summary: Certifies prime counts using a kernel-reducible list and bounded trial division.
  Origin : constant `b39-dusart-pn-second-term-coeff-n6-to-200` by @albenweeks
-/
/- @donor: finite-prime-counting-by-trial-division | Certifies prime counts using a kernel-reducible list and bounded trial division. -/
namespace FinitePrimeCount

def primeTest (r p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (min r p)).all (fun d => decide (d < 2 ∨ p % d ≠ 0))

theorem primeTest_iff {r p : ℕ} (hpr : p < r * r) : primeTest r p = true ↔ Nat.Prime p := by
  constructor
  · intro h
    obtain ⟨hp, hd⟩ := Bool.and_eq_true_iff.mp h
    have hmin : 2 ≤ p := of_decide_eq_true hp
    refine Nat.prime_def_le_sqrt.mpr ⟨hmin, ?_⟩
    intro d hd2 hdp hdiv
    have hrange : d < min r p := lt_min (lt_of_le_of_lt hdp (Nat.sqrt_lt.mpr hpr))
      (lt_of_le_of_lt hdp (Nat.sqrt_lt_self (by omega)))
    have htest := List.all_eq_true.mp hd d (List.mem_range.mpr hrange)
    rcases of_decide_eq_true htest with hsmall | hmod
    · exact (Nat.not_lt_of_ge hd2) hsmall
    · exact hmod (Nat.mod_eq_zero_of_dvd hdiv)
  · intro hprime
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true hprime.two_le, List.all_eq_true.mpr ?_⟩
    intro d hd
    have hdp := (lt_min_iff.mp (List.mem_range.mp hd)).2
    by_cases h₂ : d < 2
    · exact decide_eq_true (Or.inl h₂)
    · exact decide_eq_true (Or.inr (fun hmod =>
        (Nat.prime_def_lt'.mp hprime).2 d (Nat.le_of_not_gt h₂) hdp
          (Nat.dvd_of_mod_eq_zero hmod)))

def values (r n : ℕ) : List ℕ := (List.range (n + 1)).filter (primeTest r)

theorem values_eq_primesLE {r n : ℕ} (hn : n < r * r) :
    (values r n).toFinset = Nat.primesLE n := by
  ext p
  rw [values, List.mem_toFinset, List.mem_filter, List.mem_range, Nat.lt_succ_iff, Nat.mem_primesLE]
  constructor
  · rintro ⟨hp, hprime⟩
    exact ⟨hp, (primeTest_iff (hp.trans_lt hn)).mp hprime⟩
  · rintro ⟨hp, hprime⟩
    exact ⟨hp, (primeTest_iff (hp.trans_lt hn)).mpr hprime⟩

theorem count_correct {r n : ℕ} (hn : n < r * r) : Nat.primeCounting n = (values r n).length := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← values_eq_primesLE hn]
  exact List.toFinset_card_of_nodup (List.nodup_range.filter _)

example : Nat.primeCounting 30 = 10 := (count_correct (r := 6) (by decide)).trans rfl

theorem filteredCount_correct {lo hi : ℕ} {f : ℕ → Bool} {P : ℕ → Prop} [DecidablePred P]
    (h : ∀ p, lo ≤ p → p ≤ hi → (f p = true ↔ P p)) :
    ((Finset.Icc lo hi).filter P).card =
      ((List.range (hi + 1)).filter (fun p => decide (lo ≤ p) && f p)).length := by
  let s := (List.range (hi + 1)).filter (fun p => decide (lo ≤ p) && f p)
  have hs : ((Finset.Icc lo hi).filter P) = s.toFinset := by
    ext p
    simp only [s, Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, List.mem_filter,
      List.mem_range, Nat.lt_succ_iff, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hp⟩
      exact ⟨hhi, decide_eq_true hlo, (h p hlo hhi).mpr hp⟩
    · rintro ⟨hhi, hlo, hp⟩
      have ha := of_decide_eq_true hlo
      exact ⟨⟨ha, hhi⟩, (h p ha hhi).mp hp⟩
  rw [hs]
  exact List.toFinset_card_of_nodup (List.nodup_range.filter _)

example : ((Finset.Icc 2 10).filter fun p => Nat.Prime p).card = 4 := by
  refine (filteredCount_correct (f := primeTest 4) ?_).trans rfl
  intro p _ hp
  exact primeTest_iff (by omega)

end FinitePrimeCount
/- @end_donor -/

/- @donor: liouville-prefix-by-bounded-trial-division | Certify consecutive Liouville prefix sums by structural recursion and a bounded divisor search. -/
namespace CrowdSharpLiouvillePrefix

open ArithmeticFunction

def smallDivisor (r n : ℕ) : Option ℕ :=
  (FinitePrimeCount.values r (r-1)).find? (fun p => n % p == 0)

theorem smallDivisor_some {r n p : ℕ} (hr : 2 ≤ r) (h : smallDivisor r n = some p) :
    p.Prime ∧ p ∣ n := by
  have hp := List.mem_of_find?_eq_some h
  obtain ⟨hpr,hprime⟩ := List.mem_filter.mp hp
  have hlt := List.mem_range.mp hpr
  have hr' : r < r*r := by
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < r by omega) (show 0 < r by omega)
  have hn : p < r*r := by omega
  have hm : n % p == 0 := List.find?_some (p := fun d => n % d == 0) h
  exact ⟨(FinitePrimeCount.primeTest_iff hn).mp hprime,
    Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hm)⟩

theorem smallDivisor_none {r n : ℕ} (hr : 2 ≤ r) (hn : n < r*r) (h2 : 2 ≤ n)
    (h : smallDivisor r n = none) : n.Prime := by
  by_contra hc
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hpd := Nat.minFac_dvd n
  have hlt : n.minFac < r := by
    by_contra! hle
    have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hc
    exact (not_le_of_gt hn) ((Nat.mul_le_mul hle hle).trans (by simpa [pow_two] using hsq))
  have ht : FinitePrimeCount.primeTest r n.minFac = true :=
    (FinitePrimeCount.primeTest_iff (lt_of_lt_of_le hlt (Nat.le_mul_self _))).mpr hp
  have hm : n.minFac ∈ FinitePrimeCount.values r (r-1) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ht⟩
  have hh := (List.find?_eq_none.mp h) n.minFac hm
  simp [Nat.mod_eq_zero_of_dvd hpd] at hh

def evaluate (r : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | fuel+1, n =>
    if n = 0 then 0 else if n = 1 then 1 else
      match smallDivisor r n with
      | none => -1
      | some p => -(evaluate r fuel (n/p))

theorem evaluate_correct {r fuel n : ℕ} (hr : 2 ≤ r) (hn : n < r*r) (hf : n ≤ fuel) :
    evaluate r fuel n = liouville n := by
  induction fuel generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst n
    simp [evaluate]
  | succ fuel ih =>
    by_cases h0 : n = 0
    · simp [h0,evaluate]
    by_cases h1 : n = 1
    · simp [h1,evaluate,liouville_apply_one]
    have h2 : 2 ≤ n := by omega
    rw [evaluate, ite_eq_right h0, ite_eq_right h1]
    cases hd : smallDivisor r n with
    | none =>
      have hp := smallDivisor_none hr hn h2 hd
      simp [liouville_apply hp.ne_zero, cardFactors_apply_prime hp]
    | some p =>
      obtain ⟨hp,hpd⟩ := smallDivisor_some hr hd
      have hl := Nat.div_lt_self (show 0 < n by omega) hp.one_lt
      change -evaluate r fuel (n/p) = liouville n
      rw [ih (hl.trans hn) (by omega)]
      conv_rhs => rw [← Nat.div_mul_cancel hpd, liouville_apply_mul,
        liouville_apply hp.ne_zero, cardFactors_apply_prime hp]
      simp

def prefixVal (n : ℕ) : ℤ := ∑ d ∈ Finset.Icc 1 n, liouville d

theorem prefix_succ (n : ℕ) : prefixVal (n+1) = prefixVal n + liouville (n+1) := by
  have hs : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [prefixVal, hs, Finset.sum_insert (by simp), prefixVal, add_comm]

def verify (r : ℕ) : ℕ → ℕ → ℤ → Bool
  | 0, _, _ => true
  | fuel+1, n, total =>
    let next := total + evaluate r (n+1) (n+1)
    decide (next ≤ 0) && verify r fuel (n+1) next

theorem verify_correct {r fuel start : ℕ} (hr : 2 ≤ r) (hlim : start+fuel < r*r)
    (h : verify r fuel start (prefixVal start) = true) :
    ∀ n, start < n → n ≤ start+fuel → prefixVal n ≤ 0 := by
  induction fuel generalizing start with
  | zero => intro n h₁ h₂; omega
  | succ fuel ih =>
    rw [verify, evaluate_correct hr (by omega) le_rfl, ← prefix_succ] at h
    obtain ⟨hsmall,hrest⟩ := Bool.and_eq_true_iff.mp h
    intro n hn₁ hn₂
    by_cases he : n = start+1
    · rw [he]; exact of_decide_eq_true hsmall
    · exact ih (by omega) hrest n (by omega) (by omega)

def advance (r : ℕ) : ℕ → ℕ → ℤ → ℤ
  | 0, _, total => total
  | fuel+1, n, total => advance r fuel (n+1) (total + evaluate r (n+1) (n+1))

theorem advance_correct {r fuel start : ℕ} (hr : 2 ≤ r) (hlim : start+fuel < r*r) :
    advance r fuel start (prefixVal start) = prefixVal (start+fuel) := by
  induction fuel generalizing start with
  | zero => simp [advance]
  | succ fuel ih =>
    rw [advance, evaluate_correct hr (by omega) le_rfl, ← prefix_succ,
      ih (by omega)]
    congr 1
    omega

example : verify 5 9 1 1 = true := rfl

end CrowdSharpLiouvillePrefix
/- @end_donor -/

namespace VerifiedPolyaBlocks

open CrowdSharpLiouvillePrefix

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem prefixAt1 : prefixVal 1 = 1 := by
  norm_num [prefixVal, ArithmeticFunction.liouville_apply_one]

private theorem checked1 : verify 129 256 1 (prefixVal 1) = true := by
  rw [prefixAt1]
  rfl

private theorem prefixAt257 : prefixVal 257 = (-7 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 1+256 < 129*129)
  rw [prefixAt1] at h
  exact h.symm.trans rfl

private theorem checked257 : verify 129 256 257 (prefixVal 257) = true := by
  rw [prefixAt257]
  rfl

private theorem prefixAt513 : prefixVal 513 = (-19 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 257+256 < 129*129)
  rw [prefixAt257] at h
  exact h.symm.trans rfl

private theorem checked513 : verify 129 256 513 (prefixVal 513) = true := by
  rw [prefixAt513]
  rfl

private theorem prefixAt769 : prefixVal 769 = (-25 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 513+256 < 129*129)
  rw [prefixAt513] at h
  exact h.symm.trans rfl

private theorem checked769 : verify 129 256 769 (prefixVal 769) = true := by
  rw [prefixAt769]
  rfl

private theorem prefixAt1025 : prefixVal 1025 = (-21 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 769+256 < 129*129)
  rw [prefixAt769] at h
  exact h.symm.trans rfl

private theorem checked1025 : verify 129 256 1025 (prefixVal 1025) = true := by
  rw [prefixAt1025]
  rfl

private theorem prefixAt1281 : prefixVal 1281 = (-25 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 1025+256 < 129*129)
  rw [prefixAt1025] at h
  exact h.symm.trans rfl

private theorem checked1281 : verify 129 256 1281 (prefixVal 1281) = true := by
  rw [prefixAt1281]
  rfl

private theorem prefixAt1537 : prefixVal 1537 = (-19 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 1281+256 < 129*129)
  rw [prefixAt1281] at h
  exact h.symm.trans rfl

private theorem checked1537 : verify 129 256 1537 (prefixVal 1537) = true := by
  rw [prefixAt1537]
  rfl

private theorem prefixAt1793 : prefixVal 1793 = (-45 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 1537+256 < 129*129)
  rw [prefixAt1537] at h
  exact h.symm.trans rfl

private theorem checked1793 : verify 129 256 1793 (prefixVal 1793) = true := by
  rw [prefixAt1793]
  rfl

private theorem prefixAt2049 : prefixVal 2049 = (-21 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 1793+256 < 129*129)
  rw [prefixAt1793] at h
  exact h.symm.trans rfl

private theorem checked2049 : verify 129 256 2049 (prefixVal 2049) = true := by
  rw [prefixAt2049]
  rfl

private theorem prefixAt2305 : prefixVal 2305 = (-19 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 2049+256 < 129*129)
  rw [prefixAt2049] at h
  exact h.symm.trans rfl

private theorem checked2305 : verify 129 256 2305 (prefixVal 2305) = true := by
  rw [prefixAt2305]
  rfl

private theorem prefixAt2561 : prefixVal 2561 = (-37 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 2305+256 < 129*129)
  rw [prefixAt2305] at h
  exact h.symm.trans rfl

private theorem checked2561 : verify 129 256 2561 (prefixVal 2561) = true := by
  rw [prefixAt2561]
  rfl

private theorem prefixAt2817 : prefixVal 2817 = (-63 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 2561+256 < 129*129)
  rw [prefixAt2561] at h
  exact h.symm.trans rfl

private theorem checked2817 : verify 129 256 2817 (prefixVal 2817) = true := by
  rw [prefixAt2817]
  rfl

private theorem prefixAt3073 : prefixVal 3073 = (-37 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 2817+256 < 129*129)
  rw [prefixAt2817] at h
  exact h.symm.trans rfl

private theorem checked3073 : verify 129 256 3073 (prefixVal 3073) = true := by
  rw [prefixAt3073]
  rfl

private theorem prefixAt3329 : prefixVal 3329 = (-17 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 3073+256 < 129*129)
  rw [prefixAt3073] at h
  exact h.symm.trans rfl

private theorem checked3329 : verify 129 256 3329 (prefixVal 3329) = true := by
  rw [prefixAt3329]
  rfl

private theorem prefixAt3585 : prefixVal 3585 = (-23 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 3329+256 < 129*129)
  rw [prefixAt3329] at h
  exact h.symm.trans rfl

private theorem checked3585 : verify 129 256 3585 (prefixVal 3585) = true := by
  rw [prefixAt3585]
  rfl

private theorem prefixAt3841 : prefixVal 3841 = (-37 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 3585+256 < 129*129)
  rw [prefixAt3585] at h
  exact h.symm.trans rfl

private theorem checked3841 : verify 129 256 3841 (prefixVal 3841) = true := by
  rw [prefixAt3841]
  rfl

private theorem prefixAt4097 : prefixVal 4097 = (-63 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 3841+256 < 129*129)
  rw [prefixAt3841] at h
  exact h.symm.trans rfl

private theorem checked4097 : verify 129 256 4097 (prefixVal 4097) = true := by
  rw [prefixAt4097]
  rfl

private theorem prefixAt4353 : prefixVal 4353 = (-65 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 4097+256 < 129*129)
  rw [prefixAt4097] at h
  exact h.symm.trans rfl

private theorem checked4353 : verify 129 256 4353 (prefixVal 4353) = true := by
  rw [prefixAt4353]
  rfl

private theorem prefixAt4609 : prefixVal 4609 = (-55 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 4353+256 < 129*129)
  rw [prefixAt4353] at h
  exact h.symm.trans rfl

private theorem checked4609 : verify 129 256 4609 (prefixVal 4609) = true := by
  rw [prefixAt4609]
  rfl

private theorem prefixAt4865 : prefixVal 4865 = (-21 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 4609+256 < 129*129)
  rw [prefixAt4609] at h
  exact h.symm.trans rfl

private theorem checked4865 : verify 129 256 4865 (prefixVal 4865) = true := by
  rw [prefixAt4865]
  rfl

private theorem prefixAt5121 : prefixVal 5121 = (-43 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 4865+256 < 129*129)
  rw [prefixAt4865] at h
  exact h.symm.trans rfl

private theorem checked5121 : verify 129 256 5121 (prefixVal 5121) = true := by
  rw [prefixAt5121]
  rfl

private theorem prefixAt5377 : prefixVal 5377 = (-21 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 5121+256 < 129*129)
  rw [prefixAt5121] at h
  exact h.symm.trans rfl

private theorem checked5377 : verify 129 256 5377 (prefixVal 5377) = true := by
  rw [prefixAt5377]
  rfl

private theorem prefixAt5633 : prefixVal 5633 = (-13 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 5377+256 < 129*129)
  rw [prefixAt5377] at h
  exact h.symm.trans rfl

private theorem checked5633 : verify 129 256 5633 (prefixVal 5633) = true := by
  rw [prefixAt5633]
  rfl

private theorem prefixAt5889 : prefixVal 5889 = (-57 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 5633+256 < 129*129)
  rw [prefixAt5633] at h
  exact h.symm.trans rfl

private theorem checked5889 : verify 129 256 5889 (prefixVal 5889) = true := by
  rw [prefixAt5889]
  rfl

private theorem prefixAt6145 : prefixVal 6145 = (-61 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 5889+256 < 129*129)
  rw [prefixAt5889] at h
  exact h.symm.trans rfl

private theorem checked6145 : verify 129 256 6145 (prefixVal 6145) = true := by
  rw [prefixAt6145]
  rfl

private theorem prefixAt6401 : prefixVal 6401 = (-81 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 6145+256 < 129*129)
  rw [prefixAt6145] at h
  exact h.symm.trans rfl

private theorem checked6401 : verify 129 256 6401 (prefixVal 6401) = true := by
  rw [prefixAt6401]
  rfl

private theorem prefixAt6657 : prefixVal 6657 = (-73 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 6401+256 < 129*129)
  rw [prefixAt6401] at h
  exact h.symm.trans rfl

private theorem checked6657 : verify 129 256 6657 (prefixVal 6657) = true := by
  rw [prefixAt6657]
  rfl

private theorem prefixAt6913 : prefixVal 6913 = (-83 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 6657+256 < 129*129)
  rw [prefixAt6657] at h
  exact h.symm.trans rfl

private theorem checked6913 : verify 129 256 6913 (prefixVal 6913) = true := by
  rw [prefixAt6913]
  rfl

private theorem prefixAt7169 : prefixVal 7169 = (-77 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 6913+256 < 129*129)
  rw [prefixAt6913] at h
  exact h.symm.trans rfl

private theorem checked7169 : verify 129 256 7169 (prefixVal 7169) = true := by
  rw [prefixAt7169]
  rfl

private theorem prefixAt7425 : prefixVal 7425 = (-49 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 7169+256 < 129*129)
  rw [prefixAt7169] at h
  exact h.symm.trans rfl

private theorem checked7425 : verify 129 256 7425 (prefixVal 7425) = true := by
  rw [prefixAt7425]
  rfl

private theorem prefixAt7681 : prefixVal 7681 = (-57 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 7425+256 < 129*129)
  rw [prefixAt7425] at h
  exact h.symm.trans rfl

private theorem checked7681 : verify 129 256 7681 (prefixVal 7681) = true := by
  rw [prefixAt7681]
  rfl

private theorem prefixAt7937 : prefixVal 7937 = (-37 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 7681+256 < 129*129)
  rw [prefixAt7681] at h
  exact h.symm.trans rfl

private theorem checked7937 : verify 129 256 7937 (prefixVal 7937) = true := by
  rw [prefixAt7937]
  rfl

private theorem prefixAt8193 : prefixVal 8193 = (-21 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 7937+256 < 129*129)
  rw [prefixAt7937] at h
  exact h.symm.trans rfl

private theorem checked8193 : verify 129 256 8193 (prefixVal 8193) = true := by
  rw [prefixAt8193]
  rfl

private theorem prefixAt8449 : prefixVal 8449 = (-33 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 8193+256 < 129*129)
  rw [prefixAt8193] at h
  exact h.symm.trans rfl

private theorem checked8449 : verify 129 256 8449 (prefixVal 8449) = true := by
  rw [prefixAt8449]
  rfl

private theorem prefixAt8705 : prefixVal 8705 = (-25 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 8449+256 < 129*129)
  rw [prefixAt8449] at h
  exact h.symm.trans rfl

private theorem checked8705 : verify 129 256 8705 (prefixVal 8705) = true := by
  rw [prefixAt8705]
  rfl

private theorem prefixAt8961 : prefixVal 8961 = (-41 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 8705+256 < 129*129)
  rw [prefixAt8705] at h
  exact h.symm.trans rfl

private theorem checked8961 : verify 129 256 8961 (prefixVal 8961) = true := by
  rw [prefixAt8961]
  rfl

private theorem prefixAt9217 : prefixVal 9217 = (-59 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 8961+256 < 129*129)
  rw [prefixAt8961] at h
  exact h.symm.trans rfl

private theorem checked9217 : verify 129 256 9217 (prefixVal 9217) = true := by
  rw [prefixAt9217]
  rfl

private theorem prefixAt9473 : prefixVal 9473 = (-79 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 9217+256 < 129*129)
  rw [prefixAt9217] at h
  exact h.symm.trans rfl

private theorem checked9473 : verify 129 256 9473 (prefixVal 9473) = true := by
  rw [prefixAt9473]
  rfl

private theorem prefixAt9729 : prefixVal 9729 = (-115 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 9473+256 < 129*129)
  rw [prefixAt9473] at h
  exact h.symm.trans rfl

private theorem checked9729 : verify 129 256 9729 (prefixVal 9729) = true := by
  rw [prefixAt9729]
  rfl

private theorem prefixAt9985 : prefixVal 9985 = (-107 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 9729+256 < 129*129)
  rw [prefixAt9729] at h
  exact h.symm.trans rfl

private theorem checked9985 : verify 129 256 9985 (prefixVal 9985) = true := by
  rw [prefixAt9985]
  rfl

private theorem prefixAt10241 : prefixVal 10241 = (-93 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 9985+256 < 129*129)
  rw [prefixAt9985] at h
  exact h.symm.trans rfl

private theorem checked10241 : verify 129 256 10241 (prefixVal 10241) = true := by
  rw [prefixAt10241]
  rfl

private theorem prefixAt10497 : prefixVal 10497 = (-83 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 10241+256 < 129*129)
  rw [prefixAt10241] at h
  exact h.symm.trans rfl

private theorem checked10497 : verify 129 256 10497 (prefixVal 10497) = true := by
  rw [prefixAt10497]
  rfl

private theorem prefixAt10753 : prefixVal 10753 = (-99 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 10497+256 < 129*129)
  rw [prefixAt10497] at h
  exact h.symm.trans rfl

private theorem checked10753 : verify 129 256 10753 (prefixVal 10753) = true := by
  rw [prefixAt10753]
  rfl

private theorem prefixAt11009 : prefixVal 11009 = (-101 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 10753+256 < 129*129)
  rw [prefixAt10753] at h
  exact h.symm.trans rfl

private theorem checked11009 : verify 129 256 11009 (prefixVal 11009) = true := by
  rw [prefixAt11009]
  rfl

private theorem prefixAt11265 : prefixVal 11265 = (-103 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 11009+256 < 129*129)
  rw [prefixAt11009] at h
  exact h.symm.trans rfl

private theorem checked11265 : verify 129 256 11265 (prefixVal 11265) = true := by
  rw [prefixAt11265]
  rfl

private theorem prefixAt11521 : prefixVal 11521 = (-79 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 11265+256 < 129*129)
  rw [prefixAt11265] at h
  exact h.symm.trans rfl

private theorem checked11521 : verify 129 256 11521 (prefixVal 11521) = true := by
  rw [prefixAt11521]
  rfl

private theorem prefixAt11777 : prefixVal 11777 = (-41 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 11521+256 < 129*129)
  rw [prefixAt11521] at h
  exact h.symm.trans rfl

private theorem checked11777 : verify 129 256 11777 (prefixVal 11777) = true := by
  rw [prefixAt11777]
  rfl

private theorem prefixAt12033 : prefixVal 12033 = (-57 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 11777+256 < 129*129)
  rw [prefixAt11777] at h
  exact h.symm.trans rfl

private theorem checked12033 : verify 129 256 12033 (prefixVal 12033) = true := by
  rw [prefixAt12033]
  rfl

private theorem prefixAt12289 : prefixVal 12289 = (-45 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 12033+256 < 129*129)
  rw [prefixAt12033] at h
  exact h.symm.trans rfl

private theorem checked12289 : verify 129 256 12289 (prefixVal 12289) = true := by
  rw [prefixAt12289]
  rfl

private theorem prefixAt12545 : prefixVal 12545 = (-51 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 12289+256 < 129*129)
  rw [prefixAt12289] at h
  exact h.symm.trans rfl

private theorem checked12545 : verify 129 256 12545 (prefixVal 12545) = true := by
  rw [prefixAt12545]
  rfl

private theorem prefixAt12801 : prefixVal 12801 = (-35 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 12545+256 < 129*129)
  rw [prefixAt12545] at h
  exact h.symm.trans rfl

private theorem checked12801 : verify 129 256 12801 (prefixVal 12801) = true := by
  rw [prefixAt12801]
  rfl

private theorem prefixAt13057 : prefixVal 13057 = (-57 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 12801+256 < 129*129)
  rw [prefixAt12801] at h
  exact h.symm.trans rfl

private theorem checked13057 : verify 129 256 13057 (prefixVal 13057) = true := by
  rw [prefixAt13057]
  rfl

private theorem prefixAt13313 : prefixVal 13313 = (-65 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 13057+256 < 129*129)
  rw [prefixAt13057] at h
  exact h.symm.trans rfl

private theorem checked13313 : verify 129 256 13313 (prefixVal 13313) = true := by
  rw [prefixAt13313]
  rfl

private theorem prefixAt13569 : prefixVal 13569 = (-53 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 13313+256 < 129*129)
  rw [prefixAt13313] at h
  exact h.symm.trans rfl

private theorem checked13569 : verify 129 256 13569 (prefixVal 13569) = true := by
  rw [prefixAt13569]
  rfl

private theorem prefixAt13825 : prefixVal 13825 = (-55 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 13569+256 < 129*129)
  rw [prefixAt13569] at h
  exact h.symm.trans rfl

private theorem checked13825 : verify 129 256 13825 (prefixVal 13825) = true := by
  rw [prefixAt13825]
  rfl

private theorem prefixAt14081 : prefixVal 14081 = (-47 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 13825+256 < 129*129)
  rw [prefixAt13825] at h
  exact h.symm.trans rfl

private theorem checked14081 : verify 129 256 14081 (prefixVal 14081) = true := by
  rw [prefixAt14081]
  rfl

private theorem prefixAt14337 : prefixVal 14337 = (-55 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 14081+256 < 129*129)
  rw [prefixAt14081] at h
  exact h.symm.trans rfl

private theorem checked14337 : verify 129 256 14337 (prefixVal 14337) = true := by
  rw [prefixAt14337]
  rfl

private theorem prefixAt14593 : prefixVal 14593 = (-81 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 14337+256 < 129*129)
  rw [prefixAt14337] at h
  exact h.symm.trans rfl

private theorem checked14593 : verify 129 256 14593 (prefixVal 14593) = true := by
  rw [prefixAt14593]
  rfl

private theorem prefixAt14849 : prefixVal 14849 = (-89 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 14593+256 < 129*129)
  rw [prefixAt14593] at h
  exact h.symm.trans rfl

private theorem checked14849 : verify 129 256 14849 (prefixVal 14849) = true := by
  rw [prefixAt14849]
  rfl

private theorem prefixAt15105 : prefixVal 15105 = (-79 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 14849+256 < 129*129)
  rw [prefixAt14849] at h
  exact h.symm.trans rfl

private theorem checked15105 : verify 129 256 15105 (prefixVal 15105) = true := by
  rw [prefixAt15105]
  rfl

private theorem prefixAt15361 : prefixVal 15361 = (-101 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 15105+256 < 129*129)
  rw [prefixAt15105] at h
  exact h.symm.trans rfl

private theorem checked15361 : verify 129 256 15361 (prefixVal 15361) = true := by
  rw [prefixAt15361]
  rfl

private theorem prefixAt15617 : prefixVal 15617 = (-115 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 15361+256 < 129*129)
  rw [prefixAt15361] at h
  exact h.symm.trans rfl

private theorem checked15617 : verify 129 256 15617 (prefixVal 15617) = true := by
  rw [prefixAt15617]
  rfl

private theorem prefixAt15873 : prefixVal 15873 = (-135 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 15617+256 < 129*129)
  rw [prefixAt15617] at h
  exact h.symm.trans rfl

private theorem checked15873 : verify 129 256 15873 (prefixVal 15873) = true := by
  rw [prefixAt15873]
  rfl

private theorem prefixAt16129 : prefixVal 16129 = (-143 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 15873+256 < 129*129)
  rw [prefixAt15873] at h
  exact h.symm.trans rfl

private theorem checked16129 : verify 129 255 16129 (prefixVal 16129) = true := by
  rw [prefixAt16129]
  rfl

private theorem prefixAt16384 : prefixVal 16384 = (-144 : ℤ) := by
  have h := advance_correct (by decide : 2 ≤ 129) (by decide : 16129+255 < 129*129)
  rw [prefixAt16129] at h
  exact h.symm.trans rfl

theorem prefixes (n : ℕ) (hn : 2 ≤ n) (hN : n ≤ 16384) : prefixVal n ≤ 0 := by
  by_cases h257 : n ≤ 257
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 1+256 < 129*129) checked1 n (by omega) h257
  by_cases h513 : n ≤ 513
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 257+256 < 129*129) checked257 n (by omega) h513
  by_cases h769 : n ≤ 769
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 513+256 < 129*129) checked513 n (by omega) h769
  by_cases h1025 : n ≤ 1025
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 769+256 < 129*129) checked769 n (by omega) h1025
  by_cases h1281 : n ≤ 1281
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 1025+256 < 129*129) checked1025 n (by omega) h1281
  by_cases h1537 : n ≤ 1537
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 1281+256 < 129*129) checked1281 n (by omega) h1537
  by_cases h1793 : n ≤ 1793
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 1537+256 < 129*129) checked1537 n (by omega) h1793
  by_cases h2049 : n ≤ 2049
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 1793+256 < 129*129) checked1793 n (by omega) h2049
  by_cases h2305 : n ≤ 2305
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 2049+256 < 129*129) checked2049 n (by omega) h2305
  by_cases h2561 : n ≤ 2561
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 2305+256 < 129*129) checked2305 n (by omega) h2561
  by_cases h2817 : n ≤ 2817
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 2561+256 < 129*129) checked2561 n (by omega) h2817
  by_cases h3073 : n ≤ 3073
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 2817+256 < 129*129) checked2817 n (by omega) h3073
  by_cases h3329 : n ≤ 3329
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 3073+256 < 129*129) checked3073 n (by omega) h3329
  by_cases h3585 : n ≤ 3585
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 3329+256 < 129*129) checked3329 n (by omega) h3585
  by_cases h3841 : n ≤ 3841
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 3585+256 < 129*129) checked3585 n (by omega) h3841
  by_cases h4097 : n ≤ 4097
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 3841+256 < 129*129) checked3841 n (by omega) h4097
  by_cases h4353 : n ≤ 4353
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 4097+256 < 129*129) checked4097 n (by omega) h4353
  by_cases h4609 : n ≤ 4609
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 4353+256 < 129*129) checked4353 n (by omega) h4609
  by_cases h4865 : n ≤ 4865
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 4609+256 < 129*129) checked4609 n (by omega) h4865
  by_cases h5121 : n ≤ 5121
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 4865+256 < 129*129) checked4865 n (by omega) h5121
  by_cases h5377 : n ≤ 5377
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 5121+256 < 129*129) checked5121 n (by omega) h5377
  by_cases h5633 : n ≤ 5633
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 5377+256 < 129*129) checked5377 n (by omega) h5633
  by_cases h5889 : n ≤ 5889
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 5633+256 < 129*129) checked5633 n (by omega) h5889
  by_cases h6145 : n ≤ 6145
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 5889+256 < 129*129) checked5889 n (by omega) h6145
  by_cases h6401 : n ≤ 6401
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 6145+256 < 129*129) checked6145 n (by omega) h6401
  by_cases h6657 : n ≤ 6657
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 6401+256 < 129*129) checked6401 n (by omega) h6657
  by_cases h6913 : n ≤ 6913
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 6657+256 < 129*129) checked6657 n (by omega) h6913
  by_cases h7169 : n ≤ 7169
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 6913+256 < 129*129) checked6913 n (by omega) h7169
  by_cases h7425 : n ≤ 7425
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 7169+256 < 129*129) checked7169 n (by omega) h7425
  by_cases h7681 : n ≤ 7681
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 7425+256 < 129*129) checked7425 n (by omega) h7681
  by_cases h7937 : n ≤ 7937
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 7681+256 < 129*129) checked7681 n (by omega) h7937
  by_cases h8193 : n ≤ 8193
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 7937+256 < 129*129) checked7937 n (by omega) h8193
  by_cases h8449 : n ≤ 8449
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 8193+256 < 129*129) checked8193 n (by omega) h8449
  by_cases h8705 : n ≤ 8705
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 8449+256 < 129*129) checked8449 n (by omega) h8705
  by_cases h8961 : n ≤ 8961
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 8705+256 < 129*129) checked8705 n (by omega) h8961
  by_cases h9217 : n ≤ 9217
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 8961+256 < 129*129) checked8961 n (by omega) h9217
  by_cases h9473 : n ≤ 9473
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 9217+256 < 129*129) checked9217 n (by omega) h9473
  by_cases h9729 : n ≤ 9729
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 9473+256 < 129*129) checked9473 n (by omega) h9729
  by_cases h9985 : n ≤ 9985
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 9729+256 < 129*129) checked9729 n (by omega) h9985
  by_cases h10241 : n ≤ 10241
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 9985+256 < 129*129) checked9985 n (by omega) h10241
  by_cases h10497 : n ≤ 10497
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 10241+256 < 129*129) checked10241 n (by omega) h10497
  by_cases h10753 : n ≤ 10753
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 10497+256 < 129*129) checked10497 n (by omega) h10753
  by_cases h11009 : n ≤ 11009
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 10753+256 < 129*129) checked10753 n (by omega) h11009
  by_cases h11265 : n ≤ 11265
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 11009+256 < 129*129) checked11009 n (by omega) h11265
  by_cases h11521 : n ≤ 11521
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 11265+256 < 129*129) checked11265 n (by omega) h11521
  by_cases h11777 : n ≤ 11777
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 11521+256 < 129*129) checked11521 n (by omega) h11777
  by_cases h12033 : n ≤ 12033
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 11777+256 < 129*129) checked11777 n (by omega) h12033
  by_cases h12289 : n ≤ 12289
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 12033+256 < 129*129) checked12033 n (by omega) h12289
  by_cases h12545 : n ≤ 12545
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 12289+256 < 129*129) checked12289 n (by omega) h12545
  by_cases h12801 : n ≤ 12801
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 12545+256 < 129*129) checked12545 n (by omega) h12801
  by_cases h13057 : n ≤ 13057
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 12801+256 < 129*129) checked12801 n (by omega) h13057
  by_cases h13313 : n ≤ 13313
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 13057+256 < 129*129) checked13057 n (by omega) h13313
  by_cases h13569 : n ≤ 13569
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 13313+256 < 129*129) checked13313 n (by omega) h13569
  by_cases h13825 : n ≤ 13825
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 13569+256 < 129*129) checked13569 n (by omega) h13825
  by_cases h14081 : n ≤ 14081
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 13825+256 < 129*129) checked13825 n (by omega) h14081
  by_cases h14337 : n ≤ 14337
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 14081+256 < 129*129) checked14081 n (by omega) h14337
  by_cases h14593 : n ≤ 14593
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 14337+256 < 129*129) checked14337 n (by omega) h14593
  by_cases h14849 : n ≤ 14849
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 14593+256 < 129*129) checked14593 n (by omega) h14849
  by_cases h15105 : n ≤ 15105
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 14849+256 < 129*129) checked14849 n (by omega) h15105
  by_cases h15361 : n ≤ 15361
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 15105+256 < 129*129) checked15105 n (by omega) h15361
  by_cases h15617 : n ≤ 15617
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 15361+256 < 129*129) checked15361 n (by omega) h15617
  by_cases h15873 : n ≤ 15873
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 15617+256 < 129*129) checked15617 n (by omega) h15873
  by_cases h16129 : n ≤ 16129
  · exact verify_correct (by decide : 2 ≤ 129) (by decide : 15873+256 < 129*129) checked15873 n (by omega) h16129
  exact verify_correct (by decide : 2 ≤ 129) (by decide : 16129+255 < 129*129) checked16129 n (by omega) hN

end VerifiedPolyaBlocks

namespace SharpBounds

/-- Verified non-positive Pólya prefix `[2, C]` for the Liouville summatory function `L(n) = ∑_{k=1}^n (-1)^{Ω(k)} ≤ 0`. -/
def target_pred (C : ℝ) : Prop :=
  2 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → (n : ℝ) ≤ C →
    (∑ k ∈ Finset.Icc 1 n, ((-1 : ℤ) ^ (k.primeFactorsList.length))) ≤ 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (16384 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro n hn hN
  have hn' : n ≤ 16384 := by exact_mod_cast hN
  have h := VerifiedPolyaBlocks.prefixes n hn hn'
  refine le_trans ?_ h
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro k hk
  rw [ArithmeticFunction.liouville_apply (by have := (Finset.mem_Icc.mp hk).1; omega),
    ArithmeticFunction.cardFactors_apply]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
