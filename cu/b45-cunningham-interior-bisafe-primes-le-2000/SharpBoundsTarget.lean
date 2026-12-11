import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.Nodup
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Ineq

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

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under cu/b45-cunningham-interior-bisafe-primes-le-2000/ (exclude .lake/) -/


namespace SharpBounds

/-- Count of Simultaneous Safe and Sophie Germain Primes #{5 ≤ p ≤ 2000 Prime : (p−1)/2 and 2p+1 Prime} ≥ C (9) (`|{5 <= p <= 2000 prime : (p - 1)/2 prime and 2*p + 1 prime}| >= C  (6 -> sharp 9)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 5 2000).filter (fun p => Nat.Prime p ∧ p % 2 = 1 ∧ Nat.Prime ((p - 1) / 2) ∧ Nat.Prime (2 * p + 1))).card : ℕ) : ℝ)

set_option maxRecDepth 6144

theorem target_bound : target_pred (9) := by
  have hCount : ((Finset.Icc 5 2000).filter (fun p => p.Prime ∧ p % 2 = 1 ∧ ((p-1)/2).Prime ∧ (2*p+1).Prime)).card = 9 := by
    refine (FinitePrimeCount.filteredCount_correct (f := fun p =>
      FinitePrimeCount.primeTest 64 p && (decide (p%2=1) && (FinitePrimeCount.primeTest 64 ((p-1)/2) && FinitePrimeCount.primeTest 64 (2*p+1)))) ?_).trans rfl
    intro p _ hp
    simp only [Bool.and_eq_true, decide_eq_true_eq,
      FinitePrimeCount.primeTest_iff (by omega : p < 64*64),
      FinitePrimeCount.primeTest_iff (by omega : (p-1)/2 < 64*64),
      FinitePrimeCount.primeTest_iff (by omega : 2*p+1 < 64*64)]
  unfold target_pred
  rw [hCount]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
