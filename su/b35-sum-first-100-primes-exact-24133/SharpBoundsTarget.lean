import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Nodup
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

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

end FinitePrimeCount
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under su/b35-sum-first-100-primes-exact-24133/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Sum of the First 100 Primes ∑_{k=1}^{100} p_k = ∑_{p ≤ 541} p = C (`sum_{p <= 541, p prime} p = C = 24133`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 2 541).filter Nat.Prime).sum (fun p => (p : ℝ))) = C

set_option maxRecDepth 4096

private theorem countIcc (p : ℕ) :
    ((Finset.Icc 2 p).filter Nat.Prime).card = Nat.primeCounting p := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext t
  rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
  exact ⟨fun ⟨⟨_, ht⟩, hp⟩ => ⟨ht, hp⟩, fun ⟨ht, hp⟩ => ⟨⟨hp.two_le, ht⟩, hp⟩⟩

private theorem primeLeOfCount {p q : ℕ} (hp : p.Prime)
    (hc : Nat.primeCounting p ≤ Nat.primeCounting q) : p ≤ q := by
  by_contra! hqp
  have hin : p ∈ Nat.primesLE p := Nat.mem_primesLE.mpr ⟨le_rfl, hp⟩
  have hout : p ∉ Nat.primesLE q := fun h => (not_le_of_gt hqp) (Nat.mem_primesLE.mp h).1
  have hsub : Nat.primesLE q ⊂ Nat.primesLE p :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Nat.primesLE_mono hqp.le, fun h => hout (h.symm ▸ hin)⟩
  have hcard := Finset.card_lt_card hsub
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hcard
  omega

private theorem sumIcc (p : ℕ) (hp : p < 24 * 24) :
    (((Finset.Icc 2 p).filter Nat.Prime).sum id) = (FinitePrimeCount.values 24 p).sum := by
  have hset : (Finset.Icc 2 p).filter Nat.Prime = Nat.primesLE p := by
    ext t
    rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨_, ht⟩, hprime⟩ => ⟨ht, hprime⟩,
      fun ⟨ht, hprime⟩ => ⟨⟨hprime.two_le, ht⟩, hprime⟩⟩
  rw [hset, ← FinitePrimeCount.values_eq_primesLE hp]
  simpa only [FinitePrimeCount.values, List.map_id] using (List.sum_toFinset id (List.nodup_range.filter (FinitePrimeCount.primeTest 24)))

theorem target_bound : target_pred (24133) := by
  have hs := sumIcc 541 (by decide)
  have htotal : (FinitePrimeCount.values 24 541).sum = 24133 := rfl
  rw [htotal] at hs
  change (∑ p ∈ (Finset.Icc 2 541).filter Nat.Prime, (p : ℝ)) = 24133
  have hreal := congrArg (fun t : ℕ => (t : ℝ)) hs
  simpa only [Nat.cast_sum, Nat.cast_ofNat, id_eq] using hreal

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
