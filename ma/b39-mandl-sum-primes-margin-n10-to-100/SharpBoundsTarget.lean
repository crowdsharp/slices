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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ma/b39-mandl-sum-primes-margin-n10-to-100/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Quantitative Mandl Margin min_{10≤n≤100} (½ n p_n − ∑_{k=1}^n p_k) / n² ≥ C (`min_{10 <= n <= 100} ((1/2) * n * p_n - sum_{k=1}^n p_k) / n^2 >= C  (10.5 / 121 = 21 / 242 = 0.086777... at n = 11)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n pn : ℕ, 10 ≤ n ∧ n ≤ 100 ∧ pn ≤ 600 ∧ Nat.Prime pn ∧ (((Finset.Icc 2 pn).filter Nat.Prime).card) = n → C * ((n : ℝ) ^ 2) ≤ ((1 : ℝ) / 2) * (n : ℝ) * (pn : ℝ) - ((((Finset.Icc 2 pn).filter Nat.Prime).sum id : ℕ) : ℝ)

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
private def checkMargin (p : ℕ) : Bool :=
  let ps := FinitePrimeCount.values 24 p
  let n := ps.length
  decide (n < 10 ∨ 242 * ps.sum + 21 * n ^ 2 ≤ 121 * n * p)

private theorem checkedRange {lo hi p : ℕ}
    (h : ((FinitePrimeCount.values 24 hi).filter (fun q => lo ≤ q)).all checkMargin = true)
    (hlo : lo ≤ p) (hhi : p ≤ hi) (hr : hi < 24 * 24) (hp : p.Prime) : checkMargin p = true := by
  apply List.all_eq_true.mp h p
  apply List.mem_filter.mpr
  refine ⟨?_, decide_eq_true hlo⟩
  rw [← List.mem_toFinset, FinitePrimeCount.values_eq_primesLE hr]
  exact Nat.mem_primesLE.mpr ⟨hhi, hp⟩

private theorem checkAt0 :
    ((FinitePrimeCount.values 24 34).filter (fun q => 0 ≤ q)).all checkMargin = true := rfl

private theorem checkAt35 :
    ((FinitePrimeCount.values 24 69).filter (fun q => 35 ≤ q)).all checkMargin = true := rfl

private theorem checkAt70 :
    ((FinitePrimeCount.values 24 104).filter (fun q => 70 ≤ q)).all checkMargin = true := rfl

private theorem checkAt105 :
    ((FinitePrimeCount.values 24 139).filter (fun q => 105 ≤ q)).all checkMargin = true := rfl

private theorem checkAt140 :
    ((FinitePrimeCount.values 24 174).filter (fun q => 140 ≤ q)).all checkMargin = true := rfl

private theorem checkAt175 :
    ((FinitePrimeCount.values 24 209).filter (fun q => 175 ≤ q)).all checkMargin = true := rfl

private theorem checkAt210 :
    ((FinitePrimeCount.values 24 244).filter (fun q => 210 ≤ q)).all checkMargin = true := rfl

private theorem checkAt245 :
    ((FinitePrimeCount.values 24 279).filter (fun q => 245 ≤ q)).all checkMargin = true := rfl

private theorem checkAt280 :
    ((FinitePrimeCount.values 24 314).filter (fun q => 280 ≤ q)).all checkMargin = true := rfl

private theorem checkAt315 :
    ((FinitePrimeCount.values 24 349).filter (fun q => 315 ≤ q)).all checkMargin = true := rfl

private theorem checkAt350 :
    ((FinitePrimeCount.values 24 384).filter (fun q => 350 ≤ q)).all checkMargin = true := rfl

private theorem checkAt385 :
    ((FinitePrimeCount.values 24 419).filter (fun q => 385 ≤ q)).all checkMargin = true := rfl

private theorem checkAt420 :
    ((FinitePrimeCount.values 24 454).filter (fun q => 420 ≤ q)).all checkMargin = true := rfl

private theorem checkAt455 :
    ((FinitePrimeCount.values 24 489).filter (fun q => 455 ≤ q)).all checkMargin = true := rfl

private theorem checkAt490 :
    ((FinitePrimeCount.values 24 524).filter (fun q => 490 ≤ q)).all checkMargin = true := rfl

private theorem checkAt525 :
    ((FinitePrimeCount.values 24 541).filter (fun q => 525 ≤ q)).all checkMargin = true := rfl

private theorem allMargins {p : ℕ} (hhi : p ≤ 541) (hp : p.Prime) : checkMargin p = true := by
  by_cases h : p ≤ 34
  · exact checkedRange checkAt0 (by omega) h (by decide) hp
  by_cases h : p ≤ 69
  · exact checkedRange checkAt35 (by omega) h (by decide) hp
  by_cases h : p ≤ 104
  · exact checkedRange checkAt70 (by omega) h (by decide) hp
  by_cases h : p ≤ 139
  · exact checkedRange checkAt105 (by omega) h (by decide) hp
  by_cases h : p ≤ 174
  · exact checkedRange checkAt140 (by omega) h (by decide) hp
  by_cases h : p ≤ 209
  · exact checkedRange checkAt175 (by omega) h (by decide) hp
  by_cases h : p ≤ 244
  · exact checkedRange checkAt210 (by omega) h (by decide) hp
  by_cases h : p ≤ 279
  · exact checkedRange checkAt245 (by omega) h (by decide) hp
  by_cases h : p ≤ 314
  · exact checkedRange checkAt280 (by omega) h (by decide) hp
  by_cases h : p ≤ 349
  · exact checkedRange checkAt315 (by omega) h (by decide) hp
  by_cases h : p ≤ 384
  · exact checkedRange checkAt350 (by omega) h (by decide) hp
  by_cases h : p ≤ 419
  · exact checkedRange checkAt385 (by omega) h (by decide) hp
  by_cases h : p ≤ 454
  · exact checkedRange checkAt420 (by omega) h (by decide) hp
  by_cases h : p ≤ 489
  · exact checkedRange checkAt455 (by omega) h (by decide) hp
  by_cases h : p ≤ 524
  · exact checkedRange checkAt490 (by omega) h (by decide) hp
  exact checkedRange checkAt525 (by omega) hhi (by decide) hp

theorem target_bound : target_pred (21/242) := by
  intro n p ⟨hn, hn100, _, hp, hc⟩
  rw [countIcc] at hc
  have hcount541 : Nat.primeCounting 541 = 100 :=
    (FinitePrimeCount.count_correct (r := 24) (by decide)).trans rfl
  have hhi : p ≤ 541 := primeLeOfCount hp (by omega)
  have hchecked := allMargins hhi hp
  have hsmall : p < 24 * 24 := by omega
  have hlen : (FinitePrimeCount.values 24 p).length = n :=
    (FinitePrimeCount.count_correct hsmall).symm.trans hc
  have hsum := sumIcc p hsmall
  unfold checkMargin at hchecked
  have hm := of_decide_eq_true hchecked
  rw [hlen, ← hsum] at hm
  have hreal : 242 * ((((Finset.Icc 2 p).filter Nat.Prime).sum id : ℕ) : ℝ) +
      21 * (n : ℝ) ^ 2 ≤ 121 * (n : ℝ) * (p : ℝ) := by
    exact_mod_cast hm.resolve_left (by omega)
  linarith only [hreal]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
