import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Nodup
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.NormNum.Inv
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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under so/b41-sophie-germain-recip-prefix-le-500/ (exclude .lake/) -/


namespace SharpBounds

/-- Finite Sophie Germain Reciprocal Prefix ∑_{p ≤ 500, p and 2p+1 Prime} 1/p ≥ C (`sum_{2 <= p <= 500, Prime(p) and Prime(2*p + 1)} 1 / p >= C  (5/4 = 1.25 -> sharp 1.33304948...)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 2 500).filter (fun p => Nat.Prime p ∧ Nat.Prime (2 * p + 1))).sum (fun p => (1 : ℝ) / (p : ℝ)))

set_option maxRecDepth 4096

private def filteredSG (hi : ℕ) : List ℕ :=
  (List.range (hi + 1)).filter (fun p =>
    decide (2 ≤ p) && (FinitePrimeCount.primeTest 32 p && FinitePrimeCount.primeTest 32 (2*p+1)))

private theorem sgSet :
    (Finset.Icc 2 500).filter (fun p => p.Prime ∧ (2*p+1).Prime) = (filteredSG 500).toFinset := by
  ext p
  simp only [filteredSG, List.mem_toFinset, List.mem_filter, List.mem_range, Nat.lt_succ_iff,
    Finset.mem_filter, Finset.mem_Icc, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp2, hp⟩, hprime, hsafe⟩
    exact ⟨hp, hp2, (FinitePrimeCount.primeTest_iff (by omega)).2 hprime,
      (FinitePrimeCount.primeTest_iff (by omega)).2 hsafe⟩
  · rintro ⟨hp, hp2, hprime, hsafe⟩
    exact ⟨⟨hp2,hp⟩, (FinitePrimeCount.primeTest_iff (by omega)).1 hprime,
      (FinitePrimeCount.primeTest_iff (by omega)).1 hsafe⟩

theorem target_bound : target_pred (133304947/100000000) := by
  have hs : filteredSG 500 = [2, 3, 5, 11, 23, 29, 41, 53, 83, 89, 113, 131, 173, 179, 191, 233, 239, 251, 281, 293, 359, 419, 431, 443, 491] := rfl
  unfold target_pred
  rw [sgSet, hs]
  norm_num [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert, Finset.mem_insert,
    Finset.notMem_empty, Finset.sum_singleton, Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
