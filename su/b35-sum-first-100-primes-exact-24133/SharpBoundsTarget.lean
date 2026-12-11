import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith.Frontend

/- @donor: finite-prime-counting-by-trial-division | Certifies prime counts using a kernel-reducible list and bounded trial division. -/
namespace FinitePrimeCount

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

def primeTest (r p : ℕ) : Bool :=
  decide (2 ≤ p) && noDivisor p (r - 2) 2

theorem primeTest_iff {r p : ℕ} (hpr : p < r * r) : primeTest r p = true ↔ Nat.Prime p := by
  rw [primeTest, Bool.and_eq_true, decide_eq_true_eq, noDivisor_spec, Nat.prime_def_le_sqrt]
  refine and_congr_right fun _ => ?_
  have hs := Nat.sqrt_lt.mpr hpr
  exact ⟨fun h d hd hsd => h d hd (by omega) hsd,
    fun h d hd _ hsd => h d hd hsd⟩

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
