import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum.Basic

/- @donor: giuga-interval-prime-divisor-certificates | Checks finite intervals using a certified list of trial primes and explicit failing divisibility tests. -/
namespace GiugaCertificate

def primeTest (trialRange p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < trialRange * trialRange) &&
    (List.range (min trialRange p)).all (fun d => decide (d < 2 ∨ p % d ≠ 0))

theorem primeTest_sound {trialRange p : ℕ} (h : primeTest trialRange p = true) : Nat.Prime p := by
  obtain ⟨hp, hd⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hmin, hmax⟩ := of_decide_eq_true hp
  refine Nat.prime_def_le_sqrt.mpr ⟨hmin, ?_⟩
  intro d hd₂ hdp hdiv
  have hsmall : d < min trialRange p := lt_min
    (lt_of_le_of_lt hdp (Nat.sqrt_lt.mpr hmax))
    (lt_of_le_of_lt hdp (Nat.sqrt_lt_self (by omega)))
  have ht := List.all_eq_true.mp hd d (List.mem_range.mpr hsmall)
  rcases of_decide_eq_true ht with hsmall | hmod
  · exact (Nat.not_lt_of_ge hd₂) hsmall
  · exact hmod (Nat.mod_eq_zero_of_dvd hdiv)

def check (primes : List ℕ) (n : ℕ) : Bool :=
  primes.contains n || primes.any (fun p => decide (n % p = 0 ∧ (n / p - 1) % p ≠ 0))

theorem check_sound (primes : List ℕ) (n : ℕ) {trialRange : ℕ}
    (hprimes : primes.all (primeTest trialRange) = true) (hcheck : check primes n = true)
    (hcomp : ¬ Nat.Prime n) : ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬ p ∣ n / p - 1 := by
  have certified : ∀ q ∈ primes, Nat.Prime q :=
    fun _ hq => primeTest_sound (List.all_eq_true.mp hprimes _ hq)
  rcases Bool.or_eq_true_iff.mp hcheck with hprime | hwitness
  · exact (hcomp (certified n (List.contains_iff_mem.mp hprime))).elim
  · obtain ⟨p, hp, htest⟩ := List.any_eq_true.mp hwitness
    let hmods : n % p = 0 ∧ (n / p - 1) % p ≠ 0 := of_decide_eq_true htest
    exact ⟨p, certified p hp, Nat.dvd_of_mod_eq_zero hmods.1,
      fun hdvd => hmods.2 (Nat.mod_eq_zero_of_dvd hdvd)⟩

theorem check_range_sound {primes : List ℕ} {lo hi : ℕ}
    (h : (List.range' lo (hi + 1 - lo)).all (check primes) = true)
    {n : ℕ} (hlo : lo ≤ n) (hhi : n ≤ hi) : check primes n = true :=
  List.all_eq_true.mp h n (List.mem_range'_1.mpr ⟨hlo, by omega⟩)

example : ∃ p, Nat.Prime p ∧ p ∣ 42 ∧ ¬ p ∣ 42 / p - 1 :=
  check_sound [2, 3, 7] 42 (trialRange := 3) rfl rfl (by decide)

end GiugaCertificate
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under we/b36-weak-giuga-second-composite-858-gap/ (exclude .lake/) -/


namespace SharpBounds

/-- Second Composite Weak-Giuga Threshold: No Composite n ∈ [31, C] Divides p ∣ (n/p − 1) for All p ∣ n (`forall composite n in [31, C], not (squarefree n and forall p | n prime, p | (n/p - 1))  (sharp ceiling 857, before 858)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 31 ≤ n ∧ (n : ℝ) ≤ C + 0 * (n : ℝ) ∧ ¬ Nat.Prime n ∧ Squarefree n → ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ ¬ (p ∣ (n / p - 1))

private def weakGiugaPrimes : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
  67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
  157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
  367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
  467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593,
  599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701,
  709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
  829, 839, 853, 857]

set_option maxRecDepth 4096 in
private theorem weakGiugaPrimes_sound : weakGiugaPrimes.all (GiugaCertificate.primeTest 30) = true := rfl

set_option maxRecDepth 4096 in
private theorem weakGiugaCheck31 :
    (List.range' 31 (94 + 1 - 31)).all (GiugaCertificate.check weakGiugaPrimes) = true := rfl

set_option maxRecDepth 4096 in
private theorem weakGiugaCheck95 :
    (List.range' 95 (158 + 1 - 95)).all (GiugaCertificate.check weakGiugaPrimes) = true := rfl

set_option maxRecDepth 4096 in
private theorem weakGiugaCheck159 :
    (List.range' 159 (222 + 1 - 159)).all (GiugaCertificate.check weakGiugaPrimes) = true := rfl

set_option maxRecDepth 4096 in
private theorem weakGiugaCheck223 :
    (List.range' 223 (286 + 1 - 223)).all (GiugaCertificate.check weakGiugaPrimes) = true := rfl

set_option maxRecDepth 4096 in
private theorem weakGiugaCheck287 :
    (List.range' 287 (350 + 1 - 287)).all (GiugaCertificate.check weakGiugaPrimes) = true := rfl

set_option maxRecDepth 4096 in
private theorem weakGiugaCheck351 :
    (List.range' 351 (414 + 1 - 351)).all (GiugaCertificate.check weakGiugaPrimes) = true := rfl

set_option maxRecDepth 4096 in
private theorem weakGiugaCheck415 :
    (List.range' 415 (478 + 1 - 415)).all (GiugaCertificate.check weakGiugaPrimes) = true := rfl

set_option maxRecDepth 4096 in
private theorem weakGiugaCheck479 :
    (List.range' 479 (542 + 1 - 479)).all (GiugaCertificate.check weakGiugaPrimes) = true := rfl

set_option maxRecDepth 4096 in
private theorem weakGiugaCheck543 :
    (List.range' 543 (606 + 1 - 543)).all (GiugaCertificate.check weakGiugaPrimes) = true := rfl

set_option maxRecDepth 4096 in
private theorem weakGiugaCheck607 :
    (List.range' 607 (670 + 1 - 607)).all (GiugaCertificate.check weakGiugaPrimes) = true := rfl

set_option maxRecDepth 4096 in
private theorem weakGiugaCheck671 :
    (List.range' 671 (734 + 1 - 671)).all (GiugaCertificate.check weakGiugaPrimes) = true := rfl

set_option maxRecDepth 4096 in
private theorem weakGiugaCheck735 :
    (List.range' 735 (798 + 1 - 735)).all (GiugaCertificate.check weakGiugaPrimes) = true := rfl

set_option maxRecDepth 4096 in
private theorem weakGiugaCheck799 :
    (List.range' 799 (857 + 1 - 799)).all (GiugaCertificate.check weakGiugaPrimes) = true := rfl

private theorem weakGiugaGap (n : ℕ) (hlo : 31 ≤ n) (hhi : n ≤ 857) :
    GiugaCertificate.check weakGiugaPrimes n = true := by
  by_cases h94 : n ≤ 94
  · exact GiugaCertificate.check_range_sound weakGiugaCheck31 (by omega) h94
  by_cases h158 : n ≤ 158
  · exact GiugaCertificate.check_range_sound weakGiugaCheck95 (by omega) h158
  by_cases h222 : n ≤ 222
  · exact GiugaCertificate.check_range_sound weakGiugaCheck159 (by omega) h222
  by_cases h286 : n ≤ 286
  · exact GiugaCertificate.check_range_sound weakGiugaCheck223 (by omega) h286
  by_cases h350 : n ≤ 350
  · exact GiugaCertificate.check_range_sound weakGiugaCheck287 (by omega) h350
  by_cases h414 : n ≤ 414
  · exact GiugaCertificate.check_range_sound weakGiugaCheck351 (by omega) h414
  by_cases h478 : n ≤ 478
  · exact GiugaCertificate.check_range_sound weakGiugaCheck415 (by omega) h478
  by_cases h542 : n ≤ 542
  · exact GiugaCertificate.check_range_sound weakGiugaCheck479 (by omega) h542
  by_cases h606 : n ≤ 606
  · exact GiugaCertificate.check_range_sound weakGiugaCheck543 (by omega) h606
  by_cases h670 : n ≤ 670
  · exact GiugaCertificate.check_range_sound weakGiugaCheck607 (by omega) h670
  by_cases h734 : n ≤ 734
  · exact GiugaCertificate.check_range_sound weakGiugaCheck671 (by omega) h734
  by_cases h798 : n ≤ 798
  · exact GiugaCertificate.check_range_sound weakGiugaCheck735 (by omega) h798
  exact GiugaCertificate.check_range_sound weakGiugaCheck799 (by omega) hhi

theorem target_bound : target_pred (857) := by
  intro n ⟨hlo, hhi, hcomp, _⟩
  have hhiReal : (n : ℝ) ≤ 857 := by simpa only [zero_mul, add_zero] using hhi
  have hhiNat : n ≤ 857 := by exact_mod_cast hhiReal
  exact GiugaCertificate.check_sound weakGiugaPrimes n weakGiugaPrimes_sound
    (weakGiugaGap n hlo hhiNat) hcomp

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
