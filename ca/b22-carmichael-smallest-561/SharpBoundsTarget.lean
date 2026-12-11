/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B22CarmichaelSmallest561Bound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B22CarmichaelSmallest561Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ca/b22-carmichael-smallest-561/ (exclude .lake/) -/

import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Airtight Mathlib-bound spec: `n = 561` is the smallest Carmichael number (composite,
    squarefree, `∀ p prime, p ∣ n → p - 1 ∣ n - 1`), bounded by `n ≤ C` (`C = 561`). -/
def B22CarmichaelSmallest561Bound (C : ℝ) : Prop :=
  let isCarm : ℕ → Prop := fun n =>
    2 ≤ n ∧ ¬ n.Prime ∧ Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1)
  ∃ n : ℕ, isCarm n ∧ (∀ m < n, ¬ isCarm m) ∧ (n : ℝ) ≤ C



private theorem witness_561 :
    ¬ Nat.Prime 561 ∧ Squarefree (561 : ℕ) ∧
      ∀ p : ℕ, p.Prime → p ∣ 561 → (p - 1) ∣ (560 : ℕ) := by
  refine ⟨Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [show (561 : ℕ) = 3*(11*17) by norm_num]
    exact (Nat.squarefree_mul (by decide : Nat.Coprime 3 (11*17))).mpr
      ⟨(show Nat.Prime 3 by norm_num).squarefree,
       (Nat.squarefree_mul (by decide : Nat.Coprime 11 17)).mpr
         ⟨(show Nat.Prime 11 by norm_num).squarefree,(show Nat.Prime 17 by norm_num).squarefree⟩⟩
  · intro p hp hdiv
    have hmem : p ∈ Nat.primeFactors 561 := Nat.mem_primeFactors.mpr ⟨hp,hdiv,by norm_num⟩
    have hf : Nat.primeFactors 561 = {3,11,17} := by
      rw [show (561 : ℕ) = 3*(11*17) by norm_num,
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        (show Nat.Prime 3 by norm_num).primeFactors, (show Nat.Prime 11 by norm_num).primeFactors,
        (show Nat.Prime 17 by norm_num).primeFactors]
      decide
    rw [hf] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl <;> norm_num


private def korselt (n : ℕ) : Prop :=
  2 ≤ n ∧ ¬n.Prime ∧ Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p-1) ∣ (n-1)

/-- The trial-division checker uses only structural recursion and natural-number remainders. -/
private def trialFree (n d : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => if n < d * d then true else if n % d = 0 then false else trialFree n (d + 1) k

private theorem trialFree_spec {n k start d : ℕ} (h : trialFree n start k = true)
    (hd : start ≤ d) (hk : d < start + k) (hsq : d * d ≤ n) : ¬ d ∣ n := by
  induction k generalizing start with
  | zero => omega
  | succ k ih =>
    have hsmall : ¬ n < start * start := not_lt_of_ge ((Nat.mul_le_mul hd hd).trans hsq)
    by_cases hmod : n % start = 0
    · simp [trialFree, hsmall, hmod] at h
    · have ht : trialFree n (start + 1) k = true := by simpa [trialFree, hsmall, hmod] using h
      by_cases heq : d = start
      · exact fun hdvd => hmod (Nat.dvd_iff_mod_eq_zero.mp (heq ▸ hdvd))
      · exact ih ht (by omega) (by omega)

private theorem prime_of_trialFree {n : ℕ} (hn : 2 ≤ n) (hsmall : n < 561)
    (h : trialFree n 2 22 = true) : n.Prime := by
  have hs : Nat.sqrt n < 24 := Nat.sqrt_lt.mpr (by omega)
  exact Nat.prime_def_le_sqrt.mpr ⟨hn, fun _ hd hds => trialFree_spec h hd (by omega) (Nat.le_sqrt.mp hds)⟩

/-- Zero records that n is prime. A positive entry supplies a prime divisor whose
square divides n, or whose predecessor fails Korselt's divisibility condition. -/
private def checkWitness (n p : ℕ) : Bool :=
  if p = 0 then trialFree n 2 22
  else decide (2 ≤ p ∧ p ≤ n) && trialFree p 2 22 &&
    (decide (n % (p * p) = 0) || (decide (n % p = 0) && decide ((n - 1) % (p - 1) ≠ 0)))

private theorem reject_of_witness {n p : ℕ} (hsmall : n < 561)
    (checked : checkWitness n p = true) : ¬ korselt n := by
  rintro ⟨hn, hnPrime, hnSquarefree, hnDiv⟩
  by_cases hp : p = 0
  · exact hnPrime (prime_of_trialFree hn hsmall (by simpa [checkWitness, hp] using checked))
  · have h : (2 ≤ p ∧ p ≤ n) ∧ trialFree p 2 22 = true ∧
        (n % (p * p) = 0 ∨ n % p = 0 ∧ (n - 1) % (p - 1) ≠ 0) := by
      simpa [checkWitness, hp, and_assoc] using checked
    have hPrime := prime_of_trialFree h.1.1 (h.1.2.trans_lt hsmall) h.2.1
    rcases h.2.2 with hSq | ⟨hDiv, hFail⟩
    · exact Nat.squarefree_iff_prime_squarefree.mp hnSquarefree p hPrime
        (Nat.dvd_iff_mod_eq_zero.mpr hSq)
    · exact hFail (Nat.dvd_iff_mod_eq_zero.mp (hnDiv p hPrime (Nat.dvd_iff_mod_eq_zero.mpr hDiv)))

private def checkWitnesses (start : ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest => checkWitness start p && checkWitnesses (start + 1) rest

private theorem reject_of_witnesses {witnesses : List ℕ} {start n : ℕ}
    (checked : checkWitnesses start witnesses = true)
    (hlo : start ≤ n) (hhi : n < start + witnesses.length) (hsmall : n < 561) : ¬ korselt n := by
  induction witnesses generalizing start with
  | nil => simp at hhi; omega
  | cons p rest ih =>
    have hs : checkWitness start p = true ∧ checkWitnesses (start + 1) rest = true := by
      simpa only [checkWitnesses, Bool.and_eq_true] using checked
    by_cases he : n = start
    · subst n
      exact reject_of_witness hsmall hs.1
    · exact ih hs.2 (by omega) (by simp at hhi; omega)

private def witnessesFrom2 : List ℕ :=
  [0, 0, 2, 0, 3, 0, 2, 3, 5, 0, 2, 0, 7, 5, 2, 0, 3, 0, 2, 7,
   11, 0, 2, 5, 13, 3, 2, 0, 3, 0, 2, 11, 17, 5, 2, 0, 19, 13, 2, 0,
   3, 0, 2, 3, 23, 0, 2, 7, 5, 17, 2, 0, 3, 5, 2, 19, 29, 0, 2, 0,
   31, 3, 2, 13, 3, 0, 2, 23, 5, 0, 2, 0, 37, 5, 2, 7, 3, 0, 2, 3,
   41, 0, 2, 17, 43, 29, 2, 0, 3, 13, 2, 31, 47, 5, 2, 0, 7, 3, 2, 0,
   3, 0, 2, 7, 53, 0, 2, 0, 5, 37, 2, 0, 3, 5, 2, 3, 59, 7, 2, 11,
   61, 41, 2, 5, 3, 0, 2, 43, 5, 0, 2, 19, 67, 3, 2, 0, 3, 0, 2, 47]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
private theorem witnessesFrom2_checked : checkWitnesses 2 witnessesFrom2 = true := rfl

private def witnessesFrom142 : List ℕ :=
  [71, 11, 2, 29, 73, 7, 2, 0, 5, 0, 2, 3, 7, 5, 2, 0, 79, 53, 2, 7,
   3, 0, 2, 11, 83, 0, 2, 13, 5, 3, 2, 0, 3, 5, 2, 59, 89, 0, 2, 0,
   7, 61, 2, 37, 3, 11, 2, 3, 5, 0, 2, 0, 97, 5, 2, 0, 3, 0, 2, 67,
   101, 7, 2, 41, 103, 3, 2, 11, 3, 0, 2, 71, 107, 5, 2, 31, 109, 73, 2, 13,
   3, 0, 2, 3, 113, 0, 2, 0, 5, 7, 2, 0, 3, 5, 2, 79, 7, 0, 2, 0,
   11, 3, 2, 7, 3, 13, 2, 83, 5, 0, 2, 11, 127, 5, 2, 0, 3, 37, 2, 3,
   131, 0, 2, 53, 7, 89, 2, 0, 3, 0, 2, 7, 137, 5, 2, 0, 139, 3, 2, 0]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
private theorem witnessesFrom142_checked : checkWitnesses 142 witnessesFrom142 = true := rfl

private def witnessesFrom282 : List ℕ :=
  [3, 0, 2, 19, 11, 7, 2, 17, 5, 97, 2, 0, 7, 5, 2, 3, 149, 13, 2, 43,
   151, 101, 2, 61, 3, 0, 2, 103, 5, 0, 2, 0, 157, 3, 2, 0, 3, 11, 2, 107,
   7, 17, 2, 5, 163, 109, 2, 7, 3, 0, 2, 3, 167, 5, 2, 0, 13, 113, 2, 31,
   3, 7, 2, 23, 173, 0, 2, 0, 5, 3, 2, 0, 3, 5, 2, 7, 179, 0, 2, 19,
   181, 11, 2, 73, 3, 0, 2, 3, 5, 7, 2, 0, 11, 5, 2, 13, 3, 0, 2, 127,
   191, 0, 2, 11, 193, 3, 2, 0, 3, 17, 2, 131, 197, 5, 2, 0, 199, 7, 2, 0,
   3, 13, 2, 3, 7, 11, 2, 0, 5, 137, 2, 7, 3, 5, 2, 139, 11, 0, 2, 0]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
private theorem witnessesFrom282_checked : checkWitnesses 282 witnessesFrom282 = true := rfl

private def witnessesFrom422 : List ℕ :=
  [211, 3, 2, 5, 3, 61, 2, 11, 5, 0, 2, 0, 7, 5, 2, 19, 3, 0, 2, 3,
   13, 0, 2, 89, 223, 149, 2, 0, 3, 41, 2, 151, 227, 5, 2, 0, 229, 3, 2, 0,
   3, 0, 2, 31, 233, 0, 2, 67, 5, 157, 2, 11, 3, 5, 2, 3, 239, 0, 2, 37,
   241, 7, 2, 97, 3, 0, 2, 163, 7, 0, 2, 17, 13, 3, 2, 7, 3, 0, 2, 167,
   251, 0, 2, 101, 11, 13, 2, 0, 3, 73, 2, 3, 257, 5, 2, 11, 7, 173, 2, 0,
   3, 0, 2, 5, 263, 17, 2, 23, 5, 3, 2, 13, 3, 5, 2, 179, 269, 7, 2, 0,
   271, 181, 2, 109, 3, 0, 2, 3, 5, 19, 2, 79, 277, 5, 2, 0, 3, 13, 2]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
private theorem witnessesFrom422_checked : checkWitnesses 422 witnessesFrom422 = true := rfl

set_option maxRecDepth 4000 in
theorem target_bound : B22CarmichaelSmallest561Bound 561 := by
  refine ⟨561, ⟨by norm_num, witness_561.1, witness_561.2.1, witness_561.2.2⟩, ?_, by norm_num⟩
  intro n hn
  change ¬ korselt n
  by_cases hlo : n < 2
  · exact fun h => (not_le_of_gt hlo) h.1
  by_cases h2 : n < 142
  · exact reject_of_witnesses witnessesFrom2_checked (by omega) h2 hn
  by_cases h142 : n < 282
  · exact reject_of_witnesses witnessesFrom142_checked (by omega) h142 hn
  by_cases h282 : n < 422
  · exact reject_of_witnesses witnessesFrom282_checked (by omega) h282 hn
  exact reject_of_witnesses witnessesFrom422_checked (by omega) hn hn

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
