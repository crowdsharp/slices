/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/do/b38-double-wieferich-free-prime-horizon-500/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Primality.Lucas

namespace SharpBounds

/-- Double-Wieferich-Free Prime Horizon: No Odd Primes 3 ≤ p < q ≤ C Satisfy p^{q−1} ≡ 1 (q²) and q^{p−1} ≡ 1 (p²) (`forall 3 <= p < q <= C odd primes, not (p^(q-1) == 1 mod q^2 and q^(p-1) == 1 mod p^2)  (verified to 500)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p q : ℕ, 3 ≤ p ∧ p < q ∧ (q : ℝ) ≤ C + 0 * (q : ℝ) ∧ q ≤ 500 ∧ Nat.Prime p ∧ Nat.Prime q → ¬ (p ^ (q - 1) % (q ^ 2) = 1 ∧ q ^ (p - 1) % (p ^ 2) = 1)

private def primeCandidates : List ℕ := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
  43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
  101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
  163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
  229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
  293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
  373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439,
  443, 449, 457, 461, 463, 467, 479, 487, 491, 499
]

-- Bounded trial division reused from b35-sum-first-100-primes-exact-24133.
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

private def primeTest (r p : ℕ) : Bool :=
  decide (2 ≤ p) && noDivisor p (r - 2) 2

private theorem primeTest_iff {r p : ℕ} (hpr : p < r * r) : primeTest r p = true ↔ Nat.Prime p := by
  rw [primeTest, Bool.and_eq_true, decide_eq_true_eq, noDivisor_spec, Nat.prime_def_le_sqrt]
  refine and_congr_right fun _ => ?_
  have hs := Nat.sqrt_lt.mpr hpr
  exact ⟨fun h d hd hsd => h d hd (by omega) hsd,
    fun h d hd _ hsd => h d hd hsd⟩

set_option maxRecDepth 4096 in
private theorem candidates_exact :
    ((List.range' 3 498).filter (primeTest 23)) = primeCandidates := rfl

private theorem prime_mem (n : ℕ) (hn : 3 ≤ n) (hu : n ≤ 500) (hp : Nat.Prime n) :
    n ∈ primeCandidates := by
  rw [← candidates_exact, List.mem_filter, List.mem_range'_1]
  exact ⟨⟨hn, by omega⟩, (primeTest_iff (show n < 23 * 23 by omega)).mpr hp⟩

private def works (p q : ℕ) : Bool :=
  decide (p < q → ¬ (Nat.powMod p (q-1) (q^2) = 1 ∧ Nat.powMod q (p-1) (p^2) = 1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem residues_verified :
    primeCandidates.all (fun p => primeCandidates.all (works p)) = true := by
  decide +kernel

theorem target_bound : target_pred 500 := by
  intro p q h
  rcases h with ⟨hp,hpq,_,hq,hP,hQ⟩
  have hm := prime_mem p hp (by omega) hP
  have hm' := prime_mem q (by omega) hq hQ
  have hrow := List.all_eq_true.mp residues_verified p hm
  have hcell := of_decide_eq_true (List.all_eq_true.mp hrow q hm')
  simpa only [Nat.powMod_def] using hcell hpq

#print axioms target_bound

end SharpBounds
