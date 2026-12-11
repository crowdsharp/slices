/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/do/b38-double-wieferich-free-prime-horizon-500/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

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

private def factorTable : Array ℕ := #[
  0, 1, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 13, 2, 3,
  2, 17, 2, 19, 2, 3, 2, 23, 2, 5, 2, 3, 2, 29, 2, 31,
  2, 3, 2, 5, 2, 37, 2, 3, 2, 41, 2, 43, 2, 3, 2, 47,
  2, 7, 2, 3, 2, 53, 2, 5, 2, 3, 2, 59, 2, 61, 2, 3,
  2, 5, 2, 67, 2, 3, 2, 71, 2, 73, 2, 3, 2, 7, 2, 79,
  2, 3, 2, 83, 2, 5, 2, 3, 2, 89, 2, 7, 2, 3, 2, 5,
  2, 97, 2, 3, 2, 101, 2, 103, 2, 3, 2, 107, 2, 109, 2, 3,
  2, 113, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 127,
  2, 3, 2, 131, 2, 7, 2, 3, 2, 137, 2, 139, 2, 3, 2, 11,
  2, 5, 2, 3, 2, 149, 2, 151, 2, 3, 2, 5, 2, 157, 2, 3,
  2, 7, 2, 163, 2, 3, 2, 167, 2, 13, 2, 3, 2, 173, 2, 5,
  2, 3, 2, 179, 2, 181, 2, 3, 2, 5, 2, 11, 2, 3, 2, 191,
  2, 193, 2, 3, 2, 197, 2, 199, 2, 3, 2, 7, 2, 5, 2, 3,
  2, 11, 2, 211, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 223,
  2, 3, 2, 227, 2, 229, 2, 3, 2, 233, 2, 5, 2, 3, 2, 239,
  2, 241, 2, 3, 2, 5, 2, 13, 2, 3, 2, 251, 2, 11, 2, 3,
  2, 257, 2, 7, 2, 3, 2, 263, 2, 5, 2, 3, 2, 269, 2, 271,
  2, 3, 2, 5, 2, 277, 2, 3, 2, 281, 2, 283, 2, 3, 2, 7,
  2, 17, 2, 3, 2, 293, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3,
  2, 5, 2, 307, 2, 3, 2, 311, 2, 313, 2, 3, 2, 317, 2, 11,
  2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 331, 2, 3, 2, 5,
  2, 337, 2, 3, 2, 11, 2, 7, 2, 3, 2, 347, 2, 349, 2, 3,
  2, 353, 2, 5, 2, 3, 2, 359, 2, 19, 2, 3, 2, 5, 2, 367,
  2, 3, 2, 7, 2, 373, 2, 3, 2, 13, 2, 379, 2, 3, 2, 383,
  2, 5, 2, 3, 2, 389, 2, 17, 2, 3, 2, 5, 2, 397, 2, 3,
  2, 401, 2, 13, 2, 3, 2, 11, 2, 409, 2, 3, 2, 7, 2, 5,
  2, 3, 2, 419, 2, 421, 2, 3, 2, 5, 2, 7, 2, 3, 2, 431,
  2, 433, 2, 3, 2, 19, 2, 439, 2, 3, 2, 443, 2, 5, 2, 3,
  2, 449, 2, 11, 2, 3, 2, 5, 2, 457, 2, 3, 2, 461, 2, 463,
  2, 3, 2, 467, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 479,
  2, 13, 2, 3, 2, 5, 2, 487, 2, 3, 2, 491, 2, 17, 2, 3,
  2, 7, 2, 499, 2
]

private def factorOK (n : ℕ) : Bool :=
  if n < 3 then true else
    let d := factorTable[n]!
    decide (2 ≤ d ∧ n % d = 0) && (d != n || primeCandidates.contains n)

set_option maxRecDepth 4096 in
private theorem factors_valid : (List.range 501).all factorOK = true := by
  decide +kernel

private theorem prime_mem (n : ℕ) (hn : 3 ≤ n) (hu : n ≤ 500) (hp : Nat.Prime n) :
    n ∈ primeCandidates := by
  have h := List.all_eq_true.mp factors_valid n (List.mem_range.mpr (by omega))
  unfold factorOK at h
  rw [ite_eq_right (by omega : ¬ n < 3)] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hd,h'⟩ := h
  obtain ⟨hd₀,hd₁⟩ := (of_decide_eq_true hd : 2 ≤ factorTable[n]! ∧ n % factorTable[n]! = 0)
  have he : factorTable[n]! = n := by
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd₁) with h | h
    · omega
    · exact h
  have hmem : primeCandidates.contains n = true := by simpa [he] using h'
  exact List.contains_iff_mem.mp hmem

private def works (p q : ℕ) : Bool :=
  decide (p < q → ¬ (p ^ (q-1) % (q^2) = 1 ∧ q ^ (p-1) % (p^2) = 1))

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
  have hcell := List.all_eq_true.mp hrow q hm'
  exact (of_decide_eq_true hcell : p < q →
    ¬ (p ^ (q-1) % (q^2) = 1 ∧ q ^ (p-1) % (p^2) = 1)) hpq

#print axioms target_bound

end SharpBounds
