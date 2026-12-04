import TwinJacobsthal.Pass96VCells

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def trialPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443]

private theorem small_prime_in_table : ∀ a : Fin 448, a.val.Prime → a.val ∈ trialPrimes := by
  decide +kernel

def eligible (n : ℕ) : Bool :=
  if n ≤ 200000 then decide (5 ≤ n) && trialPrimes.all (fun p => n == p || n % p != 0)
  else decide (n.Prime ∧ 5 ≤ n)

theorem eligible_iff (n : ℕ) : eligible n = true ↔ n.Prime ∧ 5 ≤ n := by
  unfold eligible
  split_ifs with hn
  · simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,
      bne_iff_ne]
    constructor
    · rintro ⟨h5,ht⟩
      refine ⟨?_,h5⟩
      by_contra h
      have hd := Nat.minFac_sq_le_self (by omega : 0 < n) h
      have hlt : n.minFac < 448 := by
        by_contra! hg
        have := Nat.pow_le_pow_left hg 2
        omega
      have hp := Nat.minFac_prime (by omega : n ≠ 1)
      have hv := ht _ (small_prime_in_table ⟨_,hlt⟩ hp)
      rcases hv with he | he
      · exact h (he.symm ▸ hp)
      · exact he (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
    · rintro ⟨hp,h5⟩
      refine ⟨h5,?_⟩
      intro d hd
      have hd2 : 2 ≤ d := by
        have ht : ∀ d ∈ trialPrimes, 2 ≤ d := by decide +kernel
        exact ht d hd
      by_cases he : n=d
      · exact Or.inl he
      · refine Or.inr ?_
        intro hm
        have hh := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm)
        omega
  · simp

def stepFast (n : ℕ) (B : ℕ × ℕ) : ℕ × ℕ :=
  if eligible n then (B.1*(n-2)/n,B.2*(n-2)/n+1) else B

def runFast (n : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0,B => B
  | k+1,B => runFast (n+1) k (stepFast n B)

theorem runFast_eq (n k : ℕ) (B : ℕ × ℕ) : runFast n k B = run n k B := by
  induction k generalizing n B with
  | zero => rfl
  | succ k ih => simp only [runFast,run,ih,stepFast,step,eligible_iff]

end TwinJacobsthal.Pass96
