import TwinJacobsthal.TwinConstantTailBounds

namespace TwinJacobsthal

/-- A fixed sufficient bound below the certificate cutoff; exhaustive trial division otherwise. -/
def twinTrialBound (n : ℕ) : ℕ := if n<40000 then 200 else n

/-- Boolean trial division, skipping one and divisors at least the candidate. -/
def twinPrimeCheck (n : ℕ) : Bool :=
  decide (3≤n) && (List.range (twinTrialBound n)).all
    (fun d => decide (d<2 ∨ n≤d ∨ ¬d∣n))

/-- Directed integer rounding; no floating-point arithmetic enters the checker. -/
def twinRoundedStep (n : ℕ) (B : ℕ×ℕ) : ℕ×ℕ :=
  if twinPrimeCheck n then
    (B.1*(n*(n-2))/((n-1)^2), B.2*(n*(n-2))/((n-1)^2)+1) else B

def twinRoundedRun (n : ℕ) : ℕ → ℕ×ℕ → ℕ×ℕ
  | 0, B => B
  | k+1, B => twinRoundedRun (n+1) k (twinRoundedStep n B)

noncomputable section

def TwinProductBracket (Q n : ℕ) (B : ℕ×ℕ) : Prop :=
  (B.1:ℝ)≤(Q:ℝ)*twinPrimePartialProduct n ∧ (Q:ℝ)*twinPrimePartialProduct n≤(B.2:ℝ)

theorem nat_div_real_bounds (a d : ℕ) (hd : 0<d) :
    ((a/d:ℕ):ℝ)≤(a:ℝ)/(d:ℝ) ∧ (a:ℝ)/(d:ℝ)≤((a/d+1:ℕ):ℝ) := by
  have hdr : (0:ℝ)<d := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ hdr).mpr
    exact_mod_cast Nat.div_mul_le_self a d
  · apply (div_le_iff₀ hdr).mpr
    have h := (Nat.lt_mul_div_succ a hd).le
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm] using
      (show (a:ℝ)≤((d*(a/d+1):ℕ):ℝ) by exact_mod_cast h)

theorem twinPrimePartialProduct_succ (n : ℕ) :
    twinPrimePartialProduct (n+1)=twinPrimePartialProduct n*twinPrimeFactorNat n := by
  unfold twinPrimePartialProduct
  exact Finset.prod_range_succ _ _

theorem twinPrimeFactorNat_ratio {n : ℕ} (h : n.Prime ∧ 3≤n) :
    twinPrimeFactorNat n=((n*(n-2):ℕ):ℝ)/(((n-1)^2:ℕ):ℝ) := by
  have hn : (3:ℝ)≤n := by exact_mod_cast h.2
  rw [twinPrimeFactorNat, if_pos h, twinLocalFactor_eq_ratio (by linarith)]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show 2≤n by omega),
    Nat.cast_sub (show 1≤n by omega), Nat.cast_ofNat, Nat.cast_one]

theorem twinTrialBound_sqrt (n : ℕ) : n.sqrt<twinTrialBound n := by
  unfold twinTrialBound
  split_ifs with h
  · exact Nat.sqrt_lt.mpr (by norm_num; exact h)
  · exact Nat.sqrt_lt_self (by omega)

theorem twinPrimeCheck_iff (n : ℕ) : twinPrimeCheck n=true ↔ n.Prime ∧ 3≤n := by
  simp only [twinPrimeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  constructor
  · rintro ⟨h3,hall⟩
    refine ⟨Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩, h3⟩
    intro d hd2 hdtop
    have hd := hall d (lt_of_le_of_lt hdtop (twinTrialBound_sqrt n))
    have hdn : d<n := lt_of_le_of_lt hdtop (Nat.sqrt_lt_self (by omega))
    exact (hd.resolve_left (by omega)).resolve_left (by omega)
  · rintro ⟨hp,h3⟩
    refine ⟨h3, ?_⟩
    intro d hd
    by_cases h2 : d<2
    · exact Or.inl h2
    · right
      by_cases hdn : n≤d
      · exact Or.inl hdn
      · exact Or.inr (by
          intro hdvd
          rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega)

theorem twinRoundedStep_eq (n : ℕ) (B : ℕ×ℕ) :
    twinRoundedStep n B = if n.Prime ∧ 3≤n then
      (B.1*(n*(n-2))/((n-1)^2), B.2*(n*(n-2))/((n-1)^2)+1) else B := by
  simp only [twinRoundedStep, twinPrimeCheck_iff]

theorem twinRoundedStep_sound (Q n : ℕ) (B : ℕ×ℕ) (hB : TwinProductBracket Q n B) :
    TwinProductBracket Q (n+1) (twinRoundedStep n B) := by
  by_cases h : n.Prime ∧ 3≤n
  · have hn1 : 0<n-1 := by omega
    have hd : 0<(n-1)^2 := pow_pos hn1 _
    have hlo := nat_div_real_bounds (B.1*(n*(n-2))) ((n-1)^2) hd
    have hhi := nat_div_real_bounds (B.2*(n*(n-2))) ((n-1)^2) hd
    have hf := (twinPrimeFactorNat_pos n).le
    rcases hB with ⟨hBl,hBu⟩
    simp only [TwinProductBracket, twinRoundedStep_eq, if_pos h, Prod.fst, Prod.snd]
    constructor
    · calc
        _ ≤ ((B.1*(n*(n-2)):ℕ):ℝ)/(((n-1)^2:ℕ):ℝ) := hlo.1
        _ = (B.1:ℝ)*twinPrimeFactorNat n := by simp only [twinPrimeFactorNat_ratio h, Nat.cast_mul]; ring
        _ ≤ ((Q:ℝ)*twinPrimePartialProduct n)*twinPrimeFactorNat n := mul_le_mul_of_nonneg_right hBl hf
        _ = _ := by rw [twinPrimePartialProduct_succ]; ring
    · calc
        _ = ((Q:ℝ)*twinPrimePartialProduct n)*twinPrimeFactorNat n := by rw [twinPrimePartialProduct_succ]; ring
        _ ≤ (B.2:ℝ)*twinPrimeFactorNat n := mul_le_mul_of_nonneg_right hBu hf
        _ = ((B.2*(n*(n-2)):ℕ):ℝ)/(((n-1)^2:ℕ):ℝ) := by simp only [twinPrimeFactorNat_ratio h, Nat.cast_mul]; ring
        _ ≤ _ := hhi.2
  · simpa only [TwinProductBracket, twinRoundedStep_eq, if_neg h, twinPrimePartialProduct_succ,
      twinPrimeFactorNat, mul_one] using hB

theorem twinRoundedRun_sound (Q n k : ℕ) (B : ℕ×ℕ) (hB : TwinProductBracket Q n B) :
    TwinProductBracket Q (n+k) (twinRoundedRun n k B) := by
  induction k generalizing n B with
  | zero => simpa only [twinRoundedRun, Nat.add_zero] using hB
  | succ k ih =>
    simpa only [twinRoundedRun, Nat.add_assoc, Nat.add_comm 1 k] using
      ih (n+1) (twinRoundedStep n B) (twinRoundedStep_sound Q n B hB)

theorem twinProductBracket_initial (Q : ℕ) : TwinProductBracket Q 0 (Q,Q) := by
  simp [TwinProductBracket, twinPrimePartialProduct]

theorem twinProductBracket_divide {Q n : ℕ} {B : ℕ×ℕ} (hQ : 0<Q)
    (hB : TwinProductBracket Q n B) :
    (B.1:ℝ)/(Q:ℝ)≤twinPrimePartialProduct n ∧ twinPrimePartialProduct n≤(B.2:ℝ)/(Q:ℝ) := by
  have hQr : (0:ℝ)<Q := by exact_mod_cast hQ
  exact ⟨(div_le_iff₀ hQr).mpr (by simpa only [mul_comm] using hB.1),
    (le_div_iff₀ hQr).mpr (by simpa only [mul_comm] using hB.2)⟩

end
end TwinJacobsthal
