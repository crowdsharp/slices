import TwinJacobsthal.GFiniteSumChecker

open scoped BigOperators
namespace TwinJacobsthal

/-- The complete small-prime divisor table needed below 65536. -/
def gSmallTrialPrimes : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,
   97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,
   191,193,197,199,211,223,227,229,233,239,241,251]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gSmallTrialPrimes_complete_check :
    ∀ n∈Finset.range 257,n=2 ∨ twinPrimeCheck n=true → n∈gSmallTrialPrimes := by
  decide +kernel

/-- A bounded test uses prime divisors only; its soundness is proved below. -/
def gFastPrimeCheck (n : ℕ) : Bool :=
  decide (5≤n ∧ n<65536) &&
    gSmallTrialPrimes.all (fun p => decide (n=p ∨ n%p≠0))

def gFactorRowCheck (n : ℕ) (factors : List ℕ) : Bool :=
  if n.Coprime 6 then decide (factors.prod=n) && factors.all gFastPrimeCheck else true

def gFactorRowTerm (n : ℕ) (factors : List ℕ) : ℚ :=
  if n.Coprime 6 ∧ factors.Nodup then
    ∏ p∈factors.toFinset,2/((p:ℚ)-2) else 0

/-- Reject invalid factors, otherwise perform directed rounding in a single pass. -/
def gFactorRowsRun (n : ℕ) : List (List ℕ) → ℤ×ℤ → Option (ℤ×ℤ)
  | [], B => some B
  | factors::rows, B =>
    if gFactorRowCheck n factors then
      let v := ⌊(1000000000000:ℚ)*gFactorRowTerm n factors⌋
      gFactorRowsRun (n+1) rows (B.1+v,B.2+v+1)
    else none

noncomputable section

theorem gSmallTrialPrimes_complete {n : ℕ} (hn : n.Prime) (hN : n<257) :
    n∈gSmallTrialPrimes := by
  apply gSmallTrialPrimes_complete_check n (Finset.mem_range.mpr hN)
  by_cases h2 : n=2
  · exact Or.inl h2
  · exact Or.inr ((twinPrimeCheck_iff n).mpr ⟨hn,by have := hn.two_le; omega⟩)

theorem gFastPrimeCheck_sound {n : ℕ} (h : gFastPrimeCheck n=true) : n.Prime := by
  simp only [gFastPrimeCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  by_contra hn
  have hn1 : n≠1 := by omega
  have hp := Nat.minFac_prime hn1
  have hs := Nat.minFac_sq_le_self (by omega : 0<n) hn
  have hm : n.minFac<257 := by nlinarith
  have ht := h.2 n.minFac (gSmallTrialPrimes_complete hp hm)
  rcases ht with he | he
  · exact hn (he.symm ▸ hp)
  · exact he (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

/-- An explicitly supplied prime factor list identifies the actual squarefree summand. -/
theorem gFactorRowTerm_cast_eq {n : ℕ} {factors : List ℕ}
    (hc : gFactorRowCheck n factors=true) :
    (gFactorRowTerm n factors:ℝ)=gContourArithmetic n := by
  by_cases h6 : n.Coprime 6
  · have hn0 : n≠0 := by intro h; subst n; norm_num at h6
    have hcheck : factors.prod=n ∧ ∀ p∈factors,gFastPrimeCheck p=true := by
      simpa only [gFactorRowCheck,if_pos h6,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using hc
    have hp := Nat.primeFactorsList_unique hcheck.1
      (fun p hp => gFastPrimeCheck_sound (hcheck.2 p hp))
    have hs : Squarefree n ↔ factors.Nodup :=
      (Nat.squarefree_iff_nodup_primeFactorsList hn0).trans hp.nodup_iff.symm
    have hf : factors.toFinset=n.primeFactors := List.toFinset_eq_of_perm _ _ hp
    rw [gContourArithmetic_apply]
    by_cases hn : factors.Nodup
    · simp only [gFactorRowTerm,if_pos (And.intro h6 hn),if_pos (And.intro h6 (hs.mpr hn)),
        Rat.cast_prod,Rat.cast_div,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_natCast,hf]
    · simp [gFactorRowTerm,h6,hn,show ¬Squarefree n from fun h => hn (hs.mp h)]
  · simp [gFactorRowTerm,gContourArithmetic_apply,h6]

theorem gFactorRowsRun_sound {rows : List (List ℕ)} {n : ℕ} {B C : ℤ×ℤ}
    (hB : RationalSumBracket gContourArithmetic n B)
    (hc : gFactorRowsRun n rows B=some C) :
    RationalSumBracket gContourArithmetic (n+rows.length) C := by
  induction rows generalizing n B with
  | nil =>
    have he : B=C := by simpa [gFactorRowsRun] using hc
    subst C
    simpa using hB
  | cons factors rows ih =>
    simp only [gFactorRowsRun] at hc
    split_ifs at hc with hf
    · have ht := gFactorRowTerm_cast_eq hf
      have hb := roundedRationalSumStep_sound_at gContourArithmetic
        (fun _ => gFactorRowTerm n factors) (fun _ => gFactorRowTerm n factors)
        n B ⟨ht.le,ht.ge⟩ hB
      have hr := ih hb hc
      simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1 rows.length] using hr

end
end TwinJacobsthal
