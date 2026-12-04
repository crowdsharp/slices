import TwinJacobsthal.SieveProductEndpoints
import TwinJacobsthal.GPrimeLogRounding

namespace TwinJacobsthal.Pass96
noncomputable section

def Q : ℕ := 1000000000000
def Bracket (n : ℕ) (B : ℕ × ℕ) : Prop :=
  (B.1:ℝ) ≤ (Q:ℝ)*sieveVPartialProduct n ∧ (Q:ℝ)*sieveVPartialProduct n ≤ B.2

def step (n : ℕ) (B : ℕ × ℕ) : ℕ × ℕ :=
  if n.Prime ∧ 5 ≤ n then (B.1*(n-2)/n,B.2*(n-2)/n+1) else B

def run (n : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0,B => B
  | k+1,B => run (n+1) k (step n B)

theorem bracket_zero : Bracket 0 (Q,Q) := by simp [Bracket,sieveVPartialProduct]

theorem step_sound {n B} (h : Bracket n B) : Bracket (n+1) (step n B) := by
  have hs : sieveVPartialProduct (n+1) = sieveVPartialProduct n*sieveVFactorNat n := by
    simp [sieveVPartialProduct,Finset.prod_range_succ]
  unfold Bracket at *
  rw [hs, ← mul_assoc]
  by_cases hp : n.Prime ∧ 5 ≤ n
  · have hn : 2 ≤ n := by omega
    have hn' : (0:ℝ) < n := by exact_mod_cast hp.1.pos
    have he : sieveVFactorNat n = ((n-2:ℕ):ℝ)/(n:ℝ) := by
      rw [sieveVFactorNat,if_pos hp,Nat.cast_sub hn]
      push_cast
      field_simp
    have hLo := mul_le_mul_of_nonneg_right h.1 (sieveVFactorNat_pos n).le
    have hHi := mul_le_mul_of_nonneg_right h.2 (sieveVFactorNat_pos n).le
    simp only [he,mul_div_assoc'] at hLo hHi ⊢
    simp only [step,if_pos hp,Prod.fst,Prod.snd]
    constructor
    · apply le_trans _ hLo
      simpa only [Nat.cast_mul] using (nat_div_real_bounds (B.1*(n-2)) n hp.1.pos).1
    · apply le_trans hHi
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using (nat_div_real_bounds (B.2*(n-2)) n hp.1.pos).2
  · simpa [step,hp,sieveVFactorNat] using h

theorem run_sound (k : ℕ) {n B} (h : Bracket n B) : Bracket (n+k) (run n k B) := by
  induction k generalizing n B with
  | zero => simpa [run] using h
  | succ k ih =>
    simpa only [run,Nat.add_assoc,Nat.add_comm 1 k] using ih (step_sound h)

def VBand (z : ℝ) : Prop :=
  (2030790/1000000:ℝ) ≤ sieveVInclusive z*(Real.log z)^2 ∧
    sieveV z*(Real.log z)^2 ≤ (2518824/1000000:ℝ)

/-- A cell proof uses upper product at its left end and lower product beyond
its right end, so it handles all real cutoffs, even at prime jumps. -/
theorem cell {a b k j lo hi : ℕ} {A B : ℕ × ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hka : a ≤ 2^k) (hkb : b ≤ 2^j)
    (hA : Bracket a A) (hB : Bracket (b+1) B)
    (hlo : (lo:ℚ)/100000000 ≤ rationalLogLowerPrecise a k 20)
    (hhi : rationalLogUpperPrecise b j 20 ≤ (hi:ℚ)/100000000)
    (hleft : 2030790*Q*100000000^2 ≤ 1000000*B.1*lo^2)
    (hright : 1000000*A.2*hi^2 ≤ 2518824*Q*100000000^2)
    {z : ℝ} (hl : (a:ℝ) ≤ z) (hu : z ≤ b) : VBand z := by
  have hz : 0 < z := lt_of_lt_of_le (by exact_mod_cast ha) hl
  have hlogl : (lo:ℝ)/100000000 ≤ Real.log z := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hlo
    push_cast at h
    exact (h.trans (rationalLogLowerPrecise_le_log ha hka)).trans (Real.log_le_log (by exact_mod_cast ha) hl)
  have hlogu : Real.log z ≤ (hi:ℝ)/100000000 := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hhi
    push_cast at h
    exact ((Real.log_le_log hz hu).trans (log_le_rationalLogUpperPrecise (by omega : 0 < b) hkb)).trans h
  have hlog0 := Real.log_nonneg ((by exact_mod_cast (show 1 ≤ a by omega) : (1:ℝ) ≤ a).trans hl)
  have hn : ⌊z⌋₊ ≤ b := Nat.le_of_lt_succ ((Nat.floor_lt hz.le).mpr (by push_cast; linarith))
  have hm : a ≤ ⌈z⌉₊ := by exact_mod_cast hl.trans (Nat.le_ceil z)
  have hpL := sieveVPartialProduct_antitone (Nat.succ_le_succ hn)
  have hpH := sieveVPartialProduct_antitone hm
  have hQ : (0:ℝ)<Q := by norm_num [Q]
  have hvL : (B.1:ℝ)/Q ≤ sieveVInclusive z :=
    ((div_le_iff₀ hQ).mpr (by simpa only [mul_comm] using hB.1)).trans hpL
  have hvH : sieveV z ≤ (A.2:ℝ)/Q :=
    hpH.trans ((le_div_iff₀ hQ).mpr (by simpa only [mul_comm] using hA.2))
  have hcL : (2030790:ℝ)*Q*100000000^2 ≤ 1000000*B.1*lo^2 := by exact_mod_cast hleft
  have hcH : (1000000:ℝ)*A.2*hi^2 ≤ 2518824*Q*100000000^2 := by exact_mod_cast hright
  have hv0 : 0 ≤ sieveVInclusive z := (div_nonneg (Nat.cast_nonneg _) hQ.le).trans hvL
  unfold Q at *
  push_cast at *
  constructor
  · calc
      _ ≤ ((B.1:ℝ)/1000000000000)*((lo:ℝ)/100000000)^2 := by linarith only [hcL]
      _ ≤ _ := by gcongr
  · calc
      _ ≤ ((A.2:ℝ)/1000000000000)*((hi:ℝ)/100000000)^2 := by gcongr
      _ ≤ _ := by linarith only [hcH]

end
end TwinJacobsthal.Pass96
