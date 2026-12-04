import Pass110.PrimeTest
namespace Subcubic.Pass111

private def stripes (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 2^p * stripes p k + 1

private theorem stripe_formula (p k : ℕ) (hp : 0 < p) :
    (2^p-1)*stripes p k + 1 = 2^(p*k) := by
  have h2 : 1 ≤ 2^p := (Nat.one_lt_two_pow hp.ne').le
  induction k with
  | zero => simp [stripes]
  | succ k ih =>
    rw [stripes,Nat.mul_succ p k,pow_add]
    have h := congrArg (fun x : ℕ => x*2^p) ih
    dsimp at h
    nlinarith [Nat.sub_add_cancel h2]

private theorem stripe_bits (p k i : ℕ) (hp : 0 < p) :
    (stripes p k).testBit i = true ↔ ∃ t < k, i = p*t := by
  induction k generalizing i with
  | zero => simp [stripes]
  | succ k ih =>
    rw [stripes,Nat.two_pow_add_eq_or_of_lt (Nat.one_lt_two_pow hp.ne') _,Nat.testBit_or,
      Bool.or_eq_true,Nat.testBit_two_pow_mul,Bool.and_eq_true,decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero,ih]
    constructor
    · rintro (⟨h, t, ht, he⟩|rfl)
      · refine ⟨t+1,by omega,?_⟩
        rw [Nat.mul_succ]; omega
      · exact ⟨0,by omega,by simp⟩
    · rintro ⟨t,ht,rfl⟩
      cases t with
      | zero => simp
      | succ t =>
        left
        rw [Nat.mul_succ]
        exact ⟨by omega,t,by omega,by omega⟩

/-- A word whose bit i is set when p divides a+i, for i below the supplied width. -/
def strikeMask (a w p : ℕ) : ℕ :=
  ((2^(p*((w+p)/p+1))-1)/(2^p-1)) >>> (a%p)

theorem strike_bits {a w p i : ℕ} (hp : 0 < p) (hi : i < w) :
    (strikeMask a w p).testBit i = true ↔ p ∣ a+i := by
  let k := (w+p)/p+1
  have hden : 0 < 2^p-1 := by have := Nat.one_lt_two_pow hp.ne'; omega
  have heq : (2^(p*k)-1)/(2^p-1) = stripes p k := by
    rw [← stripe_formula p k hp,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hden]
  change (((2^(p*k)-1)/(2^p-1)) >>> (a%p)).testBit i = true ↔ _
  rw [heq,Nat.testBit_shiftRight,stripe_bits p k _ hp]
  have hmod := Nat.mod_lt a hp
  have hx : a%p+i < p*k := (show a%p+i ≤ w+p by omega).trans_lt (Nat.lt_mul_div_succ _ hp)
  have hd : p ∣ a%p+i ↔ p ∣ a+i := by
    simp only [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mod_mod]
  rw [← hd]
  constructor
  · rintro ⟨t,_,h⟩; exact ⟨t,h⟩
  · rintro ⟨t,ht⟩
    exact ⟨t,lt_of_not_ge (fun h => (not_le_of_gt hx) (ht ▸ Nat.mul_le_mul_left p h)),ht⟩

end Subcubic.Pass111
