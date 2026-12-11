import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

namespace SharpBounds

/-- Exact Minimum Gap |2^a − 5^b| ≥ C Beyond the Unique Unit Solution |2² − 5¹| = 1 (`For all a, b >= 1 with (a, b) != (2, 1), |2^a - 5^b| >= C = 3`). -/
def target_pred (C : ℝ) : Prop :=
  (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (a, b) ≠ (2, 1) → C ≤ (|(2 : ℤ) ^ a - (5 : ℤ) ^ b| : ℝ)) ∧ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ (a, b) ≠ (2, 1) ∧ (|(2 : ℤ) ^ a - (5 : ℤ) ^ b| : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
private theorem splitSquare {u p n : ℕ} (hu : 2≤u) (hp : p.Prime) (he : u^2=p^n+1) :
    (∃ k, u-1=p^k) ∧ ∃ j, u+1=p^j := by
  have ht := Nat.sub_add_cancel (show 1≤u by omega)
  have hf : (u-1)*(u+1)=p^n := by nlinarith only [he,ht,congrArg (fun z : ℕ => z*u) ht]
  have h₁ : u-1∣p^n := ⟨u+1,hf.symm⟩
  have h₂ : u+1∣p^n := ⟨u-1,by simpa [mul_comm] using hf.symm⟩
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp h₁
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp h₂
  exact ⟨⟨k,hk⟩,⟨j,hj⟩⟩

private theorem fourDvd {k : ℕ} (hk : 2≤k) : 4∣2^k := Nat.pow_dvd_pow 2 hk

private theorem squareOverTwo {u a : ℕ} (hu : 2≤u) (h : u^2=2^a+1) : u≤3 := by
  obtain ⟨⟨k,hk⟩,⟨j,hj⟩⟩ := splitSquare hu (by decide : Nat.Prime 2) h
  by_contra! hbad
  have kn : 2≤k := by
    by_contra! hh
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> norm_num at hk <;> omega
  have jn : 2≤j := by
    by_contra! hh
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> norm_num at hj <;> omega
  have h₁ := fourDvd kn
  have h₂ := fourDvd jn
  omega

private theorem evenPow {p b : ℕ} (h : b%2=0) : (p^(b/2))^2=p^b := by
  rw [←pow_mul,show b/2*2=b by omega]
private theorem cycle5_8 (n : ℕ) : 5^n%8 = if n%2=0 then 1 else 5 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    rcases Nat.mod_two_eq_zero_or_one n with hn|hn
    · rw [if_pos hn,if_neg (by omega)] <;> decide
    · rw [if_neg (by omega),if_pos (by omega)] <;> decide
private theorem fiveModFour (b : ℕ) : 5^b%4=1 := by
  induction b with
  | zero => decide
  | succ b ih => rw [pow_succ,Nat.mul_mod,ih] <;> decide

private theorem twoFive {a b : ℕ} (ha : 1≤a) (hb : 1≤b) (h : 2^a=5^b+1 ∨ 5^b=2^a+1) :
    a=2 ∧ b=1 := by
  have low : 5^1≤5^b := Nat.pow_le_pow_right (by decide) hb
  rcases h with h|h
  · have hm := fiveModFour b
    have hk : 2≤a := by
      by_contra! bad
      have he : a=1 := by omega
      subst a
      omega
    have hd := fourDvd hk
    omega
  · by_cases hn : a≤2
    · rcases (show a=1 ∨ a=2 by omega) with rfl|rfl
      · omega
      · exact ⟨rfl,Nat.pow_right_injective (by decide : 2≤5) (show 5^b=5^1 by omega)⟩
    · have hd : 8∣2^a := Nat.pow_dvd_pow 2 (by omega : 3≤a)
      have hm := cycle5_8 b
      have he : b%2=0 := by split at hm <;> omega
      have hs : (5^(b/2))^2=2^a+1 := (evenPow he).trans h
      have lo : 5^1≤5^(b/2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hi := squareOverTwo (by omega) hs
      omega
private theorem residue5_2 (n : ℕ) : (5:ℤ)^n%2=1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ,Int.mul_emod,ih] <;> norm_num
private theorem base2 (n : ℕ) (hn : 1≤n) : (2:ℤ)^n%2=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  simp [pow_succ]

theorem target_bound : target_pred (3) := by
  constructor
  · intro a b ha hb hn
    have h2 := base2 a ha
    have h5 := residue5_2 b
    have bad : ¬(2^a=5^b+1 ∨ 5^b=2^a+1) := fun h => hn (Prod.ext (twoFive ha hb h).1 (twoFive ha hb h).2)
    have low : (3:ℤ) ≤ |(2:ℤ)^a-5^b| := by
      by_contra! small
      apply bad
      rcases le_total ((2:ℤ)^a) (5^b) with he|he
      · rw [abs_of_nonpos (sub_nonpos.mpr he)] at small
        right
        exact_mod_cast (show (5:ℤ)^b=2^a+1 by omega)
      · rw [abs_of_nonneg (sub_nonneg.mpr he)] at small
        left
        exact_mod_cast (show (2:ℤ)^a=5^b+1 by omega)
    exact_mod_cast low
  · exact ⟨1,1,by decide,by decide,by decide,by norm_num⟩
end SharpBounds

#print axioms SharpBounds.target_bound
