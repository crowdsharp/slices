import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Levi ben Gerson (1343) — the only positive integer solutions to
    `|2^x - 3^y| = 1` are `(1, 1)`, `(2, 1)`, and `(3, 2)` (`C = 1`). -/
def B24PillaiHerschfeld2x3yBound (C : ℝ) : Prop :=
  C = 1 ∧ ∀ x y : ℕ, 1 ≤ x → 1 ≤ y →
    ((2 : ℤ) ^ x - (3 : ℤ) ^ y = 1 ∨ (3 : ℤ) ^ y - (2 : ℤ) ^ x = 1) →
    (x = 1 ∧ y = 1) ∨ (x = 2 ∧ y = 1) ∨ (x = 3 ∧ y = 2)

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
private theorem cycle2_3 (n : ℕ) : 2^n%3 = if n%2=0 then 1 else 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    rcases Nat.mod_two_eq_zero_or_one n with hn|hn
    · rw [if_pos hn,if_neg (by omega)] <;> decide
    · rw [if_neg (by omega),if_pos (by omega)] <;> decide
private theorem cycle3_4 (n : ℕ) : 3^n%4 = if n%2=0 then 1 else 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    rcases Nat.mod_two_eq_zero_or_one n with hn|hn
    · rw [if_pos hn,if_neg (by omega)] <;> decide
    · rw [if_neg (by omega),if_pos (by omega)] <;> decide
private theorem squareOverThree {u b : ℕ} (hu : 2≤u) (h : u^2=3^b+1) : u≤2 := by
  obtain ⟨⟨k,hk⟩,⟨j,hj⟩⟩ := splitSquare hu (by decide : Nat.Prime 3) h
  by_contra! hbad
  have kn : 1≤k := by
    by_contra! t
    have hz : k=0 := by omega
    rw [hz,pow_zero] at hk
    omega
  have jn : 1≤j := by
    by_contra! t
    have hz : j=0 := by omega
    rw [hz,pow_zero] at hj
    omega
  have ha : 3∣3^k := Nat.pow_dvd_pow 3 kn
  have hb : 3∣3^j := Nat.pow_dvd_pow 3 jn
  omega
private theorem levi {a b : ℕ} (ha : 1≤a) (hb : 1≤b) (h : 2^a=3^b+1 ∨ 3^b=2^a+1) :
    (a=1 ∧ b=1) ∨ (a=2 ∧ b=1) ∨ (a=3 ∧ b=2) := by
  rcases h with h|h
  · have dd : 3∣3^b := Nat.pow_dvd_pow 3 hb
    have hm := cycle2_3 a
    have he : a%2=0 := by split at hm <;> omega
    have hs : (2^(a/2))^2=3^b+1 := (evenPow he).trans h
    have hk : 1≤a/2 := by omega
    have hlo : 2^1 ≤ 2^(a/2) := Nat.pow_le_pow_right (by decide) hk
    have hi := squareOverThree hlo hs
    have hv : 2^(a/2)=2^1 := Nat.le_antisymm hi hlo
    have hm' := Nat.pow_right_injective (by decide : 2≤2) hv
    have ha' : a=2 := by omega
    subst a
    have hb' : 3^b=3^1 := by omega
    exact Or.inr (Or.inl ⟨rfl,Nat.pow_right_injective (by decide : 2≤3) hb'⟩)
  · by_cases he : b%2=0
    · have hs : (3^(b/2))^2=2^a+1 := (evenPow he).trans h
      have hlo : 3^1≤3^(b/2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hi := squareOverTwo (by omega) hs
      have hv : 3^(b/2)=3^1 := Nat.le_antisymm hi hlo
      have hh := Nat.pow_right_injective (by decide : 2≤3) hv
      have hb' : b=2 := by omega
      subst b
      have ha' : 2^a=2^3 := by omega
      exact Or.inr (Or.inr ⟨Nat.pow_right_injective (by decide : 2≤2) ha',rfl⟩)
    · have hm := cycle3_4 b
      rw [if_neg he] at hm
      have ha' : a=1 := by
        by_contra! hh
        have hd := fourDvd (by omega : 2≤a)
        omega
      subst a
      have hb' : 3^b=3^1 := by omega
      exact Or.inl ⟨rfl,Nat.pow_right_injective (by decide : 2≤3) hb'⟩

theorem target_bound : B24PillaiHerschfeld2x3yBound (1) := by
  refine ⟨rfl,?_⟩
  intro a b ha hb hh
  apply levi ha hb
  rcases hh with h|h
  · left
    exact_mod_cast (show (2:ℤ)^a=3^b+1 by omega)
  · right
    exact_mod_cast (show (3:ℤ)^b=2^a+1 by omega)
end SharpBounds

#print axioms SharpBounds.target_bound
