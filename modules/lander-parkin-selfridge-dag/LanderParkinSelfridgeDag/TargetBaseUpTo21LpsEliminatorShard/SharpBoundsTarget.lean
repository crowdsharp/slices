import LanderParkinSelfridgeDag.Specs
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Basic

open scoped Classical

namespace LanderParkinSelfridgeDag.TargetBaseUpTo21LpsEliminatorShard

open LanderParkinSelfridgeDag.Specs

private def residue (x : ℕ) : ℕ := if 7∣x then 0 else 1
private lemma residue_bound (x : ℕ) : residue x ≤ 1 := by unfold residue; split <;> decide
private lemma residue_zero (x : ℕ) : residue x = 0 ↔ 7∣x := by
  by_cases h : 7∣x <;> simp [residue,h]
private lemma residue_complement (x : ℕ) : residue x + (if 7∣x then 1 else 0) = 1 := by
  by_cases h : 7∣x <;> simp [residue,h]
private lemma sixth (x : ℕ) : x^6 ≡ residue x [MOD 7] := by
  change x^6 % 7 = residue x % 7
  rw [Nat.pow_mod, Nat.mod_eq_of_lt (show residue x < 7 by have := residue_bound x; omega)]
  simp only [residue,Nat.dvd_iff_mod_eq_zero]
  have hb : x%7 < 7 := Nat.mod_lt _ (by decide)
  generalize x%7 = u at hb ⊢
  interval_cases u <;> decide

private theorem mod7_4of5 : LanderParkinSelfridgeDag.Specs.Mod7FourOfFiveDivisibleEliminatorSpec := by

  intro a₁ a₂ a₃ a₄ a₅ b h
  have hsum := (((((sixth a₁).add (sixth a₂)).add (sixth a₃)).add (sixth a₄)).add (sixth a₅)).symm
  have hsum' := hsum.trans (h ▸ sixth b)
  change (residue a₁ + residue a₂ + residue a₃ + residue a₄ + residue a₅)%7 =
    residue b % 7 at hsum'
  have hge : residue a₁ + residue a₂ + residue a₃ + residue a₄ + residue a₅ < 7 := by
    have h₁ := residue_bound a₁
    have h₂ := residue_bound a₂
    have h₃ := residue_bound a₃
    have h₄ := residue_bound a₄
    have h₅ := residue_bound a₅
    omega
  rw [Nat.mod_eq_of_lt hge, Nat.mod_eq_of_lt (by have := residue_bound b; omega)] at hsum'
  constructor
  · intro hb
    have hz : residue b = 0 := by simp [residue,hb]
    rw [hz] at hsum'
    exact ⟨(residue_zero _).mp (by omega), (residue_zero _).mp (by omega),
      (residue_zero _).mp (by omega), (residue_zero _).mp (by omega),
      (residue_zero _).mp (by omega)⟩
  · intro hb
    have h₁ := residue_complement a₁
    have h₂ := residue_complement a₂
    have h₃ := residue_complement a₃
    have h₄ := residue_complement a₄
    have h₅ := residue_complement a₅
    have ho : residue b = 1 := by simp [residue,hb]
    omega



private def checkBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => checkBelow f n && f n

private theorem checkBelow_sound {f : ℕ → Bool} {m : ℕ} (h : checkBelow f m = true)
    {i : ℕ} (hi : i < m) : f i = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hh := Bool.and_eq_true_iff.mp h
    by_cases hlt : i < m
    · exact ih hh.1 hlt
    · have he : i = m := by omega
      simpa [he] using hh.2

private def checkBase (b : ℕ) : Bool :=
  checkBelow (fun k => checkBelow
    (fun i => !(4*7^6 + k*(14^6-7^6) + (i+1)^6 == b^6)) 20) 5

private theorem checks (b : ℕ) (hb : 1 ≤ b) (hb' : b ≤ 21) : checkBase b = true := by
  interval_cases b <;> rfl

private def countFourteen (x : ℕ) : ℕ := if x = 14 then 1 else 0

private theorem bit_le (x : ℕ) : countFourteen x ≤ 1 := by
  unfold countFourteen
  split <;> decide

private theorem base_power {x : ℕ} (hp : 1 ≤ x) (hb : x ≤ 20) (hd : 7 ∣ x) :
    x^6 = 7^6 + countFourteen x*(14^6-7^6) := by
  have h : x = 7 ∨ x = 14 := by omega
  rcases h with rfl|rfl <;> decide

private theorem four_multiples {a b c d e B : ℕ} (hB : 1 ≤ B) (hB' : B ≤ 21)
    (ha : 1 ≤ a ∧ a ≤ 20) (hb : 1 ≤ b ∧ b ≤ 20) (hc : 1 ≤ c ∧ c ≤ 20)
    (hd : 1 ≤ d ∧ d ≤ 20) (he : 1 ≤ e ∧ e ≤ 20)
    (ha7 : 7 ∣ a) (hb7 : 7 ∣ b) (hc7 : 7 ∣ c) (hd7 : 7 ∣ d)
    (h : a^6+b^6+c^6+d^6+e^6 = B^6) : False := by
  let k := countFourteen a + countFourteen b + countFourteen c + countFourteen d
  have hk : k < 5 := by
    dsimp [k]
    have ha' := bit_le a
    have hb' := bit_le b
    have hc' := bit_le c
    have hd' := bit_le d
    omega
  have test := checkBelow_sound (checkBelow_sound (checks B hB hB') hk)
    (show e-1 < 20 by omega)
  change (!(4*7^6+k*(14^6-7^6)+(e-1+1)^6 == B^6)) = true at test
  have he' : e-1+1 = e := by omega
  rw [he'] at test
  rw [base_power ha.1 ha.2 ha7,base_power hb.1 hb.2 hb7,
    base_power hc.1 hc.2 hc7,base_power hd.1 hd.2 hd7] at h
  have hEq : 4*7^6+k*(14^6-7^6)+e^6 = B^6 := by
    dsimp [k]
    norm_num at h ⊢
    omega
  rw [hEq] at test
  simp at test

theorem b_le21_lps_ok : LanderParkinSelfridgeDag.Specs.TargetBaseUpTo21LpsEliminatorShardSpec := by
  intro a b c d e B ha hb hc hd he hB hB' h
  have smaller (x y : ℕ) (hy : 1 ≤ y) (hxy : x^6+y^6 ≤ B^6) : x ≤ 20 := by
    have hlt : x < B := by
      by_contra! hx
      have hPow : B^6 ≤ x^6 := Nat.pow_le_pow_left hx 6
      have hyPow : 0 < y^6 := Nat.pow_pos (by omega)
      omega
    omega
  have ba : 1 ≤ a ∧ a ≤ 20 := ⟨ha,smaller a b hb (by omega)⟩
  have bb : 1 ≤ b ∧ b ≤ 20 := ⟨hb,smaller b a ha (by omega)⟩
  have bc : 1 ≤ c ∧ c ≤ 20 := ⟨hc,smaller c a ha (by omega)⟩
  have bd : 1 ≤ d ∧ d ≤ 20 := ⟨hd,smaller d a ha (by omega)⟩
  have be : 1 ≤ e ∧ e ≤ 20 := ⟨he,smaller e a ha (by omega)⟩
  obtain ⟨all, four⟩ := mod7_4of5 a b c d e B h
  by_cases h7 : 7 ∣ B
  · obtain ⟨da,db,dc,dd,_⟩ := all h7
    exact four_multiples hB hB' ba bb bc bd be da db dc dd h
  have hcount := four h7
  by_cases da : 7 ∣ a <;> by_cases db : 7 ∣ b <;> by_cases dc : 7 ∣ c <;>
    by_cases dd : 7 ∣ d <;> by_cases de : 7 ∣ e <;>
    simp [da,db,dc,dd,de] at hcount
  all_goals
    first
    | exact four_multiples hB hB' ba bb bc bd be da db dc dd (by omega)
    | exact four_multiples hB hB' be bb bc bd ba de db dc dd (by omega)
    | exact four_multiples hB hB' ba be bc bd bb da de dc dd (by omega)
    | exact four_multiples hB hB' ba bb be bd bc da db de dd (by omega)
    | exact four_multiples hB hB' ba bb bc be bd da db dc de (by omega)


end LanderParkinSelfridgeDag.TargetBaseUpTo21LpsEliminatorShard
