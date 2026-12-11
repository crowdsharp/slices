import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

open Classical

namespace SharpBounds

/-- Stroeker–Tijdeman Multiplicity Cap max_{|c|≤100} #{(x, y) ∈ [1,20]×[1,15] : 2ˣ − 3ʸ = c} ≤ C (`max_{|c| <= 100} |{(x, y) in [1,20]x[1,15] : 2^x - 3^y = c}| <= C  (sharp max = 2 at c in {-1, 5, -13})`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ c : ℤ, -100 ≤ c ∧ c ≤ 100 → ((((Finset.Icc 1 20 ×ˢ Finset.Icc 1 15).filter (fun xy => (2 : ℤ) ^ xy.1 - (3 : ℤ) ^ xy.2 = c)).card : ℕ) : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
private def possibilities (c : ℤ) : Finset (ℕ × ℕ) :=
  if c=(-79) then {(1,4)} else
  if c=(-77) then {(2,4)} else
  if c=(-73) then {(3,4)} else
  if c=(-65) then {(4,4)} else
  if c=(-49) then {(5,4)} else
  if c=(-25) then {(1,3)} else
  if c=(-23) then {(2,3)} else
  if c=(-19) then {(3,3)} else
  if c=(-17) then {(6,4)} else
  if c=(-11) then {(4,3)} else
  if c=(-7) then {(1,2)} else
  if c=(-5) then {(2,2)} else
  if c=(-1) then {(1,1),(3,2)} else
  if c=(1) then {(2,1)} else
  if c=(5) then {(3,1),(5,3)} else
  if c=(7) then {(4,2)} else
  if c=(13) then {(4,1),(8,5)} else
  if c=(23) then {(5,2)} else
  if c=(29) then {(5,1)} else
  if c=(37) then {(6,3)} else
  if c=(47) then {(7,4)} else
  if c=(55) then {(6,2)} else
  if c=(61) then {(6,1)} else
  ∅
private theorem branch (P : Prop) [Decidable P] (s t : Finset (ℕ × ℕ))
    (hs : s.card≤2) (ht : t.card≤2) : (if P then s else t).card≤2 := by
  split <;> assumption
private theorem cap (c : ℤ) : (possibilities c).card≤2 := by
  unfold possibilities
  apply branch (c=(-79)) {(1,4)} _ (by decide)
  apply branch (c=(-77)) {(2,4)} _ (by decide)
  apply branch (c=(-73)) {(3,4)} _ (by decide)
  apply branch (c=(-65)) {(4,4)} _ (by decide)
  apply branch (c=(-49)) {(5,4)} _ (by decide)
  apply branch (c=(-25)) {(1,3)} _ (by decide)
  apply branch (c=(-23)) {(2,3)} _ (by decide)
  apply branch (c=(-19)) {(3,3)} _ (by decide)
  apply branch (c=(-17)) {(6,4)} _ (by decide)
  apply branch (c=(-11)) {(4,3)} _ (by decide)
  apply branch (c=(-7)) {(1,2)} _ (by decide)
  apply branch (c=(-5)) {(2,2)} _ (by decide)
  apply branch (c=(-1)) {(1,1),(3,2)} _ (by decide)
  apply branch (c=(1)) {(2,1)} _ (by decide)
  apply branch (c=(5)) {(3,1),(5,3)} _ (by decide)
  apply branch (c=(7)) {(4,2)} _ (by decide)
  apply branch (c=(13)) {(4,1),(8,5)} _ (by decide)
  apply branch (c=(23)) {(5,2)} _ (by decide)
  apply branch (c=(29)) {(5,1)} _ (by decide)
  apply branch (c=(37)) {(6,3)} _ (by decide)
  apply branch (c=(47)) {(7,4)} _ (by decide)
  apply branch (c=(55)) {(6,2)} _ (by decide)
  apply branch (c=(61)) {(6,1)} _ (by decide)
  decide
private theorem row1 (b : ℕ) (h₁ : 1≤b) (h₂ : b≤15)
    (h₃ : -100 ≤ (2:ℤ)^1-3^b) (h₄ : (2:ℤ)^1-3^b ≤ 100) :
    (1,b)∈possibilities ((2:ℤ)^1-3^b) := by
  interval_cases b <;> norm_num [possibilities] at *
private theorem row2 (b : ℕ) (h₁ : 1≤b) (h₂ : b≤15)
    (h₃ : -100 ≤ (2:ℤ)^2-3^b) (h₄ : (2:ℤ)^2-3^b ≤ 100) :
    (2,b)∈possibilities ((2:ℤ)^2-3^b) := by
  interval_cases b <;> norm_num [possibilities] at *
private theorem row3 (b : ℕ) (h₁ : 1≤b) (h₂ : b≤15)
    (h₃ : -100 ≤ (2:ℤ)^3-3^b) (h₄ : (2:ℤ)^3-3^b ≤ 100) :
    (3,b)∈possibilities ((2:ℤ)^3-3^b) := by
  interval_cases b <;> norm_num [possibilities] at *
private theorem row4 (b : ℕ) (h₁ : 1≤b) (h₂ : b≤15)
    (h₃ : -100 ≤ (2:ℤ)^4-3^b) (h₄ : (2:ℤ)^4-3^b ≤ 100) :
    (4,b)∈possibilities ((2:ℤ)^4-3^b) := by
  interval_cases b <;> norm_num [possibilities] at *
private theorem row5 (b : ℕ) (h₁ : 1≤b) (h₂ : b≤15)
    (h₃ : -100 ≤ (2:ℤ)^5-3^b) (h₄ : (2:ℤ)^5-3^b ≤ 100) :
    (5,b)∈possibilities ((2:ℤ)^5-3^b) := by
  interval_cases b <;> norm_num [possibilities] at *
private theorem row6 (b : ℕ) (h₁ : 1≤b) (h₂ : b≤15)
    (h₃ : -100 ≤ (2:ℤ)^6-3^b) (h₄ : (2:ℤ)^6-3^b ≤ 100) :
    (6,b)∈possibilities ((2:ℤ)^6-3^b) := by
  interval_cases b <;> norm_num [possibilities] at *
private theorem row7 (b : ℕ) (h₁ : 1≤b) (h₂ : b≤15)
    (h₃ : -100 ≤ (2:ℤ)^7-3^b) (h₄ : (2:ℤ)^7-3^b ≤ 100) :
    (7,b)∈possibilities ((2:ℤ)^7-3^b) := by
  interval_cases b <;> norm_num [possibilities] at *
private theorem row8 (b : ℕ) (h₁ : 1≤b) (h₂ : b≤15)
    (h₃ : -100 ≤ (2:ℤ)^8-3^b) (h₄ : (2:ℤ)^8-3^b ≤ 100) :
    (8,b)∈possibilities ((2:ℤ)^8-3^b) := by
  interval_cases b <;> norm_num [possibilities] at *
private theorem row9 (b : ℕ) (h₁ : 1≤b) (h₂ : b≤15)
    (h₃ : -100 ≤ (2:ℤ)^9-3^b) (h₄ : (2:ℤ)^9-3^b ≤ 100) :
    (9,b)∈possibilities ((2:ℤ)^9-3^b) := by
  interval_cases b <;> norm_num [possibilities] at *
private theorem row10 (b : ℕ) (h₁ : 1≤b) (h₂ : b≤15)
    (h₃ : -100 ≤ (2:ℤ)^10-3^b) (h₄ : (2:ℤ)^10-3^b ≤ 100) :
    (10,b)∈possibilities ((2:ℤ)^10-3^b) := by
  interval_cases b <;> norm_num [possibilities] at *
private theorem row11 (b : ℕ) (h₁ : 1≤b) (h₂ : b≤15)
    (h₃ : -100 ≤ (2:ℤ)^11-3^b) (h₄ : (2:ℤ)^11-3^b ≤ 100) :
    (11,b)∈possibilities ((2:ℤ)^11-3^b) := by
  interval_cases b <;> norm_num [possibilities] at *
private theorem row12 (b : ℕ) (h₁ : 1≤b) (h₂ : b≤15)
    (h₃ : -100 ≤ (2:ℤ)^12-3^b) (h₄ : (2:ℤ)^12-3^b ≤ 100) :
    (12,b)∈possibilities ((2:ℤ)^12-3^b) := by
  interval_cases b <;> norm_num [possibilities] at *
private theorem row13 (b : ℕ) (h₁ : 1≤b) (h₂ : b≤15)
    (h₃ : -100 ≤ (2:ℤ)^13-3^b) (h₄ : (2:ℤ)^13-3^b ≤ 100) :
    (13,b)∈possibilities ((2:ℤ)^13-3^b) := by
  interval_cases b <;> norm_num [possibilities] at *
private theorem row14 (b : ℕ) (h₁ : 1≤b) (h₂ : b≤15)
    (h₃ : -100 ≤ (2:ℤ)^14-3^b) (h₄ : (2:ℤ)^14-3^b ≤ 100) :
    (14,b)∈possibilities ((2:ℤ)^14-3^b) := by
  interval_cases b <;> norm_num [possibilities] at *
private theorem row15 (b : ℕ) (h₁ : 1≤b) (h₂ : b≤15)
    (h₃ : -100 ≤ (2:ℤ)^15-3^b) (h₄ : (2:ℤ)^15-3^b ≤ 100) :
    (15,b)∈possibilities ((2:ℤ)^15-3^b) := by
  interval_cases b <;> norm_num [possibilities] at *
private theorem row16 (b : ℕ) (h₁ : 1≤b) (h₂ : b≤15)
    (h₃ : -100 ≤ (2:ℤ)^16-3^b) (h₄ : (2:ℤ)^16-3^b ≤ 100) :
    (16,b)∈possibilities ((2:ℤ)^16-3^b) := by
  interval_cases b <;> norm_num [possibilities] at *
private theorem row17 (b : ℕ) (h₁ : 1≤b) (h₂ : b≤15)
    (h₃ : -100 ≤ (2:ℤ)^17-3^b) (h₄ : (2:ℤ)^17-3^b ≤ 100) :
    (17,b)∈possibilities ((2:ℤ)^17-3^b) := by
  interval_cases b <;> norm_num [possibilities] at *
private theorem row18 (b : ℕ) (h₁ : 1≤b) (h₂ : b≤15)
    (h₃ : -100 ≤ (2:ℤ)^18-3^b) (h₄ : (2:ℤ)^18-3^b ≤ 100) :
    (18,b)∈possibilities ((2:ℤ)^18-3^b) := by
  interval_cases b <;> norm_num [possibilities] at *
private theorem row19 (b : ℕ) (h₁ : 1≤b) (h₂ : b≤15)
    (h₃ : -100 ≤ (2:ℤ)^19-3^b) (h₄ : (2:ℤ)^19-3^b ≤ 100) :
    (19,b)∈possibilities ((2:ℤ)^19-3^b) := by
  interval_cases b <;> norm_num [possibilities] at *
private theorem row20 (b : ℕ) (h₁ : 1≤b) (h₂ : b≤15)
    (h₃ : -100 ≤ (2:ℤ)^20-3^b) (h₄ : (2:ℤ)^20-3^b ≤ 100) :
    (20,b)∈possibilities ((2:ℤ)^20-3^b) := by
  interval_cases b <;> norm_num [possibilities] at *

theorem target_bound : target_pred (2) := by
  intro c ⟨hc₁,hc₂⟩
  apply Nat.cast_le.mpr
  apply le_trans (Finset.card_le_card ?_) (cap c)
  rintro ⟨a,b⟩ h
  have ⟨hab,he⟩ := Finset.mem_filter.mp h
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  obtain ⟨ha,ha'⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hb,hb'⟩ := Finset.mem_Icc.mp hb
  change (2:ℤ)^a-3^b=c at he
  subst c
  interval_cases a
  · exact row1 b hb hb' hc₁ hc₂
  · exact row2 b hb hb' hc₁ hc₂
  · exact row3 b hb hb' hc₁ hc₂
  · exact row4 b hb hb' hc₁ hc₂
  · exact row5 b hb hb' hc₁ hc₂
  · exact row6 b hb hb' hc₁ hc₂
  · exact row7 b hb hb' hc₁ hc₂
  · exact row8 b hb hb' hc₁ hc₂
  · exact row9 b hb hb' hc₁ hc₂
  · exact row10 b hb hb' hc₁ hc₂
  · exact row11 b hb hb' hc₁ hc₂
  · exact row12 b hb hb' hc₁ hc₂
  · exact row13 b hb hb' hc₁ hc₂
  · exact row14 b hb hb' hc₁ hc₂
  · exact row15 b hb hb' hc₁ hc₂
  · exact row16 b hb hb' hc₁ hc₂
  · exact row17 b hb hb' hc₁ hc₂
  · exact row18 b hb hb' hc₁ hc₂
  · exact row19 b hb hb' hc₁ hc₂
  · exact row20 b hb hb' hc₁ hc₂

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
