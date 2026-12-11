import Mathlib.Basic.Real.Basic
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
private def covered (a b : ℕ) : Prop :=
  -100 ≤ (2:ℤ)^a-3^b → (2:ℤ)^a-3^b ≤ 100 → (a,b) ∈ possibilities ((2:ℤ)^a-3^b)

private instance (a b : ℕ) : Decidable (covered a b) := by unfold covered; infer_instance

private theorem lowRows : ∀ a : Fin 10, ∀ b : Fin 15, covered (a.val+1) (b.val+1) := by decide +kernel
private theorem highRows : ∀ a : Fin 10, ∀ b : Fin 15, covered (a.val+11) (b.val+1) := by decide +kernel

private theorem row (a b : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 20) (hb : 1 ≤ b) (hb' : b ≤ 15) :
    covered a b := by
  let j : Fin 15 := ⟨b-1, by omega⟩
  have hj : j.val+1 = b := by dsimp [j]; omega
  by_cases h : a ≤ 10
  · let i : Fin 10 := ⟨a-1, by omega⟩
    have hi : i.val+1 = a := by dsimp [i]; omega
    simpa only [hi,hj] using lowRows i j
  · let i : Fin 10 := ⟨a-11, by omega⟩
    have hi : i.val+11 = a := by dsimp [i]; omega
    simpa only [hi,hj] using highRows i j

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
  exact row a b ha ha' hb hb' hc₁ hc₂

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
