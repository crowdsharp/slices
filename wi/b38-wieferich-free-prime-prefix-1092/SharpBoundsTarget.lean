import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Certified Wieferich-Free Prime Prefix: Every Odd Prime 3 ≤ p ≤ C Satisfies 2^{p−1} ≢ 1 (mod p²) (`forall 3 <= p <= C prime, 2^(p-1) % p^2 != 1  (sharp ceiling = 1092, before Meissner's 1093)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : ℕ, 3 ≤ p ∧ (p : ℝ) ≤ C + 0 * (p : ℝ) ∧ Nat.Prime p → 2 ^ (p - 1) % (p ^ 2) ≠ 1

end SharpBounds

namespace SharpBounds
set_option maxHeartbeats 1600000 in
private theorem range3 : ∀ i : Fin 48, Nat.Prime (3+i.val) → 2 ^ ((3+i.val) - 1) % ((3+i.val) ^ 2) ≠ 1 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range51 : ∀ i : Fin 48, Nat.Prime (51+i.val) → 2 ^ ((51+i.val) - 1) % ((51+i.val) ^ 2) ≠ 1 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range99 : ∀ i : Fin 48, Nat.Prime (99+i.val) → 2 ^ ((99+i.val) - 1) % ((99+i.val) ^ 2) ≠ 1 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range147 : ∀ i : Fin 48, Nat.Prime (147+i.val) → 2 ^ ((147+i.val) - 1) % ((147+i.val) ^ 2) ≠ 1 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range195 : ∀ i : Fin 48, Nat.Prime (195+i.val) → 2 ^ ((195+i.val) - 1) % ((195+i.val) ^ 2) ≠ 1 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range243 : ∀ i : Fin 48, Nat.Prime (243+i.val) → 2 ^ ((243+i.val) - 1) % ((243+i.val) ^ 2) ≠ 1 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range291 : ∀ i : Fin 48, Nat.Prime (291+i.val) → 2 ^ ((291+i.val) - 1) % ((291+i.val) ^ 2) ≠ 1 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range339 : ∀ i : Fin 48, Nat.Prime (339+i.val) → 2 ^ ((339+i.val) - 1) % ((339+i.val) ^ 2) ≠ 1 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range387 : ∀ i : Fin 48, Nat.Prime (387+i.val) → 2 ^ ((387+i.val) - 1) % ((387+i.val) ^ 2) ≠ 1 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range435 : ∀ i : Fin 48, Nat.Prime (435+i.val) → 2 ^ ((435+i.val) - 1) % ((435+i.val) ^ 2) ≠ 1 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range483 : ∀ i : Fin 48, Nat.Prime (483+i.val) → 2 ^ ((483+i.val) - 1) % ((483+i.val) ^ 2) ≠ 1 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range531 : ∀ i : Fin 48, Nat.Prime (531+i.val) → 2 ^ ((531+i.val) - 1) % ((531+i.val) ^ 2) ≠ 1 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range579 : ∀ i : Fin 48, Nat.Prime (579+i.val) → 2 ^ ((579+i.val) - 1) % ((579+i.val) ^ 2) ≠ 1 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range627 : ∀ i : Fin 48, Nat.Prime (627+i.val) → 2 ^ ((627+i.val) - 1) % ((627+i.val) ^ 2) ≠ 1 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range675 : ∀ i : Fin 48, Nat.Prime (675+i.val) → 2 ^ ((675+i.val) - 1) % ((675+i.val) ^ 2) ≠ 1 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range723 : ∀ i : Fin 48, Nat.Prime (723+i.val) → 2 ^ ((723+i.val) - 1) % ((723+i.val) ^ 2) ≠ 1 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range771 : ∀ i : Fin 48, Nat.Prime (771+i.val) → 2 ^ ((771+i.val) - 1) % ((771+i.val) ^ 2) ≠ 1 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range819 : ∀ i : Fin 48, Nat.Prime (819+i.val) → 2 ^ ((819+i.val) - 1) % ((819+i.val) ^ 2) ≠ 1 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range867 : ∀ i : Fin 48, Nat.Prime (867+i.val) → 2 ^ ((867+i.val) - 1) % ((867+i.val) ^ 2) ≠ 1 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range915 : ∀ i : Fin 48, Nat.Prime (915+i.val) → 2 ^ ((915+i.val) - 1) % ((915+i.val) ^ 2) ≠ 1 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range963 : ∀ i : Fin 48, Nat.Prime (963+i.val) → 2 ^ ((963+i.val) - 1) % ((963+i.val) ^ 2) ≠ 1 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range1011 : ∀ i : Fin 48, Nat.Prime (1011+i.val) → 2 ^ ((1011+i.val) - 1) % ((1011+i.val) ^ 2) ≠ 1 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range1059 : ∀ i : Fin 34, Nat.Prime (1059+i.val) → 2 ^ ((1059+i.val) - 1) % ((1059+i.val) ^ 2) ≠ 1 := by
  decide +kernel


private theorem block3 (p : ℕ) (hl : 3 ≤ p) (hu : p ≤ 386) :
    Nat.Prime p → 2 ^ (p - 1) % (p ^ 2) ≠ 1 := by
  by_cases h : p ≤ 50
  · skip
    have hh := range3 ⟨p-3, by omega⟩
    change Nat.Prime (3 + (p-3)) → 2 ^ ((3 + (p-3)) - 1) % ((3 + (p-3)) ^ 2) ≠ 1 at hh
    have he : 3+(p-3)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 98
  · skip
    have hh := range51 ⟨p-51, by omega⟩
    change Nat.Prime (51 + (p-51)) → 2 ^ ((51 + (p-51)) - 1) % ((51 + (p-51)) ^ 2) ≠ 1 at hh
    have he : 51+(p-51)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 146
  · skip
    have hh := range99 ⟨p-99, by omega⟩
    change Nat.Prime (99 + (p-99)) → 2 ^ ((99 + (p-99)) - 1) % ((99 + (p-99)) ^ 2) ≠ 1 at hh
    have he : 99+(p-99)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 194
  · skip
    have hh := range147 ⟨p-147, by omega⟩
    change Nat.Prime (147 + (p-147)) → 2 ^ ((147 + (p-147)) - 1) % ((147 + (p-147)) ^ 2) ≠ 1 at hh
    have he : 147+(p-147)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 242
  · skip
    have hh := range195 ⟨p-195, by omega⟩
    change Nat.Prime (195 + (p-195)) → 2 ^ ((195 + (p-195)) - 1) % ((195 + (p-195)) ^ 2) ≠ 1 at hh
    have he : 195+(p-195)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 290
  · skip
    have hh := range243 ⟨p-243, by omega⟩
    change Nat.Prime (243 + (p-243)) → 2 ^ ((243 + (p-243)) - 1) % ((243 + (p-243)) ^ 2) ≠ 1 at hh
    have he : 243+(p-243)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 338
  · skip
    have hh := range291 ⟨p-291, by omega⟩
    change Nat.Prime (291 + (p-291)) → 2 ^ ((291 + (p-291)) - 1) % ((291 + (p-291)) ^ 2) ≠ 1 at hh
    have he : 291+(p-291)=p := by omega
    simpa only [he] using hh
  have hh := range339 ⟨p-339, by omega⟩
  change Nat.Prime (339 + (p-339)) → 2 ^ ((339 + (p-339)) - 1) % ((339 + (p-339)) ^ 2) ≠ 1 at hh
  have he : 339+(p-339)=p := by omega
  simpa only [he] using hh

private theorem block387 (p : ℕ) (hl : 387 ≤ p) (hu : p ≤ 770) :
    Nat.Prime p → 2 ^ (p - 1) % (p ^ 2) ≠ 1 := by
  by_cases h : p ≤ 434
  · skip
    have hh := range387 ⟨p-387, by omega⟩
    change Nat.Prime (387 + (p-387)) → 2 ^ ((387 + (p-387)) - 1) % ((387 + (p-387)) ^ 2) ≠ 1 at hh
    have he : 387+(p-387)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 482
  · skip
    have hh := range435 ⟨p-435, by omega⟩
    change Nat.Prime (435 + (p-435)) → 2 ^ ((435 + (p-435)) - 1) % ((435 + (p-435)) ^ 2) ≠ 1 at hh
    have he : 435+(p-435)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 530
  · skip
    have hh := range483 ⟨p-483, by omega⟩
    change Nat.Prime (483 + (p-483)) → 2 ^ ((483 + (p-483)) - 1) % ((483 + (p-483)) ^ 2) ≠ 1 at hh
    have he : 483+(p-483)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 578
  · skip
    have hh := range531 ⟨p-531, by omega⟩
    change Nat.Prime (531 + (p-531)) → 2 ^ ((531 + (p-531)) - 1) % ((531 + (p-531)) ^ 2) ≠ 1 at hh
    have he : 531+(p-531)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 626
  · skip
    have hh := range579 ⟨p-579, by omega⟩
    change Nat.Prime (579 + (p-579)) → 2 ^ ((579 + (p-579)) - 1) % ((579 + (p-579)) ^ 2) ≠ 1 at hh
    have he : 579+(p-579)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 674
  · skip
    have hh := range627 ⟨p-627, by omega⟩
    change Nat.Prime (627 + (p-627)) → 2 ^ ((627 + (p-627)) - 1) % ((627 + (p-627)) ^ 2) ≠ 1 at hh
    have he : 627+(p-627)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 722
  · skip
    have hh := range675 ⟨p-675, by omega⟩
    change Nat.Prime (675 + (p-675)) → 2 ^ ((675 + (p-675)) - 1) % ((675 + (p-675)) ^ 2) ≠ 1 at hh
    have he : 675+(p-675)=p := by omega
    simpa only [he] using hh
  have hh := range723 ⟨p-723, by omega⟩
  change Nat.Prime (723 + (p-723)) → 2 ^ ((723 + (p-723)) - 1) % ((723 + (p-723)) ^ 2) ≠ 1 at hh
  have he : 723+(p-723)=p := by omega
  simpa only [he] using hh

private theorem block771 (p : ℕ) (hl : 771 ≤ p) (hu : p ≤ 1092) :
    Nat.Prime p → 2 ^ (p - 1) % (p ^ 2) ≠ 1 := by
  by_cases h : p ≤ 818
  · skip
    have hh := range771 ⟨p-771, by omega⟩
    change Nat.Prime (771 + (p-771)) → 2 ^ ((771 + (p-771)) - 1) % ((771 + (p-771)) ^ 2) ≠ 1 at hh
    have he : 771+(p-771)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 866
  · skip
    have hh := range819 ⟨p-819, by omega⟩
    change Nat.Prime (819 + (p-819)) → 2 ^ ((819 + (p-819)) - 1) % ((819 + (p-819)) ^ 2) ≠ 1 at hh
    have he : 819+(p-819)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 914
  · skip
    have hh := range867 ⟨p-867, by omega⟩
    change Nat.Prime (867 + (p-867)) → 2 ^ ((867 + (p-867)) - 1) % ((867 + (p-867)) ^ 2) ≠ 1 at hh
    have he : 867+(p-867)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 962
  · skip
    have hh := range915 ⟨p-915, by omega⟩
    change Nat.Prime (915 + (p-915)) → 2 ^ ((915 + (p-915)) - 1) % ((915 + (p-915)) ^ 2) ≠ 1 at hh
    have he : 915+(p-915)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 1010
  · skip
    have hh := range963 ⟨p-963, by omega⟩
    change Nat.Prime (963 + (p-963)) → 2 ^ ((963 + (p-963)) - 1) % ((963 + (p-963)) ^ 2) ≠ 1 at hh
    have he : 963+(p-963)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 1058
  · skip
    have hh := range1011 ⟨p-1011, by omega⟩
    change Nat.Prime (1011 + (p-1011)) → 2 ^ ((1011 + (p-1011)) - 1) % ((1011 + (p-1011)) ^ 2) ≠ 1 at hh
    have he : 1011+(p-1011)=p := by omega
    simpa only [he] using hh
  have hh := range1059 ⟨p-1059, by omega⟩
  change Nat.Prime (1059 + (p-1059)) → 2 ^ ((1059 + (p-1059)) - 1) % ((1059 + (p-1059)) ^ 2) ≠ 1 at hh
  have he : 1059+(p-1059)=p := by omega
  simpa only [he] using hh

private theorem checkedAll (p : ℕ) (hl : 3 ≤ p) (hu : p ≤ 1092) :
    Nat.Prime p → 2 ^ (p - 1) % (p ^ 2) ≠ 1 := by
  by_cases h : p ≤ 386
  · exact block3 p (by omega) h
  by_cases h : p ≤ 770
  · exact block387 p (by omega) h
  exact block771 p (by omega) hu

theorem target_bound : target_pred (1092 : ℝ) := by
  intro p hp
  rcases hp with ⟨hl,hu,hp⟩
  have hp' : (p : ℝ) ≤ 1092 := by simpa using hu
  have hb : p ≤ 1092 := by exact_mod_cast hp'
  exact checkedAll p hl hb hp
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
