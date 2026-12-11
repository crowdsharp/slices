import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Factorial.Basic

namespace SharpBounds

/-- Wilson-Prime-Free Window: Every Prime 17 ≤ p ≤ C Satisfies (p − 1)! + 1 ≢ 0 (mod p²) (`forall 17 <= p <= C prime, ((p - 1)! + 1) % p^2 != 0  (sharp ceiling = 562, before Goldberg's 563)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : ℕ, 17 ≤ p ∧ (p : ℝ) ≤ C + 0 * (p : ℝ) ∧ Nat.Prime p → (Nat.factorial (p - 1) + 1) % (p ^ 2) ≠ 0

end SharpBounds

namespace SharpBounds
set_option maxHeartbeats 1600000 in
private theorem range17 : ∀ i : Fin 48, Nat.Prime (17+i.val) → (Nat.factorial ((17+i.val) - 1)+1) % ((17+i.val) ^ 2) ≠ 0 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range65 : ∀ i : Fin 48, Nat.Prime (65+i.val) → (Nat.factorial ((65+i.val) - 1)+1) % ((65+i.val) ^ 2) ≠ 0 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range113 : ∀ i : Fin 48, Nat.Prime (113+i.val) → (Nat.factorial ((113+i.val) - 1)+1) % ((113+i.val) ^ 2) ≠ 0 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range161 : ∀ i : Fin 48, Nat.Prime (161+i.val) → (Nat.factorial ((161+i.val) - 1)+1) % ((161+i.val) ^ 2) ≠ 0 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range209 : ∀ i : Fin 48, Nat.Prime (209+i.val) → (Nat.factorial ((209+i.val) - 1)+1) % ((209+i.val) ^ 2) ≠ 0 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range257 : ∀ i : Fin 48, Nat.Prime (257+i.val) → (Nat.factorial ((257+i.val) - 1)+1) % ((257+i.val) ^ 2) ≠ 0 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range305 : ∀ i : Fin 48, Nat.Prime (305+i.val) → (Nat.factorial ((305+i.val) - 1)+1) % ((305+i.val) ^ 2) ≠ 0 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range353 : ∀ i : Fin 48, Nat.Prime (353+i.val) → (Nat.factorial ((353+i.val) - 1)+1) % ((353+i.val) ^ 2) ≠ 0 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range401 : ∀ i : Fin 48, Nat.Prime (401+i.val) → (Nat.factorial ((401+i.val) - 1)+1) % ((401+i.val) ^ 2) ≠ 0 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range449 : ∀ i : Fin 48, Nat.Prime (449+i.val) → (Nat.factorial ((449+i.val) - 1)+1) % ((449+i.val) ^ 2) ≠ 0 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range497 : ∀ i : Fin 48, Nat.Prime (497+i.val) → (Nat.factorial ((497+i.val) - 1)+1) % ((497+i.val) ^ 2) ≠ 0 := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range545 : ∀ i : Fin 18, Nat.Prime (545+i.val) → (Nat.factorial ((545+i.val) - 1)+1) % ((545+i.val) ^ 2) ≠ 0 := by
  decide +kernel


private theorem block17 (p : ℕ) (hl : 17 ≤ p) (hu : p ≤ 400) :
    Nat.Prime p → (Nat.factorial (p - 1)+1) % (p ^ 2) ≠ 0 := by
  by_cases h : p ≤ 64
  · skip
    have hh := range17 ⟨p-17, by omega⟩
    change Nat.Prime (17 + (p-17)) → (Nat.factorial ((17 + (p-17)) - 1)+1) % ((17 + (p-17)) ^ 2) ≠ 0 at hh
    have he : 17+(p-17)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 112
  · skip
    have hh := range65 ⟨p-65, by omega⟩
    change Nat.Prime (65 + (p-65)) → (Nat.factorial ((65 + (p-65)) - 1)+1) % ((65 + (p-65)) ^ 2) ≠ 0 at hh
    have he : 65+(p-65)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 160
  · skip
    have hh := range113 ⟨p-113, by omega⟩
    change Nat.Prime (113 + (p-113)) → (Nat.factorial ((113 + (p-113)) - 1)+1) % ((113 + (p-113)) ^ 2) ≠ 0 at hh
    have he : 113+(p-113)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 208
  · skip
    have hh := range161 ⟨p-161, by omega⟩
    change Nat.Prime (161 + (p-161)) → (Nat.factorial ((161 + (p-161)) - 1)+1) % ((161 + (p-161)) ^ 2) ≠ 0 at hh
    have he : 161+(p-161)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 256
  · skip
    have hh := range209 ⟨p-209, by omega⟩
    change Nat.Prime (209 + (p-209)) → (Nat.factorial ((209 + (p-209)) - 1)+1) % ((209 + (p-209)) ^ 2) ≠ 0 at hh
    have he : 209+(p-209)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 304
  · skip
    have hh := range257 ⟨p-257, by omega⟩
    change Nat.Prime (257 + (p-257)) → (Nat.factorial ((257 + (p-257)) - 1)+1) % ((257 + (p-257)) ^ 2) ≠ 0 at hh
    have he : 257+(p-257)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 352
  · skip
    have hh := range305 ⟨p-305, by omega⟩
    change Nat.Prime (305 + (p-305)) → (Nat.factorial ((305 + (p-305)) - 1)+1) % ((305 + (p-305)) ^ 2) ≠ 0 at hh
    have he : 305+(p-305)=p := by omega
    simpa only [he] using hh
  have hh := range353 ⟨p-353, by omega⟩
  change Nat.Prime (353 + (p-353)) → (Nat.factorial ((353 + (p-353)) - 1)+1) % ((353 + (p-353)) ^ 2) ≠ 0 at hh
  have he : 353+(p-353)=p := by omega
  simpa only [he] using hh

private theorem block401 (p : ℕ) (hl : 401 ≤ p) (hu : p ≤ 562) :
    Nat.Prime p → (Nat.factorial (p - 1)+1) % (p ^ 2) ≠ 0 := by
  by_cases h : p ≤ 448
  · skip
    have hh := range401 ⟨p-401, by omega⟩
    change Nat.Prime (401 + (p-401)) → (Nat.factorial ((401 + (p-401)) - 1)+1) % ((401 + (p-401)) ^ 2) ≠ 0 at hh
    have he : 401+(p-401)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 496
  · skip
    have hh := range449 ⟨p-449, by omega⟩
    change Nat.Prime (449 + (p-449)) → (Nat.factorial ((449 + (p-449)) - 1)+1) % ((449 + (p-449)) ^ 2) ≠ 0 at hh
    have he : 449+(p-449)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 544
  · skip
    have hh := range497 ⟨p-497, by omega⟩
    change Nat.Prime (497 + (p-497)) → (Nat.factorial ((497 + (p-497)) - 1)+1) % ((497 + (p-497)) ^ 2) ≠ 0 at hh
    have he : 497+(p-497)=p := by omega
    simpa only [he] using hh
  have hh := range545 ⟨p-545, by omega⟩
  change Nat.Prime (545 + (p-545)) → (Nat.factorial ((545 + (p-545)) - 1)+1) % ((545 + (p-545)) ^ 2) ≠ 0 at hh
  have he : 545+(p-545)=p := by omega
  simpa only [he] using hh

private theorem checkedAll (p : ℕ) (hl : 17 ≤ p) (hu : p ≤ 562) :
    Nat.Prime p → (Nat.factorial (p - 1)+1) % (p ^ 2) ≠ 0 := by
  by_cases h : p ≤ 400
  · exact block17 p (by omega) h
  exact block401 p (by omega) hu

theorem target_bound : target_pred (562 : ℝ) := by
  rintro p ⟨hl, hu, hp⟩
  have hp' : (p : ℝ) ≤ 562 := by simpa using hu
  have hb : p ≤ 562 := by exact_mod_cast hp'
  exact checkedAll p hl hb hp
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
