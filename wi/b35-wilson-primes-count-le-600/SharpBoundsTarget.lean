import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Factorial.Basic

namespace SharpBounds

/-- Exact Count of Wilson Primes p ≤ 600 Satisfying (p − 1)! ≡ −1 (mod p²) (`#{p <= 600 prime : p^2 | ((p - 1)! + 1)} = C = 3  ({5, 13, 563})`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 2 600).filter (fun p => p.Prime ∧ (p ^ 2) ∣ (Nat.factorial (p - 1) + 1))).card : ℝ) = C

end SharpBounds

namespace SharpBounds
set_option maxHeartbeats 1600000 in
private theorem range2 : ∀ i : Fin 48, (Nat.Prime (2+i.val) ∧ ((2+i.val)^2) ∣ (Nat.factorial ((2+i.val)-1)+1)) ↔ ((2+i.val)=5 ∨ (2+i.val)=13 ∨ (2+i.val)=563) := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range50 : ∀ i : Fin 48, (Nat.Prime (50+i.val) ∧ ((50+i.val)^2) ∣ (Nat.factorial ((50+i.val)-1)+1)) ↔ ((50+i.val)=5 ∨ (50+i.val)=13 ∨ (50+i.val)=563) := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range98 : ∀ i : Fin 48, (Nat.Prime (98+i.val) ∧ ((98+i.val)^2) ∣ (Nat.factorial ((98+i.val)-1)+1)) ↔ ((98+i.val)=5 ∨ (98+i.val)=13 ∨ (98+i.val)=563) := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range146 : ∀ i : Fin 48, (Nat.Prime (146+i.val) ∧ ((146+i.val)^2) ∣ (Nat.factorial ((146+i.val)-1)+1)) ↔ ((146+i.val)=5 ∨ (146+i.val)=13 ∨ (146+i.val)=563) := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range194 : ∀ i : Fin 48, (Nat.Prime (194+i.val) ∧ ((194+i.val)^2) ∣ (Nat.factorial ((194+i.val)-1)+1)) ↔ ((194+i.val)=5 ∨ (194+i.val)=13 ∨ (194+i.val)=563) := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range242 : ∀ i : Fin 48, (Nat.Prime (242+i.val) ∧ ((242+i.val)^2) ∣ (Nat.factorial ((242+i.val)-1)+1)) ↔ ((242+i.val)=5 ∨ (242+i.val)=13 ∨ (242+i.val)=563) := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range290 : ∀ i : Fin 48, (Nat.Prime (290+i.val) ∧ ((290+i.val)^2) ∣ (Nat.factorial ((290+i.val)-1)+1)) ↔ ((290+i.val)=5 ∨ (290+i.val)=13 ∨ (290+i.val)=563) := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range338 : ∀ i : Fin 48, (Nat.Prime (338+i.val) ∧ ((338+i.val)^2) ∣ (Nat.factorial ((338+i.val)-1)+1)) ↔ ((338+i.val)=5 ∨ (338+i.val)=13 ∨ (338+i.val)=563) := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range386 : ∀ i : Fin 48, (Nat.Prime (386+i.val) ∧ ((386+i.val)^2) ∣ (Nat.factorial ((386+i.val)-1)+1)) ↔ ((386+i.val)=5 ∨ (386+i.val)=13 ∨ (386+i.val)=563) := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range434 : ∀ i : Fin 48, (Nat.Prime (434+i.val) ∧ ((434+i.val)^2) ∣ (Nat.factorial ((434+i.val)-1)+1)) ↔ ((434+i.val)=5 ∨ (434+i.val)=13 ∨ (434+i.val)=563) := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range482 : ∀ i : Fin 48, (Nat.Prime (482+i.val) ∧ ((482+i.val)^2) ∣ (Nat.factorial ((482+i.val)-1)+1)) ↔ ((482+i.val)=5 ∨ (482+i.val)=13 ∨ (482+i.val)=563) := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range530 : ∀ i : Fin 48, (Nat.Prime (530+i.val) ∧ ((530+i.val)^2) ∣ (Nat.factorial ((530+i.val)-1)+1)) ↔ ((530+i.val)=5 ∨ (530+i.val)=13 ∨ (530+i.val)=563) := by
  decide +kernel


set_option maxHeartbeats 1600000 in
private theorem range578 : ∀ i : Fin 23, (Nat.Prime (578+i.val) ∧ ((578+i.val)^2) ∣ (Nat.factorial ((578+i.val)-1)+1)) ↔ ((578+i.val)=5 ∨ (578+i.val)=13 ∨ (578+i.val)=563) := by
  decide +kernel


private theorem block2 (p : ℕ) (hl : 2 ≤ p) (hu : p ≤ 385) :
    (Nat.Prime p ∧ (p^2) ∣ (Nat.factorial (p-1)+1)) ↔ (p=5 ∨ p=13 ∨ p=563) := by
  by_cases h : p ≤ 49
  · skip
    have hh := range2 ⟨p-2, by omega⟩
    change (Nat.Prime (2 + (p-2)) ∧ ((2 + (p-2))^2) ∣ (Nat.factorial ((2 + (p-2))-1)+1)) ↔ ((2 + (p-2))=5 ∨ (2 + (p-2))=13 ∨ (2 + (p-2))=563) at hh
    have he : 2+(p-2)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 97
  · skip
    have hh := range50 ⟨p-50, by omega⟩
    change (Nat.Prime (50 + (p-50)) ∧ ((50 + (p-50))^2) ∣ (Nat.factorial ((50 + (p-50))-1)+1)) ↔ ((50 + (p-50))=5 ∨ (50 + (p-50))=13 ∨ (50 + (p-50))=563) at hh
    have he : 50+(p-50)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 145
  · skip
    have hh := range98 ⟨p-98, by omega⟩
    change (Nat.Prime (98 + (p-98)) ∧ ((98 + (p-98))^2) ∣ (Nat.factorial ((98 + (p-98))-1)+1)) ↔ ((98 + (p-98))=5 ∨ (98 + (p-98))=13 ∨ (98 + (p-98))=563) at hh
    have he : 98+(p-98)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 193
  · skip
    have hh := range146 ⟨p-146, by omega⟩
    change (Nat.Prime (146 + (p-146)) ∧ ((146 + (p-146))^2) ∣ (Nat.factorial ((146 + (p-146))-1)+1)) ↔ ((146 + (p-146))=5 ∨ (146 + (p-146))=13 ∨ (146 + (p-146))=563) at hh
    have he : 146+(p-146)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 241
  · skip
    have hh := range194 ⟨p-194, by omega⟩
    change (Nat.Prime (194 + (p-194)) ∧ ((194 + (p-194))^2) ∣ (Nat.factorial ((194 + (p-194))-1)+1)) ↔ ((194 + (p-194))=5 ∨ (194 + (p-194))=13 ∨ (194 + (p-194))=563) at hh
    have he : 194+(p-194)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 289
  · skip
    have hh := range242 ⟨p-242, by omega⟩
    change (Nat.Prime (242 + (p-242)) ∧ ((242 + (p-242))^2) ∣ (Nat.factorial ((242 + (p-242))-1)+1)) ↔ ((242 + (p-242))=5 ∨ (242 + (p-242))=13 ∨ (242 + (p-242))=563) at hh
    have he : 242+(p-242)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 337
  · skip
    have hh := range290 ⟨p-290, by omega⟩
    change (Nat.Prime (290 + (p-290)) ∧ ((290 + (p-290))^2) ∣ (Nat.factorial ((290 + (p-290))-1)+1)) ↔ ((290 + (p-290))=5 ∨ (290 + (p-290))=13 ∨ (290 + (p-290))=563) at hh
    have he : 290+(p-290)=p := by omega
    simpa only [he] using hh
  have hh := range338 ⟨p-338, by omega⟩
  change (Nat.Prime (338 + (p-338)) ∧ ((338 + (p-338))^2) ∣ (Nat.factorial ((338 + (p-338))-1)+1)) ↔ ((338 + (p-338))=5 ∨ (338 + (p-338))=13 ∨ (338 + (p-338))=563) at hh
  have he : 338+(p-338)=p := by omega
  simpa only [he] using hh

private theorem block386 (p : ℕ) (hl : 386 ≤ p) (hu : p ≤ 600) :
    (Nat.Prime p ∧ (p^2) ∣ (Nat.factorial (p-1)+1)) ↔ (p=5 ∨ p=13 ∨ p=563) := by
  by_cases h : p ≤ 433
  · skip
    have hh := range386 ⟨p-386, by omega⟩
    change (Nat.Prime (386 + (p-386)) ∧ ((386 + (p-386))^2) ∣ (Nat.factorial ((386 + (p-386))-1)+1)) ↔ ((386 + (p-386))=5 ∨ (386 + (p-386))=13 ∨ (386 + (p-386))=563) at hh
    have he : 386+(p-386)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 481
  · skip
    have hh := range434 ⟨p-434, by omega⟩
    change (Nat.Prime (434 + (p-434)) ∧ ((434 + (p-434))^2) ∣ (Nat.factorial ((434 + (p-434))-1)+1)) ↔ ((434 + (p-434))=5 ∨ (434 + (p-434))=13 ∨ (434 + (p-434))=563) at hh
    have he : 434+(p-434)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 529
  · skip
    have hh := range482 ⟨p-482, by omega⟩
    change (Nat.Prime (482 + (p-482)) ∧ ((482 + (p-482))^2) ∣ (Nat.factorial ((482 + (p-482))-1)+1)) ↔ ((482 + (p-482))=5 ∨ (482 + (p-482))=13 ∨ (482 + (p-482))=563) at hh
    have he : 482+(p-482)=p := by omega
    simpa only [he] using hh
  by_cases h : p ≤ 577
  · skip
    have hh := range530 ⟨p-530, by omega⟩
    change (Nat.Prime (530 + (p-530)) ∧ ((530 + (p-530))^2) ∣ (Nat.factorial ((530 + (p-530))-1)+1)) ↔ ((530 + (p-530))=5 ∨ (530 + (p-530))=13 ∨ (530 + (p-530))=563) at hh
    have he : 530+(p-530)=p := by omega
    simpa only [he] using hh
  have hh := range578 ⟨p-578, by omega⟩
  change (Nat.Prime (578 + (p-578)) ∧ ((578 + (p-578))^2) ∣ (Nat.factorial ((578 + (p-578))-1)+1)) ↔ ((578 + (p-578))=5 ∨ (578 + (p-578))=13 ∨ (578 + (p-578))=563) at hh
  have he : 578+(p-578)=p := by omega
  simpa only [he] using hh

private theorem checkedAll (p : ℕ) (hl : 2 ≤ p) (hu : p ≤ 600) :
    (Nat.Prime p ∧ (p^2) ∣ (Nat.factorial (p-1)+1)) ↔ (p=5 ∨ p=13 ∨ p=563) := by
  by_cases h : p ≤ 385
  · exact block2 p (by omega) h
  exact block386 p (by omega) hu

theorem target_bound : target_pred (3 : ℝ) := by
  have hcard : (Finset.Icc 2 600 |>.filter
      (fun p => p.Prime ∧ (p^2) ∣ (Nat.factorial (p-1)+1))).card = 3 := by
    have he : (Finset.Icc 2 600 |>.filter
        (fun p => p.Prime ∧ (p^2) ∣ (Nat.factorial (p-1)+1))) =
          ({5,13,563} : Finset ℕ) := by
      apply Finset.ext
      intro p
      constructor
      · intro hp
        obtain ⟨hmem,hpred⟩ := Finset.mem_filter.mp hp
        obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hmem
        simpa using (checkedAll p h₁ h₂).mp hpred
      · intro hp
        simp only [Finset.mem_insert,Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> decide +kernel
    rw [he]
    decide +kernel
  norm_num [target_pred,hcard]
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
