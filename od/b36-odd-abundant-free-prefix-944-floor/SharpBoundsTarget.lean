import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Classical

namespace SharpBounds

/-- Certified Odd Deficient Prefix: Every Odd Integer n ≤ C Satisfies σ(n) < 2n (`forall n odd, 1 <= n <= C -> sigma(n) < 2 * n  (sharp ceiling 944, since sigma(945) = 1920)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n ∧ n % 2 = 1 ∧ (n : ℝ) ≤ C + 0 * (n : ℝ) → (((Finset.Icc 1 n).filter (fun d => d ∣ n)).sum id) < 2 * n

end SharpBounds

namespace SharpBounds

private def divisorSum (z : ℕ) : ℕ → ℕ → ℕ
  | 0, s => s
  | n+1, s => divisorSum z n (s + if n+1 ∣ z then n+1 else 0)

private theorem divisorSum_eq (z n s : ℕ) : divisorSum z n s =
    s + ∑ d ∈ Finset.Icc 1 n, if d ∣ z then d else 0 := by
  induction n generalizing s with
  | zero => simp [divisorSum]
  | succ n ih =>
    rw [divisorSum, ih, Finset.sum_Icc_succ_top (by omega)]
    ac_rfl

private theorem divisorSum_finset (z n : ℕ) : divisorSum z n 0 =
    ((Finset.Icc 1 n).filter (fun d => d ∣ z)).sum id := by
  rw [divisorSum_eq, zero_add, Finset.sum_filter]
  rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range1 : ∀ i : Fin 32, (1+(i:ℕ)) % 2 = 1 → divisorSum (1+(i:ℕ)) (1+(i:ℕ)) 0 < 2*(1+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range33 : ∀ i : Fin 32, (33+(i:ℕ)) % 2 = 1 → divisorSum (33+(i:ℕ)) (33+(i:ℕ)) 0 < 2*(33+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range65 : ∀ i : Fin 32, (65+(i:ℕ)) % 2 = 1 → divisorSum (65+(i:ℕ)) (65+(i:ℕ)) 0 < 2*(65+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range97 : ∀ i : Fin 32, (97+(i:ℕ)) % 2 = 1 → divisorSum (97+(i:ℕ)) (97+(i:ℕ)) 0 < 2*(97+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range129 : ∀ i : Fin 32, (129+(i:ℕ)) % 2 = 1 → divisorSum (129+(i:ℕ)) (129+(i:ℕ)) 0 < 2*(129+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range161 : ∀ i : Fin 32, (161+(i:ℕ)) % 2 = 1 → divisorSum (161+(i:ℕ)) (161+(i:ℕ)) 0 < 2*(161+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range193 : ∀ i : Fin 32, (193+(i:ℕ)) % 2 = 1 → divisorSum (193+(i:ℕ)) (193+(i:ℕ)) 0 < 2*(193+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range225 : ∀ i : Fin 32, (225+(i:ℕ)) % 2 = 1 → divisorSum (225+(i:ℕ)) (225+(i:ℕ)) 0 < 2*(225+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range257 : ∀ i : Fin 32, (257+(i:ℕ)) % 2 = 1 → divisorSum (257+(i:ℕ)) (257+(i:ℕ)) 0 < 2*(257+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range289 : ∀ i : Fin 32, (289+(i:ℕ)) % 2 = 1 → divisorSum (289+(i:ℕ)) (289+(i:ℕ)) 0 < 2*(289+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range321 : ∀ i : Fin 32, (321+(i:ℕ)) % 2 = 1 → divisorSum (321+(i:ℕ)) (321+(i:ℕ)) 0 < 2*(321+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range353 : ∀ i : Fin 32, (353+(i:ℕ)) % 2 = 1 → divisorSum (353+(i:ℕ)) (353+(i:ℕ)) 0 < 2*(353+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range385 : ∀ i : Fin 32, (385+(i:ℕ)) % 2 = 1 → divisorSum (385+(i:ℕ)) (385+(i:ℕ)) 0 < 2*(385+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range417 : ∀ i : Fin 32, (417+(i:ℕ)) % 2 = 1 → divisorSum (417+(i:ℕ)) (417+(i:ℕ)) 0 < 2*(417+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range449 : ∀ i : Fin 32, (449+(i:ℕ)) % 2 = 1 → divisorSum (449+(i:ℕ)) (449+(i:ℕ)) 0 < 2*(449+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range481 : ∀ i : Fin 32, (481+(i:ℕ)) % 2 = 1 → divisorSum (481+(i:ℕ)) (481+(i:ℕ)) 0 < 2*(481+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range513 : ∀ i : Fin 32, (513+(i:ℕ)) % 2 = 1 → divisorSum (513+(i:ℕ)) (513+(i:ℕ)) 0 < 2*(513+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range545 : ∀ i : Fin 32, (545+(i:ℕ)) % 2 = 1 → divisorSum (545+(i:ℕ)) (545+(i:ℕ)) 0 < 2*(545+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range577 : ∀ i : Fin 32, (577+(i:ℕ)) % 2 = 1 → divisorSum (577+(i:ℕ)) (577+(i:ℕ)) 0 < 2*(577+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range609 : ∀ i : Fin 32, (609+(i:ℕ)) % 2 = 1 → divisorSum (609+(i:ℕ)) (609+(i:ℕ)) 0 < 2*(609+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range641 : ∀ i : Fin 32, (641+(i:ℕ)) % 2 = 1 → divisorSum (641+(i:ℕ)) (641+(i:ℕ)) 0 < 2*(641+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range673 : ∀ i : Fin 32, (673+(i:ℕ)) % 2 = 1 → divisorSum (673+(i:ℕ)) (673+(i:ℕ)) 0 < 2*(673+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range705 : ∀ i : Fin 32, (705+(i:ℕ)) % 2 = 1 → divisorSum (705+(i:ℕ)) (705+(i:ℕ)) 0 < 2*(705+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range737 : ∀ i : Fin 32, (737+(i:ℕ)) % 2 = 1 → divisorSum (737+(i:ℕ)) (737+(i:ℕ)) 0 < 2*(737+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range769 : ∀ i : Fin 32, (769+(i:ℕ)) % 2 = 1 → divisorSum (769+(i:ℕ)) (769+(i:ℕ)) 0 < 2*(769+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range801 : ∀ i : Fin 32, (801+(i:ℕ)) % 2 = 1 → divisorSum (801+(i:ℕ)) (801+(i:ℕ)) 0 < 2*(801+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range833 : ∀ i : Fin 32, (833+(i:ℕ)) % 2 = 1 → divisorSum (833+(i:ℕ)) (833+(i:ℕ)) 0 < 2*(833+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range865 : ∀ i : Fin 32, (865+(i:ℕ)) % 2 = 1 → divisorSum (865+(i:ℕ)) (865+(i:ℕ)) 0 < 2*(865+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range897 : ∀ i : Fin 32, (897+(i:ℕ)) % 2 = 1 → divisorSum (897+(i:ℕ)) (897+(i:ℕ)) 0 < 2*(897+(i:ℕ)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem range929 : ∀ i : Fin 16, (929+(i:ℕ)) % 2 = 1 → divisorSum (929+(i:ℕ)) (929+(i:ℕ)) 0 < 2*(929+(i:ℕ)) := by
  decide +kernel

set_option maxHeartbeats 1200000 in
private theorem checked (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 944) : n % 2 = 1 → divisorSum n n 0 < 2*n := by
  by_cases h : n ≤ 32
  · skip
    have hh := range1 ⟨n-1, by omega⟩
    change (1+(n-1)) % 2 = 1 → divisorSum (1+(n-1)) (1+(n-1)) 0 < 2*(1+(n-1)) at hh
    simpa only [show 1+(n-1) = n by omega] using hh
  by_cases h : n ≤ 64
  · skip
    have hh := range33 ⟨n-33, by omega⟩
    change (33+(n-33)) % 2 = 1 → divisorSum (33+(n-33)) (33+(n-33)) 0 < 2*(33+(n-33)) at hh
    simpa only [show 33+(n-33) = n by omega] using hh
  by_cases h : n ≤ 96
  · skip
    have hh := range65 ⟨n-65, by omega⟩
    change (65+(n-65)) % 2 = 1 → divisorSum (65+(n-65)) (65+(n-65)) 0 < 2*(65+(n-65)) at hh
    simpa only [show 65+(n-65) = n by omega] using hh
  by_cases h : n ≤ 128
  · skip
    have hh := range97 ⟨n-97, by omega⟩
    change (97+(n-97)) % 2 = 1 → divisorSum (97+(n-97)) (97+(n-97)) 0 < 2*(97+(n-97)) at hh
    simpa only [show 97+(n-97) = n by omega] using hh
  by_cases h : n ≤ 160
  · skip
    have hh := range129 ⟨n-129, by omega⟩
    change (129+(n-129)) % 2 = 1 → divisorSum (129+(n-129)) (129+(n-129)) 0 < 2*(129+(n-129)) at hh
    simpa only [show 129+(n-129) = n by omega] using hh
  by_cases h : n ≤ 192
  · skip
    have hh := range161 ⟨n-161, by omega⟩
    change (161+(n-161)) % 2 = 1 → divisorSum (161+(n-161)) (161+(n-161)) 0 < 2*(161+(n-161)) at hh
    simpa only [show 161+(n-161) = n by omega] using hh
  by_cases h : n ≤ 224
  · skip
    have hh := range193 ⟨n-193, by omega⟩
    change (193+(n-193)) % 2 = 1 → divisorSum (193+(n-193)) (193+(n-193)) 0 < 2*(193+(n-193)) at hh
    simpa only [show 193+(n-193) = n by omega] using hh
  by_cases h : n ≤ 256
  · skip
    have hh := range225 ⟨n-225, by omega⟩
    change (225+(n-225)) % 2 = 1 → divisorSum (225+(n-225)) (225+(n-225)) 0 < 2*(225+(n-225)) at hh
    simpa only [show 225+(n-225) = n by omega] using hh
  by_cases h : n ≤ 288
  · skip
    have hh := range257 ⟨n-257, by omega⟩
    change (257+(n-257)) % 2 = 1 → divisorSum (257+(n-257)) (257+(n-257)) 0 < 2*(257+(n-257)) at hh
    simpa only [show 257+(n-257) = n by omega] using hh
  by_cases h : n ≤ 320
  · skip
    have hh := range289 ⟨n-289, by omega⟩
    change (289+(n-289)) % 2 = 1 → divisorSum (289+(n-289)) (289+(n-289)) 0 < 2*(289+(n-289)) at hh
    simpa only [show 289+(n-289) = n by omega] using hh
  by_cases h : n ≤ 352
  · skip
    have hh := range321 ⟨n-321, by omega⟩
    change (321+(n-321)) % 2 = 1 → divisorSum (321+(n-321)) (321+(n-321)) 0 < 2*(321+(n-321)) at hh
    simpa only [show 321+(n-321) = n by omega] using hh
  by_cases h : n ≤ 384
  · skip
    have hh := range353 ⟨n-353, by omega⟩
    change (353+(n-353)) % 2 = 1 → divisorSum (353+(n-353)) (353+(n-353)) 0 < 2*(353+(n-353)) at hh
    simpa only [show 353+(n-353) = n by omega] using hh
  by_cases h : n ≤ 416
  · skip
    have hh := range385 ⟨n-385, by omega⟩
    change (385+(n-385)) % 2 = 1 → divisorSum (385+(n-385)) (385+(n-385)) 0 < 2*(385+(n-385)) at hh
    simpa only [show 385+(n-385) = n by omega] using hh
  by_cases h : n ≤ 448
  · skip
    have hh := range417 ⟨n-417, by omega⟩
    change (417+(n-417)) % 2 = 1 → divisorSum (417+(n-417)) (417+(n-417)) 0 < 2*(417+(n-417)) at hh
    simpa only [show 417+(n-417) = n by omega] using hh
  by_cases h : n ≤ 480
  · skip
    have hh := range449 ⟨n-449, by omega⟩
    change (449+(n-449)) % 2 = 1 → divisorSum (449+(n-449)) (449+(n-449)) 0 < 2*(449+(n-449)) at hh
    simpa only [show 449+(n-449) = n by omega] using hh
  by_cases h : n ≤ 512
  · skip
    have hh := range481 ⟨n-481, by omega⟩
    change (481+(n-481)) % 2 = 1 → divisorSum (481+(n-481)) (481+(n-481)) 0 < 2*(481+(n-481)) at hh
    simpa only [show 481+(n-481) = n by omega] using hh
  by_cases h : n ≤ 544
  · skip
    have hh := range513 ⟨n-513, by omega⟩
    change (513+(n-513)) % 2 = 1 → divisorSum (513+(n-513)) (513+(n-513)) 0 < 2*(513+(n-513)) at hh
    simpa only [show 513+(n-513) = n by omega] using hh
  by_cases h : n ≤ 576
  · skip
    have hh := range545 ⟨n-545, by omega⟩
    change (545+(n-545)) % 2 = 1 → divisorSum (545+(n-545)) (545+(n-545)) 0 < 2*(545+(n-545)) at hh
    simpa only [show 545+(n-545) = n by omega] using hh
  by_cases h : n ≤ 608
  · skip
    have hh := range577 ⟨n-577, by omega⟩
    change (577+(n-577)) % 2 = 1 → divisorSum (577+(n-577)) (577+(n-577)) 0 < 2*(577+(n-577)) at hh
    simpa only [show 577+(n-577) = n by omega] using hh
  by_cases h : n ≤ 640
  · skip
    have hh := range609 ⟨n-609, by omega⟩
    change (609+(n-609)) % 2 = 1 → divisorSum (609+(n-609)) (609+(n-609)) 0 < 2*(609+(n-609)) at hh
    simpa only [show 609+(n-609) = n by omega] using hh
  by_cases h : n ≤ 672
  · skip
    have hh := range641 ⟨n-641, by omega⟩
    change (641+(n-641)) % 2 = 1 → divisorSum (641+(n-641)) (641+(n-641)) 0 < 2*(641+(n-641)) at hh
    simpa only [show 641+(n-641) = n by omega] using hh
  by_cases h : n ≤ 704
  · skip
    have hh := range673 ⟨n-673, by omega⟩
    change (673+(n-673)) % 2 = 1 → divisorSum (673+(n-673)) (673+(n-673)) 0 < 2*(673+(n-673)) at hh
    simpa only [show 673+(n-673) = n by omega] using hh
  by_cases h : n ≤ 736
  · skip
    have hh := range705 ⟨n-705, by omega⟩
    change (705+(n-705)) % 2 = 1 → divisorSum (705+(n-705)) (705+(n-705)) 0 < 2*(705+(n-705)) at hh
    simpa only [show 705+(n-705) = n by omega] using hh
  by_cases h : n ≤ 768
  · skip
    have hh := range737 ⟨n-737, by omega⟩
    change (737+(n-737)) % 2 = 1 → divisorSum (737+(n-737)) (737+(n-737)) 0 < 2*(737+(n-737)) at hh
    simpa only [show 737+(n-737) = n by omega] using hh
  by_cases h : n ≤ 800
  · skip
    have hh := range769 ⟨n-769, by omega⟩
    change (769+(n-769)) % 2 = 1 → divisorSum (769+(n-769)) (769+(n-769)) 0 < 2*(769+(n-769)) at hh
    simpa only [show 769+(n-769) = n by omega] using hh
  by_cases h : n ≤ 832
  · skip
    have hh := range801 ⟨n-801, by omega⟩
    change (801+(n-801)) % 2 = 1 → divisorSum (801+(n-801)) (801+(n-801)) 0 < 2*(801+(n-801)) at hh
    simpa only [show 801+(n-801) = n by omega] using hh
  by_cases h : n ≤ 864
  · skip
    have hh := range833 ⟨n-833, by omega⟩
    change (833+(n-833)) % 2 = 1 → divisorSum (833+(n-833)) (833+(n-833)) 0 < 2*(833+(n-833)) at hh
    simpa only [show 833+(n-833) = n by omega] using hh
  by_cases h : n ≤ 896
  · skip
    have hh := range865 ⟨n-865, by omega⟩
    change (865+(n-865)) % 2 = 1 → divisorSum (865+(n-865)) (865+(n-865)) 0 < 2*(865+(n-865)) at hh
    simpa only [show 865+(n-865) = n by omega] using hh
  by_cases h : n ≤ 928
  · skip
    have hh := range897 ⟨n-897, by omega⟩
    change (897+(n-897)) % 2 = 1 → divisorSum (897+(n-897)) (897+(n-897)) 0 < 2*(897+(n-897)) at hh
    simpa only [show 897+(n-897) = n by omega] using hh
  have hh := range929 ⟨n-929, by omega⟩
  change (929+(n-929)) % 2 = 1 → divisorSum (929+(n-929)) (929+(n-929)) 0 < 2*(929+(n-929)) at hh
  simpa only [show 929+(n-929) = n by omega] using hh

theorem target_bound : target_pred (944 : ℝ) := by
  rintro n ⟨h1,hodd,hupper⟩
  rw [← divisorSum_finset]
  have hN : (n:ℝ) ≤ 944 := by simpa using hupper
  exact checked n h1 (by exact_mod_cast hN) hodd

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
