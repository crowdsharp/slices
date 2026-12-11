/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fe/b46-fermat-euler-n2-plus1-prime-divisors-le-200/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Prime.Defs

open Classical

namespace SharpBounds

/-- Distinct Prime Divisors p ≤ 200 of ∏_{n=1}^{100} (n² + 1) ≥ C (Exact 22: p = 2 Plus All 21 Primes ≡ 1 mod 4) (`|{p <= 200 prime : exists 1 <= n <= 100, p | (n^2 + 1)}| >= C  (18 -> sharp 22)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 2 200).filter (fun p => Nat.Prime p ∧ ∃ n ∈ Finset.Icc 1 100, (n ^ 2 + 1) % p = 0)).card : ℕ) : ℝ)

private def certificates : List (ℕ × ℕ) :=
  [(2, 1), (5, 2), (13, 5), (17, 4), (29, 12), (37, 6), (41, 9), (53, 23), (61, 11), (73, 27), (89, 34), (97, 22), (101, 10), (109, 33), (113, 15), (137, 37), (149, 44), (157, 28), (173, 80), (181, 19), (193, 81), (197, 14)]

private def validCertificate (row : ℕ × ℕ) : Bool :=
  decide (2 ≤ row.1 ∧ row.1 ≤ 200 ∧ Nat.Prime row.1 ∧
    (1 ≤ row.2 ∧ row.2 ≤ 100) ∧ (row.2 ^ 2 + 1) % row.1 = 0)

set_option maxRecDepth 4096 in
private theorem certificate_valid : certificates.all validCertificate = true := by
  decide +kernel

private theorem mem_filtered {p : ℕ → Prop} {d : DecidablePred p}
    {s : Finset ℕ} {n : ℕ} (h : n ∈ s ∧ p n) : n ∈ @Finset.filter ℕ p d s :=
  (@Finset.mem_filter ℕ p d s n).2 h

set_option maxRecDepth 4096 in
theorem target_bound : target_pred 22 := by
  let ids := (certificates.map Prod.fst).toFinset
  have hCard : ids.card = 22 := by
    change (certificates.map Prod.fst).toFinset.card = 22
    decide +kernel
  have hsubset : ids ⊆ (Finset.Icc 2 200).filter (fun p : ℕ =>
        Nat.Prime p ∧ ∃ n ∈ Finset.Icc 1 100, (n ^ 2 + 1) % p = 0) := by
    intro a ha
    obtain ⟨⟨a, b⟩, hmem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    have hc := List.all_eq_true.mp certificate_valid (a, b) hmem
    rcases (of_decide_eq_true hc : 2 ≤ a ∧ a ≤ 200 ∧ Nat.Prime a ∧
      (1 ≤ b ∧ b ≤ 100) ∧ (b ^ 2 + 1) % a = 0) with ⟨ha, ha', hp, hb, hd⟩
    refine mem_filtered ?_
    exact ⟨Finset.mem_Icc.mpr ⟨ha, ha'⟩, hp, b, Finset.mem_Icc.mpr hb, hd⟩
  have h := Finset.card_le_card hsubset
  rw [hCard] at h
  unfold target_pred
  exact_mod_cast h

#print axioms target_bound

end SharpBounds
