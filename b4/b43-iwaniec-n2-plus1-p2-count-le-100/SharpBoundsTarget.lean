/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/iw/b43-iwaniec-n2-plus1-p2-count-le-100/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum.Prime

open Classical

namespace SharpBounds

/-- Count of Iwaniec P₂ Hits #{1 ≤ n ≤ 100 : Ω(n² + 1) ≤ 2} ≥ C (`|{1 <= n <= 100 : Prime(n^2 + 1) or exists p, q prime, p*q = n^2 + 1}| >= C  (50 -> sharp 64)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 100).filter (fun n => Nat.Prime (n ^ 2 + 1) ∨ ∃ p ∈ Finset.Icc 2 (n ^ 2 + 1), Nat.Prime p ∧ p ∣ (n ^ 2 + 1) ∧ Nat.Prime ((n ^ 2 + 1) / p))).card : ℕ) : ℝ)

private def validCertificate (row : ℕ × ℕ) : Bool :=
  decide (1 ≤ row.1 ∧ row.1 ≤ 100 ∧ (Nat.Prime (row.1 ^ 2 + 1) ∨
    (2 ≤ row.2 ∧ row.2 ≤ row.1 ^ 2 + 1) ∧
    Nat.Prime row.2 ∧ row.2 ∣ (row.1 ^ 2 + 1) ∧ Nat.Prime ((row.1 ^ 2 + 1) / row.2)))

private def section0 : List (ℕ × ℕ) := [(1, 2), (2, 5), (3, 2), (4, 17), (5, 2), (6, 37), (8, 5), (9, 2), (10, 101), (11, 2)]

set_option maxRecDepth 4096 in
private theorem valid_section0 : section0.all validCertificate = true := by
  simp only [section0, validCertificate, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq]
  norm_num

private def section1 : List (ℕ × ℕ) := [(12, 5), (14, 197), (15, 2), (16, 257), (19, 2), (20, 401), (22, 5), (24, 577), (25, 2), (26, 677)]

set_option maxRecDepth 4096 in
private theorem valid_section1 : section1.all validCertificate = true := by
  simp only [section1, validCertificate, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq]
  norm_num

private def section2 : List (ℕ × ℕ) := [(28, 5), (29, 2), (30, 17), (34, 13), (35, 2), (36, 1297), (39, 2), (40, 1601), (42, 5), (44, 13)]

set_option maxRecDepth 4096 in
private theorem valid_section2 : section2.all validCertificate = true := by
  simp only [section2, validCertificate, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq]
  norm_num

private def section3 : List (ℕ × ℕ) := [(45, 2), (46, 29), (48, 5), (49, 2), (50, 41), (51, 2), (52, 5), (54, 2917), (56, 3137), (58, 5)]

set_option maxRecDepth 4096 in
private theorem valid_section3 : section3.all validCertificate = true := by
  simp only [section3, validCertificate, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq]
  norm_num

private def section4 : List (ℕ × ℕ) := [(59, 2), (60, 13), (61, 2), (62, 5), (64, 17), (65, 2), (66, 4357), (69, 2), (71, 2), (74, 5477)]

set_option maxRecDepth 4096 in
private theorem valid_section4 : section4.all validCertificate = true := by
  simp only [section4, validCertificate, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq]
  norm_num

private def section5 : List (ℕ × ℕ) := [(76, 53), (78, 5), (79, 2), (80, 37), (84, 7057), (85, 2), (86, 13), (88, 5), (90, 8101), (92, 5)]

set_option maxRecDepth 4096 in
private theorem valid_section5 : section5.all validCertificate = true := by
  simp only [section5, validCertificate, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq]
  norm_num

private def section6 : List (ℕ × ℕ) := [(94, 8837), (95, 2), (96, 13), (100, 73)]

set_option maxRecDepth 4096 in
private theorem valid_section6 : section6.all validCertificate = true := by
  simp only [section6, validCertificate, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq]
  norm_num

private def certificates : List (ℕ × ℕ) := section0 ++ section1 ++ section2 ++ section3 ++ section4 ++ section5 ++ section6

private theorem certificate_valid : certificates.all validCertificate = true := by
  simp only [certificates, List.all_append, valid_section0, valid_section1, valid_section2, valid_section3, valid_section4, valid_section5, valid_section6, Bool.and_self]

private theorem mem_filtered {p : ℕ → Prop} {d : DecidablePred p}
    {s : Finset ℕ} {n : ℕ} (h : n ∈ s ∧ p n) : n ∈ @Finset.filter ℕ p d s :=
  (@Finset.mem_filter ℕ p d s n).2 h

set_option maxRecDepth 4096 in
theorem target_bound : target_pred 64 := by
  let ids := (certificates.map Prod.fst).toFinset
  have hCard : ids.card = 64 := by
    change (certificates.map Prod.fst).toFinset.card = 64
    decide +kernel
  have hsubset : ids ⊆ (Finset.Icc 1 100).filter (fun n : ℕ =>
        Nat.Prime (n ^ 2 + 1) ∨ ∃ p ∈ Finset.Icc 2 (n ^ 2 + 1),
          Nat.Prime p ∧ p ∣ (n ^ 2 + 1) ∧ Nat.Prime ((n ^ 2 + 1) / p)) := by
    intro a ha
    obtain ⟨⟨a, b⟩, hmem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    have hc := List.all_eq_true.mp certificate_valid (a, b) hmem
    rcases (of_decide_eq_true hc : 1 ≤ a ∧ a ≤ 100 ∧ (Nat.Prime (a ^ 2 + 1) ∨
      (2 ≤ b ∧ b ≤ a ^ 2 + 1) ∧ Nat.Prime b ∧ b ∣ (a ^ 2 + 1) ∧
      Nat.Prime ((a ^ 2 + 1) / b))) with ⟨ha, ha', hh⟩
    refine mem_filtered ?_
    refine ⟨Finset.mem_Icc.mpr ⟨ha, ha'⟩, ?_⟩
    rcases hh with hp | ⟨⟨hb, hb'⟩, hp, hd, hq⟩
    · exact Or.inl hp
    · exact Or.inr ⟨b, Finset.mem_Icc.mpr ⟨hb, hb'⟩, hp, hd, hq⟩
  have h := Finset.card_le_card hsubset
  rw [hCard] at h
  unfold target_pred
  exact_mod_cast h

#print axioms target_bound

end SharpBounds
