/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/la/b40-landau-n2-plus-1-squarefree-ratio-n200/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Squarefree Density Prefix #{1 ≤ n ≤ 200 : Squarefree(n² + 1)} / 200 ≥ C (`|{1 <= n <= 200 : Squarefree(n^2 + 1)}| / 200 >= C  (170/200 = 0.85 -> sharp 179/200 = 0.895)`). -/
def target_pred (C : ℝ) : Prop :=
  C * 200 ≤ ((((Finset.Icc 1 200).filter (fun n => Squarefree (n ^ 2 + 1))).card : ℕ) : ℝ)

private def valid (row : ℕ × List ℕ) : Bool :=
  decide (1 ≤ row.1 ∧ row.1 ≤ 200 ∧ row.2.prod = row.1 ^ 2 + 1 ∧ row.2.Nodup) &&
    row.2.all (fun p => decide (Nat.Prime p))

private def section0 : List (ℕ × List ℕ) :=
  [(1, [2]), (2, [5]), (3, [2, 5]), (4, [17]), (5, [2, 13]), (6, [37]), (8, [5, 13]), (9, [2, 41]), (10, [101]), (11, [2, 61]), (12, [5, 29]), (13, [2, 5, 17]), (14, [197]), (15, [2, 113]), (16, [257]), (17, [2, 5, 29]), (19, [2, 181]), (20, [401]), (21, [2, 13, 17]), (22, [5, 97]), (23, [2, 5, 53]), (24, [577]), (25, [2, 313]), (26, [677])]

set_option maxRecDepth 4096 in
private theorem valid_section0 : section0.all valid = true := by
  simp only [section0, valid, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq]
  norm_num [List.prod_cons, List.prod_nil, List.nodup_cons, List.mem_cons]

private def section1 : List (ℕ × List ℕ) :=
  [(27, [2, 5, 73]), (28, [5, 157]), (29, [2, 421]), (30, [17, 53]), (31, [2, 13, 37]), (33, [2, 5, 109]), (34, [13, 89]), (35, [2, 613]), (36, [1297]), (37, [2, 5, 137]), (39, [2, 761]), (40, [1601]), (42, [5, 353]), (44, [13, 149]), (45, [2, 1013]), (46, [29, 73]), (47, [2, 5, 13, 17]), (48, [5, 461]), (49, [2, 1201]), (50, [41, 61]), (51, [2, 1301]), (52, [5, 541]), (53, [2, 5, 281]), (54, [2917])]

set_option maxRecDepth 4096 in
private theorem valid_section1 : section1.all valid = true := by
  simp only [section1, valid, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq]
  norm_num [List.prod_cons, List.prod_nil, List.nodup_cons, List.mem_cons]

private def section2 : List (ℕ × List ℕ) :=
  [(55, [2, 17, 89]), (56, [3137]), (58, [5, 673]), (59, [2, 1741]), (60, [13, 277]), (61, [2, 1861]), (62, [5, 769]), (63, [2, 5, 397]), (64, [17, 241]), (65, [2, 2113]), (66, [4357]), (67, [2, 5, 449]), (69, [2, 2381]), (71, [2, 2521]), (72, [5, 17, 61]), (73, [2, 5, 13, 41]), (74, [5477]), (75, [2, 29, 97]), (76, [53, 109]), (77, [2, 5, 593]), (78, [5, 1217]), (79, [2, 3121]), (80, [37, 173]), (81, [2, 17, 193])]

set_option maxRecDepth 4096 in
private theorem valid_section2 : section2.all valid = true := by
  simp only [section2, valid, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq]
  norm_num [List.prod_cons, List.prod_nil, List.nodup_cons, List.mem_cons]

private def section3 : List (ℕ × List ℕ) :=
  [(83, [2, 5, 13, 53]), (84, [7057]), (85, [2, 3613]), (86, [13, 569]), (87, [2, 5, 757]), (88, [5, 1549]), (89, [2, 17, 233]), (90, [8101]), (91, [2, 41, 101]), (92, [5, 1693]), (94, [8837]), (95, [2, 4513]), (96, [13, 709]), (97, [2, 5, 941]), (98, [5, 17, 113]), (100, [73, 137]), (101, [2, 5101]), (102, [5, 2081]), (103, [2, 5, 1061]), (104, [29, 373]), (105, [2, 37, 149]), (106, [17, 661]), (108, [5, 2333]), (109, [2, 13, 457])]

set_option maxRecDepth 4096 in
private theorem valid_section3 : section3.all valid = true := by
  simp only [section3, valid, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq]
  norm_num [List.prod_cons, List.prod_nil, List.nodup_cons, List.mem_cons]

private def section4 : List (ℕ × List ℕ) :=
  [(110, [12101]), (111, [2, 61, 101]), (112, [5, 13, 193]), (113, [2, 5, 1277]), (114, [41, 317]), (115, [2, 17, 389]), (116, [13457]), (119, [2, 73, 97]), (120, [14401]), (121, [2, 7321]), (122, [5, 13, 229]), (123, [2, 5, 17, 89]), (124, [15377]), (125, [2, 13, 601]), (126, [15877]), (127, [2, 5, 1613]), (128, [5, 29, 113]), (129, [2, 53, 157]), (130, [16901]), (131, [2, 8581]), (133, [2, 5, 29, 61]), (134, [17957]), (135, [2, 13, 701]), (136, [53, 349])]

set_option maxRecDepth 4096 in
private theorem valid_section4 : section4.all valid = true := by
  simp only [section4, valid, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq]
  norm_num [List.prod_cons, List.prod_nil, List.nodup_cons, List.mem_cons]

private def section5 : List (ℕ × List ℕ) :=
  [(137, [2, 5, 1877]), (138, [5, 13, 293]), (139, [2, 9661]), (140, [17, 1153]), (141, [2, 9941]), (142, [5, 37, 109]), (144, [89, 233]), (145, [2, 10513]), (146, [21317]), (147, [2, 5, 2161]), (148, [5, 13, 337]), (149, [2, 17, 653]), (150, [22501]), (151, [2, 13, 877]), (152, [5, 4621]), (153, [2, 5, 2341]), (154, [37, 641]), (155, [2, 41, 293]), (156, [24337]), (158, [5, 4993]), (159, [2, 12641]), (160, [25601]), (161, [2, 13, 997]), (162, [5, 29, 181])]

set_option maxRecDepth 4096 in
private theorem valid_section5 : section5.all valid = true := by
  simp only [section5, valid, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq]
  norm_num [List.prod_cons, List.prod_nil, List.nodup_cons, List.mem_cons]

private def section6 : List (ℕ × List ℕ) :=
  [(163, [2, 5, 2657]), (164, [13, 2069]), (165, [2, 13613]), (166, [17, 1621]), (167, [2, 5, 2789]), (169, [2, 14281]), (170, [28901]), (171, [2, 14621]), (172, [5, 61, 97]), (173, [2, 5, 41, 73]), (174, [13, 17, 137]), (175, [2, 15313]), (176, [30977]), (177, [2, 5, 13, 241]), (178, [5, 6337]), (179, [2, 37, 433]), (180, [32401]), (181, [2, 16381]), (183, [2, 5, 17, 197]), (184, [33857]), (185, [2, 109, 157]), (186, [29, 1193]), (187, [2, 5, 13, 269]), (188, [5, 7069])]

set_option maxRecDepth 4096 in
private theorem valid_section6 : section6.all valid = true := by
  simp only [section6, valid, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq]
  norm_num [List.prod_cons, List.prod_nil, List.nodup_cons, List.mem_cons]

private def section7 : List (ℕ × List ℕ) :=
  [(189, [2, 53, 337]), (190, [13, 2777]), (191, [2, 17, 29, 37]), (192, [5, 73, 101]), (194, [61, 617]), (195, [2, 19013]), (196, [41, 937]), (197, [2, 5, 3881]), (198, [5, 7841]), (199, [2, 19801]), (200, [13, 17, 181])]

set_option maxRecDepth 4096 in
private theorem valid_section7 : section7.all valid = true := by
  simp only [section7, valid, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq]
  norm_num [List.prod_cons, List.prod_nil, List.nodup_cons, List.mem_cons]

private def certificates : List (ℕ × List ℕ) := section0 ++ section1 ++ section2 ++ section3 ++ section4 ++ section5 ++ section6 ++ section7

private theorem certificate_valid : certificates.all valid = true := by
  simp only [certificates, List.all_append, valid_section0, valid_section1, valid_section2, valid_section3, valid_section4, valid_section5, valid_section6, valid_section7, Bool.and_self]

set_option maxRecDepth 4096 in
theorem target_bound : target_pred (179 / 200) := by
  let ids := (certificates.map Prod.fst).toFinset
  have hCard : ids.card = 179 := by
    change (certificates.map Prod.fst).toFinset.card = 179
    decide +kernel
  have hsubset : ids ⊆ (Finset.Icc 1 200).filter (fun n : ℕ => Squarefree (n ^ 2 + 1)) := by
    intro a ha
    obtain ⟨⟨n, factors⟩, hmem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    have hc := List.all_eq_true.mp certificate_valid (n, factors) hmem
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hl, hu, hprod, hdistinct⟩, hprimes⟩ := hc
    have hprime (p : ℕ) (hp : p ∈ factors) : Nat.Prime p :=
      of_decide_eq_true (List.all_eq_true.mp hprimes p hp)
    have heq := Nat.primeFactorsList_unique hprod hprime
    have hn : n ^ 2 + 1 ≠ 0 := by omega
    have hs := (Nat.squarefree_iff_nodup_primeFactorsList hn).mpr (heq.nodup_iff.mp hdistinct)
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_Icc.mpr ⟨hl, hu⟩, hs⟩
  have h := Finset.card_le_card hsubset
  rw [hCard] at h
  unfold target_pred
  norm_num
  exact_mod_cast h

#print axioms target_bound

end SharpBounds
