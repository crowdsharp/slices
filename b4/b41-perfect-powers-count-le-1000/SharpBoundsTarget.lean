/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pe/b41-perfect-powers-count-le-1000/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Perfect-Power Counting Function #{1 ≤ n ≤ 1000 : n = 1 or ∃ m ≥ 2, k ≥ 2, m^k = n} ≥ C (`|{1 <= n <= 1000 : exists m >= 1, k >= 2, m^k = n}| >= C  (35 -> sharp 41)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 1000).filter (fun n => ∃ m ∈ Finset.Icc 1 32, ∃ k ∈ Finset.Icc 2 10, m ^ k = n)).card : ℕ) : ℝ)

private def representations : List (ℕ × ℕ × ℕ) := [
  (1, 1, 2), (4, 2, 2), (8, 2, 3), (9, 3, 2), (16, 2, 4), (25, 5, 2),
  (27, 3, 3), (32, 2, 5), (36, 6, 2), (49, 7, 2), (64, 2, 6), (81, 3, 4),
  (100, 10, 2), (121, 11, 2), (125, 5, 3), (128, 2, 7), (144, 12, 2), (169, 13, 2),
  (196, 14, 2), (216, 6, 3), (225, 15, 2), (243, 3, 5), (256, 2, 8), (289, 17, 2),
  (324, 18, 2), (343, 7, 3), (361, 19, 2), (400, 20, 2), (441, 21, 2), (484, 22, 2),
  (512, 2, 9), (529, 23, 2), (576, 24, 2), (625, 5, 4), (676, 26, 2), (729, 3, 6),
  (784, 28, 2), (841, 29, 2), (900, 30, 2), (961, 31, 2), (1000, 10, 3)
]

private def values : List ℕ := representations.map Prod.fst

private def validRep (r : ℕ × ℕ × ℕ) : Bool :=
  decide (1 ≤ r.1 ∧ r.1 ≤ 1000 ∧ 1 ≤ r.2.1 ∧ r.2.1 ≤ 32 ∧
    2 ≤ r.2.2 ∧ r.2.2 ≤ 10 ∧ r.2.1 ^ r.2.2 = r.1)

private theorem representations_valid : representations.all validRep = true := by
  decide +kernel

private def coverRow (i : ℕ) : Bool :=
  let n := (i/9+1)^(i%9+2)
  if n ≤ 1000 then values.contains n else true

set_option maxRecDepth 4096 in
private theorem rows_covered : (List.range 288).all coverRow = true := by
  decide +kernel

private theorem exact_count :
    ((Finset.Icc 1 1000).filter (fun n => ∃ m ∈ Finset.Icc 1 32,
      ∃ k ∈ Finset.Icc 2 10, m^k=n)).card = 41 := by
  have hcard : values.toFinset.card = 41 := by decide +kernel
  have eq : (Finset.Icc 1 1000).filter (fun n => ∃ m ∈ Finset.Icc 1 32,
      ∃ k ∈ Finset.Icc 2 10, m^k=n) = values.toFinset := by
    ext n
    constructor
    · intro hn
      obtain ⟨hn, m, hm, k, hk, he⟩ := Finset.mem_filter.mp hn
      have ⟨hm₁,hm₂⟩ := Finset.mem_Icc.mp hm
      have ⟨hk₁,hk₂⟩ := Finset.mem_Icc.mp hk
      let i := (m-1)*9+(k-2)
      have hi : i < 288 := by dsimp [i]; omega
      have hm' : i/9+1=m := by dsimp [i]; omega
      have hk' : i%9+2=k := by dsimp [i]; omega
      have hc := List.all_eq_true.mp rows_covered i (List.mem_range.mpr hi)
      unfold coverRow at hc
      rw [hm',hk',he,ite_eq_left (Finset.mem_Icc.mp hn).2] at hc
      exact List.mem_toFinset.mpr (List.contains_iff_mem.mp hc)
    · intro hn
      obtain ⟨⟨n,m,k⟩,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
      have hc := List.all_eq_true.mp representations_valid (n,m,k) hr
      obtain ⟨hn₁,hn₂,hm₁,hm₂,hk₁,hk₂,he⟩ :=
        (of_decide_eq_true hc : 1 ≤ n ∧ n ≤ 1000 ∧ 1 ≤ m ∧ m ≤ 32 ∧
          2 ≤ k ∧ k ≤ 10 ∧ m^k=n)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn₁,hn₂⟩,
        m,Finset.mem_Icc.mpr ⟨hm₁,hm₂⟩,k,Finset.mem_Icc.mpr ⟨hk₁,hk₂⟩,he⟩
  rw [eq,hcard]

theorem target_bound : target_pred 41 := by
  unfold target_pred
  rw [exact_count]
  norm_num

theorem coefficient_ceiling (C : ℝ) (h : target_pred C) : C ≤ 41 := by
  unfold target_pred at h
  rw [exact_count] at h
  exact h

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
