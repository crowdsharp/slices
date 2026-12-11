module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ga/b132-gauss-circle-r24/ (exclude .lake/) -/


namespace SharpBounds

/-- Gauss Circle Lattice Point Count N(24) ≥ C (Exact 1793) (Exact lattice points in disk of radius R = 24 (vs πR² ≈ 1809.56)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.filter (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 ≤ (24 : ℤ) ^ 2)
    ((Finset.Icc (-(24 : ℤ)) 24) ×ˢ (Finset.Icc (-(24 : ℤ)) 24))).card : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (1793) := by
  unfold target_pred
  let I : Finset ℤ := Finset.Icc (-(24 : ℤ)) 24
  let s := (I ×ˢ I).filter (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 ≤ (24 : ℤ) ^ 2)
  let g (x : ℤ) := (I.filter (fun y => x ^ 2 + y ^ 2 ≤ (24 : ℤ) ^ 2)).card
  have hrows (x : ℤ) (hx : x ∈ I) : (s.filter (fun p => p.1 = x)).card = g x := by
    have he : s.filter (fun p => p.1 = x) =
        ({x} : Finset ℤ) ×ˢ I.filter (fun y => x ^ 2 + y ^ 2 ≤ (24 : ℤ) ^ 2) := by
      ext p
      rcases p with ⟨a, b⟩
      simp only [s, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨_, hb⟩, hab⟩, rfl⟩
        exact ⟨rfl, hb, hab⟩
      · rintro ⟨rfl, hb, hab⟩
        exact ⟨⟨⟨hx, hb⟩, hab⟩, rfl⟩
    rw [he, Finset.card_product, Finset.card_singleton, one_mul]
  have hkeep : s.filter (fun p => p.1 ∈ I) = s := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hf := Finset.sum_card_fiberwise_eq_card_filter s I Prod.fst
  rw [hkeep] at hf
  have hi : I = Finset.Ico (-(24 : ℤ)) 25 := by
    ext x
    simp only [I, Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hsplit (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
      (∑ x ∈ Finset.Ico a c, g x) = (∑ x ∈ Finset.Ico a b, g x) + ∑ x ∈ Finset.Ico b c, g x := by
    rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c)]
  have h0 : (∑ x ∈ Finset.Ico (-24 : ℤ) (-21 : ℤ), g x) = 33 := by rfl
  have h1 : (∑ x ∈ Finset.Ico (-21 : ℤ) (-18 : ℤ), g x) = 79 := by rfl
  have h2 : (∑ x ∈ Finset.Ico (-18 : ℤ) (-15 : ℤ), g x) = 99 := by rfl
  have h3 : (∑ x ∈ Finset.Ico (-15 : ℤ) (-12 : ℤ), g x) = 117 := by rfl
  have h4 : (∑ x ∈ Finset.Ico (-12 : ℤ) (-9 : ℤ), g x) = 127 := by rfl
  have h5 : (∑ x ∈ Finset.Ico (-9 : ℤ) (-6 : ℤ), g x) = 135 := by rfl
  have h6 : (∑ x ∈ Finset.Ico (-6 : ℤ) (-3 : ℤ), g x) = 141 := by rfl
  have h7 : (∑ x ∈ Finset.Ico (-3 : ℤ) (0 : ℤ), g x) = 141 := by rfl
  have h8 : (∑ x ∈ Finset.Ico (0 : ℤ) (3 : ℤ), g x) = 143 := by rfl
  have h9 : (∑ x ∈ Finset.Ico (3 : ℤ) (6 : ℤ), g x) = 141 := by rfl
  have h10 : (∑ x ∈ Finset.Ico (6 : ℤ) (9 : ℤ), g x) = 137 := by rfl
  have h11 : (∑ x ∈ Finset.Ico (9 : ℤ) (12 : ℤ), g x) = 131 := by rfl
  have h12 : (∑ x ∈ Finset.Ico (12 : ℤ) (15 : ℤ), g x) = 121 := by rfl
  have h13 : (∑ x ∈ Finset.Ico (15 : ℤ) (18 : ℤ), g x) = 105 := by rfl
  have h14 : (∑ x ∈ Finset.Ico (18 : ℤ) (21 : ℤ), g x) = 87 := by rfl
  have h15 : (∑ x ∈ Finset.Ico (21 : ℤ) (24 : ℤ), g x) = 55 := by rfl
  have h16 : (∑ x ∈ Finset.Ico (24 : ℤ) (25 : ℤ), g x) = 1 := by rfl
  have hcalc : (∑ x ∈ I, g x) = 1793 := by
    rw [hi] <;> norm_num only [hsplit (-24) (-21) 25 (by norm_num) (by norm_num),
      hsplit (-21) (-18) 25 (by norm_num) (by norm_num),
      hsplit (-18) (-15) 25 (by norm_num) (by norm_num),
      hsplit (-15) (-12) 25 (by norm_num) (by norm_num),
      hsplit (-12) (-9) 25 (by norm_num) (by norm_num),
      hsplit (-9) (-6) 25 (by norm_num) (by norm_num),
      hsplit (-6) (-3) 25 (by norm_num) (by norm_num),
      hsplit (-3) (0) 25 (by norm_num) (by norm_num),
      hsplit (0) (3) 25 (by norm_num) (by norm_num),
      hsplit (3) (6) 25 (by norm_num) (by norm_num),
      hsplit (6) (9) 25 (by norm_num) (by norm_num),
      hsplit (9) (12) 25 (by norm_num) (by norm_num),
      hsplit (12) (15) 25 (by norm_num) (by norm_num),
      hsplit (15) (18) 25 (by norm_num) (by norm_num),
      hsplit (18) (21) 25 (by norm_num) (by norm_num),
      hsplit (21) (24) 25 (by norm_num) (by norm_num),
      h0,
      h1,
      h2,
      h3,
      h4,
      h5,
      h6,
      h7,
      h8,
      h9,
      h10,
      h11,
      h12,
      h13,
      h14,
      h15,
      h16]
  have hcard : s.card = 1793 := hf.symm.trans ((Finset.sum_congr rfl hrows).trans hcalc)
  change 1793 ≤ (s.card : ℝ)
  norm_num [hcard]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
