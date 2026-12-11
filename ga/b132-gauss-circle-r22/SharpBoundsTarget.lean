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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ga/b132-gauss-circle-r22/ (exclude .lake/) -/


namespace SharpBounds

/-- Gauss Circle Lattice Point Count N(22) ≥ C (Exact 1517) (Exact lattice points in disk of radius R = 22 (vs πR² ≈ 1520.53)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.filter (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 ≤ (22 : ℤ) ^ 2)
    ((Finset.Icc (-(22 : ℤ)) 22) ×ˢ (Finset.Icc (-(22 : ℤ)) 22))).card : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (1517) := by
  unfold target_pred
  let I : Finset ℤ := Finset.Icc (-(22 : ℤ)) 22
  let s := (I ×ˢ I).filter (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 ≤ (22 : ℤ) ^ 2)
  let g (x : ℤ) := (I.filter (fun y => x ^ 2 + y ^ 2 ≤ (22 : ℤ) ^ 2)).card
  have hrows (x : ℤ) (hx : x ∈ I) : (s.filter (fun p => p.1 = x)).card = g x := by
    have he : s.filter (fun p => p.1 = x) =
        ({x} : Finset ℤ) ×ˢ I.filter (fun y => x ^ 2 + y ^ 2 ≤ (22 : ℤ) ^ 2) := by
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
  have hi : I = Finset.Ico (-(22 : ℤ)) 23 := by
    ext x
    simp only [I, Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hsplit (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
      (∑ x ∈ Finset.Ico a c, g x) = (∑ x ∈ Finset.Ico a b, g x) + ∑ x ∈ Finset.Ico b c, g x := by
    rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c)]
  have h0 : (∑ x ∈ Finset.Ico (-22 : ℤ) (-19 : ℤ), g x) = 33 := by rfl
  have h1 : (∑ x ∈ Finset.Ico (-19 : ℤ) (-16 : ℤ), g x) = 75 := by rfl
  have h2 : (∑ x ∈ Finset.Ico (-16 : ℤ) (-13 : ℤ), g x) = 97 := by rfl
  have h3 : (∑ x ∈ Finset.Ico (-13 : ℤ) (-10 : ℤ), g x) = 111 := by rfl
  have h4 : (∑ x ∈ Finset.Ico (-10 : ℤ) (-7 : ℤ), g x) = 121 := by rfl
  have h5 : (∑ x ∈ Finset.Ico (-7 : ℤ) (-4 : ℤ), g x) = 127 := by rfl
  have h6 : (∑ x ∈ Finset.Ico (-4 : ℤ) (-1 : ℤ), g x) = 129 := by rfl
  have h7 : (∑ x ∈ Finset.Ico (-1 : ℤ) (2 : ℤ), g x) = 131 := by rfl
  have h8 : (∑ x ∈ Finset.Ico (2 : ℤ) (5 : ℤ), g x) = 129 := by rfl
  have h9 : (∑ x ∈ Finset.Ico (5 : ℤ) (8 : ℤ), g x) = 127 := by rfl
  have h10 : (∑ x ∈ Finset.Ico (8 : ℤ) (11 : ℤ), g x) = 121 := by rfl
  have h11 : (∑ x ∈ Finset.Ico (11 : ℤ) (14 : ℤ), g x) = 111 := by rfl
  have h12 : (∑ x ∈ Finset.Ico (14 : ℤ) (17 : ℤ), g x) = 97 := by rfl
  have h13 : (∑ x ∈ Finset.Ico (17 : ℤ) (20 : ℤ), g x) = 75 := by rfl
  have h14 : (∑ x ∈ Finset.Ico (20 : ℤ) (23 : ℤ), g x) = 33 := by rfl
  have hcalc : (∑ x ∈ I, g x) = 1517 := by
    rw [hi] <;> norm_num only [hsplit (-22) (-19) 23 (by norm_num) (by norm_num),
      hsplit (-19) (-16) 23 (by norm_num) (by norm_num),
      hsplit (-16) (-13) 23 (by norm_num) (by norm_num),
      hsplit (-13) (-10) 23 (by norm_num) (by norm_num),
      hsplit (-10) (-7) 23 (by norm_num) (by norm_num),
      hsplit (-7) (-4) 23 (by norm_num) (by norm_num),
      hsplit (-4) (-1) 23 (by norm_num) (by norm_num),
      hsplit (-1) (2) 23 (by norm_num) (by norm_num),
      hsplit (2) (5) 23 (by norm_num) (by norm_num),
      hsplit (5) (8) 23 (by norm_num) (by norm_num),
      hsplit (8) (11) 23 (by norm_num) (by norm_num),
      hsplit (11) (14) 23 (by norm_num) (by norm_num),
      hsplit (14) (17) 23 (by norm_num) (by norm_num),
      hsplit (17) (20) 23 (by norm_num) (by norm_num),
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
      h14]
  have hcard : s.card = 1517 := hf.symm.trans ((Finset.sum_congr rfl hrows).trans hcalc)
  change 1517 ≤ (s.card : ℝ)
  norm_num [hcard]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
