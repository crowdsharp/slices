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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ga/b132-gauss-circle-r20/ (exclude .lake/) -/


namespace SharpBounds

/-- Gauss Circle Lattice Point Count N(20) ≥ C (Exact 1257) (Exact lattice points in disk of radius R = 20 (vs πR² ≈ 1256.64)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.filter (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 ≤ (20 : ℤ) ^ 2)
    ((Finset.Icc (-(20 : ℤ)) 20) ×ˢ (Finset.Icc (-(20 : ℤ)) 20))).card : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (1257) := by
  unfold target_pred
  let I : Finset ℤ := Finset.Icc (-(20 : ℤ)) 20
  let s := (I ×ˢ I).filter (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 ≤ (20 : ℤ) ^ 2)
  let g (x : ℤ) := (I.filter (fun y => x ^ 2 + y ^ 2 ≤ (20 : ℤ) ^ 2)).card
  have hrows (x : ℤ) (hx : x ∈ I) : (s.filter (fun p => p.1 = x)).card = g x := by
    have he : s.filter (fun p => p.1 = x) =
        ({x} : Finset ℤ) ×ˢ I.filter (fun y => x ^ 2 + y ^ 2 ≤ (20 : ℤ) ^ 2) := by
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
  have hi : I = Finset.Ico (-(20 : ℤ)) 21 := by
    ext x
    simp only [I, Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hsplit (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
      (∑ x ∈ Finset.Ico a c, g x) = (∑ x ∈ Finset.Ico a b, g x) + ∑ x ∈ Finset.Ico b c, g x := by
    rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c)]
  have h0 : (∑ x ∈ Finset.Ico (-20 : ℤ) (-17 : ℤ), g x) = 31 := by rfl
  have h1 : (∑ x ∈ Finset.Ico (-17 : ℤ) (-14 : ℤ), g x) = 73 := by rfl
  have h2 : (∑ x ∈ Finset.Ico (-14 : ℤ) (-11 : ℤ), g x) = 93 := by rfl
  have h3 : (∑ x ∈ Finset.Ico (-11 : ℤ) (-8 : ℤ), g x) = 103 := by rfl
  have h4 : (∑ x ∈ Finset.Ico (-8 : ℤ) (-5 : ℤ), g x) = 113 := by rfl
  have h5 : (∑ x ∈ Finset.Ico (-5 : ℤ) (-2 : ℤ), g x) = 117 := by rfl
  have h6 : (∑ x ∈ Finset.Ico (-2 : ℤ) (1 : ℤ), g x) = 119 := by rfl
  have h7 : (∑ x ∈ Finset.Ico (1 : ℤ) (4 : ℤ), g x) = 117 := by rfl
  have h8 : (∑ x ∈ Finset.Ico (4 : ℤ) (7 : ℤ), g x) = 117 := by rfl
  have h9 : (∑ x ∈ Finset.Ico (7 : ℤ) (10 : ℤ), g x) = 109 := by rfl
  have h10 : (∑ x ∈ Finset.Ico (10 : ℤ) (13 : ℤ), g x) = 101 := by rfl
  have h11 : (∑ x ∈ Finset.Ico (13 : ℤ) (16 : ℤ), g x) = 87 := by rfl
  have h12 : (∑ x ∈ Finset.Ico (16 : ℤ) (19 : ℤ), g x) = 63 := by rfl
  have h13 : (∑ x ∈ Finset.Ico (19 : ℤ) (21 : ℤ), g x) = 14 := by rfl
  have hcalc : (∑ x ∈ I, g x) = 1257 := by
    rw [hi] <;> norm_num only [hsplit (-20) (-17) 21 (by norm_num) (by norm_num),
      hsplit (-17) (-14) 21 (by norm_num) (by norm_num),
      hsplit (-14) (-11) 21 (by norm_num) (by norm_num),
      hsplit (-11) (-8) 21 (by norm_num) (by norm_num),
      hsplit (-8) (-5) 21 (by norm_num) (by norm_num),
      hsplit (-5) (-2) 21 (by norm_num) (by norm_num),
      hsplit (-2) (1) 21 (by norm_num) (by norm_num),
      hsplit (1) (4) 21 (by norm_num) (by norm_num),
      hsplit (4) (7) 21 (by norm_num) (by norm_num),
      hsplit (7) (10) 21 (by norm_num) (by norm_num),
      hsplit (10) (13) 21 (by norm_num) (by norm_num),
      hsplit (13) (16) 21 (by norm_num) (by norm_num),
      hsplit (16) (19) 21 (by norm_num) (by norm_num),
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
      h13]
  have hcard : s.card = 1257 := hf.symm.trans ((Finset.sum_congr rfl hrows).trans hcalc)
  change 1257 ≤ (s.card : ℝ)
  norm_num [hcard]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
