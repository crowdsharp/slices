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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ga/b132-gauss-circle-r12/ (exclude .lake/) -/


namespace SharpBounds

/-- Gauss Circle Lattice Point Count N(12) ≥ C (Exact 441) (Exact lattice points in disk of radius R = 12 (vs πR² ≈ 452.39)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.filter (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 ≤ (12 : ℤ) ^ 2)
    ((Finset.Icc (-(12 : ℤ)) 12) ×ˢ (Finset.Icc (-(12 : ℤ)) 12))).card : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (441) := by
  unfold target_pred
  let I : Finset ℤ := Finset.Icc (-(12 : ℤ)) 12
  let s := (I ×ˢ I).filter (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 ≤ (12 : ℤ) ^ 2)
  let g (x : ℤ) := (I.filter (fun y => x ^ 2 + y ^ 2 ≤ (12 : ℤ) ^ 2)).card
  have hrows (x : ℤ) (hx : x ∈ I) : (s.filter (fun p => p.1 = x)).card = g x := by
    have he : s.filter (fun p => p.1 = x) =
        ({x} : Finset ℤ) ×ˢ I.filter (fun y => x ^ 2 + y ^ 2 ≤ (12 : ℤ) ^ 2) := by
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
  have hi : I = Finset.Ico (-(12 : ℤ)) 13 := by
    ext x
    simp only [I, Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hsplit (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
      (∑ x ∈ Finset.Ico a c, g x) = (∑ x ∈ Finset.Ico a b, g x) + ∑ x ∈ Finset.Ico b c, g x := by
    rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c)]
  have h0 : (∑ x ∈ Finset.Ico (-12 : ℤ) (-9 : ℤ), g x) = 23 := by rfl
  have h1 : (∑ x ∈ Finset.Ico (-9 : ℤ) (-6 : ℤ), g x) = 51 := by rfl
  have h2 : (∑ x ∈ Finset.Ico (-6 : ℤ) (-3 : ℤ), g x) = 65 := by rfl
  have h3 : (∑ x ∈ Finset.Ico (-3 : ℤ) (0 : ℤ), g x) = 69 := by rfl
  have h4 : (∑ x ∈ Finset.Ico (0 : ℤ) (3 : ℤ), g x) = 71 := by rfl
  have h5 : (∑ x ∈ Finset.Ico (3 : ℤ) (6 : ℤ), g x) = 67 := by rfl
  have h6 : (∑ x ∈ Finset.Ico (6 : ℤ) (9 : ℤ), g x) = 57 := by rfl
  have h7 : (∑ x ∈ Finset.Ico (9 : ℤ) (12 : ℤ), g x) = 37 := by rfl
  have h8 : (∑ x ∈ Finset.Ico (12 : ℤ) (13 : ℤ), g x) = 1 := by rfl
  have hcalc : (∑ x ∈ I, g x) = 441 := by
    rw [hi] <;> norm_num only [hsplit (-12) (-9) 13 (by norm_num) (by norm_num),
      hsplit (-9) (-6) 13 (by norm_num) (by norm_num),
      hsplit (-6) (-3) 13 (by norm_num) (by norm_num),
      hsplit (-3) (0) 13 (by norm_num) (by norm_num),
      hsplit (0) (3) 13 (by norm_num) (by norm_num),
      hsplit (3) (6) 13 (by norm_num) (by norm_num),
      hsplit (6) (9) 13 (by norm_num) (by norm_num),
      hsplit (9) (12) 13 (by norm_num) (by norm_num),
      h0,
      h1,
      h2,
      h3,
      h4,
      h5,
      h6,
      h7,
      h8]
  have hcard : s.card = 441 := hf.symm.trans ((Finset.sum_congr rfl hrows).trans hcalc)
  change 441 ≤ (s.card : ℝ)
  norm_num [hcard]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
