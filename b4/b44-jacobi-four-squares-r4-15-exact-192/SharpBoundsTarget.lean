/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ja/b44-jacobi-four-squares-r4-15-exact-192/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Lemmas

namespace SharpBounds

/-- Jacobi Four-Squares Multiplicity r₄(15) = #{(x,y,z,w) ∈ ℤ⁴ : x² + y² + z² + w² = 15} ≥ C (Exact 192) (`|{(x,y,z,w) in Z^4 : x^2 + y^2 + z^2 + w^2 = 15}| >= C  (128 -> sharp 192 = 8 * sigma(15))`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc (-4 : ℤ) 4 ×ˢ (Finset.Icc (-4 : ℤ) 4 ×ˢ (Finset.Icc (-4 : ℤ) 4 ×ˢ Finset.Icc (-4 : ℤ) 4))).filter (fun xyzw => xyzw.1 ^ 2 + xyzw.2.1 ^ 2 + xyzw.2.2.1 ^ 2 + xyzw.2.2.2 ^ 2 = 15)).card : ℕ) : ℝ)

private abbrev Quad := ℤ × ℤ × ℤ × ℤ
private def q (a b c d : ℤ) : Quad := (a,b,c,d)

private def block0 : List Quad := [q (-3) (-2) (-1) (-1),
  q (-3) (-2) (-1) 1,
  q (-3) (-2) 1 (-1),
  q (-3) (-2) 1 1,
  q (-3) (-1) (-2) (-1),
  q (-3) (-1) (-2) 1,
  q (-3) (-1) (-1) (-2),
  q (-3) (-1) (-1) 2,
  q (-3) (-1) 1 (-2),
  q (-3) (-1) 1 2,
  q (-3) (-1) 2 (-1),
  q (-3) (-1) 2 1,
  q (-3) 1 (-2) (-1),
  q (-3) 1 (-2) 1,
  q (-3) 1 (-1) (-2),
  q (-3) 1 (-1) 2]

private def block1 : List Quad := [q (-3) 1 1 (-2),
  q (-3) 1 1 2,
  q (-3) 1 2 (-1),
  q (-3) 1 2 1,
  q (-3) 2 (-1) (-1),
  q (-3) 2 (-1) 1,
  q (-3) 2 1 (-1),
  q (-3) 2 1 1,
  q (-2) (-3) (-1) (-1),
  q (-2) (-3) (-1) 1,
  q (-2) (-3) 1 (-1),
  q (-2) (-3) 1 1,
  q (-2) (-1) (-3) (-1),
  q (-2) (-1) (-3) 1,
  q (-2) (-1) (-1) (-3),
  q (-2) (-1) (-1) 3]

private def block2 : List Quad := [q (-2) (-1) 1 (-3),
  q (-2) (-1) 1 3,
  q (-2) (-1) 3 (-1),
  q (-2) (-1) 3 1,
  q (-2) 1 (-3) (-1),
  q (-2) 1 (-3) 1,
  q (-2) 1 (-1) (-3),
  q (-2) 1 (-1) 3,
  q (-2) 1 1 (-3),
  q (-2) 1 1 3,
  q (-2) 1 3 (-1),
  q (-2) 1 3 1,
  q (-2) 3 (-1) (-1),
  q (-2) 3 (-1) 1,
  q (-2) 3 1 (-1),
  q (-2) 3 1 1]

private def block3 : List Quad := [q (-1) (-3) (-2) (-1),
  q (-1) (-3) (-2) 1,
  q (-1) (-3) (-1) (-2),
  q (-1) (-3) (-1) 2,
  q (-1) (-3) 1 (-2),
  q (-1) (-3) 1 2,
  q (-1) (-3) 2 (-1),
  q (-1) (-3) 2 1,
  q (-1) (-2) (-3) (-1),
  q (-1) (-2) (-3) 1,
  q (-1) (-2) (-1) (-3),
  q (-1) (-2) (-1) 3,
  q (-1) (-2) 1 (-3),
  q (-1) (-2) 1 3,
  q (-1) (-2) 3 (-1),
  q (-1) (-2) 3 1]

private def block4 : List Quad := [q (-1) (-1) (-3) (-2),
  q (-1) (-1) (-3) 2,
  q (-1) (-1) (-2) (-3),
  q (-1) (-1) (-2) 3,
  q (-1) (-1) 2 (-3),
  q (-1) (-1) 2 3,
  q (-1) (-1) 3 (-2),
  q (-1) (-1) 3 2,
  q (-1) 1 (-3) (-2),
  q (-1) 1 (-3) 2,
  q (-1) 1 (-2) (-3),
  q (-1) 1 (-2) 3,
  q (-1) 1 2 (-3),
  q (-1) 1 2 3,
  q (-1) 1 3 (-2),
  q (-1) 1 3 2]

private def block5 : List Quad := [q (-1) 2 (-3) (-1),
  q (-1) 2 (-3) 1,
  q (-1) 2 (-1) (-3),
  q (-1) 2 (-1) 3,
  q (-1) 2 1 (-3),
  q (-1) 2 1 3,
  q (-1) 2 3 (-1),
  q (-1) 2 3 1,
  q (-1) 3 (-2) (-1),
  q (-1) 3 (-2) 1,
  q (-1) 3 (-1) (-2),
  q (-1) 3 (-1) 2,
  q (-1) 3 1 (-2),
  q (-1) 3 1 2,
  q (-1) 3 2 (-1),
  q (-1) 3 2 1]

private def block6 : List Quad := [q 1 (-3) (-2) (-1),
  q 1 (-3) (-2) 1,
  q 1 (-3) (-1) (-2),
  q 1 (-3) (-1) 2,
  q 1 (-3) 1 (-2),
  q 1 (-3) 1 2,
  q 1 (-3) 2 (-1),
  q 1 (-3) 2 1,
  q 1 (-2) (-3) (-1),
  q 1 (-2) (-3) 1,
  q 1 (-2) (-1) (-3),
  q 1 (-2) (-1) 3,
  q 1 (-2) 1 (-3),
  q 1 (-2) 1 3,
  q 1 (-2) 3 (-1),
  q 1 (-2) 3 1]

private def block7 : List Quad := [q 1 (-1) (-3) (-2),
  q 1 (-1) (-3) 2,
  q 1 (-1) (-2) (-3),
  q 1 (-1) (-2) 3,
  q 1 (-1) 2 (-3),
  q 1 (-1) 2 3,
  q 1 (-1) 3 (-2),
  q 1 (-1) 3 2,
  q 1 1 (-3) (-2),
  q 1 1 (-3) 2,
  q 1 1 (-2) (-3),
  q 1 1 (-2) 3,
  q 1 1 2 (-3),
  q 1 1 2 3,
  q 1 1 3 (-2),
  q 1 1 3 2]

private def block8 : List Quad := [q 1 2 (-3) (-1),
  q 1 2 (-3) 1,
  q 1 2 (-1) (-3),
  q 1 2 (-1) 3,
  q 1 2 1 (-3),
  q 1 2 1 3,
  q 1 2 3 (-1),
  q 1 2 3 1,
  q 1 3 (-2) (-1),
  q 1 3 (-2) 1,
  q 1 3 (-1) (-2),
  q 1 3 (-1) 2,
  q 1 3 1 (-2),
  q 1 3 1 2,
  q 1 3 2 (-1),
  q 1 3 2 1]

private def block9 : List Quad := [q 2 (-3) (-1) (-1),
  q 2 (-3) (-1) 1,
  q 2 (-3) 1 (-1),
  q 2 (-3) 1 1,
  q 2 (-1) (-3) (-1),
  q 2 (-1) (-3) 1,
  q 2 (-1) (-1) (-3),
  q 2 (-1) (-1) 3,
  q 2 (-1) 1 (-3),
  q 2 (-1) 1 3,
  q 2 (-1) 3 (-1),
  q 2 (-1) 3 1,
  q 2 1 (-3) (-1),
  q 2 1 (-3) 1,
  q 2 1 (-1) (-3),
  q 2 1 (-1) 3]

private def block10 : List Quad := [q 2 1 1 (-3),
  q 2 1 1 3,
  q 2 1 3 (-1),
  q 2 1 3 1,
  q 2 3 (-1) (-1),
  q 2 3 (-1) 1,
  q 2 3 1 (-1),
  q 2 3 1 1,
  q 3 (-2) (-1) (-1),
  q 3 (-2) (-1) 1,
  q 3 (-2) 1 (-1),
  q 3 (-2) 1 1,
  q 3 (-1) (-2) (-1),
  q 3 (-1) (-2) 1,
  q 3 (-1) (-1) (-2),
  q 3 (-1) (-1) 2]

private def block11 : List Quad := [q 3 (-1) 1 (-2),
  q 3 (-1) 1 2,
  q 3 (-1) 2 (-1),
  q 3 (-1) 2 1,
  q 3 1 (-2) (-1),
  q 3 1 (-2) 1,
  q 3 1 (-1) (-2),
  q 3 1 (-1) 2,
  q 3 1 1 (-2),
  q 3 1 1 2,
  q 3 1 2 (-1),
  q 3 1 2 1,
  q 3 2 (-1) (-1),
  q 3 2 (-1) 1,
  q 3 2 1 (-1),
  q 3 2 1 1]

private def solutions : List Quad := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11

private def coordinateCheck (v : Quad) : Bool :=
  decide ((-4 ≤ v.1 ∧ v.1 ≤ 4) ∧ (-4 ≤ v.2.1 ∧ v.2.1 ≤ 4) ∧
      (-4 ≤ v.2.2.1 ∧ v.2.2.1 ≤ 4) ∧ (-4 ≤ v.2.2.2 ∧ v.2.2.2 ≤ 4) ∧
      v.1^2+v.2.1^2+v.2.2.1^2+v.2.2.2^2 = 15)

private theorem checked0 : block0.all coordinateCheck = true := by decide +kernel
private theorem checked1 : block1.all coordinateCheck = true := by decide +kernel
private theorem checked2 : block2.all coordinateCheck = true := by decide +kernel
private theorem checked3 : block3.all coordinateCheck = true := by decide +kernel
private theorem checked4 : block4.all coordinateCheck = true := by decide +kernel
private theorem checked5 : block5.all coordinateCheck = true := by decide +kernel
private theorem checked6 : block6.all coordinateCheck = true := by decide +kernel
private theorem checked7 : block7.all coordinateCheck = true := by decide +kernel
private theorem checked8 : block8.all coordinateCheck = true := by decide +kernel
private theorem checked9 : block9.all coordinateCheck = true := by decide +kernel
private theorem checked10 : block10.all coordinateCheck = true := by decide +kernel
private theorem checked11 : block11.all coordinateCheck = true := by decide +kernel

private theorem listed_properties (v : Quad) (hv : v ∈ solutions) :
    (-4 ≤ v.1 ∧ v.1 ≤ 4) ∧ (-4 ≤ v.2.1 ∧ v.2.1 ≤ 4) ∧
      (-4 ≤ v.2.2.1 ∧ v.2.2.1 ≤ 4) ∧ (-4 ≤ v.2.2.2 ∧ v.2.2.2 ≤ 4) ∧
      v.1^2+v.2.1^2+v.2.2.1^2+v.2.2.2^2 = 15 := by
  have h : solutions.all coordinateCheck = true := by
    simp only [solutions,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,Bool.and_self]
  exact of_decide_eq_true (List.all_eq_true.mp h v hv)

private theorem included : ∀ v ∈ solutions.toFinset,
    v ∈ ((Finset.Icc (-4 : ℤ) 4 ×ˢ (Finset.Icc (-4 : ℤ) 4 ×ˢ (Finset.Icc (-4 : ℤ) 4 ×ˢ Finset.Icc (-4 : ℤ) 4))).filter
       (fun xyzw => xyzw.1 ^ 2 + xyzw.2.1 ^ 2 + xyzw.2.2.1 ^ 2 + xyzw.2.2.2 ^ 2 = 15)) := by
  intro v hv
  have h := listed_properties v (List.mem_toFinset.mp hv)
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
  rcases h with ⟨ha,hb,hc,hd,he⟩
  exact ⟨⟨ha,hb,hc,hd⟩,he⟩

set_option maxRecDepth 4096 in
theorem target_bound : target_pred 192 := by
  have hcard : solutions.toFinset.card = 192 := by decide +kernel
  have h := Finset.card_le_card included
  rw [hcard] at h
  unfold target_pred
  exact_mod_cast h

#print axioms target_bound

end SharpBounds
