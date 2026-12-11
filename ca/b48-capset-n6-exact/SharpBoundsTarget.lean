/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b48-capset-n6-exact/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec for cap set size `r_3(𝔽_3^6) ≥ C`:
    existence of a subset `A ⊆ (Fin 6 → ZMod 3)` of size `≥ C` containing no 3 distinct collinear points (`x + y + z = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ A : Finset (Fin 6 → ZMod 3), C ≤ (A.card : ℝ) ∧
    ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y ∧ y = z

/-- Coordinate data from Daniel Munro's published 112-point cap certificate. -/
private def codes : List ℕ := [279, 522, 117, 198, 306, 549, 144, 225, 288, 531, 126, 207, 315, 558, 153, 234, 327, 570, 408, 651, 111, 192, 138, 219, 255, 498, 264, 507, 330, 573, 411, 654, 114, 195, 141, 222, 258, 501, 267, 510, 325, 568, 406, 649, 271, 514, 298, 541, 91, 172, 100, 181, 31, 58, 13, 364, 688, 634, 472, 22, 616, 454, 400, 724, 34, 61, 16, 610, 448, 394, 718, 25, 376, 700, 646, 484, 326, 569, 407, 650, 272, 515, 299, 542, 92, 173, 101, 182, 32, 59, 14, 608, 446, 392, 716, 23, 374, 698, 644, 482, 35, 62, 17, 368, 692, 638, 476, 26, 620, 458, 404, 728]

private def member (code : ℕ) : Bool := (1501981063492961411952637445447124447754428995474048756391141281132566834771754234672320410453904927893965483302964397750490341890341595995365955859177605172773525863330701837985157925227981851649532767068699542662897664 : ℕ).testBit code
private def point (id : ℕ) (i : Fin 6) : ZMod 3 := (id / 3 ^ i.val % 3 : ℕ)

private def tag (x : Fin 6 → ZMod 3) : ℕ :=
  (List.finRange 6).foldl (fun acc i => acc + (x i).val * 3 ^ i.val) 0

set_option maxRecDepth 4096 in
private theorem codes_ok :
    codes.all (fun a => decide (tag (point a) = a) && member a) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem verify_pairs :
    codes.all (fun a =>
      codes.all (fun b => decide (a = b) || !(member (tag (-(point a + point b)))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem target_bound : target_pred 112 := by
  let ids := codes.toFinset
  have hcard : ids.card = 112 := by
    change codes.toFinset.card = 112
    decide +kernel
  have hcode (a : ℕ) (ha : a ∈ codes) : tag (point a) = a ∧ member a = true := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using (List.all_eq_true.mp codes_ok a ha)
  have hinj : Set.InjOn point (↑ids : Set ℕ) := by
    intro a ha b hb eq
    rw [← (hcode a (List.mem_toFinset.mp ha)).1,
      ← (hcode b (List.mem_toFinset.mp hb)).1, eq]
  refine ⟨ids.image point, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hcard]
    norm_num
  · intro x hx y hy z hz h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    have hz : point c = -(point a + point b) :=
      (eq_neg_iff_add_eq_zero).mpr (by rwa [add_comm (point c)])
    by_cases hab : a = b
    · subst b
      have hdouble : ∀ x : ZMod 3, -(x + x) = x := by decide
      have hh : -(point a + point a) = point a := by
        funext i
        exact hdouble (point a i)
      exact ⟨rfl, (hz.trans hh).symm⟩
    · have h1 := List.all_eq_true.mp verify_pairs a (List.mem_toFinset.mp ha)
      have h2 := List.all_eq_true.mp h1 b (List.mem_toFinset.mp hb)
      have hno : member (tag (-(point a + point b))) = false := by
        simpa [hab] using h2
      have hc' := hcode c (List.mem_toFinset.mp hc)
      rw [← hz, hc'.1, hc'.2] at hno
      exact False.elim (Bool.noConfusion hno)

#print axioms target_bound

end SharpBounds
