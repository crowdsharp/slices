import GardamKaplanskyDag.Specs
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.Filter

namespace GardamKaplanskyDag.Gardam21UnitWitness
open GardamKaplanskyDag.Specs

/-- The supports of the unit and inverse from Gardam's Theorem A and Lemma 1,
    written in the locked Hantzsche–Wendt coordinates. -/
private def support : List HWEl := [
    ⟨0, 0, 1, false, false⟩,
    ⟨0, 0, 0, false, false⟩,
    ⟨0, 1, 1, false, false⟩,
    ⟨0, 1, 0, false, false⟩,
    ⟨1, 0, 1, false, false⟩,
    ⟨1, 0, 0, false, false⟩,
    ⟨1, 1, 1, false, false⟩,
    ⟨1, 1, 0, false, false⟩,
    ⟨-1, -1, 0, true, false⟩,
    ⟨1, 0, 0, true, false⟩,
    ⟨0, -1, -1, true, false⟩,
    ⟨0, 0, -1, true, false⟩,
    ⟨0, 0, 0, false, true⟩,
    ⟨1, 0, 0, false, true⟩,
    ⟨0, -1, -1, false, true⟩,
    ⟨1, 1, -1, false, true⟩,
    ⟨0, 0, -1, true, true⟩,
    ⟨1, 0, 0, true, true⟩,
    ⟨-1, 0, 0, true, true⟩,
    ⟨0, 1, 0, true, true⟩,
    ⟨0, -1, 0, true, true⟩]
private def inverseSupport : List HWEl := [
    ⟨-1, 0, -1, false, false⟩,
    ⟨-1, 0, 0, false, false⟩,
    ⟨-1, -1, -1, false, false⟩,
    ⟨-1, -1, 0, false, false⟩,
    ⟨0, 0, -1, false, false⟩,
    ⟨0, 0, 0, false, false⟩,
    ⟨0, -1, -1, false, false⟩,
    ⟨0, -1, 0, false, false⟩,
    ⟨-2, -1, 0, true, false⟩,
    ⟨0, 0, 0, true, false⟩,
    ⟨-1, -1, -1, true, false⟩,
    ⟨-1, 0, -1, true, false⟩,
    ⟨0, -1, 0, false, true⟩,
    ⟨1, -1, 0, false, true⟩,
    ⟨0, -2, -1, false, true⟩,
    ⟨1, 0, -1, false, true⟩,
    ⟨0, 0, 0, true, true⟩,
    ⟨1, 0, -1, true, true⟩,
    ⟨-1, 0, -1, true, true⟩,
    ⟨0, -1, -1, true, true⟩,
    ⟨0, 1, -1, true, true⟩]

private def products : List HWEl :=
  support.flatMap fun a => inverseSupport.map (hwMul a)

/-- Each recorded multiplicity is half the even part of a product coefficient. -/
private def cancellations : List (HWEl × ℕ) :=
  [
    (⟨-2, -1, 0, true, false⟩, 2),
    (⟨-2, -1, 1, true, false⟩, 1),
    (⟨-2, 0, 0, false, false⟩, 1),
    (⟨-2, 0, 0, true, false⟩, 1),
    (⟨-2, 0, 1, true, false⟩, 2),
    (⟨-1, -2, 0, true, false⟩, 1),
    (⟨-1, -1, -1, false, false⟩, 1),
    (⟨-1, -1, -1, true, false⟩, 2),
    (⟨-1, -1, 0, false, false⟩, 2),
    (⟨-1, -1, 0, false, true⟩, 1),
    (⟨-1, -1, 0, true, false⟩, 2),
    (⟨-1, -1, 1, false, false⟩, 1),
    (⟨-1, -1, 1, true, false⟩, 2),
    (⟨-1, 0, -1, false, false⟩, 2),
    (⟨-1, 0, -1, true, false⟩, 2),
    (⟨-1, 0, -1, true, true⟩, 2),
    (⟨-1, 0, 0, false, false⟩, 3),
    (⟨-1, 0, 0, true, false⟩, 5),
    (⟨-1, 0, 0, true, true⟩, 1),
    (⟨-1, 0, 1, false, false⟩, 2),
    (⟨-1, 0, 1, true, false⟩, 2),
    (⟨-1, 1, -1, false, false⟩, 1),
    (⟨-1, 1, -1, true, false⟩, 1),
    (⟨-1, 1, -1, true, true⟩, 1),
    (⟨-1, 1, 0, false, false⟩, 2),
    (⟨-1, 1, 0, true, false⟩, 2),
    (⟨-1, 1, 0, true, true⟩, 2),
    (⟨-1, 1, 1, false, false⟩, 1),
    (⟨-1, 1, 1, true, false⟩, 1),
    (⟨0, -2, -1, false, true⟩, 1),
    (⟨0, -2, 0, false, false⟩, 1),
    (⟨0, -2, 0, false, true⟩, 2),
    (⟨0, -1, -1, false, false⟩, 2),
    (⟨0, -1, -1, false, true⟩, 3),
    (⟨0, -1, -1, true, false⟩, 1),
    (⟨0, -1, -1, true, true⟩, 1),
    (⟨0, -1, 0, false, false⟩, 3),
    (⟨0, -1, 0, false, true⟩, 2),
    (⟨0, -1, 0, true, false⟩, 2),
    (⟨0, -1, 0, true, true⟩, 2),
    (⟨0, -1, 1, false, false⟩, 2),
    (⟨0, -1, 1, false, true⟩, 1),
    (⟨0, -1, 1, true, false⟩, 1),
    (⟨0, 0, -2, true, true⟩, 1),
    (⟨0, 0, -1, false, false⟩, 2),
    (⟨0, 0, -1, false, true⟩, 1),
    (⟨0, 0, -1, true, false⟩, 2),
    (⟨0, 0, -1, true, true⟩, 3),
    (⟨0, 0, 0, false, false⟩, 8),
    (⟨0, 0, 0, false, true⟩, 2),
    (⟨0, 0, 0, true, false⟩, 5),
    (⟨0, 0, 0, true, true⟩, 3),
    (⟨0, 0, 1, false, false⟩, 2),
    (⟨0, 0, 1, false, true⟩, 1),
    (⟨0, 0, 1, true, false⟩, 2),
    (⟨0, 0, 1, true, true⟩, 1),
    (⟨0, 1, -2, true, true⟩, 1),
    (⟨0, 1, -1, false, false⟩, 2),
    (⟨0, 1, -1, true, false⟩, 2),
    (⟨0, 1, -1, true, true⟩, 3),
    (⟨0, 1, 0, false, false⟩, 3),
    (⟨0, 1, 0, true, false⟩, 2),
    (⟨0, 1, 0, true, true⟩, 3),
    (⟨0, 1, 1, false, false⟩, 2),
    (⟨0, 1, 1, true, false⟩, 2),
    (⟨0, 1, 1, true, true⟩, 1),
    (⟨0, 2, -1, true, true⟩, 2),
    (⟨0, 2, 0, false, false⟩, 1),
    (⟨0, 2, 0, true, false⟩, 1),
    (⟨0, 2, 0, true, true⟩, 1),
    (⟨1, -2, -1, false, true⟩, 2),
    (⟨1, -2, 0, false, true⟩, 1),
    (⟨1, -1, -2, false, true⟩, 1),
    (⟨1, -1, -1, false, false⟩, 1),
    (⟨1, -1, -1, false, true⟩, 2),
    (⟨1, -1, -1, true, true⟩, 2),
    (⟨1, -1, 0, false, false⟩, 2),
    (⟨1, -1, 0, false, true⟩, 4),
    (⟨1, -1, 0, true, true⟩, 1),
    (⟨1, -1, 1, false, false⟩, 1),
    (⟨1, -1, 1, false, true⟩, 2),
    (⟨1, 0, -2, false, true⟩, 1),
    (⟨1, 0, -2, true, true⟩, 1),
    (⟨1, 0, -1, false, false⟩, 2),
    (⟨1, 0, -1, false, true⟩, 2),
    (⟨1, 0, -1, true, true⟩, 3),
    (⟨1, 0, 0, false, false⟩, 3),
    (⟨1, 0, 0, false, true⟩, 4),
    (⟨1, 0, 0, true, false⟩, 1),
    (⟨1, 0, 0, true, true⟩, 3),
    (⟨1, 0, 1, false, false⟩, 2),
    (⟨1, 0, 1, false, true⟩, 2),
    (⟨1, 0, 1, true, false⟩, 2),
    (⟨1, 0, 1, true, true⟩, 1),
    (⟨1, 1, -2, true, true⟩, 1),
    (⟨1, 1, -1, false, false⟩, 1),
    (⟨1, 1, -1, false, true⟩, 2),
    (⟨1, 1, -1, true, true⟩, 3),
    (⟨1, 1, 0, false, false⟩, 2),
    (⟨1, 1, 0, false, true⟩, 1),
    (⟨1, 1, 0, true, false⟩, 2),
    (⟨1, 1, 0, true, true⟩, 3),
    (⟨1, 1, 1, false, false⟩, 1),
    (⟨1, 1, 1, true, false⟩, 1),
    (⟨1, 1, 1, true, true⟩, 1),
    (⟨1, 2, -1, true, true⟩, 1),
    (⟨1, 2, 0, true, true⟩, 2),
    (⟨2, -1, -1, false, true⟩, 1),
    (⟨2, -1, 0, false, true⟩, 2),
    (⟨2, -1, 1, false, true⟩, 1),
    (⟨2, 0, -1, false, true⟩, 3),
    (⟨2, 0, -1, true, true⟩, 1),
    (⟨2, 0, 0, false, false⟩, 1),
    (⟨2, 0, 0, false, true⟩, 2),
    (⟨2, 0, 0, true, true⟩, 2),
    (⟨2, 0, 1, false, true⟩, 1),
    (⟨2, 1, -1, false, true⟩, 1),
    (⟨2, 1, -1, true, true⟩, 2),
    (⟨2, 1, 0, false, true⟩, 2),
    (⟨2, 1, 0, true, true⟩, 1),
    (⟨3, 0, 0, false, true⟩, 1)]

private def doubled (xs : List (HWEl × ℕ)) : List HWEl :=
  xs.flatMap (fun (g, k) => List.replicate (k + k) g)

private def sortKey (g : HWEl) : ℤ :=
  4 * ((g.x * 32 + g.y) * 32 + g.z) + (if g.r then 2 else 0) + (if g.s then 1 else 0)

private def insertProduct (g : HWEl) : List HWEl → List HWEl
  | [] => [g]
  | h :: rest => if sortKey g ≤ sortKey h then g :: h :: rest else h :: insertProduct g rest

private theorem insert_perm (g : HWEl) (xs : List HWEl) :
    (insertProduct g xs).Perm (g :: xs) := by
  induction xs with
  | nil => rfl
  | cons h rest ih =>
    rw [insertProduct]
    split
    · rfl
    · exact (ih.cons h).trans (List.Perm.swap g h rest)

private def sortProducts : List HWEl → List HWEl
  | [] => []
  | g :: rest => insertProduct g (sortProducts rest)

private theorem sort_perm (xs : List HWEl) : (sortProducts xs).Perm xs := by
  induction xs with
  | nil => rfl
  | cons g rest ih => exact (insert_perm g (sortProducts rest)).trans (ih.cons g)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem sorted_products :
    sortProducts products = sortProducts (hwOne :: doubled cancellations) := by rfl

private theorem pair_count (h : HWEl) (xs : List (HWEl × ℕ)) :
    (doubled xs).countP (fun g => decide (g = h)) % 2 = 0 := by
  induction xs with
  | nil => rfl
  | cons entry xs ih =>
    obtain ⟨g, k⟩ := entry
    change (List.replicate (k + k) g ++ doubled xs).countP (fun a => decide (a = h)) % 2 = 0
    rw [List.countP_append, List.countP_replicate]
    by_cases he : g = h <;> simp [he, Nat.add_mod, ih] <;> omega

private theorem count_products (xs ys : List HWEl) (h : HWEl) :
    (Multiset.filter (fun p : HWEl × HWEl => hwMul p.1 p.2 = h)
      ((xs : Multiset HWEl) ×ˢ (ys : Multiset HWEl))).card =
      (xs.flatMap fun a => ys.map (hwMul a)).countP (fun g => decide (g = h)) := by
  rw [Multiset.coe_product, Multiset.filter_coe, Multiset.coe_card, ← List.countP_eq_length_filter]
  change (xs.flatMap fun a => ys.map (Prod.mk a)).countP
      (fun p => decide (hwMul p.1 p.2 = h)) = _
  simp only [List.countP_flatMap, List.countP_map, Function.comp_def]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
theorem gardam_21_unit_witness_ok : Gardam21UnitWitnessSpec := by
  let S : Finset HWEl := ⟨support, by decide⟩
  let T : Finset HWEl := ⟨inverseSupport, by decide⟩
  refine ⟨S, T, by decide, by decide, fun h => ?_⟩
  have hperm : products.Perm (hwOne :: doubled cancellations) :=
    (sort_perm products).symm.trans
      (sorted_products ▸ sort_perm (hwOne :: doubled cancellations))
  have hcount := hperm.countP_eq (fun g => decide (g = h))
  have hcard : ((S.product T).filter (fun p : HWEl × HWEl => hwMul p.1 p.2 = h)).card =
      products.countP (fun g => decide (g = h)) := count_products support inverseSupport h
  rw [hcard, hcount, List.countP_cons]
  by_cases he : h = hwOne
  · subst h
    simp [Nat.add_mod, pair_count]
  · have hn : hwOne ≠ h := Ne.symm he
    simp [he, hn, pair_count]

#print axioms gardam_21_unit_witness_ok
end GardamKaplanskyDag.Gardam21UnitWitness
