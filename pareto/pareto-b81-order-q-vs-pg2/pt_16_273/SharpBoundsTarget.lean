import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.List.Sort
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Field Order q vs. Projective Plane Size |PG(2, q)| = q² + q + 1 -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 7 ≤ y ∧ ∃ (q : ℕ) (B : Finset (Finset (Fin (q ^ 2 + q + 1)))), 2 ≤ q ∧ x ≤ (q : ℝ) ∧ y ≤ ((q ^ 2 + q + 1 : ℕ) : ℝ) ∧ B.card = q ^ 2 + q + 1 ∧ (∀ L ∈ B, L.card = q + 1) ∧ (∀ u v : Fin (q ^ 2 + q + 1), u ≠ v → ∃! L ∈ B, u ∈ L ∧ v ∈ L)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

/-- A translated Singer difference set for the cyclic group of order 273.
The certificate below verifies its complete list of differences. -/
private def baseLine : List (ZMod 273) := [0, 20, 39, 44, 50, 52, 79, 86, 117, 127, 139, 142, 143, 160, 188, 197, 211]

private def orderedPairs : List (ZMod 273 × ZMod 273) :=
  baseLine.flatMap fun a => (baseLine.filter (fun b => decide (a ≠ b))).map fun b => (a,b)

private def delta (ab : ZMod 273 × ZMod 273) : ℕ := (ab.1 - ab.2).val

set_option maxRecDepth 8192 in
private theorem sortedDeltas :
    (orderedPairs.map delta).insertionSort (· ≤ ·) = List.range' 1 272 := rfl

private theorem permutationDeltas : (List.range' 1 272).Perm (orderedPairs.map delta) := by
  rw [← sortedDeltas]
  exact List.perm_insertionSort (fun x y : ℕ => x ≤ y) (orderedPairs.map delta)

private theorem mem_pairs {a b : ZMod 273} :
    (a,b) ∈ orderedPairs ↔ a ∈ baseLine ∧ b ∈ baseLine ∧ a ≠ b := by
  constructor
  · intro h
    obtain ⟨a', ha', hmem⟩ := List.mem_flatMap.mp h
    obtain ⟨b', hb', heq⟩ := List.mem_map.mp hmem
    cases heq
    have hf := List.mem_filter.mp hb'
    exact ⟨ha', hf.1, of_decide_eq_true hf.2⟩
  · rintro ⟨ha, hb, hab⟩
    exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr
      ⟨b, List.mem_filter.mpr ⟨hb, decide_eq_true hab⟩, rfl⟩⟩

private theorem sameDifference {a b c d : ZMod 273}
    (hab : (a,b) ∈ orderedPairs) (hcd : (c,d) ∈ orderedPairs)
    (hDiff : a-b = c-d) : (a,b) = (c,d) := by
  have hN : (orderedPairs.map delta).Nodup := permutationDeltas.nodup_iff.mp (List.nodup_range' _)
  exact List.inj_on_of_nodup_map hN hab hcd (congrArg ZMod.val hDiff)

private theorem differenceExists (x : ZMod 273) (hx : x ≠ 0) :
    ∃ a b : ZMod 273, a ∈ baseLine ∧ b ∈ baseLine ∧ a-b=x := by
  have hR : x.val ∈ List.range' 1 272 :=
    List.mem_range'_1.mpr ⟨ZMod.val_pos.mpr hx, x.val_lt⟩
  obtain ⟨⟨a,b⟩, hab, heq⟩ := List.mem_map.mp (permutationDeltas.mem_iff.mp hR)
  obtain ⟨ha,hb,_⟩ := mem_pairs.mp hab
  exact ⟨a,b,ha,hb,ZMod.val_injective 273 heq⟩

private def translation (t : ZMod 273) : ZMod 273 ↪ ZMod 273 where
  toFun a := a+t
  inj' := fun _ _ h => add_right_cancel h

private def line (t : ZMod 273) : Finset (ZMod 273) :=
  baseLine.toFinset.map (translation t)

private theorem mem_line (u t : ZMod 273) : u ∈ line t ↔ u-t ∈ baseLine := by
  constructor
  · intro hu
    obtain ⟨a,ha,heq⟩ := Finset.mem_map.mp hu
    change a+t=u at heq
    rw [← heq,add_sub_cancel_right]
    exact List.mem_toFinset.mp ha
  · intro hu
    exact Finset.mem_map.mpr ⟨u-t,List.mem_toFinset.mpr hu,sub_add_cancel u t⟩

private theorem lineParameterUnique {u v t s : ZMod 273} (h : u≠v)
    (hu : u ∈ line t) (hv : v ∈ line t)
    (hu' : u ∈ line s) (hv' : v ∈ line s) : t=s := by
  have ht : (u-t,v-t) ∈ orderedPairs :=
    mem_pairs.mpr ⟨(mem_line _ _).mp hu,(mem_line _ _).mp hv,fun he => h (sub_left_injective he)⟩
  have hs : (u-s,v-s) ∈ orderedPairs :=
    mem_pairs.mpr ⟨(mem_line _ _).mp hu',(mem_line _ _).mp hv',fun he => h (sub_left_injective he)⟩
  have hd : (u-t)-(v-t) = (u-s)-(v-s) := by abel
  have he := congrArg Prod.fst (sameDifference ht hs hd)
  change u-t = u-s at he
  calc
    t = u-(u-t) := by abel
    _ = u-(u-s) := congrArg (u-·) he
    _ = s := by abel

private theorem lineInjective : Function.Injective line := by
  intro t s h
  have hu : (0+t) ∈ line t := Finset.mem_map.mpr ⟨0, by decide, rfl⟩
  have hv : (20+t) ∈ line t := Finset.mem_map.mpr ⟨20, by decide, rfl⟩
  have hn : (0+t : ZMod 273) ≠ 20+t := fun he => (by decide : (0 : ZMod 273) ≠ 20) (add_right_cancel he)
  exact lineParameterUnique hn hu hv (h ▸ hu) (h ▸ hv)

private def allLines : Finset (Finset (ZMod 273)) := Finset.univ.image line

theorem target_point : pareto_pred (16 : ℝ) (273 : ℝ) := by
  refine ⟨by norm_num, by norm_num, 16, allLines, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · change allLines.card = 273
    unfold allLines
    rw [Finset.card_image_of_injective _ lineInjective,Finset.card_univ,ZMod.card]
  · change ∀ L ∈ allLines, L.card = 17
    intro L hL
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hL
    rw [line,Finset.card_map]
    decide
  · change ∀ u v : ZMod 273, u ≠ v → ∃! L ∈ allLines, u ∈ L ∧ v ∈ L
    intro u v h
    obtain ⟨a,b,ha,hb,hd⟩ := differenceExists (u-v) (sub_ne_zero.mpr h)
    let t := u-a
    have hu : u ∈ line t := by
      rw [mem_line,show u-t=a by dsimp [t]; abel]
      exact ha
    have hv : v ∈ line t := by
      rw [mem_line,show v-t=b by dsimp [t]; linear_combination hd]
      exact hb
    refine ⟨line t,⟨Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩,hu,hv⟩,?_⟩
    intro L hL
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hL.1
    exact congrArg line (lineParameterUnique h hL.2.1 hL.2.2 hu hv)

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
