import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Bell Number `B_6` (number of set partitions / equivalence relations on `Fin 6`):
    `C ≤ |{R : Fin 6 → Fin 6 → Bool // reflexive, symmetric, transitive}|`. -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.univ.filter (fun R : Fin 6 → Fin 6 → Bool =>
    (∀ x, R x x = true) ∧ (∀ x y, R x y = R y x) ∧
    (∀ x y z, R x y = true → R y z = true → R x z = true))).card : ℝ)

end SharpBounds

namespace SharpBounds

private def rep (n c : ℕ) (i : Fin (n+1)) : Fin (n+1) :=
  ⟨c / (n+1)^i.val % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

private def recovered (n : ℕ) (f : Fin (n+1) → Fin (n+1)) : ℕ :=
  ((List.finRange (n+1)).map (fun i => (f i).val * (n+1)^i.val)).sum

private def good (n c : ℕ) : Prop :=
  (∀ i, rep n c i ≤ i) ∧ (∀ i, rep n c (rep n c i) = rep n c i) ∧
  c = recovered n (rep n c)

private instance (n c : ℕ) : Decidable (good n c) := by
  unfold good
  infer_instance

private def relation (n c : ℕ) (i j : Fin (n+1)) : Bool :=
  decide (rep n c i = rep n c j)

private theorem relationInj (n a b : ℕ) (ha : good n a) (hb : good n b)
    (he : relation n a = relation n b) : a = b := by
  have hr (i j : Fin (n+1)) : rep n a i = rep n a j ↔ rep n b i = rep n b j := by
    have h := congrFun (congrFun he i) j
    change decide (rep n a i = rep n a j) = decide (rep n b i = rep n b j) at h
    constructor
    · intro h₁
      exact of_decide_eq_true (h ▸ decide_eq_true h₁)
    · intro h₂
      exact of_decide_eq_true (h.symm ▸ decide_eq_true h₂)
  have hread : rep n a = rep n b := by
    funext i
    apply le_antisymm
    · have hRel : rep n b (rep n b i) = rep n b i := hb.2.1 i
      rw [← (hr (rep n b i) i).mpr hRel]
      exact ha.1 _
    · have hRel : rep n a (rep n a i) = rep n a i := ha.2.1 i
      rw [← (hr (rep n a i) i).mp hRel]
      exact hb.1 _
  calc
    a = recovered n (rep n a) := ha.2.2
    _ = recovered n (rep n b) := by rw [hread]
    _ = b := hb.2.2.symm

private theorem certifiedCount (n : ℕ) (codes : List ℕ) (hnd : codes.Nodup)
    (hvalid : codes.all (fun c => decide (good n c)) = true) :
    codes.length ≤ (Finset.univ.filter (fun R : Fin (n+1) → Fin (n+1) → Bool =>
      (∀ x, R x x = true) ∧ (∀ x y, R x y = R y x) ∧
      (∀ x y z, R x y = true → R y z = true → R x z = true))).card := by
  have hgood : ∀ x ∈ codes.toFinset, good n x := by
    intro x hx
    have h := (List.all_eq_true.mp hvalid) x (List.mem_toFinset.mp hx)
    simpa only [decide_eq_true_eq] using h
  rw [← List.toFinset_card_of_nodup hnd]
  classical
  apply Finset.card_le_card_of_injOn (relation n)
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro i
      simp [relation]
    · intro i j
      simp only [relation, eq_comm]
    · intro i j k hij hjk
      simp only [relation, decide_eq_true_eq] at *
      exact hij.trans hjk
  · intro x hx y hy hxy
    exact relationInj n x y (hgood x hx) (hgood y hy) hxy

private def diagramCodes : List ℕ := [
  0, 6, 42, 72, 78, 222, 258, 294, 504, 510, 648, 654,
  690, 720, 726, 1302, 1338, 1374, 1518, 1554, 1590, 1806, 1950, 1986,
  2022, 2664, 2670, 2886, 3096, 3102, 3312, 3318, 4536, 4542, 4578, 4608,
  4614, 5184, 5190, 5226, 5256, 5262, 5406, 5442, 5478, 5688, 5694, 5832,
  5838, 5874, 5904, 5910, 7782, 7818, 7854, 7998, 8034, 8070, 8286, 8430,
  8466, 8502, 9078, 9114, 9150, 9294, 9330, 9366, 9582, 9726, 9762, 9798,
  10446, 10662, 10878, 11094, 12318, 12354, 12390, 12966, 13002, 13038, 13182, 13218,
  13254, 13470, 13614, 13650, 13686, 15624, 15630, 15846, 16056, 16062, 16272, 16278,
  16926, 17142, 17358, 17574, 18216, 18222, 18438, 18648, 18654, 18864, 18870, 20160,
  20166, 20808, 20814, 21030, 21240, 21246, 21456, 21462, 23976, 23982, 24018, 24048,
  24054, 25278, 25314, 25350, 26640, 26646, 27864, 27870, 27906, 27936, 27942, 29160,
  29166, 29202, 29232, 29238, 36288, 36294, 36330, 36360, 36366, 36510, 36546, 36582,
  36792, 36798, 36936, 36942, 36978, 37008, 37014, 38880, 38886, 38922, 38952, 38958,
  39102, 39138, 39174, 39384, 39390, 39528, 39534, 39570, 39600, 39606, 40182, 40218,
  40254, 40398, 40434, 40470, 40686, 40830, 40866, 40902, 41544, 41550, 41766, 41976,
  41982, 42192, 42198, 43416, 43422, 43458, 43488, 43494, 44064, 44070, 44106, 44136,
  44142, 44286, 44322, 44358, 44568, 44574, 44712, 44718, 44754, 44784, 44790]

set_option maxRecDepth 3500 in
private theorem codesSorted : diagramCodes.IsChain (· < ·) := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem codesValid : diagramCodes.all (fun c => decide (good 5 c)) = true := by
  rfl

theorem target_bound : target_pred (203 : ℝ) := by
  unfold target_pred
  have hnd : diagramCodes.Nodup :=
    (List.isChain_iff_pairwise.mp codesSorted).imp (fun h => ne_of_lt h)
  have h := certifiedCount 5 diagramCodes hnd codesValid
  have hlen : diagramCodes.length = 203 := rfl
  rw [hlen] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
