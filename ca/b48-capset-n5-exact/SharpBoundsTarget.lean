import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Chain
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

set_option maxRecDepth 8192

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ca/b48-capset-n5-exact/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for cap set size `r_3(𝔽_3^5) ≥ C`:
    existence of a subset `A ⊆ (Fin 5 → ZMod 3)` of size `≥ C` containing no 3 distinct collinear points (`x + y + z = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ A : Finset (Fin 5 → ZMod 3), C ≤ (A.card : ℝ) ∧
    ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y ∧ y = z

private abbrev CapPoint := Fin 5 → ZMod 3
private def capIndex (x : CapPoint) : ℕ :=
  (List.finRange 5).foldr (fun j acc => (x j).val + 3 * acc) 0

private def capBitmap : ℕ := 14666211051207479017048892009348341372030243770492572076754657633067440

private def block0 : List CapPoint := [
  ![1, 1, 0, 0, 0],
  ![2, 1, 0, 0, 0],
  ![1, 2, 0, 0, 0],
  ![2, 2, 0, 0, 0],
  ![1, 1, 1, 0, 0],
  ![2, 1, 1, 0, 0],
  ![1, 2, 1, 0, 0],
  ![2, 2, 1, 0, 0],
  ![1, 0, 0, 1, 0],
  ![2, 0, 0, 1, 0],
  ![0, 1, 1, 1, 0],
  ![0, 2, 1, 1, 0],
  ![0, 0, 2, 1, 0],
  ![1, 0, 0, 2, 0],
  ![2, 0, 0, 2, 0]
]

private def block1 : List CapPoint := [
  ![0, 1, 1, 2, 0],
  ![0, 2, 1, 2, 0],
  ![0, 0, 2, 2, 0],
  ![0, 0, 1, 0, 1],
  ![0, 0, 2, 0, 1],
  ![1, 0, 0, 1, 1],
  ![2, 0, 0, 1, 1],
  ![0, 1, 0, 1, 1],
  ![0, 2, 0, 1, 1],
  ![2, 1, 1, 1, 1],
  ![1, 2, 1, 1, 1],
  ![2, 1, 2, 1, 1],
  ![1, 2, 2, 1, 1],
  ![1, 0, 0, 2, 1],
  ![2, 0, 0, 2, 1]
]

private def block2 : List CapPoint := [
  ![0, 1, 0, 2, 1],
  ![0, 2, 0, 2, 1],
  ![1, 1, 1, 2, 1],
  ![2, 2, 1, 2, 1],
  ![1, 1, 2, 2, 1],
  ![2, 2, 2, 2, 1],
  ![0, 1, 0, 0, 2],
  ![0, 2, 0, 0, 2],
  ![0, 0, 1, 0, 2],
  ![1, 0, 2, 0, 2],
  ![2, 0, 2, 0, 2],
  ![2, 1, 1, 1, 2],
  ![1, 2, 1, 1, 2],
  ![1, 1, 1, 2, 2],
  ![2, 2, 1, 2, 2]
]

private def capPoints : List CapPoint := block0 ++ block1 ++ block2

private def capPair (x y : CapPoint) : Bool :=
  !(capBitmap.testBit (capIndex (-(x + y)))) || decide (x = y)

private def checkBlock (l : List CapPoint) : Bool :=
  l.all fun x => capPoints.all fun y => capPair x y

private theorem checkBlock_append (a b : List CapPoint) :
    checkBlock (a ++ b) = (checkBlock a && checkBlock b) := by
  simp only [checkBlock, List.all_append]

private theorem checked_block0 : checkBlock block0 = true := rfl
private theorem checked_block1 : checkBlock block1 = true := rfl
private theorem checked_block2 : checkBlock block2 = true := rfl

private theorem checkFull : checkBlock capPoints = true := by
  rw [capPoints]
  simp only [checkBlock_append, checked_block0, checked_block1, checked_block2, Bool.and_self]

private theorem markedPoints : capPoints.all (fun x => capBitmap.testBit (capIndex x)) = true := rfl

private theorem orderedCodes : (capPoints.map capIndex).IsChain (· < ·) :=
  of_decide_eq_true rfl

private theorem noDuplicates : capPoints.Nodup :=
  List.Nodup.of_map capIndex (List.isChain_iff_pairwise.mp orderedCodes |>.imp
    (fun h => ne_of_lt h))

private theorem ourCap (x y z : CapPoint) (hx : x ∈ capPoints) (hy : y ∈ capPoints)
    (hz : z ∈ capPoints) (h : x + y + z = 0) : x = y ∧ y = z := by
  have he := List.all_eq_true.mp (List.all_eq_true.mp checkFull x hx) y hy
  have hb := List.all_eq_true.mp markedPoints z hz
  have hsum : z = -(x + y) := eq_neg_of_add_eq_zero_right h
  unfold capPair at he
  rw [← hsum, hb, Bool.not_true, Bool.false_or] at he
  have hxy := of_decide_eq_true he
  refine ⟨hxy, ?_⟩
  subst x
  funext i
  have hi := congrFun h i
  change y i + y i + z i = 0 at hi
  calc
    y i = (3 : ZMod 3) * y i - (y i + y i) := by ring
    _ = -(y i + y i) := by rw [show (3 : ZMod 3) = 0 by decide, zero_mul, zero_sub]
    _ = z i := (eq_neg_of_add_eq_zero_right hi).symm

theorem target_bound : target_pred (45) := by
  classical
  refine ⟨capPoints.toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup noDuplicates, show capPoints.length = 45 from rfl]
    exact le_rfl
  · intro x hx y hy z hz h
    exact ourCap x y z (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) (List.mem_toFinset.mp hz) h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
