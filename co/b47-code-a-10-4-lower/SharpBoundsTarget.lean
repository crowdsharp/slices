import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (M : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/co/b47-code-a-10-4-lower/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: existence of a binary code `C ⊆ (Fin 10 → Bool)` of minimum
    Hamming distance `≥ 4` and cardinality `≥ M` (`A(10, 4) ≥ M`). -/
def target_pred (M : ℝ) : Prop :=
  ∃ C : Finset (Fin 10 → Bool), M ≤ (C.card : ℝ) ∧
    ∀ u ∈ C, ∀ v ∈ C, u ≠ v →
      4 ≤ (Finset.univ.filter (fun i : Fin 10 => u i ≠ v i)).card

private def popCount (w n : ℕ) : ℕ :=
  Nat.rec 0 (fun i t => t + if w.testBit i then 1 else 0) n

private theorem pop_eq (w n : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => w.testBit i.val = true)).card =
      popCount w n := by
  rw [Finset.card_filter,Fin.sum_univ_eq_sum_range (fun i => if w.testBit i = true then 1 else 0)]
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ,ih]; rfl

private def word (n w : ℕ) (i : Fin n) : Bool := w.testBit i.val

private theorem dist_pop (n a b : ℕ) :
    hammingDist (word n a) (word n b) = popCount (a ^^^ b) n := by
  have hb (i : Fin n) : (word n a i ≠ word n b i) ↔ (a ^^^ b).testBit i.val=true := by
    unfold word
    rw [Nat.testBit_xor]
    cases (a.testBit i.val) <;> cases (b.testBit i.val) <;> decide
  unfold hammingDist
  simp_rw [hb]
  exact pop_eq _ _

private def scan (p : ℕ → Bool) (start k : ℕ) : Bool :=
  Nat.rec true (fun i t => t && p (start+i)) k

private theorem scan_sound (p : ℕ → Bool) (s k : ℕ) :
    scan p s k = true → ∀ i < k, p (s+i)=true := by
  induction k with
  | zero => intro _ i hi; omega
  | succ k ih =>
    intro h i hi
    change (scan p s k && p (s+k)) = true at h
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    by_cases h' : i<k
    · exact ih h1 i h'
    · have he : i=k := by omega
      rwa [he]

private def codeBlock0 : Array ℕ := #[26, 37, 87, 104, 148, 171, 217, 230, 265, 310, 322, 348, 367, 369, 398, 403]
private def codeBlock1 : Array ℕ := #[416, 445, 453, 506, 518, 569, 589, 592, 611, 638, 641, 671, 684, 690, 714, 757]
private def codeBlock2 : Array ℕ := #[789, 810, 859, 868, 920, 935, 982, 1001]
private def codeMask (i : ℕ) : ℕ :=
  (match i/16 with
  | 0 => codeBlock0
  | 1 => codeBlock1
  | 2 => codeBlock2
  | _ => #[]).getD (i%16) 0

private def rowGood (i : ℕ) : Bool :=
  scan (fun j => (decide (j≤i)) || Nat.ble 4 (popCount (codeMask i ^^^ codeMask j) 10)) 0 40
set_option maxRecDepth 8192 in
private theorem rowChunk0 : scan rowGood (0*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk1 : scan rowGood (1*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk2 : scan rowGood (2*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk3 : scan rowGood (3*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk4 : scan rowGood (4*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk5 : scan rowGood (5*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk6 : scan rowGood (6*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk7 : scan rowGood (7*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk8 : scan rowGood (8*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk9 : scan rowGood (9*4) 4 = true := rfl
private theorem rowChunks (i : Fin 10) : scan rowGood (i.val*4) 4 = true := by
  fin_cases i
  · exact rowChunk0
  · exact rowChunk1
  · exact rowChunk2
  · exact rowChunk3
  · exact rowChunk4
  · exact rowChunk5
  · exact rowChunk6
  · exact rowChunk7
  · exact rowChunk8
  · exact rowChunk9

private theorem check_row (i : Fin 40) : rowGood i.val=true := by
  let b : Fin 10 := ⟨i.val/4,by omega⟩
  have hh := scan_sound rowGood (b.val*4) 4 (rowChunks b) (i.val%4) (by omega)
  have he : b.val*4+i.val%4=i.val := by dsimp [b]; omega
  rwa [he] at hh

private theorem distance_lt (i j : Fin 40) (h : i<j) :
    4 ≤ popCount (codeMask i.val ^^^ codeMask j.val) 10 := by
  have hh := scan_sound _ 0 40 (check_row i) j.val j.isLt
  rw [zero_add] at hh
  have hn : ¬ j.val≤i.val := by exact not_le_of_gt h
  simp only [decide_eq_false hn,Bool.false_or,Nat.ble_eq] at hh
  exact hh

private theorem certified_distance (i j : Fin 40) (h : i≠j) :
    4 ≤ popCount (codeMask i.val ^^^ codeMask j.val) 10 := by
  rcases lt_or_gt_of_ne h with h|h
  · exact distance_lt i j h
  · rw [Nat.xor_comm]
    exact distance_lt j i h

private theorem checked_code : target_pred (40:ℝ) := by
  classical
  let encode (i : Fin 40) := word 10 (codeMask i.val)
  let C : Finset (Fin 10 → Bool) := Finset.univ.image encode
  have hd (i j : Fin 40) (hij : i≠j) : 4 ≤ hammingDist (encode i) (encode j) := by
    rw [show hammingDist (encode i) (encode j) = _ from dist_pop 10 _ _]
    exact certified_distance i j hij
  have he : Function.Injective encode := by
    intro i j h
    by_contra hn
    have hh := hd i j hn
    rw [h,hammingDist_self] at hh
    omega
  have hc : C.card=40 := by
    simp only [C,Finset.card_image_of_injective _ he,Finset.card_univ,Fintype.card_fin]
  refine ⟨C,?_,?_⟩
  · rw [hc]
    norm_num
  · intro u hu v hv hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact hd i j (fun h => hne (congrArg encode h))

theorem target_bound : target_pred (40) := by
  exact checked_code

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
