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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/co/b47-code-a-12-4-lower/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: existence of a binary code `C ⊆ (Fin 12 → Bool)` of minimum
    Hamming distance `≥ 4` and cardinality `≥ M` (`A(12, 4) ≥ M`). -/
def target_pred (M : ℝ) : Prop :=
  ∃ C : Finset (Fin 12 → Bool), M ≤ (C.card : ℝ) ∧
    ∀ u ∈ C, ∀ v ∈ C, u ≠ v →
      4 ≤ (Finset.univ.filter (fun i : Fin 12 => u i ≠ v i)).card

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

private def codeBlock0 : Array ℕ := #[17, 54, 99, 108, 139, 160, 189, 198, 216, 284, 297, 320, 343, 378, 402, 423]
private def codeBlock1 : Array ℕ := #[461, 497, 516, 554, 594, 633, 670, 691, 705, 751, 756, 771, 816, 831, 846, 869]
private def codeBlock2 : Array ℕ := #[904, 917, 987, 994, 1026, 1071, 1080, 1097, 1108, 1164, 1175, 1253, 1266, 1285, 1331, 1382]
private def codeBlock3 : Array ℕ := #[1405, 1433, 1460, 1475, 1502, 1512, 1563, 1589, 1607, 1632, 1662, 1680, 1702, 1738, 1757, 1814]
private def codeBlock4 : Array ℕ := #[1836, 1873, 1899, 1935, 1953, 1978, 1988, 2039, 2056, 2107, 2117, 2142, 2160, 2196, 2222, 2259]
private def codeBlock5 : Array ℕ := #[2281, 2338, 2357, 2393, 2415, 2433, 2463, 2488, 2506, 2532, 2583, 2593, 2620, 2635, 2662, 2690]
private def codeBlock6 : Array ℕ := #[2713, 2764, 2810, 2829, 2842, 2920, 2931, 2987, 2998, 3015, 3024, 3069, 3101, 3108, 3178, 3191]
private def codeBlock7 : Array ℕ := #[3226, 3249, 3264, 3279, 3324, 3339, 3344, 3390, 3404, 3425, 3462, 3501, 3541, 3579, 3598, 3634]
private def codeBlock8 : Array ℕ := #[3672, 3693, 3717, 3752, 3775, 3798, 3811, 3879, 3897, 3906, 3935, 3956, 3987, 3996, 4041, 4078]
private def codeMask (i : ℕ) : ℕ :=
  (match i/16 with
  | 0 => codeBlock0
  | 1 => codeBlock1
  | 2 => codeBlock2
  | 3 => codeBlock3
  | 4 => codeBlock4
  | 5 => codeBlock5
  | 6 => codeBlock6
  | 7 => codeBlock7
  | 8 => codeBlock8
  | _ => #[]).getD (i%16) 0

private def rowGood (i : ℕ) : Bool :=
  scan (fun j => (decide (j≤i)) || Nat.ble 4 (popCount (codeMask i ^^^ codeMask j) 12)) 0 144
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
set_option maxRecDepth 8192 in
private theorem rowChunk10 : scan rowGood (10*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk11 : scan rowGood (11*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk12 : scan rowGood (12*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk13 : scan rowGood (13*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk14 : scan rowGood (14*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk15 : scan rowGood (15*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk16 : scan rowGood (16*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk17 : scan rowGood (17*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk18 : scan rowGood (18*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk19 : scan rowGood (19*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk20 : scan rowGood (20*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk21 : scan rowGood (21*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk22 : scan rowGood (22*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk23 : scan rowGood (23*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk24 : scan rowGood (24*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk25 : scan rowGood (25*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk26 : scan rowGood (26*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk27 : scan rowGood (27*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk28 : scan rowGood (28*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk29 : scan rowGood (29*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk30 : scan rowGood (30*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk31 : scan rowGood (31*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk32 : scan rowGood (32*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk33 : scan rowGood (33*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk34 : scan rowGood (34*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk35 : scan rowGood (35*4) 4 = true := rfl
private theorem rowChunks (i : Fin 36) : scan rowGood (i.val*4) 4 = true := by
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
  · exact rowChunk10
  · exact rowChunk11
  · exact rowChunk12
  · exact rowChunk13
  · exact rowChunk14
  · exact rowChunk15
  · exact rowChunk16
  · exact rowChunk17
  · exact rowChunk18
  · exact rowChunk19
  · exact rowChunk20
  · exact rowChunk21
  · exact rowChunk22
  · exact rowChunk23
  · exact rowChunk24
  · exact rowChunk25
  · exact rowChunk26
  · exact rowChunk27
  · exact rowChunk28
  · exact rowChunk29
  · exact rowChunk30
  · exact rowChunk31
  · exact rowChunk32
  · exact rowChunk33
  · exact rowChunk34
  · exact rowChunk35

private theorem check_row (i : Fin 144) : rowGood i.val=true := by
  let b : Fin 36 := ⟨i.val/4,by omega⟩
  have hh := scan_sound rowGood (b.val*4) 4 (rowChunks b) (i.val%4) (by omega)
  have he : b.val*4+i.val%4=i.val := by dsimp [b]; omega
  rwa [he] at hh

private theorem distance_lt (i j : Fin 144) (h : i<j) :
    4 ≤ popCount (codeMask i.val ^^^ codeMask j.val) 12 := by
  have hh := scan_sound _ 0 144 (check_row i) j.val j.isLt
  rw [zero_add] at hh
  have hn : ¬ j.val≤i.val := by exact not_le_of_gt h
  simp only [decide_eq_false hn,Bool.false_or,Nat.ble_eq] at hh
  exact hh

private theorem certified_distance (i j : Fin 144) (h : i≠j) :
    4 ≤ popCount (codeMask i.val ^^^ codeMask j.val) 12 := by
  rcases lt_or_gt_of_ne h with h|h
  · exact distance_lt i j h
  · rw [Nat.xor_comm]
    exact distance_lt j i h

private theorem checked_code : target_pred (144:ℝ) := by
  classical
  let encode (i : Fin 144) := word 12 (codeMask i.val)
  let C : Finset (Fin 12 → Bool) := Finset.univ.image encode
  have hd (i j : Fin 144) (hij : i≠j) : 4 ≤ hammingDist (encode i) (encode j) := by
    rw [show hammingDist (encode i) (encode j) = _ from dist_pop 12 _ _]
    exact certified_distance i j hij
  have he : Function.Injective encode := by
    intro i j h
    by_contra hn
    have hh := hd i j hn
    rw [h,hammingDist_self] at hh
    omega
  have hc : C.card=144 := by
    simp only [C,Finset.card_image_of_injective _ he,Finset.card_univ,Fintype.card_fin]
  refine ⟨C,?_,?_⟩
  · rw [hc]
    norm_num
  · intro u hu v hv hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact hd i j (fun h => hne (congrArg encode h))

theorem target_bound : target_pred (144) := by
  exact checked_code

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
