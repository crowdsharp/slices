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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/co/b47-code-a-15-5-bch-lower/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: existence of a binary code `C ⊆ (Fin 15 → Bool)` of minimum
    Hamming distance `≥ 5` and cardinality `≥ M` (`A(15, 5) ≥ M`). -/
def target_pred (M : ℝ) : Prop :=
  ∃ C : Finset (Fin 15 → Bool), M ≤ (C.card : ℝ) ∧
    ∀ u ∈ C, ∀ v ∈ C, u ≠ v →
      5 ≤ (Finset.univ.filter (fun i : Fin 15 => u i ≠ v i)).card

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

private def xorEncode : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a::as, w => (if w.testBit 0 then a else 0) ^^^ xorEncode as (w >>> 1)

private theorem encode_xor (g : List ℕ) (a b : ℕ) :
    xorEncode g (a ^^^ b) = xorEncode g a ^^^ xorEncode g b := by
  induction g generalizing a b with
  | nil => simp only [xorEncode,Nat.zero_xor]
  | cons c cs ih =>
    have hshift : (a ^^^ b) >>> 1 = (a >>> 1) ^^^ (b >>> 1) := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_xor,Nat.testBit_shiftRight]
    rw [xorEncode,xorEncode,xorEncode,hshift,ih,Nat.testBit_xor]
    cases ha : a.testBit 0 <;> cases hb : b.testBit 0 <;>
      simp only [Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,ite_false,ite_true,Nat.zero_xor,Nat.xor_assoc]
    · rw [← Nat.xor_assoc (xorEncode cs (a >>> 1)) c,
        Nat.xor_comm (xorEncode cs (a >>> 1)) c, Nat.xor_assoc]
    · rw [← Nat.xor_assoc (xorEncode cs (a >>> 1)) c,
        Nat.xor_comm (xorEncode cs (a >>> 1)) c,
        Nat.xor_assoc c (xorEncode cs (a >>> 1)),
        ← Nat.xor_assoc c c, Nat.xor_self, Nat.zero_xor]

private def codeMask (i : ℕ) : ℕ := xorEncode [465, 930, 1860, 3720, 7440, 14880, 29760] i

private def good (i : ℕ) : Bool := (i==0) || Nat.ble 5 (popCount (codeMask i) 15)
set_option maxRecDepth 8192 in
private theorem checkChunk0 : scan good (0*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk1 : scan good (1*64) 64 = true := rfl
private theorem weightChunks (i : Fin 2) : scan good (i.val*64) 64 = true := by
  fin_cases i
  · exact checkChunk0
  · exact checkChunk1

private theorem check_weight (i : Fin 128) : good i.val=true := by
  let b : Fin 2 := ⟨i.val/64,by omega⟩
  have hh := scan_sound good (b.val*64) 64 (weightChunks b) (i.val%64) (by omega)
  have he : b.val*64+i.val%64=i.val := by dsimp [b]; omega
  rwa [he] at hh

private theorem certified_distance (i j : Fin 128) (h : i≠j) :
    5 ≤ popCount (codeMask i.val ^^^ codeMask j.val) 15 := by
  let k : Fin 128 := ⟨i.val ^^^ j.val,Nat.xor_lt_two_pow (n:=7) i.isLt j.isLt⟩
  have hne : k.val≠0 := by
    intro hk
    apply h
    apply Fin.ext
    have hh := congrArg (fun x => x ^^^ j.val) hk
    simpa only [k,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] using hh
  have hh := check_weight k
  simp only [good,beq_eq_false_iff_ne.mpr hne,Bool.false_or,Nat.ble_eq] at hh
  have hmask : codeMask k.val=codeMask i.val ^^^ codeMask j.val := encode_xor _ _ _
  rwa [hmask] at hh

private theorem checked_code : target_pred (128:ℝ) := by
  classical
  let encode (i : Fin 128) := word 15 (codeMask i.val)
  let C : Finset (Fin 15 → Bool) := Finset.univ.image encode
  have hd (i j : Fin 128) (hij : i≠j) : 5 ≤ hammingDist (encode i) (encode j) := by
    rw [show hammingDist (encode i) (encode j) = _ from dist_pop 15 _ _]
    exact certified_distance i j hij
  have he : Function.Injective encode := by
    intro i j h
    by_contra hn
    have hh := hd i j hn
    rw [h,hammingDist_self] at hh
    omega
  have hc : C.card=128 := by
    simp only [C,Finset.card_image_of_injective _ he,Finset.card_univ,Fintype.card_fin]
  refine ⟨C,?_,?_⟩
  · rw [hc]
    norm_num
  · intro u hu v hv hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact hd i j (fun h => hne (congrArg encode h))

theorem target_bound : target_pred (128) := by
  exact checked_code

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
