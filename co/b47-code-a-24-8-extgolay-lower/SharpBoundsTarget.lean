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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/co/b47-code-a-24-8-extgolay-lower/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: existence of a binary code `C ⊆ (Fin 24 → Bool)` of minimum
    Hamming distance `≥ 8` and cardinality `≥ M` (`A(24, 8) ≥ M`). -/
def target_pred (M : ℝ) : Prop :=
  ∃ C : Finset (Fin 24 → Bool), M ≤ (C.card : ℝ) ∧
    ∀ u ∈ C, ∀ v ∈ C, u ≠ v →
      8 ≤ (Finset.univ.filter (fun i : Fin 24 => u i ≠ v i)).card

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

private def codeMask (i : ℕ) : ℕ := xorEncode [8391395, 8394182, 8399756, 8410904, 8433200, 8477792, 8566976, 8745344, 9102080, 9815552, 11242496, 14096384] i

private def good (i : ℕ) : Bool := (i==0) || Nat.ble 8 (popCount (codeMask i) 24)
set_option maxRecDepth 8192 in
private theorem checkChunk0 : scan good (0*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk1 : scan good (1*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk2 : scan good (2*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk3 : scan good (3*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk4 : scan good (4*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk5 : scan good (5*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk6 : scan good (6*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk7 : scan good (7*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk8 : scan good (8*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk9 : scan good (9*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk10 : scan good (10*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk11 : scan good (11*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk12 : scan good (12*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk13 : scan good (13*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk14 : scan good (14*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk15 : scan good (15*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk16 : scan good (16*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk17 : scan good (17*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk18 : scan good (18*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk19 : scan good (19*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk20 : scan good (20*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk21 : scan good (21*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk22 : scan good (22*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk23 : scan good (23*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk24 : scan good (24*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk25 : scan good (25*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk26 : scan good (26*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk27 : scan good (27*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk28 : scan good (28*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk29 : scan good (29*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk30 : scan good (30*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk31 : scan good (31*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk32 : scan good (32*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk33 : scan good (33*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk34 : scan good (34*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk35 : scan good (35*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk36 : scan good (36*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk37 : scan good (37*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk38 : scan good (38*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk39 : scan good (39*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk40 : scan good (40*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk41 : scan good (41*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk42 : scan good (42*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk43 : scan good (43*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk44 : scan good (44*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk45 : scan good (45*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk46 : scan good (46*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk47 : scan good (47*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk48 : scan good (48*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk49 : scan good (49*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk50 : scan good (50*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk51 : scan good (51*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk52 : scan good (52*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk53 : scan good (53*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk54 : scan good (54*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk55 : scan good (55*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk56 : scan good (56*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk57 : scan good (57*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk58 : scan good (58*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk59 : scan good (59*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk60 : scan good (60*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk61 : scan good (61*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk62 : scan good (62*64) 64 = true := rfl
set_option maxRecDepth 8192 in
private theorem checkChunk63 : scan good (63*64) 64 = true := rfl
private theorem weightChunks (i : Fin 64) : scan good (i.val*64) 64 = true := by
  fin_cases i
  · exact checkChunk0
  · exact checkChunk1
  · exact checkChunk2
  · exact checkChunk3
  · exact checkChunk4
  · exact checkChunk5
  · exact checkChunk6
  · exact checkChunk7
  · exact checkChunk8
  · exact checkChunk9
  · exact checkChunk10
  · exact checkChunk11
  · exact checkChunk12
  · exact checkChunk13
  · exact checkChunk14
  · exact checkChunk15
  · exact checkChunk16
  · exact checkChunk17
  · exact checkChunk18
  · exact checkChunk19
  · exact checkChunk20
  · exact checkChunk21
  · exact checkChunk22
  · exact checkChunk23
  · exact checkChunk24
  · exact checkChunk25
  · exact checkChunk26
  · exact checkChunk27
  · exact checkChunk28
  · exact checkChunk29
  · exact checkChunk30
  · exact checkChunk31
  · exact checkChunk32
  · exact checkChunk33
  · exact checkChunk34
  · exact checkChunk35
  · exact checkChunk36
  · exact checkChunk37
  · exact checkChunk38
  · exact checkChunk39
  · exact checkChunk40
  · exact checkChunk41
  · exact checkChunk42
  · exact checkChunk43
  · exact checkChunk44
  · exact checkChunk45
  · exact checkChunk46
  · exact checkChunk47
  · exact checkChunk48
  · exact checkChunk49
  · exact checkChunk50
  · exact checkChunk51
  · exact checkChunk52
  · exact checkChunk53
  · exact checkChunk54
  · exact checkChunk55
  · exact checkChunk56
  · exact checkChunk57
  · exact checkChunk58
  · exact checkChunk59
  · exact checkChunk60
  · exact checkChunk61
  · exact checkChunk62
  · exact checkChunk63

private theorem check_weight (i : Fin 4096) : good i.val=true := by
  let b : Fin 64 := ⟨i.val/64,by omega⟩
  have hh := scan_sound good (b.val*64) 64 (weightChunks b) (i.val%64) (by omega)
  have he : b.val*64+i.val%64=i.val := by dsimp [b]; omega
  rwa [he] at hh

private theorem certified_distance (i j : Fin 4096) (h : i≠j) :
    8 ≤ popCount (codeMask i.val ^^^ codeMask j.val) 24 := by
  let k : Fin 4096 := ⟨i.val ^^^ j.val,Nat.xor_lt_two_pow (n:=12) i.isLt j.isLt⟩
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

private theorem checked_code : target_pred (4096:ℝ) := by
  classical
  let encode (i : Fin 4096) := word 24 (codeMask i.val)
  let C : Finset (Fin 24 → Bool) := Finset.univ.image encode
  have hd (i j : Fin 4096) (hij : i≠j) : 8 ≤ hammingDist (encode i) (encode j) := by
    rw [show hammingDist (encode i) (encode j) = _ from dist_pop 24 _ _]
    exact certified_distance i j hij
  have he : Function.Injective encode := by
    intro i j h
    by_contra hn
    have hh := hd i j hn
    rw [h,hammingDist_self] at hh
    omega
  have hc : C.card=4096 := by
    simp only [C,Finset.card_image_of_injective _ he,Finset.card_univ,Fintype.card_fin]
  refine ⟨C,?_,?_⟩
  · rw [hc]
    norm_num
  · intro u hu v hv hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact hd i j (fun h => hne (congrArg encode h))

theorem target_bound : target_pred (4096) := by
  exact checked_code

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
