import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

set_option maxHeartbeats 400000

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: existence of a binary code `C ⊆ (Fin 16 → Bool)` of minimum
    Hamming distance `≥ 6` and cardinality `≥ M` (`A(16, 6) ≥ M`). -/
def nr_predicate (M : ℝ) : Prop :=
  ∃ C : Finset (Fin 16 → Bool), M ≤ (C.card : ℝ) ∧
    ∀ u ∈ C, ∀ v ∈ C, u ≠ v →
      6 ≤ (Finset.univ.filter (fun i : Fin 16 => u i ≠ v i)).card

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

private def codeBlock0 : Array ℕ := #[0, 427, 599, 1020, 1182, 1477, 1593, 1890, 2157, 2358, 2762, 2961, 3315, 3416, 3748, 3855]
private def codeBlock1 : Array ℕ := #[4218, 4381, 4833, 4998, 5159, 5552, 5708, 6107, 6356, 6467, 6847, 6952, 7305, 7662, 7698, 8053]
private def codeBlock2 : Array ℕ := #[8373, 8658, 8750, 9033, 9448, 9599, 9859, 10004, 10267, 10636, 10864, 11239, 11334, 11553, 11997, 12218]
private def codeBlock3 : Array ℕ := #[12495, 12644, 12952, 13107, 13393, 13578, 14070, 14253, 14498, 14841, 14853, 15198, 15420, 15767, 15979, 16320]
private def codeBlock4 : Array ℕ := #[16614, 16753, 17037, 17178, 17483, 17708, 18128, 18359, 18616, 18911, 18979, 19268, 19477, 19842, 20094, 20457]
private def codeBlock5 : Array ℕ := #[20627, 20936, 21044, 21359, 21757, 21846, 22186, 22273, 22542, 22949, 23129, 23538, 23648, 23867, 24263, 24476]
private def codeBlock6 : Array ℕ := #[24668, 24839, 25339, 25504, 25650, 26009, 26213, 26574, 26817, 26986, 27286, 27453, 27823, 28148, 28168, 28499]
private def codeBlock7 : Array ℕ := #[28713, 29118, 29250, 29653, 29828, 30179, 30239, 30584, 30839, 30992, 31468, 31627, 31962, 32077, 32433, 32550]
private def codeBlock8 : Array ℕ := #[32985, 33102, 33458, 33573, 33908, 34067, 34543, 34696, 34951, 35296, 35356, 35707, 35882, 36285, 36417, 36822]
private def codeBlock9 : Array ℕ := #[37036, 37367, 37387, 37712, 38082, 38249, 38549, 38718, 38961, 39322, 39526, 39885, 40031, 40196, 40696, 40867]
private def codeBlock10 : Array ℕ := #[41059, 41272, 41668, 41887, 41997, 42406, 42586, 42993, 43262, 43349, 43689, 43778, 44176, 44491, 44599, 44908]
private def codeBlock11 : Array ℕ := #[45078, 45441, 45693, 46058, 46267, 46556, 46624, 46919, 47176, 47407, 47827, 48052, 48357, 48498, 48782, 48921]
private def codeBlock12 : Array ℕ := #[49215, 49556, 49768, 50115, 50337, 50682, 50694, 51037, 51282, 51465, 51957, 52142, 52428, 52583, 52891, 53040]
private def codeBlock13 : Array ℕ := #[53317, 53538, 53982, 54201, 54296, 54671, 54899, 55268, 55531, 55676, 55936, 56087, 56502, 56785, 56877, 57162]
private def codeBlock14 : Array ℕ := #[57482, 57837, 57873, 58230, 58583, 58688, 59068, 59179, 59428, 59827, 59983, 60376, 60537, 60702, 61154, 61317]
private def codeBlock15 : Array ℕ := #[61680, 61787, 62119, 62220, 62574, 62773, 63177, 63378, 63645, 63942, 64058, 64353, 64515, 64936, 65108, 65535]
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
  | 9 => codeBlock9
  | 10 => codeBlock10
  | 11 => codeBlock11
  | 12 => codeBlock12
  | 13 => codeBlock13
  | 14 => codeBlock14
  | 15 => codeBlock15
  | _ => #[]).getD (i%16) 0

private def rowGood (i : ℕ) : Bool :=
  scan (fun j => (decide (j≤i)) || Nat.ble 6 (popCount (codeMask i ^^^ codeMask j) 16)) 0 256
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
set_option maxRecDepth 8192 in
private theorem rowChunk36 : scan rowGood (36*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk37 : scan rowGood (37*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk38 : scan rowGood (38*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk39 : scan rowGood (39*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk40 : scan rowGood (40*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk41 : scan rowGood (41*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk42 : scan rowGood (42*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk43 : scan rowGood (43*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk44 : scan rowGood (44*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk45 : scan rowGood (45*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk46 : scan rowGood (46*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk47 : scan rowGood (47*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk48 : scan rowGood (48*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk49 : scan rowGood (49*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk50 : scan rowGood (50*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk51 : scan rowGood (51*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk52 : scan rowGood (52*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk53 : scan rowGood (53*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk54 : scan rowGood (54*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk55 : scan rowGood (55*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk56 : scan rowGood (56*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk57 : scan rowGood (57*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk58 : scan rowGood (58*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk59 : scan rowGood (59*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk60 : scan rowGood (60*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk61 : scan rowGood (61*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk62 : scan rowGood (62*4) 4 = true := rfl
set_option maxRecDepth 8192 in
private theorem rowChunk63 : scan rowGood (63*4) 4 = true := rfl
private theorem rowChunks (i : Fin 64) : scan rowGood (i.val*4) 4 = true := by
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
  · exact rowChunk36
  · exact rowChunk37
  · exact rowChunk38
  · exact rowChunk39
  · exact rowChunk40
  · exact rowChunk41
  · exact rowChunk42
  · exact rowChunk43
  · exact rowChunk44
  · exact rowChunk45
  · exact rowChunk46
  · exact rowChunk47
  · exact rowChunk48
  · exact rowChunk49
  · exact rowChunk50
  · exact rowChunk51
  · exact rowChunk52
  · exact rowChunk53
  · exact rowChunk54
  · exact rowChunk55
  · exact rowChunk56
  · exact rowChunk57
  · exact rowChunk58
  · exact rowChunk59
  · exact rowChunk60
  · exact rowChunk61
  · exact rowChunk62
  · exact rowChunk63

private theorem check_row (i : Fin 256) : rowGood i.val=true := by
  let b : Fin 64 := ⟨i.val/4,by omega⟩
  have hh := scan_sound rowGood (b.val*4) 4 (rowChunks b) (i.val%4) (by omega)
  have he : b.val*4+i.val%4=i.val := by dsimp [b]; omega
  rwa [he] at hh

private theorem distance_lt (i j : Fin 256) (h : i<j) :
    6 ≤ popCount (codeMask i.val ^^^ codeMask j.val) 16 := by
  have hh := scan_sound _ 0 256 (check_row i) j.val j.isLt
  rw [zero_add] at hh
  have hn : ¬ j.val≤i.val := by exact not_le_of_gt h
  simp only [decide_eq_false hn,Bool.false_or,Nat.ble_eq] at hh
  exact hh

private theorem certified_distance (i j : Fin 256) (h : i≠j) :
    6 ≤ popCount (codeMask i.val ^^^ codeMask j.val) 16 := by
  rcases lt_or_gt_of_ne h with h|h
  · exact distance_lt i j h
  · rw [Nat.xor_comm]
    exact distance_lt j i h

private theorem checked_code : nr_predicate (256:ℝ) := by
  classical
  let encode (i : Fin 256) := word 16 (codeMask i.val)
  let C : Finset (Fin 16 → Bool) := Finset.univ.image encode
  have hd (i j : Fin 256) (hij : i≠j) : 6 ≤ hammingDist (encode i) (encode j) := by
    rw [show hammingDist (encode i) (encode j) = _ from dist_pop 16 _ _]
    exact certified_distance i j hij
  have he : Function.Injective encode := by
    intro i j h
    by_contra hn
    have hh := hd i j hn
    rw [h,hammingDist_self] at hh
    omega
  have hc : C.card=256 := by
    simp only [C,Finset.card_image_of_injective _ he,Finset.card_univ,Fintype.card_fin]
  refine ⟨C,?_,?_⟩
  · rw [hc]
    norm_num
  · intro u hu v hv hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact hd i j (fun h => hne (congrArg encode h))


end SharpBounds

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: existence of a binary code `C ⊆ (Fin 15 → Bool)` of minimum
    Hamming distance `≥ 5` and cardinality `≥ M` (`A(15, 5) ≥ M`). -/
def target_pred (M : ℝ) : Prop :=
  ∃ C : Finset (Fin 15 → Bool), M ≤ (C.card : ℝ) ∧
    ∀ u ∈ C, ∀ v ∈ C, u ≠ v →
      5 ≤ (Finset.univ.filter (fun i : Fin 15 => u i ≠ v i)).card

private def puncture (n : ℕ) (u : Fin (n+1) → Bool) (i : Fin n) : Bool := u i.castSucc

private theorem puncture_dist (n : ℕ) (u v : Fin (n+1) → Bool) :
    (Finset.univ.filter fun i => u i ≠ v i).card ≤
      (Finset.univ.filter fun i => puncture n u i ≠ puncture n v i).card + 1 := by
  calc
    _ = ∑ i : Fin (n+1), if u i ≠ v i then (1 : ℕ) else 0 := (Finset.sum_boole _ _).symm
    _ = (∑ i : Fin n, if u i.castSucc ≠ v i.castSucc then (1 : ℕ) else 0) +
          (if u (Fin.last n) ≠ v (Fin.last n) then (1 : ℕ) else 0) := Fin.sum_univ_castSucc _
    _ ≤ _ := by
      unfold puncture
      rw [Finset.sum_boole]
      exact Nat.add_le_add_left (by split <;> omega) _

theorem target_bound : target_pred (256 : ℝ) := by
  obtain ⟨C, hC, hdist⟩ := checked_code
  let P := C.image (puncture 15)
  have hinj : Set.InjOn (puncture 15) C := by
    intro u hu v hv huv
    by_contra hn
    have h6 := (hdist u hu v hv hn).trans (puncture_dist 15 u v)
    simp [huv] at h6
  refine ⟨P, ?_, ?_⟩
  · simpa only [P, Finset.card_image_of_injOn hinj] using hC
  · intro u hu v hv hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    have hD := hdist a ha b hb (fun he => hne (congrArg (puncture 15) he))
    exact Nat.le_of_succ_le_succ (hD.trans (puncture_dist 15 a b))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
