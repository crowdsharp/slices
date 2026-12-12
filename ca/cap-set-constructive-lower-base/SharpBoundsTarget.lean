/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.CapSetConstructiveLowerBaseBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : CapSetConstructiveLowerBaseBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ca/cap-set-constructive-lower-base/ (exclude .lake/) -/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum

/- @donor: hill-112-point-six-dimensional-ternary-cap | Explicit Hill cap with a kernel-checked digit certificate and cardinality 112. -/
namespace HillCap

/- Coordinate construction from the classical Hill cap over the support design
   123, 124, 135, 146, 156, 236, 245, 256, 345, 346. See
   https://arxiv.org/abs/2611.19543, Section 2, and
   R. Hill, Caps and codes, Discrete Math. 22 (1978), 111–137. -/
private def codes0 : List ℕ := [13, 14, 16, 17, 22, 23, 25, 26]
private def codes1 : List ℕ := [31, 32, 34, 35, 58, 59, 61, 62]
private def codes2 : List ℕ := [91, 92, 100, 101, 111, 114, 117, 126]
private def codes3 : List ℕ := [138, 141, 144, 153, 172, 173, 181, 182]
private def codes4 : List ℕ := [192, 195, 198, 207, 219, 222, 225, 234]
private def codes5 : List ℕ := [255, 258, 264, 267, 271, 272, 279, 288]
private def codes6 : List ℕ := [298, 299, 306, 315, 325, 326, 327, 330]
private def codes7 : List ℕ := [364, 368, 374, 376, 392, 394, 400, 404]
private def codes8 : List ℕ := [406, 407, 408, 411, 446, 448, 454, 458]
private def codes9 : List ℕ := [472, 476, 482, 484, 498, 501, 507, 510]
private def codes10 : List ℕ := [514, 515, 522, 531, 541, 542, 549, 558]
private def codes11 : List ℕ := [568, 569, 570, 573, 608, 610, 616, 620]
private def codes12 : List ℕ := [634, 638, 644, 646, 649, 650, 651, 654]
private def codes13 : List ℕ := [688, 692, 698, 700, 716, 718, 724, 728]
private def codes : List ℕ := codes0 ++ codes1 ++ codes2 ++ codes3 ++ codes4 ++ codes5 ++ codes6 ++ codes7 ++ codes8 ++ codes9 ++ codes10 ++ codes11 ++ codes12 ++ codes13
private def mask : ℕ := 1501981063492961411952637445447124447754428995474048756391141281132566834771754234672320410453904927893965483302964397750490341890341595995365955859177605172773525863330701837985157925227981851649532767068699542662897664

private def digit (x i : ℕ) : ℕ := (x / 3^i) % 3
private def decode (x : ℕ) (i : Fin 6) : Fin 3 :=
  ⟨digit x i.val, Nat.mod_lt _ (by decide)⟩

private def encode (x : Fin 6 → Fin 3) : ℕ :=
  (x 0).val + 3*(x 1).val + 9*(x 2).val + 27*(x 3).val + 81*(x 4).val + 243*(x 5).val

private theorem encode_decode {x : ℕ} (hx : x < 729) : encode (decode x) = x := by
  norm_num [encode, decode, digit, Fin.val_ofNat]
  omega

private def third (x y i : ℕ) : ℕ := (6 - (digit x i + digit y i)) % 3
private def partner (x y : ℕ) : ℕ :=
  third x y 0 + 3*third x y 1 + 9*third x y 2 + 27*third x y 3 +
    81*third x y 4 + 243*third x y 5

private def partnerSafe (x : ℕ) : Bool :=
  codes.all (fun y => x == y || !(mask.testBit (partner x y)))

private theorem codes0_valid : codes0.all partnerSafe = true := by decide +kernel
private theorem codes1_valid : codes1.all partnerSafe = true := by decide +kernel
private theorem codes2_valid : codes2.all partnerSafe = true := by decide +kernel
private theorem codes3_valid : codes3.all partnerSafe = true := by decide +kernel
private theorem codes4_valid : codes4.all partnerSafe = true := by decide +kernel
private theorem codes5_valid : codes5.all partnerSafe = true := by decide +kernel
private theorem codes6_valid : codes6.all partnerSafe = true := by decide +kernel
private theorem codes7_valid : codes7.all partnerSafe = true := by decide +kernel
private theorem codes8_valid : codes8.all partnerSafe = true := by decide +kernel
private theorem codes9_valid : codes9.all partnerSafe = true := by decide +kernel
private theorem codes10_valid : codes10.all partnerSafe = true := by decide +kernel
private theorem codes11_valid : codes11.all partnerSafe = true := by decide +kernel
private theorem codes12_valid : codes12.all partnerSafe = true := by decide +kernel
private theorem codes13_valid : codes13.all partnerSafe = true := by decide +kernel

private theorem safe (x y : ℕ) (hx : x ∈ codes) (hy : y ∈ codes) (hne : x ≠ y) :
    mask.testBit (partner x y) = false := by
  have hc : codes.all partnerSafe = true := by
    simp only [codes, List.all_append, codes0_valid, codes1_valid, codes2_valid, codes3_valid, codes4_valid, codes5_valid, codes6_valid, codes7_valid, codes8_valid, codes9_valid, codes10_valid, codes11_valid, codes12_valid, codes13_valid, Bool.and_self]
  have h1 := List.all_eq_true.mp hc x hx
  have h2 := List.all_eq_true.mp h1 y hy
  simpa [hne] using h2

private theorem codesOK : codes.all (fun x => decide (x < 729) && mask.testBit x) = true :=
  by decide +kernel

private theorem code_bounds {x : ℕ} (hx : x ∈ codes) : x < 729 ∧ mask.testBit x = true := by
  simpa using List.all_eq_true.mp codesOK x hx

def points : Finset (Fin 6 → Fin 3) := codes.toFinset.image decode

theorem points_card : points.card = 112 := by
  unfold points
  rw [Finset.card_image_of_injOn]
  · exact (by decide +kernel)
  · intro a ha b hb hab
    have h := congrArg encode hab
    rw [encode_decode (code_bounds (List.mem_toFinset.mp ha)).1,
      encode_decode (code_bounds (List.mem_toFinset.mp hb)).1] at h
    exact h

theorem points_cap (x : Fin 6 → Fin 3) (hx : x ∈ points) (y : Fin 6 → Fin 3)
    (hy : y ∈ points) (z : Fin 6 → Fin 3) (hz : z ∈ points)
    (h : ∀ i : Fin 6, ((x i).val + (y i).val + (z i).val) % 3 = 0) :
    x = y ∧ y = z := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
  have hthird (i : Fin 6) : third a b i.val = (decode c i).val := by
    have hh := h i
    have ha' := (decode a i).isLt
    have hb' := (decode b i).isLt
    have hc' := (decode c i).isLt
    change (6 - ((decode a i).val + (decode b i).val)) % 3 = (decode c i).val
    omega
  by_cases hab : a = b
  · subst b
    refine ⟨rfl, funext fun i => Fin.ext ?_⟩
    have hh := h i
    have ha' := (decode a i).isLt
    have hc' := (decode c i).isLt
    omega
  · exfalso
    have hp := safe a b (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have hpc : partner a b = c := calc
      _ = encode (decode c) := by
        unfold partner encode
        have h0 : third a b 0 = (decode c 0).val := hthird 0
        have h1 : third a b 1 = (decode c 1).val := hthird 1
        have h2 : third a b 2 = (decode c 2).val := hthird 2
        have h3 : third a b 3 = (decode c 3).val := hthird 3
        have h4 : third a b 4 = (decode c 4).val := hthird 4
        have h5 : third a b 5 = (decode c 5).val := hthird 5
        rw [h0, h1, h2, h3, h4, h5]
      _ = c := encode_decode (code_bounds (List.mem_toFinset.mp hc)).1
    rw [hpc, (code_bounds (List.mem_toFinset.mp hc)).2] at hp
    exact Bool.noConfusion hp

example : ∃ A : Finset (Fin 6 → Fin 3), A.card = 112 := ⟨points, points_card⟩

end HillCap
/- @end_donor -/

open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Constructive Cap-Set Tensor-Power Lower Base (∃ d ≥ 1 and Cap Set A ⊆ 𝔽₃^d with |A|^{1/d} ≥ C) (`cap-set-constructive-lower-base`):
    Certified exponential lower base C <= |A|^(1/d) of constructive cap sets in F_3^d. -/
def CapSetConstructiveLowerBaseBound (C : ℝ) : Prop :=
  0 < C ∧
  ∃ (d : ℕ) (A : Finset (Fin d → Fin 3)),
    1 ≤ d ∧
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      (∀ i : Fin d, ((x i).val + (y i).val + (z i).val) % 3 = 0) → x = y ∧ y = z) ∧
    (C ^ d) ≤ (A.card : ℝ)

theorem target_bound : CapSetConstructiveLowerBaseBound (2195514638609922812 / 1000000000000000000 : ℝ) := by
  refine ⟨by norm_num, 6, HillCap.points, by decide, HillCap.points_cap, ?_⟩
  rw [HillCap.points_card]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
