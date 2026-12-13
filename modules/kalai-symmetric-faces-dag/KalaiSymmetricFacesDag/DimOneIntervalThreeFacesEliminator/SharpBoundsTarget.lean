import KalaiSymmetricFacesDag.Specs
import Mathlib.Analysis.Convex.Topology
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

open scoped Classical

namespace KalaiSymmetricFacesDag.DimOneIntervalThreeFacesEliminator

private abbrev Point := Fin 1 → ℝ

private theorem point_eq {a b : Point} (h : a 0 = b 0) : a = b := by
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  rw [hi, h]

private def face (P : Set Point) (w : Point) : Set Point :=
  {x ∈ P | ∀ y ∈ P, (∑ i : Fin 1, w i * y i) ≤ (∑ i : Fin 1, w i * x i)}

private theorem face_eq_singleton (P : Set Point) (w a : Point) (ha : a ∈ P)
    (hmax : ∀ z ∈ P, w 0 * z 0 ≤ w 0 * a 0) (hw : w 0 ≠ 0) :
    face P w = {a} := by
  ext z
  simp only [face, Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.sum_univ_one]
  constructor
  · rintro ⟨hz, hzmax⟩
    exact point_eq (mul_left_cancel₀ hw (le_antisymm (hmax z hz) (hzmax a ha)))
  · rintro rfl
    exact ⟨ha, hmax⟩

private theorem face_zero (P : Set Point) (w : Point) (hw : w 0 = 0) : face P w = P := by
  ext z
  simp [face, hw]
theorem d1_kalai_3faces_ok : KalaiSymmetricFacesDag.Specs.DimOneIntervalThreeFacesEliminatorSpec := by
  intro V P hSym hInt
  have hPN : P.Nonempty := hInt.mono interior_subset
  have hCompact : IsCompact P :=
    (Finset.finite_toSet V).isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨x, hx, hxmax⟩ := hCompact.exists_isMaxOn hPN (continuous_apply 0).continuousOn
  have hmax (z : Point) (hz : z ∈ P) : z 0 ≤ x 0 := isMaxOn_iff.mp hxmax z hz
  have hxneg : -x ∈ P := (hSym x).mp hx
  have hmin (z : Point) (hz : z ∈ P) : (-x) 0 ≤ z 0 := by
    have h := hmax (-z) ((hSym z).mp hz)
    simp only [Pi.neg_apply] at *
    linarith only [h]
  have hxpos : 0 < x 0 := by
    by_contra! hxnonpos
    have hSub : P ⊆ ({0} : Set Point) := by
      intro z hz
      rw [Set.mem_singleton_iff]
      apply point_eq
      have h₁ := hmax z hz
      have h₂ := hmin z hz
      simp only [Pi.neg_apply, Pi.zero_apply] at *
      linarith only [h₁, h₂, hxnonpos]
    have hemp : interior P ⊆ (∅ : Set Point) := by
      simpa only [interior_singleton] using interior_mono hSub
    obtain ⟨z, hz⟩ := hInt
    exact hemp hz
  have hne : x ≠ -x := by
    intro hEq
    have h := congrFun hEq 0
    simp only [Pi.neg_apply] at h
    linarith
  let U : Set Point := {x}
  let L : Set Point := {-x}
  have hU : U = face P (fun _ => 1) := by
    symm
    apply face_eq_singleton P _ x hx
    · simpa using hmax
    · simp
  have hL : L = face P (fun _ => -1) := by
    symm
    apply face_eq_singleton P _ (-x) hxneg
    · intro z hz
      simpa only [neg_one_mul, neg_le_neg_iff] using hmin z hz
    · simp
  have hP : P = face P 0 := (face_zero P _ rfl).symm
  have hFaces : Specs.nonemptyExposedFaces P = ({U, L, P} : Set (Set Point)) := by
    ext F
    constructor
    · rintro ⟨_, w, rfl⟩
      change face P w ∈ ({U, L, P} : Set (Set Point))
      rcases lt_trichotomy (w 0) 0 with hw | hw | hw
      · have h := face_eq_singleton P w (-x) hxneg
          (fun z hz => mul_le_mul_of_nonpos_left (hmin z hz) hw.le) hw.ne
        simp [h, L]
      · simp [face_zero P w hw]
      · have h := face_eq_singleton P w x hx
          (fun z hz => mul_le_mul_of_nonneg_left (hmax z hz) hw.le) hw.ne'
        simp [h, U]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl | rfl)
      · exact ⟨⟨x, rfl⟩, (fun _ => 1), hU⟩
      · exact ⟨⟨-x, rfl⟩, (fun _ => -1), hL⟩
      · exact ⟨hPN, 0, hP⟩
  have hUP : U ≠ P := by
    intro h
    have : -x ∈ U := h.symm ▸ hxneg
    exact hne (Set.mem_singleton_iff.mp this).symm
  have hLP : L ≠ P := by
    intro h
    have : x ∈ L := h.symm ▸ hx
    exact hne (Set.mem_singleton_iff.mp this)
  have hUL : U ≠ L := by
    intro h
    have : x ∈ L := h ▸ (show x ∈ U from rfl)
    exact hne (Set.mem_singleton_iff.mp this)
  rw [hFaces, Set.ncard_insert_of_notMem (by simp [hUL, hUP]), Set.ncard_pair hLP]

end KalaiSymmetricFacesDag.DimOneIntervalThreeFacesEliminator
