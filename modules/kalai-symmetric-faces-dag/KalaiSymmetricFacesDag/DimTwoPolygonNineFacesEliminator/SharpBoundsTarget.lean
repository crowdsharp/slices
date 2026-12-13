import KalaiSymmetricFacesDag.Specs
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

open scoped Classical BigOperators

namespace KalaiSymmetricFacesDag.DimTwoPolygonNineFacesEliminator

private noncomputable def dotL {d : ℕ} (w : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, w i * x i
  map_add' x y := by simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

private abbrev maxFace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Set E) (L : E →ₗ[ℝ] ℝ) : Set E :=
  {x ∈ P | ∀ y ∈ P, L y ≤ L x}

private theorem bounded_hull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {V : Set E} (L : E →ₗ[ℝ] ℝ) {c : ℝ} (h : ∀ z ∈ V, L z ≤ c) :
    ∀ z ∈ convexHull ℝ V, L z ≤ c :=
  fun _ hz => convexHull_min (t := L ⁻¹' Set.Iic c)
    (fun _ hz => h _ hz) ((convex_Iic c).linear_preimage L) hz

private theorem level_hull {E : Type} [AddCommGroup E] [Module ℝ E]
    {V : Set E} (L : E →ₗ[ℝ] ℝ) {c : ℝ} (h : ∀ z ∈ V, L z ≤ c) :
    {z ∈ convexHull ℝ V | L z = c} = convexHull ℝ {z ∈ V | L z = c} := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hL⟩
    rw [convexHull_eq] at hx
    obtain ⟨ι, t, a, z, hnonneg, hsum, hz, rfl⟩ := hx
    have hTotal : ∑ i ∈ t, a i * (c - L (z i)) = 0 := by
      have hval : ∑ i ∈ t, a i * L (z i) = c := by
        simpa only [Finset.centerMass_eq_of_sum_1 _ _ hsum, map_sum, map_smul, smul_eq_mul] using hL
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, hval, sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
      mul_nonneg (hnonneg i hi) (sub_nonneg.mpr (h _ (hz i hi)))).1 hTotal
    let t' := t.filter (fun i => L (z i) = c)
    have hdrop (i) (hi : i ∈ t) (hnot : i ∉ t') : a i = 0 := by
      refine (mul_eq_zero.mp (hzero i hi)).resolve_right ?_
      intro he
      exact hnot (Finset.mem_filter.mpr ⟨hi, (sub_eq_zero.mp he).symm⟩)
    rw [← Finset.centerMass_subset z (Finset.filter_subset _ _) hdrop]
    apply Finset.centerMass_mem_convexHull
    · intro i hi
      exact hnonneg i (Finset.mem_filter.mp hi).1
    · rw [Finset.sum_subset (Finset.filter_subset _ _) hdrop, hsum]
      norm_num
    · intro i hi
      exact ⟨hz i (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
  · refine convexHull_min (fun z hz => ⟨subset_convexHull ℝ V hz.1, hz.2⟩) ?_
    exact (convex_convexHull ℝ V).inter ((convex_singleton c).linear_preimage L)

private theorem max_face_eq_level {E : Type} [AddCommGroup E] [Module ℝ E]
    {V : Set E} (L : E →ₗ[ℝ] ℝ) {a : E} (ha : a ∈ V)
    (hmax : ∀ z ∈ V, L z ≤ L a) :
    maxFace (convexHull ℝ V) L = convexHull ℝ {z ∈ V | L z = L a} := by
  rw [← level_hull L hmax]
  ext x
  change (x ∈ convexHull ℝ V ∧ _) ↔ (x ∈ convexHull ℝ V ∧ _)
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, le_antisymm (bounded_hull L hmax x hx) (h a (subset_convexHull ℝ _ ha))⟩
  · rintro ⟨hx, he⟩
    exact ⟨hx, fun z hz => he ▸ bounded_hull L hmax z hz⟩

private theorem max_face_singleton {E : Type} [AddCommGroup E] [Module ℝ E]
    {V : Set E} (L : E →ₗ[ℝ] ℝ) {a : E} (ha : a ∈ V)
    (hstrict : ∀ z ∈ V, z ≠ a → L z < L a) :
    maxFace (convexHull ℝ V) L = {a} := by
  have hmax (z) (hz : z ∈ V) : L z ≤ L a := by
    by_cases h : z = a
    · simp [h]
    · exact (hstrict z hz h).le
  rw [max_face_eq_level L ha hmax]
  have he : {z ∈ V | L z = L a} = {a} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz, he⟩
      by_contra h
      exact (hstrict z hz h).ne he
    · rintro rfl
      exact ⟨ha, rfl⟩
  rw [he, convexHull_singleton]

theorem finite_exposed_faces {d : ℕ} (V : Finset (Fin d → ℝ)) :
    (Specs.nonemptyExposedFaces (convexHull ℝ (V : Set (Fin d → ℝ)))).Finite := by
  refine (V.powerset.finite_toSet.image (fun s : Finset (Fin d → ℝ) => convexHull ℝ (s : Set (Fin d → ℝ)))).subset ?_
  rintro F ⟨⟨x, hx⟩, w, rfl⟩
  let L := dotL w
  have hV : V.Nonempty := by
    by_contra h
    have he : V = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hx' : x ∈ convexHull ℝ (V : Set (Fin d → ℝ)) := hx.1
    simp [he] at hx'
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image V L hV
  refine ⟨V.filter (fun z => L z = L a), Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
  change convexHull ℝ (↑(V.filter (fun z => L z = L a)) : Set (Fin d → ℝ)) =
    maxFace (convexHull ℝ (V : Set (Fin d → ℝ))) L
  rw [max_face_eq_level L ha hmax]
  congr 1
  ext z
  simp

private abbrev Point := Fin 2 → ℝ
private abbrev Lin := Point →ₗ[ℝ] ℝ

private theorem point_eq {a b : Point} (h₀ : a 0 = b 0) (h₁ : a 1 = b 1) : a = b := by
  funext i
  fin_cases i <;> assumption

private theorem dotL_two (w z : Point) : dotL w z = w 0 * z 0 + w 1 * z 1 := by
  simp [dotL, Fin.sum_univ_two]

private theorem dotL_rep (L : Lin) : ∃ w : Point, dotL w = L := by
  let u : Point := ![1, 0]
  let v : Point := ![0, 1]
  refine ⟨![L u, L v], ?_⟩
  apply LinearMap.ext
  intro z
  have hz : z 0 • u + z 1 • v = z := by
    apply point_eq <;> simp [u, v]
  rw [dotL_two]
  calc
    (![L u, L v] : Point) 0 * z 0 + (![L u, L v] : Point) 1 * z 1 =
        L (z 0 • u + z 1 • v) := by simp [mul_comm]
    _ = L z := congrArg L hz

private theorem exposed_of_max {P : Set Point} (l : Lin) (hne : (maxFace P l).Nonempty) :
    maxFace P l ∈ Specs.nonemptyExposedFaces P := by
  obtain ⟨w, rfl⟩ := dotL_rep l
  exact ⟨hne,w,rfl⟩

private theorem face_neg {P : Set Point} (hSym : ∀ x : Point, x ∈ P ↔ -x ∈ P) (l : Lin) :
    maxFace P (-l) = {z | -z ∈ maxFace P l} := by
  ext x
  change (x ∈ P ∧ _) ↔ (-x ∈ P ∧ _)
  constructor
  · rintro ⟨hx, hxMax⟩
    refine ⟨(hSym x).mp hx, ?_⟩
    intro y hy
    have h := hxMax (-y) ((hSym y).mp hy)
    simpa only [LinearMap.neg_apply, map_neg, neg_neg] using h
  · rintro ⟨hx, hxMax⟩
    refine ⟨(hSym x).mpr hx, ?_⟩
    intro y hy
    have h := hxMax (-y) ((hSym y).mp hy)
    simpa only [LinearMap.neg_apply, map_neg] using h

private theorem positive_generator {V : Finset Point} {P : Set Point}
    (hP : P = convexHull ℝ (V : Set Point)) (hSym : ∀ x : Point, x ∈ P ↔ -x ∈ P)
    (hInt : (interior P).Nonempty) (L : Lin) (hL : L ≠ 0) :
    ∃ z ∈ V, 0 < L z := by
  by_contra! h
  have hl (z) (hz : z ∈ P) : L z ≤ 0 :=
    bounded_hull L (fun x hx => h x hx) z (hP ▸ hz)
  have hsub : P ⊆ (L.ker : Set Point) := by
    intro z hz
    have hu := hl z hz
    have hv := hl (-z) ((hSym z).mp hz)
    rw [map_neg] at hv
    exact LinearMap.mem_ker.mpr (by linarith)
  have he := L.ker.eq_top_of_nonempty_interior' (hInt.mono (interior_mono hsub))
  apply hL
  apply LinearMap.ext
  intro z
  apply LinearMap.mem_ker.mp
  rw [he]
  exact Submodule.mem_top

private def normSq (z : Point) : ℝ := z 0 ^ 2 + z 1 ^ 2

private theorem normSq_pos {z : Point} (hz : z ≠ 0) : 0 < normSq z := by
  unfold normSq
  by_contra! h
  have h₀ : z 0 = 0 := by nlinarith [sq_nonneg (z 1)]
  have h₁ : z 1 = 0 := by nlinarith [sq_nonneg (z 0)]
  exact hz (point_eq h₀ h₁)

private theorem unique_dot_max {V : Finset Point} {v : Point}
    (hmax : ∀ z ∈ V, normSq z ≤ normSq v) :
    ∀ z ∈ V, z ≠ v → dotL v z < dotL v v := by
  intro z hz hne
  have hlt := normSq_pos (sub_ne_zero.mpr hne)
  have hle := hmax z hz
  simp only [normSq, Pi.sub_apply] at hlt hle
  rw [dotL_two, dotL_two]
  nlinarith only [hlt, hle]

private def turn (v : Point) : Point := ![-v 1, v 0]

private theorem turn_zero (v : Point) : dotL (turn v) v = 0 := by
  rw [dotL_two]
  simp [turn]
  ring

private theorem turn_self (v : Point) : dotL (turn v) (turn v) = normSq v := by
  rw [dotL_two]
  simp [turn, normSq]
  ring

private theorem point_eq_of_dot_and_turn {v a z : Point} (hv : 0 < normSq v)
    (h₁ : dotL v z = dotL v a) (h₂ : dotL (turn v) z = dotL (turn v) a) : z = a := by
  simp only [dotL_two] at h₁ h₂
  simp [turn] at h₂
  apply point_eq
  · have he : normSq v * (z 0 - a 0) = 0 := by
      unfold normSq
      linear_combination v 0 * h₁ - v 1 * h₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hv.ne')
  · have he : normSq v * (z 1 - a 1) = 0 := by
      unfold normSq
      linear_combination v 1 * h₁ + v 0 * h₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hv.ne')

private theorem max_tie (V : Finset Point) (L W : Lin) {v : Point}
    (hmax : ∀ z ∈ V, z ≠ v → L z < L v) (hex : ∃ z ∈ V, W v < W z) :
    ∃ t : ℝ, ∃ a ∈ V, 0 < t ∧ W v < W a ∧
      (L + t • W) a = (L + t • W) v ∧ ∀ z ∈ V, (L + t • W) z ≤ (L + t • W) v := by
  let S := V.filter (fun z => W v < W z)
  let ratio (z : Point) := (L v - L z) / (W z - W v)
  have hs : S.Nonempty := by
    obtain ⟨z, hz, hw⟩ := hex
    exact ⟨z, Finset.mem_filter.mpr ⟨hz, hw⟩⟩
  obtain ⟨a, ha, hmin⟩ := S.exists_min_image ratio hs
  have ha' := Finset.mem_filter.mp ha
  have hpos : 0 < ratio a := div_pos (sub_pos.mpr (hmax a ha'.1 (fun he =>
    ha'.2.ne (congrArg W he).symm))) (sub_pos.mpr ha'.2)
  have heq : ratio a * (W a - W v) = L v - L a :=
    div_mul_cancel₀ _ (sub_pos.mpr ha'.2).ne'
  refine ⟨ratio a, a, ha'.1, hpos, ha'.2, ?_, ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith only [heq]
  · intro z hz
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases hW : W v < W z
    · have hrat := hmin z (Finset.mem_filter.mpr ⟨hz, hW⟩)
      have h' : ratio a * (W z - W v) ≤ L v - L z := (le_div_iff₀ (sub_pos.mpr hW)).mp hrat
      linarith only [h']
    · have hw := mul_le_mul_of_nonneg_left (le_of_not_gt hW) hpos.le
      by_cases h : z = v
      · simp [h]
      · linarith only [hmax z hz h, hw]

private theorem strict_lex (V : Finset Point) (L W : Lin) {a : Point} (ha : a ∈ V)
    (hMax : ∀ z ∈ V, L z ≤ L a)
    (hTie : ∀ z ∈ V, L z = L a → z ≠ a → W z < W a) :
    ∃ H : Lin, ∀ z ∈ V, z ≠ a → H z < H a := by
  let bound (z : Point) :=
    if L z < L a ∧ W a < W z then (L a - L z) / (W z - W a) else 1
  have hPos (z : Point) : 0 < bound z := by
    unfold bound
    split_ifs with h
    · exact div_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)
    · exact zero_lt_one
  obtain ⟨b, hb, hmin⟩ := V.exists_min_image bound ⟨a, ha⟩
  let ε := bound b / 2
  have hε : 0 < ε := by dsimp [ε]; linarith only [hPos b]
  refine ⟨L + ε • W, ?_⟩
  intro z hz hne
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rcases lt_or_eq_of_le (hMax z hz) with hl | he
  · by_cases hw : W a < W z
    · have hh : ε < (L a - L z) / (W z - W a) := by
        have hs : bound b ≤ (L a - L z) / (W z - W a) := by
          simpa [bound, hl, hw] using hmin z hz
        dsimp [ε]
        linarith only [hs, hPos b]
      have hs := (lt_div_iff₀ (sub_pos.mpr hw)).mp hh
      linarith only [hs]
    · exact add_lt_add_of_lt_of_le hl (mul_le_mul_of_nonneg_left (le_of_not_gt hw) hε.le)
  · exact add_lt_add_of_le_of_lt he.le (mul_lt_mul_of_pos_left (hTie z hz he hne) hε)

private theorem not_singleton_of_two {F : Set Point} {x y : Point}
    (hx : x ∈ F) (hy : y ∈ F) (hne : x ≠ y) (z : Point) : ({z} : Set Point) ≠ F := by
  intro he
  have hx' : x = z := Set.mem_singleton_iff.mp (he.symm ▸ hx)
  have hy' : y = z := Set.mem_singleton_iff.mp (he.symm ▸ hy)
  exact hne (hx'.trans hy'.symm)

theorem d2_kalai_9faces_ok : Specs.DimTwoPolygonNineFacesEliminatorSpec := by
  intro V P hSym hInt
  have hPN : P.Nonempty := hInt.mono interior_subset
  let X : Lin := dotL ![1, 0]
  have hX : X ≠ 0 := by
    intro he
    have h := congrArg (fun L : Lin => L ![1, 0]) he
    norm_num [X, dotL_two] at h
  obtain ⟨x, hx, hxPos⟩ := positive_generator rfl hSym hInt X hX
  have hxNe : x ≠ 0 := fun he => by simp [he] at hxPos
  obtain ⟨v, hv, hlong⟩ := V.exists_max_image normSq ⟨x, hx⟩
  have hvPos : 0 < normSq v := (normSq_pos hxNe).trans_le (hlong x hx)
  let L : Lin := dotL v
  let W : Lin := dotL (turn v)
  have hLv : L v = normSq v := by simp only [L, dotL_two, normSq, pow_two]
  have hWv : W v = 0 := turn_zero v
  have hW : W ≠ 0 := by
    intro he
    have hzero : W (turn v) = 0 := by simp [he]
    exact hvPos.ne' ((turn_self v).symm.trans hzero)
  have hW' : -W ≠ 0 := neg_ne_zero.mpr hW
  have hLP : 0 < L v := hLv ▸ hvPos
  have hstrict (z : Point) (hz : z ∈ V) (hne : z ≠ v) : L z < L v := unique_dot_max hlong z hz hne
  have hmax (z : Point) (hz : z ∈ V) : L z ≤ L v := by
    by_cases he : z = v
    · simp [he]
    · exact (hstrict z hz he).le
  have hmaxP (z : Point) (hz : z ∈ P) : L z ≤ L v := bounded_hull L hmax z hz
  have hvP : v ∈ P := subset_convexHull ℝ _ hv
  have hnvP : -v ∈ P := (hSym v).mp hvP
  obtain ⟨t, a, ha, ht, hWa, haMax, hAmax⟩ :=
    max_tie V L W hstrict (by simpa only [hWv] using positive_generator rfl hSym hInt W hW)
  obtain ⟨s, b, hb, hs, hWb, hbMax, hBmax⟩ :=
    max_tie V L (-W) hstrict
      (by simpa only [LinearMap.neg_apply, hWv, neg_zero] using positive_generator rfl hSym hInt (-W) hW')
  let A : Lin := L + t • W
  let B : Lin := L + s • (-W)
  let F := maxFace P A
  let G := maxFace P B
  let nF := maxFace P (-A)
  let nG := maxFace P (-B)
  have hvF : v ∈ F := ⟨hvP, bounded_hull A hAmax⟩
  have hvG : v ∈ G := ⟨hvP, bounded_hull B hBmax⟩
  have haF : a ∈ F := ⟨subset_convexHull ℝ _ ha, fun z hz => haMax ▸ bounded_hull A hAmax z hz⟩
  have hbG : b ∈ G := ⟨subset_convexHull ℝ _ hb, fun z hz => hbMax ▸ bounded_hull B hBmax z hz⟩
  have hAbs (C : Lin) (h : C v = L v) : -v ∉ maxFace P C := by
    intro hyp
    have he := hyp.2 v hvP
    rw [map_neg, h] at he
    linarith only [he, hLP]
  have hnF : -v ∉ F := hAbs A (by simp [A, hWv])
  have hnG : -v ∉ G := hAbs B (by simp [B, hWv])
  have nFmem (z : Point) : z ∈ nF ↔ -z ∈ F := by
    change z ∈ maxFace P (-A) ↔ -z ∈ F
    rw [face_neg hSym A]
    rfl
  have nGmem (z : Point) : z ∈ nG ↔ -z ∈ G := by
    change z ∈ maxFace P (-B) ↔ -z ∈ G
    rw [face_neg hSym B]
    rfl
  have hnvF : -v ∈ nF := (nFmem _).2 (by simpa)
  have hnvG : -v ∈ nG := (nGmem _).2 (by simpa)
  have hva : v ≠ a := fun he => hWa.ne (congrArg W he)
  have hvb : v ≠ b := fun he => hWb.ne (congrArg (fun z => -W z) he)
  have hFG : F ≠ G := by
    intro h
    have hm : a ∈ G := h ▸ haF
    have hval := hm.2 v hvP
    change B v ≤ B a at hval
    simp only [B, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.neg_apply,
      hWv, neg_zero, mul_zero, add_zero] at hval
    have haux : s * (-W a) < 0 := mul_neg_of_pos_of_neg hs (neg_neg_of_pos (hWv ▸ hWa))
    linarith only [hval, haux, hmax a ha]
  have hFnF : F ≠ nF := fun h => hnF ((nFmem v).mp (h ▸ hvF))
  have hFnG : F ≠ nG := fun h => hnG ((nGmem v).mp (h ▸ hvF))
  have hGnF : G ≠ nF := fun h => hnF ((nFmem v).mp (h ▸ hvG))
  have hGnG : G ≠ nG := fun h => hnG ((nGmem v).mp (h ▸ hvG))
  have hnFnG : nF ≠ nG := by
    intro he
    apply hFG
    ext z
    have h : -z ∈ nF ↔ -z ∈ nG := by rw [he]
    simpa only [nFmem, nGmem, neg_neg] using h
  have wholeF : P ≠ F := fun h => hnF (h ▸ hnvP)
  have wholeG : P ≠ G := fun h => hnG (h ▸ hnvP)
  have wholenF : P ≠ nF := fun h => hnF ((nFmem v).mp (h ▸ hvP))
  have wholenG : P ≠ nG := fun h => hnG ((nGmem v).mp (h ▸ hvP))
  have hVFace : {v} ∈ Specs.nonemptyExposedFaces P := by
    have he : maxFace P L = {v} := max_face_singleton L hv hstrict
    exact he ▸ exposed_of_max L ⟨v, hvP, hmaxP⟩
  have hNvFace : {-v} ∈ Specs.nonemptyExposedFaces P := by
    have he : maxFace P (-L) = {-v} := by
      rw [face_neg hSym, max_face_singleton L hv hstrict]
      ext z
      simp [neg_eq_iff_eq_neg]
    exact he ▸ exposed_of_max (-L) ⟨-v, he.symm ▸ (Set.mem_singleton _)⟩
  let Q := V.filter (fun z => A z = A v)
  obtain ⟨y, hyQ, hyBest⟩ := Q.exists_max_image W ⟨a, Finset.mem_filter.mpr ⟨ha, haMax⟩⟩
  have hy := (Finset.mem_filter.mp hyQ).1
  have hyAv := (Finset.mem_filter.mp hyQ).2
  have hyPos : 0 < W y := (hWv ▸ hWa).trans_le (hyBest a (Finset.mem_filter.mpr ⟨ha, haMax⟩))
  have hyL (z : Point) (hz : z ∈ V) : A z ≤ A y := hyAv ▸ hAmax z hz
  have hyTie (z : Point) (hz : z ∈ V) (he : A z = A y) (hne : z ≠ y) : W z < W y := by
    have hle := hyBest z (Finset.mem_filter.mpr ⟨hz, he.trans hyAv⟩)
    refine lt_of_le_of_ne hle ?_
    intro hw
    apply hne (point_eq_of_dot_and_turn hvPos ?_ hw)
    simp only [A, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hw] at he
    exact add_right_cancel he
  obtain ⟨H, hHy⟩ := strict_lex V A W hy hyL hyTie
  have heY : maxFace P H = {y} := max_face_singleton H hy hHy
  have heNY : maxFace P (-H) = {-y} := by
    rw [face_neg hSym, heY]
    ext z
    simp [neg_eq_iff_eq_neg]
  have hYFace : {y} ∈ Specs.nonemptyExposedFaces P :=
    heY ▸ exposed_of_max H ⟨y, heY.symm ▸ (Set.mem_singleton _)⟩
  have hNyFace : {-y} ∈ Specs.nonemptyExposedFaces P :=
    heNY ▸ exposed_of_max (-H) ⟨-y, heNY.symm ▸ (Set.mem_singleton _)⟩
  have hvnv : v ≠ -v := by
    intro he
    have h := congrArg L he
    rw [map_neg] at h
    linarith only [h, hLP]
  have hvy : v ≠ y := by
    intro he
    have h := congrArg W he
    linarith only [h, hWv, hyPos]
  have hvny : v ≠ -y := by
    intro he
    have h := congrArg W he
    rw [map_neg] at h
    linarith only [h, hWv, hyPos]
  have hnvy : -v ≠ y := by
    intro he
    have h := congrArg W he
    rw [map_neg] at h
    linarith only [h, hWv, hyPos]
  have hnvny : -v ≠ -y := fun he => hvy (neg_injective he)
  have hyny : y ≠ -y := by
    intro he
    have h := congrArg W he
    rw [map_neg] at h
    linarith only [h, hyPos]
  let vertices : Finset (Set Point) := {{v}, {-v}, {y}, {-y}}
  let sides : Finset (Set Point) := {F, G, nF, nG}
  have hCountV : vertices.card = 4 := by
    simp [vertices, Finset.card_insert_of_notMem, hvnv, hvy, hvny, hnvy, hnvny, hyny]
  have hCountS : sides.card = 4 := by
    simp [sides, Finset.card_insert_of_notMem, hFG, hFnF, hFnG, hGnF, hGnG, hnFnG]
  have hD : Disjoint vertices sides := by
    apply Finset.disjoint_left.mpr
    intro C hVert hSide
    change C ∈ ({{v}, {-v}, {y}, {-y}} : Finset (Set Point)) at hVert
    change C ∈ ({F, G, nF, nG} : Finset (Set Point)) at hSide
    simp only [Finset.mem_insert, Finset.mem_singleton] at hVert hSide
    obtain ⟨z, rfl⟩ : ∃ z : Point, C = {z} := by
      rcases hVert with h | h | h | h
      · exact ⟨v, h⟩
      · exact ⟨-v, h⟩
      · exact ⟨y, h⟩
      · exact ⟨-y, h⟩
    rcases hSide with h | h | h | h
    · exact not_singleton_of_two hvF haF hva z h
    · exact not_singleton_of_two hvG hbG hvb z h
    · exact not_singleton_of_two hnvF ((nFmem (-a)).2 (by simpa)) (fun h => hva (neg_injective h)) z h
    · exact not_singleton_of_two hnvG ((nGmem (-b)).2 (by simpa)) (fun h => hvb (neg_injective h)) z h
  have hPout : P ∉ vertices ∪ sides := by
    have hp (z : Point) : P ≠ {z} := (not_singleton_of_two hvP hnvP hvnv z).symm
    simp [vertices, sides, hp, wholeF, wholeG, wholenF, wholenG]
  let allFaces := insert P (vertices ∪ sides)
  have hCount : allFaces.card = 9 := by
    rw [show allFaces = insert P (vertices ∪ sides) from rfl, Finset.card_insert_of_notMem hPout,
      Finset.card_union_of_disjoint hD, hCountV, hCountS]
  have hsub : (allFaces : Set (Set Point)) ⊆ Specs.nonemptyExposedFaces P := by
    intro C hC
    change C ∈ insert P (vertices ∪ sides) at hC
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, vertices, sides] at hC
    rcases hC with rfl | (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
    · exact ⟨hPN, 0, by ext x; simp⟩
    · exact hVFace
    · exact hNvFace
    · exact hYFace
    · exact hNyFace
    · exact exposed_of_max A ⟨v, hvF⟩
    · exact exposed_of_max B ⟨v, hvG⟩
    · exact exposed_of_max (-A) ⟨-v, hnvF⟩
    · exact exposed_of_max (-B) ⟨-v, hnvG⟩
  simpa only [Set.ncard_coe_finset, hCount] using
    Set.ncard_le_ncard hsub (finite_exposed_faces V)

end KalaiSymmetricFacesDag.DimTwoPolygonNineFacesEliminator
