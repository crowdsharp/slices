import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Universal Dimension-Free Jung Bound:
    for EVERY dimension `d` and finite set of diameter `≤ 1`, there exists a ball of radius `≤ C` (sharp `1/√2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (d n : ℕ) (P : Fin n → Fin d → ℝ),
    1 ≤ n →
    (∀ i j : Fin n, (∑ k : Fin d, (P i k - P j k) ^ 2) ≤ 1) →
    ∃ c : Fin d → ℝ, ∀ i : Fin n, (∑ k : Fin d, (P i k - c k) ^ 2) ≤ C ^ 2

end SharpBounds

namespace SharpBounds

private noncomputable def squaredDistance {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, (x k-y k)^2

private noncomputable def center {ι : Type*} [Fintype ι] {d : ℕ}
    (P : ι → Fin d → ℝ) (w : ι → ℝ) (k : Fin d) : ℝ :=
  ∑ i : ι, w i * P i k

private noncomputable def variance {ι : Type*} [Fintype ι] {d : ℕ}
    (P : ι → Fin d → ℝ) (w : ι → ℝ) : ℝ :=
  ∑ k : Fin d, ((∑ i : ι, w i * (P i k)^2) - (center P w k)^2)

private theorem variance_shift {ι : Type*} [Fintype ι] {d : ℕ}
    (P : ι → Fin d → ℝ) (w : ι → ℝ) (hw : ∑ i : ι, w i = 1) (b : Fin d → ℝ) :
    (∑ i : ι, w i * squaredDistance (P i) b) =
      variance P w + squaredDistance (center P w) b := by
  have hk (k : Fin d) :
      (∑ i : ι, w i * (P i k-b k)^2) =
        (∑ i : ι, w i * (P i k)^2) - 2 * b k * center P w k + (b k)^2 := by
    calc
      _ = ∑ i : ι, (w i * (P i k)^2 - (2*b k)*(w i*P i k) + (b k)^2*w i) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,
        ← Finset.mul_sum,hw,mul_one,center]
  calc
    _ = ∑ k : Fin d, ((∑ i : ι, w i*(P i k)^2) - 2*b k*center P w k + (b k)^2) := by
      simp only [squaredDistance,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => hk k
    _ = _ := by
      rw [variance,squaredDistance,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk'
      ring

private theorem variance_center {ι : Type*} [Fintype ι] {d : ℕ}
    (P : ι → Fin d → ℝ) (w : ι → ℝ) (hw : ∑ i : ι, w i = 1) :
    (∑ i : ι, w i * squaredDistance (P i) (center P w)) = variance P w := by
  simpa [squaredDistance] using variance_shift P w hw (center P w)

private noncomputable def mix {ι : Type*} [DecidableEq ι] (w : ι → ℝ)
    (j : ι) (t : ℝ) (i : ι) : ℝ := (1-t)*w i + if i=j then t else 0

private theorem mix_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (w g : ι → ℝ)
    (j : ι) (t : ℝ) :
    (∑ i : ι, mix w j t i * g i) = (1-t)*(∑ i : ι, w i*g i)+t*g j := by
  calc
    _ = ∑ i : ι, ((1-t)*(w i*g i) + if i=j then t*g j else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases he : i = j
      · subst i
        simp [mix,add_mul,mul_assoc]
      · simp [mix,he,mul_assoc]
    _ = _ := by simp [Finset.sum_add_distrib,← Finset.mul_sum]

private theorem mix_weight {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℝ}
    (hw : w ∈ stdSimplex ℝ ι) (j : ι) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    mix w j t ∈ stdSimplex ℝ ι := by
  refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hw.1 i))
    (by split <;> positivity),?_⟩
  have h := mix_sum w (fun _ => 1) j t
  simp only [mul_one,hw.2] at h
  linarith only [h]

private theorem mix_variance {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (P : ι → Fin d → ℝ) {w : ι → ℝ} (hw : w ∈ stdSimplex ℝ ι)
    (j : ι) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    variance P (mix w j t) =
      (1-t)*variance P w + t*(1-t)*squaredDistance (P j) (center P w) := by
  let b := center P (mix w j t)
  have hb (k : Fin d) : b k = (1-t)*center P w k+t*P j k := mix_sum w (fun i => P i k) j t
  have h₀ : squaredDistance (center P w) b = t^2*squaredDistance (P j) (center P w) := by
    simp only [squaredDistance,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by rw [hb]; ring)
  have h₁ : squaredDistance (P j) b =
      (1-t)^2*squaredDistance (P j) (center P w) := by
    simp only [squaredDistance,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by rw [hb]; ring)
  rw [← variance_center P (mix w j t) (mix_weight hw j ht ht').2]
  change (∑ i : ι, mix w j t i * squaredDistance (P i) b) = _
  rw [mix_sum, variance_shift P w hw.2 b, h₀,h₁]
  ring

private theorem maximal_cover {d n : ℕ} (P : Fin n → Fin d → ℝ) (hn : 1 ≤ n) :
    ∃ w ∈ stdSimplex ℝ (Fin n), ∀ i, squaredDistance (P i) (center P w) ≤ variance P w := by
  classical
  have hne : (stdSimplex ℝ (Fin n)).Nonempty :=
    ⟨_,single_mem_stdSimplex ℝ (⟨0,hn⟩ : Fin n)⟩
  have hcont : Continuous (variance P) := by
    unfold variance center
    fun_prop
  obtain ⟨w,hw,hmax⟩ := (isCompact_stdSimplex ℝ (Fin n)).exists_isMaxOn hne hcont.continuousOn
  refine ⟨w,hw,fun i => ?_⟩
  have hV : 0 ≤ variance P w := by
    rw [← variance_center P w hw.2]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hw.1 j) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  by_contra! hh
  let D := squaredDistance (P i) (center P w)
  have hD : 0 < D := hV.trans_lt hh
  let t := (D-variance P w)/(2*D)
  have ht : 0 < t := div_pos (sub_pos.mpr hh) (mul_pos (by norm_num) hD)
  have ht' : t ≤ 1 := (div_le_iff₀ (mul_pos (by norm_num) hD)).mpr (by linarith only [hD,hV])
  have htmul : t*(2*D) = D-variance P w := div_mul_cancel₀ _ (by positivity)
  have hle : variance P (mix w i t) ≤ variance P w := hmax (mix_weight hw i ht.le ht')
  rw [mix_variance P hw i ht.le ht'] at hle
  change (1-t)*variance P w + t*(1-t)*D ≤ variance P w at hle
  have hp := mul_pos ht (sub_pos.mpr hh)
  have he := congrArg (fun y : ℝ => t*y) htmul
  nlinarith only [hp,he,hle]

private theorem variance_pair_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (P : ι → Fin d → ℝ) {w : ι → ℝ} (hw : w ∈ stdSimplex ℝ ι)
    (hdiam : ∀ i j, squaredDistance (P i) (P j) ≤ 1) :
    2*variance P w ≤ 1 - ∑ i : ι, (w i)^2 := by
  let c := center P w
  have hrow (j : ι) :
      (∑ i : ι, w i*squaredDistance (P i) (P j)) = variance P w + squaredDistance (P j) c := by
    rw [variance_shift P w hw.2]
    congr 1
    unfold squaredDistance
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hrow_le (j : ι) :
      (∑ i : ι, w i*squaredDistance (P i) (P j)) ≤ 1-w j := by
    calc
      _ ≤ ∑ i : ι, (w i - if i = j then w j else 0) := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases he : i=j
        · subst i
          simp [squaredDistance]
        · simpa [he] using mul_le_mul_of_nonneg_left (hdiam i j) (hw.1 i)
      _ = _ := by simp [Finset.sum_sub_distrib,hw.2]
  have hmul : (∑ j : ι, w j*(variance P w + squaredDistance (P j) c)) ≤
      ∑ j : ι, w j*(1-w j) := by
    apply Finset.sum_le_sum
    intro j hj
    rw [← hrow j]
    exact mul_le_mul_of_nonneg_left (hrow_le j) (hw.1 j)
  have hl : (∑ j : ι, w j*(variance P w + squaredDistance (P j) c)) =
      2*variance P w := by
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hw.2,one_mul,c,variance_center P w hw.2]
    ring
  have hr : (∑ j : ι, w j*(1-w j)) = 1 - ∑ j : ι, (w j)^2 := by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hw.2,pow_two]
  rwa [hl,hr] at hmul

set_option maxHeartbeats 1200000 in
theorem target_bound : target_pred (707106781187/1000000000000) := by
  refine ⟨by norm_num,?_⟩
  intro d n P hn hdiam
  obtain ⟨w,hw,hcover⟩ := maximal_cover P hn
  refine ⟨center P w,fun i => (hcover i).trans ?_⟩
  classical
  have h := variance_pair_bound P hw hdiam
  have hnonneg : 0 ≤ ∑ j : Fin n, (w j)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith only [h, hnonneg]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
