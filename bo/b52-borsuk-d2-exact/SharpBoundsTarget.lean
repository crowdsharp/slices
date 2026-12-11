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
import Mathlib.Algebra.BigOperators.Fin

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Borsuk's Partition Theorem in `ℝ^2`:
    there exists `k ≤ C` such that every finite set of diameter `≤ 1` splits into `k` subsets of diameter `< 1`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ C ∧
    ∀ (n : ℕ) (P : Fin n → Fin 2 → ℝ),
      (∀ i j : Fin n, (∑ r : Fin 2, (P i r - P j r) ^ 2) ≤ 1) →
      ∃ col : Fin n → Fin k,
        ∀ i j : Fin n, col i = col j → (∑ r : Fin 2, (P i r - P j r) ^ 2) < 1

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

private theorem tight_support {d n : ℕ} (P : Fin n → Fin d → ℝ)
    {w : Fin n → ℝ} (hw : w ∈ stdSimplex ℝ (Fin n))
    (hcover : ∀ i, squaredDistance (P i) (center P w) ≤ variance P w)
    (hdiam : ∀ i j, squaredDistance (P i) (P j) ≤ 1) :
    variance P w ≤ (d:ℝ)/(2*((d:ℝ)+1)) := by
  classical
  let c := center P w
  let V := variance P w
  let U := Finset.univ.filter (fun i : Fin n => 0 < w i)
  have htight (i : Fin n) (hi : 0 < w i) : squaredDistance (P i) c = V := by
    have hZ : (∑ j : Fin n, w j*(V-squaredDistance (P j) c)) = 0 := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw.2,one_mul,c,V,
        variance_center P w hw.2,sub_self]
    have hn (j : Fin n) (_ : j ∈ Finset.univ) :
        0 ≤ w j*(V-squaredDistance (P j) c) :=
      mul_nonneg (hw.1 j) (sub_nonneg.mpr (hcover j))
    exact (sub_eq_zero.mp (((Finset.sum_eq_zero_iff_of_nonneg hn).mp hZ i (Finset.mem_univ i)
      |> mul_eq_zero.mp).resolve_left hi.ne')).symm
  have hzero (i : Fin n) (hi : i ∉ U) : w i = 0 := by
    have h : ¬0 < w i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    linarith only [hw.1 i,not_lt.mp h]
  have hsum : (∑ i ∈ U, w i) = 1 :=
    (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hzero i hi).trans hw.2
  let s : Set (Fin d → ℝ) := {x | ∃ i, P i = x ∧ squaredDistance x c = V}
  have hc : c ∈ convexHull ℝ s := by
    have he : (∑ i ∈ U, w i • P i) = c := by
      rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero i hi,zero_smul])]
      funext k
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,c,center]
    rw [← he]
    refine (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hsum (fun i hi => ?_)
    exact subset_convexHull ℝ s ⟨i,rfl,htight i (Finset.mem_filter.mp hi).2⟩
  obtain ⟨ι,hι,Z,a,hZ,hInd,ha,ha₁,hcomb⟩ := eq_pos_convex_span_of_mem_convexHull hc
  letI : Fintype ι := hι
  have hZmem (i : ι) : ∃ j : Fin n, P j = Z i ∧ squaredDistance (Z i) c = V :=
    hZ (Set.mem_range_self i)
  have hZa : center Z a = c := by
    funext k
    simpa only [center,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hcomb k
  have hV : variance Z a = V := by
    rw [← variance_center Z a ha₁, hZa]
    simp only [(hZmem _).choose_spec.2,← Finset.sum_mul,ha₁,one_mul]
  have hDZ (i j : ι) : squaredDistance (Z i) (Z j) ≤ 1 := by
    obtain ⟨i',hi,_⟩ := hZmem i
    obtain ⟨j',hj,_⟩ := hZmem j
    rw [← hi,← hj]
    exact hdiam i' j'
  have hpair := variance_pair_bound Z (show a ∈ stdSimplex ℝ ι from ⟨fun j => (ha j).le,ha₁⟩) hDZ
  rw [hV] at hpair
  have hs := Submodule.finrank_le (vectorSpan ℝ (Set.range Z))
  rw [Module.finrank_fin_fun] at hs
  have hcard : Fintype.card ι ≤ d+1 := hInd.card_le_finrank_succ.trans (by omega)
  have hcard' : (Fintype.card ι:ℝ) ≤ (d:ℝ)+1 := by exact_mod_cast hcard
  have hcs : (1:ℝ) ≤ (Fintype.card ι:ℝ)*(∑ j : ι, (a j)^2) := by
    simpa [ha₁] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1:ℝ)) a
  have hrecip : 1/((d:ℝ)+1) ≤ ∑ j : ι, (a j)^2 := by
    apply (div_le_iff₀ (by positivity : 0 < (d:ℝ)+1)).mpr
    rw [mul_comm]
    exact hcs.trans (mul_le_mul_of_nonneg_right hcard' (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have he : (d:ℝ)/(2*((d:ℝ)+1)) = (1-1/((d:ℝ)+1))/2 := by field_simp; ring
  rw [he]
  dsimp only [V] at hpair
  linarith only [hpair,hrecip]

private noncomputable def r3 : ℝ := Real.sqrt 3

private theorem r3_pos : 0 < r3 := Real.sqrt_pos_of_pos (by norm_num)

private theorem r3_sq : r3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private def sector (x y : ℝ) : Prop :=
  -(r3*x) ≤ y ∧ y ≤ r3*x ∧ (0 < y → y < r3*x)

private theorem sector_distance {x y X Y : ℝ} (hu : sector x y) (hv : sector X Y)
    (hU : x^2+y^2 ≤ 1/3) (hV : X^2+Y^2 ≤ 1/3) :
    (x-X)^2+(y-Y)^2 < 1 := by
  obtain ⟨hul,hur,hus⟩ := hu
  obtain ⟨hvl,hvr,hvs⟩ := hv
  have hxu : 0 ≤ x := by
    by_contra! h
    linarith only [hul,hur,mul_neg_of_pos_of_neg r3_pos h]
  have hxv : 0 ≤ X := by
    by_contra! h
    linarith only [hvl,hvr,mul_neg_of_pos_of_neg r3_pos h]
  have hxx := mul_nonneg hxu hxv
  by_cases hYY : 0 ≤ y*Y
  · nlinarith only [hU,hV,hxx,hYY]
  have hYY' : y*Y < 0 := lt_of_not_ge hYY
  let a := |y|
  let b := |Y|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have haB : a ≤ r3*x := abs_le.mpr ⟨hul,hur⟩
  have hbB : b ≤ r3*X := abs_le.mpr ⟨hvl,hvr⟩
  have hYeq : y*Y = -(a*b) := by rw [show a*b = |y*Y| by exact (abs_mul _ _).symm,abs_of_neg hYY',neg_neg]
  let T := a*b-x*X
  have hDist : (x-X)^2+(y-Y)^2 = x^2+y^2 + (X^2+Y^2)+2*T := by
    dsimp [T]
    nlinarith only [hYeq]
  rw [hDist]
  by_cases hT : T ≤ 0
  · linarith only [hU,hV,hT]
  have hTpos : 0 < T := lt_of_not_ge hT
  have ha' : 0 < a := abs_pos.mpr (left_ne_zero_of_mul hYY'.ne)
  have hb' : 0 < b := abs_pos.mpr (right_ne_zero_of_mul hYY'.ne)
  have hp : 0 < x+r3*a := add_pos_of_nonneg_of_pos hxu (mul_pos r3_pos ha')
  have hP : 0 < X+r3*b := add_pos_of_nonneg_of_pos hxv (mul_pos r3_pos hb')
  have hsome : a < r3*x ∨ b < r3*X := by
    by_cases hy : 0 < y
    · exact Or.inl (by simpa [a,abs_of_pos hy] using hus hy)
    · have hy' : 0 < Y := by
        by_contra! hY
        exact (mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hy) hY).not_gt hYY'
      exact Or.inr (by simpa [b,abs_of_pos hy'] using hvs hy')
  have hz : 0 < (x+r3*a)*(r3*X-b) + (X+r3*b)*(r3*x-a) := by
    rcases hsome with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hp.le (sub_nonneg.mpr hbB))
        (mul_pos hP (sub_pos.mpr h))
    · exact add_pos_of_pos_of_nonneg (mul_pos hp (sub_pos.mpr h))
        (mul_nonneg hP.le (sub_nonneg.mpr haB))
  let L := x*b+a*X
  have hLT : r3*T < L := by
    dsimp [T,L]
    nlinarith only [hz, congrArg (fun z : ℝ => z*a*X) r3_sq, congrArg (fun z : ℝ => z*x*b) r3_sq]
  have hs := pow_lt_pow_left₀ hLT (mul_nonneg r3_pos.le hTpos.le) (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow,r3_sq] at hs
  have hS : L^2+T^2 = (x^2+y^2)*(X^2+Y^2) := by
    have hya : a^2 = y^2 := sq_abs _
    have hYb : b^2 = Y^2 := sq_abs _
    rw [← hya,← hYb]
    dsimp [L,T]
    ring
  have hprod : (x^2+y^2)*(X^2+Y^2) ≤ (1/3:ℝ)*(1/3) := by
    exact mul_le_mul hU hV (by positivity) (by norm_num)
  have hsmall : T < 1/6 := by
    by_contra! h
    have hlo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/6) h 2
    nlinarith only [hlo,hs,hS,hprod]
  linarith only [hU,hV,hsmall]

private noncomputable def paint (x y : ℝ) : Fin 3 :=
  if 0 < y then if y < r3*x then 0 else 1 else if -y ≤ r3*x then 0 else 2

private noncomputable def rotate (k : Fin 3) (x y : ℝ) : ℝ×ℝ :=
  if k = 0 then (x,y) else
    if k = 1 then ((-x+r3*y)/2,(-r3*x-y)/2) else ((-x-r3*y)/2,(r3*x-y)/2)

private theorem paint_sector (x y : ℝ) :
    sector (rotate (paint x y) x y).1 (rotate (paint x y) x y).2 := by
  unfold paint
  split_ifs with hy hxy hline
  · norm_num [rotate,sector]
    refine ⟨?_,hxy.le,fun _ => hxy⟩
    linarith only [hy,hxy]
  · norm_num [rotate,sector]
    have hs := congrArg (fun z : ℝ => z*y) r3_sq
    refine ⟨?_,?_,fun _ => ?_⟩ <;> nlinarith only [hy,not_lt.mp hxy,hs]
  · norm_num [rotate,sector]
    refine ⟨by linarith only [hline],by linarith only [not_lt.mp hy,hline],?_⟩
    exact fun h => (hy h).elim
  · norm_num [rotate,sector]
    have hs := congrArg (fun z : ℝ => z*y) r3_sq
    refine ⟨?_,?_,fun _ => ?_⟩ <;> nlinarith only [not_lt.mp hy,not_le.mp hline,hs]

private theorem rotation_distance (k : Fin 3) (x y X Y : ℝ) :
    ((rotate k x y).1-(rotate k X Y).1)^2 + ((rotate k x y).2-(rotate k X Y).2)^2 =
      (x-X)^2+(y-Y)^2 := by
  unfold rotate
  split_ifs <;> dsimp <;>
    nlinarith only [congrArg (fun z : ℝ => z*(x-X)^2) r3_sq,
      congrArg (fun z : ℝ => z*(y-Y)^2) r3_sq]

private theorem rotation_norm (k : Fin 3) (x y : ℝ) :
    (rotate k x y).1^2+(rotate k x y).2^2 = x^2+y^2 := by
  have hz : rotate k 0 0 = (0,0) := by unfold rotate; split_ifs <;> norm_num
  simpa only [hz,sub_zero] using rotation_distance k x y 0 0

theorem target_bound : target_pred (3) := by
  refine ⟨3,by decide,by norm_num,?_⟩
  intro n P hdiam
  cases n with
  | zero => exact ⟨fun i => i.elim0,fun i => i.elim0⟩
  | succ n =>
    obtain ⟨w,hw,hcover⟩ := maximal_cover P (by omega)
    have hvar := tight_support P hw hcover hdiam
    norm_num at hvar
    let x (i : Fin (n+1)) := P i 0-center P w 0
    let y (i : Fin (n+1)) := P i 1-center P w 1
    have hr (i) : x i^2+y i^2 ≤ 1/3 := by
      have hi := (hcover i).trans hvar
      simpa only [squaredDistance,Fin.sum_univ_two,x,y] using hi
    refine ⟨fun i => paint (x i) (y i),fun i j hij => ?_⟩
    change paint (x i) (y i) = paint (x j) (y j) at hij
    let k := paint (x i) (y i)
    have hu := paint_sector (x i) (y i)
    have hv := paint_sector (x j) (y j)
    rw [← hij] at hv
    have h := sector_distance hu hv
      ((rotation_norm k (x i) (y i)).trans_le (hr i))
      ((rotation_norm k (x j) (y j)).trans_le (hr j))
    rw [rotation_distance k] at h
    simp only [Fin.sum_univ_two]
    dsimp [x,y] at h
    nlinarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
