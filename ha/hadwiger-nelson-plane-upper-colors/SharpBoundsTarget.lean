/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.HadwigerNelsonPlaneUpperColorsBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : HadwigerNelsonPlaneUpperColorsBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/hadwiger-nelson-plane-upper-colors/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Euclidean Unit-Distance Plane Verified Upper Chromatic Bound (∃ Proper C-Coloring of ℝ²) (`hadwiger-nelson-plane-upper-colors`):
    Smallest number of colors C verified to properly color the Euclidean unit-distance plane R^2. -/
def HadwigerNelsonPlaneUpperColorsBound (C : ℝ) : Prop :=
  5 ≤ C ∧
  ∃ (k : ℕ) (c : (Fin 2 → ℝ) → Fin k),
    1 ≤ k ∧ (k : ℝ) ≤ C ∧
    ∀ x y : Fin 2 → ℝ,
      (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 1 → c x ≠ c y

private def latticeForm (a b : ℝ) : ℝ := a^2 + a*b + b^2

private theorem form_sub_le (a b c d : ℝ) :
    latticeForm (a-c) (b-d) ≤ 2*latticeForm a b + 2*latticeForm c d := by
  unfold latticeForm
  nlinarith only [sq_nonneg (a+c), sq_nonneg (b+d), sq_nonneg (a+b+c+d)]

private theorem form_sub_weighted (a b c d : ℝ) :
    latticeForm (a-c) (b-d) ≤ (9/5)*latticeForm a b + (9/4)*latticeForm c d := by
  unfold latticeForm
  nlinarith only [sq_nonneg (4*a+5*c), sq_nonneg (4*b+5*d),
    sq_nonneg (4*a+5*c+4*b+5*d)]

private theorem triangleCell (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrs : r+s ≤ 1) :
    latticeForm r s ≤ 1/3 ∨ latticeForm (r-1) s ≤ 1/3 ∨
      latticeForm r (s-1) ≤ 1/3 := by
  by_contra! h
  rcases h with ⟨h₀,h₁,h₂⟩
  let m := min (latticeForm r s) (min (latticeForm (r-1) s) (latticeForm r (s-1)))
  have hm : 1/3 < m := lt_min h₀ (lt_min h₁ h₂)
  have hA := mul_le_mul_of_nonneg_left (min_le_left (latticeForm r s)
    (min (latticeForm (r-1) s) (latticeForm r (s-1)))) (show 0 ≤ 1-r-s by linarith)
  have hB := mul_le_mul_of_nonneg_left (min_le_right (latticeForm r s) _
    |>.trans (min_le_left (latticeForm (r-1) s) (latticeForm r (s-1)))) hr
  have hC := mul_le_mul_of_nonneg_left (min_le_right (latticeForm r s) _
    |>.trans (min_le_right (latticeForm (r-1) s) (latticeForm r (s-1)))) hs
  have hw : (1-r-s)*latticeForm r s + r*latticeForm (r-1) s +
      s*latticeForm r (s-1) = r+s-latticeForm r s := by unfold latticeForm; ring
  have havg : r+s-latticeForm r s ≤ 1/3 := by
    unfold latticeForm
    nlinarith only [sq_nonneg (r-1/3), sq_nonneg (s-1/3), sq_nonneg (r+s-2/3)]
  change (1-r-s)*m ≤ _ at hA
  change r*m ≤ _ at hB
  change s*m ≤ _ at hC
  linarith only [hA,hB,hC,hw,havg,hm]

private theorem latticeCell_exists (x y : ℝ) :
    ∃ m n : ℤ, latticeForm (x-m) (y-n) ≤ 1/3 := by
  let m := ⌊x⌋
  let n := ⌊y⌋
  let r := x - m
  let s := y - n
  have hr : 0 ≤ r := sub_nonneg.mpr (Int.floor_le x)
  have hs : 0 ≤ s := sub_nonneg.mpr (Int.floor_le y)
  have hr' : r ≤ 1 := (Int.fract_lt_one x).le
  have hs' : s ≤ 1 := (Int.fract_lt_one y).le
  by_cases h : r+s ≤ 1
  · rcases triangleCell r s hr hs h with h₀ | h₁ | h₂
    · exact ⟨m,n,h₀⟩
    · refine ⟨m+1,n,?_⟩
      push_cast
      convert h₁ using 2
      dsimp [r,s]
      ring
    · refine ⟨m,n+1,?_⟩
      push_cast
      convert h₂ using 2
      dsimp [r,s]
      ring
  · rcases triangleCell (1-r) (1-s) (by linarith) (by linarith) (by linarith) with
      h₀ | h₁ | h₂
    · refine ⟨m+1,n+1,?_⟩
      push_cast
      unfold latticeForm at h₀ ⊢
      convert h₀ using 1
      dsimp [r,s]
      ring
    · refine ⟨m,n+1,?_⟩
      push_cast
      unfold latticeForm at h₁ ⊢
      convert h₁ using 1
      dsimp [r,s]
      ring
    · refine ⟨m+1,n,?_⟩
      push_cast
      unfold latticeForm at h₂ ⊢
      convert h₂ using 1
      dsimp [r,s]
      ring

private theorem shortVector (m n : ℤ) (hmod : (m+3*n)%7=0)
    (hshort : latticeForm (m:ℝ) (n:ℝ) < 7) : m=0 ∧ n=0 := by
  have hm : (m:ℝ)^2 < 28/3 := by
    unfold latticeForm at hshort
    nlinarith only [hshort, sq_nonneg ((m:ℝ)+2*n)]
  have hn : (n:ℝ)^2 < 28/3 := by
    unfold latticeForm at hshort
    nlinarith only [hshort, sq_nonneg (2*(m:ℝ)+n)]
  have bound (a : ℤ) (ha : (a:ℝ)^2 < 28/3) : -3 ≤ a ∧ a ≤ 3 := by
    constructor
    · by_contra! hl
      have hl' : (a:ℝ) ≤ -4 := by exact_mod_cast (show a ≤ -4 by omega)
      nlinarith only [ha, mul_nonneg (show 0 ≤ -(a:ℝ)-4 by linarith)
        (show 0 ≤ -(a:ℝ)+4 by linarith)]
    · by_contra! hh
      have hh' : (4:ℝ) ≤ a := by exact_mod_cast (show 4 ≤ a by omega)
      nlinarith only [ha, mul_nonneg (show 0 ≤ (a:ℝ)-4 by linarith)
        (show 0 ≤ (a:ℝ)+4 by linarith)]
  obtain ⟨ml,mh⟩ := bound m hm
  obtain ⟨nl,nh⟩ := bound n hn
  interval_cases m <;> interval_cases n <;>
    norm_num at hmod <;> norm_num [latticeForm] at hshort <;> norm_num

private noncomputable def xCoord (p : Fin 2 → ℝ) : ℝ :=
  (1000/671)*(p 0 - p 1 / Real.sqrt 3)

private noncomputable def yCoord (p : Fin 2 → ℝ) : ℝ :=
  (2000/671)*(p 1 / Real.sqrt 3)

private theorem distance_form (u v : Fin 2 → ℝ) :
    (u 0-v 0)^2+(u 1-v 1)^2 =
      (450241/1000000)*latticeForm (xCoord u-xCoord v) (yCoord u-yCoord v) := by
  symm
  calc
    _ = (u 0-v 0)^2+3*((u 1-v 1)/Real.sqrt 3)^2 := by
      unfold latticeForm xCoord yCoord
      ring
    _ = _ := by rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]; ring

private noncomputable def tile (p : Fin 2 → ℝ) : ℤ × ℤ :=
  let h := latticeCell_exists (xCoord p) (yCoord p)
  (h.choose,h.choose_spec.choose)

private theorem tile_bound (p : Fin 2 → ℝ) :
    latticeForm (xCoord p-(tile p).1) (yCoord p-(tile p).2) ≤ 1/3 :=
  (latticeCell_exists (xCoord p) (yCoord p)).choose_spec.choose_spec

private noncomputable def tileColor (p : Fin 2 → ℝ) : Fin 7 :=
  ⟨(((tile p).1+3*(tile p).2)%7).toNat, by omega⟩

private theorem sameColor_distance (u v : Fin 2 → ℝ) (hc : tileColor u=tileColor v)
    (huv : (u 0-v 0)^2+(u 1-v 1)^2 ≤ 1) :
    (u 0-v 0)^2+(u 1-v 1)^2 ≤ 450241/750000 := by
  let d₁ := xCoord u-xCoord v
  let d₂ := yCoord u-yCoord v
  let r₁ := xCoord u-(tile u).1
  let s₁ := xCoord v-(tile v).1
  let r₂ := yCoord u-(tile u).2
  let s₂ := yCoord v-(tile v).2
  rw [distance_form] at huv ⊢
  change (450241/1000000)*latticeForm d₁ d₂ ≤ 1 at huv
  have hRem : latticeForm (r₁-s₁) (r₂-s₂) ≤ 4/3 :=
    (form_sub_le r₁ r₂ s₁ s₂).trans (by linarith only [tile_bound u, tile_bound v])
  have hcolor := congrArg Fin.val hc
  change (((tile u).1+3*(tile u).2)%7).toNat =
    (((tile v).1+3*(tile v).2)%7).toNat at hcolor
  have hmod : (((tile u).1-(tile v).1)+3*((tile u).2-(tile v).2))%7=0 := by omega
  have hdiff : latticeForm (((tile u).1-(tile v).1:ℤ):ℝ)
      (((tile u).2-(tile v).2:ℤ):ℝ) < 7 := by
    calc
      _ = latticeForm (d₁-(r₁-s₁)) (d₂-(r₂-s₂)) := by
        push_cast
        congr 1 <;> dsimp [d₁,d₂,r₁,r₂,s₁,s₂] <;> ring
      _ ≤ (9/5)*latticeForm d₁ d₂+(9/4)*latticeForm (r₁-s₁) (r₂-s₂) :=
        form_sub_weighted _ _ _ _
      _ < 7 := by linarith only [huv,hRem]
  obtain ⟨h₁,h₂⟩ := shortVector _ _ hmod hdiff
  have h₁' : (tile u).1=(tile v).1 := by omega
  have h₂' : (tile u).2=(tile v).2 := by omega
  have e₁ : r₁-s₁ = d₁ := by dsimp [r₁,s₁,d₁]; rw [h₁']; ring
  have e₂ : r₂-s₂ = d₂ := by dsimp [r₂,s₂,d₂]; rw [h₂']; ring
  rw [e₁,e₂] at hRem
  change (450241/1000000)*latticeForm d₁ d₂ ≤ 450241/750000
  linarith only [hRem]

theorem target_bound : HadwigerNelsonPlaneUpperColorsBound 7 := by
  refine ⟨by norm_num,7,tileColor,by norm_num,by norm_num,?_⟩
  intro u v huv hc
  have h := sameColor_distance u v hc huv.le
  rw [huv] at h
  norm_num at h

#print axioms target_bound

end SharpBounds
