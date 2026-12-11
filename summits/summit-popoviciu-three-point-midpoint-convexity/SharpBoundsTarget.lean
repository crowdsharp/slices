/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-popoviciu-three-point-midpoint-convexity`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-popoviciu-three-point-midpoint-convexity/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp

/- @donor: convex-two-point-chord-bound | Sum of a convex function at two points between given endpoints -/
namespace SharpBounds

private theorem chord_bound (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f)
    {a b p : ℝ} (hab : a < b) (ha : a ≤ p) (hb : p ≤ b) :
    f p ≤ (b-p)/(b-a)*f a + (p-a)/(b-a)*f b := by
  have hba : 0 < b-a := sub_pos.mpr hab
  have h₁ : 0 ≤ (b-p)/(b-a) := div_nonneg (sub_nonneg.mpr hb) hba.le
  have h₂ : 0 ≤ (p-a)/(b-a) := div_nonneg (sub_nonneg.mpr ha) hba.le
  have hsum : (b-p)/(b-a)+(p-a)/(b-a)=1 := by
    field_simp [hba.ne']
    ring
  have hp : (b-p)/(b-a)*a+(p-a)/(b-a)*b = p := by
    field_simp [hba.ne']
    ring
  simpa only [smul_eq_mul, hp] using hf.2 (Set.mem_univ a) (Set.mem_univ b) h₁ h₂ hsum

private theorem pair_chord (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f)
    {a b p q : ℝ} (hab : a < b) (hp : a ≤ p ∧ p ≤ b) (hq : a ≤ q ∧ q ≤ b) :
    f p+f q ≤ (2*b-p-q)/(b-a)*f a+(p+q-2*a)/(b-a)*f b := by
  have h := add_le_add (chord_bound f hf hab hp.1 hp.2) (chord_bound f hf hab hq.1 hq.2)
  convert h using 1
  ring

private theorem midpoint_bound (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f) (a b : ℝ) :
    2*f ((a+b)/2) ≤ f a+f b := by
  have he := hf.2 (Set.mem_univ a) (Set.mem_univ b) (show 0 ≤ (1/2:ℝ) by norm_num)
    (show 0 ≤ (1/2:ℝ) by norm_num) (show (1/2:ℝ)+1/2=1 by norm_num)
  have hp : ((1/2:ℝ) • a+(1/2:ℝ) • b) = (a+b)/2 := by simp only [smul_eq_mul]; ring
  rw [hp, smul_eq_mul, smul_eq_mul] at he
  linarith only [he]

example (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f) : f 1+f 2 ≤ f 0+f 3 := by
  have h := pair_chord f hf (a := 0) (b := 3) (p := 1) (q := 2) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  norm_num at h
  exact h

end SharpBounds
/- @end_donor -/

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Specification — Popoviciu's Three-Point Convexity Theorem (f(x)+f(y)+f(z)+3 f((x+y+z)/3) ≥ 2[f((x+y)/2)+f((y+z)/2)+f((z+x)/2)]) (`summit-popoviciu-three-point-midpoint-convexity`):
    Tiberiu Popoviciu (1965) proved that a continuous function f : ℝ → ℝ is convex IF AND ONLY IF f(x) + f(y) + f(z) + 3 f((x+y+z)/3) ≥ 2[f((x+y)/2) + f((y+z)/2) + f((z+x)/2)] — strictly sharper than 3-point Jensen whenever x, y, z are not all equal!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-popoviciu-three-point-midpoint-convexity/`. -/
def target_conjecture : Prop :=
  ∀ (f : ℝ → ℝ), ConvexOn ℝ Set.univ f →
    ∀ x y z : ℝ,
      2 * (f ((x + y) / 2) + f ((y + z) / 2) + f ((z + x) / 2)) ≤
        f x + f y + f z + 3 * f ((x + y + z) / 3)

private theorem popoviciu_ordered (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f)
    (x y z : ℝ) (hxy : x ≤ y) (hyz : y ≤ z) :
    2*(f ((x+y)/2)+f ((y+z)/2)+f ((z+x)/2)) ≤
      f x+f y+f z+3*f ((x+y+z)/3) := by
  let g := (x+y+z)/3
  change _ ≤ f x+f y+f z+3*f g
  have hxg : x ≤ g := by dsimp [g]; linarith
  have hgz : g ≤ z := by dsimp [g]; linarith
  by_cases hy : y ≤ g
  · by_cases hgz' : g = z
    · have hxy' : x=y := by dsimp [g] at hgz'; linarith
      have hyz' : y=z := by dsimp [g] at hgz'; linarith
      have hg : g=x := by dsimp [g]; linarith
      rw [hxy'.symm, hyz'.symm.trans hxy'.symm, hg, show (x+x)/2=x by ring]
      linarith
    · have hlt := lt_of_le_of_ne hgz hgz'
      have he : 2*(f ((y+z)/2)+f ((z+x)/2)) ≤ 3*f g+f z := by
        have hh := pair_chord f hf hlt
          (p := (y+z)/2) (q := (z+x)/2)
          ⟨by dsimp [g] at hy ⊢; linarith, by linarith⟩
          ⟨by dsimp [g] at hy ⊢; linarith, by linarith⟩
        have h₁ : (2*z-(y+z)/2-(z+x)/2)/(z-g) = 3/2 := by
          field_simp [sub_ne_zero.mpr (fun h => hgz' h.symm)]
          dsimp [g]
          ring
        have h₂ : ((y+z)/2+(z+x)/2-2*g)/(z-g) = 1/2 := by
          field_simp [sub_ne_zero.mpr (fun h => hgz' h.symm)]
          dsimp [g]
          ring
        rw [h₁,h₂] at hh
        linarith only [hh]
      linarith only [he, midpoint_bound f hf x y]
  · have hy' : g ≤ y := le_of_not_ge hy
    have hlt : x < g := by
      by_contra! h
      have he : y=g := by dsimp [g] at h ⊢; linarith
      exact hy he.le
    have he : 2*(f ((x+y)/2)+f ((z+x)/2)) ≤ f x+3*f g := by
      have hh := pair_chord f hf hlt
        (p := (x+y)/2) (q := (z+x)/2)
        ⟨by linarith, by dsimp [g] at hy' ⊢; linarith⟩
        ⟨by linarith, by dsimp [g] at hy' ⊢; linarith⟩
      have hn : g-x ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have h₁ : (2*g-(x+y)/2-(z+x)/2)/(g-x) = 1/2 := by field_simp [hn]; dsimp [g]; ring
      have h₂ : ((x+y)/2+(z+x)/2-2*x)/(g-x) = 3/2 := by field_simp [hn]; dsimp [g]; ring
      rw [h₁,h₂] at hh
      linarith only [hh]
    linarith only [he, midpoint_bound f hf y z]

theorem target_theorem : target_conjecture := by
  intro f hf x y z
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact popoviciu_ordered f hf x y z hxy hyz
    · rcases le_total x z with hxz | hzx
      · simpa only [add_comm, add_left_comm, add_assoc] using popoviciu_ordered f hf x z y hxz hzy
      · simpa only [add_comm, add_left_comm, add_assoc] using popoviciu_ordered f hf z x y hzx hxy
  · rcases le_total x z with hxz | hzx
    · simpa only [add_comm, add_left_comm, add_assoc] using popoviciu_ordered f hf y x z hyx hxz
    · rcases le_total y z with hyz | hzy
      · simpa only [add_comm, add_left_comm, add_assoc] using popoviciu_ordered f hf y z x hyz hzx
      · simpa only [add_comm, add_left_comm, add_assoc] using popoviciu_ordered f hf z y x hzy hyx

end SharpBounds

#print axioms SharpBounds.target_theorem
