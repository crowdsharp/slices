/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-frank-wolfe-projection-free`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-frank-wolfe-projection-free/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Grand Problem Specification — Frank–Wolfe O(2 C_f / (k + 2)) Projection-Free Convex Convergence (`summit-frank-wolfe-projection-free`):
    Decomposed into curvature-step descent + harmonic step-size induction: conditional gradient converges at 2 C_f / (k + 2) without projections.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-frank-wolfe-projection-free/`. -/
def target_conjecture : Prop :=
  ∀ (d m : ℕ) (C_f : ℝ) (atoms : Fin m → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ))
    (x s : ℕ → (Fin d → ℝ)),
    1 ≤ m → 0 ≤ C_f →
    (∀ u v : Fin d → ℝ, f u + (∑ i : Fin d, g u i * (v i - u i)) ≤ f v) →
    (∀ (t : ℕ),
      let γ : ℝ := (2 : ℝ) / ((t : ℝ) + 2)
      (∃ j : Fin m, s t = atoms j) ∧
      (∀ j : Fin m, (∑ i : Fin d, g (x t) i * (s t i - x t i)) ≤ (∑ i : Fin d, g (x t) i * (atoms j i - x t i))) ∧
      (∀ i : Fin d, x (t + 1) i = (1 - γ) * x t i + γ * s t i) ∧
      f (x (t + 1)) ≤ f (x t) + γ * (∑ i : Fin d, g (x t) i * (s t i - x t i)) + (γ ^ 2 / 2) * C_f) →
    ∀ (w : Fin m → ℝ) (k : ℕ),
      (∀ j : Fin m, 0 ≤ w j) → (∑ j : Fin m, w j = 1) → 1 ≤ k →
      f (x k) - f (fun i => ∑ j : Fin m, w j * atoms j i) ≤ (2 * C_f) / ((k : ℝ) + 2)

theorem target_theorem : target_conjecture := by
  intro d m C atoms f g x s hm hC hconv hstep w k hw hws hk
  let z := fun i => ∑ j, w j*atoms j i
  let Δ := fun t => f (x t)-f z
  let slope := fun t (u : Fin d → ℝ) => ∑ i, g (x t) i*(u i-x t i)
  have havg (t : ℕ) : (∑ j, w j*slope t (atoms j)) = slope t z := by
    simp only [slope, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have he (j : Fin m) : w j*(g (x t) i*(atoms j i-x t i)) =
        g (x t) i*(w j*atoms j i-w j*x t i) := by ring
    simp only [he, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,hws,one_mul,z]
  have hres (t : ℕ) : Δ (t+1) ≤ (1-2/((t:ℝ)+2))*Δ t + ((2/((t:ℝ)+2))^2/2)*C := by
    let γ := (2:ℝ)/((t:ℝ)+2)
    have hγ : 0 ≤ γ := by dsimp [γ]; positivity
    obtain ⟨_,hmin,_,hnext⟩ := hstep t
    have hmin' (j : Fin m) : slope t (s t) ≤ slope t (atoms j) := hmin j
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
      (fun j _ => mul_le_mul_of_nonneg_left (hmin' j) (hw j))
    rw [← Finset.sum_mul,hws,one_mul,havg] at hsum
    have hcv : f (x t)+slope t z ≤ f z := hconv _ _
    have hgap : slope t (s t) ≤ -Δ t := by dsimp [Δ]; linarith
    have hmul := mul_le_mul_of_nonneg_left hgap hγ
    change f (x (t+1)) ≤ f (x t)+γ*slope t (s t)+(γ^2/2)*C at hnext
    change Δ (t+1) ≤ (1-γ)*Δ t+(γ^2/2)*C
    dsimp [Δ] at hmul ⊢
    linarith only [hmul,hnext]
  have hz (t : ℕ) : Δ (t+1) ≤ (2*C)/((t:ℝ)+3) := by
    induction t with
    | zero =>
      have h := hres 0
      norm_num at h ⊢
      linarith only [h,hC]
    | succ t ih =>
      let T := ((t+1:ℕ):ℝ)
      have hT : 0 ≤ T := by dsimp [T]; positivity
      have hT2 : 0 < T+2 := by linarith
      have hT3 : 0 < T+3 := by linarith
      have hγ : 0 ≤ 1-2/(T+2) := by
        apply sub_nonneg.mpr
        apply (div_le_iff₀ hT2).2
        linarith
      have hi : Δ (t+1) ≤ (2*C)/(T+2) := by
        dsimp [T]
        push_cast
        convert ih using 1 <;> ring
      calc
        _ ≤ (1-2/(T+2))*Δ (t+1)+( (2/(T+2))^2/2)*C := hres (t+1)
        _ ≤ (1-2/(T+2))*((2*C)/(T+2))+((2/(T+2))^2/2)*C :=
          add_le_add (mul_le_mul_of_nonneg_left hi hγ) le_rfl
        _ ≤ _ := by
          change _ ≤ (2*C)/(T+3)
          apply (le_div_iff₀ hT3).2
          have he : ((1-2/(T+2))*((2*C)/(T+2))+((2/(T+2))^2/2)*C)*(T+3) =
              2*C - 2*C/(T+2)^2 := by
            field_simp
            ring
          rw [he]
          exact sub_le_self _ (by positivity)
  cases k with
  | zero => omega
  | succ k =>
    change Δ (k+1) ≤ (2*C)/(((k+1:ℕ):ℝ)+2)
    convert hz k using 1 <;> push_cast <;> ring

#print axioms target_theorem

end SharpBounds
