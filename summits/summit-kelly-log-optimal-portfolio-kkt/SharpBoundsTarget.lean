/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-kelly-log-optimal-portfolio-kkt`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-kelly-log-optimal-portfolio-kkt/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Kelly–Breiman Log-Optimal Portfolio Growth KKT Optimality & Numéraire Supermartingale Theorem (`summit-kelly-log-optimal-portfolio-kkt`):
    For finite asset return vectors R_s ∈ ℝ_{>0}^d across states s ∈ Fin S with probabilities p ∈ Δ_S, a portfolio w* ∈ Δ_d maximizes expected log-wealth growth E[ln⟨w, R⟩] iff the numéraire-adjusted gross return satisfies E[R_{s,j} / ⟨w*, R_s⟩] ≤ 1 for EVERY asset j ∈ Fin d — making W_t(w) / W_t(w*) a nonnegative supermartingale!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-kelly-log-optimal-portfolio-kkt/`. -/
def target_conjecture : Prop :=
  ∀ (S d : ℕ) (p : Fin S → ℝ) (R : Fin S → Fin d → ℝ) (w_star : Fin d → ℝ),
    1 ≤ S → 1 ≤ d →
    (∀ s : Fin S, 0 < p s) → (∑ s : Fin S, p s = 1) →
    (∀ s : Fin S, ∀ j : Fin d, 0 < R s j) →
    (∀ j : Fin d, 0 ≤ w_star j) → (∑ j : Fin d, w_star j = 1) →
    ((∀ w : Fin d → ℝ, (∀ j : Fin d, 0 ≤ w j) → (∑ j : Fin d, w j = 1) →
        (∑ s : Fin S, p s * Real.log (∑ j : Fin d, w j * R s j)) ≤
        (∑ s : Fin S, p s * Real.log (∑ j : Fin d, w_star j * R s j))) ↔
     (∀ j : Fin d,
        (∑ s : Fin S, p s * ((R s j) / (∑ k : Fin d, w_star k * R s k))) ≤ 1))

private theorem kelly_pos {d : ℕ} (w a : Fin d → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) (ha : ∀ j, 0 < a j) :
    0 < ∑ j, w j * a j := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < w j := by
    by_contra! hn
    have h := Finset.sum_nonpos (s := (Finset.univ : Finset (Fin d))) (fun j _ => hn j)
    linarith
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j) (ha j).le)
    ⟨j,Finset.mem_univ _,mul_pos hj (ha j)⟩

private theorem kelly_right_max {f : ℝ → ℝ} {v : ℝ}
    (hf : HasDerivAt f v 0) (hm : ∀ t ∈ Set.Icc (0:ℝ) 1, f t ≤ f 0) : v ≤ 0 := by
  let s : Set ℝ := Set.Icc 0 1
  have hmax : IsMaxOn f s 0 := hm
  have ht : (1:ℝ) ∈ posTangentConeAt s 0 := by
    apply mem_posTangentConeAt_of_segment_subset
    simp [s, segment_eq_Icc]
  have hh := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos
    hf.hasFDerivAt.hasFDerivWithinAt ht
  simpa using hh

theorem target_theorem : target_conjecture := by
  intro S d p R wstar hS hd hp hpSum hR hwstar hwstarSum
  classical
  let A := fun s : Fin S => ∑ k, wstar k * R s k
  have hA (s : Fin S) : 0 < A s := kelly_pos wstar (R s) hwstar hwstarSum (hR s)
  constructor
  · intro hopt j
    let W := fun (t : ℝ) (k : Fin d) => (1-t)*wstar k + t*(if k=j then 1 else 0)
    let f := fun t : ℝ => ∑ s, p s * Real.log (A s + t*(R s j-A s))
    have hW (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
        (∀ k, 0 ≤ W t k) ∧ (∑ k, W t k = 1) := by
      constructor
      · intro k
        apply add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hwstar k))
        exact mul_nonneg ht.1 (by split_ifs <;> norm_num)
      · simp only [W, Finset.sum_add_distrib, ← Finset.mul_sum, hwstarSum, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, mul_one]
        ring
    have hform (s : Fin S) (t : ℝ) : (∑ k, W t k * R s k) = A s + t*(R s j-A s) := by
      simp only [W, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, A]
      have he (k : Fin d) : (if k=j then (1:ℝ) else 0)*R s k =
          if k=j then R s j else 0 := by
        by_cases h : k=j <;> simp [h]
      simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    have hm (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : f t ≤ f 0 := by
      simpa only [f, hform, zero_mul, add_zero, A] using hopt (W t) (hW t ht).1 (hW t ht).2
    have hderiv : HasDerivAt f (∑ s, p s * ((R s j-A s)/A s)) 0 := by
      apply HasDerivAt.fun_sum
      intro s _
      have ha : HasDerivAt (fun t : ℝ => A s + t*(R s j-A s)) (R s j-A s) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const (R s j-A s)).const_add (A s)
      have hn : A s + (0:ℝ)*(R s j-A s) ≠ 0 := by simpa using (hA s).ne'
      simpa [div_eq_mul_inv, mul_comm] using (ha.log hn).const_mul (p s)
    have hn := kelly_right_max hderiv hm
    have he : (∑ s, p s * ((R s j-A s)/A s)) =
        (∑ s, p s * (R s j/A s)) - 1 := by
      simp only [sub_div, div_self (hA _).ne', mul_sub, mul_one, Finset.sum_sub_distrib, hpSum]
    linarith
  · intro hgrad w hw hws
    let B := fun s : Fin S => ∑ j, w j * R s j
    have hB (s : Fin S) : 0 < B s := kelly_pos w (R s) hw hws (hR s)
    have hlog (s : Fin S) : Real.log (B s)-Real.log (A s) ≤ B s/A s-1 := by
      rw [← Real.log_div (hB s).ne' (hA s).ne']
      exact Real.log_le_sub_one_of_pos (div_pos (hB s) (hA s))
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin S)))
      (fun s _ => mul_le_mul_of_nonneg_left (hlog s) (hp s).le)
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hpSum] at hsum
    have he : (∑ s, p s * (B s/A s)) =
        ∑ j, w j * (∑ s, p s*(R s j/A s)) := by
      simp only [B, Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro s _
      ring
    have hbound : (∑ s, p s * (B s/A s)) ≤ 1 := by
      rw [he, ← hws]
      exact Finset.sum_le_sum fun j _ => by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hgrad j) (hw j)
    change (∑ s, p s * Real.log (B s)) ≤ ∑ s, p s * Real.log (A s)
    linarith

#print axioms target_theorem

end SharpBounds
