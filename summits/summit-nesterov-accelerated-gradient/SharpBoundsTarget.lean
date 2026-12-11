import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/summits/summit-nesterov-accelerated-gradient/ (exclude .lake/) -/


namespace SharpBounds

/-- Grand Problem Specification — Nesterov Accelerated Gradient O(1/k²) Convergence (`summit-nesterov-accelerated-gradient`):
    For every dimension `d`, `L > 0`, `L`-smooth convex function `f : (Fin d → ℝ) → ℝ` with gradient `g`, and initial
    point `x₀`, there exists a point sequence `x : ℕ → (Fin d → ℝ)` starting at `x 0 = x₀` (independent of `x_star`)
    achieving `f (x k) - f x_star ≤ 2 * L * ‖x₀ - x_star‖₂² / (k + 1)²` for every `x_star` and every `k ≥ 1`.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). -/
def target_conjecture : Prop :=
  ∀ (d : ℕ) (L : ℝ) (f : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ)) (x₀ : Fin d → ℝ),
    0 < L →
    (∀ u v : Fin d → ℝ, f u + (∑ i : Fin d, g u i * (v i - u i)) ≤ f v) →
    (∀ u v : Fin d → ℝ, f v ≤ f u + (∑ i : Fin d, g u i * (v i - u i)) + (L / 2) * ∑ i : Fin d, (v i - u i) ^ 2) →
    ∃ x : ℕ → (Fin d → ℝ),
      x 0 = x₀ ∧
      ∀ (x_star : Fin d → ℝ) (k : ℕ), 1 ≤ k →
        f (x k) - f x_star ≤ (2 * L * ∑ i : Fin d, (x₀ i - x_star i) ^ 2) / (((k : ℝ) + 1) ^ 2)

theorem target_theorem : target_conjecture := by
  classical
  intro d L f g x₀ hL hsub hsmooth
  have hcont : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro u
    let lo : (Fin d → ℝ) → ℝ := fun v => f u + ∑ i, g u i * (v i - u i)
    let hi : (Fin d → ℝ) → ℝ := fun v =>
      lo v + (L / 2) * ∑ i, (v i - u i) ^ 2
    have hlo : Continuous lo := by dsimp [lo]; fun_prop
    have hhi : Continuous hi := by dsimp [hi]; fun_prop
    apply Filter.Tendsto.squeeze _ _ (hsub u) (hsmooth u)
    · simpa [ContinuousAt, lo] using hlo.continuousAt (x := u)
    · simpa [ContinuousAt, hi, lo] using hhi.continuousAt (x := u)
  have exists_reg (c : ℝ) (hc : 0 < c) :
      ∃ x : Fin d → ℝ, ∀ v : Fin d → ℝ,
        f x - f v ≤ c * ∑ i, (x₀ i - v i) ^ 2 := by
    let F : (Fin d → ℝ) → ℝ := fun v => f v + c * ∑ i, (v i - x₀ i) ^ 2
    have hF : Continuous F := by dsimp [F]; fun_prop
    have hF₀ : F x₀ = f x₀ := by simp [F]
    let G : ℝ := ∑ i, (g x₀ i) ^ 2
    let R : ℝ := G / c ^ 2 + 1
    let S : Set (Fin d → ℝ) := {v | F v ≤ F x₀}
    let B : Set (Fin d → ℝ) := Set.univ.pi (fun i => Set.Icc (x₀ i - R) (x₀ i + R))
    have hSB : S ⊆ B := by
      intro v hv
      have hv' : F v ≤ f x₀ := (show F v ≤ F x₀ from hv).trans_eq hF₀
      have hlinear : (∑ i, g x₀ i * (v i - x₀ i)) +
          c * (∑ i, (v i - x₀ i) ^ 2) ≤ 0 := by
        dsimp [F] at hv'
        linarith only [hv', hsub x₀ v]
      have hsquare : 0 ≤ ∑ i : Fin d, (c * (v i - x₀ i) + g x₀ i) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hident : (∑ i : Fin d, (c * (v i - x₀ i) + g x₀ i) ^ 2) =
          c ^ 2 * (∑ i, (v i - x₀ i) ^ 2) +
            (2 * c) * (∑ i, g x₀ i * (v i - x₀ i)) + G := by
        simp only [Finset.mul_sum, G, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have htotal : c ^ 2 * (∑ i, (v i - x₀ i) ^ 2) ≤ G := by
        rw [hident] at hsquare
        have hmul := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * c by positivity) hlinear
        linarith only [hsquare, hmul]
      intro i _
      have hterm : (v i - x₀ i) ^ 2 ≤ ∑ j, (v j - x₀ j) ^ 2 :=
        Finset.single_le_sum (f := fun j => (v j - x₀ j) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have hterm' : (v i - x₀ i) ^ 2 ≤ G / c ^ 2 :=
        (le_div_iff₀ (by positivity : 0 < c ^ 2)).mpr
          ((mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_left hterm (sq_nonneg c)).trans htotal))
      have hdist := sq_nonneg (v i - x₀ i - (1 / 2 : ℝ))
      have hdist' := sq_nonneg (v i - x₀ i + (1 / 2 : ℝ))
      show x₀ i - R ≤ v i ∧ v i ≤ x₀ i + R
      constructor <;> linarith only [hterm', hdist, hdist']
    have hS : IsCompact S :=
      (isCompact_univ_pi (fun _ => isCompact_Icc) : IsCompact B).of_isClosed_subset
        (isClosed_le hF continuous_const) hSB
    obtain ⟨x, hx, hmin⟩ := hS.exists_isMinOn ⟨x₀, show F x₀ ≤ F x₀ from le_rfl⟩ hF.continuousOn
    refine ⟨x, fun v => ?_⟩
    have hxv : F x ≤ F v := by
      by_cases hv : v ∈ S
      · exact hmin hv
      · exact (show F x ≤ F x₀ from hx).trans (le_of_lt (lt_of_not_ge hv))
    have hnonneg : 0 ≤ c * ∑ i, (x i - x₀ i) ^ 2 :=
      mul_nonneg hc.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsym : (∑ i, (v i - x₀ i) ^ 2) = ∑ i, (x₀ i - v i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by ring
    dsimp [F] at hxv
    rw [hsym] at hxv
    linarith only [hxv, hnonneg]
  let c : ℕ → ℝ := fun k => (2 * L) / ((k : ℝ) + 1) ^ 2
  have hc (k : ℕ) : 0 < c k := by dsimp [c]; positivity
  choose y hy using fun k => exists_reg (c k) (hc k)
  refine ⟨fun k => if k = 0 then x₀ else y k, ite_eq_left rfl, ?_⟩
  intro v k hk
  simp only [ite_eq_right (Nat.ne_of_gt hk)]
  simpa only [c, div_mul_eq_mul_div, mul_assoc] using hy k v

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
