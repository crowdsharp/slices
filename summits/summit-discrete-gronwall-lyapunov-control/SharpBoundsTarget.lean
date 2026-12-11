import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/summits/summit-discrete-gronwall-lyapunov-control/ (exclude .lake/) -/


namespace SharpBounds

/-- Grand Problem Specification — Discrete Grönwall Exponential Envelope & Quadratic Lyapunov Control Stability (`summit-discrete-gronwall-lyapunov-control`):
    Decomposed into discrete Grönwall product-to-exp + Stein Lyapunov energy contraction: quantitative state bounds for discrete-time dynamical systems.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). -/
def target_conjecture : Prop :=
  (∀ (u a : ℕ → ℝ),
    0 ≤ u 0 →
    (∀ k : ℕ, 0 ≤ u k ∧ 0 ≤ a k ∧ u (k + 1) ≤ (1 + a k) * u k) →
    ∀ n : ℕ, u n ≤ u 0 * Real.exp (∑ k ∈ Finset.range n, a k)) ∧
  (∀ (d : ℕ) (A P : Fin d → Fin d → ℝ) (α β γ : ℝ) (x : ℕ → (Fin d → ℝ)),
    0 < α → α ≤ β → 0 < γ → γ ≤ β →
    (∀ v : Fin d → ℝ, α * (∑ i : Fin d, (v i) ^ 2) ≤ (∑ i : Fin d, ∑ j : Fin d, v i * P i j * v j) ∧
                      (∑ i : Fin d, ∑ j : Fin d, v i * P i j * v j) ≤ β * (∑ i : Fin d, (v i) ^ 2)) →
    (∀ v : Fin d → ℝ,
      let Av : Fin d → ℝ := fun i => ∑ j : Fin d, A i j * v j
      (∑ i : Fin d, ∑ j : Fin d, Av i * P i j * Av j) - (∑ i : Fin d, ∑ j : Fin d, v i * P i j * v j) ≤
        -γ * (∑ i : Fin d, (v i) ^ 2)) →
    (∀ (k : ℕ) (i : Fin d), x (k + 1) i = ∑ j : Fin d, A i j * x k j) →
    ∀ k : ℕ, (∑ i : Fin d, (x k i) ^ 2) ≤ (β / α) * ((1 - γ / β) ^ k) * (∑ i : Fin d, (x 0 i) ^ 2))

theorem target_theorem : target_conjecture := by
  constructor
  · intro u a hu H n
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Real.exp_zero, mul_one, le_refl]
    | succ n ih =>
      rw [Finset.sum_range_succ, Real.exp_add, ← mul_assoc]
      have step := (H n).2.2
      rw [mul_comm (1 + a n)] at step
      exact step.trans (mul_le_mul ih
        (by simpa only [add_comm] using Real.add_one_le_exp (a n))
        (add_nonneg zero_le_one (H n).2.1) (mul_nonneg hu (Real.exp_pos _).le))
  · intro d A P α β γ x hα hαβ hγ hγβ hP hstep hx
    let Q (v : Fin d → ℝ) := ∑ i : Fin d, (v i) ^ 2
    let V (v : Fin d → ℝ) := ∑ i : Fin d, ∑ j : Fin d, v i * P i j * v j
    let t := 1 - γ / β
    have hβ : 0 < β := hα.trans_le hαβ
    have ht : 0 ≤ t := sub_nonneg.mpr ((div_le_one hβ).mpr hγβ)
    have hdecay (k : ℕ) : V (x (k + 1)) ≤ t * V (x k) := by
      have he : (fun i => ∑ j : Fin d, A i j * x k j) = x (k + 1) :=
        funext fun i => (hx k i).symm
      have hd := hstep (x k)
      change V (fun i => ∑ j : Fin d, A i j * x k j) - V (x k) ≤ -γ * Q (x k) at hd
      rw [he] at hd
      have hV : V (x k) ≤ β * Q (x k) := (hP (x k)).2
      have h1 := mul_le_mul_of_nonneg_left hV hγ.le
      have h2 := mul_le_mul_of_nonneg_left hd hβ.le
      apply (mul_le_mul_iff_left₀ hβ).mp
      dsimp only [t]
      field_simp
      nlinarith only [h1, h2]
    have hind (k : ℕ) : V (x k) ≤ t ^ k * V (x 0) := by
      induction k with
      | zero => simp only [pow_zero, one_mul, le_refl]
      | succ k ih =>
        rw [pow_succ', mul_assoc]
        exact (hdecay k).trans (mul_le_mul_of_nonneg_left ih ht)
    intro k
    change Q (x k) ≤ (β / α) * t ^ k * Q (x 0)
    calc
      Q (x k) ≤ (t ^ k * (β * Q (x 0))) / α := by
        rw [le_div_iff₀ hα, mul_comm (Q (x k))]
        exact ((hP (x k)).1.trans (hind k)).trans
          (mul_le_mul_of_nonneg_left (hP (x 0)).2 (pow_nonneg ht k))
      _ = (β / α) * t ^ k * Q (x 0) := by field_simp

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
