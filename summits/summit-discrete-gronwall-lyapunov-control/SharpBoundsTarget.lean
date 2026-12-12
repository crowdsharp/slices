/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-discrete-gronwall-lyapunov-control`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-discrete-gronwall-lyapunov-control/ (exclude .lake/) -/

import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem scalar_geometric_decay (u : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (h : ∀ n, u (n + 1) ≤ q * u n) (n : ℕ) :
    u n ≤ q ^ n * u 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      u (n + 1) ≤ q * u n := h n
      _ ≤ q * (q ^ n * u 0) := mul_le_mul_of_nonneg_left ih hq
      _ = q ^ (n + 1) * u 0 := by rw [pow_succ]; ring

namespace SharpBounds

/-- Grand Problem Specification — Discrete Grönwall Envelope & Assumed-Decrease Quadratic Lyapunov Decay Rate (`summit-discrete-gronwall-lyapunov-control`):
    Proves the discrete Grönwall exponential envelope `u_n ≤ u_0 exp(∑_{k<n} a_k)` and derives the geometric decay rate
    `‖x_k‖₂² ≤ (β/α)(1 − γ/β)^k ‖x_0‖₂²` for `x_{k+1} = A x_k` assuming a quadratic Lyapunov decrease hypothesis.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-discrete-gronwall-lyapunov-control/`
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
  · intro u a h0 h n
    simpa [Nat.Ico_zero_eq_range] using
      (discrete_gronwall (u := u) (c := a) (b := fun _ => 0) h0
        (fun i _ => by simpa using (h i).2.2) (fun i _ => (h i).2.1)
        (fun _ _ => le_rfl) (n := n) (Nat.zero_le n))
  · intro d A P α β γ x hα hαβ hγ hγβ hP hA hx k
    let sq (v : Fin d → ℝ) := ∑ i : Fin d, (v i)^2
    let energy (v : Fin d → ℝ) := ∑ i : Fin d, ∑ j : Fin d, v i * P i j * v j
    have hβ : 0 < β := hα.trans_le hαβ
    have hq : 0 ≤ 1 - γ / β := sub_nonneg.mpr ((div_le_one hβ).mpr hγβ)
    have hstep (n : ℕ) : energy (x (n + 1)) ≤ (1 - γ / β) * energy (x n) := by
      have hxn : x (n + 1) = fun i => ∑ j : Fin d, A i j * x n j := funext (hx n)
      have hdiff : energy (x (n + 1)) - energy (x n) ≤ -γ * sq (x n) := by
        rw [hxn]
        exact hA (x n)
      have hcompare : γ / β * energy (x n) ≤ γ * sq (x n) := by
        calc
          _ ≤ γ / β * (β * sq (x n)) :=
            mul_le_mul_of_nonneg_left (hP (x n)).2 (div_nonneg hγ.le hβ.le)
          _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hβ.ne']
      linarith only [hdiff, hcompare]
    change sq (x k) ≤ β / α * (1 - γ / β)^k * sq (x 0)
    calc
      sq (x k) ≤ energy (x k) / α :=
        (le_div_iff₀ hα).mpr ((mul_comm _ _).trans_le (hP (x k)).1)
      _ ≤ (1 - γ / β)^k * energy (x 0) / α :=
        div_le_div_of_nonneg_right (scalar_geometric_decay _ _ hq hstep k) hα.le
      _ ≤ (1 - γ / β)^k * (β * sq (x 0)) / α :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hP (x 0)).2 (pow_nonneg hq k)) hα.le
      _ = _ := by ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
