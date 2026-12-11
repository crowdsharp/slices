/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-banach-kantorovich-iterative-rates`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-banach-kantorovich-iterative-rates/ (exclude .lake/) -/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Grand Problem Specification — Quantitative Banach Contraction Error Suite & Newton 2^{2^k} Quadratic Convergence (`summit-banach-kantorovich-iterative-rates`):
    Decomposed into Banach a-posteriori q/(1−q) residual bound + Newton M/(2m) quadratic error squaring: superexponential root-finding certificates.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-banach-kantorovich-iterative-rates/`. -/
def target_conjecture : Prop :=
  (∀ (d : ℕ) (q : ℝ) (T : (Fin d → ℝ) → (Fin d → ℝ)) (x : ℕ → (Fin d → ℝ)) (x_star : Fin d → ℝ),
    0 ≤ q → q < 1 →
    (∀ u v : Fin d → ℝ, Real.sqrt (∑ i : Fin d, (T u i - T v i) ^ 2) ≤ q * Real.sqrt (∑ i : Fin d, (u i - v i) ^ 2)) →
    T x_star = x_star →
    (∀ k : ℕ, x (k + 1) = T (x k)) →
    ∀ k : ℕ, 1 ≤ k →
      Real.sqrt (∑ i : Fin d, (x k i - x_star i) ^ 2) ≤
        (q / (1 - q)) * Real.sqrt (∑ i : Fin d, (x k i - x (k - 1) i) ^ 2)) ∧
  (∀ (M m x_star : ℝ) (f df : ℝ → ℝ) (x : ℕ → ℝ),
    0 < M → 0 < m → f x_star = 0 →
    (∀ u : ℝ, m ≤ |df u| ∧ |f u - f x_star - df u * (u - x_star)| ≤ (M / 2) * ((u - x_star) ^ 2)) →
    (∀ k : ℕ, x (k + 1) = x k - f (x k) / df (x k)) →
    ∀ k : ℕ, (M / (2 * m)) * |x k - x_star| ≤ ((M / (2 * m)) * |x 0 - x_star|) ^ (2 ^ k))

theorem target_theorem : target_conjecture := by
  constructor
  · intro d q T x xstar hq hq₁ hcontr hstar hstep k hk
    let D (u v : Fin d → ℝ) := Real.sqrt (∑ i, (u i - v i) ^ 2)
    have eq_dist (u v : Fin d → ℝ) :
        D u v = dist (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 v) := by
      simp [D, EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]
    have htri (a b c : Fin d → ℝ) : D a c ≤ D a b + D b c := by
      simp only [eq_dist]
      exact dist_triangle _ _ _
    have hsymm (a b : Fin d → ℝ) : D a b = D b a := by
      simp only [eq_dist]
      exact dist_comm _ _
    have hstep' : x k = T (x (k - 1)) := by
      simpa only [Nat.sub_add_cancel hk] using hstep (k - 1)
    have h := hcontr (x (k - 1)) xstar
    change D (T (x (k - 1))) (T xstar) ≤ q * D (x (k - 1)) xstar at h
    rw [hstar, ← hstep'] at h
    have htri' := mul_le_mul_of_nonneg_left (htri (x (k - 1)) (x k) xstar) hq
    rw [hsymm (x (k - 1)) (x k)] at htri'
    change D (x k) xstar ≤ q / (1 - q) * D (x k) (x (k - 1))
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sub_pos.mpr hq₁)).2
    nlinarith
  · intro M m xstar f df x hM hm hroot hmodel hstep
    let c := M / (2 * m)
    let E (k : ℕ) := |x k - xstar|
    have hc : 0 ≤ c := by positivity
    have E₀ (k : ℕ) : 0 ≤ E k := abs_nonneg _
    have hrec (k : ℕ) : c * E (k + 1) ≤ (c * E k) ^ 2 := by
      obtain ⟨hdf, hrem⟩ := hmodel (x k)
      have habs : 0 < |df (x k)| := hm.trans_le hdf
      have hne : df (x k) ≠ 0 := abs_pos.mp habs
      have heq : x (k + 1) - xstar = (df (x k) * (x k - xstar) - f (x k)) / df (x k) := by
        rw [hstep]
        field_simp [hne] <;> ring
      have hloc : E (k + 1) ≤ c * (E k) ^ 2 := by
        dsimp only [E]
        rw [heq, abs_div, sq_abs]
        calc
          _ ≤ ((M / 2) * (x k - xstar) ^ 2) / |df (x k)| := by
            apply div_le_div_of_nonneg_right _ habs.le
            simpa only [abs_sub_comm, hroot, sub_zero] using hrem
          _ ≤ ((M / 2) * (x k - xstar) ^ 2) / m :=
            div_le_div_of_nonneg_left (by positivity) hm hdf
          _ = c * (x k - xstar) ^ 2 := by dsimp only [c]; field_simp [hm.ne'] <;> ring
      calc
        _ ≤ c * (c * (E k) ^ 2) := mul_le_mul_of_nonneg_left hloc hc
        _ = _ := by ring
    change ∀ k : ℕ, c * E k ≤ (c * E 0) ^ (2 ^ k)
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ, pow_mul]
      exact (hrec k).trans (pow_le_pow_left₀ (mul_nonneg hc (E₀ k)) ih _)

end SharpBounds

#print axioms SharpBounds.target_theorem
