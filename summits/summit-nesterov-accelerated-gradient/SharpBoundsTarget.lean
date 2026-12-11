import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

namespace SharpBounds

/-- Grand Problem Specification — Nesterov Accelerated Gradient O(1/k²) Smooth Convex Convergence (`summit-nesterov-accelerated-gradient`):
    For every dimension `d`, smoothness constant `L > 0`, `L`-smooth convex objective `f : (Fin d → ℝ) → ℝ` with gradient `g`,
    and initial point `x₀`, any iterate and extrapolation sequences `x, y : ℕ → (Fin d → ℝ)` driven by Nesterov's explicit
    first-order momentum schedule `t 0 = 1`, `t (k + 1) = (1 + √(1 + 4 t_k²)) / 2`,
      `x (k + 1) = y k - (1 / L) • g (y k)`,
      `y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)`
    starting from `x 0 = x₀`, `y 0 = x₀` satisfy
      `f (x k) - f x_star ≤ 2 * L * ‖x₀ - x_star‖₂² / (k + 1)²`
    for every `x_star` and every `k ≥ 1`.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-nesterov-accelerated-gradient/`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). -/
def target_conjecture : Prop :=
  ∀ (d : ℕ) (L : ℝ) (f : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ)) (x₀ : Fin d → ℝ),
    0 < L →
    (∀ u v : Fin d → ℝ, f u + (∑ i : Fin d, g u i * (v i - u i)) ≤ f v) →
    (∀ u v : Fin d → ℝ, f v ≤ f u + (∑ i : Fin d, g u i * (v i - u i)) + (L / 2) * ∑ i : Fin d, (v i - u i) ^ 2) →
    ∀ (x y : ℕ → (Fin d → ℝ)) (t : ℕ → ℝ),
      x 0 = x₀ →
      y 0 = x₀ →
      t 0 = 1 →
      (∀ k : ℕ, t (k + 1) = (1 + Real.sqrt (1 + 4 * (t k) ^ 2)) / 2) →
      (∀ k : ℕ, x (k + 1) = y k - (1 / L) • g (y k)) →
      (∀ k : ℕ, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) →
      ∀ (x_star : Fin d → ℝ) (k : ℕ), 1 ≤ k →
        f (x k) - f x_star ≤ (2 * L * ∑ i : Fin d, (x₀ i - x_star i) ^ 2) / (((k : ℝ) + 1) ^ 2)

end SharpBounds

namespace SharpBounds

private def sqDist {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ i, (u i - v i) ^ 2

private theorem descentStep {d : ℕ} {L : ℝ} (hL : 0 < L)
    {f : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hconv : ∀ u v, f u + (∑ i, g u i * (v i - u i)) ≤ f v)
    (hsmooth : ∀ u v, f v ≤ f u + (∑ i, g u i * (v i - u i)) + (L / 2) * sqDist v u)
    (y xn : Fin d → ℝ) (hstep : xn = y - (1 / L) • g y) (u : Fin d → ℝ) :
    f xn - f u ≤ (L / 2) * (sqDist y u - sqDist xn u) := by
  have hg (i : Fin d) : g y i = L * (y i - xn i) := by
    have hi : xn i = y i - (1 / L) * g y i := by
      simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using congrFun hstep i
    have hi' : g y i / L = y i - xn i := by
      rw [one_div] at hi
      rw [div_eq_mul_inv, mul_comm]
      linarith only [hi]
    rw [mul_comm]
    exact (div_eq_iff hL.ne').mp hi'
  have hid :
      (∑ i, g y i * (xn i - y i)) + (L / 2) * sqDist xn y -
        (∑ i, g y i * (u i - y i)) = (L / 2) * (sqDist y u - sqDist xn u) := by
    unfold sqDist
    simp only [mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hg]; ring
  linarith only [hid, hconv y u, hsmooth y xn]

private theorem weightedStep {d : ℕ} {L a : ℝ} (ha : 1 ≤ a)
    {f : (Fin d → ℝ) → ℝ} {x y xn v : Fin d → ℝ}
    (h : ∀ u, f xn - f u ≤ (L / 2) * (sqDist y u - sqDist xn u)) :
    a ^ 2 * (f xn - f v) - (a ^ 2 - a) * (f x - f v) ≤
      (L / 2) * (sqDist (a • y - (a - 1) • x) v -
        sqDist (a • xn - (a - 1) • x) v) := by
  have hsum := add_le_add (mul_le_mul_of_nonneg_left (h v) (by linarith : 0 ≤ a))
    (mul_le_mul_of_nonneg_left (h x) (mul_nonneg (by linarith : 0 ≤ a) (by linarith : 0 ≤ a - 1)))
  have hid :
      a * ((L / 2) * (sqDist y v - sqDist xn v)) +
        (a * (a - 1)) * ((L / 2) * (sqDist y x - sqDist xn x)) =
      (L / 2) * (sqDist (a • y - (a - 1) • x) v -
        sqDist (a • xn - (a - 1) • x) v) := by
    unfold sqDist
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith only [hsum, hid]

private theorem momentumGrowth {t : ℕ → ℝ} (h0 : t 0 = 1)
    (ht : ∀ k, t (k+1) = (1 + Real.sqrt (1 + 4 * (t k)^2)) / 2) :
    (∀ k, (t (k+1)) ^ 2 - t (k+1) = (t k) ^ 2) ∧
      (∀ k : ℕ, ((k : ℝ) + 2) / 2 ≤ t k) := by
  have hrec (k : ℕ) : (t (k+1)) ^ 2 - t (k+1) = (t k) ^ 2 := by
    rw [ht]
    nlinarith only [Real.sq_sqrt (show 0 ≤ 1 + 4 * (t k)^2 by positivity)]
  refine ⟨hrec, ?_⟩
  intro k
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    have hpos : 0 < t (k+1) := by rw [ht]; positivity
    push_cast
    by_contra! h
    have hs : 0 ≤ (t k - ((k : ℝ) + 2) / 2) * (t k + ((k : ℝ) + 2) / 2) :=
      mul_nonneg (sub_nonneg.mpr ih) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hd : 0 < (((k : ℝ) + 1 + 2) / 2 - t (k+1)) *
        (((k : ℝ) + 1 + 2) / 2 + t (k+1) - 1) :=
      mul_pos (sub_pos.mpr h) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    nlinarith only [hs, hd, hrec k]

theorem target_theorem : target_conjecture := by
  intro d L f g x₀ hL hconv hsmooth x y t hx₀ hy₀ ht₀ ht hx hy v k hk
  obtain ⟨hrec,hgrow⟩ := momentumGrowth ht₀ ht
  have hone (j : ℕ) : 1 ≤ t j := by linarith [hgrow j, Nat.cast_nonneg (α := ℝ) j]
  let z : ℕ → Fin d → ℝ
    | 0 => x₀
    | j+1 => t j • x (j+1) - (t j - 1) • x j
  have hz (j : ℕ) : t j • y j - (t j - 1) • x j = z j := by
    cases j with
    | zero => simp [z, ht₀, hy₀]
    | succ j =>
      rw [hy j]
      ext i
      simp only [z, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [show t (j+1) ≠ 0 by linarith [hone (j+1)]]
      ring
  have hstep (j : ℕ) :
      (t j)^2 * (f (x (j+1)) - f v) - ((t j)^2 - t j) * (f (x j) - f v) ≤
      (L / 2) * (sqDist (z j) v - sqDist (z (j+1)) v) := by
    have h := weightedStep (a := t j) (x := x j) (v := v) (hone j)
      (descentStep hL hconv hsmooth (y j) (x (j+1)) (hx j))
    rw [hz j] at h
    exact h
  have henergy (j : ℕ) :
      (t j)^2 * (f (x (j+1)) - f v) + (L / 2) * sqDist (z (j+1)) v ≤
      (L / 2) * sqDist x₀ v := by
    induction j with
    | zero =>
      have h := hstep 0
      rw [ht₀] at h ⊢
      change _ ≤ (L / 2) * (sqDist x₀ v - _) at h
      linarith only [h]
    | succ j ih =>
      have h := hstep (j+1)
      rw [hrec j] at h
      linarith only [h, ih]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hn (u : Fin d → ℝ) : 0 ≤ sqDist u v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsingle : (t j)^2 * (f (x (j+1)) - f v) ≤ (L / 2) * sqDist x₀ v := by
    linarith only [henergy j, mul_nonneg (by linarith : 0 ≤ L/2) (hn (z (j+1)))]
  have hscale : ((((j : ℕ) + 1 : ℕ) : ℝ) + 1)^2 ≤ 4 * (t j)^2 := by
    push_cast
    have hi := hgrow j
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi)
      (show 0 ≤ t j + ((j : ℝ)+2)/2 by linarith [Nat.cast_nonneg (α := ℝ) j])]
  by_cases hgap : f (x (j+1)) - f v ≤ 0
  · exact hgap.trans (div_nonneg
      (mul_nonneg (by linarith : 0 ≤ 2*L) (hn x₀)) (sq_nonneg _))
  apply (le_div_iff₀ (by positivity)).mpr
  have hmul := mul_le_mul_of_nonneg_left hscale (le_of_lt (lt_of_not_ge hgap))
  change (f (x (j+1)) - f v) * ((((j+1 : ℕ) : ℝ)) + 1)^2 ≤ 2 * L * sqDist x₀ v
  linarith only [hmul, hsingle]

end SharpBounds

#print axioms SharpBounds.target_theorem
