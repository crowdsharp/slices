import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- @donor: accelerated-gradient-one-step | A smooth convex gradient step decreases the weighted accelerated-gradient energy. -/
section CrowdSharpDonor

def acceleratedEnergy {ι : Type*} [Fintype ι] (r : ℝ) (u v z : ι → ℝ) : ℝ :=
  ∑ i, (r * (v i - u i) + u i - z i)^2

theorem accelerated_gradient_step {ι : Type*} [Fintype ι]
    (L r : ℝ) (f : (ι → ℝ) → ℝ) (g : (ι → ℝ) → (ι → ℝ))
    (u y v z : ι → ℝ) (hr : 1 ≤ r)
    (hconv : ∀ a b, f a + (∑ i, g a i * (b i - a i)) ≤ f b)
    (hsmooth : ∀ a b, f b ≤ f a + (∑ i, g a i * (b i - a i)) +
      (L/2) * ∑ i, (b i-a i)^2)
    (hstep : ∀ i, g y i = L * (y i - v i)) :
    r^2 * (f v-f z) - r*(r-1) * (f u-f z) ≤
      (L/2) * (acceleratedEnergy r u y z - acceleratedEnergy r u v z) := by
  have hr0 : 0 ≤ r := by linarith
  have hs := mul_le_mul_of_nonneg_left (hsmooth y v) (sq_nonneg r)
  have hu := mul_le_mul_of_nonneg_left (hconv y u) (mul_nonneg hr0 (sub_nonneg.mpr hr))
  have hz := mul_le_mul_of_nonneg_left (hconv y z) hr0
  have hid : (L/2) * (acceleratedEnergy r u y z - acceleratedEnergy r u v z) =
      r^2*((∑ i, g y i * (v i-y i)) + (L/2)*(∑ i, (v i-y i)^2)) -
      r*(r-1)*(∑ i, g y i * (u i-y i)) - r*(∑ i, g y i * (z i-y i)) := by
    simp only [acceleratedEnergy, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hstep i]
    ring
  rw [hid]
  linarith only [hs, hu, hz]

example (u z : Fin 1 → ℝ) :
    (1 : ℝ)^2 * ((0 : ℝ)-0) - 1*(1-1) * ((0 : ℝ)-0) ≤
      ((0 : ℝ)/2) * (acceleratedEnergy 1 u u z - acceleratedEnergy 1 u u z) := by
  apply accelerated_gradient_step 0 1 (fun _ => 0) (fun _ _ => 0) u u u z (by norm_num) <;> simp

end CrowdSharpDonor
/- @end_donor -/

private theorem momentum_pos (t : ℕ → ℝ) (h0 : t 0 = 1)
    (ht : ∀ k, t (k+1) = (1 + Real.sqrt (1 + 4*(t k)^2))/2) :
    ∀ k : ℕ, ((k : ℝ)+2)/2 ≤ t k := by
  intro k
  induction k with
  | zero => norm_num [h0]
  | succ k ih =>
    have ht0 : 0 ≤ t k := (by positivity : 0 ≤ ((k : ℝ)+2)/2).trans ih
    have hrad : 0 ≤ 1 + 4*(t k)^2 := by positivity
    have hsqrt := Real.sq_sqrt hrad
    have hroot : 2*t k ≤ Real.sqrt (1+4*(t k)^2) := by
      apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      nlinarith only [hsqrt]
    rw [ht]
    push_cast
    linarith only [ih, hroot]

private theorem momentum_square (t : ℕ → ℝ)
    (ht : ∀ k, t (k+1) = (1 + Real.sqrt (1 + 4*(t k)^2))/2) (k : ℕ) :
    t (k+1) * (t (k+1)-1) = (t k)^2 := by
  rw [ht]
  nlinarith only [Real.sq_sqrt (show 0 ≤ 1 + 4*(t k)^2 by positivity)]

private theorem momentum_energy {ι : Type*} [Fintype ι] (s r : ℝ) (hr : 0 < r)
    (u v y z : ι → ℝ) (hy : y = v + ((s-1)/r) • (v-u)) :
    acceleratedEnergy r v y z = acceleratedEnergy s u v z := by
  unfold acceleratedEnergy
  apply Finset.sum_congr rfl
  intro i _
  rw [hy]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp [hr.ne']
  ring

namespace SharpBounds

/-- Accelerated gradient converges at order one over the square of the iteration. -/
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

theorem target_theorem : target_conjecture := by
  intro d L f g x₀ hL hconv hsmooth x y t hx0 hy0 ht0 ht hx hy z k hk
  have hr1 (j : ℕ) : 1 ≤ t j := by
    have h := momentum_pos t ht0 ht j
    linarith only [h, Nat.cast_nonneg (α := ℝ) j]
  have hrpos (j : ℕ) : 0 < t j := zero_lt_one.trans_le (hr1 j)
  have step (j : ℕ) := accelerated_gradient_step L (t j) f g (x j) (y j) (x (j+1)) z
    (hr1 j) hconv hsmooth (by
      intro i
      have h := congrFun (hx j) i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
      rw [h]
      field_simp [hL.ne']
      ring)
  let E₀ := (L/2) * (∑ i : Fin d, (x₀ i-z i)^2)
  have energy (j : ℕ) : (t j)^2 * (f (x (j+1))-f z) +
      (L/2) * acceleratedEnergy (t j) (x j) (x (j+1)) z ≤ E₀ := by
    induction j with
    | zero =>
      have h := step 0
      rw [hx0, hy0, ht0] at h
      rw [hx0, ht0]
      have he : acceleratedEnergy 1 x₀ x₀ z = ∑ i : Fin d, (x₀ i-z i)^2 := by
        simp [acceleratedEnergy]
      rw [he] at h
      dsimp [E₀]
      linarith only [h]
    | succ j ih =>
      have h := step (j+1)
      rw [momentum_square t ht j, momentum_energy (t j) (t (j+1))
        (hrpos (j+1)) (x j) (x (j+1)) (y (j+1)) z (hy j)] at h
      linarith only [h, ih]
  cases k with
  | zero => omega
  | succ j =>
    have hn : 0 ≤ ∑ i : Fin d, (x₀ i-z i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hd : 0 < ((↑(j+1) : ℝ)+1)^2 := by positivity
    by_cases hgap : 0 ≤ f (x (j+1)) - f z
    · have hen : 0 ≤ acceleratedEnergy (t j) (x j) (x (j+1)) z :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hweighted : (t j)^2 * (f (x (j+1))-f z) ≤ E₀ :=
        le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hen)) (energy j)
      have hsq : ((↑(j+1) : ℝ)+1)^2 ≤ (2*t j)^2 := by
        apply (sq_le_sq₀ (by positivity) (mul_nonneg (by norm_num) (hrpos j).le)).mpr
        push_cast
        linarith only [momentum_pos t ht0 ht j]
      have hscale := mul_le_mul_of_nonneg_right hsq hgap
      apply (le_div_iff₀ hd).mpr
      dsimp [E₀] at hweighted
      nlinarith only [hweighted, hscale]
    · exact le_trans (le_of_not_ge hgap) (div_nonneg (by positivity) hd.le)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
