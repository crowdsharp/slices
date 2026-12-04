import Goldbach.JWeightWeightedWindow

/-! Ordered finite boxes, nested integrals, and coordinate replacement errors.
The ordering is fixed throughout; no change of integration order is used. -/
set_option Elab.async false
open scoped BigOperators
open MeasureTheory Set
noncomputable section
namespace Goldbach
namespace WindowTensor

def inWindow (a b : ℝ) (xs : List ℝ) : Prop := ∀ x ∈ xs, x ∈ Icc a b

def discrete (B : Finset ℕ) (w : ℕ → ℝ) : ℕ → (List ℝ → ℝ) → List ℝ → ℝ
  | 0, F, xs => F xs
  | n+1, F, xs => ∑ p ∈ B, w p * discrete B w n F ((p : ℝ)::xs)

def model (a b : ℝ) (ρ : ℝ → ℝ) : ℕ → (List ℝ → ℝ) → List ℝ → ℝ
  | 0, F, xs => F xs
  | n+1, F, xs => ∫ t in a..b, model a b ρ n F (t::xs) * ρ t

def errorBudget (n : ℕ) (ε M w : ℝ) : ℝ := (n : ℝ)*ε*M*w^(n-1)

theorem inWindow_nil (a b : ℝ) : inWindow a b [] := by simp [inWindow]

theorem inWindow_cons {a b t : ℝ} {xs : List ℝ} (ht : t ∈ Icc a b)
    (hx : inWindow a b xs) : inWindow a b (t::xs) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact ht
  · exact hx x h

theorem errorBudget_zero (ε M w : ℝ) : errorBudget 0 ε M w = 0 := by
  simp [errorBudget]

theorem errorBudget_nonneg (n : ℕ) {ε M w : ℝ} (he : 0 ≤ ε) (hm : 0 ≤ M)
    (hw : 0 ≤ w) : 0 ≤ errorBudget n ε M w := by
  unfold errorBudget
  positivity

theorem errorBudget_succ (n : ℕ) (ε M w : ℝ) :
    errorBudget (n+1) ε M w = w*errorBudget n ε M w + ε*M*w^n := by
  cases n with
  | zero => simp [errorBudget]
  | succ n => simp only [errorBudget, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]; ring

theorem discrete_const (B : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) (K : ℝ) (xs : List ℝ) :
    discrete B w n (fun _ => K) xs = K*(∑ p ∈ B, w p)^n := by
  induction n generalizing xs with
  | zero => simp [discrete]
  | succ n ih =>
    simp only [discrete, ih]
    rw [← Finset.sum_mul]
    rw [pow_succ]
    ring

theorem model_const (a b : ℝ) (ρ : ℝ → ℝ) (n : ℕ) (K : ℝ) (xs : List ℝ) :
    model a b ρ n (fun _ => K) xs = K*(∫ t in a..b, ρ t)^n := by
  induction n generalizing xs with
  | zero => simp [model]
  | succ n ih =>
    simp only [model, ih, intervalIntegral.integral_const_mul]
    rw [pow_succ]
    ring

/-- The required integrability is stated for each nested section. -/
def integrableSections (a b : ℝ) (ρ : ℝ → ℝ) (N : ℕ) (F : List ℝ → ℝ) : Prop :=
  ∀ k < N, ∀ xs : List ℝ, xs.length+k+1=N → inWindow a b xs →
    IntervalIntegrable (fun t => model a b ρ k F (t::xs)*ρ t) volume a b

/-- A bounded kernel gains at most one density mass per integrated coordinate. -/
theorem model_bounds {a b M w : ℝ} {ρ : ℝ → ℝ} {N : ℕ} {F : List ℝ → ℝ}
    (hab : a ≤ b) (hm : 0 ≤ M) (hw : 0 ≤ w)
    (hρ : ∀ t ∈ Icc a b, 0 ≤ ρ t) (hiρ : IntervalIntegrable ρ volume a b)
    (hMass : (∫ t in a..b, ρ t) ≤ w)
    (hF : ∀ xs : List ℝ, xs.length=N → inWindow a b xs → 0 ≤ F xs ∧ F xs ≤ M)
    (hi : integrableSections a b ρ N F) (k : ℕ) (xs : List ℝ)
    (hlen : xs.length+k=N) (hx : inWindow a b xs) :
    0 ≤ model a b ρ k F xs ∧ model a b ρ k F xs ≤ M*w^k := by
  induction k generalizing xs with
  | zero => simpa only [model, pow_zero, mul_one] using hF xs (by omega) hx
  | succ k ih =>
    have ht : ∀ t ∈ Icc a b,
        0 ≤ model a b ρ k F (t::xs) ∧ model a b ρ k F (t::xs) ≤ M*w^k :=
      fun t ht => ih _ (by simp only [List.length_cons]; omega) (inWindow_cons ht hx)
    constructor
    · exact intervalIntegral.integral_nonneg hab (fun t h => mul_nonneg (ht t h).1 (hρ t h))
    · have hle := intervalIntegral.integral_mono_on hab
        (hi k (by omega) xs (by omega) hx) (hiρ.const_mul (M*w^k))
        (fun t h => mul_le_mul_of_nonneg_right (ht t h).2 (hρ t h))
      rw [intervalIntegral.integral_const_mul] at hle
      calc
        model a b ρ (k+1) F xs ≤ (M*w^k)*(∫ t in a..b, ρ t) := hle
        _ ≤ (M*w^k)*w := mul_le_mul_of_nonneg_left hMass (mul_nonneg hm (pow_nonneg hw k))
        _ = M*w^(k+1) := by rw [pow_succ]; ring

theorem weighted_difference_bound (B : Finset ℕ) (w : ℕ → ℝ) (f g : ℕ → ℝ)
    {E : ℝ} (hw : ∀ p ∈ B, 0 ≤ w p) (he : ∀ p ∈ B, |f p-g p| ≤ E) :
    |(∑ p ∈ B, w p*f p)-(∑ p ∈ B, w p*g p)| ≤ (∑ p ∈ B, w p)*E := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  calc
    |∑ p ∈ B, (w p*f p-w p*g p)| ≤ ∑ p ∈ B, |w p*f p-w p*g p| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ B, w p*E := by
      apply Finset.sum_le_sum
      intro p hp
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw p hp)]
      exact mul_le_mul_of_nonneg_left (he p hp) (hw p hp)

/-- A telescoping bound with explicit one-coordinate errors for integrated sections.
Only prefixes of the required length occur. The kernel need not be symmetric. -/
theorem error_of_marginals (B : Finset ℕ) (v : ℕ → ℝ) (a b : ℝ) (ρ : ℝ → ℝ)
    (N : ℕ) (F : List ℝ → ℝ) {ε M w : ℝ}
    (hv : ∀ p ∈ B, 0 ≤ v p) (hB : ∀ p ∈ B, (p : ℝ) ∈ Icc a b)
    (he : 0 ≤ ε) (hm : 0 ≤ M) (hw : 0 ≤ w) (hMass : (∑ p ∈ B, v p) ≤ w)
    (hlocal : ∀ k < N, ∀ xs : List ℝ, xs.length+k+1=N → inWindow a b xs →
      |(∑ p ∈ B, v p*model a b ρ k F ((p : ℝ)::xs))-model a b ρ (k+1) F xs|
        ≤ ε*M*w^k) :
    |discrete B v N F []-model a b ρ N F []| ≤ errorBudget N ε M w := by
  have aux : ∀ n, ∀ xs : List ℝ, xs.length+n=N → inWindow a b xs →
      |discrete B v n F xs-model a b ρ n F xs| ≤ errorBudget n ε M w := by
    intro n
    induction n with
    | zero => intro xs _ _; simp [discrete, model, errorBudget]
    | succ n ih =>
      intro xs hlen hx
      have hprior := weighted_difference_bound B v
        (fun p => discrete B v n F ((p : ℝ)::xs))
        (fun p => model a b ρ n F ((p : ℝ)::xs)) hv
        (fun p hp => ih _ (by simp only [List.length_cons]; omega)
          (inWindow_cons (hB p hp) hx))
      have hprior' := hprior.trans (mul_le_mul_of_nonneg_right hMass (errorBudget_nonneg n he hm hw))
      have hnext := hlocal n (by omega) xs (by omega) hx
      calc
        |discrete B v (n+1) F xs-model a b ρ (n+1) F xs| ≤
          |discrete B v (n+1) F xs-(∑ p ∈ B, v p*model a b ρ n F ((p : ℝ)::xs))| +
          |(∑ p ∈ B, v p*model a b ρ n F ((p : ℝ)::xs))-model a b ρ (n+1) F xs| :=
            abs_sub_le _ _ _
        _ ≤ w*errorBudget n ε M w + ε*M*w^n := add_le_add hprior' hnext
        _ = errorBudget (n+1) ε M w := (errorBudget_succ n ε M w).symm
  exact aux N [] (by simp) (inWindow_nil a b)

/-- Factorial normalization leaves the coefficient 1/(n-1)!. -/
theorem errorBudget_div_factorial (n : ℕ) (ε M w : ℝ) :
    errorBudget (n+1) ε M w / ((n+1).factorial : ℝ) = ε*M*w^n/(n.factorial : ℝ) := by
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  simp only [errorBudget, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp
  ring

end WindowTensor
end Goldbach
