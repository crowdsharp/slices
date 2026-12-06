import JacobsthalFormal.ZetaLocalZeroCountV224

/-! Differentiation of finite zero products with multiplicity. -/
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- A product rule retaining the logarithmic coefficient of each factor. -/
theorem finiteProduct_hasDerivAt_coeff {ι : Type*} (S : Finset ι)
    (f : ι → ℂ → ℂ) (l : ι → ℂ) (z : ℂ)
    (h : ∀ a ∈ S, HasDerivAt (f a) (f a z*l a) z) :
    HasDerivAt (fun w => ∏ a ∈ S, f a w) ((∏ a ∈ S, f a z)*(∑ a ∈ S, l a)) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hasDerivAt_const z (1:ℂ)
  | @insert a S ha ih =>
    have hd := (h a (Finset.mem_insert_self _ _)).mul
      (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))
    convert hd using 1
    · funext w
      exact Finset.prod_insert ha
    · rw [Finset.prod_insert ha, Finset.sum_insert ha]
      ring

/-- The logarithmic coefficient of a power counts its multiplicity. -/
theorem hasDerivAt_pow_logCoeff {f : ℂ → ℂ} {z d : ℂ}
    (hf : HasDerivAt f d z) (hz : f z ≠ 0) (n : ℕ) :
    HasDerivAt (fun w => f w^n) (f z^n*((n:ℂ)*d/f z)) z := by
  convert hf.pow n using 1
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
    field_simp <;> ring

/-- Exact logarithmic derivative of a finite product of powered analytic factors. -/
theorem finiteProduct_pow_logDerivative {ι : Type*} (S : Finset ι)
    (f : ι → ℂ → ℂ) (m : ι → ℕ) (z : ℂ)
    (hf : ∀ a ∈ S, DifferentiableAt ℂ (f a) z)
    (hn : ∀ a ∈ S, f a z ≠ 0) :
    deriv (fun w => ∏ a ∈ S, f a w^m a) z / (∏ a ∈ S, f a z^m a) =
      ∑ a ∈ S, (m a:ℂ)*deriv (f a) z/f a z := by
  have hp := finiteProduct_hasDerivAt_coeff S (fun a w => f a w^m a)
    (fun a => (m a:ℂ)*deriv (f a) z/f a z) z
    (fun a ha => hasDerivAt_pow_logCoeff (hf a ha).hasDerivAt (hn a ha) (m a))
  rw [hp.deriv]
  exact mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.mpr
    (fun a ha => pow_ne_zero _ (hn a ha)))

/-- In particular each zero contributes m/(z-a). -/
theorem finiteZeroProduct_logDerivative (S : Finset ℂ) (m : ℂ → ℕ) (z : ℂ)
    (hz : ∀ a ∈ S, z ≠ a) :
    deriv (fun w => ∏ a ∈ S, (w-a)^m a) z / (∏ a ∈ S, (z-a)^m a) =
      ∑ a ∈ S, (m a:ℂ)/(z-a) := by
  have h := finiteProduct_pow_logDerivative S (fun a w => w-a) m z
    (fun a _ => differentiableAt_id.sub_const a)
    (fun a ha => sub_ne_zero.mpr (hz a ha))
  simpa only [deriv_sub_const, deriv_id'', mul_one] using h

/-- Logarithmic derivatives add under multiplication of two nonzero factors. -/
theorem logDerivative_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z)
    (hfn : f z ≠ 0) (hgn : g z ≠ 0) :
    deriv (fun w => f w*g w) z/(f z*g z) =
      deriv f z/f z + deriv g z/g z := by
  change deriv (f * g) z / (f z * g z) = _
  rw [deriv_mul hf hg]
  field_simp <;> ring

/-- A complete finite zero factorization gives an exact partial-fraction identity. -/
theorem logDerivative_of_finite_factor {f g : ℂ → ℂ} (S : Finset ℂ) (m : ℂ → ℕ)
    (hg : Differentiable ℂ g) (he : ∀ w, f w = (∏ a ∈ S, (w-a)^m a)*g w)
    {z : ℂ} (hz : ∀ a ∈ S, z ≠ a) (hgz : g z ≠ 0) :
    deriv f z/f z = (∑ a ∈ S, (m a:ℂ)/(z-a))+deriv g z/g z := by
  have hp : Differentiable ℂ (fun w => ∏ a ∈ S, (w-a)^m a) :=
    Differentiable.fun_finsetProd (fun a _ => (differentiable_id.sub_const a).pow (m a))
  have hpn : (∏ a ∈ S, (z-a)^m a) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun a ha => pow_ne_zero _ (sub_ne_zero.mpr (hz a ha)))
  rw [show f = (fun w => (∏ a ∈ S, (w-a)^m a)*g w) from funext he]
  rw [logDerivative_mul (hp z) (hg z) hpn hgz, finiteZeroProduct_logDerivative S m z hz]

end
end JacobsthalFormal
