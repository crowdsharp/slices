import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Lagrange

set_option maxHeartbeats 400000

set_option maxHeartbeats 400000

namespace Bohr342


/-- Exact finite Fourier orthogonality for a primitive complex root. -/
theorem root_character_sum {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (k : ℤ) :
    (∑ j ∈ Finset.range N, (ζ^k)^j) = if (N:ℤ) ∣ k then (N:ℂ) else 0 := by
  classical
  by_cases hk : (N:ℤ) ∣ k
  · rw [ite_eq_left hk, (hζ.zpow_eq_one_iff_dvd k).mpr hk]
    simp
  · rw [ite_eq_right hk]
    have hne : ζ^k ≠ 1 := fun h => hk ((hζ.zpow_eq_one_iff_dvd k).mp h)
    have hp : (ζ^k)^N = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    have hzero := geom_sum_mul (ζ^k) N
    rw [hp, sub_self] at hzero
    exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hne)

end Bohr342

namespace Bohr342
theorem dvd_of_small_only_zero (N : ℕ) (x : ℤ) (h₁ : -(N:ℤ) < x) (h₂ : x < N) :
    (N:ℤ) ∣ x ↔ x = 0 := by
  constructor
  · rintro ⟨k,rfl⟩
    have hN : (0:ℤ) < N := by omega
    by_cases hk : k = 0
    · simp [hk]
    by_cases hp : 0 < k
    · have hm : (N:ℤ) * 1 ≤ (N:ℤ)*k := mul_le_mul_of_nonneg_left (by omega) hN.le
      simp only [mul_one] at hm
      omega
    · have hm : (N:ℤ)*k ≤ (N:ℤ)*(-1) := mul_le_mul_of_nonneg_left (by omega) hN.le
      simp only [mul_neg, mul_one] at hm
      omega
  · rintro rfl
    exact dvd_zero _


end Bohr342

section
open Complex
open scoped ComplexConjugate
/-- The shifted Riesz grid has nonnegative weights of mass n and differentiates each mode. -/
theorem riesz_grid (n : ℕ) (hn : 0 < n) :
    ∃ (z : ℕ → ℂ) (w : ℕ → ℝ),
      (∀ j, ‖z j‖ = 1) ∧ (∀ j, 0 ≤ w j) ∧
      (∑ j ∈ Finset.range (2*n), w j) = (n:ℝ) ∧
      ∀ k : ℤ, -(n:ℤ) ≤ k → k ≤ n →
        (∑ j ∈ Finset.range (2*n), (w j : ℂ) * (z j)^((n:ℤ)+k)) = -(k:ℂ) := by
  let N := 2*n
  have hN : N ≠ 0 := by dsimp only [N]; omega
  have hNr : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  let η := Complex.exp (2*Real.pi*Complex.I/(4*n:ℕ))
  let ζ := η^2
  have hη : IsPrimitiveRoot η (4*n) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hζ : IsPrimitiveRoot ζ N := by
    have h := hη.pow_of_dvd (show (2:ℕ) ≠ 0 by decide) (show 2 ∣ 4*n by omega)
    convert h using 1
    dsimp only [N]
    omega
  have hηN : η^N = -1 := by
    have hh : (η^N)^2 = 1 := by
      rw [← pow_mul, show N*2 = 4*n by dsimp only [N]; omega, hη.pow_eq_one]
    exact (sq_eq_one_iff.mp hh).resolve_left (hη.pow_ne_one_of_pos_of_lt hN (by dsimp only [N]; omega))
  let z (j : ℕ) := η * ζ^j
  have hzN (j : ℕ) : z j ^ N = -1 := by
    simp only [z,mul_pow,pow_right_comm ζ j N,hζ.pow_eq_one,one_pow,mul_one,hηN]
  have hzn (j : ℕ) : ‖z j‖ = 1 := by
    simp only [z,norm_mul,norm_pow,hη.norm'_eq_one (show 4*n ≠ 0 by omega),
      hζ.norm'_eq_one hN,one_pow,mul_one]
  have hz (j : ℕ) : z j ≠ 0 := by
    intro h
    have hh := hzn j
    simp only [h,norm_zero,zero_ne_one] at hh
  have hzne (j : ℕ) : z j ≠ 1 := by
    intro hj
    have h := hzN j
    rw [hj,one_pow] at h
    norm_num at h
  have hnorm (j : ℕ) : 0 < ‖1-z j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (hzne j)))
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  let w (j : ℕ) := ((n:ℝ)*‖1-z j‖^2)⁻¹
  have hw (j : ℕ) : 0 ≤ w j := inv_nonneg.mpr (mul_nonneg hnr.le (sq_nonneg _))
  let m (k : ℤ) := ∑ j ∈ Finset.range N, (w j : ℂ)*(z j)^k
  have hconj (j : ℕ) : conj (z j) = (z j)⁻¹ := by
    calc
      conj (z j) = (conj (z j)*z j)*(z j)⁻¹ := (mul_inv_cancel_right₀ (hz j) _).symm
      _ = _ := by rw [Complex.conj_mul',hzn,ofReal_one,one_pow,one_mul]
  have hnormsq (j : ℕ) : (‖1-z j‖^2:ℂ) = 2-z j-(z j)⁻¹ := by
    rw [← Complex.mul_conj' (1-z j), map_sub, map_one, hconj]
    have hj := mul_inv_cancel₀ (hz j)
    calc
      _ = 1-z j-(z j)⁻¹+z j*(z j)⁻¹ := by ring
      _ = _ := by rw [hj]; ring
  have hrec (k : ℤ) : 2*m k-m (k+1)-m (k-1) =
      (n:ℂ)⁻¹ * (∑ j ∈ Finset.range N, (z j)^k) := by
    simp only [m,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [zpow_add₀ (hz j),zpow_sub₀ (hz j),zpow_one]
    rw [div_eq_mul_inv]
    calc
      _ = (w j : ℂ)*(2-z j-(z j)⁻¹)*(z j)^k := by ring
      _ = _ := by
        rw [← hnormsq]
        have hh : (w j : ℂ)*(‖1-z j‖^2:ℂ) = (n:ℂ)⁻¹ := by
          change (↑(((n:ℝ)*‖1-z j‖^2)⁻¹):ℂ)*(‖1-z j‖^2:ℂ) = _
          push_cast
          rw [mul_inv, mul_assoc, inv_mul_cancel₀, mul_one]
          exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hnorm j).ne')
        rw [hh]
  have horth (k : ℤ) :
      (∑ j ∈ Finset.range N, (z j)^k) = η^k * (if (N:ℤ) ∣ k then (N:ℂ) else 0) := by
    classical
    rw [← Bohr342.root_character_sum hζ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [z, mul_zpow]
    congr 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm (j:ℤ), zpow_mul, zpow_natCast]
  have hzrec (k : ℕ) (hk : 0 < k) (hk' : k < N) :
      2*m k-m ((k:ℤ)+1)-m ((k:ℤ)-1) = 0 := by
    have hd : ¬ (N:ℤ) ∣ (k:ℤ) := by
      rw [Bohr342.dvd_of_small_only_zero N _ (by omega) (by omega)]
      omega
    rw [hrec,horth,ite_eq_right hd,mul_zero,mul_zero]
  let δ := m 1-m 0
  have hlinear (k : ℕ) : k ≤ N → m k = m 0+(k:ℂ)*δ := by
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one => intro _; dsimp only [δ]; ring
    | more k hk1 hk2 =>
      intro hkn
      have hh := hzrec (k+1) (by omega) (by omega)
      push_cast at hh
      rw [show (k:ℤ)+1+1 = (k+2:ℕ) by push_cast; ring,
        show (k:ℤ)+1-1 = k by ring] at hh
      rw [show (k:ℤ)+1 = (k+1:ℕ) by omega, hk1 (by omega), hk2 (by omega)] at hh
      push_cast at hh ⊢
      linear_combination -hh
  have hshift (k : ℤ) : m ((N:ℤ)+k) = -m k := by
    simp only [m,zpow_add₀ (hz _),zpow_natCast,hzN,neg_one_mul,mul_neg,Finset.sum_neg_distrib]
  have htop := hshift 0
  rw [add_zero,hlinear N le_rfl] at htop
  have hneg : m (-1) = -(m 0+((N-1:ℕ):ℂ)*δ) := by
    have hh := hshift (-1)
    rw [show (N:ℤ)+(-1) = ((N-1:ℕ):ℤ) by omega,hlinear _ (by omega)] at hh
    linear_combination hh
  have hrec0 := hrec 0
  simp only [zero_add,zero_sub,zpow_zero,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hrec0
  have hratio : (n:ℂ)⁻¹*(N:ℂ) = 2 := by
    dsimp only [N]
    push_cast
    rw [mul_comm (2:ℂ), ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
  have hOne := hlinear 1 (by omega)
  norm_num only [Nat.cast_one] at hOne
  rw [hOne, hneg, hratio] at hrec0
  rw [Nat.cast_sub (by omega : 1≤N),Nat.cast_one] at hrec0
  have hδ : δ = -1 := by linear_combination (hrec0-htop)/(-2)
  have hmass_c : m 0 = (n:ℂ) := by
    rw [hδ] at htop
    dsimp only [N] at htop
    push_cast at htop
    linear_combination htop/2
  refine ⟨z,w,hzn,hw,?_,?_⟩
  · have hh : ((∑ j ∈ Finset.range N, w j : ℝ):ℂ) = (n:ℂ) := by
      rw [Complex.ofReal_sum, ← hmass_c]
      simp only [m,zpow_zero,mul_one]
    exact_mod_cast hh
  · intro k hk hk'
    have hkn : 0≤(n:ℤ)+k := by omega
    let a : ℕ := ((n:ℤ)+k).toNat
    have ha : (a:ℤ) = (n:ℤ)+k := Int.toNat_of_nonneg hkn
    have h' : a ≤ N := by dsimp only [N] at *; omega
    change m ((n:ℤ)+k) = _
    rw [← ha,hlinear a h',hmass_c,hδ]
    have ha' : (a:ℂ) = (n:ℂ)+(k:ℂ) := by exact_mod_cast ha
    rw [ha']
    ring



private noncomputable def mirrored (u : ℂ) : ℂ := (u+u⁻¹)/2

private theorem mirrored_pow_as_modes (u : ℂ) (hu : u ≠ 0) (k : ℕ) :
    mirrored u ^ k =
      ∑ r ∈ Finset.range (k+1), ((k.choose r:ℂ)/2^k) * u^(2*(r:ℤ)-(k:ℤ)) := by
  rw [mirrored,div_pow,add_pow,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  have hu' : u^r * (u⁻¹)^(k-r:ℕ) = u^(2*(r:ℤ)-(k:ℤ)) := by
    rw [← zpow_natCast u r, ← zpow_natCast (u⁻¹) (k-r), inv_zpow,
      ← zpow_neg, ← zpow_add₀ hu]
    congr 1
    omega
  rw [← hu']
  ring

private theorem mirrored_pow_derivative_modes (v : ℂ) (hv : v ≠ 0) (k : ℕ) :
    (∑ r ∈ Finset.range (k+1),
      ((k.choose r:ℂ)/2^k)*v^(2*(r:ℤ)-(k:ℤ))*((2*(r:ℤ)-(k:ℤ):ℤ):ℂ)) =
      (k:ℂ)*mirrored v^(k-1)*((v-v⁻¹)/2) := by
  let g (t : ℂ) := v * cexp t
  let d (r : ℕ) : ℤ := 2*(r:ℤ)-(k:ℤ)
  let q (r : ℕ) : ℂ := ((k.choose r:ℂ)/2^k)*v^(d r)
  have hg : HasDerivAt g v 0 := by
    simpa only [g,exp_zero,mul_one] using ((Complex.hasDerivAt_exp 0).const_mul v)
  have hg₀ : g 0 = v := by simp only [g,exp_zero,mul_one]
  have hg' : HasDerivAt (fun t => (g t)⁻¹) (-v⁻¹) 0 := by
    have h := hg.inv (by rwa [hg₀])
    rw [hg₀] at h
    convert h using 1
    field_simp
  have hfirst : HasDerivAt (fun t => mirrored (g t)^k)
      ((k:ℂ)*mirrored v^(k-1)*((v-v⁻¹)/2)) 0 := by
    have h := ((hg.add hg').div_const 2).fun_pow k
    simpa only [mirrored, Pi.add_apply, hg₀, sub_eq_add_neg] using h
  have hder (r : ℕ) : HasDerivAt (fun t => q r * cexp ((d r : ℂ)*t)) (q r*(d r : ℂ)) 0 := by
    have hl : HasDerivAt (fun t : ℂ => (d r : ℂ)*t) (d r : ℂ) 0 := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id (0:ℂ)).const_mul (d r : ℂ)
    simpa only [mul_zero,exp_zero,one_mul] using hl.cexp.const_mul (q r)
  have hsum := HasDerivAt.fun_sum (u := Finset.range (k+1)) (fun r _ => hder r)
  have hfun (t : ℂ) : (∑ r ∈ Finset.range (k+1), q r*cexp ((d r:ℂ)*t)) = mirrored (g t)^k := by
    rw [mirrored_pow_as_modes _ (mul_ne_zero hv (Complex.exp_ne_zero _))]
    apply Finset.sum_congr rfl
    intro r _
    simp only [g,q,d,Complex.exp_int_mul,mul_zpow,mul_assoc]
  have hlast : HasDerivAt (fun t => mirrored (g t)^k)
      (∑ r ∈ Finset.range (k+1), q r * (d r:ℂ)) 0 := by
    convert hsum using 1
    funext t
    exact (hfun t).symm
  exact hlast.unique hfirst

private theorem riesz_mirrored_power {n : ℕ} {z : ℕ → ℂ} {w : ℕ → ℝ}
    (hzn : ∀ j, z j ≠ 0)
    (hmom : ∀ k : ℤ, -(n:ℤ) ≤ k → k ≤ n →
        (∑ j ∈ Finset.range (2*n), (w j : ℂ) * (z j)^((n:ℤ)+k)) = -(k:ℂ))
    (v : ℂ) (hv : v ≠ 0) (k : ℕ) (hk : k ≤ n) :
    (∑ j ∈ Finset.range (2*n), (w j : ℂ)*(z j)^n*mirrored (v*z j)^k) =
      -((k:ℂ)*mirrored v^(k-1)*((v-v⁻¹)/2)) := by
  have hj (j : ℕ) : (w j : ℂ)*(z j)^n*mirrored (v*z j)^k =
      ∑ r ∈ Finset.range (k+1),
        (((k.choose r:ℂ)/2^k)*v^(2*(r:ℤ)-(k:ℤ))) *
          ((w j : ℂ)*(z j)^((n:ℤ)+(2*(r:ℤ)-(k:ℤ)))) := by
    rw [mirrored_pow_as_modes _ (mul_ne_zero hv (hzn j)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [mul_zpow, zpow_add₀ (hzn j), zpow_natCast]
    ring
  simp only [hj]
  rw [Finset.sum_comm, ← mirrored_pow_derivative_modes v hv k, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  rw [← Finset.mul_sum, hmom _ (by omega) (by omega)]
  ring

theorem mirrored_unit_re {z : ℂ} (hz : ‖z‖ = 1) :
    mirrored z = (z.re : ℂ) := by
  have hn : z ≠ 0 := by
    intro h
    simp only [h,norm_zero,zero_ne_one] at hz
  have hstar : conj z = z⁻¹ := by
    calc
      conj z = (conj z*z)*z⁻¹ := (mul_inv_cancel_right₀ hn _).symm
      _ = _ := by rw [Complex.conj_mul',hz,ofReal_one,one_pow,one_mul]
  rw [mirrored, ← hstar, Complex.add_conj, ofReal_mul]
  norm_num

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.finite_bernstein_statement (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem finite_bernstein : finite_bernstein_statement (<value_exact>) := ... inside `namespace Bernstein342` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under be/b50-bernstein-poly-interior/ (exclude .lake/) -/


namespace Bernstein342

/-- Airtight Mathlib-bound spec for Bernstein's Interior Polynomial Inequality:
    for all `d ≥ 1` and `x ∈ (-1, 1)`, `√(1 - x²) |p'(x)| ≤ C · d · sup_{[-1,1]} |p|` (sharp `C = 1`). -/
def finite_bernstein_statement (C : ℝ) : Prop :=
  ∀ (d : ℕ) (c : Fin (d + 1) → ℝ) (M : ℝ),
    1 ≤ d → 0 ≤ M →
    (∀ x : ℝ, -1 ≤ x → x ≤ 1 → |∑ k : Fin (d + 1), c k * x ^ k.1| ≤ M) →
    ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
      Real.sqrt (1 - x ^ 2) * |∑ k : Fin d, ((k.1 : ℝ) + 1) * c k.succ * x ^ k.1| ≤
        C * (d : ℝ) * M

theorem finite_bernstein : finite_bernstein_statement (1) := by
  intro d c M hd hM hb x hx₁ hx₂
  obtain ⟨z,w,hz,hw,hmass,hmom⟩ := riesz_grid d (by omega)
  have hzn (j : ℕ) : z j ≠ 0 := by
    intro h
    have hzj := hz j
    simp only [h,norm_zero,zero_ne_one] at hzj
  let s := Real.sqrt (1-x^2)
  have hxs : 0 ≤ 1-x^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1-x by linarith) (show 0 ≤ 1+x by linarith)]
  have hs : s^2 = 1-x^2 := Real.sq_sqrt hxs
  have hsn : 0≤s := Real.sqrt_nonneg _
  let v : ℂ := (x:ℂ)+(s:ℂ)*Complex.I
  have vre : v.re = x := by simp [v,Complex.mul_re]
  have vim : v.im = s := by simp [v,Complex.mul_im]
  have hv : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg v) (by norm_num : (0:ℝ)≤1)).mp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, vre,vim,one_pow]
    nlinarith [hs]
  have hvn : v ≠ 0 := by
    intro h
    simp only [h,norm_zero,zero_ne_one] at hv
  have hvstar : conj v = v⁻¹ := by
    calc
      conj v = (conj v*v)*v⁻¹ := (mul_inv_cancel_right₀ hvn _).symm
      _ = _ := by rw [Complex.conj_mul',hv,ofReal_one,one_pow,one_mul]
  have hvim : (v-v⁻¹)/2 = (s:ℂ)*Complex.I := by
    rw [← hvstar]
    simp only [v,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  have hvmir : mirrored v = (x:ℂ) := (mirrored_unit_re hv).trans (congrArg Complex.ofReal vre)
  let f (a : ℂ) : ℂ := ∑ k : Fin (d+1), (c k : ℂ)*mirrored a^k.val
  let p' : ℝ := ∑ k : Fin d, ((k.val:ℝ)+1)*c k.succ*x^k.val
  have hsample (j : ℕ) : ‖f (v*z j)‖ ≤ M := by
    have hunit : ‖v*z j‖ = 1 := by rw [norm_mul,hv,hz,one_mul]
    have hr := Complex.re_le_norm (v*z j)
    have hl := Complex.abs_re_le_norm (v*z j)
    rw [hunit] at hr hl
    have hx : -1 ≤ (v*z j).re := (abs_le.mp hl).1
    have hfe : f (v*z j) = ((∑ k : Fin (d+1), c k * (v*z j).re^k.val : ℝ):ℂ) := by
      rw [Complex.ofReal_sum]
      simp only [f,mirrored_unit_re hunit,Complex.ofReal_mul,Complex.ofReal_pow]
    rw [hfe,Complex.norm_real,Real.norm_eq_abs]
    exact hb _ hx hr
  have hsum :
      (∑ j ∈ Finset.range (2*d), (w j : ℂ)*(z j)^d*f (v*z j)) =
        -((s:ℂ)*Complex.I)*(p':ℂ) := by
    simp only [f,Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ k : Fin (d+1), (c k:ℂ) *
            (∑ j ∈ Finset.range (2*d), (w j : ℂ)*(z j)^d*mirrored (v*z j)^k.val) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [riesz_mirrored_power hzn hmom v hvn _ (Nat.le_of_lt_succ (Fin.isLt _)),
          hvmir,hvim]
        rw [Fin.sum_univ_succ, Fin.val_zero]
        simp only [Nat.cast_zero,zero_mul,neg_zero,mul_zero,zero_add]
        rw [show (p':ℂ)=∑ k : Fin d, ((k.val:ℂ)+1)*(c k.succ:ℂ)*(x:ℂ)^k.val by
          dsimp only [p']; push_cast; rfl,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        simp only [Fin.val_succ,Nat.cast_succ,Nat.add_sub_cancel]
        ring
  have htriangle := norm_sum_le (Finset.range (2*d)) (fun j => (w j : ℂ)*(z j)^d*f (v*z j))
  rw [hsum] at htriangle
  simp only [norm_neg,norm_mul,Complex.norm_I,Complex.norm_of_nonneg hsn,mul_one,Complex.norm_real,
    Real.norm_eq_abs,norm_pow,hz,one_pow,Complex.norm_of_nonneg (hw _)] at htriangle
  have hlast : (∑ j ∈ Finset.range (2*d), w j*‖f (v*z j)‖) ≤ (d:ℝ)*M := by
    rw [← hmass,Finset.sum_mul]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hsample j) (hw j))
  have hh := htriangle.trans hlast
  simpa only [one_mul,s,p'] using hh

end Bernstein342
end


open Real Polynomial Polynomial.Chebyshev

namespace Markov342

private theorem eval_nodal_erase_derivative_nonneg {n : ℕ} {x : ℝ}
    (hside : ∀ j ∈ Finset.range (n+1), j ≠ 0 → node n j < x)
    (hW : (Lagrange.nodal (Finset.range (n+1)) (node n)).eval x ≤ 0)
    (hW' : 0 ≤ (derivative (Lagrange.nodal (Finset.range (n+1)) (node n))).eval x)
    (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
    0 ≤ (derivative (Lagrange.nodal ((Finset.range (n+1)).erase i) (node n))).eval x := by
  by_cases hi₀ : i = 0
  · subst i
    rw [Lagrange.derivative_nodal,eval_finsetSum]
    refine Finset.sum_nonneg (fun j hj => ?_)
    rw [Lagrange.eval_nodal]
    refine Finset.prod_nonneg (fun t ht => ?_)
    have ht' := Finset.mem_erase.mp (Finset.mem_of_mem_erase ht)
    exact sub_nonneg.mpr (hside t ht'.2 ht'.1).le
  · let Q := Lagrange.nodal ((Finset.range (n+1)).erase i) (node n)
    let W := Lagrange.nodal (Finset.range (n+1)) (node n)
    have heq : W = (X - C (node n i))*Q := Lagrange.nodal_eq_mul_nodal_erase hi
    have hy : 0 < x-node n i := sub_pos.mpr (hside i hi hi₀)
    change W.eval x ≤ 0 at hW
    rw [heq,eval_mul,eval_sub,eval_X,eval_C] at hW
    have hQ : Q.eval x ≤ 0 := nonpos_of_mul_nonpos_right hW hy
    change 0 ≤ (derivative W).eval x at hW'
    rw [heq,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
      eval_add,eval_mul,eval_sub,eval_X,eval_C] at hW'
    exact nonneg_of_mul_nonneg_right (by linarith) hy

private theorem eval_derivative_at_chebyshev_nodes (n : ℕ) (x : ℝ) (P : ℝ[X])
    (hPdeg : P.degree ≤ n) :
    (derivative P).eval x =
      ∑ i ∈ Finset.range (n+1), (P.eval (node n i)) *
        (Lagrange.nodalWeight (Finset.range (n+1)) (node n) i *
          (derivative (Lagrange.nodal ((Finset.range (n+1)).erase i) (node n))).eval x) := by
  let S := Finset.range (n+1)
  have hP_lt : P.degree < S.card := by
    dsimp only [S]
    rw [Finset.card_range]
    exact lt_of_le_of_lt hPdeg (by norm_cast; omega)
  have hi := Lagrange.eq_interpolate (strictAntiOn_node n).injOn hP_lt
  conv_lhs => rw [hi]
  rw [Lagrange.interpolate_apply,derivative_sum,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi,
    ← Lagrange.nodal_erase_eq_nodal_div hi,derivative_C_mul,derivative_C_mul,
    eval_mul,eval_C,eval_mul,eval_C]

private theorem derivative_bound_of_nodal_signs {n : ℕ} (x : ℝ) (P : ℝ[X]) (M : ℝ)
    (hn : 0<n) (hPdeg : P.degree ≤ n) (hx : |x| ≤ 1)
    (hP : ∀ u ∈ Set.Icc (-1) 1, |P.eval u| ≤ M) (hM : 0≤M)
    (hside : ∀ j ∈ Finset.range (n+1), j ≠ 0 → node n j < x)
    (hW : (Lagrange.nodal (Finset.range (n+1)) (node n)).eval x ≤ 0)
    (hW' : 0 ≤ (derivative (Lagrange.nodal (Finset.range (n+1)) (node n))).eval x) :
    |(derivative P).eval x| ≤ (n:ℝ)^2*M := by
  let S := Finset.range (n+1)
  let a (i : ℕ) := Lagrange.nodalWeight S (node n) i *
    (derivative (Lagrange.nodal (S.erase i) (node n))).eval x
  have hsign (i : ℕ) (hi : i ∈ S) : 0 ≤ (-1:ℝ)^i * a i := by
    have hp : 0 < (-1:ℝ)^i * Lagrange.nodalWeight S (node n) i := by
      have hnInv : ((-1:ℝ)^i)⁻¹ = (-1:ℝ)^i := by rw [← inv_pow,inv_neg_one]
      rw [Lagrange.nodalWeight,Finset.prod_inv_distrib,← hnInv,← mul_inv]
      exact inv_pos.mpr (zero_lt_prod_node_sub_node (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    dsimp only [a]
    rw [← mul_assoc]
    exact mul_nonneg hp.le (eval_nodal_erase_derivative_nonneg hside hW hW' i hi)
  have hsum : (∑ i ∈ S, |a i|) = (derivative (T ℝ n)).eval x := by
    rw [eval_derivative_at_chebyshev_nodes n x (T ℝ n) (by simp)]
    apply Finset.sum_congr rfl
    intro i hi
    change |a i| = (T ℝ n).eval (node n i)*a i
    rw [eval_T_real_node (Finset.mem_Iic.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))]
    have h := abs_of_nonneg (hsign i hi)
    simpa only [abs_mul,abs_neg_one_pow,one_mul] using h
  have hb := Finset.abs_sum_le_sum_abs (fun i => P.eval (node n i)*a i) S
  rw [eval_derivative_at_chebyshev_nodes n x P hPdeg]
  refine hb.trans ?_
  calc
    _ ≤ ∑ i ∈ S, M*|a i| := by
      simp only [abs_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hP _ node_mem_Icc) (abs_nonneg _)
    _ = M*(derivative (T ℝ n)).eval x := by rw [← Finset.mul_sum,hsum]
    _ ≤ _ := by
      have hT : |(derivative (T ℝ n)).eval x| ≤ (n:ℝ)^2 := by
        simpa [derivative_T_eval_one] using abs_iterate_derivative_T_real_le (n:ℤ) 1 hx
      rw [mul_comm ((n:ℝ)^2)]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hT) hM


private theorem nodal_eq_scaled_chebyshev {n : ℕ} (hn : 0 < n) :
    Lagrange.nodal (Finset.range (n+1)) (node n) =
      C (((n:ℝ)*2^(n-1))⁻¹) * ((X^2-1)*derivative (T ℝ (n:ℤ))) := by
  let S := Finset.range (n+1)
  let F : ℝ[X] := (X^2-1)*derivative (T ℝ (n:ℤ))
  let b : ℝ := (n:ℝ)*2^(n-1)
  have hnr : 0<(n:ℝ) := by exact_mod_cast hn
  have hb : 0 < b := mul_pos hnr (pow_pos (by norm_num) _)
  have hT' : derivative (T ℝ (n:ℤ)) = C (n:ℝ) * U ℝ ((n-1:ℕ):ℤ) := by
    rw [T_derivative_eq_U, show (n:ℤ)-1 = (n-1:ℕ) by omega]
    simp [C_eq_natCast]
  have hmono : (X^2-1:ℝ[X]).Monic := monic_X_pow_sub_one (by decide)
  have hFdeg : F.degree = (S.card:ℕ) := by
    dsimp only [F]
    rw [hT', degree_mul, show (X^2-1:ℝ[X])=X^2-C 1 by simp,
      degree_X_pow_sub_C (by decide), degree_C_mul hnr.ne', degree_U_natCast]
    dsimp only [S]
    rw [Finset.card_range,← Nat.cast_add]
    norm_cast
    omega
  have hFlc : F.leadingCoeff = b := by
    dsimp only [F]
    rw [hT',leadingCoeff_mul,leadingCoeff_mul, hmono.leadingCoeff,
      leadingCoeff_C, leadingCoeff_U_natCast, one_mul]
  have hscaleddeg : (C b⁻¹*F).degree = (S.card:ℕ) := by
    rw [degree_C_mul (inv_ne_zero hb.ne'),hFdeg]
  have hscaledlc : (C b⁻¹*F).leadingCoeff = 1 := by
    rw [leadingCoeff_mul,leadingCoeff_C,hFlc,inv_mul_cancel₀ hb.ne']
  change Lagrange.nodal S (node n) = C b⁻¹*F
  apply eq_of_degree_le_of_eval_index_eq S (strictAntiOn_node n).injOn
  · rw [Lagrange.degree_nodal]
  · rw [hscaleddeg,Lagrange.degree_nodal]
  · rw [hscaledlc, Lagrange.nodal_monic]
  · intro i hi
    rw [Lagrange.eval_nodal_at_node hi, eval_mul,eval_C]
    have hin := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    apply Eq.symm
    apply mul_eq_zero.mpr
    right
    by_cases hi₀ : i=0
    · subst i
      simp only [F, eval_mul, eval_sub,eval_pow,eval_X,eval_one,node_eq_one,one_pow,sub_self,zero_mul]
    by_cases hin' : i=n
    · subst i
      simp only [F, eval_mul, eval_sub,eval_pow,eval_X,eval_one,node_eq_neg_one hn.ne',
        neg_sq,one_pow,sub_self,zero_mul]
    have hiPos : 0 < (i:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi₀
    let u : ℝ := (i:ℝ)*π/n
    have hu₁ : 0 < u := div_pos (mul_pos hiPos pi_pos) hnr
    have hu₂ : u < π := by
      apply (div_lt_iff₀ hnr).mpr
      rw [mul_comm π]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast lt_of_le_of_ne hin hin') pi_pos
    have h := U_real_cos (n := ((n-1:ℕ):ℤ)) (θ := u)
    have hu : (((n-1:ℕ):ℝ)+1)*u = (i:ℝ)*π := by
      have hh : (((n-1:ℕ):ℝ)+1) = n := by exact_mod_cast (show n-1+1=n by omega)
      rw [hh]
      dsimp only [u]
      field_simp
    rw [Int.cast_natCast,hu,sin_nat_mul_pi] at h
    have hu0 : (U ℝ ((n-1:ℕ):ℤ)).eval (node n i) = 0 :=
      (mul_eq_zero.mp h).resolve_right (sin_pos_of_pos_of_lt_pi hu₁ hu₂).ne'
    simp only [F,hT',eval_mul,eval_C,hu0,mul_zero]


private theorem chebyshev_right_edge_bound {n : ℕ} {P : ℝ[X]} {x M : ℝ}
    (hn : 0<n) (hPdeg : P.degree ≤ n) (hM : 0≤M)
    (hP : ∀ y ∈ Set.Icc (-1) 1, |P.eval y| ≤ M)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hedge : cos (π/(2*(n:ℝ))) ≤ x) :
    |(derivative P).eval x| ≤ (n:ℝ)^2*M := by
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hnr1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  let α : ℝ := π/(2*(n:ℝ))
  have hα : 0 < α := div_pos pi_pos (by positivity)
  have hα' : α ≤ π/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(n:ℝ))).2
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith) pi_pos.le]
  have hside (j : ℕ) (hj : j ∈ Finset.range (n+1)) (hj₀ : j ≠ 0) : node n j < x := by
    let β := (j:ℝ)*π/n
    have hj₁ : 1 ≤ (j:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj₀
    have hj₂ : (j:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hβ : 0≤β := div_nonneg (mul_nonneg (by linarith) pi_pos.le) hnr.le
    have hβ' : β≤π := by
      apply (div_le_iff₀ hnr).mpr
      rw [mul_comm π]
      exact mul_le_mul_of_nonneg_right hj₂ pi_pos.le
    have hαβ : α<β := by
      have h := mul_pos (show 0 < 2*(j:ℝ)-1 by linarith) pi_pos
      dsimp only [α,β]
      apply (div_lt_div_iff₀ (show 0 < 2*(n:ℝ) by positivity) hnr).2
      nlinarith [mul_pos h hnr]
    exact (strictAntiOn_cos (show α ∈ Set.Icc 0 π from ⟨hα.le,by linarith [hα',pi_pos]⟩)
      (show β ∈ Set.Icc 0 π from ⟨hβ,hβ'⟩) hαβ).trans_le hedge
  let θ := arccos x
  have hθ : 0≤θ := arccos_nonneg _
  have hθα : θ ≤ α := by
    have h := arccos_le_arccos hedge
    rwa [arccos_cos hα.le (by linarith [pi_pos])] at h
  have hθn : (n:ℝ)*θ ≤ π/2 := by
    have h := mul_le_mul_of_nonneg_left hθα hnr.le
    have hcancel : (n:ℝ)*α = π/2 := by dsimp only [α]; field_simp
    rwa [hcancel] at h
  have hcos : cos θ = x := cos_arccos (by linarith) hx'
  have hT : 0 ≤ (T ℝ (n:ℤ)).eval x := by
    rw [← hcos,T_real_cos,Int.cast_natCast]
    exact cos_nonneg_of_mem_Icc ⟨by linarith [mul_nonneg hnr.le hθ, pi_div_two_pos], hθn⟩
  have hT' : 0 ≤ (derivative (T ℝ (n:ℤ))).eval x := by
    by_cases h : x = 1
    · rw [h,derivative_T_eval_one]
      exact sq_nonneg _
    have hθpos : 0 < θ := (arccos_pos).mpr (lt_of_le_of_ne hx' h)
    have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθpos (by linarith [hθα,hα',pi_pos])
    have hu := U_real_cos (n := (n:ℤ)-1) (θ := θ)
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_one,sub_add_cancel,hcos] at hu
    have hU : 0 ≤ (U ℝ ((n:ℤ)-1)).eval x := by
      apply nonneg_of_mul_nonneg_left _ hsin
      rw [hu]
      exact sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [hθn,pi_pos])
    rw [T_derivative_eq_U,eval_mul]
    simp only [eval_intCast,Int.cast_natCast,eval_natCast]
    exact mul_nonneg hnr.le hU
  have hW : (Lagrange.nodal (Finset.range (n+1)) (node n)).eval x ≤ 0 := by
    rw [nodal_eq_scaled_chebyshev hn,eval_mul,eval_C,eval_mul,eval_sub,eval_pow,eval_X,eval_one]
    have hxx : x^2-1≤0 := by
      nlinarith [mul_nonneg (show 0≤1-x by linarith) (show 0≤1+x by linarith)]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonpos_of_nonneg hxx hT')
  have hF :
      (derivative ((X^2-1)*derivative (T ℝ (n:ℤ)))).eval x =
        x*(derivative (T ℝ (n:ℤ))).eval x+(n:ℝ)^2*(T ℝ (n:ℤ)).eval x := by
    have h := congrArg (fun P : ℝ[X] => P.eval x)
      (one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℝ) (n:ℤ))
    simp only [eval_mul,eval_sub,eval_X,eval_pow,eval_one,eval_intCast,Int.cast_pow,
      Int.cast_natCast,eval_natCast,Function.iterate_succ_apply',Function.iterate_one, Function.iterate_zero_apply] at h
    simp only [derivative_mul,derivative_sub,derivative_one,sub_zero,derivative_X_pow,
      Nat.cast_ofNat,Nat.reduceSub,pow_one,eval_add,eval_mul,eval_sub,eval_X,eval_pow,eval_one,
      eval_natCast,eval_C]
    linear_combination -h
  have hWd : 0 ≤ (derivative (Lagrange.nodal (Finset.range (n+1)) (node n))).eval x := by
    rw [nodal_eq_scaled_chebyshev hn,derivative_C_mul,eval_mul,eval_C,hF]
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg hx hT') (mul_nonneg (sq_nonneg _) hT))
  exact derivative_bound_of_nodal_signs x P M hn hPdeg (abs_le.mpr ⟨by linarith,hx'⟩) hP hM hside hW hWd


private noncomputable def coefficient_poly {n : ℕ} (c : Fin (n+1) → ℝ) : ℝ[X] :=
  ∑ k, C (c k)*X^k.val

private theorem coefficient_poly_eval {n : ℕ} (c : Fin (n+1) → ℝ) (x : ℝ) :
    (coefficient_poly c).eval x = ∑ k, c k * x^k.val := by
  simp only [coefficient_poly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]

private theorem coefficient_poly_degree {n : ℕ} (c : Fin (n+1) → ℝ) :
    (coefficient_poly c).degree ≤ n := by
  unfold coefficient_poly
  refine (degree_sum_le _ _).trans (Finset.sup_le fun k _ => ?_)
  exact (degree_C_mul_X_pow_le _ _).trans (by exact_mod_cast Nat.le_of_lt_succ k.isLt)

private theorem coefficient_poly_deriv {n : ℕ} (c : Fin (n+1) → ℝ) (x : ℝ) :
    (derivative (coefficient_poly c)).eval x =
      ∑ k : Fin n, ((k.val:ℝ)+1)*c k.succ*x^k.val := by
  simp only [coefficient_poly,derivative_sum,derivative_C_mul,derivative_X_pow,
    eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Nat.cast_zero,mul_zero,zero_mul,zero_add,Fin.val_succ,
    Nat.cast_succ,Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem interior_sqrt_ge_inv_degree {n : ℕ} (hn : 0<n) {x : ℝ}
    (hx : 0≤x) (hx' : x ≤ cos (π/(2*(n:ℝ)))) :
    1/(n:ℝ) ≤ Real.sqrt (1-x^2) := by
  have hnr : 0<(n:ℝ) := by exact_mod_cast hn
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast hn
  let α := π/(2*(n:ℝ))
  let θ := Real.arccos x
  have hα : 0≤α := div_nonneg pi_pos.le (by positivity)
  have hα' : α ≤ π/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(n:ℝ))).mpr
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith) pi_pos.le]
  have hθ : 0≤θ := Real.arccos_nonneg _
  have hθ' : θ≤π/2 := Real.arccos_le_pi_div_two.mpr hx
  have hαθ : α≤θ := by
    have hh := arccos_le_arccos hx'
    rwa [arccos_cos hα (by linarith [hα',pi_pos])] at hh
  have hS : Real.sqrt (1-x^2) = sin θ := by
    have hx'' : x≤1 := hx'.trans (cos_le_one _)
    rw [← cos_arccos (by linarith : -1≤x) hx'', ← sin_sq,
      Real.sqrt_sq (sin_nonneg_of_nonneg_of_le_pi hθ (by linarith [hθ',pi_pos]))]
  rw [hS]
  apply le_trans _ (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hθ' hαθ)
  have hh := Real.mul_le_sin hα hα'
  have hfac : 2/π*α = 1/(n:ℝ) := by dsimp only [α]; field_simp
  rwa [hfac] at hh


theorem finite_derivative_right {d : ℕ} (c : Fin (d+1) → ℝ) (M x : ℝ)
    (hd : 1≤d) (hM : 0≤M)
    (hb : ∀ x : ℝ, -1 ≤ x → x ≤ 1 → |∑ k : Fin (d+1), c k*x^k.val| ≤ M)
    (hx : 0≤x) (hx' : x≤1) :
    |∑ k : Fin d, ((k.val:ℝ)+1)*c k.succ*x^k.val| ≤ (d:ℝ)^2*M := by
  by_cases hright : cos (π/(2*(d:ℝ))) ≤ x
  · have hP (u : ℝ) (hu : u ∈ Set.Icc (-1) 1) : |(coefficient_poly c).eval u| ≤ M := by
      rw [coefficient_poly_eval]
      exact hb u hu.1 hu.2
    have h := chebyshev_right_edge_bound (show 0<d by omega) (coefficient_poly_degree c) hM hP hx hx' hright
    rwa [coefficient_poly_deriv] at h
  · let D := ∑ k : Fin d, ((k.val:ℝ)+1)*c k.succ*x^k.val
    have hnr : (0:ℝ)<d := by exact_mod_cast hd
    have hI := interior_sqrt_ge_inv_degree (show 0<d by omega) hx (le_of_not_ge hright)
    have hB : Real.sqrt (1-x^2)*|D| ≤ (d:ℝ)*M := by
      simpa only [one_mul,D] using Bernstein342.finite_bernstein d c M hd hM hb x (by linarith) hx'
    have h := (mul_le_mul_of_nonneg_right hI (abs_nonneg D)).trans hB
    have hsmall : |D|/(d:ℝ) ≤ (d:ℝ)*M := by
      convert h using 1
      ring
    have hlarge := (div_le_iff₀ hnr).mp hsmall
    change |D| ≤ _
    nlinarith only [hlarge]

end Markov342

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ma/b50-markov-general-coeff/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for General Markov Brothers' Inequality:
    for every degree `d ≥ 1` and polynomial `p` bounded by `M` on `[-1, 1]`, `|p'(x)| ≤ C · d² · M` (sharp `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (d : ℕ) (c : Fin (d + 1) → ℝ) (M : ℝ),
    1 ≤ d → 0 ≤ M →
    (∀ x : ℝ, -1 ≤ x → x ≤ 1 → |∑ k : Fin (d + 1), c k * x ^ k.1| ≤ M) →
    ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
      |∑ k : Fin d, ((k.1 : ℝ) + 1) * c k.succ * x ^ k.1| ≤ C * (d : ℝ) ^ 2 * M

theorem target_bound : target_pred (1) := by
  intro d c M hd hM hb x hx₁ hx₂
  rw [one_mul]
  by_cases hx : 0 ≤ x
  · exact Markov342.finite_derivative_right c M x hd hM hb hx hx₂
  · let c' : Fin (d+1) → ℝ := fun k => c k*(-1)^k.val
    have hP (u : ℝ) (hu : -1≤u) (hu' : u≤1) : |∑ k : Fin (d+1), c' k*u^k.val| ≤ M := by
      have hEq : (∑ k : Fin (d+1), c' k*u^k.val) = ∑ k : Fin (d+1), c k*(-u)^k.val := by
        apply Finset.sum_congr rfl
        intro k _
        rw [show -u = (-1:ℝ)*u by ring, mul_pow]
        dsimp only [c']
        ring
      rw [hEq]
      exact hb (-u) (by linarith) (by linarith)
    have hdEq : (∑ k : Fin d, ((k.val:ℝ)+1)*c' k.succ*(-x)^k.val) =
        -(∑ k : Fin d, ((k.val:ℝ)+1)*c k.succ*x^k.val) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      have hpow : (-1:ℝ)^k.val*(-x)^k.val = x^k.val := by rw [← mul_pow,neg_one_mul,neg_neg]
      dsimp only [c']
      rw [Fin.val_succ,pow_succ]
      calc
        _ = -(((k.val:ℝ)+1)*c k.succ*((-1:ℝ)^k.val*(-x)^k.val)) := by ring
        _ = _ := by rw [hpow]
    have hh := Markov342.finite_derivative_right c' M (-x) hd hM hP (by linarith) (by linarith)
    rwa [hdEq,abs_neg] at hh

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
