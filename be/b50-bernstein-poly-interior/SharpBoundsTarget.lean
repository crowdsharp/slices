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
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under be/b50-bernstein-poly-interior/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Bernstein's Interior Polynomial Inequality:
    for all `d ≥ 1` and `x ∈ (-1, 1)`, `√(1 - x²) |p'(x)| ≤ C · d · sup_{[-1,1]} |p|` (sharp `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (d : ℕ) (c : Fin (d + 1) → ℝ) (M : ℝ),
    1 ≤ d → 0 ≤ M →
    (∀ x : ℝ, -1 ≤ x → x ≤ 1 → |∑ k : Fin (d + 1), c k * x ^ k.1| ≤ M) →
    ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
      Real.sqrt (1 - x ^ 2) * |∑ k : Fin d, ((k.1 : ℝ) + 1) * c k.succ * x ^ k.1| ≤
        C * (d : ℝ) * M

theorem target_bound : target_pred (1) := by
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

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
