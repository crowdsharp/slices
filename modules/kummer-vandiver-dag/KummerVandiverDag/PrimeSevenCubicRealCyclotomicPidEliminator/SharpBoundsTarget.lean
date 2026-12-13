import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Positivity

import KummerVandiverDag.Specs
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace KummerVandiverDag.CubicOrderDiscriminant

open scoped BigOperators Matrix
open NumberField

private theorem subalgebra_eq_top_of_coordinates
    {A ι : Type*} [CommRing A] [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι ℤ A) (S : Subalgebra ℤ A) (v : ι → A)
    (hv : ∀ j, v j ∈ S)
    (hdet : IsUnit (Matrix.of fun i j => B.equivFun (v j) i).det) : S = ⊤ := by
  classical
  let M : Matrix ι ι ℤ := Matrix.of fun i j => B.equivFun (v j) i
  have hM := Matrix.mul_nonsing_inv M hdet
  apply top_unique
  intro z _
  let c := M⁻¹ *ᵥ (B.equivFun z)
  have h := S.toSubmodule.sum_mem (fun i (_ : i ∈ Finset.univ) =>
    S.toSubmodule.smul_mem (c i) (hv i))
  have he : (∑ i : ι, c i • v i) = z := by
    apply B.equivFun.injective
    have hvec : M *ᵥ c = B.equivFun z := by
      rw [show c = M⁻¹ *ᵥ (B.equivFun z) from rfl, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
    have hsum : B.equivFun (∑ i : ι, c i • v i) = ∑ i : ι, c i • B.equivFun (v i) := by
      rw [map_sum]
      simp only [map_smul]
    rw [hsum]
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simpa [M, Matrix.mulVec, dotProduct, mul_comm] using congrFun hvec j
  rwa [he] at h

private theorem disc_relation
    {A ι : Type*} [CommRing A] [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι ℤ A) (v : ι → A) :
    Algebra.discr ℤ v =
      (Matrix.of fun i j => B.equivFun (v j) i).det ^ 2 * Algebra.discr ℤ B := by
  classical
  let M : Matrix ι ι ℤ := Matrix.of fun i j => B.equivFun (v j) i
  have hvec : v = (fun i => B i) ᵥ* M.map (algebraMap ℤ A) := by
    funext j
    have hj := B.equivFun_symm_apply (B.equivFun (v j))
    rw [B.equivFun.symm_apply_apply] at hj
    simpa [M, Matrix.vecMul, dotProduct, Algebra.smul_def, mul_comm] using hj
  change Algebra.discr ℤ v = M.det ^ 2 * Algebra.discr ℤ B
  rw [hvec, Algebra.discr_of_matrix_vecMul]

/-- The discriminant-49 power order in a totally real cubic field is already
the full ring of integers, and its real image is a PID. -/
theorem real_image_pid_of_cubic_order_discr49 (K : Type*) [Field K] [NumberField K]
    (hdegree : Module.finrank ℚ K = 3) (hreal : InfinitePlace.nrComplexPlaces K = 0)
    (α : 𝓞 K) (hd : Algebra.discr ℤ (fun i : Fin 3 => α ^ i.val) = 49)
    (f : 𝓞 K →ₐ[ℤ] ℝ) (hf : Function.Injective f) :
    IsPrincipalIdealRing (Algebra.adjoin ℤ ({f α} : Set ℝ)) := by
  classical
  let V := NumberField.RingOfIntegers.basis K
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = 3 := by
    rw [← Module.finrank_eq_card_basis (NumberField.integralBasis K), hdegree]
  let e := Fintype.equivFinOfCardEq hcard
  let B := V.reindex e
  let v : Fin 3 → 𝓞 K := fun i => α ^ i.val
  let M : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => B.equivFun (v j) i
  have hdiscB : Algebra.discr ℤ B = discr K := by simp [B, V, Algebra.discr_reindex]
  have hr := disc_relation B v
  change Algebra.discr ℤ v = M.det ^ 2 * Algebra.discr ℤ B at hr
  rw [hdiscB] at hr
  have h49 : Algebra.discr ℤ v = 49 := hd
  rw [h49] at hr
  have hNat := congrArg Int.natAbs hr
  simp only [Int.natAbs_mul, Int.natAbs_pow] at hNat
  change 49 = M.det.natAbs ^ 2 * (discr K).natAbs at hNat
  have hMin : 3 ≤ (discr K).natAbs := by
    have h := abs_discr_gt_two (K := K) (by omega)
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast (show (3 : ℤ) ≤ ((discr K).natAbs : ℤ) by omega)
  have hUpper : M.det.natAbs ≤ 4 := by
    by_contra! h
    have h25 : 25 ≤ M.det.natAbs ^ 2 :=
      Nat.pow_le_pow_left (show 5 ≤ M.det.natAbs by omega) 2
    have h75 : 75 ≤ M.det.natAbs ^ 2 * (discr K).natAbs := Nat.mul_le_mul h25 hMin
    omega
  have hdet1 : M.det.natAbs = 1 := by
    generalize hM : M.det.natAbs = d at hUpper hNat ⊢
    interval_cases d <;> norm_num at hNat <;> omega
  have hdisc49 : (discr K).natAbs = 49 := by
    rw [hdet1] at hNat
    simpa using hNat.symm
  let S := Algebra.adjoin ℤ ({α} : Set (𝓞 K))
  have hS : S = ⊤ :=
    subalgebra_eq_top_of_coordinates B S v (fun i => pow_mem (Algebra.subset_adjoin (by simp)) _)
      (Int.isUnit_iff_natAbs_eq.mpr hdet1)
  let : IsPrincipalIdealRing (𝓞 K) :=
    NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt (K := K) (by
      rw [hdegree, hreal, Int.abs_eq_natAbs, hdisc49]
      norm_num)
  let : IsPrincipalIdealRing S := by
    rw [hS]
    exact IsPrincipalIdealRing.of_surjective (Subalgebra.topEquiv (R := ℤ) (A := 𝓞 K)).symm
      (Subalgebra.topEquiv (R := ℤ) (A := 𝓞 K)).symm.surjective
  rw [← AlgHom.map_adjoin_singleton f α]
  exact IsPrincipalIdealRing.of_surjective (S.equivMapOfInjective f hf)
    (S.equivMapOfInjective f hf).surjective

/-- Computes the actual trace matrix for the cubic power order. -/
theorem discr49_of_cubic_relation (K : Type*) [Field K] [NumberField K]
    (α : 𝓞 K) (B : Module.Basis (Fin 3) ℚ K)
    (hB : ∀ i, B i = (α : K) ^ i.val)
    (hα : (α : K)^3 + (α : K)^2 - 2*(α : K) - 1 = 0) :
    Algebra.discr ℤ (fun i : Fin 3 => α ^ i.val) = 49 := by
  let a : K := α
  let M : Matrix (Fin 3) (Fin 3) ℚ := !![0, 0, 1; 1, 0, 2; 0, 1, -1]
  have hb0 : B 0 = 1 := by simpa using hB 0
  have hb1 : B 1 = a := by simpa using hB 1
  have hb2 : B 2 = a^2 := hB 2
  have hc0 : a * B 0 = B 1 := by rw [hb0, hb1, mul_one]
  have hc1 : a * B 1 = B 2 := by rw [hb1, hb2, pow_two]
  have hc2 : a * B 2 = B 0 + 2 • B 1 - B 2 := by
    rw [hb2, hb0, hb1, nsmul_eq_mul, ← pow_succ']
    linear_combination hα
  have hmat : Algebra.leftMulMatrix B a = M := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    fin_cases j
    · change B.repr (a * B 0) i = M i 0
      rw [hc0]
      fin_cases i <;> simp [M, Module.Basis.repr_self]
    · change B.repr (a * B 1) i = M i 1
      rw [hc1]
      fin_cases i <;> simp [M, Module.Basis.repr_self]
    · change B.repr (a * B 2) i = M i 2
      rw [hc2, map_sub, map_add, map_nsmul]
      fin_cases i <;> simp [M, Module.Basis.repr_self]
  let T : Matrix (Fin 3) (Fin 3) ℚ := !![3, -1, 5; -1, 5, -4; 5, -4, 13]
  have htrace : ∀ i j : Fin 3, Matrix.trace (M ^ (i.val + j.val)) = T i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [M, T] <;> decide +kernel
  apply Int.cast_injective (α := ℚ)
  have ht : (Algebra.traceMatrix ℤ (fun i : Fin 3 => α ^ i.val)).map (Int.castRingHom ℚ) = T := by
    ext i j
    change (↑(Algebra.trace ℤ (𝓞 K) (α ^ i.val * α ^ j.val)) : ℚ) = T i j
    rw [← pow_add, Algebra.coe_trace_int]
    change Algebra.trace ℚ K (algebraMap (𝓞 K) K (α ^ (i.val + j.val))) = T i j
    rw [map_pow, Algebra.trace_eq_matrix_trace B, map_pow, show algebraMap (𝓞 K) K α = a from rfl, hmat]
    exact htrace i j
  rw [Algebra.discr_def]
  change (Int.castRingHom ℚ) _ = _
  rw [RingHom.map_det]
  change ((Algebra.traceMatrix ℤ (fun i : Fin 3 => α ^ i.val)).map (Int.castRingHom ℚ)).det = _
  rw [ht]
  decide +kernel

#print axioms discr49_of_cubic_relation

#print axioms real_image_pid_of_cubic_order_discr49

end KummerVandiverDag.CubicOrderDiscriminant

namespace KummerVandiverDag.PrimeSevenCubicRealCyclotomicPidEliminator

open Specs NumberField Polynomial
open scoped NumberField

private noncomputable def cubicZ : Polynomial ℤ := X^3 + X^2 - C 2 * X - 1
private noncomputable def cubicQ : Polynomial ℚ := X^3 + X^2 - C 2 * X - 1

private theorem cubic_map : cubicZ.map (Int.castRingHom ℚ) = cubicQ := by simp [cubicZ, cubicQ, Polynomial.C_ofNat]
private theorem cubicZ_monic : cubicZ.Monic := by unfold cubicZ; monicity!
private theorem cubicQ_degree : cubicQ.natDegree = 3 := by unfold cubicQ; compute_degree!
private theorem cubicQ_irreducible : Irreducible cubicQ := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [cubicQ_degree]
    decide
  · intro z hz
    have hzZ : aeval z cubicZ = 0 := by
      change cubicZ.eval₂ (Int.castRingHom ℚ) z = 0
      rw [← eval_map, cubic_map]
      exact hz
    obtain ⟨u, rfl, hu⟩ := exists_integer_of_is_root_of_monic cubicZ_monic hzZ
    have hu' : u ∣ (-1 : ℤ) := by simpa [cubicZ, coeff_X_pow] using hu
    have hone : u ∣ (1 : ℤ) := by simpa using (dvd_neg.mpr hu')
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hone) with rfl | rfl <;>
      norm_num [IsRoot, cubicQ] at hz

private noncomputable def angle (i : Fin 2) : ℝ := 2 * Real.pi * (i.val + 1) / 7
private noncomputable def rootAt (i : Fin 2) : ℝ := 2 * Real.cos (angle i)

private theorem angle_pos (i : Fin 2) : 0 < angle i := by unfold angle; positivity
private theorem angle_lt_pi (i : Fin 2) : angle i < Real.pi := by
  fin_cases i <;> norm_num [angle] <;> linarith [Real.pi_pos]

private theorem root_relation (i : Fin 2) :
    rootAt i ^ 3 + rootAt i ^ 2 - 2 * rootAt i - 1 = 0 := by
  let t := angle i
  have hperiod : (i.val + 1 : ℕ) * (2 * Real.pi) - 3*t = 4*t := by
    dsimp [t, angle]
    push_cast
    ring
  have hcos : Real.cos (4*t) = Real.cos (3*t) := by
    simpa only [hperiod] using Real.cos_nat_mul_two_pi_sub (3*t) (i.val+1)
  have h4 : Real.cos (4*t) = 2*(2*Real.cos t^2-1)^2-1 := by
    rw [show 4*t = 2*(2*t) by ring, Real.cos_two_mul, Real.cos_two_mul]
  have h3 := Real.cos_three_mul t
  have hmul : (2 * Real.cos t - 2) * ((2 * Real.cos t)^3 + (2 * Real.cos t)^2 -
      2*(2 * Real.cos t)-1) = 0 := by
    linear_combination 2*hcos - 2*h4 + 2*h3
  have hlt : Real.cos t < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := t) (by norm_num)
      (angle_lt_pi i).le (angle_pos i)
  exact (mul_eq_zero.mp hmul).resolve_left (by linarith)

private theorem roots_distinct : rootAt 0 ≠ rootAt 1 := by
  have hlt : angle 0 < angle 1 := by norm_num [angle]; linarith [Real.pi_pos]
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (angle_pos 0).le (angle_lt_pi 1).le hlt
  dsimp [rootAt]
  linarith

theorem p7_kummer_vandiver_pid_ok : PrimeSevenCubicRealCyclotomicPidEliminatorSpec := by
  classical
  let : Fact (Irreducible cubicQ) := ⟨cubicQ_irreducible⟩
  let K := AdjoinRoot cubicQ
  let : Field K := inferInstanceAs (Field (AdjoinRoot cubicQ))
  let pb := AdjoinRoot.powerBasis cubicQ_irreducible.ne_zero
  let : FiniteDimensional ℚ K := Module.Finite.of_basis pb.basis
  let : NumberField K := ⟨⟩
  let x : K := AdjoinRoot.root cubicQ
  have hpb : pb.dim = 3 := cubicQ_degree
  let B : Module.Basis (Fin 3) ℚ K := pb.basis.reindex (finCongr hpb)
  have hB (i : Fin 3) : B i = x ^ i.val := by
    rw [Module.Basis.reindex_apply, pb.basis_eq_pow]
    rfl
  have hd : Module.finrank ℚ K = 3 := by rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  have hx : x^3+x^2-2*x-1=0 := by
    have he := AdjoinRoot.eval₂_root cubicQ
    change cubicQ.eval₂ (AdjoinRoot.of cubicQ) x = 0 at he
    have hpoly : (X^3 + X^2 - (2 : Polynomial ℚ) * X - 1) = cubicQ := by
      simp [cubicQ, Polynomial.C_ofNat]
    have he' := (congrArg (fun P : Polynomial ℚ => P.eval₂ (AdjoinRoot.of cubicQ) x) hpoly).trans he
    simpa only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat, eval₂_one] using he'
  have hxInt : IsIntegral ℤ x := by
    refine ⟨cubicZ, cubicZ_monic, ?_⟩
    simpa [cubicZ, aeval_def] using hx
  let α : 𝓞 K := ⟨x, hxInt⟩
  let ev (i : Fin 2) : K →ₐ[ℚ] ℝ :=
    AdjoinRoot.liftAlgHom cubicQ (Algebra.ofId ℚ ℝ) (rootAt i)
      (by simpa [cubicQ] using root_relation i)
  have hev (i : Fin 2) : ev i x = rootAt i := AdjoinRoot.liftAlgHom_root .. 
  let reals (i : Fin 2) : {w : InfinitePlace K // InfinitePlace.IsReal w} :=
    InfinitePlace.mkReal ⟨Complex.ofRealHom.comp (ev i).toRingHom, by
      rw [ComplexEmbedding.isReal_iff]
      apply RingHom.ext
      intro y
      rw [ComplexEmbedding.conjugate_coe_eq]
      simp⟩
  have hinj : Function.Injective reals := by
    intro i j h
    have he := InfinitePlace.mkReal.injective h
    have he' := congrArg (fun z : {φ : K →+* ℂ // ComplexEmbedding.IsReal φ} => (z.val x).re) he
    change ev i x = ev j x at he'
    rw [hev, hev] at he'
    fin_cases i <;> fin_cases j
    · rfl
    · exact (roots_distinct he').elim
    · exact (roots_distinct he'.symm).elim
    · rfl
  have hcount : 2 ≤ InfinitePlace.nrRealPlaces K := by
    simpa [InfinitePlace.nrRealPlaces] using Fintype.card_le_of_injective reals hinj
  have hxreal : InfinitePlace.nrComplexPlaces K = 0 := by
    have h := InfinitePlace.card_add_two_mul_card_eq_rank K
    rw [hd] at h
    omega
  have hdisc := CubicOrderDiscriminant.discr49_of_cubic_relation K α B hB hx
  let φ : 𝓞 K →ₐ[ℤ] ℝ :=
    ((ev 0).restrictScalars ℤ).comp (IsScalarTower.toAlgHom ℤ (𝓞 K) K)
  have hφinj : Function.Injective φ := (ev 0).injective.comp RingOfIntegers.coe_injective
  have hφ : φ α = 2 * Real.cos (2 * Real.pi / (7 : ℝ)) := by
    change ev 0 x = _
    rw [hev]
    simp [rootAt, angle]
  intro I
  let : IsPrincipalIdealRing (Algebra.adjoin ℤ ({φ α} : Set ℝ)) :=
    CubicOrderDiscriminant.real_image_pid_of_cubic_order_discr49 K hd hxreal α hdisc φ hφinj
  have huv : IsPrincipalIdealRing (Algebra.adjoin ℤ ({2 * Real.cos (2 * Real.pi / (7 : ℝ))} : Set ℝ)) :=
    hφ ▸ inferInstanceAs (IsPrincipalIdealRing (Algebra.adjoin ℤ ({φ α} : Set ℝ)))
  exact huv.principal I

#print axioms p7_kummer_vandiver_pid_ok

end KummerVandiverDag.PrimeSevenCubicRealCyclotomicPidEliminator
