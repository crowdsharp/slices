import Lib.DiscreteSeries.Bessel.RealMeasures
import New.RealPlace.CellNeighbourhood

/-! This file: the coordinates of the full function of a Bessel system are orthonormal. -/

set_option maxHeartbeats 4000000

open Matrix MeasureTheory Complex Subgroup ComplexConjugate

/-- The coordinates W_i of the full function of a Bessel system are orthonormal in L²(𝖴∖G₁): the
integral of W_i times the conjugate of W_j is δ_ij. -/
lemma BesselSystem.orthonormal {𝔰 b f} (B : BesselSystem 𝔰 b f) i j :
    ∫ y, B.W .full y i * conj (B.W .full y j) ∂besselQuotMeasure = ite (i = j) 1 0 := by
  let F : 𝔰.G₁ → EuclideanSpace ℂ B.I := B.W .full
  let μ : Measure 𝔰.G₁ := besselQuotMeasure
  let W (i j : B.I) (y : 𝔰.G₁) := F y i * conj (F y j)
  let M : Matrix B.I B.I ℂ := of fun i j => ∫ y, W i j y ∂μ
  have hb := B.tail.isBesselFunction .full
  have hInt (i j : B.I) : Integrable (W i j) μ := by
    simpa [W, F, μ, Pi.mul_def] using
      (B.tail.integrable.eval_piLp i).mul_of_top_left (hb.memLp_top.eval_piLp j).star
  have hM (s : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) : Commute M (B.rep s).1 := by
    apply Commute.symm
    apply (commute_unitary_iff_star_right_conjugate (by simp)).2
    ext i j
    refine (.trans ?_ (identDistrib_orbitMeasure_comp (measurePreserving_conj_bessel
      mem_besselU besselS_le_normalizer_besselU (mem_unitriGroup_of_mem_floorGroup (toBesselH_mem s)))
      (measurePreserving_mul_left _ (embedH s)) ?_ ?_).integral_eq)
    · let A : Matrix B.I B.I ℂ := (B.rep s).1
      have ht (l k : B.I) : Integrable (fun y => A i k * W k l y * conj (A j l)) μ :=
        ((hInt k l).const_mul _).mul_const _
      calc
        (A * M * Aᴴ) i j = ∫ y, ∑ l, ∑ k, A i k * W k l y * conj (A j l) ∂μ := by
          rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ (fun k _ => ht l k))]
          simp_rw [integral_finsetSum _ (fun k _ => ht _ k)]
          simp [Matrix.mul_apply, M, integral_mul_const, integral_const_mul, Finset.sum_mul]
        _ = ∫ y, W i j (embedH s * y) ∂μ := by
          apply integral_congr_ae
          filter_upwards with y
          change _ = (B.W .full (embedH s * y)) i * conj ((B.W .full (embedH s * y)) j)
          rw [hb.map_H]
          simp only [W, F, A, ofLp_toEuclideanCLM, Matrix.mulVec_apply_eq_sum, map_sum, map_mul,
            Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro l _
          ring
    · intro h x
      change embedH s * (h.1 * x) = (embedH s * h.1 * (embedH s)⁻¹) * (embedH s * x)
      group
    · intro h y
      change (B.W .full (h.1 * y)) i * conj ((B.W .full (h.1 * y)) j) =
        (B.W .full y) i * conj ((B.W .full y) j)
      rw [hb.map_U _ h.2]
      change (wave (simpleRootSum h.1) * F y i) * conj (wave (simpleRootSum h.1) * F y j) = _
      rw [map_mul, mul_mul_mul_comm, mul_conj']
      simp [F]
  obtain ⟨c, hc⟩ := B.irreducible M hM
  have hn : (∫ y, ‖F y‖ ^ 2 ∂μ) = (Fintype.card B.I : ℝ) := by
    apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) (by positivity)).mp
    rw [← lintegral_enorm_sq B.tail.integrable hb.memLp_top, B.tail.lintegral_sq_full_eq]
    simp
  have htrace : M.trace = (Fintype.card B.I : ℂ) := by
    simp only [M, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
    rw [← integral_finsetSum _ (fun i _ => hInt i i)]
    have hsum (y : 𝔰.G₁) : (∑ i, W i i y) = ((‖F y‖ ^ 2 : ℝ) : ℂ) := by
      simp [W, mul_conj', PiLp.norm_sq_eq_of_L2]
    simp_rw [hsum]
    rw [integral_complex_ofReal, hn]
    norm_cast
  have hc1 : c = 1 := by
    have hcTrace : (Fintype.card B.I : ℂ) * c = Fintype.card B.I := by
      simpa [Matrix.scalar_apply, trace_diagonal, nsmul_eq_mul] using (congrArg Matrix.trace hc).trans htrace
    have hcard : (Fintype.card B.I : ℂ) ≠ 0 :=
      by exact_mod_cast (Fintype.card_ne_zero (α := B.I))
    apply mul_left_cancel₀ hcard
    simpa using hcTrace
  simpa [M, W, F, μ, hc1, Matrix.scalar_apply, Matrix.diagonal_apply] using congrArg (fun A => A i j) hc.symm
