import TwinJacobsthal.Pass160WeightedMesh
import TwinJacobsthal.Pass155EndpointDensity

namespace TwinJacobsthal.Pass163
open Pass126 Pass127 Pass155 Pass160
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000

/-- Charge each jump of the Abel sum at the error allowance of its own cut. -/
def endpointVariation (w ε : ℕ → ℝ) (n : ℕ) : ℝ :=
  |w 0| * ε 0 + |w n| * ε (n+1) +
    ∑ k ∈ Finset.range n, |w (k+1)-w k| * ε (k+1)

theorem abel_error_at_each_cut (w e ε : ℕ → ℝ) (n : ℕ)
    (he : ∀ k ≤ n+1, |e k| ≤ ε k) :
    |∑ k ∈ Finset.range (n+1), w k*(e (k+1)-e k)| ≤ endpointVariation w ε n := by
  rw [finite_abel_identity]
  have hsum : |∑ k ∈ Finset.range n, (w k-w (k+1))*e (k+1)| ≤
      ∑ k ∈ Finset.range n, |w (k+1)-w k| * ε (k+1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro k hk
    rw [abs_mul,abs_sub_comm (w k)]
    exact mul_le_mul_of_nonneg_left (he (k+1) (by have := Finset.mem_range.mp hk; omega)) (abs_nonneg _)
  have hi := mul_le_mul_of_nonneg_left (he 0 (by omega)) (abs_nonneg (w 0))
  have hf := mul_le_mul_of_nonneg_left (he (n+1) le_rfl) (abs_nonneg (w n))
  have hd : |w n*e (n+1)-w 0*e 0| ≤ |w n*e (n+1)| + |w 0*e 0| := by
    simpa using abs_sub_le (w n*e (n+1)) 0 (w 0*e 0)
  have h := (abs_add_le (w n*e (n+1)-w 0*e 0) _).trans (add_le_add hd hsum)
  rw [abs_mul (w n),abs_mul (w 0)] at h
  unfold endpointVariation
  linarith only [h,hi,hf]

theorem weighted_prime_bins_at_each_cut (w cut ε : ℕ → ℝ) (n : ℕ) (c : ℝ)
    (hcut : ∀ k ≤ n, cut (k+1) ≤ cut k)
    (herr : ∀ k ≤ n+1, |2*primeReciprocalSum (cut k)-2*Real.log (Real.log (cut k))-c| ≤ ε k) :
    |(∑ k ∈ Finset.range (n+1), w k*primeBinMass (cut (k+1)) (cut k)) -
      (∑ k ∈ Finset.range (n+1), w k*(2*(Real.log (Real.log (cut k))-
        Real.log (Real.log (cut (k+1))))))| ≤ endpointVariation w ε n := by
  let e (k : ℕ) := -(2*primeReciprocalSum (cut k)-2*Real.log (Real.log (cut k))-c)
  have h := abel_error_at_each_cut w e ε n (by intro k hk; simpa only [e,abs_neg] using herr k hk)
  rw [← Finset.sum_sub_distrib]
  convert h using 2
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
  rw [primeBinMass_eq_difference (hcut k hkn)]
  unfold e
  ring

/-- A log-height bound at a cut gives its individual reciprocal-prime error. -/
theorem reciprocal_error_at_cut_log {x L : ℝ} (hx : 0 < x) (hL : 101 ≤ L) (hl : L ≤ Real.log x) :
    |2*primeReciprocalSum x-2*Real.log (Real.log x)-
      2*Pass100Replay.primeReciprocalSeriesConstant| ≤ (208/125)/(L-1) := by
  have he := (Real.le_log_iff_exp_le hx).mp hl
  have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1:ℝ)) (Real.exp_pos (L-1)).le
  rw [← Real.exp_add,sub_add_cancel] at hmul
  have hpos := Real.one_le_exp (show 0 ≤ L-1 by linarith)
  have h := reciprocal_error_after (L:=L-1) (by linarith) (show Real.exp (L-1)+1 ≤ x by
    linarith only [he,hmul,hpos])
  convert h using 1
  unfold Pass100Replay.primeReciprocalError
  congr 1
  ring

theorem mesh_weighted_at_each_cut {z : ℝ} (hz : 1 < z) {i n : ℕ} (hi : 0 < i)
    (index : ℕ → ℕ) (hpos : ∀ k ≤ n+1, 0 < index k)
    (hstep : ∀ k ≤ n, index k ≤ index (k+1)) (w L : ℕ → ℝ)
    (hw : ∀ k ≤ n, 0 ≤ w k)
    (hL : ∀ k ≤ n+1, 101 ≤ L k ∧ L k ≤ Real.log (meshCut z i (index k))) :
    (∑ k ∈ Finset.range (n+1), w k*primeBinMass (meshCut z i (index (k+1))) (meshCut z i (index k))) ≤
      (∑ k ∈ Finset.range (n+1), w k*(2*((index (k+1):ℝ)/index k-1))) +
        endpointVariation w (fun k => (208/125)/(L k-1)) n := by
  have h := weighted_prime_bins_at_each_cut w (fun k => meshCut z i (index k))
    (fun k => (208/125)/(L k-1)) n (2*Pass100Replay.primeReciprocalSeriesConstant)
    (fun k hk => meshCut_antitone hz.le i (hpos k (by omega)) (hstep k hk))
    (fun k hk => reciprocal_error_at_cut_log (meshCut_pos (by linarith) i (index k))
      (hL k hk).1 (hL k hk).2)
  have hfit : (∑ k ∈ Finset.range (n+1), w k*(2*(Real.log (Real.log (meshCut z i (index k)))-
          Real.log (Real.log (meshCut z i (index (k+1))))))) ≤
        ∑ k ∈ Finset.range (n+1), w k*(2*((index (k+1):ℝ)/index k-1)) := by
    apply Finset.sum_le_sum
    intro k hk
    have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mesh_log_bounds hz hi (hpos k (by omega)) (hstep k hkn)).2 (by norm_num)) (hw k hkn)
  have herror := (abs_le.mp h).2
  dsimp only at herror
  linarith only [herror,hfit]

/-- The density charge for a bin uses the parent's and the cut's separate
log-height bounds. -/
theorem mesh_density_at_each_cut {z x Lx Lz K : ℝ} (hz : 1 < z) {i j : ℕ}
    (hi : 0 < i) (hj : 0 < j) (hcut : meshCut z i j ≤ x)
    (hx : Lx ≤ Real.log (meshCut z i j)) (hLx : 6000 ≤ Lx)
    (hzlog : Lz ≤ Real.log z) (hLz : 6000 ≤ Lz)
    (hK : endpointMultiplier Lx Lz ≤ K) :
    (i:ℝ)^2*(sieveV x/sieveV z) ≤ K*(j:ℝ)^2 := by
  have hx0 := (meshCut_pos (by linarith : 0 < z) i j).trans_le hcut
  have hlog := log_scale_above_mesh hz hi hj hcut
  have hxlog := hx.trans (Real.log_le_log (meshCut_pos (by linarith : 0 < z) i j) hcut)
  have hr := (density_ratio_at_endpoints hLx hLz hx0 (by linarith) hxlog hzlog).trans
    (mul_le_mul_of_nonneg_right hK (sq_nonneg _))
  have hK0 : 0 ≤ K := by
    by_contra hn
    have hneg := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn) (sq_nonneg (Real.log z/Real.log x))
    exact (not_lt_of_ge (hr.trans hneg)) (div_pos (sieveV_pos x) (sieveV_pos z))
  have hi0 : 0 ≤ (i:ℝ) := Nat.cast_nonneg i
  have hs := pow_le_pow_left₀ (mul_nonneg hi0 (Real.log_pos hz).le) hlog.2 2
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hlog.1)
  calc
    _ ≤ (((i:ℝ)^2)*(K*(Real.log z/Real.log x)^2))*(Real.log x)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (sq_nonneg _)) (sq_nonneg _)
    _ = K*((i:ℝ)*Real.log z)^2 := by field_simp [hlog.1.ne']; ring
    _ ≤ K*((j:ℝ)*Real.log x)^2 := mul_le_mul_of_nonneg_left hs hK0
    _ = _ := by ring

end
end TwinJacobsthal.Pass163
