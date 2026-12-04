import TwinJacobsthal.Pass163LocalSweep
import TwinJacobsthal.Pass162SweepSuffix

namespace TwinJacobsthal.Pass163
open Pass126 Pass127 Pass128 Pass139 Pass160 Pass162
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 14000

/-- On an increasing two-tick window, the far cut controls the analytic
height requirement at every cut. -/
theorem two_tick_window_of_end_height {z : ℝ} (hz : 1 < z) {t n : ℕ} (ht : 0 < t)
    (hguard : (600001:ℝ)*((2*(t+n+1):ℕ):ℝ) ≤ ((2*t:ℕ):ℝ)*Real.log z) :
    ∀ k ≤ n+1, Real.exp 600000+1 ≤ meshCut z (2*t) (2*(t+k)) := by
  intro k hk
  have hK : (0:ℝ) ≤ 600001 := by norm_num
  have hj : ((2*(t+k):ℕ):ℝ) ≤ ((2*(t+n+1):ℕ):ℝ) := by
    exact_mod_cast (show 2*(t+k) ≤ 2*(t+n+1) by omega)
  exact exp_cut_of_scaled_log hz (by omega) ((mul_le_mul_of_nonneg_left hj hK).trans hguard)

/-- The scaled main term and full divisor norm use the same checked
numerator with a cutoff at each mesh window's own endpoint. -/
theorem local_bounds_of_checked_suffix {z : ℝ} (hz : 1 < z) (lower : Bool)
    {cost childHeight : ℕ → ℕ} {a b endpointHeight : ℕ} {cell : ℕ → SuffixCell}
    (h : CheckedSuffix (fun k => 2*k) cost childHeight a b endpointHeight cell)
    {t n : ℕ} (ht : 0 < t) (hat : a ≤ t) (htb : t+n+1=b)
    (hguard : (600001:ℝ)*((2*b:ℕ):ℝ) ≤ ((2*t:ℕ):ℝ)*Real.log z)
    (H σ : ℝ) (hσ : 0 < σ) (terminal bound : ℕ)
    (hnum : 125001*(125000*((2*b)^2*terminal + (cell t).mass) + (cell t).first + (cell t).variation) ≤
      125000^2*(2*t)^2*bound)
    (anchor : Finset ℕ → ℚ) (child : ℕ → Finset ℕ → ℚ)
    (haMain : (if lower then H-scaledMain H (meshCut z (2*t) (2*b)) anchor
      else scaledMain H (meshCut z (2*t) (2*b)) anchor-H) ≤ terminal)
    (haNorm : fullNorm (meshCut z (2*t) (2*b)) anchor ≤ σ*sieveV (meshCut z (2*t) (2*b))*terminal)
    (hchild : ∀ k < n+1, ∀ p : ℕ, p ∈ primeBin (meshCut z (2*t) (2*(t+(k+1))))
      (meshCut z (2*t) (2*(t+k))) →
      (if lower then scaledMain H p (child p)-H else H-scaledMain H p (child p)) ≤ cost (t+k) ∧
        fullNorm p (child p) ≤ σ*sieveV p/(p:ℝ)*cost (t+k)) :
    let w := primeChain (meshCut z (2*t) (2*b)) z anchor child
    (if lower then H-scaledMain H z w else scaledMain H z w-H) ≤ bound ∧
      fullNorm z w ≤ σ*sieveV z*bound := by
  let index (k : ℕ) := 2*(t+k)
  let costAt (k : ℕ) := cost (t+k)
  have hfirst : index 0 = 2*t := by simp [index]
  have hpos (k : ℕ) (_ : k ≤ n+1) : 0 < index k := by unfold index; omega
  have hlarge : ∀ k ≤ n+1, Real.exp 600000+1 ≤ meshCut z (2*t) (index k) :=
    two_tick_window_of_end_height hz ht (by rwa [htb])
  have hstep (k : ℕ) (_ : k ≤ n) : index k ≤ index (k+1) := by unfold index; omega
  have hlast : index (n+1) = 2*b := by unfold index; rw [show t+(n+1)=b by omega]
  have hb : 5 ≤ meshCut z (2*t) (index (n+1)) := by
    linarith only [hlarge (n+1) le_rfl,Real.add_one_le_exp (600000:ℝ)]
  have hbz : meshCut z (2*t) (index (n+1)) ≤ z :=
    meshCut_le_parent hz.le (by omega) (by unfold index; omega)
  have hchecked : sweepNumerator index costAt n terminal ≤ 125000^2*(2*t)^2*bound := by
    unfold index costAt
    rwa [numerator_eq_of_checked_suffix h hat htb terminal]
  have hc := sweep_cost_le_of_numerator index costAt n terminal (2*t) bound
    (fun k hk => hpos k (by omega)) hstep hchecked
  have ht2 : 0 < ((2*t:ℕ):ℝ)^2 := sq_pos_of_pos (by exact_mod_cast (show 0 < 2*t by omega))
  have hn := full_norm_le_of_sweep_of_local_height hz (by omega : 0 < 2*t) index costAt
    hfirst hpos hlarge hstep σ hσ terminal bound anchor child hb hbz
    (by rw [hlast]; exact haNorm) (fun k hk p hp => (hchild k hk p hp).2) hchecked
  rw [hlast] at hn
  refine ⟨?_,hn⟩
  cases lower with
  | false =>
    have hm := upper_chain_cost_of_local_height hz (by omega : 0 < 2*t) index costAt
      hfirst hpos hlarge hstep H terminal anchor child hb hbz
      (by rw [hlast]; exact haMain) (fun k hk p hp => (hchild k hk p hp).1)
    have h' := le_of_mul_le_mul_left (hm.trans hc) ht2
    rwa [hlast] at h'
  | true =>
    have hm := lower_chain_cost_of_local_height hz (by omega : 0 < 2*t) index costAt
      hfirst hpos hlarge hstep H terminal anchor child hb hbz
      (by rw [hlast]; exact haMain) (fun k hk p hp => (hchild k hk p hp).1)
    have h' := le_of_mul_le_mul_left (hm.trans hc) ht2
    rwa [hlast] at h'

end
end TwinJacobsthal.Pass163
