import TwinJacobsthal.Pass162SweepStep
import TwinJacobsthal.Pass162SweepIndex

namespace TwinJacobsthal.Pass162
open Pass126 Pass127 Pass128 Pass139 Pass160
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

/-- The integer stored at the left edge of a verified suffix certifies
the analytic window on the two-tick grid. -/
theorem window_of_two_tick_suffix {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {cost childHeight : ℕ → ℕ} {a b endpointHeight : ℕ} {cell : ℕ → SuffixCell}
    (h : CheckedSuffix (fun k => 2*k) cost childHeight a b endpointHeight cell)
    {t n : ℕ} (hat : a ≤ t) (htb : t+n+1 = b) (hi : 2048 ≤ 2*t) (hb : 2*b ≤ 32768)
    (terminal bound : ℕ)
    (hdata : 125001*(125000*((2*b)^2*terminal + (cell t).mass) +
        (cell t).first + (cell t).variation) ≤ 125000^2*(2*t)^2*bound) :
    SweepWindow z (2*t) n (fun k => 2*(t+k)) (fun k => cost (t+k)) terminal bound := by
  have hpos (k : ℕ) : 0 < 2*(t+k) := by omega
  have hup (k : ℕ) (hk : k ≤ n+1) : 2*(t+k) ≤ 32768 := by omega
  have ha : 5 ≤ meshCut z (2*t) (2*(t+(n+1))) := by
    have hlarge := mesh_density_cutoff_large hz hlog hi (hpos (n+1)) (hup (n+1) le_rfl)
    linarith only [hlarge, Real.add_one_le_exp (600000:ℝ)]
  refine ⟨hlog,hi,by simp,(fun k _ => hpos k),hup,?_,ha,?_,?_⟩
  · intro k _
    omega
  · exact meshCut_le_parent hz.le (by omega) (by omega)
  · rw [numerator_eq_of_checked_suffix h hat htb terminal]
    exact hdata

/-- A stored suffix height discharges the log threshold for any child in a
selected bin, including the left endpoint of that half-open interval. -/
theorem child_log_of_two_tick_suffix {z : ℝ} (hz : 1 < z)
    {cost childHeight : ℕ → ℕ} {a b endpointHeight : ℕ} {cell : ℕ → SuffixCell}
    (h : CheckedSuffix (fun k => 2*k) cost childHeight a b endpointHeight cell)
    {t u : ℕ} (hat : a ≤ t) (ht : 0 < t) (htu : t ≤ u) (hub : u < b)
    {height : ℕ} (hdata : (cell t).height ≤ (2*t)*height) (hlog : (height:ℝ) ≤ Real.log z)
    {p : ℕ} (hp : p ∈ primeBin (meshCut z (2*t) (2*(u+1))) (meshCut z (2*t) (2*u))) :
    (childHeight u:ℝ) ≤ Real.log (p:ℝ) := by
  have hcell := (checked_suffix_height h hat (htu.trans hub.le)).2 u htu hub
  have hNat : 2*(u+1)*childHeight u ≤ (2*t)*height := hcell.trans hdata
  have hReal : ((2*(u+1)*childHeight u:ℕ):ℝ) ≤ ((2*t:ℕ):ℝ)*height := by exact_mod_cast hNat
  exact log_ready_at_cut hz (by omega) (by omega) (mem_primeBin.mp hp).2.1
    (hReal.trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)))

end
end TwinJacobsthal.Pass162
