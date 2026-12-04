import V5WeightedExtensionBase
import V5ThetaCoarse
import WeightedPrimePrefixV238

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace JacobsthalFormal.V5Transfer.Extension
open BrunTitchmarsh JacobsthalFormal.Pass18.Weighted
open scoped BigOperators
noncomputable section

theorem theta_join {ps qs : List ℕ} {a b : ℕ}
    (hp : ThetaBounded ps a) (hq : ThetaBounded qs b) : ThetaBounded (ps++qs) (a+b) := by
  simpa only [ThetaBounded,List.map_append,List.sum_append,add_mul,Nat.cast_add] using add_le_add hp hq

theorem theta_prefix_upper {M u : ℕ} {ps : List ℕ}
    (hc : PrimeListCovers 1 M ps) (hn : ps.Nodup) (h : ThetaBounded ps u) :
    supportCumulative primeThetaWeight M≤(u:ℝ)/10^24 := by
  have he := ThetaCoarse.logList_prime_prefix hc hn
  change ThetaCoarse.logList ps*10^24≤(u:ℝ) at h
  rw [he] at h
  exact (le_div_iff₀ (by norm_num)).mpr h

theorem segment_theta_sum {a len : ℕ} {ps : List ℕ}
    (ha : 2000<a) (hu : a+len≤2001^2)
    (hc : coprimePrimeSegment coprimeTrialProduct a len=ps) :
    (ps.map (fun (p:ℕ)=>Real.log (p:ℝ))).sum =
      primeThetaSummatory ((a+len-1:ℕ):ℝ)-primeThetaSummatory ((a-1:ℕ):ℝ) := by
  have hn : ps.Nodup := by
    rw [←hc]
    exact List.Pairwise.nodup (coprimePrimeSegment_sorted _ _ _)
  have he : ps.toFinset=(Finset.Ico a (a+len)).filter Nat.Prime := by
    ext p
    simp only [List.mem_toFinset,Finset.mem_filter,Finset.mem_Ico]
    rw [←hc,segment_mem_iff ha hu]
    tauto
  rw [←List.sum_toFinset _ hn,he,Finset.sum_filter]
  rw [Finset.sum_Ico_eq_sub _ (Nat.le_add_right a len)]
  simp only [primeThetaSummatory,Nat.floor_natCast,Finset.sum_filter,
    show a+len-1+1=a+len by omega,show a-1+1=a by omega]

theorem segment_theta_upper {a len u : ℕ} {ps : List ℕ}
    (ha : 2000<a) (hu : a+len≤2001^2)
    (hc : coprimePrimeSegment coprimeTrialProduct a len=ps)
    (h : ThetaBounded ps u) :
    primeThetaSummatory ((a+len-1:ℕ):ℝ)-primeThetaSummatory ((a-1:ℕ):ℝ)≤(u:ℝ)/10^24 := by
  unfold ThetaBounded at h
  rw [segment_theta_sum ha hu hc] at h
  exact (le_div_iff₀ (by norm_num)).mpr h

end
end JacobsthalFormal.V5Transfer.Extension
