import WeightedLogV238
import BrunTitchmarsh.CoprimePrimeList
import JacobsthalFormal.PrimeTailInfiniteAbelV230

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 200000
namespace JacobsthalFormal.V5Transfer.Extension
open BrunTitchmarsh JacobsthalLean JacobsthalFormal.Pass18.Weighted
open scoped BigOperators
noncomputable section

theorem segment_mem_iff {a len n : ℕ} (ha : 2000<a) (hu : a+len≤2001^2) :
    n∈coprimePrimeSegment coprimeTrialProduct a len ↔ a≤n ∧ n<a+len ∧ n.Prime := by
  simp only [coprimePrimeSegment,List.mem_filter,List.mem_range'_1,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hl,hh⟩,hc⟩
    refine ⟨hl,hh,?_⟩
    have h := coprime_small_prime_product_iff coprimeTrialPrimes_covers (by norm_num)
      (ha.trans_le hl) (hh.trans_le hu)
    rw [coprimeTrialProduct_eq] at h
    exact h.mp hc
  · rintro ⟨hl,hh,hp⟩
    refine ⟨⟨hl,hh⟩,?_⟩
    have h := coprime_small_prime_product_iff coprimeTrialPrimes_covers (by norm_num)
      (ha.trans_le hl) (hh.trans_le hu)
    rw [coprimeTrialProduct_eq] at h
    exact h.mpr hp

theorem segment_weighted_sum {a len : ℕ} {ps : List ℕ}
    (ha : 2000<a) (hu : a+len≤2001^2)
    (hc : coprimePrimeSegment coprimeTrialProduct a len=ps) :
    (ps.map primeLogTerm47).sum =
      primePowerCorrection (a+len-1)-primePowerCorrection (a-1) := by
  have hn : ps.Nodup := by
    rw [←hc]
    exact List.Pairwise.nodup (coprimePrimeSegment_sorted _ _ _)
  have he : ps.toFinset=(Finset.Ico a (a+len)).filter Nat.Prime := by
    ext p
    simp only [List.mem_toFinset,Finset.mem_filter,Finset.mem_Ico]
    rw [←hc,segment_mem_iff ha hu]
    tauto
  rw [←List.sum_toFinset _ hn,he,Finset.sum_filter]
  have hs : (∑ p ∈ Finset.Ico a (a+len), if p.Prime then primeLogTerm47 p else 0) =
      ∑ p ∈ Finset.Ico a (a+len), mertensWeightedCorrection p := rfl
  rw [hs,Finset.sum_Ico_eq_sub _ (Nat.le_add_right a len)]
  have h1 := mertensWeightedCorrection_prefix (a+len-1)
  have h2 := mertensWeightedCorrection_prefix (a-1)
  rw [show a+len-1+1=a+len by omega] at h1
  rw [show a-1+1=a by omega] at h2
  rw [h1,h2]

theorem segment_weighted_bounds {a len l u : ℕ} {ps : List ℕ}
    (ha : 2000<a) (hu : a+len≤2001^2)
    (hc : coprimePrimeSegment coprimeTrialProduct a len=ps)
    (hiv : Bounded ps l u) :
    (l:ℝ)/10^24 ≤ primePowerCorrection (a+len-1)-primePowerCorrection (a-1) ∧
      primePowerCorrection (a+len-1)-primePowerCorrection (a-1) ≤ (u:ℝ)/10^24 := by
  unfold Bounded at hiv
  rw [segment_weighted_sum ha hu hc] at hiv
  exact ⟨(div_le_iff₀ (by norm_num)).mpr hiv.1,(le_div_iff₀ (by norm_num)).mpr hiv.2⟩

/-- Upper log ticks obtained by undoing the already certified weighted quotient. -/
def thetaUpperTicks (f : ℕ → ℕ × ℕ) (ps : List ℕ) : ℕ :=
  (ps.map (fun p => (f p).2*p*(p-1))).sum

def ThetaBounded (ps : List ℕ) (u : ℕ) : Prop :=
  (ps.map (fun (p:ℕ) => Real.log (p:ℝ))).sum*10^24 ≤ (u:ℝ)

theorem theta_ticks_sound (f : ℕ → ℕ × ℕ) (ps : List ℕ)
    (hp : ∀ p∈ps,2≤p)
    (hf : ∀ p∈ps, primeLogTerm47 p*10^24≤((f p).2:ℝ)) :
    ThetaBounded ps (thetaUpperTicks f ps) := by
  have bound (p : ℕ) (h : p∈ps) : Real.log (p:ℝ)*10^24≤(((f p).2*p*(p-1):ℕ):ℝ) := by
    have hpn := hp p h
    have hp0 : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
    have hpm : 0<(p:ℝ)-1 := by
      have hp2 : (2:ℝ)≤p := by exact_mod_cast hpn
      linarith
    have hs := mul_le_mul_of_nonneg_right (hf p h) (mul_nonneg hp0.le hpm.le)
    have he : primeLogTerm47 p*10^24*((p:ℝ)*((p:ℝ)-1))=Real.log (p:ℝ)*10^24 := by
      unfold primeLogTerm47;field_simp [hp0.ne',hpm.ne'] <;> ring
    rw [he] at hs
    simpa only [Nat.cast_mul,Nat.cast_sub (by omega : 1≤p),Nat.cast_one,mul_assoc] using hs
  have aux (qs : List ℕ) (h : ∀ p∈qs,Real.log (p:ℝ)*10^24≤(((f p).2*p*(p-1):ℕ):ℝ)) :
      ThetaBounded qs (thetaUpperTicks f qs) := by
    induction qs with
    | nil => simp [ThetaBounded,thetaUpperTicks]
    | cons p qs ih =>
      have hh := ih (fun q hq=>h q (List.mem_cons_of_mem _ hq))
      have ht := h p List.mem_cons_self
      simp only [ThetaBounded,thetaUpperTicks,List.map_cons,List.sum_cons,add_mul,Nat.cast_add] at *
      linarith
  exact aux ps bound

theorem theta_checked_anchor {ps : List ℕ} {a al au u : ℕ} (ha : 2≤a)
    (hc : (sharpLogPosNat a).any (fun v=>decide (al≤v.lo ∧ v.hi≤au))=true)
    (hm : ps.all (fun p=>decide (a≤p ∧ p≤2*a))=true)
    (he : thetaUpperTicks (anchored a al au) ps=u) : ThetaBounded ps u := by
  rw [←he]
  apply theta_ticks_sound
  · intro p hp
    exact ha.trans (of_decide_eq_true (List.all_eq_true.mp hm p hp)).1
  · intro p hp
    have hpm := of_decide_eq_true (List.all_eq_true.mp hm p hp)
    have hs := checked_anchor (ps:=[p]) ha hc
      (by simpa using hpm) (show total (anchored a al au) [p]=
        ((anchored a al au p).1,(anchored a al au p).2) by simp [total])
    simpa only [Bounded,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using hs.2

theorem theta_checked_direct {ps : List ℕ} {u : ℕ}
    (hm : ps.all (fun p=>decide (2≤p) && (sharpLogPosNat p).isSome)=true)
    (he : thetaUpperTicks direct ps=u) : ThetaBounded ps u := by
  rw [←he]
  apply theta_ticks_sound
  · intro p hp
    have h := List.all_eq_true.mp hm p hp
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1
  · intro p hp
    have h := List.all_eq_true.mp hm p hp
    have hs := checked_direct (ps:=[p]) (by simpa using h)
      (show total direct [p]=((direct p).1,(direct p).2) by simp [total])
    simpa only [Bounded,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using hs.2

end
end JacobsthalFormal.V5Transfer.Extension
