import TwinJacobsthal.Pass163ScheduleSound
import TwinJacobsthal.Pass163HalfHeightInputs

namespace TwinJacobsthal.Pass163
open Pass126 Pass127 Pass128 Pass129 Pass138 Pass139 Pass160 Pass161 Pass162 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000

/-- The same certified error controls the signed main term and the full
remainder, including the divisor 1. -/
structure HalfValid (lower : Bool) (R : Row) (t : ℕ) (z : ℝ) (w : Weight) : Prop where
  sign : if lower then SieveLower (strictSievePrimes z) w else SieveUpper (strictSievePrimes z) w
  main : (if lower then (D:ℝ)-scaledMain D z w else scaledMain D z w-D) ≤ R.cost
  norm : fullNorm z w ≤ halfScale t z*sieveV z*R.cost

private theorem HalfValid.enlarge {lower : Bool} {R R' : Row} {t : ℕ} {z : ℝ} {w : Weight}
    (h : HalfValid lower R t z w) (hz : 1 < z) (hR : R'.Encloses R) : HalfValid lower R' t z w := by
  have hc : (R.cost:ℝ) ≤ R'.cost := by exact_mod_cast hR.1
  exact ⟨h.sign,h.main.trans hc,h.norm.trans
    (mul_le_mul_of_nonneg_left hc (mul_nonneg (half_scale_pos hz _).le (sieveV_pos z).le))⟩

private def halfRouted (W : ℕ → ℝ → Weight) (t : ℕ) (z : ℝ) (p : ℕ) : Weight :=
  W (twoTickChild z (2*t) p/2) p

private theorem halfRouted_at {W : ℕ → ℝ → Weight} {t k p : ℕ} {z : ℝ} (hz : 1 < z)
    (ht : 0 < t) (hk : 512 ≤ k)
    (hp : p ∈ primeBin (meshCut z (2*t) (2*(k+1))) (meshCut z (2*t) (2*k))) :
    halfRouted W t z p = W (k-512) p ∧ halfScale (k-512) p ≤ halfScale t z/(p:ℝ) := by
  have he : 2*(k+1) = 2*k+2 := by omega
  rw [he] at hp
  obtain ⟨hidx,hlevel⟩ := two_tick_child_at hz (by omega : 0 < 2*t) (by omega : 1024 ≤ 2*k)
    (by omega : (2*k)%2=0) hp
  refine ⟨by unfold halfRouted; rw [hidx,show (2*k-1024)/2=k-512 by omega],?_⟩
  unfold halfScale
  rw [show 2*(k-512)=2*k-1024 by omega]
  have h := div_le_div_of_nonneg_right hlevel (by norm_num : (0:ℝ) ≤ 10^18)
  unfold dividedLevel at h
  convert h using 1
  ring

private theorem halfRouted_norm {W : ℕ → ℝ → Weight} {t k p : ℕ} {z : ℝ} {R : Row} {s : Bool}
    (h : HalfValid s R (k-512) p (W (k-512) p))
    (hr : halfRouted W t z p = W (k-512) p ∧ halfScale (k-512) p ≤ halfScale t z/(p:ℝ)) :
    fullNorm p (halfRouted W t z p) ≤ halfScale t z*sieveV p/(p:ℝ)*R.cost := by
  rw [hr.1]
  refine h.norm.trans ?_
  calc
    _ ≤ (halfScale t z/(p:ℝ))*sieveV p*R.cost :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr.2 (sieveV_pos p).le) (Nat.cast_nonneg _)
    _ = _ := by ring

private theorem half_density_height {t last terminal : ℕ} (c : SuffixCell) :
    (9600016:ℝ) ≤ (suffixRow t last terminal c).height := by
  exact_mod_cast (le_max_left 9600016 (roundUp c.height (2*t)))

private theorem half_child_log {z : ℝ} (hz : 1 < z)
    {cost height : ℕ → ℕ} {a b endpointHeight : ℕ} {cell : ℕ → SuffixCell}
    (h : CheckedSuffix (fun k => 2*k) cost height a b endpointHeight cell)
    {t k : ℕ} (ht : 0 < t) (ha : a ≤ t) (htk : t ≤ k) (hkb : k < b)
    {parentHeight : ℕ} (hH : (cell t).height ≤ (2*t)*parentHeight)
    (hlog : (parentHeight:ℝ)/2 ≤ Real.log z) {p : ℕ}
    (hp : p ∈ primeBin (meshCut z (2*t) (2*(k+1))) (meshCut z (2*t) (2*k))) :
    (height k:ℝ)/2 ≤ Real.log (p:ℝ) := by
  have h₁ := (checked_suffix_height h ha (htk.trans hkb.le)).2 k htk hkb
  have hnat := h₁.trans hH
  have hr : (((2*(k+1):ℕ):ℝ))*(height k:ℝ) ≤ ((2*t:ℕ):ℝ)*(parentHeight:ℝ) := by
    exact_mod_cast hnat
  have hcut := log_scale_above_mesh hz (by omega : 0 < 2*t) (by omega : 0 < 2*(k+1)) (mem_primeBin.mp hp).2.1
  have he : ((2*(k+1):ℕ):ℝ) * ((height k:ℝ)/2) ≤ ((2*t:ℕ):ℝ) * Real.log z := by
    have hm := mul_le_mul_of_nonneg_left hlog (show (0:ℝ) ≤ ((2*t:ℕ):ℝ) from Nat.cast_nonneg _)
    linarith only [hr,hm]
  exact le_of_mul_le_mul_left (he.trans hcut.2) (by positivity)

private theorem half_parent_bin {z : ℝ} (hz : 1 < z) {t n p : ℕ} (ht : 0 < t)
    (hp : p ∈ primeBin (meshCut z (2*t) (2*(t+n))) z) :
    ∃ k<n, p ∈ primeBin (meshCut z (2*t) (2*(t+(k+1)))) (meshCut z (2*t) (2*(t+k))) := by
  induction n with
  | zero =>
    have hfirst : meshCut z (2*t) (2*(t+0))=z := by
      rw [Nat.add_zero,meshCut,div_self (show ((2*t:ℕ):ℝ) ≠ 0 by exact_mod_cast (show 2*t≠0 by omega)),Real.rpow_one]
    rw [hfirst] at hp
    have h := mem_primeBin.mp hp
    exact False.elim (not_lt_of_ge h.2.1 h.2.2)
  | succ n ih =>
    have hh := mem_primeBin.mp hp
    by_cases hp₁ : meshCut z (2*t) (2*(t+n)) ≤ (p:ℝ)
    · obtain ⟨k,hk,hbin⟩ := ih (mem_primeBin.mpr ⟨hh.1,hp₁,hh.2.2⟩)
      exact ⟨k,by omega,hbin⟩
    · exact ⟨n,by omega,mem_primeBin.mpr ⟨hh.1,hh.2.1,lt_of_not_ge hp₁⟩⟩

namespace Schedule
variable {T : Schedule}

private theorem half_lower_step {n : ℕ} {W : ℕ → ℝ → Weight}
    (h : CheckedSuffix (fun k => 2*k) (T.lowerCost n) (T.lowerHeight n) 2187 16128 30001 (T.lowerCells n))
    (hW : ∀ t, 1675 ≤ t → t < 15616 → ∀ z : ℝ, 1 < z →
      ((T.upperRow n t).height:ℝ)/2 ≤ Real.log z → HalfValid false (T.upperRow n t) t z (W t z))
    {t : ℕ} (ht : 2187 ≤ t) (ht' : t < 16128) {z : ℝ} (hz : 1 < z)
    (hzlog : ((T.lowerRow n t).height:ℝ)/2 ≤ Real.log z) :
    HalfValid true (T.lowerRow n t) t z (lowerWeights W t z) := by
  let N := 16128-t-1
  have hN : t+N+1=16128 := by unfold N; omega
  have he : 2*(t+(N+1))=32256 := by omega
  have hmin : (4800008:ℝ) ≤ Real.log z := by
    have hd := half_density_height (t:=t) (last:=16128) (terminal:=5061) (T.lowerCells n t)
    change (9600016:ℝ) ≤ (T.lowerRow n t).height at hd
    linarith only [hd,hzlog]
  have hguard : (600001:ℝ)*((32256:ℕ):ℝ) ≤ ((2*t:ℕ):ℝ)*Real.log z := by
    have htR : (4374:ℝ) ≤ ((2*t:ℕ):ℝ) := by exact_mod_cast (show 4374 ≤ 2*t by omega)
    exact (by norm_num : (600001:ℝ)*((32256:ℕ):ℝ) ≤ 4374*4800008).trans
      (mul_le_mul htR hmin (by norm_num) (Nat.cast_nonneg _))
  let a := meshCut z (2*t) 32256
  have hbig := exp_cut_of_scaled_log hz (i:=2*t) (j:=32256) (by decide) hguard
  have ha := half_lower_anchor_valid hz (t:=t) hbig
  have hchild : ∀ u<N+1, ∀ p : ℕ, p ∈ primeBin
      (meshCut z (2*t) (2*(t+(u+1)))) (meshCut z (2*t) (2*(t+u))) →
    SieveUpper (strictSievePrimes (p:ℝ)) (halfRouted W t z p) ∧
      scaledMain D p (halfRouted W t z p)-(D:ℝ) ≤ T.lowerCost n (t+u) ∧
      fullNorm p (halfRouted W t z p) ≤ halfScale t z*sieveV p/(p:ℝ)*T.lowerCost n (t+u) := by
    intro u hu p hp
    let k := t+u
    have hk : t ≤ k ∧ k < 16128 := by unfold k; omega
    have hbin : p ∈ primeBin (meshCut z (2*t) (2*(k+1))) (meshCut z (2*t) (2*k)) := by
      simpa only [k,Nat.add_assoc] using hp
    have hr := halfRouted_at (W:=W) hz (by omega) (by omega) hbin
    have hpz : 1 < (p:ℝ) := by exact_mod_cast (mem_primeBin.mp hbin).1.one_lt
    have hl := half_child_log hz h (by omega) ht hk.1 hk.2
      (suffix_row_height (by omega) (T.lowerCells n t)) hzlog hbin
    have hv := hW (k-512) (by omega) (by omega) p hpz hl
    exact ⟨hr.1 ▸ hv.sign,hr.1 ▸ hv.main,halfRouted_norm hv hr⟩
  have h := local_bounds_of_checked_suffix hz true h (by omega) ht hN hguard
    (D:ℝ) (halfScale t z) (half_scale_pos hz _) 5061 (T.lowerRow n t).cost
    (suffix_row_cost (by omega) (T.lowerCells n t)) (lowerAnchor a) (halfRouted W t z)
    ha.2.1 ha.2.2 (fun u hu p hp => (hchild u hu p hp).2)
  have ha5 : 5 ≤ a := by linarith only [hbig,Real.add_one_le_exp (600000:ℝ)]
  have haz : a ≤ z := meshCut_le_parent hz.le (by omega) (by omega)
  refine ⟨primeChain_lower ha5 haz (lowerAnchor a) (halfRouted W t z) ha.1 ?_,h.1,h.2⟩
  intro p hp
  have hband : p ∈ primeBin (meshCut z (2*t) (2*(t+(N+1)))) z := by simpa only [he] using hp
  obtain ⟨u,hu,hp'⟩ := half_parent_bin hz (by omega) hband
  exact (hchild u hu p hp').1

private theorem half_upper_step {n : ℕ} {W : ℕ → ℝ → Weight}
    (h : CheckedSuffix (fun k => 2*k) (T.upperCost n) (T.upperHeight n) 2745 11008 600001 (T.upperCells n))
    (hW : ∀ t, 2187 ≤ t → t < 16128 → ∀ z : ℝ, 1 < z →
      ((T.lowerRow n t).height:ℝ)/2 ≤ Real.log z → HalfValid true (T.lowerRow n t) t z (W t z))
    {t : ℕ} (ht : 2745 ≤ t) (ht' : t < 11008) {z : ℝ} (hz : 1 < z)
    (hzlog : ((T.upperCandidate n t).height:ℝ)/2 ≤ Real.log z) :
    HalfValid false (T.upperCandidate n t) t z (upperWeights W t z) := by
  let N := 11008-t-1
  have hN : t+N+1=11008 := by unfold N; omega
  have he : 2*(t+(N+1))=22016 := by omega
  have hmin : (4800008:ℝ) ≤ Real.log z := by
    have hd := half_density_height (t:=t) (last:=11008) (terminal:=upperTerminalCost) (T.upperCells n t)
    change (9600016:ℝ) ≤ (T.upperCandidate n t).height at hd
    linarith only [hd,hzlog]
  have hguard : (600001:ℝ)*((22016:ℕ):ℝ) ≤ ((2*t:ℕ):ℝ)*Real.log z := by
    have htR : (5490:ℝ) ≤ ((2*t:ℕ):ℝ) := by exact_mod_cast (show 5490 ≤ 2*t by omega)
    exact (by norm_num : (600001:ℝ)*((22016:ℕ):ℝ) ≤ 5490*4800008).trans
      (mul_le_mul htR hmin (by norm_num) (Nat.cast_nonneg _))
  let a := meshCut z (2*t) 22016
  have hbig := exp_cut_of_scaled_log hz (i:=2*t) (j:=22016) (by decide) hguard
  have ha := half_upper_anchor_valid hz (t:=t) hbig
  have hchild : ∀ u<N+1, ∀ p : ℕ, p ∈ primeBin
      (meshCut z (2*t) (2*(t+(u+1)))) (meshCut z (2*t) (2*(t+u))) →
    SieveLower (strictSievePrimes (p:ℝ)) (halfRouted W t z p) ∧
      (D:ℝ)-scaledMain D p (halfRouted W t z p) ≤ T.upperCost n (t+u) ∧
      fullNorm p (halfRouted W t z p) ≤ halfScale t z*sieveV p/(p:ℝ)*T.upperCost n (t+u) := by
    intro u hu p hp
    let k := t+u
    have hk : t ≤ k ∧ k < 11008 := by unfold k; omega
    have hbin : p ∈ primeBin (meshCut z (2*t) (2*(k+1))) (meshCut z (2*t) (2*k)) := by
      simpa only [k,Nat.add_assoc] using hp
    have hr := halfRouted_at (W:=W) hz (by omega) (by omega) hbin
    have hpz : 1 < (p:ℝ) := by exact_mod_cast (mem_primeBin.mp hbin).1.one_lt
    have hl := half_child_log hz h (by omega) ht hk.1 hk.2
      (suffix_row_height (by omega) (T.upperCells n t)) hzlog hbin
    have hv := hW (k-512) (by omega) (by omega) p hpz hl
    exact ⟨hr.1 ▸ hv.sign,hr.1 ▸ hv.main,halfRouted_norm hv hr⟩
  have h := local_bounds_of_checked_suffix hz false h (by omega) ht hN hguard
    (D:ℝ) (halfScale t z) (half_scale_pos hz _) upperTerminalCost (T.upperCandidate n t).cost
    (suffix_row_cost (by omega) (T.upperCells n t)) (upperAnchor a) (halfRouted W t z)
    ha.2.1 ha.2.2 (fun u hu p hp => (hchild u hu p hp).2)
  have ha5 : 5 ≤ a := by linarith only [hbig,Real.add_one_le_exp (600000:ℝ)]
  have haz : a ≤ z := meshCut_le_parent hz.le (by omega) (by omega)
  refine ⟨primeChain_upper ha5 haz (upperAnchor a) (halfRouted W t z) ha.1 ?_,h.1,h.2⟩
  intro p hp
  have hband : p ∈ primeBin (meshCut z (2*t) (2*(t+(N+1)))) z := by simpa only [he] using hp
  obtain ⟨u,hu,hp'⟩ := half_parent_bin hz (by omega) hband
  exact (hchild u hu p hp').1

private theorem half_seed_sound {depth : ℕ} (H : T.Certified depth) {t : ℕ} (ht : 1675 ≤ t) (hu : t < 15616)
    {z : ℝ} (hz : 1 < z) (hlog : ((T.seedData t).height:ℝ)/2 ≤ Real.log z) :
    HalfValid false (T.seedData t) t z (seedWeight t z) := by
  have hR := H.seed t ht hu
  have hh : ((seedRow t).height:ℝ) ≤ (T.seedData t).height := by exact_mod_cast hR.2
  obtain ⟨hs,hm,hn⟩ := half_seed_row_valid hz (by omega : 1025 ≤ t) hu (by linarith only [hh,hlog])
  exact HalfValid.enlarge ⟨hs,hm,hn⟩ hz hR

/-- Induction across all selected upper rows. Each selected step inherits
both certified analytic bounds through the lower step in the same stage. -/
theorem half_upper_valid {depth : ℕ} (H : T.Certified depth) {n : ℕ} (hn : n ≤ depth)
    {t : ℕ} (ht : 1675 ≤ t) (ht' : t < 15616) {z : ℝ} (hz : 1 < z)
    (hlog : ((T.upperRow n t).height:ℝ)/2 ≤ Real.log z) :
    HalfValid false (T.upperRow n t) t z (T.weights n t z) := by
  induction n generalizing t z with
  | zero => simpa only [upperRow,weights,eq_self, true_or,if_true] using half_seed_sound H ht ht' hz hlog
  | succ n ih =>
    have hn' : n < depth := by omega
    by_cases ho : t < 2745 ∨ 11008 ≤ t
    · have he : T.upperRow (n+1) t = T.seedData t := by simp [upperRow,ho]
      rw [he] at hlog ⊢
      simpa only [weights,if_pos ho] using half_seed_sound H ht ht' hz hlog
    · have htL : 2745 ≤ t := by omega
      have htU : t < 11008 := by omega
      have hb := H.carry n hn' t htL htU
      by_cases hs : T.select n t = true
      · have hr : (T.upperRow (n+1) t).Encloses (T.upperCandidate n t) := by
          simpa only [upperSelected,hs,if_true] using hb
        have hheight : ((T.upperCandidate n t).height:ℝ) ≤ (T.upperRow (n+1) t).height := by exact_mod_cast hr.2
        have hL : ∀ k, 2187 ≤ k → k < 16128 → ∀ x : ℝ, 1 < x →
            ((T.lowerRow n k).height:ℝ)/2 ≤ Real.log x →
              HalfValid true (T.lowerRow n k) k x (lowerWeights (T.weights n) k x) := by
          intro k hk hk' x hx hxlog
          exact half_lower_step (H.lower n (by omega))
            (fun k hk hk' x hx hxlog => ih (by omega) hk hk' hx hxlog) hk hk' hx hxlog
        have hU := half_upper_step (H.upper n hn') hL htL htU hz (by linarith only [hheight,hlog])
        simpa only [weights,if_neg ho,hs,if_true] using hU.enlarge hz hr
      · have hr : (T.upperRow (n+1) t).Encloses (T.upperRow n t) := by
          simpa only [upperSelected,if_neg hs] using hb
        have hheight : ((T.upperRow n t).height:ℝ) ≤ (T.upperRow (n+1) t).height := by exact_mod_cast hr.2
        have hU := ih (by omega) ht ht' hz (by linarith only [hheight,hlog])
        simpa only [weights,if_neg ho,if_neg hs] using hU.enlarge hz hr

theorem half_lower_valid {depth : ℕ} (H : T.Certified depth) {n : ℕ} (hn : n ≤ depth)
    {t : ℕ} (ht : 2187 ≤ t) (ht' : t < 16128) {z : ℝ} (hz : 1 < z)
    (hlog : ((T.lowerRow n t).height:ℝ)/2 ≤ Real.log z) :
    HalfValid true (T.lowerRow n t) t z (lowerWeights (T.weights n) t z) :=
  half_lower_step (H.lower n hn) (fun _ hk hk' _ hx hxlog => half_upper_valid H hn hk hk' hx hxlog) ht ht' hz hlog

end Schedule
end
end TwinJacobsthal.Pass163
