import TwinJacobsthal.Pass163Anchors

namespace TwinJacobsthal.Pass163
open Pass126 Pass127 Pass128 Pass129 Pass138 Pass139 Pass160 Pass161 Pass162 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000

/-- The same certified error controls the signed main term and the full
remainder, including the divisor 1. -/
structure Valid (lower : Bool) (R : Row) (t : ℕ) (z : ℝ) (w : Weight) : Prop where
  sign : if lower then SieveLower (strictSievePrimes z) w else SieveUpper (strictSievePrimes z) w
  main : (if lower then (D:ℝ)-scaledMain D z w else scaledMain D z w-D) ≤ R.cost
  norm : fullNorm z w ≤ rowScale t z*sieveV z*R.cost

private theorem Valid.enlarge {lower : Bool} {R R' : Row} {t : ℕ} {z : ℝ} {w : Weight}
    (h : Valid lower R t z w) (hz : 1 < z) (hR : R'.Encloses R) : Valid lower R' t z w := by
  have hc : (R.cost:ℝ) ≤ R'.cost := by exact_mod_cast hR.1
  exact ⟨h.sign,h.main.trans hc,h.norm.trans
    (mul_le_mul_of_nonneg_left hc (mul_nonneg (row_scale_pos hz _).le (sieveV_pos z).le))⟩

private def routed (W : ℕ → ℝ → Weight) (t : ℕ) (z : ℝ) (p : ℕ) : Weight :=
  W (twoTickChild z (2*t) p/2) p

def lowerWeights (W : ℕ → ℝ → Weight) (t : ℕ) (z : ℝ) : Weight :=
  let a := meshCut z (2*t) 32256
  primeChain a z (lowerAnchor a) (routed W t z)

def upperWeights (W : ℕ → ℝ → Weight) (t : ℕ) (z : ℝ) : Weight :=
  let a := meshCut z (2*t) 22016
  primeChain a z (upperAnchor a) (routed W t z)

private theorem routed_at {W : ℕ → ℝ → Weight} {t k p : ℕ} {z : ℝ} (hz : 1 < z)
    (ht : 0 < t) (hk : 512 ≤ k)
    (hp : p ∈ primeBin (meshCut z (2*t) (2*(k+1))) (meshCut z (2*t) (2*k))) :
    routed W t z p = W (k-512) p ∧ rowScale (k-512) p ≤ rowScale t z/(p:ℝ) := by
  have he : 2*(k+1) = 2*k+2 := by omega
  rw [he] at hp
  obtain ⟨hidx,hlevel⟩ := two_tick_child_at hz (by omega : 0 < 2*t) (by omega : 1024 ≤ 2*k)
    (by omega : (2*k)%2=0) hp
  refine ⟨by unfold routed; rw [hidx,show (2*k-1024)/2=k-512 by omega],?_⟩
  unfold rowScale
  rw [show 2*(k-512)=2*k-1024 by omega]
  have h := div_le_div_of_nonneg_right hlevel (by norm_num : (0:ℝ) ≤ 10^76)
  unfold dividedLevel at h
  convert h using 1
  ring

private theorem routed_norm {W : ℕ → ℝ → Weight} {t k p : ℕ} {z : ℝ} {R : Row} {s : Bool}
    (h : Valid s R (k-512) p (W (k-512) p))
    (hr : routed W t z p = W (k-512) p ∧ rowScale (k-512) p ≤ rowScale t z/(p:ℝ)) :
    fullNorm p (routed W t z p) ≤ rowScale t z*sieveV p/(p:ℝ)*R.cost := by
  rw [hr.1]
  refine h.norm.trans ?_
  calc
    _ ≤ (rowScale t z/(p:ℝ))*sieveV p*R.cost :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr.2 (sieveV_pos p).le) (Nat.cast_nonneg _)
    _ = _ := by ring

private theorem density_height {t last terminal : ℕ} (c : SuffixCell) :
    (9600016:ℝ) ≤ (suffixRow t last terminal c).height := by
  exact_mod_cast (le_max_left 9600016 (roundUp c.height (2*t)))

namespace Schedule
variable {T : Schedule}

private theorem lower_step {n : ℕ} {W : ℕ → ℝ → Weight}
    (h : CheckedSuffix (fun k => 2*k) (T.lowerCost n) (T.lowerHeight n) 2187 16128 30001 (T.lowerCells n))
    (hW : ∀ t, 1675 ≤ t → t < 15616 → ∀ z : ℝ, 1 < z →
      ((T.upperRow n t).height:ℝ) ≤ Real.log z → Valid false (T.upperRow n t) t z (W t z))
    {t : ℕ} (ht : 2187 ≤ t) (ht' : t < 16128) {z : ℝ} (hz : 1 < z)
    (hzlog : ((T.lowerRow n t).height:ℝ) ≤ Real.log z) :
    Valid true (T.lowerRow n t) t z (lowerWeights W t z) := by
  let N := 16128-t-1
  have hN : t+N+1=16128 := by unfold N; omega
  have he : 2*(t+(N+1))=32256 := by omega
  have hlog : 9600016 ≤ Real.log z := (density_height (T.lowerCells n t)).trans hzlog
  have hwin := window_of_two_tick_suffix hz hlog h ht hN (by omega) (by decide) 5061
    (T.lowerRow n t).cost (suffix_row_cost (by omega) (T.lowerCells n t))
  let a := meshCut z (2*t) 32256
  have ha := lower_anchor_valid hz hlog (t:=t) (by omega)
  have hchild : ∀ u<N+1, ∀ p : ℕ, p ∈ primeBin
      (meshCut z (2*t) (2*(t+(u+1)))) (meshCut z (2*t) (2*(t+u))) →
    SieveUpper (strictSievePrimes (p:ℝ)) (routed W t z p) ∧
      scaledMain D p (routed W t z p)-(D:ℝ) ≤ T.lowerCost n (t+u) ∧
      fullNorm p (routed W t z p) ≤ rowScale t z*sieveV p/(p:ℝ)*T.lowerCost n (t+u) := by
    intro u hu p hp
    let k := t+u
    have hk : t ≤ k ∧ k < 16128 := by unfold k; omega
    have hbin : p ∈ primeBin (meshCut z (2*t) (2*(k+1))) (meshCut z (2*t) (2*k)) := by
      simpa only [k,Nat.add_assoc] using hp
    have hr := routed_at (W:=W) hz (by omega) (by omega) hbin
    have hpz : 1 < (p:ℝ) := by exact_mod_cast (mem_primeBin.mp hbin).1.one_lt
    have hl := child_log_of_two_tick_suffix hz h ht (by omega) hk.1 hk.2
      (suffix_row_height (by omega) (T.lowerCells n t)) hzlog hbin
    have hv := hW (k-512) (by omega) (by omega) p hpz hl
    exact ⟨hr.1 ▸ hv.sign,hr.1 ▸ hv.main,routed_norm hv hr⟩
  have h := hwin.lower (H:=(D:ℝ)) hz (row_scale_pos hz _) (lowerAnchor a) (routed W t z)
    (by simpa only [he] using ha.1) (by simpa only [he] using ha.2.1)
    (by simpa only [he] using ha.2.2) hchild
  simp only [he] at h
  exact ⟨h.1,h.2.1,h.2.2⟩

private theorem upper_step {n : ℕ} {W : ℕ → ℝ → Weight}
    (h : CheckedSuffix (fun k => 2*k) (T.upperCost n) (T.upperHeight n) 2745 11008 600001 (T.upperCells n))
    (hW : ∀ t, 2187 ≤ t → t < 16128 → ∀ z : ℝ, 1 < z →
      ((T.lowerRow n t).height:ℝ) ≤ Real.log z → Valid true (T.lowerRow n t) t z (W t z))
    {t : ℕ} (ht : 2745 ≤ t) (ht' : t < 11008) {z : ℝ} (hz : 1 < z)
    (hzlog : ((T.upperCandidate n t).height:ℝ) ≤ Real.log z) :
    Valid false (T.upperCandidate n t) t z (upperWeights W t z) := by
  let N := 11008-t-1
  have hN : t+N+1=11008 := by unfold N; omega
  have he : 2*(t+(N+1))=22016 := by omega
  have hlog : 9600016 ≤ Real.log z := (density_height (T.upperCells n t)).trans hzlog
  have hwin := window_of_two_tick_suffix hz hlog h ht hN (by omega) (by decide) upperTerminalCost
    (T.upperCandidate n t).cost (suffix_row_cost (by omega) (T.upperCells n t))
  let a := meshCut z (2*t) 22016
  have ha := upper_anchor_valid hz hlog (t:=t) (by omega)
  have hchild : ∀ u<N+1, ∀ p : ℕ, p ∈ primeBin
      (meshCut z (2*t) (2*(t+(u+1)))) (meshCut z (2*t) (2*(t+u))) →
    SieveLower (strictSievePrimes (p:ℝ)) (routed W t z p) ∧
      (D:ℝ)-scaledMain D p (routed W t z p) ≤ T.upperCost n (t+u) ∧
      fullNorm p (routed W t z p) ≤ rowScale t z*sieveV p/(p:ℝ)*T.upperCost n (t+u) := by
    intro u hu p hp
    let k := t+u
    have hk : t ≤ k ∧ k < 11008 := by unfold k; omega
    have hbin : p ∈ primeBin (meshCut z (2*t) (2*(k+1))) (meshCut z (2*t) (2*k)) := by
      simpa only [k,Nat.add_assoc] using hp
    have hr := routed_at (W:=W) hz (by omega) (by omega) hbin
    have hpz : 1 < (p:ℝ) := by exact_mod_cast (mem_primeBin.mp hbin).1.one_lt
    have hl := child_log_of_two_tick_suffix hz h ht (by omega) hk.1 hk.2
      (suffix_row_height (by omega) (T.upperCells n t)) hzlog hbin
    have hv := hW (k-512) (by omega) (by omega) p hpz hl
    exact ⟨hr.1 ▸ hv.sign,hr.1 ▸ hv.main,routed_norm hv hr⟩
  have h := hwin.upper (H:=(D:ℝ)) hz (row_scale_pos hz _) (upperAnchor a) (routed W t z)
    (by simpa only [he] using ha.1) (by simpa only [he] using ha.2.1)
    (by simpa only [he] using ha.2.2) hchild
  simp only [he] at h
  exact ⟨h.1,h.2.1,h.2.2⟩

def weights (T : Schedule) : ℕ → ℕ → ℝ → Weight
  | 0, t, z => seedWeight t z
  | n+1, t, z =>
    if t < 2745 ∨ 11008 ≤ t then seedWeight t z
    else if T.select n t then upperWeights (lowerWeights (T.weights n)) t z
    else T.weights n t z

private theorem seed_sound {depth : ℕ} (H : T.Certified depth) {t : ℕ} (ht : 1675 ≤ t) (hu : t < 15616)
    {z : ℝ} (hz : 1 < z) (hlog : ((T.seedData t).height:ℝ) ≤ Real.log z) :
    Valid false (T.seedData t) t z (seedWeight t z) := by
  have hR := H.seed t ht hu
  have hh : ((seedRow t).height:ℝ) ≤ (T.seedData t).height := by exact_mod_cast hR.2
  obtain ⟨hs,hm,hn⟩ := seed_row_valid hz (by omega : 1025 ≤ t) hu (hh.trans hlog)
  exact Valid.enlarge ⟨hs,hm,hn⟩ hz hR

/-- Induction across all selected upper rows. Each selected step inherits
both certified analytic bounds through the lower step in the same stage. -/
theorem upper_valid {depth : ℕ} (H : T.Certified depth) {n : ℕ} (hn : n ≤ depth)
    {t : ℕ} (ht : 1675 ≤ t) (ht' : t < 15616) {z : ℝ} (hz : 1 < z)
    (hlog : ((T.upperRow n t).height:ℝ) ≤ Real.log z) :
    Valid false (T.upperRow n t) t z (T.weights n t z) := by
  induction n generalizing t z with
  | zero => simpa only [upperRow,weights,eq_self, true_or,if_true] using seed_sound H ht ht' hz hlog
  | succ n ih =>
    have hn' : n < depth := by omega
    by_cases ho : t < 2745 ∨ 11008 ≤ t
    · have he : T.upperRow (n+1) t = T.seedData t := by simp [upperRow,ho]
      rw [he] at hlog ⊢
      simpa only [weights,if_pos ho] using seed_sound H ht ht' hz hlog
    · have htL : 2745 ≤ t := by omega
      have htU : t < 11008 := by omega
      have hb := H.carry n hn' t htL htU
      by_cases hs : T.select n t = true
      · have hr : (T.upperRow (n+1) t).Encloses (T.upperCandidate n t) := by
          simpa only [upperSelected,hs,if_true] using hb
        have hheight : ((T.upperCandidate n t).height:ℝ) ≤ (T.upperRow (n+1) t).height := by exact_mod_cast hr.2
        have hL : ∀ k, 2187 ≤ k → k < 16128 → ∀ x : ℝ, 1 < x →
            ((T.lowerRow n k).height:ℝ) ≤ Real.log x →
              Valid true (T.lowerRow n k) k x (lowerWeights (T.weights n) k x) := by
          intro k hk hk' x hx hxlog
          exact lower_step (H.lower n (by omega))
            (fun k hk hk' x hx hxlog => ih (by omega) hk hk' hx hxlog) hk hk' hx hxlog
        have hU := upper_step (H.upper n hn') hL htL htU hz (hheight.trans hlog)
        simpa only [weights,if_neg ho,hs,if_true] using hU.enlarge hz hr
      · have hr : (T.upperRow (n+1) t).Encloses (T.upperRow n t) := by
          simpa only [upperSelected,if_neg hs] using hb
        have hheight : ((T.upperRow n t).height:ℝ) ≤ (T.upperRow (n+1) t).height := by exact_mod_cast hr.2
        have hU := ih (by omega) ht ht' hz (hheight.trans hlog)
        simpa only [weights,if_neg ho,if_neg hs] using hU.enlarge hz hr

theorem lower_valid {depth : ℕ} (H : T.Certified depth) {n : ℕ} (hn : n ≤ depth)
    {t : ℕ} (ht : 2187 ≤ t) (ht' : t < 16128) {z : ℝ} (hz : 1 < z)
    (hlog : ((T.lowerRow n t).height:ℝ) ≤ Real.log z) :
    Valid true (T.lowerRow n t) t z (lowerWeights (T.weights n) t z) :=
  lower_step (H.lower n hn) (fun _ hk hk' _ hx hxlog => upper_valid H hn hk hk' hx hxlog) ht ht' hz hlog

end Schedule
end
end TwinJacobsthal.Pass163
