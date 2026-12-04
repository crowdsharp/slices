import TwinJacobsthal.Pass164HeightBudget

namespace TwinJacobsthal.Pass164
open Pass126 Pass127 Pass128 Pass129 Pass138 Pass139 Pass160 Pass161 Pass162 Pass163 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000

private theorem enlarge {lower : Bool} {R R' : Row} {t : ℕ} {z : ℝ} {w : Weight}
    (h : HalfValid lower R t z w) (hz : 1 < z) (hR : R.cost ≤ R'.cost) : HalfValid lower R' t z w := by
  have hc : (R.cost:ℝ) ≤ R'.cost := by exact_mod_cast hR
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

private theorem end_guard {z : ℝ} {t b budget : ℕ}
    (hb : b*600001 ≤ budget) (hlog : (budget:ℝ) ≤ (t:ℝ)*Real.log z) :
    (600001:ℝ)*((2*b:ℕ):ℝ) ≤ ((2*t:ℕ):ℝ)*Real.log z := by
  have h : (b:ℝ)*600001 ≤ (budget:ℝ) := by exact_mod_cast hb
  push_cast
  linarith only [h,hlog]

private theorem child_guard {z : ℝ} (hz : 1 < z)
    {t k p parent child : ℕ} (ht : 0 < t) (hk : 512 < k)
    (hb : (k+1)*child ≤ (k-512)*parent)
    (hlog : (parent:ℝ) ≤ (t:ℝ)*Real.log z)
    (hp : p ∈ primeBin (meshCut z (2*t) (2*(k+1))) (meshCut z (2*t) (2*k))) :
    (child:ℝ) ≤ ((k-512:ℕ):ℝ)*Real.log (p:ℝ) := by
  have hbR : ((k+1:ℕ):ℝ)*(child:ℝ) ≤ ((k-512:ℕ):ℝ)*(parent:ℝ) := by exact_mod_cast hb
  have hmesh := (log_scale_above_mesh hz (by omega : 0 < 2*t) (by omega : 0 < 2*(k+1))
    (mem_primeBin.mp hp).2.1).2
  have hc : (t:ℝ)*Real.log z ≤ ((k+1:ℕ):ℝ)*Real.log (p:ℝ) := by
    push_cast at hmesh ⊢
    linarith only [hmesh]
  refine le_of_mul_le_mul_left ?_ (show 0 < ((k+1:ℕ):ℝ) by positivity)
  calc
    _ ≤ ((k-512:ℕ):ℝ)*(parent:ℝ) := hbR
    _ ≤ ((k-512:ℕ):ℝ)*(((k+1:ℕ):ℝ)*Real.log (p:ℝ)) :=
      mul_le_mul_of_nonneg_left (hlog.trans hc) (Nat.cast_nonneg _)
    _ = _ := by ring

private theorem half_parent_bin {z : ℝ} {t n p : ℕ} (ht : 0 < t)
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

private theorem lower_step {n : ℕ} {W : ℕ → ℝ → Weight}
    (h : CheckedSuffix (fun k => 2*k) (T.lowerCost n) (T.lowerHeight n) 2187 16128 30001 (T.lowerCells n))
    (hW : ∀ t, 1675 ≤ t → t < 15616 → ∀ z : ℝ, 1 < z →
      (upperBudgetAt n t:ℝ) ≤ (t:ℝ)*Real.log z → HalfValid false (T.upperRow n t) t z (W t z))
    {t : ℕ} (ht : 2187 ≤ t) (ht' : t < 16128) {z : ℝ} (hz : 1 < z)
    (hzlog : (lowerBudget n:ℝ) ≤ (t:ℝ)*Real.log z) :
    HalfValid true (T.lowerRow n t) t z (lowerWeights W t z) := by
  let N := 16128-t-1
  have hN : t+N+1=16128 := by unfold N; omega
  have he : 2*(t+(N+1))=32256 := by omega
  have hguard := end_guard (lower_endpoint_le n) hzlog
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
    have hl := child_guard hz (by omega) (by omega) (lower_child_le n (by omega) (by omega)) hzlog hbin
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
  obtain ⟨u,hu,hp'⟩ := half_parent_bin (by omega) hband
  exact (hchild u hu p hp').1

private theorem upper_step {n : ℕ} {W : ℕ → ℝ → Weight}
    (h : CheckedSuffix (fun k => 2*k) (T.upperCost n) (T.upperHeight n) 2745 11008 600001 (T.upperCells n))
    (hW : ∀ t : ℕ, 2187 ≤ t → t < 16128 → ∀ z : ℝ, 1 < z →
      (lowerBudget n:ℝ) ≤ (t:ℝ)*Real.log z → HalfValid true (T.lowerRow n t) t z (W t z))
    {t : ℕ} (hstart : firstActive (n+1) ≤ t) (ht' : t < 11008) {z : ℝ} (hz : 1 < z)
    (hzlog : (upperBudget (n+1):ℝ) ≤ (t:ℝ)*Real.log z) :
    HalfValid false (T.upperCandidate n t) t z (upperWeights W t z) := by
  have ht : 2745 ≤ t := (first_active_ge (n+1)).trans hstart
  let N := 11008-t-1
  have hN : t+N+1=11008 := by unfold N; omega
  have he : 2*(t+(N+1))=22016 := by omega
  have hguard := end_guard (upper_endpoint_le (n+1)) hzlog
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
    have hl := child_guard hz (by omega) (by omega) (upper_child_le n (hstart.trans hk.1)) hzlog hbin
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
  obtain ⟨u,hu,hp'⟩ := half_parent_bin (by omega) hband
  exact (hchild u hu p hp').1

private theorem seed_sound {depth : ℕ} (H : T.Certified depth) {n t : ℕ}
    (ht : 1675 ≤ t) (hu : t < 15616)
    {z : ℝ} (hz : 1 < z) (hlog : (upperBudgetAt n t:ℝ) ≤ (t:ℝ)*Real.log z) :
    HalfValid false (T.seedData t) t z (seedWeight t z) := by
  have htR : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have h : (t:ℝ)*(seedHeight t:ℝ) ≤ (upperBudgetAt n t:ℝ) := by
    exact_mod_cast (upper_seed_le n t)
  have hseed := seed_valid hz ht hu (le_of_mul_le_mul_left (h.trans hlog) htR)
  exact enlarge hseed hz (H.seed t ht hu).1

/-- The weighted log budget transfers through each selected pair and
each carry of the existing certified schedule. -/
theorem upper_valid {depth : ℕ} (H : T.Certified depth) (HA : ChecksActiveBand T depth) {n : ℕ} (hn : n ≤ depth)
    {t : ℕ} (ht : 1675 ≤ t) (hu : t < 15616) {z : ℝ} (hz : 1 < z)
    (hlog : (upperBudgetAt n t:ℝ) ≤ (t:ℝ)*Real.log z) :
    HalfValid false (T.upperRow n t) t z (T.weights n t z) := by
  induction n generalizing t z with
  | zero =>
    have h := seed_sound H ht hu hz hlog
    simpa only [Pass163.Schedule.upperRow,Pass163.Schedule.weights,eq_self,true_or,if_true] using h
  | succ n ih =>
    have hn' : n < depth := by omega
    by_cases ho : t < 2745 ∨ 11008 ≤ t
    · have he : T.upperRow (n+1) t = T.seedData t := by simp [Pass163.Schedule.upperRow,ho]
      rw [he]
      simpa only [Pass163.Schedule.weights,if_pos ho] using seed_sound H ht hu hz hlog
    · have htL : 2745 ≤ t := by omega
      have htU : t < 11008 := by omega
      have hb := H.carry n hn' t htL htU
      by_cases hs : T.select n t = true
      · have hr : (T.upperRow (n+1) t).Encloses (T.upperCandidate n t) := by
          simpa only [Pass163.Schedule.upperSelected,hs,if_true] using hb
        have hL : ∀ k : ℕ, 2187 ≤ k → k < 16128 → ∀ x : ℝ, 1 < x →
            (lowerBudget n:ℝ) ≤ (k:ℝ)*Real.log x →
              HalfValid true (T.lowerRow n k) k x (lowerWeights (T.weights n) k x) := by
          intro k hk hk' x hx hxlog
          exact lower_step (H.lower n (by omega))
            (fun j hj hj' y hy hylog => ih (by omega) hj hj' hy hylog) hk hk' hx hxlog
        have ha : firstActive (n+1) ≤ t := by
          apply Nat.le_of_not_gt
          intro hy
          exact (by decide : false ≠ true) ((HA n hn' t htL hy).symm.trans hs)
        have ho' : ¬ (t < firstActive (n+1) ∨ 11008 ≤ t) := by omega
        have hU := upper_step (H.upper n hn') hL ha htU hz
          (by simpa only [upperBudgetAt,if_neg ho'] using hlog)
        simpa only [Pass163.Schedule.weights,if_neg ho,hs,if_true] using enlarge hU hz hr.1
      · have hr : (T.upperRow (n+1) t).Encloses (T.upperRow n t) := by
          simpa only [Pass163.Schedule.upperSelected,if_neg hs] using hb
        have hcarry : (upperBudgetAt n t:ℝ) ≤ (upperBudgetAt (n+1) t:ℝ) := by
          exact_mod_cast upper_budget_at_carry_le n t
        have hprior := hcarry.trans hlog
        have hU := ih (by omega) ht hu hz hprior
        simpa only [Pass163.Schedule.weights,if_neg ho,if_neg hs] using enlarge hU hz hr.1

theorem lower_valid {depth : ℕ} (H : T.Certified depth) (HA : ChecksActiveBand T depth) {n : ℕ} (hn : n ≤ depth)
    {t : ℕ} (ht : 2187 ≤ t) (hu : t < 16128) {z : ℝ} (hz : 1 < z)
    (hlog : (lowerBudget n:ℝ) ≤ (t:ℝ)*Real.log z) :
    HalfValid true (T.lowerRow n t) t z (lowerWeights (T.weights n) t z) :=
  lower_step (H.lower n hn) (fun _ hk hk' _ hx hxlog => upper_valid H HA hn hk hk' hx hxlog) ht hu hz hlog

end Schedule
end
end TwinJacobsthal.Pass164
