import TwinJacobsthal.Pass207SmoothCut

namespace TwinJacobsthal.Pass208
open Pass205 Pass207
open scoped BigOperators
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

private theorem smoothing_bounds {y s : ℝ} (hy : 1≤y) (hs : 0≤s) (hs' : s≤1) :
    1-1/(4*y)≤1-s*(1-s)/y ∧ 1-s*(1-s)/y≤1 := by
  have hy' : 0<y := by linarith only [hy]
  have h : s*(1-s)/y≤(1/4)/y := div_le_div_of_nonneg_right
    (by nlinarith only [sq_nonneg (s-1/2)]) hy'.le
  exact ⟨by rw [div_div] at h; linarith only [h],
    sub_le_self _ (div_nonneg (mul_nonneg hs (sub_nonneg.mpr hs')) hy'.le)⟩

/-- Interpolation of the reciprocal term gives a one-sided quadratic error. -/
private theorem interpolate {u : ℕ} {a b y : ℝ} (hu : 1≤u) (hua : (u:ℝ)≤a)
    (hay : a≤y) (hyb : y≤b) (hab : b-a=1/128) :
    min (atWeight u a) (atWeight u b)-1/32768≤atWeight u y ∧
      atWeight u y≤max (atWeight u a) (atWeight u b) := by
  have huR : (1:ℝ)≤u := by exact_mod_cast hu
  have ha : 0<a := by linarith only [huR,hua]
  have hy := ha.trans_le hay
  have hb := hy.trans_le hyb
  have hgap : 0<b-a := by linarith only [hab]
  have h1 : a*b*y≥(u:ℝ)^2 := by
    have h := mul_le_mul hua (hua.trans (hay.trans hyb)) (by positivity : (0:ℝ)≤u) ha.le
    have h' := le_mul_of_one_le_right (mul_nonneg ha.le hb.le) (huR.trans (hua.trans hay))
    nlinarith only [h,h']
  let C : ℝ := (u:ℝ)*((u:ℝ)+1)/(a*b*y)
  have hC : 0≤C := by unfold C; positivity
  have hC' : C≤2 := by
    apply (div_le_iff₀ (mul_pos (mul_pos ha hb) hy)).mpr
    nlinarith only [h1,mul_nonneg (show (0:ℝ)≤u by positivity) (sub_nonneg.mpr huR)]
  let H := ((b-y)*atWeight u a+(y-a)*atWeight u b)/(b-a)
  have hEq : H=atWeight u y+C*((y-a)*(b-y)) := by
    unfold H C atWeight
    field_simp [ha.ne',hb.ne',hy.ne',hgap.ne']
    ring
  have hL : min (atWeight u a) (atWeight u b)≤H := by
    apply (le_div_iff₀ hgap).mpr
    have h₁ := mul_le_mul_of_nonneg_left (min_le_left (atWeight u a) (atWeight u b)) (sub_nonneg.mpr hyb)
    have h₂ := mul_le_mul_of_nonneg_left (min_le_right (atWeight u a) (atWeight u b)) (sub_nonneg.mpr hay)
    nlinarith only [h₁,h₂]
  have hU : H≤max (atWeight u a) (atWeight u b) := by
    apply (div_le_iff₀ hgap).mpr
    have h₁ := mul_le_mul_of_nonneg_left (le_max_left (atWeight u a) (atWeight u b)) (sub_nonneg.mpr hyb)
    have h₂ := mul_le_mul_of_nonneg_left (le_max_right (atWeight u a) (atWeight u b)) (sub_nonneg.mpr hay)
    nlinarith only [h₁,h₂]
  have hprod : (y-a)*(b-y)≤(1/128:ℝ)^2/4 := by
    have h := congrArg (fun x : ℝ => x^2) hab
    nlinarith only [h,sq_nonneg (2*y-a-b)]
  have hnon := mul_nonneg (sub_nonneg.mpr hay) (sub_nonneg.mpr hyb)
  have hE₁ := mul_nonneg hC hnon
  have hE₂ := mul_le_mul hC' hprod hnon (by norm_num : (0:ℝ)≤2)
  exact ⟨by linarith only [hEq,hE₂,hL],by linarith only [hEq,hE₁,hU]⟩

noncomputable def cellEnd (i j : ℕ) : ℚ :=
  let s : ℚ := ((i%128+j:ℕ):ℚ)/128
  1-s*(1-s)/(((128+i+j:ℕ):ℚ)/128)

noncomputable def cellWeight (up : Bool) (i : ℕ) : ℚ :=
  if 4096 ≤ i then
    if up = true then 1 else 1-1/132
  else
    if up = true then max (cellEnd i 0) (cellEnd i 1)
    else min (cellEnd i 0) (cellEnd i 1)-1/32768

/-- Lower and upper step bounds with a selectable last grid point. -/
noncomputable def cellWeightFor (steps : ℕ) (up : Bool) (i : ℕ) : ℚ :=
  if steps ≤ i then
    if up = true then 1 else 1-1/(4*(1+(steps:ℚ)/128))
  else
    if up = true then max (cellEnd i 0) (cellEnd i 1)
    else min (cellEnd i 0) (cellEnd i 1)-1/32768

private theorem cell_weight_eq_for (up : Bool) (i : ℕ) :
    cellWeight up i=cellWeightFor 4096 up i := by
  simp only [cellWeight,cellWeightFor]
  norm_num

private theorem cellEnd_eq (i j : ℕ) :
    (cellEnd i j:ℝ) = atWeight ((128+i)/128) (((128+i+j:ℕ):ℝ)/128) := by
  have hm := Nat.mod_add_div (128+i) 128
  rw [show (128+i)%128=i%128 by omega] at hm
  have hR : ((i%128:ℕ):ℝ)+128*(((128+i)/128:ℕ):ℝ)=((128+i:ℕ):ℝ) := by exact_mod_cast hm
  have h : (((128+i+j:ℕ):ℝ)/128)-(((128+i)/128:ℕ):ℝ)=((i%128+j:ℕ):ℝ)/128 := by
    push_cast at hR ⊢
    linarith only [hR]
  unfold cellEnd atWeight
  simp only [Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one]
  rw [h]

private theorem cellEnd_bounds (i j : ℕ) (hj : j≤1) : (3/4:ℚ)≤cellEnd i j ∧ cellEnd i j≤1 := by
  have hm : i%128<128 := Nat.mod_lt _ (by decide)
  let s : ℝ := ((i%128+j:ℕ):ℝ)/128
  let y : ℝ := ((128+i+j:ℕ):ℝ)/128
  have h1 : 1≤y := by
    exact (le_div_iff₀ (by norm_num)).mpr (by simpa using
      (show (128:ℝ)≤(128+i+j:ℕ) by exact_mod_cast (show 128≤128+i+j by omega)))
  have hs : 0≤s := by unfold s; positivity
  have hs' : s≤1 := (div_le_one (by norm_num : (0:ℝ)<128)).mpr
    (by exact_mod_cast (show i%128+j≤128 by omega))
  have h := smoothing_bounds h1 hs hs'
  have hsmall := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4)
    (show (4:ℝ)≤4*y by linarith only [h1])
  have he : (cellEnd i j:ℝ) = 1-s*(1-s)/y := by
    unfold cellEnd s y
    push_cast
    ring
  exact ⟨by apply (Rat.cast_le (K:=ℝ)).mp; push_cast; linarith only [he,h.1,hsmall],
    by exact_mod_cast (he.symm ▸ h.2)⟩

theorem cell_weight_for_bounds (steps : ℕ) (up : Bool) (i : ℕ) : 0≤cellWeightFor steps up i ∧ cellWeightFor steps up i≤1 := by
  obtain ⟨h0,h0'⟩ := cellEnd_bounds i 0 (by decide)
  obtain ⟨h1,h1'⟩ := cellEnd_bounds i 1 (by decide)
  by_cases hi : steps ≤ i
  · cases up
    · simp only [cellWeightFor,if_pos hi,Bool.false_eq_true,if_false]
      have h : (4:ℚ)≤4*(1+(steps:ℚ)/128) := by
        linarith only [Nat.cast_nonneg (α:=ℚ) steps]
      have h' := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<4) h
      have h₀ : (0:ℚ)≤1/(4*(1+(steps:ℚ)/128)) := by positivity
      exact ⟨by linarith only [h'],sub_le_self _ h₀⟩
    · simp [cellWeightFor,hi]
  · cases up
    · simp only [cellWeightFor,if_neg hi,Bool.false_eq_true,if_false]
      have hl := le_min h0 h1
      have hh := (min_le_left _ (cellEnd i 1)).trans h0'
      exact ⟨by linarith only [hl],by linarith only [hh]⟩
    · simp only [cellWeightFor,if_neg hi,if_true]
      exact ⟨(by norm_num : (0:ℚ)≤3/4).trans (h0.trans (le_max_left ..)),max_le h0' h1'⟩

theorem weight_between_cells_for (steps : ℕ) {N p : ℕ} (hp : 0<p) (hpN : p≤N) :
    let i := min steps (⌊128*((N:ℝ)/p)⌋₊-128)
    (cellWeightFor steps false i:ℝ)≤smoothWeight N p ∧ smoothWeight N p≤(cellWeightFor steps true i:ℝ) := by
  let y := (N:ℝ)/p
  let n := ⌊128*y⌋₊
  have hN : 0<N := hp.trans_le hpN
  have hpR : (0:ℝ)<p := by exact_mod_cast hp
  have hy : 1≤y := (le_div_iff₀ hpR).mpr (by simpa using (show (p:ℝ)≤N by exact_mod_cast hpN))
  have hn : 128≤n := Nat.le_floor (by norm_num; linarith only [hy])
  have hlo : (n:ℝ)≤128*y := Nat.floor_le (by positivity)
  have hhi : 128*y<(n:ℝ)+1 := Nat.lt_floor_add_one _
  have hq : n/128=N/p := by
    unfold n y
    rw [← Nat.floor_div_natCast,show (128:ℝ)*((N:ℝ)/p)/((128:ℕ):ℝ)=(N:ℝ)/p by norm_num,
      Nat.floor_div_natCast,Nat.floor_natCast]
  have hu : 1≤N/p := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hpN)
  change (cellWeightFor steps false (min steps (n-128)):ℝ)≤smoothWeight N p ∧ _
  rw [weight_eq_at hN hp]
  by_cases h : steps≤n-128
  · rw [min_eq_left h]
    have hy' : 1+(steps:ℝ)/128≤y := by
      have hR : (128:ℝ)+(steps:ℝ)≤n := by exact_mod_cast (show 128+steps≤n by omega)
      linarith only [hlo,hR]
    let s := y-((N/p:ℕ):ℝ)
    have hfloor : ⌊y⌋₊=N/p := by unfold y; simp [Nat.floor_div_natCast]
    have hs : 0≤s := by
      unfold s
      rw [← hfloor]
      exact sub_nonneg.mpr (Nat.floor_le (by linarith only [hy]))
    have hs' : s≤1 := by
      unfold s
      rw [← hfloor]
      linarith only [Nat.lt_floor_add_one y]
    have hW := smoothing_bounds hy hs hs'
    have ht := one_div_le_one_div_of_le
      (show (0:ℝ)<4*(1+(steps:ℝ)/128) by positivity)
      (show 4*(1+(steps:ℝ)/128)≤4*y by linarith only [hy'])
    simp only [cellWeightFor,if_pos (le_refl steps),Bool.false_eq_true,if_false,if_true,
      Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one]
    change _ ≤ 1-s*(1-s)/y ∧ 1-s*(1-s)/y ≤ _
    exact ⟨by linarith only [hW.1,ht],hW.2⟩
  · rw [min_eq_right (show n-128≤steps by omega)]
    let i := n-128
    have hi : ¬ (steps ≤ i) := h
    have ha : 128+i=n := by dsimp [i]; omega
    have hz : (128+i)/128=N/p := ha ▸ hq
    have hU : ((N/p:ℕ):ℝ)≤(n:ℝ)/128 := by
      have hD : (((n/128:ℕ):ℝ))*128≤n := by exact_mod_cast Nat.div_mul_le_self n 128
      rw [hq] at hD
      linarith only [hD]
    have hInterp := interpolate hu hU
      (show (n:ℝ)/128≤y by linarith only [hlo])
      (show y≤((n:ℝ)+1)/128 by linarith only [hhi]) (by ring)
    change (cellWeightFor steps false i:ℝ)≤_ ∧ _≤(cellWeightFor steps true i:ℝ)
    have h0 := cellEnd_eq i 0
    have h1 := cellEnd_eq i 1
    rw [hz,ha] at h0 h1
    simp only [Nat.add_zero,Nat.cast_add,Nat.cast_one] at h0 h1
    simpa only [cellWeightFor,if_neg hi,Bool.false_eq_true,if_false,if_true,Rat.cast_sub,
      Rat.cast_min,Rat.cast_max,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,h0,h1] using hInterp


theorem cell_weight_bounds (up : Bool) (i : ℕ) : 0≤cellWeight up i ∧ cellWeight up i≤1 := by
  rw [cell_weight_eq_for]
  exact cell_weight_for_bounds 4096 up i

theorem weight_between_cells {N p : ℕ} (hp : 0<p) (hpN : p≤N) :
    let i := min 4096 (⌊128*((N:ℝ)/p)⌋₊-128)
    (cellWeight false i:ℝ)≤smoothWeight N p ∧ smoothWeight N p≤(cellWeight true i:ℝ) := by
  simpa only [cell_weight_eq_for] using weight_between_cells_for 4096 hp hpN

end
end TwinJacobsthal.Pass208
