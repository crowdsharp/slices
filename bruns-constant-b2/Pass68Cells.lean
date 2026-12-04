import Pass68Check

namespace TwinBrunSieve.Certificate68
open Set
open Certificate43 Certificate44 Certificate48 Certificate54

theorem nested_sound {I J : Box} {x : ℝ} (h : nested I J = true) (hx : Contains scale I x) :
    Contains scale J x := by
  have hc : J.lo ≤ I.lo ∧ I.hi ≤ J.hi := of_decide_eq_true h
  exact ⟨(scaled_le scale_pos hc.1).trans hx.1,hx.2.trans (scaled_le scale_pos hc.2)⟩

private theorem profile_antitone : AntitoneOn vaalerJhatContinuous (Icc 0 1) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le ha.1 with h0|h0
  · subst a; rw [vaalerJhatContinuous_zero]; exact (profile_mem_Icc hb).2
  rcases lt_or_eq_of_le hb.2 with h1|h1
  · have ha' : a ∈ Ioo (0:ℝ) 1 := ⟨h0,hab.trans_lt h1⟩
    have hb' : b ∈ Ioo (0:ℝ) 1 := ⟨h0.trans_le hab,h1⟩
    rw [vaalerJhatContinuous_eq ha',vaalerJhatContinuous_eq hb']
    exact vaalerJhatCore_strictAntiOn.antitoneOn ha' hb' hab
  · subst b; rw [vaalerJhatContinuous_one]; exact (profile_mem_Icc ha).1

theorem profileNode_sound {j : ℕ} (hj : j ≤ 400) (h : verifiedNodes j = true) :
    Contains scale (profileNode j) (vaalerJhatContinuous ((j:ℝ)/400)) := by
  by_cases h0 : j = 0
  · subst j; simp only [Nat.cast_zero,zero_div,vaalerJhatContinuous_zero]
    exact nested_sound (I := point scale 1) (by simpa only [verifiedNodes,if_pos rfl] using h) (by simpa using point_contains scale_pos (1:ℤ))
  by_cases h1 : j = 400
  · subst j; norm_num [vaalerJhatContinuous_one]
    exact nested_sound (I := point scale 0) (by simpa [verifiedNodes] using h) (by simpa using point_contains scale_pos (0:ℤ))
  simp only [verifiedNodes,if_neg h0,if_neg h1,decide_eq_true_eq] at h
  let k : ℤ := 50*j
  have hmesh := meshProfile_contains (k := k) (by dsimp [k]; positivity) h.1
  have he : (k:ℝ)/20000 = (j:ℝ)/400 := by dsimp [k]; push_cast; ring
  rw [he] at hmesh
  have hpos : 0 < j := by omega
  have hlt : j < 400 := by omega
  have hv : (j:ℝ)/400 ∈ Ioo (0:ℝ) 1 := by
    constructor
    · positivity
    · have hj' : (j:ℝ) < 400 := by exact_mod_cast hlt
      linarith
  rw [vaalerJhatContinuous_eq hv]
  have hlo : ((profileNode j).lo:ℝ)*(candidateScale:ℝ) ≤ (scale:ℝ)*((meshProfile k).lo:ℝ) := by exact_mod_cast h.2.1
  have hhi : (scale:ℝ)*((meshProfile k).hi:ℝ) ≤ ((profileNode j).hi:ℝ)*(candidateScale:ℝ) := by exact_mod_cast h.2.2
  obtain ⟨hm1,hm2⟩ := hmesh
  change ((profileNode j).lo:ℝ)/scale ≤ _ ∧ _ ≤ ((profileNode j).hi:ℝ)/scale
  norm_num [candidateScale,scale] at hlo hhi hm1 hm2 ⊢
  constructor <;> linarith only [hlo,hhi,hm1,hm2]

theorem frequency_mem {v : ℝ} {j : ℕ} :
    Contains scale (frequencyBox j) v ↔ (j:ℝ)/400 ≤ v ∧ v ≤ ((j:ℝ)+1)/400 := by
  unfold Contains frequencyBox
  push_cast
  norm_num [scale]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem length_mem {l : ℝ} {i : ℕ} :
    Contains scale (lengthBox i) l ↔ (100+(i:ℝ))/200 ≤ l ∧ l ≤ (101+(i:ℝ))/200 := by
  unfold Contains lengthBox
  push_cast
  norm_num [scale]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

private theorem profileCell_sound {v : ℝ} {j : ℕ} (hj : j < 400) (hv : Contains scale (frequencyBox j) v)
    (hn : ∀ a ≤ 400, verifiedNodes a = true) :
    Contains scale (profileCell j) (vaalerJhatContinuous v) := by
  have h1 := profileNode_sound hj.le (hn j hj.le)
  have h2 := profileNode_sound (j := j+1) (by omega) (hn (j+1) (by omega))
  have h3 := frequency_mem.mp hv
  have hj' : (j:ℝ)+1 ≤ 400 := by exact_mod_cast (show j+1 ≤ 400 by omega)
  have hL : (j:ℝ)/400 ∈ Icc (0:ℝ) 1 := ⟨by positivity,by linarith⟩
  have hU : ((j:ℝ)+1)/400 ∈ Icc (0:ℝ) 1 := ⟨by positivity,by linarith⟩
  have hv' : v ∈ Icc (0:ℝ) 1 := ⟨hL.1.trans h3.1,h3.2.trans hU.2⟩
  push_cast at h2
  exact ⟨h2.1.trans (profile_antitone hv' hU h3.2),(profile_antitone hL hv' h3.1).trans h1.2⟩

private theorem piBox_sound : Contains scale piBox Real.pi := by
  norm_num [Contains,scale,piBox]
  constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]

theorem cell_bound {l v : ℝ} {i j : ℕ} (hi : i < 186) (hj : j < 400) (hv : v ∈ Ioo (0:ℝ) 1)
    (hl : Contains scale (lengthBox i) l) (hf : Contains scale (frequencyBox j) v)
    (hn : ∀ a ≤ 400, verifiedNodes a = true) (ht : ∀ k < 1431, verifiedTile k = true)
    (hok : cellValid i j = true) :
    (centeredSpectrum l v)^2 ≤ (score i j : ℝ)/scale^2 := by
  let k := tileIndex i j
  obtain ⟨hk, hdom⟩ := Bool.and_eq_true_iff.mp hok
  have hk' : k < 1431 := of_decide_eq_true hk
  have hprod := nested_sound hdom (mul_contains scale_pos hl hf)
  have hx := mul_contains scale_pos piBox_sound hprod
  have hz := mul_contains scale_pos hx hx
  have hli := length_mem.mp hl
  have hi' : (i:ℝ) ≤ 185 := by exact_mod_cast (show i ≤ 185 by omega)
  have hpos : 0 < l := by linarith [hli.1,Nat.cast_nonneg (α := ℝ) i]
  have hu : l ≤ 1.43 := by linarith [hli.2]
  have hx0 : 0 < Real.pi*(l*v) := by exact mul_pos Real.pi_pos (mul_pos hpos hv.1)
  have hx1 : Real.pi*(l*v) ≤ 4.5 := by
    have hp : Real.pi ≤ 3.1416 := Real.pi_lt_d4.le
    have hh := mul_le_mul hp (mul_le_mul hu hv.2.le hv.1.le (by norm_num)) (mul_nonneg hpos.le hv.1.le) (by norm_num)
    linarith only [hh]
  obtain ⟨hc,hs⟩ := Bool.and_eq_true_iff.mp (ht k hk')
  rw [← sq] at hz
  have hcos := nested_sound hc (padded_sound (polyBox_sound hz 0 0 8) (cosine_error hx0 hx1))
  have hsin := nested_sound hs (padded_sound (polyBox_sound hz 1 0 8) (sinc_error hx0 hx1))
  have hJ := profileCell_sound hj hf hn
  have hA := add_contains (mul_contains scale_pos (mul_contains scale_pos hl hJ) hsin)
    (mul_contains scale_pos (sub_contains (point_contains scale_pos (1:ℤ)) hf) hcos)
  have he : centeredSpectrum l v = l*vaalerJhatContinuous v*(Real.sin (Real.pi*(l*v))/(Real.pi*(l*v)))+
      (1-v)*Real.cos (Real.pi*(l*v)) := by
    rw [centeredSpectrum_interior hv,vaalerJhatContinuous_eq hv,mul_assoc Real.pi]
    field_simp [Real.pi_ne_zero,hpos.ne',hv.1.ne']
    ring
  simp only [Int.cast_one] at hA
  rw [← he] at hA
  have hb := abs_le_radius scale_pos (show Contains scale (amplitudeBox i j) (centeredSpectrum l v) from hA)
  have hb2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
  simpa only [sq_abs,div_pow,score,Int.cast_pow] using hb2

end TwinBrunSieve.Certificate68
