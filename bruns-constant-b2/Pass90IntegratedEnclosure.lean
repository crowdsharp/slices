import Pass90RotationData
import Pass90GridSound
import Pass90RotationPure
import Pass90RotationWhole

namespace TwinBrunSieve.Certificate90Vaaler
open Certificate43 Certificate44 Certificate55 Certificate57 Certificate59 Set MeasureTheory
open private grid_integrable grid_node_mem node_step from Pass90GridSound
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def GridEncloses (u : GridState) : Prop :=
  Contains candidateScale u.s (Real.sin (Real.pi*gridNode u.j)) ∧
  Contains candidateScale u.c (Real.cos (Real.pi*gridNode u.j)) ∧
  (u.loSum:ℝ)/10^10 ≤ (∫ t in (gridNode 1)..gridNode (u.j+1),squareCorrection t) ∧
  (∫ t in (gridNode 0)..gridNode u.j,squareCorrection t) ≤ (u.hiSum:ℝ)/10^10

theorem origin_encloses : GridEncloses originState := by
  norm_num [GridEncloses,originState,Contains,point,candidateScale,gridNode]

theorem rotation_step_boxes :
    Contains candidateScale stepSin (Real.sin (Real.pi/10000)) ∧
      Contains candidateScale stepCos (Real.cos (Real.pi/10000)) := by
  have h₁ := meshAngle_contains (2:ℤ)
  have hp : 0≤Real.pi*((2:ℤ)/20000:ℝ) := by positivity
  have hsin := sinEval15_contains candidateScale_pos h₁ hp
  have hcos := cosEval15_contains candidateScale_pos h₁ hp
  have ha : Real.pi*((2:ℤ)/20000:ℝ)=Real.pi/10000 := by norm_num; ring
  rw [ha] at hsin hcos
  have hS : 0<(candidateScale:ℝ) := by exact_mod_cast candidateScale_pos
  have hl {a b : ℤ} (h : a≤b) := div_le_div_of_nonneg_right (Int.cast_le (R:=ℝ).mpr h) hS.le
  exact ⟨⟨(hl (by decide +kernel : stepSin.lo≤(meshSin 2).lo)).trans hsin.1,
    hsin.2.trans (hl (by decide +kernel : (meshSin 2).hi≤stepSin.hi))⟩,
    ⟨(hl (by decide +kernel : stepCos.lo≤(meshCos 2).lo)).trans hcos.1,
    hcos.2.trans (hl (by decide +kernel : (meshCos 2).hi≤stepCos.hi))⟩⟩

theorem rotation_value {v : GridState} (hj : 0<v.j) (hb : v.j<10000)
    (hs : Contains candidateScale v.s (Real.sin (Real.pi*gridNode v.j)))
    (hc : Contains candidateScale v.c (Real.cos (Real.pi*gridNode v.j)))
    (hp : 0<v.s.lo ∧ 0<(mul candidateScale (vbox v.j) (vbox v.j)).lo) :
    Contains candidateScale (valueBox v) (squareCorrection (gridNode v.j)) := by
  have hV : Contains candidateScale (vbox v.j) (gridNode v.j) := by
    simpa only [vbox,gridNode,Int.cast_natCast,Int.cast_ofNat] using fracPos_contains candidateScale_pos (by norm_num : (0:ℤ)<10000) (v.j:ℤ)
  have hJ := profileEval_contains candidateScale_pos candidatePi_contains hV hs hc hp.1
  have h := divPos_contains candidateScale_pos (sub_contains (mul_contains candidateScale_pos hJ hJ)
    (point_contains candidateScale_pos 1)) (mul_contains candidateScale_pos hV hV) hp.2
  have hmem : gridNode v.j∈Ioo (0:ℝ) 1 := by
    have hv : (v.j:ℝ)<10000 := by exact_mod_cast hb
    exact ⟨by unfold gridNode; positivity,by unfold gridNode; linarith⟩
  rw [squareCorrection_eq hmem,squareProfile,vaalerJhatContinuous_eq hmem,pow_two,pow_two]
  simpa only [Int.cast_one,valueBox] using h

/-- Convert the integer box endpoints to the decimal scale of the accumulated integral. -/
theorem rounded_bounds {I : Certificate43.Box} {x : ℝ}
    (hx : Certificate43.Contains Certificate43.candidateScale I x) :
    (((I.lo*1000000/Certificate43.candidateScale : ℤ):ℝ)/1000000 ≤ x) ∧
    x ≤ ((Certificate43.ceilDiv (I.hi*1000000) Certificate43.candidateScale:ℤ):ℝ)/1000000 := by
  let a := I.lo*1000000/candidateScale
  let b := ceilDiv (I.hi*1000000) candidateScale
  have h1 : a*candidateScale≤I.lo*1000000 := Int.ediv_mul_le _ candidateScale_pos.ne'
  have h2 : I.hi*1000000≤b*candidateScale := by
    have hh := Int.ediv_mul_le (-(I.hi*1000000)) candidateScale_pos.ne'
    dsimp only [b,ceilDiv]; rw [neg_mul]; omega
  have hS : 0<(candidateScale:ℝ) := by exact_mod_cast candidateScale_pos
  exact ⟨le_trans ((div_le_div_iff₀ (by norm_num) hS).mpr (by exact_mod_cast h1)) hx.1,
    hx.2.trans ((div_le_div_iff₀ hS (by norm_num)).mpr (by exact_mod_cast h2))⟩

end TwinBrunSieve.Certificate90Vaaler
namespace TwinBrunSieve.Certificate90Vaaler
open Certificate43 Certificate44 Certificate55 Certificate57 Certificate59 Set MeasureTheory
open private grid_integrable grid_node_mem node_step from Pass90GridSound
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem move_sound {u v : GridState} (h : GridEncloses u) (hmove : validMove u v=true) : GridEncloses v := by
  simp only [validMove,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hmove
  obtain ⟨⟨⟨⟨⟨⟨hj,hb⟩,hs⟩,hc⟩,hp⟩,hl⟩,hu⟩ := hmove
  have hjp : 0<v.j := by omega
  have he : Real.pi*gridNode v.j=Real.pi*gridNode u.j+Real.pi/10000 := by rw [hj,node_step]; ring
  have hsin : Contains candidateScale v.s (Real.sin (Real.pi*gridNode v.j)) := by
    rw [he,Real.sin_add,hs]
    exact add_contains (mul_contains candidateScale_pos h.1 rotation_step_boxes.2)
      (mul_contains candidateScale_pos h.2.1 rotation_step_boxes.1)
  have hcos : Contains candidateScale v.c (Real.cos (Real.pi*gridNode v.j)) := by
    rw [he,Real.cos_add,hc]
    exact sub_contains (mul_contains candidateScale_pos h.2.1 rotation_step_boxes.2)
      (mul_contains candidateScale_pos h.1 rotation_step_boxes.1)
  refine ⟨hsin,hcos,?_⟩
  have hv := rotation_value hjp hb hsin hcos hp
  let I := valueBox v
  let a := I.lo*1000000/candidateScale
  let b := ceilDiv (I.hi*1000000) candidateScale
  have hlow : (a:ℝ)/1000000 ≤ squareCorrection (gridNode v.j) := (rounded_bounds hv).1
  have hupp : squareCorrection (gridNode v.j) ≤ (b:ℝ)/1000000 := (rounded_bounds hv).2
  have hw := grid_node_mem (show v.j≤10000 by omega)
  have hh := grid_node_mem (show u.j≤10000 by omega)
  have hx := grid_node_mem (show v.j+1≤10000 by omega)
  have hL := intervalIntegral.integral_mono_on (μ:=volume) (show gridNode v.j≤gridNode (v.j+1) by rw [node_step]; linarith)
    (f:=fun _ => (a:ℝ)/1000000) (g:=squareCorrection) intervalIntegrable_const
    (grid_integrable (by omega) (by omega)) (fun t ht => hlow.trans (squareCorrection_monotoneOn hw
      ⟨hw.1.trans ht.1,ht.2.trans hx.2⟩ ht.1))
  have hU := intervalIntegral.integral_mono_on (μ:=volume) (show gridNode u.j≤gridNode v.j by rw [hj,node_step]; linarith)
    (f:=squareCorrection) (g:=fun _ => (b:ℝ)/1000000) (grid_integrable (by omega) (by omega)) intervalIntegrable_const
    (fun t ht => (squareCorrection_monotoneOn ⟨hh.1.trans ht.1,ht.2.trans hw.2⟩ hw ht.2).trans hupp)
  have hdiff (z : ℕ) : gridNode (z+1)-gridNode z=1/10000 := by rw [node_step]; ring
  rw [intervalIntegral.integral_const,smul_eq_mul,hdiff] at hL
  rw [intervalIntegral.integral_const,smul_eq_mul,show gridNode v.j-gridNode u.j=1/10000 by rw [hj,hdiff]] at hU
  have hla := intervalIntegral.integral_add_adjacent_intervals (grid_integrable (a:=1) (b:=v.j) (by omega) hb.le)
    (grid_integrable (a:=v.j) (b:=v.j+1) (by omega) (by omega))
  have hua := intervalIntegral.integral_add_adjacent_intervals (grid_integrable (a:=0) (b:=u.j) (by omega) (by omega))
    (grid_integrable (a:=u.j) (b:=v.j) (by omega) hb.le)
  have hprev := h.2.2
  rw [← hj] at hprev
  change v.loSum=u.loSum+a at hl
  change v.hiSum=u.hiSum+b at hu
  rw [hl,hu,Int.cast_add,Int.cast_add,← hla,← hua]
  constructor <;> linarith only [hprev.1,hprev.2,hU,hL]

end TwinBrunSieve.Certificate90Vaaler
namespace TwinBrunSieve.Certificate90Vaaler
open Certificate43
private abbrev rawBox := Certificate90RotationPure.Box
private abbrev rawState := Certificate90RotationPure.GridState
private def boxOf (I : rawBox) : Box := ⟨I.lo,I.hi⟩
def stateOf (u : Certificate90RotationPure.GridState) : GridState := ⟨u.j,boxOf u.s,boxOf u.c,u.loSum,u.hiSum⟩
private theorem of_divide (S : Int) (A B : rawBox) :
    boxOf (Certificate90RotationPure.divide S A B) = divide S (boxOf A) (boxOf B) := by
  by_cases h : 0<B.lo
  · simp only [Certificate90RotationPure.divide,divide,boxOf,if_pos h]; rfl
  · simp only [Certificate90RotationPure.divide,divide,boxOf,if_neg h]; rfl
private theorem of_mul (S : Int) (A B : rawBox) :
    boxOf (Certificate90RotationPure.mul S A B) = mul S (boxOf A) (boxOf B) := rfl
private theorem of_add (A B : rawBox) :
    boxOf (Certificate90RotationPure.add A B) = add (boxOf A) (boxOf B) := rfl
private theorem of_sub (A B : rawBox) :
    boxOf (Certificate90RotationPure.sub A B) = sub (boxOf A) (boxOf B) := rfl
private theorem of_divPos (S : Int) (A B : rawBox) :
    boxOf (Certificate90RotationPure.divPos S A B) = divPos S (boxOf A) (boxOf B) := rfl
private theorem of_value (u : rawState) :
    boxOf (Certificate90RotationPure.valueBox u) = valueBox (stateOf u) := by
  simp only [Certificate90RotationPure.valueBox,Certificate90RotationPure.profileEval,
    of_divPos,of_sub,of_mul,of_add,of_divide]
  rfl
theorem pure_move_sound {u v : rawState} (h : Certificate90RotationPure.validMove u v=true) :
    validMove (stateOf u) (stateOf v)=true := by
  simp only [Certificate90RotationPure.validMove,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hj,hb⟩,hs⟩,hc⟩,hp⟩,hl⟩,hu⟩ := h
  simp only [validMove,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨hj,hb⟩,congrArg boxOf hs⟩,congrArg boxOf hc⟩,hp⟩,?_⟩,?_⟩
  · rw [← of_value]
    exact hl
  · rw [← of_value]
    exact hu

end TwinBrunSieve.Certificate90Vaaler
namespace TwinBrunSieve.Certificate90Vaaler
theorem enclosure_of_reached {v : Certificate90RotationPure.GridState}
    (h : Certificate90RotationPure.Reached v) : GridEncloses (stateOf v) := by
  induction h with
  | origin => exact origin_encloses
  | move _ hm ih => exact move_sound ih (pure_move_sound hm)

theorem full_rotation_enclosure : GridEncloses ⟨9999,⟨314159251026737,314159269387279⟩,⟨-999999950661151821,-999999950642796477⟩,-32894896616,-32894886397⟩ :=
  enclosure_of_reached Certificate90RotationPure.full_integer_rotation
end TwinBrunSieve.Certificate90Vaaler
namespace TwinBrunSieve.Certificate90Vaaler
open Set MeasureTheory Certificate55 Certificate57 Certificate59
open private grid_integrable grid_node_mem from Pass90GridSound

theorem bounds_of_interior_grid (h : (-(32894896616:ℝ)/10^10 ≤ ∫ t in (gridNode 1)..gridNode 10000,squareCorrection t) ∧
    (∫ t in (gridNode 0)..gridNode 9999,squareCorrection t) ≤ -(32894886397:ℝ)/10^10) :
    -(32901476616:ℝ)/10^10 ≤ (∫ t in (0:ℝ)..1,squareCorrection t) ∧
      (∫ t in (0:ℝ)..1,squareCorrection t) ≤ -(32895886397:ℝ)/10^10 := by
  have hzero : gridNode 0=0 := by norm_num [gridNode]
  have h1 : gridNode 10000=1 := by norm_num [gridNode]
  have hhead := intervalIntegral.integral_mono_on (μ:=volume) (show gridNode 0≤gridNode 1 by norm_num [gridNode])
    (f:=fun _ => -(658:ℝ)/100) (g:=squareCorrection) intervalIntegrable_const (grid_integrable (by decide) (by decide))
    (fun t ht => by
      apply le_trans _ (squareCorrection_monotoneOn (grid_node_mem (j:=0) (by decide)) ⟨(grid_node_mem (j:=0) (by decide)).1.trans ht.1,ht.2.trans (grid_node_mem (j:=1) (by decide)).2⟩ ht.1)
      rw [hzero,squareCorrection_endpoints.1]
      nlinarith only [pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2])
  have htail := intervalIntegral.integral_mono_on (μ:=volume) (show gridNode 9999≤gridNode 10000 by norm_num [gridNode])
    (f:=squareCorrection) (g:=fun _ => (-1:ℝ)) (grid_integrable (by decide) (by decide)) intervalIntegrable_const
    (fun t ht => by
      apply le_trans (squareCorrection_monotoneOn ⟨(grid_node_mem (j:=9999) (by decide)).1.trans ht.1,ht.2.trans (grid_node_mem (j:=10000) (by decide)).2⟩ (grid_node_mem (j:=10000) (by decide)) ht.2)
      rw [h1,squareCorrection_endpoints.2])
  rw [intervalIntegral.integral_const,smul_eq_mul] at hhead htail
  have hL := intervalIntegral.integral_add_adjacent_intervals (grid_integrable (a:=0) (b:=1) (by decide) (by decide))
    (grid_integrable (a:=1) (b:=10000) (by decide) (by decide))
  have hU := intervalIntegral.integral_add_adjacent_intervals (grid_integrable (a:=0) (b:=9999) (by decide) (by decide))
    (grid_integrable (a:=9999) (b:=10000) (by decide) (by decide))
  norm_num [gridNode] at hhead htail hL hU h
  constructor
  · linarith only [hL,hhead,h.1]
  · linarith only [hU,htail,h.2]

theorem constant_of_correction_bounds (hb :
    (-(32901476616:ℝ)/10^10 ≤ ∫ t in (0:ℝ)..1,squareCorrection t) ∧
      (∫ t in (0:ℝ)..1,squareCorrection t) ≤ -(32895886397:ℝ)/10^10) :
    (89864547:ℝ)/10^8 < vaalerEnergyConstant ∧ vaalerEnergyConstant < (89875855:ℝ)/10^8 := by
  obtain ⟨hl,hu⟩ := hb
  rw [squareCorrection_integral] at hl hu
  have hpi := Real.pi_gt_d20
  have hpL : (3.14159:ℝ)^2 ≤ Real.pi^2 := pow_le_pow_left₀ (by norm_num) (by linarith only [hpi]) 2
  have hpU := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2
  constructor
  · by_contra! hc
    have h := mul_le_mul_of_nonneg_left (sub_le_sub_right hc (4/3)) (sq_nonneg Real.pi)
    have h' := mul_le_mul_of_nonpos_right hpL (by norm_num : (89864547:ℝ)/10^8-4/3≤0)
    linarith only [h,h',hl]
  · by_contra! hc
    have h := mul_le_mul_of_nonneg_left (sub_le_sub_right hc (4/3)) (sq_nonneg Real.pi)
    have h' := mul_le_mul_of_nonpos_right hpU (by norm_num : (89875855:ℝ)/10^8-4/3≤0)
    linarith only [h,h',hu]
end TwinBrunSieve.Certificate90Vaaler
namespace TwinBrunSieve.Certificate90Vaaler
open Set MeasureTheory Certificate55 Certificate57 Certificate59
open private grid_integrable grid_node_mem from Pass90GridSound

theorem correction_integral_bounds :
    -(32901476616:ℝ)/10^10 ≤ (∫ t in (0:ℝ)..1,squareCorrection t) ∧
      (∫ t in (0:ℝ)..1,squareCorrection t) ≤ -(32895886397:ℝ)/10^10 := by
  apply bounds_of_interior_grid
  convert full_rotation_enclosure.2.2 using 1 <;> norm_num

theorem manuscript_vaaler_constant :
    (89864547:ℝ)/10^8 < vaalerEnergyConstant ∧ vaalerEnergyConstant < (89875855:ℝ)/10^8 :=
  constant_of_correction_bounds correction_integral_bounds
end TwinBrunSieve.Certificate90Vaaler
