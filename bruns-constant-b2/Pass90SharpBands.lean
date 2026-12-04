import Pass90SharpBudget
import Pass67Nodes
import Pass67Bounds

namespace TwinBrunSieve.Certificate90Vaaler
open Certificate67
open Set
open Certificate53 Certificate54 Certificate61 Certificate66

private theorem band_143_150 {l : ℝ} (hl : (143/100) ≤ l) (hu : l ≤ (3/2)) :
    centeredEnergy l < l+vaalerEnergyConstant := by
  have s0 : (0:ℝ) ≤ savedMass (2*Real.pi*l) 0 := by simp [savedMass]
  have s1 : (90117/500000) ≤ savedMass (2*Real.pi*l) (1/20) :=
    saved_step (a := 0) (w := (527/1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (prefix_gain (by linarith [hl]) hu (by norm_num) (by norm_num))
      qnode_0 qnode_1.1 s0 (by norm_num)
  have s2 : (200199/1000000) ≤ savedMass (2*Real.pi*l) (2/20) :=
    saved_step (a := (1/20)) (w := (11/200)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (prefix_gain (by linarith [hl]) hu (by norm_num) (by norm_num))
      qnode_1.2 qnode_2.1 s1 (by norm_num)
  have s3 : (200199/1000000) ≤ savedMass (2*Real.pi*l) (3/20) :=
    saved_step (a := (2/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_2.2 qnode_3.1 s2 (by norm_num)
  have s4 : (200199/1000000) ≤ savedMass (2*Real.pi*l) (4/20) :=
    saved_step (a := (3/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_3.2 qnode_4.1 s3 (by norm_num)
  have s5 : (200199/1000000) ≤ savedMass (2*Real.pi*l) (5/20) :=
    saved_step (a := (4/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_4.2 qnode_5.1 s4 (by norm_num)
  have s6 : (200199/1000000) ≤ savedMass (2*Real.pi*l) (6/20) :=
    saved_step (a := (5/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_5.2 qnode_6.1 s5 (by norm_num)
  have s7 : (200199/1000000) ≤ savedMass (2*Real.pi*l) (7/20) :=
    saved_step (a := (6/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_6.2 qnode_7.1 s6 (by norm_num)
  have s8 : (92669/200000) ≤ savedMass (2*Real.pi*l) (8/20) :=
    saved_step (a := (7/20)) (w := (377/500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (499/2000)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_7.2 qnode_8.1 s7 (by norm_num)
  have s9 : (916857/1000000) ≤ savedMass (2*Real.pi*l) (9/20) :=
    saved_step (a := (8/20)) (w := (683/500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (89/500)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_8.2 qnode_9.1 s8 (by norm_num)
  have s10 : (184419/125000) ≤ savedMass (2*Real.pi*l) (10/20) :=
    saved_step (a := (9/20)) (w := (1773/1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (213/2000)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_9.2 qnode_10.1 s9 (by norm_num)
  have hc : |Real.cos (Real.pi*l)| ≤ (441/2000) := by
    apply (half_phase_linear l 1).trans
    have h : |l-((1:ℕ)+1/2)| ≤ (7/100) := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
    linarith only [h]
  apply sharp_energy_row (d := (184419/125000)) (by norm_num) hl (triangle_budget_rising 1 (by norm_num; linarith) (by norm_num; linarith)) hc (by convert s10 using 1; norm_num) (by norm_num)
  norm_num

private theorem band_150_160 {l : ℝ} (hl : (3/2) ≤ l) (hu : l ≤ (8/5)) :
    centeredEnergy l < l+vaalerEnergyConstant := by
  have s0 : (0:ℝ) ≤ savedMass (2*Real.pi*l) 0 := by simp [savedMass]
  have s1 : (5301/31250) ≤ savedMass (2*Real.pi*l) (1/20) :=
    saved_step (a := 0) (w := (62/125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (prefix_gain (by linarith [hl]) hu (by norm_num) (by norm_num))
      qnode_0 qnode_1.1 s0 (by norm_num)
  have s2 : (5301/31250) ≤ savedMass (2*Real.pi*l) (2/20) :=
    saved_step (a := (1/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_1.2 qnode_2.1 s1 (by norm_num)
  have s3 : (5301/31250) ≤ savedMass (2*Real.pi*l) (3/20) :=
    saved_step (a := (2/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_2.2 qnode_3.1 s2 (by norm_num)
  have s4 : (5301/31250) ≤ savedMass (2*Real.pi*l) (4/20) :=
    saved_step (a := (3/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_3.2 qnode_4.1 s3 (by norm_num)
  have s5 : (5301/31250) ≤ savedMass (2*Real.pi*l) (5/20) :=
    saved_step (a := (4/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_4.2 qnode_5.1 s4 (by norm_num)
  have s6 : (5301/31250) ≤ savedMass (2*Real.pi*l) (6/20) :=
    saved_step (a := (5/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_5.2 qnode_6.1 s5 (by norm_num)
  have s7 : (15127/62500) ≤ savedMass (2*Real.pi*l) (7/20) :=
    saved_step (a := (6/20)) (w := (1/5)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (3/10)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_6.2 qnode_7.1 s6 (by norm_num)
  have s8 : (117299/200000) ≤ savedMass (2*Real.pi*l) (8/20) :=
    saved_step (a := (7/20)) (w := (987/1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (9/40)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_7.2 qnode_8.1 s7 (by norm_num)
  have s9 : (220219/200000) ≤ savedMass (2*Real.pi*l) (9/20) :=
    saved_step (a := (8/20)) (w := (31/20)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (3/20)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_8.2 qnode_9.1 s8 (by norm_num)
  have s10 : (3391/2000) ≤ savedMass (2*Real.pi*l) (10/20) :=
    saved_step (a := (9/20)) (w := (1887/1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (3/40)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_9.2 qnode_10.1 s9 (by norm_num)
  have hc : |Real.cos (Real.pi*l)| ≤ (63/200) := by
    apply (half_phase_linear l 1).trans
    have h : |l-((1:ℕ)+1/2)| ≤ (1/10) := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
    linarith only [h]
  apply sharp_energy_row (d := (3391/2000)) (by norm_num) hl (triangle_budget_box (b := (1389/1250)) hl (by norm_num) (by norm_num) (by norm_num)) hc (by convert s10 using 1; norm_num) (by norm_num)
  norm_num

private theorem band_160_168 {l : ℝ} (hl : (8/5) ≤ l) (hu : l ≤ (42/25)) :
    centeredEnergy l < l+vaalerEnergyConstant := by
  have s0 : (0:ℝ) ≤ savedMass (2*Real.pi*l) 0 := by simp [savedMass]
  have s1 : (8037/50000) ≤ savedMass (2*Real.pi*l) (1/20) :=
    saved_step (a := 0) (w := (47/100)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (prefix_gain (by linarith [hl]) hu (by norm_num) (by norm_num))
      qnode_0 qnode_1.1 s0 (by norm_num)
  have s2 : (8037/50000) ≤ savedMass (2*Real.pi*l) (2/20) :=
    saved_step (a := (1/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_1.2 qnode_2.1 s1 (by norm_num)
  have s3 : (8037/50000) ≤ savedMass (2*Real.pi*l) (3/20) :=
    saved_step (a := (2/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_2.2 qnode_3.1 s2 (by norm_num)
  have s4 : (8037/50000) ≤ savedMass (2*Real.pi*l) (4/20) :=
    saved_step (a := (3/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_3.2 qnode_4.1 s3 (by norm_num)
  have s5 : (8037/50000) ≤ savedMass (2*Real.pi*l) (5/20) :=
    saved_step (a := (4/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_4.2 qnode_5.1 s4 (by norm_num)
  have s6 : (8037/50000) ≤ savedMass (2*Real.pi*l) (6/20) :=
    saved_step (a := (5/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_5.2 qnode_6.1 s5 (by norm_num)
  have s7 : (22309/62500) ≤ savedMass (2*Real.pi*l) (7/20) :=
    saved_step (a := (6/20)) (w := (271/500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (27/100)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_6.2 qnode_7.1 s6 (by norm_num)
  have s8 : (401483/500000) ≤ savedMass (2*Real.pi*l) (8/20) :=
    saved_step (a := (7/20)) (w := (639/500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (19/100)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_7.2 qnode_8.1 s7 (by norm_num)
  have s9 : (693311/500000) ≤ savedMass (2*Real.pi*l) (9/20) :=
    saved_step (a := (8/20)) (w := (879/500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (11/100)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_8.2 qnode_9.1 s8 (by norm_num)
  have s10 : (245699/125000) ≤ savedMass (2*Real.pi*l) (10/20) :=
    saved_step (a := (9/20)) (w := (919/500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (9/100)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_9.2 qnode_10.1 s9 (by norm_num)
  have hc : |Real.cos (Real.pi*l)| ≤ (567/1000) := by
    apply (half_phase_linear l 1).trans
    have h : |l-((1:ℕ)+1/2)| ≤ (9/50) := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
    linarith only [h]
  apply sharp_energy_row (d := (245699/125000)) (by norm_num) hl (triangle_budget_box (b := (5521/5000)) hl (by norm_num) (by norm_num) (by norm_num)) hc (by convert s10 using 1; norm_num) (by norm_num)
  norm_num

private theorem band_168_174 {l : ℝ} (hl : (42/25) ≤ l) (hu : l ≤ (87/50)) :
    centeredEnergy l < l+vaalerEnergyConstant := by
  have s0 : (0:ℝ) ≤ savedMass (2*Real.pi*l) 0 := by simp [savedMass]
  have s1 : (77121/500000) ≤ savedMass (2*Real.pi*l) (1/20) :=
    saved_step (a := 0) (w := (451/1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (prefix_gain (by linarith [hl]) hu (by norm_num) (by norm_num))
      qnode_0 qnode_1.1 s0 (by norm_num)
  have s2 : (77121/500000) ≤ savedMass (2*Real.pi*l) (2/20) :=
    saved_step (a := (1/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_1.2 qnode_2.1 s1 (by norm_num)
  have s3 : (77121/500000) ≤ savedMass (2*Real.pi*l) (3/20) :=
    saved_step (a := (2/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_2.2 qnode_3.1 s2 (by norm_num)
  have s4 : (77121/500000) ≤ savedMass (2*Real.pi*l) (4/20) :=
    saved_step (a := (3/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_3.2 qnode_4.1 s3 (by norm_num)
  have s5 : (77121/500000) ≤ savedMass (2*Real.pi*l) (5/20) :=
    saved_step (a := (4/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_4.2 qnode_5.1 s4 (by norm_num)
  have s6 : (77121/500000) ≤ savedMass (2*Real.pi*l) (6/20) :=
    saved_step (a := (5/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_5.2 qnode_6.1 s5 (by norm_num)
  have s7 : (21993/50000) ≤ savedMass (2*Real.pi*l) (7/20) :=
    saved_step (a := (6/20)) (w := (789/1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (123/500)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_6.2 qnode_7.1 s6 (by norm_num)
  have s8 : (190927/200000) ≤ savedMass (2*Real.pi*l) (8/20) :=
    saved_step (a := (7/20)) (w := (59/40)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (81/500)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_7.2 qnode_8.1 s7 (by norm_num)
  have s9 : (1578131/1000000) ≤ savedMass (2*Real.pi*l) (9/20) :=
    saved_step (a := (8/20)) (w := (939/500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (39/500)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_8.2 qnode_9.1 s8 (by norm_num)
  have s10 : (2117411/1000000) ≤ savedMass (2*Real.pi*l) (10/20) :=
    saved_step (a := (9/20)) (w := (214/125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (3/25)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_9.2 qnode_10.1 s9 (by norm_num)
  have hc : |Real.cos (Real.pi*l)| ≤ (189/250) := by
    apply (half_phase_linear l 1).trans
    have h : |l-((1:ℕ)+1/2)| ≤ (6/25) := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
    linarith only [h]
  apply sharp_energy_row (d := (2117411/1000000)) (by norm_num) hl (triangle_budget_box (b := (10993/10000)) hl (by norm_num) (by norm_num) (by norm_num)) hc (by convert s10 using 1; norm_num) (by norm_num)
  norm_num

private theorem band_174_179 {l : ℝ} (hl : (87/50) ≤ l) (hu : l ≤ (179/100)) :
    centeredEnergy l < l+vaalerEnergyConstant := by
  have s0 : (0:ℝ) ≤ savedMass (2*Real.pi*l) 0 := by simp [savedMass]
  have s1 : (18639/125000) ≤ savedMass (2*Real.pi*l) (1/20) :=
    saved_step (a := 0) (w := (109/250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (prefix_gain (by linarith [hl]) hu (by norm_num) (by norm_num))
      qnode_0 qnode_1.1 s0 (by norm_num)
  have s2 : (18639/125000) ≤ savedMass (2*Real.pi*l) (2/20) :=
    saved_step (a := (1/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_1.2 qnode_2.1 s1 (by norm_num)
  have s3 : (18639/125000) ≤ savedMass (2*Real.pi*l) (3/20) :=
    saved_step (a := (2/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_2.2 qnode_3.1 s2 (by norm_num)
  have s4 : (18639/125000) ≤ savedMass (2*Real.pi*l) (4/20) :=
    saved_step (a := (3/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_3.2 qnode_4.1 s3 (by norm_num)
  have s5 : (18639/125000) ≤ savedMass (2*Real.pi*l) (5/20) :=
    saved_step (a := (4/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_4.2 qnode_5.1 s4 (by norm_num)
  have s6 : (38673/250000) ≤ savedMass (2*Real.pi*l) (6/20) :=
    saved_step (a := (5/20)) (w := (3/200)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (63/200)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_5.2 qnode_6.1 s5 (by norm_num)
  have s7 : (125553/250000) ≤ savedMass (2*Real.pi*l) (7/20) :=
    saved_step (a := (6/20)) (w := (24/25)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (57/250)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_6.2 qnode_7.1 s6 (by norm_num)
  have s8 : (106131/100000) ≤ savedMass (2*Real.pi*l) (8/20) :=
    saved_step (a := (7/20)) (w := (801/500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (141/1000)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_7.2 qnode_8.1 s7 (by norm_num)
  have s9 : (852363/500000) ≤ savedMass (2*Real.pi*l) (9/20) :=
    saved_step (a := (8/20)) (w := (969/500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (111/2000)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_8.2 qnode_9.1 s8 (by norm_num)
  have s10 : (2202111/1000000) ≤ savedMass (2*Real.pi*l) (10/20) :=
    saved_step (a := (9/20)) (w := (1579/1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (29/200)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_9.2 qnode_10.1 s9 (by norm_num)
  have hc : |Real.cos (Real.pi*l)| ≤ (1827/2000) := by
    apply (half_phase_linear l 1).trans
    have h : |l-((1:ℕ)+1/2)| ≤ (29/100) := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
    linarith only [h]
  apply sharp_energy_row (d := (2202111/1000000)) (by norm_num) hl (triangle_budget_box (b := (5479/5000)) hl (by norm_num) (by norm_num) (by norm_num)) hc (by convert s10 using 1; norm_num) (by norm_num)
  norm_num

private theorem band_179_186 {l : ℝ} (hl : (179/100) ≤ l) (hu : l ≤ (93/50)) :
    centeredEnergy l < l+vaalerEnergyConstant := by
  have s0 : (0:ℝ) ≤ savedMass (2*Real.pi*l) 0 := by simp [savedMass]
  have s1 : (35397/250000) ≤ savedMass (2*Real.pi*l) (1/20) :=
    saved_step (a := 0) (w := (207/500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (prefix_gain (by linarith [hl]) hu (by norm_num) (by norm_num))
      qnode_0 qnode_1.1 s0 (by norm_num)
  have s2 : (35397/250000) ≤ savedMass (2*Real.pi*l) (2/20) :=
    saved_step (a := (1/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_1.2 qnode_2.1 s1 (by norm_num)
  have s3 : (35397/250000) ≤ savedMass (2*Real.pi*l) (3/20) :=
    saved_step (a := (2/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_2.2 qnode_3.1 s2 (by norm_num)
  have s4 : (35397/250000) ≤ savedMass (2*Real.pi*l) (4/20) :=
    saved_step (a := (3/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_3.2 qnode_4.1 s3 (by norm_num)
  have s5 : (35397/250000) ≤ savedMass (2*Real.pi*l) (5/20) :=
    saved_step (a := (4/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_4.2 qnode_5.1 s4 (by norm_num)
  have s6 : (25557/125000) ≤ savedMass (2*Real.pi*l) (6/20) :=
    saved_step (a := (5/20)) (w := (169/1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (121/400)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_5.2 qnode_6.1 s5 (by norm_num)
  have s7 : (7497/12500) ≤ savedMass (2*Real.pi*l) (7/20) :=
    saved_step (a := (6/20)) (w := (273/250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (213/1000)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_6.2 qnode_7.1 s6 (by norm_num)
  have s8 : (595483/500000) ≤ savedMass (2*Real.pi*l) (8/20) :=
    saved_step (a := (7/20)) (w := (847/500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (247/2000)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_7.2 qnode_8.1 s7 (by norm_num)
  have s9 : (902251/500000) ≤ savedMass (2*Real.pi*l) (9/20) :=
    saved_step (a := (8/20)) (w := (231/125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (87/1000)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_8.2 qnode_9.1 s8 (by norm_num)
  have s10 : (1115191/500000) ≤ savedMass (2*Real.pi*l) (10/20) :=
    saved_step (a := (9/20)) (w := (169/125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (9/50)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_9.2 qnode_10.1 s9 (by norm_num)
  apply sharp_energy_row (d := (1115191/500000)) (by norm_num) hl (triangle_budget_box (b := (2733/2500)) hl (by norm_num) (by norm_num) (by norm_num)) (Real.abs_cos_le_one _) (by convert s10 using 1; norm_num) (by norm_num)
  norm_num

private theorem band_186_201 {l : ℝ} (hl : (93/50) ≤ l) (hu : l ≤ (201/100)) :
    centeredEnergy l < l+vaalerEnergyConstant := by
  have s0 : (0:ℝ) ≤ savedMass (2*Real.pi*l) 0 := by simp [savedMass]
  have s1 : (31293/250000) ≤ savedMass (2*Real.pi*l) (1/20) :=
    saved_step (a := 0) (w := (183/500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (prefix_gain (by linarith [hl]) hu (by norm_num) (by norm_num))
      qnode_0 qnode_1.1 s0 (by norm_num)
  have s2 : (31293/250000) ≤ savedMass (2*Real.pi*l) (2/20) :=
    saved_step (a := (1/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_1.2 qnode_2.1 s1 (by norm_num)
  have s3 : (31293/250000) ≤ savedMass (2*Real.pi*l) (3/20) :=
    saved_step (a := (2/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_2.2 qnode_3.1 s2 (by norm_num)
  have s4 : (31293/250000) ≤ savedMass (2*Real.pi*l) (4/20) :=
    saved_step (a := (3/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_3.2 qnode_4.1 s3 (by norm_num)
  have s5 : (31293/250000) ≤ savedMass (2*Real.pi*l) (5/20) :=
    saved_step (a := (4/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_4.2 qnode_5.1 s4 (by norm_num)
  have s6 : (8271/31250) ≤ savedMass (2*Real.pi*l) (6/20) :=
    saved_step (a := (5/20)) (w := (3/8)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (57/200)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_5.2 qnode_6.1 s5 (by norm_num)
  have s7 : (180379/250000) ≤ savedMass (2*Real.pi*l) (7/20) :=
    saved_step (a := (6/20)) (w := (631/500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (24/125)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_6.2 qnode_7.1 s6 (by norm_num)
  have s8 : (1350763/1000000) ≤ savedMass (2*Real.pi*l) (8/20) :=
    saved_step (a := (7/20)) (w := (1803/1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (99/1000)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_7.2 qnode_8.1 s7 (by norm_num)
  have s9 : (1856067/1000000) ≤ savedMass (2*Real.pi*l) (9/20) :=
    saved_step (a := (8/20)) (w := (761/500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (309/2000)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_8.2 qnode_9.1 s8 (by norm_num)
  have s10 : (519063/250000) ≤ savedMass (2*Real.pi*l) (10/20) :=
    saved_step (a := (9/20)) (w := (699/1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (51/200)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_9.2 qnode_10.1 s9 (by norm_num)
  apply sharp_energy_row (d := (519063/250000)) (by norm_num) hl (triangle_budget_box (b := (10897/10000)) hl (by norm_num) (by norm_num) (by norm_num)) (Real.abs_cos_le_one _) (by convert s10 using 1; norm_num) (by norm_num)
  norm_num

private theorem band_201_227 {l : ℝ} (hl : (201/100) ≤ l) (hu : l ≤ (227/100)) :
    centeredEnergy l < l+vaalerEnergyConstant := by
  have s0 : (0:ℝ) ≤ savedMass (2*Real.pi*l) 0 := by simp [savedMass]
  have s1 : (12141/125000) ≤ savedMass (2*Real.pi*l) (1/20) :=
    saved_step (a := 0) (w := (71/250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (prefix_gain (by linarith [hl]) hu (by norm_num) (by norm_num))
      qnode_0 qnode_1.1 s0 (by norm_num)
  have s2 : (12141/125000) ≤ savedMass (2*Real.pi*l) (2/20) :=
    saved_step (a := (1/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_1.2 qnode_2.1 s1 (by norm_num)
  have s3 : (12141/125000) ≤ savedMass (2*Real.pi*l) (3/20) :=
    saved_step (a := (2/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_2.2 qnode_3.1 s2 (by norm_num)
  have s4 : (12141/125000) ≤ savedMass (2*Real.pi*l) (4/20) :=
    saved_step (a := (3/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_3.2 qnode_4.1 s3 (by norm_num)
  have s5 : (12141/125000) ≤ savedMass (2*Real.pi*l) (5/20) :=
    saved_step (a := (4/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_4.2 qnode_5.1 s4 (by norm_num)
  have s6 : (12033/31250) ≤ savedMass (2*Real.pi*l) (6/20) :=
    saved_step (a := (5/20)) (w := (387/500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (99/400)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_5.2 qnode_6.1 s5 (by norm_num)
  have s7 : (95231/100000) ≤ savedMass (2*Real.pi*l) (7/20) :=
    saved_step (a := (6/20)) (w := (1567/1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (147/1000)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_6.2 qnode_7.1 s6 (by norm_num)
  have s8 : (147581/100000) ≤ savedMass (2*Real.pi*l) (8/20) :=
    saved_step (a := (7/20)) (w := (3/2)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (79/500)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_7.2 qnode_8.1 s7 (by norm_num)
  have s9 : (165011/100000) ≤ savedMass (2*Real.pi*l) (9/20) :=
    saved_step (a := (8/20)) (w := (21/40)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (543/2000)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_8.2 qnode_9.1 s8 (by norm_num)
  have s10 : (165011/100000) ≤ savedMass (2*Real.pi*l) (10/20) :=
    saved_step (a := (9/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_9.2 qnode_10.1 s9 (by norm_num)
  apply sharp_energy_row (d := (165011/100000)) (by norm_num) hl (triangle_budget_rising 2 (by norm_num; linarith) (by norm_num; linarith)) (Real.abs_cos_le_one _) (by convert s10 using 1; norm_num) (by norm_num)
  norm_num

private theorem band_227_274 {l : ℝ} (hl : (227/100) ≤ l) (hu : l ≤ (137/50)) :
    centeredEnergy l < l+vaalerEnergyConstant := by
  have s0 : (0:ℝ) ≤ savedMass (2*Real.pi*l) 0 := by simp [savedMass]
  have s1 : (2907/62500) ≤ savedMass (2*Real.pi*l) (1/20) :=
    saved_step (a := 0) (w := (17/125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (prefix_gain (by linarith [hl]) hu (by norm_num) (by norm_num))
      qnode_0 qnode_1.1 s0 (by norm_num)
  have s2 : (2907/62500) ≤ savedMass (2*Real.pi*l) (2/20) :=
    saved_step (a := (1/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_1.2 qnode_2.1 s1 (by norm_num)
  have s3 : (2907/62500) ≤ savedMass (2*Real.pi*l) (3/20) :=
    saved_step (a := (2/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_2.2 qnode_3.1 s2 (by norm_num)
  have s4 : (2907/62500) ≤ savedMass (2*Real.pi*l) (4/20) :=
    saved_step (a := (3/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_3.2 qnode_4.1 s3 (by norm_num)
  have s5 : (1121/8000) ≤ savedMass (2*Real.pi*l) (5/20) :=
    saved_step (a := (4/20)) (w := (247/1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (37/125)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_4.2 qnode_5.1 s4 (by norm_num)
  have s6 : (636001/1000000) ≤ savedMass (2*Real.pi*l) (6/20) :=
    saved_step (a := (5/20)) (w := (1333/1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (73/400)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_5.2 qnode_6.1 s5 (by norm_num)
  have s7 : (1043613/1000000) ≤ savedMass (2*Real.pi*l) (7/20) :=
    saved_step (a := (6/20)) (w := (563/500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (209/1000)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_6.2 qnode_7.1 s6 (by norm_num)
  have s8 : (1043613/1000000) ≤ savedMass (2*Real.pi*l) (8/20) :=
    saved_step (a := (7/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_7.2 qnode_8.1 s7 (by norm_num)
  have s9 : (1043613/1000000) ≤ savedMass (2*Real.pi*l) (9/20) :=
    saved_step (a := (8/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_8.2 qnode_9.1 s8 (by norm_num)
  have s10 : (1043613/1000000) ≤ savedMass (2*Real.pi*l) (10/20) :=
    saved_step (a := (9/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_9.2 qnode_10.1 s9 (by norm_num)
  by_cases hcut : l≤228/100
  · have hdist : |l-((2:ℕ)+1/2)|≤23/100 := by norm_num at *; rw [abs_le]; constructor <;> linarith
    have hcos : |Real.cos (Real.pi*l)|≤3.15*(23/100:ℝ) := le_trans (half_phase_linear l 2)
      (mul_le_mul_of_nonneg_left hdist (by norm_num))
    apply sharp_energy_row (d := (1043613/1000000)) (by norm_num) hl (triangle_budget_box (b := (2147/2000)) hl (by norm_num) (by norm_num) (by norm_num)) hcos (by convert s10 using 1; norm_num) (by norm_num)
    norm_num
  have hc : |Real.cos (Real.pi*l)| ≤ (189/250) := by
    apply (half_phase_linear l 2).trans
    have h : |l-((2:ℕ)+1/2)| ≤ (6/25) := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
    linarith only [h]
  apply sharp_energy_row (d := (1043613/1000000)) (by norm_num : 0<(228/100:ℝ)) (le_of_not_ge hcut) (triangle_budget_box (b := (2147/2000)) hl (by norm_num) (by norm_num) (by norm_num)) hc (by convert s10 using 1; norm_num) (by norm_num)
  norm_num

private theorem band_274_325 {l : ℝ} (hl : (137/50) ≤ l) (hu : l ≤ (13/4)) :
    centeredEnergy l < l+vaalerEnergyConstant := by
  have s0 : (0:ℝ) ≤ savedMass (2*Real.pi*l) 0 := by simp [savedMass]
  have s1 : 0 ≤ savedMass (2*Real.pi*l) (1/20) :=
    saved_step (a := 0) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_0 qnode_1.1 s0 (by norm_num)
  have s2 : 0 ≤ savedMass (2*Real.pi*l) (2/20) :=
    saved_step (a := (1/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_1.2 qnode_2.1 s1 (by norm_num)
  have s3 : 0 ≤ savedMass (2*Real.pi*l) (3/20) :=
    saved_step (a := (2/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_2.2 qnode_3.1 s2 (by norm_num)
  have s4 : 0 ≤ savedMass (2*Real.pi*l) (4/20) :=
    saved_step (a := (3/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_3.2 qnode_4.1 s3 (by norm_num)
  have s5 : (448357/1000000) ≤ savedMass (2*Real.pi*l) (5/20) :=
    saved_step (a := (4/20)) (w := (1183/1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (101/500)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_4.2 qnode_5.1 s4 (by norm_num)
  have s6 : (815521/1000000) ≤ savedMass (2*Real.pi*l) (6/20) :=
    saved_step (a := (5/20)) (w := (987/1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (9/40)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_5.2 qnode_6.1 s5 (by norm_num)
  have s7 : (815521/1000000) ≤ savedMass (2*Real.pi*l) (7/20) :=
    saved_step (a := (6/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_6.2 qnode_7.1 s6 (by norm_num)
  have s8 : (815521/1000000) ≤ savedMass (2*Real.pi*l) (8/20) :=
    saved_step (a := (7/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_7.2 qnode_8.1 s7 (by norm_num)
  have s9 : (815521/1000000) ≤ savedMass (2*Real.pi*l) (9/20) :=
    saved_step (a := (8/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_8.2 qnode_9.1 s8 (by norm_num)
  have s10 : (815521/1000000) ≤ savedMass (2*Real.pi*l) (10/20) :=
    saved_step (a := (9/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_9.2 qnode_10.1 s9 (by norm_num)
  by_cases hcut : l≤275/100
  · have hdist : |l-((2:ℕ)+1/2)|≤25/100 := by norm_num at *; rw [abs_le]; constructor <;> linarith
    have hcos : |Real.cos (Real.pi*l)|≤3.15*(25/100:ℝ) := le_trans (half_phase_linear l 2)
      (mul_le_mul_of_nonneg_left hdist (by norm_num))
    apply sharp_energy_row (d := (815521/1000000)) (by norm_num) hl (triangle_budget_box (b := (10609/10000)) hl (by norm_num) (by norm_num) (by norm_num)) hcos (by convert s10 using 1; norm_num) (by norm_num)
    norm_num
  apply sharp_energy_row (d := (815521/1000000)) (by norm_num : 0<(275/100:ℝ)) (le_of_not_ge hcut) (triangle_budget_box (b := (10609/10000)) hl (by norm_num) (by norm_num) (by norm_num)) (Real.abs_cos_le_one _) (by convert s10 using 1; norm_num) (by norm_num)
  norm_num

private theorem band_325_330 {l : ℝ} (hl : (13/4) ≤ l) (hu : l ≤ (33/10)) :
    centeredEnergy l < l+vaalerEnergyConstant := by
  have s0 : (0:ℝ) ≤ savedMass (2*Real.pi*l) 0 := by simp [savedMass]
  have s1 : 0 ≤ savedMass (2*Real.pi*l) (1/20) :=
    saved_step (a := 0) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_0 qnode_1.1 s0 (by norm_num)
  have s2 : 0 ≤ savedMass (2*Real.pi*l) (2/20) :=
    saved_step (a := (1/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_1.2 qnode_2.1 s1 (by norm_num)
  have s3 : 0 ≤ savedMass (2*Real.pi*l) (3/20) :=
    saved_step (a := (2/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_2.2 qnode_3.1 s2 (by norm_num)
  have s4 : (11799/50000) ≤ savedMass (2*Real.pi*l) (4/20) :=
    saved_step (a := (3/20)) (w := (621/1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (21/80)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_3.2 qnode_4.1 s3 (by norm_num)
  have s5 : (45909/50000) ≤ savedMass (2*Real.pi*l) (5/20) :=
    saved_step (a := (4/20)) (w := (9/5)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (1/10)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_4.2 qnode_5.1 s4 (by norm_num)
  have s6 : (308409/250000) ≤ savedMass (2*Real.pi*l) (6/20) :=
    saved_step (a := (5/20)) (w := (106/125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r := (6/25)) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      qnode_5.2 qnode_6.1 s5 (by norm_num)
  have s7 : (308409/250000) ≤ savedMass (2*Real.pi*l) (7/20) :=
    saved_step (a := (6/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_6.2 qnode_7.1 s6 (by norm_num)
  have s8 : (308409/250000) ≤ savedMass (2*Real.pi*l) (8/20) :=
    saved_step (a := (7/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_7.2 qnode_8.1 s7 (by norm_num)
  have s9 : (308409/250000) ≤ savedMass (2*Real.pi*l) (9/20) :=
    saved_step (a := (8/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_8.2 qnode_9.1 s8 (by norm_num)
  have s10 : (308409/250000) ≤ savedMass (2*Real.pi*l) (10/20) :=
    saved_step (a := (9/20)) (w := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro v hv; linarith only [Real.sin_le_one (2*Real.pi*l*v)])
      qnode_9.2 qnode_10.1 s9 (by norm_num)
  have hc : |Real.cos (Real.pi*l)| ≤ (63/80) := by
    apply (half_phase_linear l 3).trans
    have h : |l-((3:ℕ)+1/2)| ≤ (1/4) := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
    linarith only [h]
  apply sharp_energy_row (d := (308409/250000)) (by norm_num) hl (triangle_budget_rising 3 (by norm_num; linarith) (by norm_num; linarith)) hc (by convert s10 using 1; norm_num) (by norm_num)
  norm_num

theorem sharp_energy_large {l : ℝ} (hl : 3.3≤l) : centeredEnergy l<l+vaalerEnergyConstant := by
  have z (a b : ℝ) : ∀ v∈Icc a b, 0≤1-Real.sin (2*Real.pi*l*v) := fun v _ => sub_nonneg.mpr (Real.sin_le_one _)
  have hz : 0≤savedMass (2*Real.pi*l) 0 := by simp [savedMass]
  by_cases hu : l≤4.1
  · have h3 : 0≤savedMass (2*Real.pi*l) (3/20) := saved_step (a:=0) (w:=0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (z _ _) qnode_0 qnode_3.1 hz (by norm_num)
    have h4 : 0.26≤savedMass (2*Real.pi*l) (4/20) := saved_step (a:=3/20) (w:=0.69) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r:=0.255) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) qnode_3.2 qnode_4.1 h3 (by norm_num)
    have h5 : 0.44≤savedMass (2*Real.pi*l) (5/20) := saved_step (a:=4/20) (w:=0.48) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (trough_gain (r:=0.275) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) qnode_4.2 qnode_5.1 h4 (by norm_num)
    have he : 0.44≤savedMass (2*Real.pi*l) (10/20) := saved_step (a:=5/20) (w:=0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (z _ _) qnode_5.2 qnode_10.1 h5 (by norm_num)
    apply sharp_energy_row (d:=0.44) (by norm_num) hl (triangle_budget_large hl) (Real.abs_cos_le_one _)
      (by convert he using 1; norm_num) (by norm_num)
    norm_num
  · have he : 0≤savedMass (2*Real.pi*l) (10/20) := saved_step (a:=0) (w:=0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (z _ _) qnode_0 qnode_10.1 hz (by norm_num)
    apply sharp_energy_row (d:=0) (by norm_num : (0:ℝ)<4.1) (le_of_not_ge hu) (triangle_budget_large hl) (Real.abs_cos_le_one _)
      (by convert he using 1; norm_num) (by norm_num)
    norm_num

theorem sharp_energy_from_143 {l : ℝ} (hl : 143/100 ≤ l) : centeredEnergy l < l+vaalerEnergyConstant := by
  by_cases h150 : l ≤ (3/2)
  · exact band_143_150 (by linarith) h150
  by_cases h160 : l ≤ (8/5)
  · exact band_150_160 (by linarith) h160
  by_cases h168 : l ≤ (42/25)
  · exact band_160_168 (by linarith) h168
  by_cases h174 : l ≤ (87/50)
  · exact band_168_174 (by linarith) h174
  by_cases h179 : l ≤ (179/100)
  · exact band_174_179 (by linarith) h179
  by_cases h186 : l ≤ (93/50)
  · exact band_179_186 (by linarith) h186
  by_cases h201 : l ≤ (201/100)
  · exact band_186_201 (by linarith) h201
  by_cases h227 : l ≤ (227/100)
  · exact band_201_227 (by linarith) h227
  by_cases h274 : l ≤ (137/50)
  · exact band_227_274 (by linarith) h274
  by_cases h325 : l ≤ (13/4)
  · exact band_274_325 (by linarith) h325
  by_cases h330 : l ≤ (33/10)
  · exact band_325_330 (by linarith) h330
  exact sharp_energy_large (by linarith)

end TwinBrunSieve.Certificate90Vaaler
