import TwinBrunSieve.VaalerCellBounds

/-! Finite partition assembly for the actual folded energy integral. Every
positive-frequency cell is controlled by explicit endpoint boxes. -/
namespace TwinBrunSieve
open Set MeasureTheory
open scoped BigOperators

/-- A finite chain of cells, including the separately treated initial cell. -/
theorem vaalerFoldedIntegral_partition {p : ℕ → ℝ} {n : ℕ}
    (hp : ∀ k ≤ n, p k ∈ Ioc (0 : ℝ) (1/2))
    (hstep : ∀ k < n, p k ≤ p (k+1)) (hend : p n = 1/2) :
    (∫ v in (0 : ℝ)..(1/2 : ℝ), vaalerFoldedIntegrand v) =
      (∫ v in (0 : ℝ)..p 0, vaalerFoldedIntegrand v)+
        ∑ k ∈ Finset.range n, ∫ v in p k..p (k+1), vaalerFoldedIntegrand v := by
  have h0 := hp 0 (Nat.zero_le n)
  have hc : ∀ k < n, IntervalIntegrable vaalerFoldedIntegrand volume (p k) (p (k+1)) := by
    intro k hk
    exact vaalerFoldedIntegrand_subintervalIntegrable (hp k hk.le).1.le (hstep k hk)
      (by linarith [(hp (k+1) (by omega)).2])
  rw [intervalIntegral.sum_integral_adjacent_intervals hc,hend]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (vaalerFoldedIntegrand_subintervalIntegrable le_rfl h0.1.le (by linarith [h0.2]))
    (vaalerFoldedIntegrand_subintervalIntegrable h0.1.le h0.2 (by norm_num))).symm

/-- The first-cell bound and all later-cell bounds sum to a full enclosure. -/
theorem vaalerPartition_integral_bounds {p lo hi : ℕ → ℝ} {n : ℕ}
    (hp : ∀ k ≤ n, p k ∈ Ioc (0 : ℝ) (1/2))
    (hstep : ∀ k < n, p k ≤ p (k+1)) (hfirst : p 0 ≤ 1/4) (hend : p n = 1/2)
    (hcell : ∀ k < n,
      lo k ≤ (∫ v in p k..p (k+1), vaalerFoldedIntegrand v) ∧
        (∫ v in p k..p (k+1), vaalerFoldedIntegrand v) ≤ hi k) :
    (-2*Real.pi^2/3)*p 0+∑ k ∈ Finset.range n,lo k ≤
      (∫ v in (0 : ℝ)..(1/2 : ℝ), vaalerFoldedIntegrand v) ∧
    (∫ v in (0 : ℝ)..(1/2 : ℝ), vaalerFoldedIntegrand v) ≤
      -2*p 0+∑ k ∈ Finset.range n,hi k := by
  rw [vaalerFoldedIntegral_partition hp hstep hend]
  have h0 := vaalerInitialCell_integral_bounds (hp 0 (Nat.zero_le n)).1.le hfirst
  exact ⟨add_le_add h0.1 (Finset.sum_le_sum (fun k hk => (hcell k (Finset.mem_range.mp hk)).1)),
    add_le_add h0.2 (Finset.sum_le_sum (fun k hk => (hcell k (Finset.mem_range.mp hk)).2))⟩

noncomputable def vaalerPartitionLower (p L U qL : ℕ → ℝ) (n : ℕ) : ℝ :=
  (-2*Real.pi^2/3)*p 0+∑ k ∈ Finset.range n,
    (p (k+1)-p k)*vaalerCellLower (p k) (p (k+1)) (L k) (U k) (qL k)
noncomputable def vaalerPartitionUpper (p L U qU : ℕ → ℝ) (n : ℕ) : ℝ :=
  -2*p 0+∑ k ∈ Finset.range n,
    (p (k+1)-p k)*vaalerCellUpper (p k) (p (k+1)) (L k) (U k) (qU k)

/-- Endpoint certificates suffice; no assumption about cell interiors remains. -/
theorem vaalerPartition_box_bounds {p L U qL qU : ℕ → ℝ} {n : ℕ}
    (hp : ∀ k ≤ n, p k ∈ Ioc (0 : ℝ) (1/2))
    (hstep : ∀ k < n, p k ≤ p (k+1)) (hfirst : p 0 ≤ 1/4) (hend : p n = 1/2)
    (hbox : ∀ k < n, 0 ≤ L k ∧ L k ≤ vaalerJhatCore (p (k+1)) ∧
      vaalerJhatCore (p k) ≤ U k ∧ U k ≤ 1 ∧
      qL k ≤ vaalerJhatSlope (p k)/p k ∧
      vaalerJhatSlope (p (k+1))/p (k+1) ≤ qU k ∧ qU k ≤ 0) :
    vaalerPartitionLower p L U qL n ≤ (∫ v in (0 : ℝ)..(1/2 : ℝ), vaalerFoldedIntegrand v) ∧
      (∫ v in (0 : ℝ)..(1/2 : ℝ), vaalerFoldedIntegrand v) ≤ vaalerPartitionUpper p L U qU n := by
  apply vaalerPartition_integral_bounds hp hstep hfirst hend
  intro k hk
  obtain ⟨hL,hLj,hjU,hU,hqL,hqU,hqU0⟩ := hbox k hk
  exact vaalerCell_integral_box (hp k hk.le).1 (hstep k hk)
    (hp (k+1) (by omega)).2 hL hLj hjU hU hqL hqU hqU0

/-- Choosing exact endpoint data gives a finite enclosure with no numerical premise. -/
theorem vaalerPartition_exact_endpoint_bounds {p : ℕ → ℝ} {n : ℕ}
    (hp : ∀ k ≤ n, p k ∈ Ioc (0 : ℝ) (1/2))
    (hstep : ∀ k < n, p k ≤ p (k+1)) (hfirst : p 0 ≤ 1/4) (hend : p n = 1/2) :
    vaalerPartitionLower p (fun k => vaalerJhatCore (p (k+1)))
      (fun k => vaalerJhatCore (p k)) (fun k => vaalerJhatSlope (p k)/p k) n ≤
      (∫ v in (0 : ℝ)..(1/2 : ℝ), vaalerFoldedIntegrand v) ∧
    (∫ v in (0 : ℝ)..(1/2 : ℝ), vaalerFoldedIntegrand v) ≤
      vaalerPartitionUpper p (fun k => vaalerJhatCore (p (k+1)))
        (fun k => vaalerJhatCore (p k)) (fun k => vaalerJhatSlope (p (k+1))/p (k+1)) n := by
  apply vaalerPartition_box_bounds hp hstep hfirst hend
  intro k hk
  have ha := hp k hk.le
  have hb := hp (k+1) (by omega)
  have ha' : p k ∈ Ioo (0 : ℝ) 1 := ⟨ha.1,by linarith [ha.2]⟩
  have hb' : p (k+1) ∈ Ioo (0 : ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  exact ⟨(vaalerJhatCore_mem_Ioo hb').1.le,le_rfl,le_rfl,
    (vaalerJhatCore_mem_Ioo ha').2.le,le_rfl,le_rfl,
    (div_neg_of_neg_of_pos (vaalerJhatSlope_neg hb') hb.1).le⟩

/-- Integral enclosures transport through the positive energy coefficient. -/
theorem vaalerEnergyConstant_bounds_of_integral {lo hi : ℝ}
    (hl : lo ≤ ∫ v in (0 : ℝ)..(1/2 : ℝ), vaalerFoldedIntegrand v)
    (hu : (∫ v in (0 : ℝ)..(1/2 : ℝ), vaalerFoldedIntegrand v) ≤ hi) :
    4/3+(2/Real.pi^2)*lo ≤ vaalerEnergyConstant ∧
      vaalerEnergyConstant ≤ 4/3+(2/Real.pi^2)*hi := by
  have hc : 0 ≤ 2/Real.pi^2 := by positivity
  exact ⟨add_le_add_left (mul_le_mul_of_nonneg_left hl hc) _,
    add_le_add_left (mul_le_mul_of_nonneg_left hu hc) _⟩

/-- A final finite upper-bound comparison discharges the analytic energy goal. -/
theorem vaalerEnergyConstant_le_of_integral_bound {hi c : ℝ}
    (hu : (∫ v in (0 : ℝ)..(1/2 : ℝ), vaalerFoldedIntegrand v) ≤ hi)
    (hc : 4/3+(2/Real.pi^2)*hi ≤ c) : vaalerEnergyConstant ≤ c := by
  exact (vaalerEnergyConstant_bounds_of_integral le_rfl hu).2.trans hc

/-- There are n+1 total cells: one initial cell and n positive-frequency cells. -/
noncomputable def vaalerUniformPoint (n k : ℕ) : ℝ :=
  ((k : ℝ)+1)/(2*((n : ℝ)+1))

theorem vaalerUniformPoint_mem {n k : ℕ} (hk : k ≤ n) :
    vaalerUniformPoint n k ∈ Ioc (0 : ℝ) (1/2) := by
  have hd : 0 < 2*((n : ℝ)+1) := by positivity
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  constructor
  · exact div_pos (by positivity) hd
  · apply (div_le_iff₀ hd).mpr
    dsimp only
    linarith

theorem vaalerUniformPoint_mono (n : ℕ) : Monotone (vaalerUniformPoint n) := by
  intro k l hkl
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_add_right (by exact_mod_cast hkl) 1

theorem vaalerUniformPoint_last (n : ℕ) : vaalerUniformPoint n n = 1/2 := by
  unfold vaalerUniformPoint
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

theorem vaalerUniformPoint_first_le_quarter {n : ℕ} (hn : 1 ≤ n) :
    vaalerUniformPoint n 0 ≤ 1/4 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply (div_le_iff₀ (show 0 < 2*((n : ℝ)+1) by positivity)).mpr
  norm_num
  linarith

theorem vaalerUniformPoint_width (n k : ℕ) :
    vaalerUniformPoint n (k+1)-vaalerUniformPoint n k = 1/(2*((n : ℝ)+1)) := by
  simp only [vaalerUniformPoint,Nat.cast_add,Nat.cast_one]
  ring

/-- Unconditional analytic enclosure for every uniform mesh of at least two cells. -/
theorem vaalerUniform_exact_endpoint_bounds {n : ℕ} (hn : 1 ≤ n) :
    vaalerPartitionLower (vaalerUniformPoint n)
      (fun k => vaalerJhatCore (vaalerUniformPoint n (k+1)))
      (fun k => vaalerJhatCore (vaalerUniformPoint n k))
      (fun k => vaalerJhatSlope (vaalerUniformPoint n k)/vaalerUniformPoint n k) n ≤
      (∫ v in (0 : ℝ)..(1/2 : ℝ), vaalerFoldedIntegrand v) ∧
    (∫ v in (0 : ℝ)..(1/2 : ℝ), vaalerFoldedIntegrand v) ≤
      vaalerPartitionUpper (vaalerUniformPoint n)
        (fun k => vaalerJhatCore (vaalerUniformPoint n (k+1)))
        (fun k => vaalerJhatCore (vaalerUniformPoint n k))
        (fun k => vaalerJhatSlope (vaalerUniformPoint n (k+1))/vaalerUniformPoint n (k+1)) n :=
  vaalerPartition_exact_endpoint_bounds (fun _ hk => vaalerUniformPoint_mem hk)
    (fun k _ => vaalerUniformPoint_mono n (Nat.le_succ k))
    (vaalerUniformPoint_first_le_quarter hn) (vaalerUniformPoint_last n)

/-- A rational sufficient threshold for the target energy cap. The integral
upper bound is a premise and is not numerically discharged here. -/
theorem vaalerEnergyConstant_le_08988_of_integral
    (hu : (∫ v in (0 : ℝ)..(1/2 : ℝ), vaalerFoldedIntegrand v) ≤ -21444/10000) :
    vaalerEnergyConstant ≤ 8988/10000 := by
  apply vaalerEnergyConstant_le_of_integral_bound hu
  have hs : Real.pi^2 ≤ (31416/10000 : ℝ)^2 := by
    have h := mul_nonneg (sub_nonneg.mpr Real.pi_lt_d4.le)
      (show (0 : ℝ) ≤ 3.1416+Real.pi by positivity)
    nlinarith [h]
  have hd : 0 < Real.pi^2 := sq_pos_of_pos Real.pi_pos
  have h : (2*(-21444/10000 : ℝ))/Real.pi^2 ≤ 8988/10000-4/3 := by
    apply (div_le_iff₀ hd).mpr
    nlinarith [hs]
  rw [div_mul_eq_mul_div]
  linarith

/-- A uniform-mesh certificate reduces the target to endpoint inequalities
and one finite rational sum comparison. No interior or slope-order premise remains. -/
theorem vaalerUniform_energy_cap_of_boxes {n : ℕ} (hn : 1 ≤ n)
    {L U qL qU : ℕ → ℝ}
    (hbox : ∀ k < n, 0 ≤ L k ∧ L k ≤ vaalerJhatCore (vaalerUniformPoint n (k+1)) ∧
      vaalerJhatCore (vaalerUniformPoint n k) ≤ U k ∧ U k ≤ 1 ∧
      qL k ≤ vaalerJhatSlope (vaalerUniformPoint n k)/vaalerUniformPoint n k ∧
      vaalerJhatSlope (vaalerUniformPoint n (k+1))/vaalerUniformPoint n (k+1) ≤ qU k ∧ qU k ≤ 0)
    (hsum : vaalerPartitionUpper (vaalerUniformPoint n) L U qU n ≤ -21444/10000) :
    vaalerEnergyConstant ≤ 8988/10000 := by
  apply vaalerEnergyConstant_le_08988_of_integral
  exact (vaalerPartition_box_bounds (fun _ hk => vaalerUniformPoint_mem hk)
    (fun k _ => vaalerUniformPoint_mono n (Nat.le_succ k))
    (vaalerUniformPoint_first_le_quarter hn) (vaalerUniformPoint_last n) hbox).2.trans hsum

end TwinBrunSieve
