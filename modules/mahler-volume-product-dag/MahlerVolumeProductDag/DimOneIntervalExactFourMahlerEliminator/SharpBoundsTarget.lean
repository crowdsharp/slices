import MahlerVolumeProductDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

open Set MeasureTheory

namespace MahlerVolumeProductDag.DimOneIntervalExactFourMahlerEliminator

private theorem coord_eq (x : Fin 1 → ℝ) (i : Fin 1) : x i = x 0 :=
  congrArg x (Subsingleton.elim i 0)

private def box (r : ℝ) : Set (Fin 1 → ℝ) := Icc (fun _ => -r) (fun _ => r)

private theorem mem_box (r : ℝ) (x : Fin 1 → ℝ) : x ∈ box r ↔ x 0 ∈ Icc (-r) r := by
  change ((∀ i, -r ≤ x i) ∧ (∀ i, x i ≤ r)) ↔ (-r ≤ x 0 ∧ x 0 ≤ r)
  exact ⟨fun h => ⟨h.1 0, h.2 0⟩, fun h =>
    ⟨fun i => (coord_eq x i).symm ▸ h.1, fun i => (coord_eq x i).symm ▸ h.2⟩⟩

private theorem eq_box {K : Set (Fin 1 → ℝ)} (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : Fin 1 → ℝ) ∈ interior K) (hsym : ∀ x ∈ K, -x ∈ K) :
    ∃ r > 0, K = box r := by
  let f : (Fin 1 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => x 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hfc : Continuous f := continuous_apply 0
  rcases (hK.image hfc).exists_isGreatest ⟨0, 0, interior_subset h0, rfl⟩ with ⟨r, hr⟩
  have hconst : Continuous (fun t : ℝ => (fun _ : Fin 1 => t)) :=
    continuous_pi fun _ => continuous_id
  have hopen : IsOpen ((fun t : ℝ => (fun _ : Fin 1 => t)) ⁻¹' interior K) :=
    isOpen_interior.preimage hconst
  have hzero : (0 : ℝ) ∈ (fun t : ℝ => (fun _ : Fin 1 => t)) ⁻¹' interior K := h0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  have hsmall : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have hp : 0 < r := lt_of_lt_of_le (by linarith : 0 < ε / 2)
    (hr.2 ⟨fun _ => ε / 2, interior_subset (hball hsmall), rfl⟩)
  have hneg : ∀ t ∈ f '' K, -t ∈ f '' K := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, hsym x hx, rfl⟩
  have himg : f '' K = Icc (-r) r := by
    apply Subset.antisymm
    · intro t ht
      exact ⟨neg_le.mp (hr.2 (hneg t ht)), hr.2 ht⟩
    · exact (hconv.linear_image f).ordConnected.out (hneg r hr.1) hr.1
  refine ⟨r, hp, Set.ext fun x => ?_⟩
  rw [mem_box]
  rw [← himg]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, he⟩
    have hyx : y = x := funext fun i => (coord_eq y i).trans (he.trans (coord_eq x i).symm)
    exact hyx ▸ hy

private theorem polar_box {r : ℝ} (hr : 0 < r) :
    {y : Fin 1 → ℝ | ∀ x ∈ box r, (∑ i : Fin 1, x i * y i) ≤ 1} = box r⁻¹ := by
  ext y
  rw [mem_box]
  change (∀ x ∈ box r, (∑ i : Fin 1, x i * y i) ≤ 1) ↔ y 0 ∈ Icc (-r⁻¹) r⁻¹
  simp only [Fin.sum_univ_one]
  have hneg : (fun _ : Fin 1 => -r) ∈ box r := (mem_box _ _).mpr ⟨le_rfl, by linarith⟩
  have hpos : (fun _ : Fin 1 => r) ∈ box r := (mem_box _ _).mpr ⟨by linarith, le_rfl⟩
  have hinv : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  constructor
  · intro h
    have upper : y 0 ≤ 1 / r := (le_div_iff₀ hr).mpr (by simpa [mul_comm] using h _ hpos)
    have lower : -y 0 ≤ 1 / r := (le_div_iff₀ hr).mpr (by simpa [mul_comm] using h _ hneg)
    exact ⟨by rw [← one_div]; linarith, by simpa [one_div] using upper⟩
  · intro hy x hx
    obtain ⟨hl, hu⟩ := (mem_box r x).mp hx
    rcases le_total 0 (y 0) with hp | hn
    · calc
        x 0 * y 0 ≤ r * y 0 := mul_le_mul_of_nonneg_right hu hp
        _ ≤ r * r⁻¹ := mul_le_mul_of_nonneg_left hy.2 hr.le
        _ = 1 := hinv
    · calc
        x 0 * y 0 ≤ (-r) * y 0 := mul_le_mul_of_nonpos_right hl hn
        _ = r * (-y 0) := by ring
        _ ≤ r * r⁻¹ := mul_le_mul_of_nonneg_left (neg_le.mp hy.1) hr.le
        _ = 1 := hinv

private theorem vol_box {r : ℝ} (hr : 0 ≤ r) : (volume (box r)).toReal = r - (-r) := by
  unfold box
  rw [Real.volume_Icc_pi_toReal (fun _ => by linarith), Fin.prod_univ_one]

theorem d1_mahler_vol_prod_4_ok : Specs.DimOneIntervalExactFourMahlerEliminatorSpec := by
  intro K hK hconv h0 hsym
  obtain ⟨r, hr, rfl⟩ := eq_box hK hconv h0 hsym
  rw [polar_box hr, vol_box hr.le, vol_box (inv_nonneg.mpr hr.le)]
  simp only [Nat.factorial_one, Nat.cast_one, div_one]
  calc
    (4 : ℝ) = 4 * (r * r⁻¹) := by rw [mul_inv_cancel₀ hr.ne', mul_one]
    _ = (r - -r) * (r⁻¹ - -r⁻¹) := by ring
    _ ≤ (r - -r) * (r⁻¹ - -r⁻¹) := le_rfl

end MahlerVolumeProductDag.DimOneIntervalExactFourMahlerEliminator
