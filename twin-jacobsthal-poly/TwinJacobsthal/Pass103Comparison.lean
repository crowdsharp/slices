import TwinJacobsthal.Pass103Rows
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace TwinJacobsthal.Pass102.J0Mesh
noncomputable section
attribute [local irreducible] lower upper stateLo stateHi

private theorem floor_real (a b : ℕ) (hb : 0<b) : ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b := by
  apply (le_div_iff₀ (by exact_mod_cast hb)).mpr
  exact_mod_cast Nat.div_mul_le_self a b

private theorem ceil_real (a b : ℕ) (hb : 0<b) : (a:ℝ)/b ≤ (ceilDiv a b:ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hb)).mpr
  exact_mod_cast ceil_bound a b hb

private theorem lower_sample (n i : ℕ) {y : ℝ} (hy : n≤y) :
    ((n*i^2/grid^2:ℕ):ℝ) ≤ y*(i:ℝ)^2/(grid:ℝ)^2 := by
  have h := floor_real (n*i^2) (grid^2) (by decide)
  push_cast at h
  exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hy (sq_nonneg _)) (sq_nonneg _))

private theorem upper_sample (n i : ℕ) {y : ℝ} (hy : y≤n) :
    y*(i:ℝ)^2/(grid:ℝ)^2 ≤ (ceilDiv (n*i^2) (grid^2):ℝ) := by
  have h := ceil_real (n*i^2) (grid^2) (by decide)
  push_cast at h
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hy (sq_nonneg _)) (sq_nonneg _)).trans h

/-- In mesh coordinates the state decrement on a unit cell is bracketed by the
two integer losses. Only the delayed endpoints are used. -/
theorem loss_bracket {k : ℕ} (hk : grid≤k) {c j : ℝ}
    (hc : (k:ℝ)≤c) (hc' : c≤(k:ℝ)+1)
    (hj : (lower (k-grid):ℝ) ≤ j) (hj' : j ≤ upper (k+1-grid)) :
    (lossLo k:ℝ) ≤ 2*(grid:ℝ)^2*j/c^3 ∧
    2*(grid:ℝ)^2*j/c^3 ≤ (lossHi k:ℝ) := by
  have hg : 0<(grid:ℝ) := by norm_num [grid]
  have hk0 : 0<k := Nat.lt_of_lt_of_le (by decide : 0<grid) hk
  have hkr : 0<(k:ℝ) := by exact_mod_cast hk0
  have hc0 : 0<c := hkr.trans_le hc
  have hj0 : 0≤j := (Nat.cast_nonneg _).trans hj
  have hgN : 0<grid := by decide
  have h1 := floor_real (2*grid^3*lower (k-grid)) ((k+1)^3*grid) (by positivity)
  have h2 := ceil_real (2*grid^3*upper (k+1-grid)) (k^3*grid) (by positivity)
  change (lossLo k:ℝ) ≤ _ at h1
  change _ ≤ (lossHi k:ℝ) at h2
  push_cast at h1 h2
  constructor
  · apply h1.trans
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hmul := mul_le_mul hj (pow_le_pow_left₀ hc0.le hc' 3) (pow_nonneg hc0.le _) hj0
    linear_combination (2*(grid:ℝ)^3)*hmul
  · apply le_trans _ h2
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hmul := mul_le_mul hj' (pow_le_pow_left₀ hkr.le hc 3) (pow_nonneg hkr.le _) (Nat.cast_nonneg _)
    linear_combination (2*(grid:ℝ)^3)*hmul

/-- J and Y are in the table's ordinate units and the independent variable is
the mesh index. A quadratic start, monotonicity of J and a unit-cell mean
value identity suffice for every archived enclosure. -/
theorem enclose_nodes (J Y : ℝ → ℝ)
    (hrel : ∀ i : ℕ, i≤10240 → J i = Y i*(i:ℝ)^2/(grid:ℝ)^2)
    (hstart : ∀ i : ℕ, i≤grid → (cLower:ℝ)≤Y i ∧ Y i≤cUpper)
    (hmono : MonotoneOn J (Set.Icc 0 10240))
    (hstep : ∀ k : ℕ, grid≤k → k+1≤10240 → ∃ c : ℝ, (k:ℝ)≤c ∧ c≤(k:ℝ)+1 ∧
      Y k-Y (k+1:ℕ)=2*(grid:ℝ)^2*J (c-grid)/c^3) :
    ∀ i : ℕ, i≤10240 → ((stateLo i:ℝ)≤Y i ∧ Y i≤stateHi i) ∧
      ((lower i:ℝ)≤J i ∧ J i≤upper i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases h : i≤grid
    · obtain ⟨hl,hu,sl,su⟩ := initial_row h
      rw [sl,su,hl,hu,hrel i hi]
      exact ⟨hstart i h,lower_sample _ _ (hstart i h).1,upper_sample _ _ (hstart i h).2⟩
    · obtain ⟨k,rfl⟩ : ∃ k, i=k+1 := ⟨i-1,by omega⟩
      have hk : grid≤k := by omega
      have hg : 0<grid := by decide
      have H := ih k (by omega) (by omega)
      have A := (ih (k-grid) (by omega) (by omega)).2.1
      have B := (ih (k+1-grid) (by omega) (by omega)).2.2
      obtain ⟨c,hc,hc',he⟩ := hstep k hk hi
      have hk' : grid≤k+1 := by omega
      rw [Nat.cast_sub hk] at A
      rw [Nat.cast_sub hk',Nat.cast_add_one] at B
      have hd : (grid:ℝ)≤k := by exact_mod_cast hk
      have Hmax : (k:ℝ)+1≤10240 := by exact_mod_cast hi
      have G : 0≤(grid:ℝ) := Nat.cast_nonneg _
      have low := A.trans (hmono (a:=(k:ℝ)-grid) (b:=c-grid) ⟨by linarith,by linarith⟩
        ⟨by linarith,by linarith⟩ (by linarith))
      have upp := (hmono (a:=c-grid) (b:=(k:ℝ)+1-grid) ⟨by linarith,by linarith⟩
        ⟨by linarith,by linarith⟩ (by linarith)).trans B
      obtain ⟨L,U⟩ := loss_bracket hk hc hc' low upp
      obtain ⟨b1,b2,s1,s2,l,u⟩ := advanced_row hk hi
      have S : (stateLo (k+1):ℝ)≤Y (k+1:ℕ) ∧ Y (k+1:ℕ)≤stateHi (k+1) := by
        rw [s1,s2,Nat.cast_sub b1,Nat.cast_sub b2]
        constructor <;> linarith only [he,L,U,H.1.1,H.1.2]
      refine ⟨S,?_,?_⟩
      · rw [l,Nat.cast_max]
        apply max_le
        · apply H.2.1.trans
          apply hmono <;> simp only [Nat.cast_add_one,Set.mem_Icc] <;> first | constructor <;> linarith | linarith
        · rw [hrel _ hi]
          exact lower_sample _ _ S.1
      · rw [u,Nat.cast_max,hrel _ hi]
        exact (upper_sample _ _ S.2).trans (le_max_right _ _)

end
end TwinJacobsthal.Pass102.J0Mesh
