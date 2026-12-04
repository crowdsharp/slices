import TwinJacobsthal.Pass137TriangleCells
import TwinJacobsthal.Pass136PairGain

namespace TwinJacobsthal.Pass137
open Goldbach Goldbach.ArithmeticSupports Goldbach.LogDP Pass103 Pass104 Pass105 Pass136
noncomputable section
set_option maxHeartbeats 5000000

def residual (X : ℝ) (i j : ℕ) : ℝ := max 0 (X-edge (i+1)-edge (j+1))

def triangleFloor (X : ℝ) : ℝ :=
  (197/2500)*(∑ i ∈ Finset.range 32, ∑ j ∈ Finset.range 32,
    residual X i j ^ 2 * massFloor i * massFloor j) - 3/10^6

theorem triangle_pair_floor {q : ℕ} (hq : Real.exp 600000+1 ≤ (q:ℝ)) {X : ℝ}
    (hx : 2 ≤ X) (ht : X ≤ 3) : triangleFloor X ≤ pairLayer q ((q:ℝ)^X) := by
  let W := (q:ℝ)^X
  let I := Finset.range 32
  let A := I.biUnion (cell q)
  let B := primeJWindow q W
  let m := fun i => ∑ p ∈ cell q i, jWeight p
  let F := fun ds : Finset ℕ => (∏ p ∈ ds,jWeight p)*(sieveV q*J0Inclusive (W/(primeProduct ds:ℝ)))
  let G := fun p r => if p≠r then F {p,r} else 0
  let E := fun p r => (1/10^6)*(jWeight p*jWeight r) + (if p=r then (jWeight p)^2 else 0)
  have hq1 : 1 < (q:ℝ) := by linarith [Real.add_one_le_exp (600000:ℝ)]
  have hqn : 1 < q := by exact_mod_cast hq1
  have hq0 : 0 < (q:ℝ) := by linarith
  have hqbig := Pass127.high_cutoff_size hq
  have hW : 0 < W := Real.rpow_pos_of_pos hq0 _
  have hdisj : (I : Set ℕ).PairwiseDisjoint (cell q) := by
    intro i _ j _ hij
    exact cells_disjoint hqn hij
  have hAB₂ : A ⊆ primeJWindow q ((q:ℝ)^(2:ℝ)) := by
    intro p hp
    obtain ⟨i,hi,hpi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hpr,hlo,hhi⟩ := (mem_cell hqn).mp hpi
    have hie : edge (i+1) ≤ 2 := by
      have hi' := Finset.mem_range.mp hi
      unfold edge
      push_cast
      have hn : (i:ℝ) ≤ 31 := by exact_mod_cast (show i ≤ 31 by omega)
      linarith
    have hqi : (q:ℝ) ≤ (q:ℝ)^edge i := by
      nth_rw 1 [← Real.rpow_one (q:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hq1.le (by unfold edge; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])
    exact (mem_primeJWindow (Real.rpow_nonneg hq0.le _)).mpr
      ⟨hpr,hqi.trans hlo.le,hhi.trans (Real.rpow_le_rpow_of_exponent_le hq1.le hie)⟩
  have hAB : A ⊆ B := by
    intro p hp
    obtain ⟨hpr,hlo,hhi⟩ := (mem_primeJWindow (Real.rpow_nonneg hq0.le _)).mp (hAB₂ hp)
    exact (mem_primeJWindow hW.le).mpr ⟨hpr,hlo,hhi.trans (Real.rpow_le_rpow_of_exponent_le hq1.le hx)⟩
  have hj : ∀ p ∈ B, 0 ≤ jWeight p := by
    intro p hp
    have hm := (mem_primeJWindow hW.le).mp hp
    exact jWeight_nonneg (by exact_mod_cast (show (3:ℝ) ≤ p by linarith [hm.2.1]))
  have hjb : ∀ p ∈ A, jWeight p ≤ 1/10^8 := by
    intro p hp
    have hm := (mem_primeJWindow hW.le).mp (hAB hp)
    unfold jWeight
    exact (div_le_iff₀ (by linarith only [hqbig,hm.2.1])).mpr (by linarith only [hqbig,hm.2.1])
  have hmass : (∑ p ∈ A,jWeight p) ≤ 2 := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg hAB₂ ?_).trans
    · have h := (abs_le.mp (prefix_mass hq (by norm_num : (1:ℝ) ≤ 2))).2
      change (∑ p ∈ primeJWindow q ((q:ℝ)^(2:ℝ)),jWeight p) - _ ≤ _ at h
      linarith only [h,Real.log_two_lt_d9]
    · intro p hp _
      have hm := (mem_primeJWindow (Real.rpow_nonneg hq0.le _)).mp hp
      exact jWeight_nonneg (by exact_mod_cast (show (3:ℝ) ≤ p by linarith [hm.2.1]))
  have hdiag : (∑ p ∈ A,(jWeight p)^2) ≤ 2/10^8 := by
    calc
      _ ≤ ∑ p ∈ A,(1/10^8)*jWeight p := Finset.sum_le_sum (fun p hp => by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hjb p hp) (hj p (hAB hp)))
      _ ≤ _ := by rw [← Finset.mul_sum]; linarith only [hmass]
  have hpoint : ∀ i ∈ I, ∀ j ∈ I, ∀ p ∈ cell q i, ∀ r ∈ cell q j,
      (1576/10000)*residual X i j^2*(jWeight p*jWeight r) ≤ G p r + E p r := by
    intro i hi j hj' p hp r hr
    have hpA := Finset.mem_biUnion.mpr ⟨i,hi,hp⟩
    have hrA := Finset.mem_biUnion.mpr ⟨j,hj',hr⟩
    have hw := mul_nonneg (hj p (hAB hpA)) (hj r (hAB hrA))
    have hres : residual X i j ≤ 1 := by
      unfold residual edge
      push_cast
      exact max_le (by norm_num) (by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i),(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
    have hrn : 0 ≤ residual X i j := le_max_left _ _
    have hc : (1576/10000:ℝ) ≤ coefficient-18/10^6 := by
      unfold coefficient
      linarith only [initial_coefficient.1]
    by_cases hne : p=r
    · subst r
      simp only [G,E,ne_eq,not_true_eq_false,if_false,if_true]
      have hh := pow_le_pow_left₀ hrn hres 2
      have hcc : (1576/10000:ℝ)*residual X i j^2 ≤ 1 := by linarith
      nlinarith only [mul_le_of_le_one_left hw hcc,
        mul_nonneg (by norm_num : (0:ℝ) ≤ 1/10^6) hw]
    · rw [show G p r = F {p,r} by simp [G,hne],show E p r = (1/10^6)*(jWeight p*jWeight r) by simp [E,hne]]
      have hJ0 := mul_nonneg (sieveV_pos q).le (J0Inclusive_nonneg (W/((p:ℝ)*r)))
      have hker : (1576/10000)*residual X i j^2-1/10^6 ≤ sieveV q*J0Inclusive (W/((p:ℝ)*r)) := by
        by_cases hz : residual X i j = 0
        · rw [hz]
          linarith
        have hh : 0 < residual X i j := lt_of_le_of_ne hrn (Ne.symm hz)
        have he : residual X i j = X-edge (i+1)-edge (j+1) := by
          unfold residual at hh ⊢
          rw [max_eq_right]
          by_contra! hn
          rw [max_eq_left hn.le] at hh
          exact (lt_irrefl 0) hh
        have hp' := (mem_cell hqn).mp hp
        have hr' := (mem_cell hqn).mp hr
        have hp0 : 0 < (p:ℝ) := (Real.rpow_pos_of_pos hq0 _).trans hp'.2.1
        have hr0 : 0 < (r:ℝ) := (Real.rpow_pos_of_pos hq0 _).trans hr'.2.1
        have hpL := Real.log_le_log hp0 hp'.2.2
        have hrL := Real.log_le_log hr0 hr'.2.2
        rw [Real.log_rpow hq0] at hpL hrL
        have hL := Real.log_pos hq1
        let Y := X-(Real.log p+Real.log r)/Real.log q
        have hY : residual X i j ≤ Y := by
          rw [he]
          dsimp [Y]
          have hd := (div_le_iff₀ hL).mpr (show Real.log p+Real.log r ≤
              (edge (i+1)+edge (j+1))*Real.log q by linarith only [hpL,hrL])
          linarith only [hd]
        have hylog : Real.log (W/((p:ℝ)*r)) = Y*Real.log q := by
          rw [Real.log_div hW.ne' (mul_pos hp0 hr0).ne',Real.log_mul hp0.ne' hr0.ne']
          unfold W Y
          rw [Real.log_rpow hq0]
          field_simp [hL.ne'] <;> ring
        have hY0 := hrn.trans hY
        have hWpr : 1 ≤ W/((p:ℝ)*r) := by
          apply (Real.log_nonneg_iff (div_pos hW (mul_pos hp0 hr0))).mp
          rw [hylog]
          exact mul_nonneg hY0 hL.le
        have hJ := (directional_zeroth_high hq hY0 hWpr hylog).1
        have hsq := pow_le_pow_left₀ hrn hY 2
        have hc0 : (0:ℝ) ≤ coefficient-18/10^6 := by linarith only [hc]
        linarith only [hJ,mul_le_mul hc hsq (sq_nonneg _) hc0]
      simp only [F,primeProduct,Finset.prod_insert (Finset.not_mem_singleton.mpr hne),Finset.prod_singleton,Nat.cast_mul]
      linarith only [mul_le_mul_of_nonneg_right hker hw]
  have hrect : ∀ i ∈ I, ∀ j ∈ I,
      (1576/10000)*residual X i j^2*m i*m j ≤ ∑ p ∈ cell q i, ∑ r ∈ cell q j, (G p r + E p r) := by
    intro i hi j hj'
    dsimp [m]
    rw [mul_assoc, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    apply Finset.sum_le_sum
    intro r hr
    simpa only [mul_assoc] using hpoint i hi j hj' p hp r hr
  have hrect' : ∀ i ∈ I, ∀ j ∈ I,
      (1576/10000)*(residual X i j^2*massFloor i*massFloor j) ≤
        ∑ p ∈ cell q i, ∑ r ∈ cell q j, (G p r + E p r) := by
    intro i hi j hj'
    have hm := cell_mass_floor hq (Finset.mem_range.mp hi)
    have hn := cell_mass_floor hq (Finset.mem_range.mp hj')
    have hmi : 0 ≤ massFloor i := by unfold massFloor; positivity
    have hmj : 0 ≤ massFloor j := by unfold massFloor; positivity
    calc
      _ = (1576/10000)*residual X i j^2*(massFloor i*massFloor j) := by ring
      _ ≤ (1576/10000)*residual X i j^2*(m i*m j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hm hn hmj (hmi.trans hm)) (by positivity)
      _ ≤ _ := by simpa only [mul_assoc] using hrect i hi j hj'
  have ht' := Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (hrect' i hi))
  simp_rw [← Finset.mul_sum] at ht'
  have hsplit : (∑ i ∈ I, ∑ j ∈ I, ∑ p ∈ cell q i, ∑ r ∈ cell q j,(G p r+E p r)) =
      ∑ p ∈ A, ∑ r ∈ A,(G p r+E p r) := by
    unfold A
    rw [Finset.sum_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    exact (Finset.sum_biUnion hdisj).symm
  rw [hsplit] at ht'
  simp only [Finset.sum_add_distrib] at ht'
  have hG : (∑ p ∈ A,∑ r ∈ A,G p r) = 2*∑ ds ∈ A.powersetCard 2,F ds := by
    unfold G
    rw [← orderedSubsetSum_two,orderedSubsetSum_factorial]
    norm_num
  have hE : (∑ p ∈ A,∑ r ∈ A,E p r) ≤ 402/10^8 := by
    unfold E
    simp only [Finset.sum_add_distrib]
    have he : ∀ p ∈ A, (∑ r ∈ A,if p=r then (jWeight p)^2 else 0) = (jWeight p)^2 := by
      intro p hp
      simp [eq_comm,hp]
    rw [Finset.sum_congr rfl he]
    have hprod : (∑ p ∈ A,∑ r ∈ A, (1/10^6)*(jWeight p*jWeight r)) =
        (1/10^6)*(∑ p ∈ A,jWeight p)^2 := by
      simp_rw [← mul_assoc,← Finset.mul_sum]
      rw [← Finset.sum_mul, Finset.sum_mul]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [← Finset.sum_mul, ← sq]
    rw [hprod]
    have hh := pow_le_pow_left₀ (Finset.sum_nonneg (fun p hp => hj p (hAB hp))) hmass 2
    linarith only [hh,hdiag]
  rw [hG] at ht'
  have hF : (∑ ds ∈ A.powersetCard 2,F ds) ≤ pairLayer q W := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro ds hd
      exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_powersetCard.mp hd).1.trans hAB,(Finset.mem_powersetCard.mp hd).2⟩
    · intro ds hd _
      exact mul_nonneg (Finset.prod_nonneg (fun p hp => hj p ((Finset.mem_powersetCard.mp hd).1 hp)))
        (mul_nonneg (sieveV_pos q).le (J0Inclusive_nonneg _))
  unfold triangleFloor
  change (197/2500)*(∑ i ∈ I, ∑ j ∈ I, residual X i j^2*massFloor i*massFloor j)-3/10^6 ≤ _
  linarith only [ht',hE,hF]

end
end TwinJacobsthal.Pass137
