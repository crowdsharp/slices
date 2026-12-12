import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Alon–Boppana asymptotic floor (`d = 4`):
    for every `ε > 0`, there exists `N0` such that every `4`-regular graph on `n ≥ N0` vertices
    has a nonzero mean-zero vector with Rayleigh quotient `≥ C - ε` (sharp `2 √(4-1)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    N0 ≤ n →
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = 4) →
    ∃ x : Fin n → ℝ, (∑ u : Fin n, x u) = 0 ∧ (∑ u : Fin n, (x u) ^ 2) = 1 ∧
      C - ε ≤ ∑ u : Fin n, ∑ v : Fin n, if adj u v = true then x u * x v else 0

end SharpBounds

namespace SharpBounds
private noncomputable def layer (d : ℝ) (r : ℕ) (s : ℝ) (j : ℕ) : ℝ :=
  (d + (d - 2) * (j : ℝ)) * ((r + 1 - j : ℕ) : ℝ) / s ^ j

private noncomputable def score (r : ℕ) (s : ℝ) : ℝ := 2*s*((r:ℝ)/(r+1))

private theorem layer_nonneg {d s : ℝ} (hd : 2 ≤ d) (hs : 0 ≤ s)
    (r j : ℕ) : 0 ≤ layer d r s j := by
  unfold layer
  exact div_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (pow_nonneg hs _)

private theorem layer_zero {d s : ℝ} {r j : ℕ} (h : r < j) :
    layer d r s j = 0 := by
  simp [layer, show r+1-j=0 by omega]

private theorem layer_step {d s : ℝ} (hd : 2 ≤ d) (hs : 1 ≤ s) (hsq : s^2=d-1)
    (r j : ℕ) : layer d r s (j+1) ≤ layer d r s j := by
  have hs' : 0 < s := by linarith
  have hds : 2*s ≤ d := by nlinarith [sq_nonneg (s-1)]
  have ha : d+(d-2)*((j:ℝ)+1) ≤ s*(d+(d-2)*(j:ℝ)) := by
    have h1 : d+(d-2) ≤ s*d := by
      have h := mul_le_mul_of_nonneg_left hds hs'.le
      nlinarith
    have h2 : (d-2)*(j:ℝ) ≤ s*((d-2)*(j:ℝ)) := by
      simpa using mul_le_mul_of_nonneg_right hs
        (mul_nonneg (sub_nonneg.mpr hd) (Nat.cast_nonneg j))
    linarith only [h1,h2]
  have hclip : ((r+1-(j+1):ℕ):ℝ) ≤ ((r+1-j:ℕ):ℝ) := by exact_mod_cast (show r+1-(j+1)≤r+1-j by omega)
  unfold layer
  rw [pow_succ, Nat.cast_add, Nat.cast_one]
  have he : (d+(d-2)*(j:ℝ))*((r+1-j:ℕ):ℝ)/s^j =
      (s*(d+(d-2)*(j:ℝ)))*((r+1-j:ℕ):ℝ)/(s^j*s) := by
    field_simp
    <;> ring
  rw [he]
  apply (div_le_div_iff_of_pos_right (mul_pos (pow_pos hs' _) hs')).mpr
  exact mul_le_mul ha hclip (Nat.cast_nonneg _) (by positivity)

private theorem layer_anti {d s : ℝ} (hd : 2 ≤ d) (hs : 1 ≤ s) (hsq : s^2=d-1)
    (r : ℕ) : Antitone (layer d r s) :=
  antitone_nat_of_succ_le (layer_step hd hs hsq r)

private theorem layer_root {d s : ℝ} (hs : 0 < s) (hsq : s^2=d-1)
    (r : ℕ) : d*layer d r s 1 = score r s * layer d r s 0 := by
  have hr : (r:ℝ)+1 ≠ 0 := by positivity
  simp [layer, score, Nat.add_sub_cancel]
  field_simp [hs.ne', hr]
  linear_combination (-2*d*(r:ℝ)) * hsq

private theorem layer_inner {d s : ℝ} (hd : 2 ≤ d) (hs : 0 < s) (hsq : s^2=d-1)
    {r j : ℕ} (hj : j+1 ≤ r) :
    score r s * layer d r s (j+1) ≤ layer d r s j+(d-1)*layer d r s (j+2) := by
  have hj0 : j ≤ r+1 := by omega
  have hj1 : j+1 ≤ r+1 := by omega
  have hj2 : j+2 ≤ r+1 := by omega
  have hR : 0 < (r:ℝ)+1 := by positivity
  have hjR : (j:ℝ)+1 ≤ r := by exact_mod_cast hj
  have hmajor : (d+(d-2)*((j:ℝ)+1))*((r:ℝ)-(j:ℝ)) ≥ (d-2)*((r:ℝ)+1) := by
    have ha := mul_nonneg (show 0 ≤ (d-2)*((j:ℝ)+1) by positivity)
      (show 0 ≤ (r:ℝ)-(j:ℝ)-1 by linarith)
    have hb := mul_nonneg (show 0 ≤ (r:ℝ)-(j:ℝ) by linarith) (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith only [ha,hb]
  have hclear : 0 ≤
      (d+(d-2)*(j:ℝ))*((r:ℝ)+1-j)*((r:ℝ)+1)
      +(d+(d-2)*((j:ℝ)+2))*((r:ℝ)+1-((j:ℝ)+2))*((r:ℝ)+1)
      -2*(r:ℝ)*(d+(d-2)*((j:ℝ)+1))*((r:ℝ)-j) := by
    nlinarith only [hmajor]
  unfold score layer
  rw [Nat.cast_sub hj0,Nat.cast_sub hj1,Nat.cast_sub hj2,← hsq]
  push_cast
  rw [show s^(j+2)=s^j*s^2 by rw [pow_add],pow_succ s j]
  have hpow : 0 < s^j := pow_pos hs _
  have he1 : s ^ 2 * ((d + (d - 2) * ((j:ℝ) + 2)) *
      ((r:ℝ) + 1 - ((j:ℝ) + 2)) / (s ^ j * s ^ 2)) =
      ((d + (d - 2) * ((j:ℝ) + 2)) * ((r:ℝ) + 1 - ((j:ℝ) + 2))) / s ^ j := by
    field_simp
  rw [he1,← add_div]
  have he2 : 2*s*((r:ℝ)/((r:ℝ)+1)) *
      ((d+(d-2)*((j:ℝ)+1))*((r:ℝ)+1-((j:ℝ)+1))/(s^j*s)) =
      (2*(r:ℝ)*(d+(d-2)*((j:ℝ)+1))*((r:ℝ)-j)/((r:ℝ)+1))/s^j := by
    field_simp
    <;> ring
  rw [he2]
  apply (div_le_div_iff_of_pos_right hpow).mpr
  apply (div_le_iff₀ hR).mpr
  linarith only [hclear]


open scoped BigOperators Classical

section Graph
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem closer {c x : V} (hc : G.Reachable c x) (hne : c ≠ x) :
    ∃ y, G.Adj x y ∧ G.Reachable c y ∧ G.dist c y + 1 = G.dist c x := by
  obtain ⟨p,hp⟩ := hc.symm.exists_walk_length_eq_dist
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ y _ hxy q =>
    have hr : G.Reachable c y := (show G.Reachable y c from ⟨q⟩).symm
    have ht := hxy.symm.reachable.dist_triangle_right c
    rw [G.dist_eq_one_iff_adj.mpr hxy.symm] at ht
    have hq := G.dist_le q
    rw [G.dist_comm (u := y) (v := c)] at hq
    simp only [SimpleGraph.Walk.length_cons,G.dist_comm (u := x) (v := c)] at hp
    exact ⟨y,hxy,hr,by omega⟩

private noncomputable def graphBall (c : V) : ℕ → Finset V
  | 0 => {c}
  | k+1 => graphBall c k ∪ (graphBall c k).biUnion (fun v => G.neighborFinset v)

private theorem mem_graphBall {c x : V} (hc : G.Reachable c x) :
    ∀ k, G.dist c x ≤ k → x ∈ graphBall G c k := by
  intro k
  induction k generalizing x with
  | zero =>
    intro hk
    have h : c = x := hc.dist_eq_zero_iff.mp (by omega)
    simp [graphBall,h]
  | succ k ih =>
    intro hk
    by_cases h : G.dist c x ≤ k
    · exact Finset.mem_union_left _ (ih hc h)
    · have hne : c ≠ x := by
        intro he
        exact h (by simp [he])
      obtain ⟨y,hy,hyc,hylen⟩ := closer G hc hne
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨y,ih hyc (by omega), (G.mem_neighborFinset y x).mpr hy.symm⟩

private theorem graphBall_card {d : ℕ} (hdeg : ∀ x, (G.neighborFinset x).card = d)
    (c : V) (k : ℕ) : (graphBall G c k).card ≤ (d+1)^k := by
  induction k with
  | zero => simp [graphBall]
  | succ k ih =>
    rw [graphBall,pow_succ]
    have hcard := Finset.card_biUnion_le (s := graphBall G c k) (t := fun v => G.neighborFinset v)
    simp only [hdeg,Finset.sum_const,Nat.nsmul_eq_mul] at hcard
    calc
      _ ≤ (graphBall G c k).card + ((graphBall G c k).biUnion (fun v => G.neighborFinset v)).card :=
        Finset.card_union_le _ _
      _ ≤ (graphBall G c k).card * (d+1) := by rw [Nat.mul_succ,Nat.add_comm]; gcongr
      _ ≤ _ := Nat.mul_le_mul_right _ ih

private noncomputable def radial (d : ℝ) (r : ℕ) (s : ℝ) (c x : V) : ℝ :=
  if G.Reachable c x then layer d r s (G.dist c x) else 0

private theorem radial_nonneg {d s : ℝ} (hd : 2 ≤ d) (hs : 0 ≤ s) (r : ℕ) (c x : V) :
    0 ≤ radial G d r s c x := by
  unfold radial
  split
  · exact layer_nonneg hd hs _ _
  · rfl

private theorem radial_pos_center {d : ℝ} (hd : 0 < d) (s : ℝ) (r : ℕ) (c : V) :
    0 < radial G d r s c c := by
  simp [radial,layer]
  positivity

private theorem radial_support {d s : ℝ} {r : ℕ} {c x : V} (h : radial G d r s c x ≠ 0) :
    G.Reachable c x ∧ G.dist c x ≤ r := by
  by_cases hr : G.Reachable c x
  · refine ⟨hr,?_⟩
    by_contra! hdist
    exact h (by simp [radial,hr,layer_zero hdist])
  · exact (h (by simp [radial,hr])).elim

private noncomputable def adjSum (f : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ G.neighborFinset x, f y

private theorem radial_neighbor_sum {d r : ℕ} {s : ℝ} (hd : 2 ≤ (d:ℝ)) (hs : 1 ≤ s)
    (hsq : s^2=(d:ℝ)-1) (hdeg : ∀ x, (G.neighborFinset x).card = d) (c x : V) :
    score r s * radial G d r s c x ≤ adjSum G (radial G d r s c) x := by
  have hs' : 0 < s := by linarith
  by_cases h0 : radial G d r s c x = 0
  · simpa [h0,adjSum] using
      Finset.sum_nonneg (s := G.neighborFinset x) (fun y _ => radial_nonneg G hd hs'.le r c y)
  obtain ⟨hr,hxr⟩ := radial_support G h0
  by_cases he : c = x
  · subst x
    have hsum : adjSum G (radial G d r s c) c = (d:ℝ)*layer d r s 1 := by
      unfold adjSum
      rw [show (∑ y ∈ G.neighborFinset c, radial G (d:ℝ) r s c y) =
        ∑ _y ∈ G.neighborFinset c, layer d r s 1 from Finset.sum_congr rfl (by
          intro y hy
          have ha := (G.mem_neighborFinset c y).mp hy
          simp [radial,ha.reachable,G.dist_eq_one_iff_adj.mpr ha])]
      simp [hdeg]
    rw [hsum,layer_root hs' hsq]
    simp [radial]
  obtain ⟨y,hy,hyc,hyl⟩ := closer G hr he
  have hym : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hy
  let j := G.dist c y
  have hj : G.dist c x = j+1 := hyl.symm
  have hsum : ∑ v ∈ (G.neighborFinset x).erase y, layer (d:ℝ) r s (j+2) =
      ((d:ℝ)-1)*layer d r s (j+2) := by
    rw [Finset.sum_const,Finset.card_erase_of_mem hym,hdeg,nsmul_eq_mul,Nat.cast_sub (by
      have : 1 ≤ (d:ℝ) := by linarith
      exact_mod_cast this),Nat.cast_one]
  have hrest : ((d:ℝ)-1)*layer d r s (j+2) ≤
      ∑ v ∈ (G.neighborFinset x).erase y, radial G (d:ℝ) r s c v := by
    rw [← hsum]
    apply Finset.sum_le_sum
    intro v hv
    have hav := (G.mem_neighborFinset x v).mp (Finset.mem_of_mem_erase hv)
    have hdist := hav.reachable.dist_triangle_right c
    rw [G.dist_eq_one_iff_adj.mpr hav,hj] at hdist
    simpa [radial,hr.trans hav.reachable] using layer_anti hd hs hsq r hdist
  have hsplit := Finset.sum_erase_add (G.neighborFinset x) (radial G (d:ℝ) r s c) hym
  have hyvalue : radial G d r s c y = layer d r s j := by simp [radial,hyc,j]
  rw [hyvalue] at hsplit
  rw [radial,if_pos hr,hj,adjSum,← hsplit]
  exact (layer_inner hd hs' hsq (by omega : j+1≤r)).trans (by linarith only [hrest])

end Graph


section Witness
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem radial_far {d s : ℝ} {r : ℕ} {c c' u v : V}
    (hfar : c' ∉ graphBall G c (2*r+1))
    (hu : radial G d r s c u ≠ 0) (hv : radial G d r s c' v ≠ 0) :
    u ≠ v ∧ ¬ G.Adj u v := by
  obtain ⟨hcu, hdu⟩ := radial_support G hu
  obtain ⟨hcv, hdv⟩ := radial_support G hv
  have hs : G.dist v c' ≤ r := by rwa [G.dist_comm]
  have forbid (hr : G.Reachable u v) (h : G.dist u v ≤ 1) : False := by
    apply hfar
    apply mem_graphBall G (hcu.trans (hr.trans hcv.symm))
    have h₁ := hcu.dist_triangle_left v
    have h₂ := hcv.symm.dist_triangle_right c
    omega
  constructor
  · rintro rfl
    exact forbid SimpleGraph.Reachable.rfl (by simp)
  · intro h
    exact forbid h.reachable (by simp [G.dist_eq_one_iff_adj.mpr h])

private theorem adjSum_linear (f g : V → ℝ) (a b : ℝ) (x : V) :
    adjSum G (fun y => a*f y-b*g y) x = a*adjSum G f x - b*adjSum G g x := by
  simp [adjSum,Finset.sum_sub_distrib,Finset.mul_sum]

private theorem adjSum_support {f : V → ℝ} {x : V}
    (hz : ∀ y, G.Adj x y → f y = 0) : adjSum G f x = 0 :=
  Finset.sum_eq_zero (fun y hy => hz y ((G.mem_neighborFinset x y).mp hy))

private theorem sum_pos_at {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) (c : V) (hc : 0 < f c) :
    0 < ∑ v, f v :=
  hc.trans_le (Finset.single_le_sum (fun v _ => hf v) (Finset.mem_univ c))

private theorem graph_witness {d r : ℕ} {s : ℝ} (hd : 2 ≤ (d:ℝ)) (hs : 1 ≤ s)
    (hsq : s^2=(d:ℝ)-1) (hdeg : ∀ x, (G.neighborFinset x).card = d)
    (hlarge : (d+1)^(2*r+1) < Fintype.card V) :
    ∃ x : V → ℝ, (∑ u, x u)=0 ∧ (∑ u, (x u)^2)=1 ∧
      score r s ≤ ∑ u, x u * adjSum G x u := by
  have hn : 0 < Fintype.card V := lt_of_le_of_lt (Nat.zero_le _) hlarge
  let c : V := (Fintype.card_pos_iff.mp hn).some
  have hcard : (graphBall G c (2*r+1)).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    exact (graphBall_card G hdeg c _).trans_lt hlarge
  obtain ⟨c',_,hfar⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  let f := radial G (d:ℝ) r s c
  let g := radial G (d:ℝ) r s c'
  let a : ℝ := ∑ u, g u
  let b : ℝ := ∑ u, f u
  have hs0 : 0 ≤ s := by linarith
  have hd0 : 0 < (d:ℝ) := by linarith
  have hfc : 0 < f c := radial_pos_center G hd0 s r c
  have ha : 0 < a := sum_pos_at (radial_nonneg G hd hs0 r c') c' (radial_pos_center G hd0 s r c')
  have hg_at {u : V} (hu : f u ≠ 0) : g u = 0 ∧ adjSum G g u = 0 := by
    refine ⟨by by_contra h; exact (radial_far G hfar hu h).1 rfl, adjSum_support G ?_⟩
    intro v hv
    by_contra h
    exact (radial_far G hfar hu h).2 hv
  have hf_at {u : V} (hu : g u ≠ 0) : f u = 0 ∧ adjSum G f u = 0 := by
    refine ⟨by by_contra h; exact (radial_far G hfar h hu).1 rfl, adjSum_support G ?_⟩
    intro v hv
    by_contra h
    exact (radial_far G hfar h hu).2 hv.symm
  let z : V → ℝ := fun u => a*f u-b*g u
  have hzsum : (∑ u, z u)=0 := by
    simp only [z,Finset.sum_sub_distrib,← Finset.mul_sum]
    change a*b-b*a=0
    ring
  have hq : ∀ u, score r s * (z u)^2 ≤ z u * adjSum G z u := by
    intro u
    rw [show adjSum G z u = a*adjSum G f u-b*adjSum G g u from adjSum_linear G f g a b u]
    by_cases hf0 : f u = 0
    · by_cases hg0 : g u = 0
      · simp [z,hf0,hg0]
      · have h := mul_le_mul_of_nonneg_left
          (radial_neighbor_sum G (r := r) hd hs hsq hdeg c' u)
          (mul_nonneg (sq_nonneg b) (radial_nonneg G hd hs0 r c' u))
        change b^2*g u*(score r s*g u) ≤ b^2*g u*adjSum G g u at h
        simp only [z,hf0,(hf_at hg0).2,mul_zero,zero_sub]
        nlinarith only [h]
    · have h := mul_le_mul_of_nonneg_left
        (radial_neighbor_sum G (r := r) hd hs hsq hdeg c u)
        (mul_nonneg (sq_nonneg a) (radial_nonneg G hd hs0 r c u))
      change a^2*f u*(score r s*f u) ≤ a^2*f u*adjSum G f u at h
      simp only [z,(hg_at hf0).1,(hg_at hf0).2,mul_zero,sub_zero]
      nlinarith only [h]
  have hzc : 0 < z c := by
    simpa [z,(hg_at hfc.ne').1] using mul_pos ha hfc
  let t : ℝ := Real.sqrt (∑ u, (z u)^2)
  have hnorm : 0 < ∑ u, (z u)^2 := sum_pos_at (fun u => sq_nonneg (z u)) c (by positivity)
  have ht : 0 < t := Real.sqrt_pos.2 hnorm
  have htsq : t^2 = ∑ u, (z u)^2 := Real.sq_sqrt hnorm.le
  let x : V → ℝ := fun u => z u / t
  have hxt : ∀ u, z u = t*x u := by
    intro u
    dsimp [x]
    field_simp
  have hnormx : (∑ u, (z u)^2) = t^2*(∑ u, (x u)^2) := by
    conv_lhs => arg 2; ext u; rw [hxt u,mul_pow]
    exact (Finset.mul_sum ..).symm
  refine ⟨x,?_,?_,?_⟩
  · simp only [x,div_eq_mul_inv,← Finset.sum_mul,hzsum,zero_mul]
  · rw [← htsq] at hnormx
    have hp : 0 < t^2 := by positivity
    exact mul_left_cancel₀ hp.ne' (by simpa only [mul_one] using hnormx.symm)
  · have hqs : score r s * (∑ u, (z u)^2) ≤ ∑ u, z u * adjSum G z u := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun u _ => hq u)
    have hscale : ∀ u, adjSum G z u = t*adjSum G x u := by
      intro u
      unfold adjSum
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun v _ => hxt v)
    have he : (∑ u, z u * adjSum G z u) = t^2*(∑ u, x u*adjSum G x u) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [hxt,hscale]
      ring
    rw [he,← htsq,mul_comm (score r s)] at hqs
    exact le_of_mul_le_mul_left hqs (by positivity)

end Witness

private theorem asymptotic_witness {d : ℕ} {C : ℝ} (hd : 3 ≤ d)
    (hC : C ≤ 2 * Real.sqrt ((d:ℝ)-1)) :
    ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
      N0 ≤ n →
      (∀ u : Fin n, adj u u = false) →
      (∀ u v : Fin n, adj u v = adj v u) →
      (∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = d) →
      ∃ x : Fin n → ℝ, (∑ u : Fin n, x u) = 0 ∧ (∑ u : Fin n, (x u)^2) = 1 ∧
        C - ε ≤ ∑ u : Fin n, ∑ v : Fin n, if adj u v = true then x u*x v else 0 := by
  intro ε hε
  let s := Real.sqrt ((d:ℝ)-1)
  have hdR : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hs : (1:ℝ) ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have hsq : s^2=(d:ℝ)-1 := Real.sq_sqrt (by linarith)
  obtain ⟨r,hr⟩ := exists_nat_gt (2*s/ε)
  have hscore : C-ε ≤ score r s := by
    have hr' : 2*s < (r:ℝ)*ε := (div_lt_iff₀ hε).mp hr
    have hpos : 0 < (r:ℝ)+1 := by positivity
    rw [score,← mul_div_assoc]
    apply (le_div_iff₀ hpos).mpr
    calc
      _ ≤ (2*s-ε)*((r:ℝ)+1) :=
        mul_le_mul_of_nonneg_right (sub_le_sub_right hC ε) hpos.le
      _ ≤ _ := by nlinarith only [hr',hε]
  refine ⟨(d+1)^(2*r+1)+1,?_⟩
  intro n adj hn hloop hsym hdegree
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v => adj u v = true
      symm := ⟨fun u v h => (hsym v u).trans h⟩
      loopless := ⟨fun u h => by simp [hloop u] at h⟩ }
  letI : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (adj u v = true))
  have hfilter (u : Fin n) : G.neighborFinset u = Finset.univ.filter (fun v => adj u v = true) :=
    G.neighborFinset_eq_filter
  have hdeg (u : Fin n) : (G.neighborFinset u).card = d := by rw [hfilter,hdegree]
  have hlarge : (d+1)^(2*r+1) < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  obtain ⟨x,hxsum,hxnorm,hxq⟩ := graph_witness G (by linarith) hs hsq hdeg hlarge
  refine ⟨x,hxsum,hxnorm,hscore.trans (hxq.trans_eq ?_)⟩
  apply Finset.sum_congr rfl
  intro u _
  rw [adjSum,hfilter,Finset.mul_sum,Finset.sum_filter]


theorem target_bound : target_pred (1732050807568877/500000000000000) := by
  refine asymptotic_witness (d := 4) (by norm_num) ?_
  have h : (1732050807568877/500000000000000:ℝ)/2 ≤ Real.sqrt (4-1) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
