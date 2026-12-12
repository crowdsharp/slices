import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Compactness.Compact
import Mathlib.Order.Zorn
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

open scoped InnerProductSpace
open Set Finset

namespace CrowdSharpKirszbraun
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem variance (u : ι → E) {w : ι → ℝ} (hw : ∑ i, w i = 1) :
    ∑ i, ∑ j, w i * w j * ‖u i - u j‖^2 =
      2 * ((∑ i, w i * ‖u i‖^2) - ‖∑ i, w i • u i‖^2) := by
  let first := ∑ i, w i * ‖u i‖^2
  let center := ∑ i, w i • u i
  have hfirst : (∑ i, ∑ j, w i * w j * ‖u i‖^2) = first := by
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = ∑ j, (w i * ‖u i‖^2) * w j := Finset.sum_congr rfl (fun j _ => by ring)
      _ = (w i * ‖u i‖^2) * ∑ j, w j := (Finset.mul_sum ..).symm
      _ = _ := by rw [hw,mul_one]
  have hsecond : (∑ i, ∑ j, w i * w j * ‖u j‖^2) = first := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = ∑ i, (w j * ‖u j‖^2) * w i := Finset.sum_congr rfl (fun i _ => by ring)
      _ = (w j * ‖u j‖^2) * ∑ i, w i := (Finset.mul_sum ..).symm
      _ = _ := by rw [hw,mul_one]
  have hcross : (∑ i, ∑ j, w i * w j * (2 * ⟪u i, u j⟫_ℝ)) = 2 * ‖center‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [center, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm (u i) (u j)]
    ring
  simp_rw [norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hfirst,hsecond,hcross]
  change first - 2 * ‖center‖^2 + first = 2 * first - 2 * ‖center‖^2
  ring

private theorem objective_le_zero (a b : ι → E)
    (h : ∀ i j, ‖b i - b j‖ ≤ ‖a i - a j‖) {w : ι → ℝ} (hw : w ∈ stdSimplex ℝ ι) :
    (∑ i, w i * (‖b i‖^2 - ‖a i‖^2)) - ‖∑ i, w i • b i‖^2 ≤ 0 := by
  obtain ⟨hpos,hsum⟩ := hw
  have hvar : (∑ i, ∑ j, w i * w j * ‖b i - b j‖^2) ≤ ∑ i, ∑ j, w i * w j * ‖a i - a j‖^2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (h i j) 2) (mul_nonneg (hpos i) (hpos j))
  rw [variance b hsum,variance a hsum] at hvar
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith only [hvar, sq_nonneg ‖∑ i, w i • a i‖]

private theorem objective_path [DecidableEq ι] (b : ι → E) (q : ι → ℝ) (w : ι → ℝ) (k : ι) (t : ℝ) :
    let z := ∑ i, w i • b i
    let qbar := ∑ i, w i * q i
    let v := (1-t) • w + t • (Pi.single k 1 : ι → ℝ)
    (∑ i, v i * q i) - ‖∑ i, v i • b i‖^2 =
      (qbar - ‖z‖^2) + t * (q k - qbar - 2 * ⟪z, b k - z⟫_ℝ) - t^2 * ‖b k - z‖^2 := by
  dsimp only
  have hb : (∑ i, (((1-t) • w + t • (Pi.single k 1 : ι → ℝ)) i) • b i) =
      (∑ i, w i • b i) + t • (b k - ∑ i, w i • b i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum, Fintype.sum_single_smul, one_smul]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hq : (∑ i, (((1-t) • w + t • (Pi.single k 1 : ι → ℝ)) i) * q i) =
      (∑ i, w i * q i) + t * (q k - ∑ i, w i * q i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have he : (∑ i, (Pi.single k (1 : ℝ) : ι → ℝ) i * q i) = q k := by
      simp only [← smul_eq_mul, Fintype.sum_single_smul, one_smul]
    rw [he]
    ring
  rw [hb,hq,norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem finite_intersection [Nonempty ι] (a b : ι → E)
    (h : ∀ i j, ‖b i - b j‖ ≤ ‖a i - a j‖) :
    ∃ z : E, ∀ i, ‖z - b i‖ ≤ ‖a i‖ := by
  classical
  let q (i : ι) := ‖b i‖^2 - ‖a i‖^2
  let F (w : ι → ℝ) := (∑ i, w i * q i) - ‖∑ i, w i • b i‖^2
  have hcont : Continuous F := by unfold F; fun_prop
  have hne : (stdSimplex ℝ ι).Nonempty := ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary ι)⟩
  obtain ⟨w,hw,hmax⟩ := (isCompact_stdSimplex ℝ ι).exists_isMaxOn hne hcont.continuousOn
  let z := ∑ i, w i • b i
  let qbar := ∑ i, w i * q i
  have hF : F w ≤ 0 := objective_le_zero a b h hw
  refine ⟨z, fun k => ?_⟩
  have hslope : q k - qbar - 2 * ⟪z, b k - z⟫_ℝ ≤ 0 := by
    by_contra hn
    let d := q k - qbar - 2 * ⟪z, b k - z⟫_ℝ
    have hd : 0 < d := lt_of_not_ge hn
    let qd := ‖b k - z‖^2
    have hqd : 0 ≤ qd := sq_nonneg _
    let t : ℝ := min 1 (d / (qd + 1))
    have hpos : 0 < t := lt_min one_pos (div_pos hd (by linarith))
    have ht1 : t ≤ 1 := min_le_left _ _
    have htq : t * (qd + 1) ≤ d := (le_div_iff₀ (by linarith : 0 < qd + 1)).mp (min_le_right _ _)
    have htq' : 0 < d - t * qd := by linarith only [htq,hpos]
    let v := (1-t) • w + t • (Pi.single k 1 : ι → ℝ)
    have hv : v ∈ stdSimplex ℝ ι :=
      convex_stdSimplex ℝ ι hw (single_mem_stdSimplex ℝ k) (by linarith) hpos.le (by ring)
    have he : F v = F w + t*d - t^2*qd := objective_path b q w k t
    have hle : F v ≤ F w := hmax hv
    rw [he] at hle
    have hb := mul_pos hpos htq'
    nlinarith only [hle,hb]
  have hinner : ⟪z, b k - z⟫_ℝ = ⟪z,b k⟫_ℝ - ‖z‖^2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  rw [hinner] at hslope
  change qbar - ‖z‖^2 ≤ 0 at hF
  unfold q at hslope
  have hsq : ‖z - b k‖^2 ≤ ‖a k‖^2 := by
    rw [norm_sub_sq_real]
    linarith only [hslope,hF]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Every collection of the associated closed balls has a common point. -/
theorem intersection [ProperSpace E] {κ : Type*} (a b : κ → E)
    (h : ∀ i j, ‖b i - b j‖ ≤ ‖a i - a j‖) :
    ∃ z : E, ∀ i, ‖z - b i‖ ≤ ‖a i‖ := by
  classical
  by_cases hn : Nonempty κ
  · let i₀ := Classical.choice hn
    let B (i : κ) := Metric.closedBall (b i) ‖a i‖
    have hcompact : IsCompact (B i₀) := isCompact_closedBall _ _
    have hfinite (t : Finset κ) : (B i₀ ∩ ⋂ i ∈ t, B i).Nonempty := by
      let u : Finset κ := insert i₀ t
      have h₀ : i₀ ∈ u := Finset.mem_insert_self _ _
      let : Nonempty ↥u := ⟨⟨i₀,h₀⟩⟩
      obtain ⟨z,hz⟩ := finite_intersection (fun i : ↥u => a i) (fun i : ↥u => b i)
        (fun i j => h i j)
      refine ⟨z, ?_, ?_⟩
      · exact Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hz ⟨i₀,h₀⟩)
      · refine Set.mem_iInter.mpr (fun i => Set.mem_iInter.mpr (fun hi => ?_))
        exact Metric.mem_closedBall.mpr
          (by simpa only [dist_eq_norm] using hz ⟨i,Finset.mem_insert_of_mem hi⟩)
    obtain ⟨z,_,hz⟩ := hcompact.inter_iInter_nonempty B (fun _ => Metric.isClosed_closedBall) hfinite
    exact ⟨z, fun i => by simpa only [B,Metric.mem_closedBall,dist_eq_norm] using Set.mem_iInter.mp hz i⟩
  · exact ⟨0, fun i => False.elim (hn ⟨i⟩)⟩

/-- Kirszbraun extension in a proper real Hilbert space. -/
theorem extend [ProperSpace E] (S : Set E) (f : E → E) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ L * dist x y) :
    ∃ g : E → E, (∀ x ∈ S, g x = f x) ∧ ∀ x y, dist (g x) (g y) ≤ L * dist x y := by
  classical
  let initial : Set (E × E) := {p | p.1 ∈ S ∧ p.2 = f p.1}
  let good : Set (Set (E × E)) := {G | initial ⊆ G ∧
    ∀ p ∈ G, ∀ q ∈ G, dist p.2 q.2 ≤ L * dist p.1 q.1}
  have hinit : initial ∈ good := by
    refine ⟨Subset.rfl, ?_⟩
    intro p hp q hq
    exact hp.2 ▸ hq.2 ▸ hf p.1 hp.1 q.1 hq.1
  have hub (chain : Set (Set (E × E))) (hc : chain ⊆ good)
      (hchain : IsChain (· ⊆ ·) chain) (hn : chain.Nonempty) :
      ∃ ub ∈ good, ∀ G ∈ chain, G ⊆ ub := by
    refine ⟨⋃₀ chain, ?_, fun G hG => Set.subset_sUnion_of_mem hG⟩
    obtain ⟨G,hGc⟩ := hn
    refine ⟨(hc hGc).1.trans (Set.subset_sUnion_of_mem hGc), ?_⟩
    intro p hp q hq
    obtain ⟨P,hP,hp⟩ := Set.mem_sUnion.mp hp
    obtain ⟨Q,hQ,hq⟩ := Set.mem_sUnion.mp hq
    rcases hchain.total hP hQ with hsub | hsub
    · exact (hc hQ).2 p (hsub hp) q hq
    · exact (hc hP).2 p hp q (hsub hq)
  obtain ⟨G,_,hG⟩ := zorn_subset_nonempty good hub initial hinit
  have htotal (x : E) : ∃ y, (x,y) ∈ G := by
    by_contra hn
    let a (p : G) := L • (p.1.1 - x)
    let b (p : G) := p.1.2
    have hpq (p q : G) : ‖b p - b q‖ ≤ ‖a p - a q‖ := by
      change ‖p.1.2 - q.1.2‖ ≤ ‖L • (p.1.1 - x) - L • (q.1.1 - x)‖
      rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hL]
      simpa only [dist_eq_norm] using hG.1.2 p p.2 q q.2
    obtain ⟨z,hz⟩ := intersection a b hpq
    have hz' (p : E × E) (hp : p ∈ G) : dist z p.2 ≤ L * dist x p.1 := by
      have hh := hz ⟨p,hp⟩
      change ‖z - p.2‖ ≤ ‖L • (p.1 - x)‖ at hh
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hL] at hh
      rw [dist_comm x p.1]
      simpa only [dist_eq_norm] using hh
    have hnew : insert (x,z) G ∈ good := by
      refine ⟨hG.1.1.trans (Set.subset_insert _ _), ?_⟩
      intro p hp q hq
      rcases Set.mem_insert_iff.mp hp with rfl | hp <;>
        rcases Set.mem_insert_iff.mp hq with rfl | hq
      · simp only [dist_self, mul_zero, le_refl]
      · exact hz' q hq
      · rw [dist_comm p.2 z, dist_comm p.1 x]
        exact hz' p hp
      · exact hG.1.2 p hp q hq
    exact hn ⟨z,hG.mem_of_prop_insert hnew⟩
  let g (x : E) := Classical.choose (htotal x)
  have hg (x : E) : (x,g x) ∈ G := Classical.choose_spec (htotal x)
  refine ⟨g, ?_, fun x y => hG.1.2 (x,g x) (hg x) (y,g y) (hg y)⟩
  intro x hx
  have hfx : (x,f x) ∈ G := hG.1.1 (show (x,f x) ∈ initial from ⟨hx,rfl⟩)
  have hzero : dist (g x) (f x) ≤ 0 := by
    simpa only [dist_self,mul_zero] using hG.1.2 (x,g x) (hg x) (x,f x) hfx
  exact dist_eq_zero.mp (le_antisymm hzero dist_nonneg)

end CrowdSharpKirszbraun

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ki/b80-kirszbraun-extension-factor/ (exclude .lake/) -/


namespace SharpBounds

/-- Kirszbraun lossless Lipschitz extension factor `1`: `L ≤ C * L` for `L > 0`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (S : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (L : ℝ),
    0 < L → (∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ L * dist x y) →
      ∃ g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        (∀ x ∈ S, g x = f x) ∧ ∀ x y, dist (g x) (g y) ≤ (C * L) * dist x y

theorem target_bound : target_pred (1) := by
  refine ⟨zero_lt_one, ?_⟩
  intro S f L hL hf
  simpa only [one_mul] using CrowdSharpKirszbraun.extend S f hL.le hf

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
