import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lo/b52-loomis-whitney-3d/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Discrete 3D Loomis–Whitney Inequality:
    `|S|² ≤ C · |π_xy(S)| · |π_yz(S)| · |π_xz(S)|` for every finite `S ⊆ ℤ × ℤ × ℤ` (sharp `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ S : Finset (ℤ × ℤ × ℤ),
    ((S.card : ℝ) ^ 2) ≤
      C * ((S.image (fun p => (p.1, p.2.1))).card : ℝ) *
          ((S.image (fun p => (p.2.1, p.2.2))).card : ℝ) *
          ((S.image (fun p => (p.1, p.2.2))).card : ℝ)

theorem target_bound : target_pred (1) := by
  classical
  intro S
  let X := S.image Prod.fst
  let XY := S.image (fun p => (p.1,p.2.1))
  let XZ := S.image (fun p => (p.1,p.2.2))
  let YZ := S.image Prod.snd
  let f (x : ℤ) := S.filter (fun p => p.1 = x)
  let a (x : ℤ) := ((XY.filter (fun p => p.1=x)).card:ℝ)
  let b (x : ℤ) := ((XZ.filter (fun p => p.1=x)).card:ℝ)
  have ha (x) : 0 ≤ a x := Nat.cast_nonneg _
  have hb (x) : 0 ≤ b x := Nat.cast_nonneg _
  have hYZ : 0 ≤ (YZ.card:ℝ) := Nat.cast_nonneg _
  change (S.card:ℝ)^2 ≤ 1*(XY.card:ℝ)*(YZ.card:ℝ)*(XZ.card:ℝ)
  have hbound (x : ℤ) : ((f x).card:ℝ) ≤ Real.sqrt (YZ.card:ℝ)*(Real.sqrt (a x)*Real.sqrt (b x)) := by
    let V := (f x).image Prod.snd
    let Y := (XY.filter (fun p => p.1=x)).image Prod.snd
    let Z := (XZ.filter (fun p => p.1=x)).image Prod.snd
    have hi : Set.InjOn Prod.snd (↑(f x) : Set (ℤ × ℤ × ℤ)) := by
      intro p hp q hq he
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) he
    have hV : V.card=(f x).card := Finset.card_image_of_injOn hi
    have hv1 : V ⊆ YZ := by
      intro p hp
      obtain ⟨q,hq,h⟩ := Finset.mem_image.mp hp
      exact Finset.mem_image.mpr ⟨q,(Finset.mem_filter.mp hq).1,h⟩
    have hv2 : V ⊆ Y ×ˢ Z := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hqS,hqx⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨(q.1,q.2.1),
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hqS,hqx⟩,rfl⟩,
          Finset.mem_image.mpr ⟨(q.1,q.2.2),
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hqS,hqx⟩,rfl⟩⟩
    have hv1' : ((f x).card:ℝ) ≤ YZ.card := by
      exact_mod_cast (hV ▸ Finset.card_le_card hv1)
    have hv2' : ((f x).card:ℝ) ≤ a x*b x := by
      have h := Finset.card_le_card hv2
      rw [hV,Finset.card_product] at h
      have ha' : (Y.card:ℝ) ≤ a x := by
        dsimp only [a,Y]
        exact_mod_cast (Finset.card_image_le (s := XY.filter fun p => p.1=x) (f := Prod.snd))
      have hb' : (Z.card:ℝ) ≤ b x := by
        dsimp only [b,Z]
        exact_mod_cast (Finset.card_image_le (s := XZ.filter fun p => p.1=x) (f := Prod.snd))
      exact (by exact_mod_cast h : ((f x).card:ℝ) ≤ (Y.card:ℝ)*Z.card).trans
        (mul_le_mul ha' hb' (Nat.cast_nonneg _) (ha x))
    have hs : ((f x).card:ℝ)^2 ≤ (YZ.card:ℝ)*(a x*b x) := by
      rw [pow_two]
      exact mul_le_mul hv1' hv2' (Nat.cast_nonneg _) hYZ
    rw [← Real.sqrt_mul (ha x),← Real.sqrt_mul hYZ]
    exact Real.le_sqrt_of_sq_le hs
  have hcS : (∑ x ∈ X, ((f x).card:ℝ)) = S.card := by
    exact_mod_cast (show (∑ x ∈ X, (f x).card) = S.card by
      unfold f
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      congr 1
      apply Finset.filter_eq_self.mpr
      exact fun p hp => Finset.mem_image_of_mem _ hp)
  have hcA : (∑ x ∈ X, a x) = XY.card := by
    dsimp only [a]
    exact_mod_cast (show (∑ x ∈ X, ((XY.filter fun p => p.1=x).card : ℕ)) = XY.card by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      congr 1
      apply Finset.filter_eq_self.mpr
      intro p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_image_of_mem _ hq)
  have hcB : (∑ x ∈ X, b x) = XZ.card := by
    dsimp only [b]
    exact_mod_cast (show (∑ x ∈ X, ((XZ.filter fun p => p.1=x).card : ℕ)) = XZ.card by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      congr 1
      apply Finset.filter_eq_self.mpr
      intro p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_image_of_mem _ hq)
  have hs : (S.card:ℝ) ≤ Real.sqrt (YZ.card:ℝ) *
      ∑ x ∈ X, Real.sqrt (a x)*Real.sqrt (b x) := by
    rw [← hcS,Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => hbound x
  have hp : (∑ x ∈ X, Real.sqrt (a x)*Real.sqrt (b x))^2 ≤ (XY.card:ℝ)*XZ.card := by
    simpa only [Real.sq_sqrt (ha _),Real.sq_sqrt (hb _),hcA,hcB] using
      Finset.sum_mul_sq_le_sq_mul_sq X (fun x => Real.sqrt (a x)) (fun x => Real.sqrt (b x))
  have ht := pow_le_pow_left₀ (Nat.cast_nonneg S.card) hs 2
  rw [mul_pow,Real.sq_sqrt hYZ] at ht
  calc
    _ ≤ (YZ.card:ℝ)*(∑ x ∈ X, Real.sqrt (a x)*Real.sqrt (b x))^2 := ht
    _ ≤ (YZ.card:ℝ)*((XY.card:ℝ)*XZ.card) := mul_le_mul_of_nonneg_left hp hYZ
    _ = _ := by ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
