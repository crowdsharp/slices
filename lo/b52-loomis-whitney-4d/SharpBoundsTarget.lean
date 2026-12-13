import Mathlib.Analysis.MeanInequalities

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Discrete 4D Loomis–Whitney Inequality:
    `|S|³ ≤ C · ∏_{i=1}^4 |π_{\hat i}(S)|` for every finite `S ⊆ Fin 4 → ℤ` (sharp `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ S : Finset (Fin 4 → ℤ),
    ((S.card : ℝ) ^ 3) ≤
      C * ∏ k : Fin 4, ((S.image (fun f => fun j : Fin 3 => f (k.succAbove j))).card : ℝ)

end SharpBounds

namespace SharpBounds

open scoped Classical

private noncomputable def projection {n : ℕ} (S : Finset (Fin (n+1) → ℤ))
    (k : Fin (n+1)) : Finset (Fin n → ℤ) :=
  S.image (fun f j => f (k.succAbove j))

private noncomputable def sectionAt {n : ℕ} (S : Finset (Fin (n+1) → ℤ))
    (x : ℤ) : Finset (Fin n → ℤ) :=
  (S.filter (fun f => f 0 = x)).image Fin.tail

private theorem sectionCardSum {n : ℕ} (S : Finset (Fin (n+1) → ℤ)) (X : Finset ℤ)
    (hX : ∀ f ∈ S, f 0 ∈ X) :
    ∑ x ∈ X, (sectionAt S x).card = S.card := by
  have hmap : Set.MapsTo (fun f : Fin (n+1) → ℤ => f 0) (↑S) (↑X) := by
    intro f hf
    exact hX f hf
  refine Eq.trans ?_ (Finset.card_eq_sum_card_fiberwise hmap).symm
  apply Finset.sum_congr rfl
  intro x _
  unfold sectionAt
  apply Finset.card_image_of_injOn
  intro f hf g hg he
  have hf0 := (Finset.mem_filter.mp hf).2
  have hg0 := (Finset.mem_filter.mp hg).2
  rw [← Fin.cons_self_tail f, ← Fin.cons_self_tail g, hf0, hg0, he]

private theorem sectionProject {n : ℕ} (S : Finset (Fin (n+2) → ℤ))
    (k : Fin (n+1)) (x : ℤ) :
    sectionAt (projection S k.succ) x = projection (sectionAt S x) k := by
  let p : (Fin (n+2) → ℤ) → (Fin (n+1) → ℤ) := fun f j => f (k.succ.succAbove j)
  let q : (Fin (n+1) → ℤ) → (Fin n → ℤ) := fun f j => f (k.succAbove j)
  have h0 (f : Fin (n+2) → ℤ) : p f 0 = f 0 := by simp [p,Fin.succ_succAbove_zero]
  have ht (f : Fin (n+2) → ℤ) : Fin.tail (p f) = q (Fin.tail f) := by
    funext j
    simp [p,q,Fin.tail]
  change ((S.image p).filter (fun f => f 0=x)).image Fin.tail =
    ((S.filter (fun f => f 0=x)).image Fin.tail).image q
  ext g
  simp only [Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨_,⟨⟨f,hf,rfl⟩,hfx⟩,hg⟩
    exact ⟨Fin.tail f,⟨f,⟨hf,(h0 f).symm.trans hfx⟩,rfl⟩,(ht f).symm.trans hg⟩
  · rintro ⟨_,⟨f,⟨hf,hfx⟩,rfl⟩,hg⟩
    exact ⟨p f,⟨⟨f,hf,rfl⟩,(h0 f).trans hfx⟩,(ht f).trans hg⟩

private theorem sumProductBound {m : ℕ} (hm : 0<m) (X : Finset ℤ)
    (u : ℤ → ℝ) (a : Fin m → ℤ → ℝ) (M : ℝ)
    (hu : ∀ x ∈ X, 0 ≤ u x) (ha : ∀ k x, x ∈ X → 0 ≤ a k x)
    (hM : 0<M) (ht : ∀ k, 0 < ∑ x ∈ X, a k x)
    (hb : ∀ x ∈ X, (u x)^m ≤ M*∏ k, a k x) :
    (∑ x ∈ X, u x)^m ≤ M*∏ k, ∑ x ∈ X, a k x := by
  let B : Fin m → ℝ := fun k => ∑ x ∈ X, a k x
  let T : ℝ := M*∏ k, B k
  let R : ℝ := T ^ (1/(m:ℝ))
  have hB (k : Fin m) : 0 < B k := ht k
  have hT : 0 < T := mul_pos hM (Finset.prod_pos (fun k _ => hB k))
  have hR : 0 < R := Real.rpow_pos_of_pos hT _
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hone : (1/(m:ℝ))*(m:ℝ)=1 := by field_simp
  have hRp : R^m = T := by
    dsimp [R]
    rw [← Real.rpow_natCast,← Real.rpow_mul hT.le,hone,Real.rpow_one]
  have hw : (∑ _ : Fin m, (1/(m:ℝ))) = 1 := by
    simp [Finset.sum_const,nsmul_eq_mul,hmR]
  have hlocal (x : ℤ) (hx : x ∈ X) :
      u x/R ≤ ∑ k : Fin m, (1/(m:ℝ))*(a k x/B k) := by
    let z : Fin m → ℝ := fun k => a k x/B k
    have hz (k : Fin m) : 0 ≤ z k := div_nonneg (ha k x hx) (hB k).le
    have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin m => 1/(m:ℝ)) z (fun _ _ => by positivity) hw (fun k _ => hz k)
    have hnorm : (u x/R)^m ≤ ∏ k, z k := by
      rw [div_pow,hRp]
      have h := div_le_div_of_nonneg_right (hb x hx) hT.le
      refine h.trans_eq ?_
      dsimp [T,z]
      rw [Finset.prod_div_distrib]
      exact mul_div_mul_left _ _ hM.ne'
    have hpow : (∏ k : Fin m, (z k)^(1/(m:ℝ)))^m = ∏ k, z k := by
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro k _
      rw [← Real.rpow_natCast,← Real.rpow_mul (hz k),hone,Real.rpow_one]
    exact (le_of_pow_le_pow_left₀ hm.ne'
      (Finset.prod_nonneg (fun k _ => Real.rpow_nonneg (hz k) _))
      (hnorm.trans_eq hpow.symm)).trans ham
  have hlo := Finset.sum_le_sum (fun x hx => hlocal x hx)
  rw [← Finset.sum_div,Finset.sum_comm] at hlo
  have hcalc : (∑ k : Fin m, ∑ x ∈ X, (1/(m:ℝ))*(a k x/B k)) = 1 := by
    calc
      _ = ∑ _ : Fin m, (1/(m:ℝ)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← Finset.mul_sum,← Finset.sum_div]
        change (1/(m:ℝ))*(B k/B k) = 1/(m:ℝ)
        rw [div_self (hB k).ne',mul_one]
      _ = _ := hw
  rw [hcalc] at hlo
  have hU : 0 ≤ ∑ x ∈ X, u x := Finset.sum_nonneg hu
  have hUR : (∑ x ∈ X, u x) ≤ R := by
    simpa only [one_mul] using (div_le_iff₀ hR).mp hlo
  exact (pow_le_pow_left₀ hU hUR _).trans_eq hRp

private def loom (n : ℕ) : Prop :=
  ∀ S : Finset (Fin (n+1) → ℤ), (S.card:ℝ)^n ≤ ∏ k : Fin (n+1), ((projection S k).card:ℝ)

private theorem loomBase : loom 1 := by
  intro S
  let e (f : Fin 2 → ℤ) : (Fin 1 → ℤ) × (Fin 1 → ℤ) :=
    (fun j => f ((0:Fin 2).succAbove j),fun j => f ((1:Fin 2).succAbove j))
  have he : Function.Injective e := by
    intro f g h
    funext i
    fin_cases i
    · exact congrFun (congrArg Prod.snd h) (0:Fin 1)
    · exact congrFun (congrArg Prod.fst h) (0:Fin 1)
  have hs : S.image e ⊆ (projection S 0).product (projection S 1) := by
    rintro _ hi
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hf,Finset.mem_image_of_mem _ hf⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ he] at hc
  have hc := hc.trans_eq (Finset.card_product (projection S 0) (projection S 1))
  rw [pow_one,Fin.prod_univ_succ,Fin.prod_univ_one]
  exact_mod_cast hc

private theorem loomStep {n : ℕ} (ih : loom n) : loom (n+1) := by
  intro S
  by_cases hs : S.Nonempty
  · let X := S.image (fun f => f 0)
    let u (x : ℤ) : ℝ := (sectionAt S x).card
    let a (k : Fin (n+1)) (x : ℤ) : ℝ := (projection (sectionAt S x) k).card
    let M : ℝ := (projection S 0).card
    have hsec (x) (hx : x ∈ X) : (sectionAt S x).Nonempty := by
      obtain ⟨f,hf,hfx⟩ := Finset.mem_image.mp hx
      exact ⟨Fin.tail f,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hf,hfx⟩)⟩
    have hX : X.Nonempty := hs.image _
    have ha (k : Fin (n+1)) (x) (hx : x ∈ X) : 0 < a k x :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ((hsec x hx).image _))
    have hM : 0 < M := Nat.cast_pos.mpr (Finset.card_pos.mpr (hs.image _))
    have hb (x) (_ : x ∈ X) : (u x)^(n+1) ≤ M*∏ k, a k x := by
      have ht : sectionAt S x ⊆ projection S 0 := by
        unfold sectionAt projection
        simp only [Fin.succAbove_zero]
        exact Finset.image_mono _ (Finset.filter_subset _ _)
      have hn : u x ≤ M := by
        change ((sectionAt S x).card:ℝ) ≤ ((projection S 0).card:ℝ)
        exact_mod_cast Finset.card_le_card ht
      rw [pow_succ]
      exact mul_le_mul (ih (sectionAt S x)) hn (Nat.cast_nonneg _) (by positivity) |>.trans_eq (mul_comm _ _)
    have hN := sumProductBound (Nat.succ_pos n) X u a M
      (fun x _ => Nat.cast_nonneg _) (fun k x hx => (ha k x hx).le) hM
      (fun k => Finset.sum_pos (ha k) hX) hb
    have hVol : (∑ x ∈ X, u x) = S.card := by
      change (∑ x ∈ X, ((sectionAt S x).card:ℝ)) = (S.card:ℝ)
      exact_mod_cast (sectionCardSum S X (fun f hf => Finset.mem_image_of_mem _ hf))
    have hProj (k : Fin (n+1)) : (∑ x ∈ X, a k x) = ((projection S k.succ).card:ℝ) := by
      have hei : ∀ f ∈ projection S k.succ, f 0 ∈ X := by
        intro f hf
        obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
        simpa [Fin.succ_succAbove_zero] using
          (show g 0 ∈ X from Finset.mem_image_of_mem _ hg)
      simp only [a,← sectionProject]
      exact_mod_cast (sectionCardSum (projection S k.succ) X hei)
    rw [hVol] at hN
    simp_rw [hProj] at hN
    rw [Fin.prod_univ_succ]
    exact hN
  · have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [he,projection]

theorem target_bound : target_pred (1 : ℝ) := by
  intro S
  change (S.card:ℝ)^3 ≤ (1:ℝ) * ∏ k : Fin 4, ((projection S k).card:ℝ)
  rw [one_mul]
  exact loomStep (loomStep loomBase) S

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
