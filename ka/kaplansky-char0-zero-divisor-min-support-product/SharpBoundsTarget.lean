import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.NormNum

noncomputable section

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Kaplansky ℚ[G] Putative Zero-Divisor Minimum Support Product (|supp(α)| · |supp(β)| ≥ C) (`kaplansky-char0-zero-divisor-min-support-product`):
    Certified lower bound C on |supp(alpha)| * |supp(beta)| for any nonzero zero-divisor pair in Q[G] over torsion-free G. -/
def qGroupMulC {G : Type} [Group G] (α β : G →₀ ℚ) (g : G) : ℚ :=
  ∑ x ∈ α.support, ∑ y ∈ β.support, if x * y = g then α x * β y else 0

def KaplanskyChar0ZeroDivisorMinSupportProductBound (C : ℝ) : Prop :=
  ∀ (G : Type) [Group G],
    (∀ g : G, g ≠ 1 → ∀ n : ℕ, 1 ≤ n → g ^ n ≠ 1) →
    ∀ α β : G →₀ ℚ, α ≠ 0 → β ≠ 0 →
      (∀ g : G, qGroupMulC α β g = 0) →
      C ≤ ((α.support.card * β.support.card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
/- The one- and two-term exclusions below reuse the support-nine proof in the
CrowdSharp slices workspace. The coefficient-sign argument excludes 3 × 3. -/

private theorem selectCoefficient {G : Type} (f : G →₀ ℚ) (u : G) (r : ℚ) :
    (∑ a ∈ f.support, if a = u then r * f a else 0) = r * f u := by
  classical
  rw [Finset.sum_ite_eq']
  by_cases h : u ∈ f.support
  · simp [h]
  · simp [h, Finsupp.notMem_support_iff.mp h]

private theorem byLeftSupport {G : Type} [Group G] (α β : G →₀ ℚ) (g : G) :
    qGroupMulC α β g = ∑ a ∈ α.support, α a * β (a⁻¹ * g) := by
  classical
  unfold qGroupMulC
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [← eq_inv_mul_iff_mul_eq]
  exact selectCoefficient β (a⁻¹ * g) (α a)

private theorem byRightSupport {G : Type} [Group G] (α β : G →₀ ℚ) (g : G) :
    qGroupMulC α β g = ∑ b ∈ β.support, α (g * b⁻¹) * β b := by
  classical
  rw [qGroupMulC, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [← eq_mul_inv_iff_mul_eq]
  simpa only [mul_comm] using selectCoefficient α (g * b⁻¹) (β b)

private theorem noInfiniteOrbit {G : Type} (S : Finset G) (f : ℕ → G)
    (hf : Function.Injective f) (hmem : ∀ n, f n ∈ S) : False := by
  classical
  let into (i : Fin (S.card + 1)) : ↥S := ⟨f i.val, hmem i.val⟩
  have hinj : Function.Injective into := by
    intro i j h
    exact Fin.ext (hf (congrArg Subtype.val h))
  have hc := Fintype.card_le_of_injective into hinj
  simp only [Fintype.card_fin, Fintype.card_coe, Nat.not_succ_le_self] at hc

private theorem injectivePowers {G : Type} [Group G]
    (torsion : ∀ g : G, g ≠ 1 → ∀ n : ℕ, 1 ≤ n → g ^ n ≠ 1)
    {t : G} (ht : t ≠ 1) : Function.Injective (fun i : ℕ => t ^ i) := by
  have diff (i j : ℕ) (hij : i < j) (he : t ^ i = t ^ j) : False := by
    have hprod : t ^ i * t ^ (j - i) = t ^ i * 1 := by
      rw [← pow_add, show i + (j - i) = j by omega, mul_one, he]
    exact torsion t ht (j - i) (by omega) (mul_left_cancel hprod)
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (diff i j h he).elim
  · exact h
  · exact (diff j i h he.symm).elim

private theorem leftSupportAtLeastThree {G : Type} [Group G]
    (torsion : ∀ g : G, g ≠ 1 → ∀ n : ℕ, 1 ≤ n → g ^ n ≠ 1)
    (α β : G →₀ ℚ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hz : ∀ g : G, qGroupMulC α β g = 0) : 3 ≤ α.support.card := by
  classical
  have hapos := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hα)
  obtain ⟨y, hy⟩ := Finsupp.support_nonempty_iff.mpr hβ
  by_contra hsmall
  rcases (show α.support.card = 1 ∨ α.support.card = 2 by omega) with h | h
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    have ha' : α a ≠ 0 := Finsupp.mem_support_iff.mp (by simp [ha])
    have h0 := hz (a * y)
    rw [byLeftSupport, ha, Finset.sum_singleton, inv_mul_cancel_left] at h0
    exact mul_ne_zero ha' (Finsupp.mem_support_iff.mp hy) h0
  · obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp h
    have ha : α a ≠ 0 := Finsupp.mem_support_iff.mp (by simp [hset])
    let t := b⁻¹ * a
    have ht : t ≠ 1 := fun h => hab (inv_mul_eq_one.mp h).symm
    have closed (z) (hzs : z ∈ β.support) : t * z ∈ β.support := by
      apply Finsupp.mem_support_iff.mpr
      intro hzero
      have h0 := hz (a * z)
      rw [byLeftSupport, hset, Finset.sum_pair hab, inv_mul_cancel_left,
        ← mul_assoc, ← show t = b⁻¹ * a by rfl, hzero, mul_zero, add_zero] at h0
      exact mul_ne_zero ha (Finsupp.mem_support_iff.mp hzs) h0
    have orbit (n : ℕ) : t ^ n * y ∈ β.support := by
      induction n with
      | zero => simpa using hy
      | succ n ih => simpa only [pow_succ', mul_assoc] using closed _ ih
    exact noInfiniteOrbit β.support (fun n => t ^ n * y)
      (fun _ _ he => injectivePowers torsion ht (mul_right_cancel he)) orbit

private theorem rightSupportAtLeastThree {G : Type} [Group G]
    (torsion : ∀ g : G, g ≠ 1 → ∀ n : ℕ, 1 ≤ n → g ^ n ≠ 1)
    (α β : G →₀ ℚ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hz : ∀ g : G, qGroupMulC α β g = 0) : 3 ≤ β.support.card := by
  classical
  have hbpos := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hβ)
  obtain ⟨y, hy⟩ := Finsupp.support_nonempty_iff.mpr hα
  by_contra hsmall
  rcases (show β.support.card = 1 ∨ β.support.card = 2 by omega) with h | h
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    have ha' : β a ≠ 0 := Finsupp.mem_support_iff.mp (by simp [ha])
    have h0 := hz (y * a)
    rw [byRightSupport, ha, Finset.sum_singleton, mul_inv_cancel_right] at h0
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hy) ha' h0
  · obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp h
    have ha : β a ≠ 0 := Finsupp.mem_support_iff.mp (by simp [hset])
    let t := a * b⁻¹
    have ht : t ≠ 1 := fun h => hab (mul_inv_eq_one.mp h)
    have closed (z) (hzs : z ∈ α.support) : z * t ∈ α.support := by
      apply Finsupp.mem_support_iff.mpr
      intro hzero
      have h0 := hz (z * a)
      rw [byRightSupport, hset, Finset.sum_pair hab, mul_inv_cancel_right,
        mul_assoc, ← show t = a * b⁻¹ by rfl, hzero, zero_mul, add_zero] at h0
      exact mul_ne_zero (Finsupp.mem_support_iff.mp hzs) ha h0
    have orbit (n : ℕ) : y * t ^ n ∈ α.support := by
      induction n with
      | zero => simpa using hy
      | succ n ih => simpa only [pow_succ, ← mul_assoc] using closed _ ih
    exact noInfiniteOrbit α.support (fun n => y * t ^ n)
      (fun _ _ he => injectivePowers torsion ht (mul_left_cancel he)) orbit

private theorem cancellation {G : Type} [Group G] {α β : G →₀ ℚ}
    (hz : ∀ g, qGroupMulC α β g = 0) {a b : G}
    (ha : a ∈ α.support) (hb : b ∈ β.support) :
    ∃ x ∈ α.support, ∃ y ∈ β.support,
      x * y = a * b ∧ (α x * β y) * (α a * β b) < 0 := by
  classical
  by_contra! hn
  let T (x y : G) : ℚ := if x * y = a * b then (α x * β y) * (α a * β b) else 0
  have hnon (x) (hx : x ∈ α.support) (y) (hy : y ∈ β.support) : 0 ≤ T x y := by
    dsimp [T]
    split
    · exact hn x hx y hy ‹x * y = a * b›
    · exact le_rfl
  have hsum : ∑ x ∈ α.support, ∑ y ∈ β.support, T x y = 0 := by
    have h := congrArg (fun q : ℚ => q * (α a * β b)) (hz (a * b))
    simpa only [qGroupMulC, Finset.sum_mul, ite_mul, zero_mul, T] using h
  have hpos : 0 < T a b := by
    simp only [T, ite_true]
    exact mul_self_pos.mpr (mul_ne_zero (Finsupp.mem_support_iff.mp ha)
      (Finsupp.mem_support_iff.mp hb))
  have hi := Finset.single_le_sum (f := T a) (fun y hy => hnon a ha y hy) hb
  have ho := Finset.single_le_sum (f := fun x => ∑ y ∈ β.support, T x y)
    (fun x hx => Finset.sum_nonneg (hnon x hx)) ha
  exact (hpos.trans_le (hi.trans ho)).ne' hsum

private theorem sameSignOfOpposite {a b c : ℚ} (ha : a * c < 0) (hb : b * c < 0) :
    0 < a * b := by
  rcases mul_neg_iff.mp ha with h | h <;> rcases mul_neg_iff.mp hb with h' | h'
  · exact mul_pos h.1 h'.1
  · exact (not_lt_of_gt h'.2 h.2).elim
  · exact (not_lt_of_gt h.2 h'.2).elim
  · exact mul_pos_of_neg_of_neg h.1 h'.1

private theorem threeSigns {G : Type} (f : G →₀ ℚ) (h : f.support.card = 3) :
    (∀ a ∈ f.support, ∀ b ∈ f.support, 0 < f a * f b) ∨
      ∃ a ∈ f.support, ∀ b ∈ f.support, b ≠ a → f b * f a < 0 := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hset⟩ := Finset.card_eq_three.mp h
  have ha : f a ≠ 0 := Finsupp.mem_support_iff.mp (by simp [hset])
  have hb : f b ≠ 0 := Finsupp.mem_support_iff.mp (by simp [hset])
  have hc : f c ≠ 0 := Finsupp.mem_support_iff.mp (by simp [hset])
  have uniform (hpa : 0 < f a) (hpb : 0 < f b) (hpc : 0 < f c) :
      ∀ x ∈ f.support, 0 < f x := by
    intro x hx
    simp only [hset, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have uniformNeg (hpa : f a < 0) (hpb : f b < 0) (hpc : f c < 0) :
      ∀ x ∈ f.support, f x < 0 := by
    intro x hx
    simp only [hset, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have minor (x : G) (hx : x ∈ f.support)
      (hy : a ≠ x → f a * f x < 0) (hz : b ≠ x → f b * f x < 0)
      (hw : c ≠ x → f c * f x < 0) :
      ∃ u ∈ f.support, ∀ v ∈ f.support, v ≠ u → f v * f u < 0 := by
    refine ⟨x, hx, ?_⟩
    intro y hy' hne
    simp only [hset, Finset.mem_insert, Finset.mem_singleton] at hy'
    rcases hy' with rfl | rfl | rfl
    · exact hy hne
    · exact hz hne
    · exact hw hne
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb <;>
    rcases lt_or_gt_of_ne hc with hc | hc
  · exact Or.inl fun x hx y hy => mul_pos_of_neg_of_neg (uniformNeg ha hb hc x hx) (uniformNeg ha hb hc y hy)
  · exact Or.inr (minor c (by simp [hset]) (fun _ => mul_neg_of_neg_of_pos ha hc)
      (fun _ => mul_neg_of_neg_of_pos hb hc) (fun h => (h rfl).elim))
  · exact Or.inr (minor b (by simp [hset]) (fun _ => mul_neg_of_neg_of_pos ha hb)
      (fun h => (h rfl).elim) (fun _ => mul_neg_of_neg_of_pos hc hb))
  · exact Or.inr (minor a (by simp [hset]) (fun h => (h rfl).elim)
      (fun _ => mul_neg_of_pos_of_neg hb ha) (fun _ => mul_neg_of_pos_of_neg hc ha))
  · exact Or.inr (minor a (by simp [hset]) (fun h => (h rfl).elim)
      (fun _ => mul_neg_of_neg_of_pos hb ha) (fun _ => mul_neg_of_neg_of_pos hc ha))
  · exact Or.inr (minor b (by simp [hset]) (fun _ => mul_neg_of_pos_of_neg ha hb)
      (fun h => (h rfl).elim) (fun _ => mul_neg_of_pos_of_neg hc hb))
  · exact Or.inr (minor c (by simp [hset]) (fun _ => mul_neg_of_pos_of_neg ha hc)
      (fun _ => mul_neg_of_pos_of_neg hb hc) (fun h => (h rfl).elim))
  · exact Or.inl fun x hx y hy => mul_pos (uniform ha hb hc x hx) (uniform ha hb hc y hy)

private theorem noThreeByThree {G : Type} [Group G]
    (ht : ∀ g : G, g ≠ 1 → ∀ n : ℕ, 1 ≤ n → g ^ n ≠ 1)
    {α β : G →₀ ℚ} (hA : α.support.card = 3) (hB : β.support.card = 3)
    (hz : ∀ g, qGroupMulC α β g = 0) : False := by
  classical
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < α.support.card)
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < β.support.card)
  rcases threeSigns α hA with hα | ⟨a, ha, hα⟩ <;> rcases threeSigns β hB with hβ | ⟨b, hb, hβ⟩
  · obtain ⟨x, hx, y, hy, _, hneg⟩ := cancellation hz hx₀ hy₀
    have hp := mul_pos (hα x hx x₀ hx₀) (hβ y hy y₀ hy₀)
    have he : (α x * β y) * (α x₀ * β y₀) = (α x * α x₀) * (β y * β y₀) := by ring
    exact (he ▸ hneg).not_gt hp
  · obtain ⟨b', hb', hne⟩ : ∃ y ∈ β.support, y ≠ b := by
      by_contra! h
      have hh : β.support ⊆ {b} := fun y hy => Finset.mem_singleton.mpr (h y hy)
      simpa [hB] using Finset.card_le_card hh
    let t := b' * b⁻¹
    have htn : t ≠ 1 := fun h => hne (mul_inv_eq_one.mp h)
    have step (x) (hx : x ∈ α.support) : x * t ∈ α.support := by
      obtain ⟨u, hu, v, hv, hp, hneg⟩ := cancellation hz hx hb'
      have hvb : v = b := by
        by_contra hn
        have hp' := mul_pos (hα u hu x hx) (sameSignOfOpposite (hβ v hv hn) (hβ b' hb' hne))
        have he : (α u * β v) * (α x * β b') = (α u * α x) * (β v * β b') := by ring
        exact (he ▸ hneg).not_gt hp'
      subst v
      have he : u = x * t := by
        simpa [t, mul_assoc] using (eq_mul_inv_iff_mul_eq.mpr hp)
      exact he ▸ hu
    have orbit (n : ℕ) : x₀ * t ^ n ∈ α.support := by
      induction n with
      | zero => simpa using hx₀
      | succ n ih => simpa only [pow_succ, ← mul_assoc] using step _ ih
    exact noInfiniteOrbit α.support (fun n => x₀ * t ^ n)
      (fun _ _ he => injectivePowers ht htn (mul_left_cancel he)) orbit
  · obtain ⟨a', ha', hne⟩ : ∃ x ∈ α.support, x ≠ a := by
      by_contra! h
      have hh : α.support ⊆ {a} := fun x hx => Finset.mem_singleton.mpr (h x hx)
      simpa [hA] using Finset.card_le_card hh
    let t := a⁻¹ * a'
    have htn : t ≠ 1 := fun h => hne (inv_mul_eq_one.mp h).symm
    have step (y) (hy : y ∈ β.support) : t * y ∈ β.support := by
      obtain ⟨u, hu, v, hv, hp, hneg⟩ := cancellation hz ha' hy
      have hua : u = a := by
        by_contra hn
        have hp' := mul_pos (sameSignOfOpposite (hα u hu hn) (hα a' ha' hne)) (hβ v hv y hy)
        have he : (α u * β v) * (α a' * β y) = (α u * α a') * (β v * β y) := by ring
        exact (he ▸ hneg).not_gt hp'
      subst u
      have he : v = t * y := by
        simpa [t, mul_assoc] using (eq_inv_mul_iff_mul_eq.mpr hp)
      exact he ▸ hv
    have orbit (n : ℕ) : t ^ n * y₀ ∈ β.support := by
      induction n with
      | zero => simpa using hy₀
      | succ n ih => simpa only [pow_succ', mul_assoc] using step _ ih
    exact noInfiniteOrbit β.support (fun n => t ^ n * y₀)
      (fun _ _ he => injectivePowers ht htn (mul_right_cancel he)) orbit
  · obtain ⟨x, hx, y, hy, hp, hneg⟩ := cancellation hz ha hb
    have hxa : x ≠ a := by
      rintro rfl
      have : y = b := mul_left_cancel hp
      subst y
      exact (not_lt_of_ge (mul_self_nonneg _)) hneg
    have hyb : y ≠ b := by
      rintro rfl
      exact hxa (mul_right_cancel hp)
    have hpos := mul_pos_of_neg_of_neg (hα x hx hxa) (hβ y hy hyb)
    have he : (α x * β y) * (α a * β b) = (α x * α a) * (β y * β b) := by ring
    exact (he ▸ hneg).not_gt hpos

theorem target_bound : KaplanskyChar0ZeroDivisorMinSupportProductBound (12) := by
  intro G _ ht α β hα hβ hz
  have ha := leftSupportAtLeastThree ht α β hα hβ hz
  have hb := rightSupportAtLeastThree ht α β hα hβ hz
  obtain h | h : 4 ≤ α.support.card ∨ 4 ≤ β.support.card := by
    by_contra! h
    exact noThreeByThree ht (by omega) (by omega) hz
  · exact_mod_cast Nat.mul_le_mul h hb
  · exact_mod_cast Nat.mul_le_mul ha h

end SharpBounds

#print axioms SharpBounds.target_bound
