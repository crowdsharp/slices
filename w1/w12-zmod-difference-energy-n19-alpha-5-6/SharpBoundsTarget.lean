import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Group.Translate
import Mathlib.Data.Finset.CastCard
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace SharpBounds

private noncomputable abbrev cyclicQuadratic (n t : ℝ) : ℝ := t^2 + (1-t)^2/(n-1)

private theorem cyclicQuadratic_mono {n a b : ℝ} (hn : 1 < n)
    (ha : 1 ≤ n*a) (hab : a ≤ b) : cyclicQuadratic n a ≤ cyclicQuadratic n b := by
  have hlin : 0 ≤ n*(b+a)-2 := by
    have := mul_nonneg (show 0 ≤ n by linarith) (sub_nonneg.mpr hab)
    linarith
  have hprod := mul_nonneg (sub_nonneg.mpr hab) hlin
  have hp : 0 < n-1 := sub_pos.mpr hn
  unfold cyclicQuadratic
  apply (le_of_mul_le_mul_right ?_ hp)
  calc
    _ = a^2*(n-1) + (1-a)^2 := by rw [add_mul, div_mul_cancel₀ _ hp.ne']
    _ ≤ b^2*(n-1) + (1-b)^2 := by nlinarith only [hprod]
    _ = _ := by rw [add_mul, div_mul_cancel₀ _ hp.ne']

private theorem square_sum_floor {G : Type*} [Fintype G] [Zero G]
    (f : G → ℝ) (hn : 1 < (Fintype.card G : ℝ)) (hm : (∑ x, f x) = 1) :
    cyclicQuadratic (Fintype.card G) (f 0) ≤ ∑ x, f x^2 := by
  classical
  let s := (Finset.univ : Finset G).erase 0
  have hs : (s.card : ℝ) = (Fintype.card G : ℝ)-1 := by
    simp only [s, Finset.cast_card_erase_of_mem (Finset.mem_univ (0 : G)), Finset.card_univ]
  have hf : (∑ x ∈ s, f x) = 1 - f 0 := by
    have h := Finset.sum_erase_add Finset.univ f (Finset.mem_univ (0 : G))
    linarith only [show (∑ x ∈ s, f x) + f 0 = ∑ x, f x from h, hm]
  have hq := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hs, hf] at hq
  unfold cyclicQuadratic
  rw [← Finset.sum_erase_add Finset.univ (fun x => f x^2) (Finset.mem_univ (0 : G))]
  have h := (div_le_iff₀ (sub_pos.mpr hn)).2 (show (1-f 0)^2 ≤
      (∑ x ∈ s, f x^2) * ((Fintype.card G : ℝ)-1) by simpa only [mul_comm] using hq)
  linarith only [h]

private def correlation {G : Type*} [Fintype G] [Sub G] (f : G → ℝ) (d : G) : ℝ :=
  ∑ x, f x * f (x-d)

private theorem correlation_mass {G : Type*} [Fintype G] [AddCommGroup G]
    (f : G → ℝ) (hf : (∑ x, f x) = 1) : (∑ d, correlation f d) = 1 := by
  classical
  have shift (x : G) : (∑ d, f (x-d)) = 1 := by
    exact (Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun _ => rfl)).trans hf
  calc
    _ = ∑ x, ∑ d, f x * f (x-d) := Finset.sum_comm
    _ = 1 := by simp only [← Finset.mul_sum, shift, mul_one, hf]

/- @donor: cyclic-difference-energy-floor-chubbychacha | Exact energy floor from two finite Cauchy–Schwarz inequalities. -/
theorem cyclic_difference_energy_floor {G : Type*} [Fintype G] [AddCommGroup G]
    (f : G → ℝ) (a : ℝ) (hn : 1 < (Fintype.card G : ℝ))
    (ha : 1 ≤ (Fintype.card G : ℝ)*a) (hf : (∑ x, f x) = 1) (hfa : a ≤ f 0) :
    cyclicQuadratic (Fintype.card G) (cyclicQuadratic (Fintype.card G) a) ≤
      ∑ d, (∑ x : G, f x * f (x-d))^2 := by
  classical
  let n : ℝ := Fintype.card G
  let b := cyclicQuadratic n a
  have hb : 1 ≤ n*b := by
    have hp : 0 < n-1 := sub_pos.mpr hn
    apply (le_of_mul_le_mul_right ?_ hp)
    have hid : (n*b-1)*(n-1) = (n*a-1)^2 := by
      dsimp [b, cyclicQuadratic]
      rw [sub_mul, mul_assoc, add_mul, div_mul_cancel₀ _ hp.ne']
      ring1
    nlinarith only [hid, sq_nonneg (n*a-1)]
  have ho : b ≤ correlation f 0 := by
    have hq := (cyclicQuadratic_mono hn ha hfa).trans (square_sum_floor f hn hf)
    simpa only [b, n, correlation, sub_zero, pow_two] using hq
  exact (cyclicQuadratic_mono hn hb ho).trans
    (square_sum_floor (correlation f) hn (correlation_mass f hf))

example (f : ZMod 2 → ℝ) (h : (∑ x, f x) = 1) (h0 : (1 : ℝ) ≤ f 0) :
    1 ≤ ∑ d, (∑ x : ZMod 2, f x * f (x-d))^2 := by
  simpa [ZMod.card, cyclicQuadratic] using
    cyclic_difference_energy_floor f 1 (by simp [ZMod.card]) (by simp [ZMod.card]) h h0
/- @end_donor -/

private theorem sum_flat {G : Type*} [Fintype G] [Zero G] (f : G → ℝ) (u : ℝ)
    (h : ∀ x ≠ 0, f x = u) :
    (∑ x, f x) = f 0 + ((Fintype.card G : ℝ)-1)*u := by
  classical
  rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ (0 : G))]
  have hflat : (∑ x ∈ Finset.univ.erase 0, f x) = ∑ x ∈ (Finset.univ : Finset G).erase 0, u :=
    Finset.sum_congr rfl (fun x hx => h x (Finset.mem_erase.mp hx).1)
  simp only [hflat, Finset.sum_const, nsmul_eq_mul,
    Finset.cast_card_erase_of_mem (Finset.mem_univ (0 : G)), Finset.card_univ]
  ring1

private theorem mul_div_square_cancel {x q : ℝ} (hq : q ≠ 0) :
    q * (x / q)^2 = x^2 / q := by
  rw [div_pow, pow_two q, ← div_div, ← mul_div_assoc, mul_div_cancel₀ _ hq]

private theorem cyclic_energy_equality {G : Type*} [Fintype G] [AddCommGroup G]
    (a : ℝ) (hn : 1 < (Fintype.card G : ℝ)) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ∃ f : G → ℝ, (∀ x, 0 ≤ f x) ∧ (∑ x, f x) = 1 ∧ a ≤ f 0 ∧
      (∑ d, (∑ x : G, f x * f (x-d))^2) =
        cyclicQuadratic (Fintype.card G) (cyclicQuadratic (Fintype.card G) a) := by
  classical
  let n : ℝ := Fintype.card G
  have hn0 : (Fintype.card G : ℝ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hn)
  let u := (1-a)/(n-1)
  let bump : G → ℝ := fun x => if x=0 then 1 else 0
  let f : G → ℝ := fun x => u + (a-u)*bump x
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hn.le)
  have hzero : f 0 = a := by simp [f, bump]
  have hoff (x : G) (hx : x ≠ 0) : f x = u := by simp [f, bump, hx]
  have hm : (∑ x, f x) = 1 := by
    rw [sum_flat f u hoff, hzero]
    change a + (n-1)*((1-a)/(n-1)) = 1
    rw [mul_div_cancel₀ _ hn0]
    ring1
  refine ⟨f, ?_, hm, hzero.ge, ?_⟩
  · intro x
    by_cases hx : x = 0
    · simpa [hx,hzero] using ha
    · simpa [hoff x hx] using hu
  let g : G → ℝ := correlation f
  let b := cyclicQuadratic n a
  have hg0 : g 0 = b := by
    change (∑ x, f x * f (x-0)) = b
    simp only [sub_zero, ← pow_two]
    rw [sum_flat (fun x => f x^2) (u^2) (fun x hx => by rw [hoff x hx]), hzero]
    simp only [u, b, n, cyclicQuadratic, mul_div_square_cancel hn0]
  have hsb : (∑ x, bump x) = 1 := by simp [bump]
  have hflat (d : G) (hd : d ≠ 0) : g d = n*u^2 + 2*u*(a-u) := by
    have hshift : (∑ x, bump (x-d)) = 1 :=
      (Fintype.sum_equiv (Equiv.subRight d) _ _ (fun _ => rfl)).trans hsb
    have hdisjoint (x : G) : bump x * bump (x-d) = 0 := by
      by_cases hx : x=0
      · simp [bump, hx, neg_eq_zero, hd]
      · simp [bump, hx]
    calc
      g d = ∑ x, (u^2 + (u*(a-u))*bump x + (u*(a-u))*bump (x-d)) := by
        apply Finset.sum_congr rfl
        intro x _
        dsimp only [f]
        nlinarith only [congrArg (fun t => (a-u)^2*t) (hdisjoint x)]
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Finset.mul_sum, hsb, hshift]
        change n*u^2 + (u*(a-u))*1 + (u*(a-u))*1 = _
        ring1
  let v := n*u^2 + 2*u*(a-u)
  have hmass := correlation_mass f hm
  change (∑ d, g d) = 1 at hmass
  rw [sum_flat g v hflat, hg0] at hmass
  have hv : v = (1-b)/(n-1) := by
    apply (eq_div_iff hn0).2
    change b + (n-1)*v = 1 at hmass
    linarith only [hmass]
  change (∑ d, g d^2) = cyclicQuadratic n b
  rw [sum_flat (fun d => g d^2) (v^2) (fun d hd => by rw [hflat d hd]), hg0,hv]
  simp only [n, cyclicQuadratic, mul_div_square_cancel hn0]

end SharpBounds

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-zmod-difference-energy-n19-alpha-5-6` — Additive Combinatorics · Cyclic Additive Energy):
    Cyclic Group ℤ/19ℤ Difference-Convolution Additive Energy Floor at Zero-Mass α = 5/6.
    Exact minimum cyclic difference-convolution energy E_-(f) ≥ β² + (1−β)²/(19−1) = 3700027/7558272 on ℤ/19ℤ when f(0) ≥ 5/6, strictly exceeding the diagonal/uniform floor 203401/419904. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (f : ZMod 19 → ℝ),
    (∀ x : ZMod 19, 0 ≤ f x) →
    (∑ x : ZMod 19, f x) = 1 →
    ((5 : ℝ) / (6 : ℝ)) ≤ f 0 →
    C ≤ (∑ d : ZMod 19, (∑ x : ZMod 19, f x * f (x - d)) ^ 2)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3700027/7558272 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro f _ hf hfa
  have h := cyclic_difference_energy_floor f (5/6 : ℝ)
    (by norm_num [ZMod.card]) (by norm_num [ZMod.card]) hf hfa
  norm_num [ZMod.card, cyclicQuadratic] at h ⊢
  exact h

theorem upper_bound_for_any_valid_constant (C : ℝ) (hc : target_pred C) :
    C ≤ (3700027/7558272 : ℝ) := by
  obtain ⟨f, hpos, hm, h0, he⟩ := cyclic_energy_equality (G := ZMod 19) (5/6 : ℝ)
    (by norm_num [ZMod.card]) (by norm_num) (by norm_num)
  have h := hc.2 f hpos hm h0
  rw [he] at h
  norm_num [ZMod.card, cyclicQuadratic] at h ⊢
  exact h
end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
