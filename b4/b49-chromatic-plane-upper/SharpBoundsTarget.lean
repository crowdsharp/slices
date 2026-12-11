/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/b49-chromatic-plane-upper/ (exclude .lake/) -/

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Hadwiger–Nelson upper bound `χ(ℝ²) ≤ C`:
    there exists `k ≤ C` and a `k`-coloring of `ℝ²` with no monochromatic unit-distance pair. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (k : ℕ) (col : ℝ × ℝ → Fin k),
    (k : ℝ) ≤ C ∧
    ∀ p q : ℝ × ℝ,
      (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 1 → col p ≠ col q

private def Q (a b : ℝ) : ℝ := a^2 + a*b + b^2

private theorem triangle_cover (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    Q a b ≤ 11/32 ∨ Q (a-1) b ≤ 11/32 ∨ Q a (b-1) ≤ 11/32 := by
  by_contra! h
  have h₁ := mul_le_mul_of_nonneg_left h.1.le (show 0 ≤ 1-a-b by linarith)
  have h₂ := mul_le_mul_of_nonneg_left h.2.1.le ha
  have h₃ := mul_le_mul_of_nonneg_left h.2.2.le hb
  have havg : (1-a-b)*Q a b + a*Q (a-1) b + b*Q a (b-1) = a+b-Q a b := by
    unfold Q
    ring
  have hbound : a+b-Q a b ≤ 1/3 := by
    unfold Q
    nlinarith only [sq_nonneg (a+b-2/3), sq_nonneg (a-b)]
  linarith only [h₁, h₂, h₃, havg, hbound]

private noncomputable def lattice (a b : ℝ) : ℂ :=
  ⟨(4/5)*(a+b/2), (2/5)*Real.sqrt 3*b⟩

private noncomputable def center (z : ℤ × ℤ) : ℂ := lattice z.1 z.2

private theorem lattice_dist (a b c d : ℝ) :
    ‖lattice a b - lattice c d‖^2 = (16/25)*Q (a-c) (b-d) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, lattice, ← sq]
  rw [show ((2/5)*Real.sqrt 3*b-(2/5)*Real.sqrt 3*d)^2 =
    (4/25)*(Real.sqrt 3)^2*(b-d)^2 by ring, Real.sq_sqrt (by norm_num)]
  unfold Q
  ring

private theorem covered (z : ℂ) : ∃ c : ℤ × ℤ, ‖z - center c‖^2 ≤ (0.47:ℝ)^2 := by
  let v := z.im / ((2/5)*Real.sqrt 3)
  let u := z.re / (4/5) - v/2
  have hz : z = lattice u v := by
    apply Complex.ext
    · change z.re = (4/5)*(u+v/2)
      dsimp [u]
      ring
    · change z.im = (2/5)*Real.sqrt 3*v
      dsimp [v]
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)).ne']
  let i := ⌊u⌋
  let j := ⌊v⌋
  let a := u - (i : ℝ)
  let b := v - (j : ℝ)
  have ha : 0 ≤ a := sub_nonneg.mpr (Int.floor_le u)
  have hb : 0 ≤ b := sub_nonneg.mpr (Int.floor_le v)
  have ha₁ : a ≤ 1 := (Int.fract_lt_one u).le
  have hb₁ : b ≤ 1 := (Int.fract_lt_one v).le
  have choose (di dj : ℤ) (h : Q (a-(di:ℝ)) (b-(dj:ℝ)) ≤ 11/32) :
      ∃ c : ℤ × ℤ, ‖z-center c‖^2 ≤ (0.47:ℝ)^2 := by
    refine ⟨(i+di,j+dj), ?_⟩
    rw [hz, show center (i+di,j+dj) = lattice (↑(i+di)) (↑(j+dj)) from rfl, lattice_dist]
    push_cast
    rw [show u - ((i:ℝ)+(di:ℝ)) = a-di by dsimp [a]; ring,
      show v - ((j:ℝ)+(dj:ℝ)) = b-dj by dsimp [b]; ring]
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (by norm_num)
  by_cases h : a+b ≤ 1
  · rcases triangle_cover a b ha hb h with h₀ | h₁ | h₂
    · exact choose 0 0 (by simpa using h₀)
    · exact choose 1 0 (by simpa using h₁)
    · exact choose 0 1 (by simpa using h₂)
  · rcases triangle_cover (1-a) (1-b) (by linarith) (by linarith) (by linarith) with h₀ | h₁ | h₂
    · apply choose 1 1
      push_cast
      convert h₀ using 1
      unfold Q
      ring
    · apply choose 0 1
      push_cast
      simp only [sub_zero]
      convert h₁ using 1
      unfold Q
      ring
    · apply choose 1 0
      push_cast
      simp only [sub_zero]
      convert h₂ using 1
      unfold Q
      ring

private def hue (z : ℤ × ℤ) : Fin 7 :=
  ⟨((z.1 + 3*z.2) % 7).toNat, by
    have h := Int.emod_lt_of_pos (z.1 + 3*z.2) (by decide : (0:ℤ)<7)
    omega⟩

private theorem same_hue_separation {p q : ℤ × ℤ} (hpq : p ≠ q) (hue_eq : hue p = hue q) :
    (112/25 : ℝ) ≤ ‖center p - center q‖ ^ 2 := by
  let a := p.1-q.1
  let b := p.2-q.2
  have hc := congrArg (fun z : Fin 7 => z.val) hue_eq
  change ((p.1+3*p.2)%7).toNat = ((q.1+3*q.2)%7).toNat at hc
  have hm : (a+3*b)%7 = 0 := by
    dsimp [a,b]
    omega
  obtain ⟨t, ht⟩ := Int.dvd_iff_emod_eq_zero.mpr hm
  have he : a = 7*t-3*b := by omega
  have hne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    exact hpq (Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2))
  have hp : 0 < a^2+b^2 := by
    rcases hne with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
  have hp' : 0 < a^2 + a*b + b^2 := by nlinarith only [hp, sq_nonneg (a+b)]
  have hdiv : a^2 + a*b + b^2 = 7*(7*t^2-5*t*b+b^2) := by rw [he]; ring
  have hsize : 7 ≤ a^2+a*b+b^2 := by omega
  have hsize' : (7:ℝ) ≤ (a:ℝ)^2+(a:ℝ)*(b:ℝ)+(b:ℝ)^2 := by exact_mod_cast hsize
  unfold center
  rw [lattice_dist]
  have ha : ((p.1:ℝ)-(q.1:ℝ)) = (a:ℝ) := by simp [a]
  have hb : ((p.2:ℝ)-(q.2:ℝ)) = (b:ℝ) := by simp [b]
  rw [ha, hb]
  unfold Q
  linarith only [hsize']

theorem target_bound : target_pred 7 := by
  let lift (p : ℝ × ℝ) : ℂ := ⟨p.1,p.2⟩
  let index (p : ℝ × ℝ) := Classical.choose (covered (lift p))
  have hnear (p : ℝ × ℝ) : dist (lift p) (center (index p)) ≤ 0.47 := by
    rw [dist_eq_norm]
    have h := Classical.choose_spec (covered (lift p))
    change ‖lift p - center (index p)‖^2 ≤ (0.47:ℝ)^2 at h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by decide : (2:ℕ) ≠ 0)).mp h
  refine ⟨7, fun p => hue (index p), by norm_num, ?_⟩
  intro p q hunit hc
  have hu : dist (lift p) (lift q) = 1 := by
    rw [dist_eq_norm]
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : (2:ℕ) ≠ 0)).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    simpa only [Complex.sub_re, Complex.sub_im, lift, pow_two, one_mul] using hunit
  by_cases hi : index p = index q
  · have ht := dist_triangle (lift p) (center (index p)) (lift q)
    rw [hu, hi, dist_comm (center (index q)) (lift q)] at ht
    have hp := hnear p
    rw [hi] at hp
    linarith [hnear q]
  · have hsep := same_hue_separation hi hc
    have h₁ := dist_triangle (center (index p)) (lift p) (center (index q))
    have h₂ := dist_triangle (lift p) (lift q) (center (index q))
    rw [dist_comm (center (index p)) (lift p)] at h₁
    rw [hu] at h₂
    have hdist : dist (center (index p)) (center (index q)) ≤ 1.94 := by
      linarith only [h₁, h₂, hnear p, hnear q]
    rw [dist_eq_norm] at hdist
    have hh := (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by decide : (2:ℕ) ≠ 0)).mpr hdist
    norm_num at hh hsep
    linarith only [hh, hsep]

#print axioms target_bound

end SharpBounds
