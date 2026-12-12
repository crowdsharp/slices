import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

private theorem markov_abs_pair {a b K : ℝ} (ha : |a| ≤ K) (hb : |b| ≤ K) :
    |a+b| + |a-b| ≤ 2*K := by
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  by_cases h₁ : 0 ≤ a+b
  · rw [abs_of_nonneg h₁]
    by_cases h₂ : 0 ≤ a-b
    · rw [abs_of_nonneg h₂]
      linarith
    · rw [abs_of_neg (lt_of_not_ge h₂)]
      linarith
  · rw [abs_of_neg (lt_of_not_ge h₁)]
    by_cases h₂ : 0 ≤ a-b
    · rw [abs_of_nonneg h₂]
      linarith
    · rw [abs_of_neg (lt_of_not_ge h₂)]
      linarith

private theorem markov_4_kernel (s y : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 3/4)
    (hy : -1 ≤ y) (hy' : y ≤ 1) :
    let A := 4*y^3-y
    let B := 3*y^2-1/2
    let C := 8*y^3-4*y
    let D := 2*s*(3*y^2-1)
    let E := 8*y^3-6*y
    |A+B|+|A-B|+|C+D|+|C-D|+|E| ≤ 16 := by
  let a (x : ℝ) := 4*x^3-x
  let b (x : ℝ) := 3*x^2-1/2
  let c (x : ℝ) := 8*x^3-4*x
  let d (x : ℝ) := 2*s*(3*x^2-1)
  let e (x : ℝ) := 8*x^3-6*x
  let W (x : ℝ) := |a x+b x|+|a x-b x|+|c x+d x|+|c x-d x|+|e x|
  change W y ≤ 16
  have horient (x : ℝ) : W (-x) = W x := by
    have ha : a (-x) = -a x := by dsimp only [a]; ring
    have hb : b (-x) = b x := by dsimp only [b]; ring
    have hc : c (-x) = -c x := by dsimp only [c]; ring
    have hd : d (-x) = d x := by dsimp only [d]; ring
    have he : e (-x) = -e x := by dsimp only [e]; ring
    simp only [W, ha,hb,hc,hd,he]
    rw [show -a x+b x = -(a x-b x) by ring, show -a x-b x = -(a x+b x) by ring,
      show -c x+d x = -(c x-d x) by ring, show -c x-d x = -(c x+d x) by ring]
    simp only [abs_neg]
    ring
  suffices h : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → W x ≤ 16 by
    by_cases h₀ : 0 ≤ y
    · exact h y h₀ hy'
    · rw [← horient]
      exact h (-y) (by linarith) (by linarith)
  intro x hx hx'
  have hc₀ : x^2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ 1+x by linarith)]
  by_cases hmid : x ≤ 9/10
  · have hxs : x^2 ≤ 81/100 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hmid) (show 0 ≤ 9/10+x by linarith)]
    have ha : |a x| ≤ 9/4 := by
      rw [show a x = x*(4*x^2-1) by dsimp only [a]; ring, abs_mul, abs_of_nonneg hx]
      have hl : |4*x^2-1| ≤ (9/4 : ℝ) := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
      nlinarith [mul_le_mul hx' hl (abs_nonneg (4*x^2-1)) (zero_le_one' ℝ)]
    have hb : |b x| ≤ 9/4 := abs_le.mpr ⟨by dsimp only [b]; nlinarith,by dsimp only [b]; nlinarith⟩
    have hc : |c x| ≤ 4 := by
      rw [show c x = x*(8*x^2-4) by dsimp only [c]; ring, abs_mul, abs_of_nonneg hx]
      have hl : |8*x^2-4| ≤ (4:ℝ) := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
      nlinarith [mul_le_mul hx' hl (abs_nonneg (8*x^2-4)) (zero_le_one' ℝ)]
    have hd : |d x| ≤ 4 := by
      dsimp only [d]
      rw [abs_mul, abs_of_nonneg (show 0≤2*s by linarith)]
      have hl : |3*x^2-1| ≤ (2:ℝ) := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
      nlinarith [mul_le_mul (show 2*s ≤ 2 by linarith) hl (abs_nonneg _) (show (0:ℝ)≤2 by norm_num)]
    have he : |e x| ≤ 2 := by
      apply abs_le.mpr
      dsimp only [e]
      constructor
      · nlinarith [mul_nonneg (show 0≤2*(x+1) by linarith) (sq_nonneg (2*x-1))]
      · nlinarith [mul_nonneg (show 0≤2*(1-x) by linarith) (sq_nonneg (2*x+1))]
    dsimp only [W]
    linarith [markov_abs_pair ha hb, markov_abs_pair hc hd]
  · have hX : 9/10 ≤ x := le_of_not_ge hmid
    have hsq : (81/100 : ℝ) ≤ x^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hX) (show 0≤x+9/10 by linarith)]
    have hb : 0 ≤ b x := by dsimp only [b]; linarith
    have hd : 0 ≤ d x := mul_nonneg (by linarith) (by linarith)
    have hminA : 0 ≤ a x-b x := by
      dsimp only [a,b]
      nlinarith [sq_nonneg (x-9/10), pow_nonneg (sub_nonneg.mpr hX) 3]
    have hminC : 0 ≤ c x-d x := by
      dsimp only [c,d]
      have hl := mul_nonneg (show 0 ≤ 3/4-s by linarith) (show 0 ≤ 3*x^2-1 by linarith)
      have hP : 0 ≤ 4*x^3-(9/4)*x^2-2*x+3/4 := by
        nlinarith [sq_nonneg (x-9/10), pow_nonneg (sub_nonneg.mpr hX) 3]
      linarith
    have he : 0 ≤ e x := by
      rw [show e x = x*(8*x^2-6) by dsimp only [e]; ring]
      exact mul_nonneg hx (by linarith)
    dsimp only [W]
    rw [abs_of_nonneg hminA, abs_of_nonneg hminC, abs_of_nonneg he,
      abs_of_nonneg (show 0≤a x+b x by linarith),
      abs_of_nonneg (show 0≤c x+d x by linarith)]
    dsimp only [a,c,e]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ 2*x^2+2*x+1 by positivity)]

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ma/b50-markov-deg4-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Markov Brothers' Derivative Inequality (degree `4`):
    if `|∑_{k≤{d} c_k x^k| ≤ M` on `[-1, 1]`, then `|∑_{k≤{d} k c_k x^(k-1)| ≤ C · M` on `[-1, 1]` (sharp `C = 16`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (c : Fin (4 + 1) → ℝ) (M : ℝ),
    0 ≤ M →
    (∀ x : ℝ, -1 ≤ x → x ≤ 1 → |∑ k : Fin (4 + 1), c k * x ^ k.1| ≤ M) →
    ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
      |∑ k : Fin 4, ((k.1 : ℝ) + 1) * c k.succ * x ^ k.1| ≤ C * M

theorem target_bound : target_pred (16) := by
  intro coeff M hM hb y hy hy'
  let s : ℝ := Real.sqrt 2 / 2
  have hs : 0 ≤ s := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have hs2 : s^2 = 1/2 := by dsimp only [s]; rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  have hs' : s ≤ 3/4 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < s + 3/4 by linarith)]
  let p (x : ℝ) := coeff 0 + coeff ((0 : Fin 4).succ)*x + coeff ((0 : Fin 3).succ.succ)*x^2 + coeff ((0 : Fin 2).succ.succ.succ)*x^3 + coeff ((0 : Fin 1).succ.succ.succ.succ)*x^4
  have hval (x : ℝ) (h₀ : -1≤x) (h₁ : x≤1) : |p x| ≤ M := by
    have hv := hb x h₀ h₁
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, pow_zero, pow_one, mul_one,
      Nat.reduceAdd, Nat.succ_eq_add_one, add_zero] at hv
    convert hv using 1
    dsimp only [p]
    ring
  let A := 4*y^3-y
  let B := 3*y^2-1/2
  let C := 8*y^3-4*y
  let D := 2*s*(3*y^2-1)
  let E := 8*y^3-6*y
  have hp : coeff ((0 : Fin 4).succ)+2*coeff ((0 : Fin 3).succ.succ)*y+3*coeff ((0 : Fin 2).succ.succ.succ)*y^2+4*coeff ((0 : Fin 1).succ.succ.succ.succ)*y^3 =
      p 1*(A+B)+p (-1)*(A-B)+p s*(-(C+D))+p (-s)*(-(C-D))+p 0*E := by
    have h3 : s^3 = s/2 := by rw [pow_succ, hs2]; ring
    have h4 : s^4 = 1/4 := by rw [show s^4 = (s^2)^2 by ring, hs2]; norm_num
    have h5 : s^5 = s/4 := by rw [pow_succ, h4]; ring
    dsimp only [p,A,B,C,D,E]
    have hn3 : (-s)^3 = -(s^3) := by ring
    have hn4 : (-s)^4 = s^4 := by ring
    norm_num [neg_sq, hn3, hn4, hs2, h3, h4]
    ring_nf
    simp only [hs2,h3,h4,h5]
    ring
  have hi (x k : ℝ) (hl : -1≤x) (hr : x≤1) : |p x*k| ≤ M*|k| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hval x hl hr) (abs_nonneg k)
  have hmain :
      |p 1*(A+B)+p (-1)*(A-B)+p s*(-(C+D))+p (-s)*(-(C-D))+p 0*E| ≤
        M*(|A+B|+|A-B|+|C+D|+|C-D|+|E|) := by
    let f₁ := p 1*(A+B)
    let f₂ := p (-1)*(A-B)
    let f₃ := p s*(-(C+D))
    let f₄ := p (-s)*(-(C-D))
    let f₅ := p 0*E
    change |f₁+f₂+f₃+f₄+f₅| ≤ _
    have u₁ := abs_add_le f₁ f₂
    have u₂ := abs_add_le (f₁+f₂) f₃
    have u₃ := abs_add_le (f₁+f₂+f₃) f₄
    have u₄ := abs_add_le (f₁+f₂+f₃+f₄) f₅
    have u₅ : |f₁| ≤ M*|A+B| := hi 1 _ (by norm_num) (by norm_num)
    have u₆ : |f₂| ≤ M*|A-B| := hi (-1) _ (by norm_num) (by norm_num)
    have u₇ : |f₃| ≤ M*|C+D| := by simpa only [abs_neg] using hi s (-(C+D)) (by linarith) (by linarith)
    have u₈ : |f₄| ≤ M*|C-D| := by simpa only [abs_neg] using hi (-s) (-(C-D)) (by linarith) (by linarith)
    have u₉ : |f₅| ≤ M*|E| := hi 0 _ (by norm_num) (by norm_num)
    linarith
  have hlast := mul_le_mul_of_nonneg_left (markov_4_kernel s y hs hs' hy hy') hM
  change M*(|A+B|+|A-B|+|C+D|+|C-D|+|E|) ≤ M*16 at hlast
  have hfinal : |coeff ((0 : Fin 4).succ)+2*coeff ((0 : Fin 3).succ.succ)*y+3*coeff ((0 : Fin 2).succ.succ.succ)*y^2+4*coeff ((0 : Fin 1).succ.succ.succ.succ)*y^3| ≤ 16*M := by
    rw [hp,mul_comm 16]
    exact hmain.trans hlast
  convert hfinal using 1
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, pow_zero, pow_one, mul_one,
    Nat.reduceAdd, Nat.succ_eq_add_one, add_zero, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
  ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
