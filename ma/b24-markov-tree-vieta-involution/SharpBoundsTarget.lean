module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B24MarkovTreeVietaInvolutionBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B24MarkovTreeVietaInvolutionBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b24-markov-tree-vieta-involution/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Markov's descent lemma (1880) — every positive Markov triple
    `a ≤ b ≤ c` with `a² + b² + c² = 3abc` and `c > 1` strictly descends via Vieta jumping
    `(a, b, 3ab - c)` with `0 < 3ab - c < c` (single tree, `C = 1`). -/
def B24MarkovTreeVietaInvolutionBound (C : ℝ) : Prop :=
  C = 1 ∧ ∀ a b c : ℕ, 1 ≤ a → a ≤ b → b ≤ c → 1 < c →
    a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c →
    0 < 3 * a * b - c ∧ 3 * a * b - c < c ∧
    a ^ 2 + b ^ 2 + (3 * a * b - c) ^ 2 = 3 * a * b * (3 * a * b - c)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : B24MarkovTreeVietaInvolutionBound (1) := by
  unfold B24MarkovTreeVietaInvolutionBound
  refine ⟨rfl,?_⟩
  have descend (a b c : ℤ) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : 1 < c)
      (h : a^2+b^2+c^2=3*a*b*c) :
      let r := 3*a*b-c
      b < c ∧ 0 < r ∧ r ≤ b ∧ a^2+b^2+r^2=3*a*b*r := by
    let r := 3*a*b-c
    have hb : 0 < b := by omega
    have ha0 : 0 < a := by omega
    have hc0 : 0 < c := by omega
    have hbc' : b < c := by
      by_contra! he
      have eq : c = b := by omega
      subst c
      have haB : a^2 ≤ b^2 := pow_le_pow_left₀ ha0.le hab 2
      by_cases h1 : a = 1
      · subst a
        nlinarith only [h,hc,show 1 < b^2 from pow_lt_pow_left₀ hc (by decide) (by decide)]
      · have hmul : 0 ≤ (3*a-3)*b^2 := mul_nonneg (by omega) (sq_nonneg b)
        have hn : 0 < (3*a-3)*b^2 := mul_pos (by omega) (sq_pos_of_pos hb)
        nlinarith only [h,haB,hn]
    have hr : c*r = a^2+b^2 := by dsimp only [r]; nlinarith only [h]
    have hr0 : 0 < r := by
      by_contra! hn
      have hcr := mul_nonpos_of_nonneg_of_nonpos hc0.le hn
      nlinarith only [hr,hcr,sq_pos_of_pos ha0,sq_nonneg b]
    have hF : (b-c)*(b-r) = a^2+2*b^2-3*a*b^2 := by dsimp only [r]; nlinarith only [h]
    have hR : r ≤ b := by
      by_contra! hn
      have hpos := mul_pos_of_neg_of_neg (sub_neg.mpr hbc') (sub_neg.mpr hn)
      have hAB : a^2 ≤ b^2 := pow_le_pow_left₀ ha0.le hab 2
      have hm : 0 ≤ (3*a-3)*b^2 := mul_nonneg (by omega) (sq_nonneg b)
      nlinarith only [hF,hpos,hAB,hm]
    refine ⟨hbc',hr0,hR,?_⟩
    calc
      a^2+b^2+r^2 = c*r+r^2 := by rw [hr]
      _ = 3*a*b*r := by dsimp only [r]; ring
  have nd (a b c : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : 1 < c)
      (h : a^2+b^2+c^2=3*a*b*c) :
      let r := 3*a*b-c
      b < c ∧ 0 < r ∧ r ≤ b ∧ a^2+b^2+r^2=3*a*b*r := by
    obtain ⟨hbc',hr0,hrb,hr⟩ := descend a b c (by exact_mod_cast ha)
      (by exact_mod_cast hab) (by exact_mod_cast hbc) (by exact_mod_cast hc) (by exact_mod_cast h)
    have hLE : c ≤ 3*a*b := by
      exact_mod_cast (show (c:ℤ) ≤ 3*(a:ℤ)*b by omega)
    have hEq : ((3*a*b-c:ℕ):ℤ) = 3*(a:ℤ)*b-c := by
      rw [Int.natCast_sub hLE]
      push_cast <;> rfl
    change 0 < 3*(a:ℤ)*(b:ℤ)-c at hr0
    change 3*(a:ℤ)*(b:ℤ)-c ≤ b at hrb
    change (a:ℤ)^2+(b:ℤ)^2+(3*(a:ℤ)*(b:ℤ)-c)^2=3*(a:ℤ)*(b:ℤ)*(3*(a:ℤ)*(b:ℤ)-c) at hr
    rw [← hEq] at hr0 hrb hr
    exact ⟨by exact_mod_cast hbc',by exact_mod_cast hr0,by exact_mod_cast hrb,by exact_mod_cast hr⟩
  intro a b c ha hab hbc hc h
  obtain ⟨hb,hr,hR,he⟩ := nd a b c ha hab hbc hc h
  exact ⟨hr,hR.trans_lt hb,he⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
