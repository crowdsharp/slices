module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b28-markov-mod4-constraint/ (exclude .lake/) -/


namespace SharpBounds

/-- Locked Mathlib-bound specification for b28-markov-mod4-constraint. -/
def target_pred (C : ℝ) : Prop :=
  C = 1 ∧ ∀ (x y z : ℕ), x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z → Odd z → z % 4 = 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (1) := by
  unfold target_pred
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
  let P (a b c : ZMod 4) : Prop :=
    (a=1 ∧ b=1 ∧ c=1) ∨ (a=2 ∧ b=1 ∧ c=1) ∨ (a=1 ∧ b=2 ∧ c=1) ∨ (a=1 ∧ b=1 ∧ c=2)
  have swap : ∀ a b c : ZMod 4, P a b c → P b a c := by
    dsimp only [P]
    decide
  have rot : ∀ a b c : ZMod 4, P a b c → P b c a := by
    dsimp only [P]
    decide
  have perms (a b c : ZMod 4) (h : P a b c) : P b a c ∧ P a c b ∧ P b c a ∧ P c a b ∧ P c b a :=
    ⟨swap _ _ _ h, rot _ _ _ (swap _ _ _ h), rot _ _ _ h, rot _ _ _ (rot _ _ _ h), swap _ _ _ (rot _ _ _ h)⟩
  have flip : ∀ a b c : ZMod 4, P a b c → P a b (3*a*b-c) := by
    dsimp only [P]
    decide
  have last : ∀ a b c : ZMod 4, P a b c → c=1 ∨ c=2 := by
    dsimp only [P]
    decide
  have ordered (c : ℕ) : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ c →
      a^2+b^2+c^2=3*a*b*c → P (a:ZMod 4) (b:ZMod 4) (c:ZMod 4) := by
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro a b ha hab hbc he
      by_cases hc : 1 < c
      · obtain ⟨hb,hr0,hrb,hr⟩ := nd a b c ha hab hbc hc he
        let r := 3*a*b-c
        change 0 < r at hr0
        change r ≤ b at hrb
        change a^2+b^2+r^2=3*a*b*r at hr
        have hCalc : c+r = 3*a*b := by dsimp only [r] at *; omega
        have hR : (c:ZMod 4) = 3*(a:ZMod 4)*(b:ZMod 4)-(r:ZMod 4) := by
          apply eq_sub_of_add_eq
          have hh := congrArg (fun n : ℕ => (n:ZMod 4)) hCalc
          simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hh
        rw [hR]
        apply flip
        by_cases hra : r ≤ a
        · have hEq : r^2+a^2+b^2=3*r*a*b := by linarith only [hr]
          have hp := ih b hb r a (by omega) hra hab hEq
          exact (perms _ _ _ hp).2.2.1
        · have hEq : a^2+r^2+b^2=3*a*r*b := by linarith only [hr]
          have hp := ih b hb a r ha (by omega) hrb hEq
          exact (perms _ _ _ hp).2.1
      · have h1 : a = 1 := by omega
        have h2 : b = 1 := by omega
        have h3 : c = 1 := by omega
        subst a
        subst b
        subst c
        exact Or.inl ⟨rfl,rfl,rfl⟩
  have ordered_free (a b c : ℕ) (ha : 1≤a) (hb : 1≤b) (hc : 1≤c)
      (h : a^2+b^2+c^2=3*a*b*c) : P (a:ZMod 4) (b:ZMod 4) (c:ZMod 4) := by
    by_cases hab : a ≤ b
    · by_cases hbc : b ≤ c
      · exact ordered c a b ha hab hbc h
      · by_cases hac : a ≤ c
        · exact (perms _ _ _ (ordered b a c ha hac (by omega) (by linarith only [h]))).2.1
        · exact (perms _ _ _ (ordered b c a hc (by omega) hab (by linarith only [h]))).2.2.1
    · by_cases hac : a ≤ c
      · exact (perms _ _ _ (ordered c b a hb (by omega) hac (by linarith only [h]))).1
      · by_cases hbc : b ≤ c
        · exact (perms _ _ _ (ordered a b c hb hbc (by omega) (by linarith only [h]))).2.2.2.1
        · exact (perms _ _ _ (ordered a c b hc (by omega) (by omega) (by linarith only [h]))).2.2.2.2
  have conclusion (a b c : ℕ) (ha : 1≤a) (hb : 1≤b) (hc : 1≤c)
      (h : a^2+b^2+c^2=3*a*b*c) (ho : Odd c) : c % 4 = 1 := by
    rcases last _ _ _ (ordered_free a b c ha hb hc h) with h1 | h2
    · exact (ZMod.natCast_eq_natCast_iff' c 1 4).mp h1
    · have hs := (ZMod.natCast_eq_natCast_iff' c 2 4).mp h2
      obtain ⟨k,hk⟩ := ho
      omega
  intro x y z h ho
  have hz : 1 ≤ z := by obtain ⟨k,hk⟩ := ho; omega
  have hx : 1 ≤ x := by
    by_contra! hh
    have he : x=0 := by omega
    subst x
    have hz2 : 0 < z^2 := pow_pos (by omega) 2
    nlinarith only [h,hz2,sq_nonneg y]
  have hy : 1 ≤ y := by
    by_contra! hh
    have he : y=0 := by omega
    subst y
    have hz2 : 0 < z^2 := pow_pos (by omega) 2
    nlinarith only [h,hz2,sq_nonneg x]
  exact conclusion x y z hx hy hz h ho

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
