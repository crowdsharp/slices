module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b50-markov-deg2-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Markov Brothers' Derivative Inequality (degree `2`):
    if `|∑_{k≤{d} c_k x^k| ≤ M` on `[-1, 1]`, then `|∑_{k≤{d} k c_k x^(k-1)| ≤ C · M` on `[-1, 1]` (sharp `C = 4`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (c : Fin (2 + 1) → ℝ) (M : ℝ),
    0 ≤ M →
    (∀ x : ℝ, -1 ≤ x → x ≤ 1 → |∑ k : Fin (2 + 1), c k * x ^ k.1| ≤ M) →
    ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
      |∑ k : Fin 2, ((k.1 : ℝ) + 1) * c k.succ * x ^ k.1| ≤ C * M

theorem target_bound : target_pred (4) := by
  unfold target_pred
  intro c M hM H x hx hy
  let P (z : ℝ) := ∑ i : Fin (2+1), c i * z^i.val
  have sample0 : |P (-1 : ℝ)| ≤ M := H _ (by norm_num) (by norm_num)
  have lim0 := abs_le.mp sample0
  have sample1 : |P (0 : ℝ)| ≤ M := H _ (by norm_num) (by norm_num)
  have lim1 := abs_le.mp sample1
  have sample2 : |P (1 : ℝ)| ≤ M := H _ (by norm_num) (by norm_num)
  have lim2 := abs_le.mp sample2
  let t : ℝ := (x-(-1 : ℝ))/(2 : ℝ)
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  let e0 : ℝ := (-3 / 2 : ℝ)*P (-1 : ℝ) + (2 : ℝ)*P (0 : ℝ) + (-1 / 2 : ℝ)*P (1 : ℝ)
  have he0 : |e0| ≤ 4*M := by
    apply abs_le.mpr
    dsimp only [e0]
    constructor <;> linarith only [hM,lim0.1,lim0.2, lim1.1,lim1.2, lim2.1,lim2.2]
  let e1 : ℝ := (1 / 2 : ℝ)*P (-1 : ℝ) + (-2 : ℝ)*P (0 : ℝ) + (3 / 2 : ℝ)*P (1 : ℝ)
  have he1 : |e1| ≤ 4*M := by
    apply abs_le.mpr
    dsimp only [e1]
    constructor <;> linarith only [hM,lim0.1,lim0.2, lim1.1,lim1.2, lim2.1,lim2.2]
  have he : (∑ j : Fin 2, ((j.val:ℝ)+1)*c j.succ*x^j.val) = (1 * t^0 * (1-t)^1)*e0 + (1 * t^1 * (1-t)^0)*e1 := by
    norm_num [P,t,Fin.sum_univ_succ,Fin.val_succ,e0,e1] <;> ring
  rw [he]
  have hn0 : 0 ≤ (1 * t^0 * (1-t)^1) := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht _)) (pow_nonneg (sub_nonneg.mpr ht1) _)
  have hu0 := mul_le_mul_of_nonneg_left (abs_le.mp he0).2 hn0
  have hl0 := mul_le_mul_of_nonneg_left (abs_le.mp he0).1 hn0
  have hn1 : 0 ≤ (1 * t^1 * (1-t)^0) := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht _)) (pow_nonneg (sub_nonneg.mpr ht1) _)
  have hu1 := mul_le_mul_of_nonneg_left (abs_le.mp he1).2 hn1
  have hl1 := mul_le_mul_of_nonneg_left (abs_le.mp he1).1 hn1
  have hweight : ((1 * t^0 * (1-t)^1) + (1 * t^1 * (1-t)^0)) * (4*M) = 4*M := by ring
  have hweightn : ((1 * t^0 * (1-t)^1) + (1 * t^1 * (1-t)^0)) * (-(4*M)) = -(4*M) := by ring
  apply abs_le.mpr
  constructor <;> linarith only [hweight,hweightn,hu0,hl0, hu1,hl1]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
