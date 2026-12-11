import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_nash_fixed_point_zero_regret/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Nash Regret-Reweighting Fixed-Point Lemma (p_i · ∑_r g_r = g_i & g_r ≥ 0 & p ∈ Δ_m ⇒ All Regrets g_r = 0!) (`lemma-nash-fixed-point-zero-regret`): Because ∑_i p_i (u_i − ∑_r p_r u_r) = 0, at least one i₀ with p_{i₀} > 0 satisfies u_{i₀} ≤ ∑_r p_r u_r, i.e. g_{i₀} = 0; then p_{i₀} (∑_r g_r) = g_{i₀} = 0 with p_{i₀} > 0 forces ∑_r g_r = 0, hence EVERY g_r = 0! -/
def lemma_nash_fixed_point_zero_regret_spec : Prop :=
  ∀ (m : ℕ) (p u : Fin m → ℝ),
    1 ≤ m →
    (∀ i : Fin m, 0 ≤ p i) → (∑ i : Fin m, p i = 1) →
    let v := ∑ r : Fin m, p r * u r
    let g := fun i : Fin m => max 0 (u i - v)
    (∀ i : Fin m, p i * (∑ r : Fin m, g r) = g i) →
    ∀ i : Fin m, u i ≤ v

theorem target_lemma : lemma_nash_fixed_point_zero_regret_spec := by
  intro m p u _ hp hone v g hfix i
  by_contra! hi
  have hgi : 0 < g i := lt_of_lt_of_le (sub_pos.mpr hi) (le_max_right _ _)
  have hG : 0 < ∑ j : Fin m, g j :=
    hgi.trans_le (Finset.single_le_sum (f := g) (fun j _ => le_max_left _ _) (Finset.mem_univ i))
  have hpi : 0 < p i := by
    by_contra! hh
    have hz := le_antisymm hh (hp i)
    rw [← hfix i, hz, zero_mul] at hgi
    exact (lt_irrefl _ hgi)
  have hnonneg (j) : 0 ≤ p j * (u j - v) := by
    rcases (hp j).eq_or_lt with hz | hj
    · rw [← hz, zero_mul]
    · have hgj : 0 < g j := (hfix j) ▸ (mul_pos hj hG)
      have hd : 0 < u j - v := (lt_max_iff.mp hgj).resolve_left (lt_irrefl 0)
      exact (mul_pos hj hd).le
  have hsum : (∑ j : Fin m, p j * (u j - v)) = 0 := by
    rw [Finset.sum_congr rfl (fun j _ => mul_sub (p j) (u j) v), Finset.sum_sub_distrib,
      ← Finset.sum_mul, hone, one_mul]
    exact sub_self v
  have hterm := Finset.single_le_sum (f := fun j => p j * (u j - v))
    (fun j _ => hnonneg j) (Finset.mem_univ i)
  rw [hsum] at hterm
  exact (not_lt_of_ge hterm) (mul_pos hpi (sub_pos.mpr hi))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
