/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-graham-scheduling-maxcut-approx`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-graham-scheduling-maxcut-approx/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp

namespace SharpBounds

/-- Grand Problem Specification — Graham's (2 − 1/m) Parallel List-Scheduling & Weighted Max-Cut 1/2 Theorems (`summit-graham-scheduling-maxcut-approx`):
    Decomposed into makespan Bottleneck-Job load averaging + uniform random cut expectation: foundational combinatorial approximation guarantees.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-graham-scheduling-maxcut-approx/`. -/
def target_conjecture : Prop :=
  (∀ (m n : ℕ) (p start : Fin n → ℝ) (j_last : Fin n) (OPT : ℝ),
    1 ≤ m → 1 ≤ n →
    (∀ j : Fin n, 0 ≤ p j ∧ p j ≤ OPT) →
    ((∑ j : Fin n, p j) ≤ (m : ℝ) * OPT) →
    ((m : ℝ) * start j_last ≤ ∑ j ∈ Finset.univ.erase j_last, p j) →
    (∀ j : Fin n, start j + p j ≤ start j_last + p j_last) →
    ∀ j : Fin n, start j + p j ≤ (2 - (1 : ℝ) / (m : ℝ)) * OPT) ∧
  (∀ (n : ℕ) (w : Fin n → Fin n → ℝ),
    (∀ u v : Fin n, 0 ≤ w u v ∧ w u v = w v u) →
    (∀ u : Fin n, w u u = 0) →
    ∃ S : Fin n → Bool,
      (1 / 2 : ℝ) * (∑ u : Fin n, ∑ v : Fin n, w u v) ≤
        ∑ u : Fin n, ∑ v : Fin n, (if S u ≠ S v then w u v else 0))

private def flipCut {n : ℕ} (u : Fin n) (S : Fin n → Bool) : Fin n → Bool :=
  fun v => if v=u then !(S v) else S v

private theorem cut_flip_involutive {n : ℕ} (u : Fin n) : Function.Involutive (flipCut u) := by
  intro S
  funext v
  by_cases hv : v=u <;> simp [flipCut,hv]

private theorem cut_pair_average {n : ℕ} (w : Fin n → Fin n → ℝ) (hd : ∀ u, w u u=0)
    (u v : Fin n) :
    (∑ S : Fin n → Bool, if S u ≠ S v then w u v else 0) =
      (2:ℝ)^n*((1/2:ℝ)*w u v) := by
  classical
  by_cases huv : u=v
  · subst v
    simp [hd]
  let F := fun S : Fin n → Bool => if S u ≠ S v then w u v else 0
  let e : Equiv.Perm (Fin n → Bool) :=
    ⟨flipCut u,flipCut u,cut_flip_involutive u,cut_flip_involutive u⟩
  have he : (∑ S, F S) = ∑ S, F (flipCut u S) :=
    Fintype.sum_equiv e _ _ (fun S => by change F S=F (flipCut u (flipCut u S)); rw [cut_flip_involutive u S])
  have hsum : (∑ S, F S) + (∑ S, F S) = ∑ _S : Fin n → Bool, w u v := by
    calc
      _ = (∑ S, F S) + (∑ S, F (flipCut u S)) := congrArg (fun x => (∑ S, F S)+x) he
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro S _
        cases hu : S u <;> cases hv : S v <;> simp [F,flipCut,hu,hv,Ne.symm huv]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hsum
  change (∑ S, F S) = _
  linarith only [hsum]

theorem target_theorem : target_conjecture := by
  constructor
  · intro m n p start jlast OPT hm hn hp hsum hstart hlast j
    have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
    have he := Finset.sum_erase_add Finset.univ p (Finset.mem_univ jlast)
    have h := calc
      (m:ℝ)*(start jlast+p jlast) = (m:ℝ)*start jlast+(m:ℝ)*p jlast := by ring
      _ ≤ (∑ j ∈ Finset.univ.erase jlast, p j)+(m:ℝ)*p jlast := add_le_add hstart le_rfl
      _ ≤ (m:ℝ)*OPT+((m:ℝ)-1)*OPT := by
        have hd := mul_le_mul_of_nonneg_left (hp jlast).2
          (sub_nonneg.mpr (by exact_mod_cast hm : (1:ℝ) ≤ m))
        linarith only [he,hsum,hd]
      _ = (m:ℝ)*((2-1/(m:ℝ))*OPT) := by field_simp <;> ring
    exact (hlast j).trans (le_of_mul_le_mul_left h hm0)
  · intro n w hw hd
    classical
    let score := fun S : Fin n → Bool => ∑ u : Fin n, ∑ v : Fin n, if S u ≠ S v then w u v else 0
    let total := (1/2:ℝ)*∑ u : Fin n, ∑ v : Fin n, w u v
    have he : (∑ S, score S) = (2:ℝ)^n*total := by
      unfold score total
      rw [Finset.sum_comm]
      have h (u : Fin n) : (∑ S : Fin n → Bool, ∑ v : Fin n, if S u ≠ S v then w u v else 0) =
          ∑ v : Fin n, (2:ℝ)^n*((1/2:ℝ)*w u v) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun v _ => cut_pair_average w hd u v)
      simp only [h,← Finset.mul_sum]
    obtain ⟨S,_,hS⟩ := Finset.exists_max_image Finset.univ score
      ⟨(fun _ => false),Finset.mem_univ _⟩
    have hh : (∑ S', score S') ≤ (2:ℝ)^n*score S := by
      have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n → Bool)))
        (fun S' hS' => hS S' hS')
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,
        Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using h
    rw [he] at hh
    exact ⟨S,le_of_mul_le_mul_left hh (by positivity)⟩

#print axioms target_theorem

end SharpBounds
