/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ol/b43-olson-davenport-f2-dim4-exact-5/ (exclude .lake/) -/

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace SharpBounds

/-- Exact Davenport Zero-Sum Constant D(𝔽₂⁴) ≤ C (Minimum Length Forcing a Nonempty Zero-Sum Subset) (`D(Z_2^4) = min{k : any k vectors in F_2^4 contain a nonempty XOR-zero subset} <= C  (8 -> sharp 5)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ f : ℕ → (ℕ × ℕ × ℕ × ℕ), (∃ S : Finset ℕ, S ⊆ Finset.Icc 1 5 ∧ S.Nonempty ∧ (S.sum (fun i => (f i).1)) % 2 = 0 ∧ (S.sum (fun i => (f i).2.1)) % 2 = 0 ∧ (S.sum (fun i => (f i).2.2.1)) % 2 = 0 ∧ (S.sum (fun i => (f i).2.2.2)) % 2 = 0) ∧ (5 : ℝ) ≤ C

private def coordinates (x : ℕ × ℕ × ℕ × ℕ) : Fin 4 → ℕ :=
  ![x.1, x.2.1, x.2.2.1, x.2.2.2]

private theorem bit_one (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  have hb : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  exact (hb x).resolve_left hx

theorem target_bound : target_pred 5 := by
  classical
  intro f
  let e : Fin 5 ↪ ℕ := ⟨fun i => i.val + 1, by intro i j h; change i.val + 1 = j.val + 1 at h; exact Fin.ext (by omega)⟩
  let v (i : Fin 5) (j : Fin 4) : ZMod 2 := coordinates (f (e i)) j
  have hdep : ¬ LinearIndependent (ZMod 2) v := by
    intro h
    have hdim := h.fintype_card_le_finrank
    rw [Module.finrank_pi] at hdim
    norm_num at hdim
  obtain ⟨c, hsum, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let T := Finset.univ.filter (fun i => c i ≠ 0)
  let S := T.map e
  have hS : S ⊆ Finset.Icc 1 5 := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_Icc.mpr ⟨by change 1 ≤ j.val + 1; omega,
      by change j.val + 1 ≤ 5; omega⟩
  have hnon : S.Nonempty := ⟨e i, Finset.mem_map.mpr ⟨i, by simp [T, hi], rfl⟩⟩
  have hcoord (j : Fin 4) :
      (∑ k ∈ S, coordinates (f k) j) % 2 = 0 := by
    apply Nat.dvd_iff_mod_eq_zero.mp
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sum, Finset.sum_map]
    have hn := congrFun hsum j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hn
    rw [← hn]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : c k = 0
    · simp [hk]
    · simp [hk, bit_one (c k) hk, v]
  exact ⟨⟨S, hS, hnon, hcoord 0, hcoord 1, hcoord 2, hcoord 3⟩, le_rfl⟩

end SharpBounds

#print axioms SharpBounds.target_bound
