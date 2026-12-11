/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-schwartz-zippel-demillo-lipton`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-schwartz-zippel-demillo-lipton/ (exclude .lake/) -/

import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Schwartz–Zippel–DeMillo–Lipton Multivariate Polynomial Zero-Count Upper Bound (`summit-schwartz-zippel-demillo-lipton`):
    Every non-zero n-variate polynomial P ∈ ℝ[x₁..x_n] of total degree d = P.totalDegree vanishes on at most d · |S|^{n − 1} points of any finite grid S^n — powering randomized Polynomial Identity Testing (PIT) and bipartite matching checks!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-schwartz-zippel-demillo-lipton/`. -/
def target_conjecture : Prop :=
  ∀ (n d : ℕ) (P : MvPolynomial (Fin n) ℝ) (S : Finset ℝ),
    P ≠ 0 → P.totalDegree ≤ d → 1 ≤ S.card →
    ((Finset.univ.filter (fun s : Fin n → {x // x ∈ S} =>
      MvPolynomial.eval (fun i => (s i).val) P = 0)).card) ≤ d * (S.card ^ (n - 1))

theorem target_theorem : target_conjecture := by
  intro n d P S hP hd hS
  classical
  let A := Finset.univ.filter (fun s : Fin n → {x // x ∈ S} =>
    MvPolynomial.eval (fun i => (s i).val) P = 0)
  let B := (Fintype.piFinset fun _ : Fin n => S).filter (fun s => MvPolynomial.eval s P = 0)
  have hcard : A.card = B.card := by
    refine Finset.card_bij (fun f _ i => (f i).val) ?_ ?_ ?_
    · intro a ha
      have hv := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => (a i).property), hv⟩
    · intro a _ b _ he
      funext i
      exact Subtype.ext (congrFun he i)
    · intro b hb
      obtain ⟨hmem,hval⟩ := Finset.mem_filter.mp hb
      exact ⟨fun i => ⟨b i, Fintype.mem_piFinset.mp hmem i⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hval⟩, rfl⟩
  have h := MvPolynomial.schwartz_zippel_totalDegree hP S
  change (B.card : ℚ≥0) / (S.card : ℚ≥0)^n ≤ _ at h
  have hs : (0 : ℚ≥0) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  have hmul := (div_le_div_iff₀ (pow_pos hs _) hs).mp h
  have hnatural : B.card * S.card ≤ P.totalDegree * S.card^n := by exact_mod_cast hmul
  have hb := hnatural.trans (Nat.mul_le_mul_right (S.card^n) hd)
  change A.card ≤ _
  rw [hcard]
  cases n with
  | zero =>
    simp only [pow_zero, mul_one, Nat.zero_sub] at hb ⊢
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans hb
  | succ n =>
    simp only [Nat.add_sub_cancel] 
    rw [pow_succ, ← Nat.mul_assoc] at hb
    exact Nat.le_of_mul_le_mul_right hb (by omega)

#print axioms target_theorem

end SharpBounds
