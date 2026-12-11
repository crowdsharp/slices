/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-sperner-parity-discrete-fixed-point`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-sperner-parity-discrete-fixed-point/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Find
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Discrete 1D Sperner Odd-Parity Lemma & Lipschitz Grid Approximate Fixed-Point Theorem (`summit-sperner-parity-discrete-fixed-point`):
    Decomposed into 1D Sperner odd panchromatic-edge parity (#{c_k ≠ c_{k+1}} ≡ 1 mod 2) + optimal (L + 1)/(2N) uniform-grid Brouwer fixed-point approximation.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-sperner-parity-discrete-fixed-point/`. -/
def target_conjecture : Prop :=
  (∀ (N : ℕ) (c : Fin (N + 2) → Bool),
    c 0 ≠ c (Fin.last (N + 1)) →
    ((Finset.univ.filter (fun k : Fin (N + 1) => c k.castSucc ≠ c k.succ)).card) % 2 = 1) ∧
  (∀ (N : ℕ) (L : ℝ) (f : ℝ → ℝ),
    1 ≤ N → 0 ≤ L →
    0 ≤ f 0 → f 1 ≤ 1 →
    (∀ x y : ℝ, |f x - f y| ≤ L * |x - y|) →
    ∃ k ∈ Finset.Icc 0 N,
      |f ((k : ℝ) / (N : ℝ)) - (k : ℝ) / (N : ℝ)| ≤ (1 / 2 : ℝ) * (L + 1) / (N : ℝ))

private theorem bool_edge_parity (N : ℕ) (c : Fin (N+1) → Bool) :
    ((Finset.univ.filter (fun k : Fin N => c k.castSucc ≠ c k.succ)).card) % 2 =
      if c 0 = c (Fin.last N) then 0 else 1 := by
  induction N with
  | zero =>
    have h0 : Fin.last 0 = 0 := rfl
    simp [h0]
  | succ n ih =>
    let d := fun j : Fin (n+1) => c j.castSucc
    have h := ih d
    have hc : ((Finset.univ.filter (fun k : Fin (n+1) => c k.castSucc ≠ c k.succ)).card) =
        ((Finset.univ.filter (fun k : Fin n => d k.castSucc ≠ d k.succ)).card) +
        (if c (Fin.last n).castSucc ≠ c (Fin.last (n+1)) then 1 else 0) := by
      simp only [Finset.card_filter]
      rw [Fin.sum_univ_castSucc]
      congr 1
    have h0 : d 0=c 0 := rfl
    have hl : d (Fin.last n)=c (Fin.last n).castSucc := rfl
    rw [h0,hl] at h
    rw [hc,Nat.add_mod]
    rw [h]
    cases ha : c 0 <;> cases hb : c (Fin.last n).castSucc <;>
      cases he : c (Fin.last (n+1)) <;> decide +revert

private theorem grid_fixed_point (N : ℕ) (L : ℝ) (f : ℝ → ℝ)
    (hN : 1 ≤ N) (hL : 0 ≤ L) (h0 : 0 ≤ f 0) (h1 : f 1 ≤ 1)
    (hlip : ∀ x y : ℝ, |f x - f y| ≤ L*|x-y|) :
    ∃ k ∈ Finset.Icc 0 N,
      |f ((k:ℝ)/N)-(k:ℝ)/N| ≤ (1/2:ℝ)*(L+1)/N := by
  classical
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  let g := fun k : ℕ => f ((k:ℝ)/N)-(k:ℝ)/N
  let δ := (1/2:ℝ)*(L+1)/N
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hneg : ∃ k : ℕ, g k ≤ 0 := ⟨N, by simpa [g,div_self hn.ne',sub_nonpos] using h1⟩
  let k := Nat.find hneg
  have hk : g k ≤ 0 := Nat.find_spec hneg
  have hkN : k ≤ N := Nat.find_min' hneg
    (by simpa [g,div_self hn.ne',sub_nonpos] using h1)
  by_cases hz : k=0
  · refine ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le _⟩,?_⟩
    rw [hz] at hk
    have hzero : f 0 = 0 := le_antisymm (by simpa [g] using hk) h0
    simp [hzero]
    positivity
  · let a := k-1
    have ha : a < k := by dsimp [a]; omega
    have hg : 0 < g a := lt_of_not_ge (Nat.find_min hneg ha)
    have hsep : ((k:ℝ)/N)-((a:ℝ)/N) = 1/(N:ℝ) := by
      rw [← sub_div]
      have h : (k:ℝ) = (a:ℝ)+1 := by exact_mod_cast (show k=a+1 by dsimp [a]; omega)
      rw [h,add_sub_cancel_left]
    by_cases hsmall : |g a| ≤ δ
    · exact ⟨a,Finset.mem_Icc.mpr ⟨Nat.zero_le _,ha.le.trans hkN⟩,hsmall⟩
    · refine ⟨k,Finset.mem_Icc.mpr ⟨Nat.zero_le _,hkN⟩,?_⟩
      change |g k| ≤ δ
      have ha' : δ < g a := by simpa [abs_of_pos hg] using lt_of_not_ge hsmall
      have hh := hlip ((a:ℝ)/N) ((k:ℝ)/N)
      have hd : |((a:ℝ)/N)-((k:ℝ)/N)| = 1/(N:ℝ) := by rw [abs_sub_comm,hsep, abs_of_nonneg (by positivity)]
      rw [hd] at hh
      have hhi := (abs_le.mp hh).2
      rw [abs_of_nonpos hk]
      dsimp only [g] at ha' ⊢
      have hscale : 2*δ = L*(1/(N:ℝ)) + 1/(N:ℝ) := by dsimp [δ]; ring
      linarith only [ha',hhi,hsep,hscale]

theorem target_theorem : target_conjecture := by
  constructor
  · intro N c h
    rw [bool_edge_parity, ite_eq_right h]
  · exact grid_fixed_point

#print axioms target_theorem

end SharpBounds
