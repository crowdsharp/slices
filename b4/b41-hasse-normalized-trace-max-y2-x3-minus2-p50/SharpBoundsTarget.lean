module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/b41-hasse-normalized-trace-max-y2-x3-minus2-p50/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Peak Normalized Hasse Ratio max_{5≤p≤50 Prime} a_p(E)² / (4p) ≤ C on E : y² = x³ − 2 (`max_{5 <= p <= 50 prime} (p - |E_aff(F_p)|)^2 / (4*p) <= C  (1 -> sharp 121/148 = 0.81756757...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p ∈ (Finset.Icc 5 50).filter Nat.Prime, (((p : ℝ) - ((((Finset.Icc 0 (p - 1) ×ˢ Finset.Icc 0 (p - 1)).filter (fun pt => (pt.2 ^ 2 + 2) % p = (pt.1 ^ 3) % p)).card : ℕ) : ℝ)) ^ 2) / (4 * (p : ℝ)) ≤ C

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (121 / 148) := by
  unfold target_pred
  have hpz (p : ℕ) (f : ℕ → ℕ → Prop) [DecidableRel f] :
      ((Finset.range p ×ˢ Finset.range p).filter (fun xy => f xy.1 xy.2)).card =
        ((List.range p).map (fun x => ((List.range p).map (fun y => if f x y then 1 else 0)).sum)).sum := by
    rw [Finset.card_filter, Finset.sum_product]
    rfl
  have h5 : ((Finset.Icc 0 (5-1) ×ˢ Finset.Icc 0 (5-1)).filter
      (fun xy => (fun x y : ℕ => (y^2+2) % 5 = x^3 % 5) xy.1 xy.2)).card = 5 := by
    rw [show Finset.Icc (0:ℕ) (5-1) = Finset.range 5 by decide]
    exact (hpz 5 (fun x y : ℕ => (y^2+2) % 5 = x^3 % 5)).trans (by rfl)
  have h7 : ((Finset.Icc 0 (7-1) ×ˢ Finset.Icc 0 (7-1)).filter
      (fun xy => (fun x y : ℕ => (y^2+2) % 7 = x^3 % 7) xy.1 xy.2)).card = 6 := by
    rw [show Finset.Icc (0:ℕ) (7-1) = Finset.range 7 by decide]
    exact (hpz 7 (fun x y : ℕ => (y^2+2) % 7 = x^3 % 7)).trans (by rfl)
  have h11 : ((Finset.Icc 0 (11-1) ×ˢ Finset.Icc 0 (11-1)).filter
      (fun xy => (fun x y : ℕ => (y^2+2) % 11 = x^3 % 11) xy.1 xy.2)).card = 11 := by
    rw [show Finset.Icc (0:ℕ) (11-1) = Finset.range 11 by decide]
    exact (hpz 11 (fun x y : ℕ => (y^2+2) % 11 = x^3 % 11)).trans (by rfl)
  have h13 : ((Finset.Icc 0 (13-1) ×ˢ Finset.Icc 0 (13-1)).filter
      (fun xy => (fun x y : ℕ => (y^2+2) % 13 = x^3 % 13) xy.1 xy.2)).card = 18 := by
    rw [show Finset.Icc (0:ℕ) (13-1) = Finset.range 13 by decide]
    exact (hpz 13 (fun x y : ℕ => (y^2+2) % 13 = x^3 % 13)).trans (by rfl)
  have h17 : ((Finset.Icc 0 (17-1) ×ˢ Finset.Icc 0 (17-1)).filter
      (fun xy => (fun x y : ℕ => (y^2+2) % 17 = x^3 % 17) xy.1 xy.2)).card = 17 := by
    rw [show Finset.Icc (0:ℕ) (17-1) = Finset.range 17 by decide]
    exact (hpz 17 (fun x y : ℕ => (y^2+2) % 17 = x^3 % 17)).trans (by rfl)
  have h19 : ((Finset.Icc 0 (19-1) ×ˢ Finset.Icc 0 (19-1)).filter
      (fun xy => (fun x y : ℕ => (y^2+2) % 19 = x^3 % 19) xy.1 xy.2)).card = 26 := by
    rw [show Finset.Icc (0:ℕ) (19-1) = Finset.range 19 by decide]
    exact (hpz 19 (fun x y : ℕ => (y^2+2) % 19 = x^3 % 19)).trans (by rfl)
  have h23 : ((Finset.Icc 0 (23-1) ×ˢ Finset.Icc 0 (23-1)).filter
      (fun xy => (fun x y : ℕ => (y^2+2) % 23 = x^3 % 23) xy.1 xy.2)).card = 23 := by
    rw [show Finset.Icc (0:ℕ) (23-1) = Finset.range 23 by decide]
    exact (hpz 23 (fun x y : ℕ => (y^2+2) % 23 = x^3 % 23)).trans (by rfl)
  have h29 : ((Finset.Icc 0 (29-1) ×ˢ Finset.Icc 0 (29-1)).filter
      (fun xy => (fun x y : ℕ => (y^2+2) % 29 = x^3 % 29) xy.1 xy.2)).card = 29 := by
    rw [show Finset.Icc (0:ℕ) (29-1) = Finset.range 29 by decide]
    exact (hpz 29 (fun x y : ℕ => (y^2+2) % 29 = x^3 % 29)).trans (by rfl)
  have h31 : ((Finset.Icc 0 (31-1) ×ˢ Finset.Icc 0 (31-1)).filter
      (fun xy => (fun x y : ℕ => (y^2+2) % 31 = x^3 % 31) xy.1 xy.2)).card = 27 := by
    rw [show Finset.Icc (0:ℕ) (31-1) = Finset.range 31 by decide]
    exact (hpz 31 (fun x y : ℕ => (y^2+2) % 31 = x^3 % 31)).trans (by rfl)
  have h37 : ((Finset.Icc 0 (37-1) ×ˢ Finset.Icc 0 (37-1)).filter
      (fun xy => (fun x y : ℕ => (y^2+2) % 37 = x^3 % 37) xy.1 xy.2)).card = 48 := by
    rw [show Finset.Icc (0:ℕ) (37-1) = Finset.range 37 by decide]
    exact (hpz 37 (fun x y : ℕ => (y^2+2) % 37 = x^3 % 37)).trans (by rfl)
  have h41 : ((Finset.Icc 0 (41-1) ×ˢ Finset.Icc 0 (41-1)).filter
      (fun xy => (fun x y : ℕ => (y^2+2) % 41 = x^3 % 41) xy.1 xy.2)).card = 41 := by
    rw [show Finset.Icc (0:ℕ) (41-1) = Finset.range 41 by decide]
    exact (hpz 41 (fun x y : ℕ => (y^2+2) % 41 = x^3 % 41)).trans (by rfl)
  have h43 : ((Finset.Icc 0 (43-1) ×ˢ Finset.Icc 0 (43-1)).filter
      (fun xy => (fun x y : ℕ => (y^2+2) % 43 = x^3 % 43) xy.1 xy.2)).card = 35 := by
    rw [show Finset.Icc (0:ℕ) (43-1) = Finset.range 43 by decide]
    exact (hpz 43 (fun x y : ℕ => (y^2+2) % 43 = x^3 % 43)).trans (by rfl)
  have h47 : ((Finset.Icc 0 (47-1) ×ˢ Finset.Icc 0 (47-1)).filter
      (fun xy => (fun x y : ℕ => (y^2+2) % 47 = x^3 % 47) xy.1 xy.2)).card = 47 := by
    rw [show Finset.Icc (0:ℕ) (47-1) = Finset.range 47 by decide]
    exact (hpz 47 (fun x y : ℕ => (y^2+2) % 47 = x^3 % 47)).trans (by rfl)
  intro p hp
  obtain ⟨hr,hp⟩ := Finset.mem_filter.mp hp
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hr
  interval_cases p <;> norm_num at hp <;> norm_num [h5, h7, h11, h13, h17, h19, h23, h29, h31, h37, h41, h43, h47]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
