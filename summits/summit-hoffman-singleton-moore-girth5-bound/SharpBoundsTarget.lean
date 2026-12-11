/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-hoffman-singleton-moore-girth5-bound`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-hoffman-singleton-moore-girth5-bound/ (exclude .lake/) -/

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Hoffman–Singleton Diameter-2 Moore Bound (n ≤ d² + 1) & Spectral Integrality Theorem (`summit-hoffman-singleton-moore-girth5-bound`):
    Every d-regular graph of diameter 2 has at most d² + 1 vertices; equality (a diameter-2 Moore graph, girth 5) forces A² + A − (d − 1)I = J and hence d ∈ {2, 3, 7, 57} by Hoffman–Singleton eigenvalue multiplicity integrality!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-hoffman-singleton-moore-girth5-bound/`. -/
def target_conjecture : Prop :=
  -- Full Hoffman-Singleton Arithmetic Restriction Theorem:
  -- (1) Every d-regular simple graph of diameter <= 2 has n <= d^2 + 1 vertices, AND
  -- (2) Whenever d >= 2 admits nonnegative integer eigenvalue multiplicities m1, m2 with
  --     m1 + m2 = d^2 and d + m1 * ((-1 + sqrt(4d - 3))/2) + m2 * ((-1 - sqrt(4d - 3))/2) = 0,
  --     necessarily d in {2, 3, 7, 57}!
  (∀ (n d : ℕ) (adj : Fin n → Fin n → Bool),
    1 ≤ n →
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ u : Fin n, (Finset.univ.filter (fun v => adj u v = true)).card = d) →
    (∀ u v : Fin n, u = v ∨ adj u v = true ∨ ∃ w : Fin n, adj u w = true ∧ adj w v = true) →
    n ≤ d ^ 2 + 1) ∧
  (∀ (d m₁ m₂ : ℕ),
    2 ≤ d → m₁ + m₂ = d ^ 2 →
    ((d : ℝ) + (m₁ : ℝ) * ((-1 + Real.sqrt (4 * (d : ℝ) - 3)) / 2) +
               (m₂ : ℝ) * ((-1 - Real.sqrt (4 * (d : ℝ) - 3)) / 2) = 0) →
    d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 57)

private theorem diameter_two_count (n d : ℕ) (adj : Fin n → Fin n → Bool)
    (hn : 1 ≤ n) (_hl : ∀ u, adj u u = false) (hs : ∀ u v, adj u v = adj v u)
    (hd : ∀ u, (Finset.univ.filter (fun v => adj u v = true)).card = d)
    (hdiam : ∀ u v, u=v ∨ adj u v=true ∨ ∃ w, adj u w = true ∧ adj w v = true) :
    n ≤ d^2+1 := by
  classical
  let u : Fin n := ⟨0, hn⟩
  let N := fun a : Fin n => Finset.univ.filter (fun b => adj a b=true)
  let W := (N u).biUnion (fun w => (N w).erase u)
  have hw : W.card ≤ d*(d-1) := by
    have hh : W.card ≤ ∑ w ∈ N u, ((N w).erase u).card := Finset.card_biUnion_le
    have ht (w : Fin n) (hw : w ∈ N u) : ((N w).erase u).card = d-1 := by
      have hm : u ∈ N w := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hs w u).trans (Finset.mem_filter.mp hw).2⟩
      rw [Finset.card_erase_of_mem hm, hd w]
    have ht' : (∑ w ∈ N u, ((N w).erase u).card) = d*(d-1) := by
      calc
        _ = ∑ _w ∈ N u, (d-1) := Finset.sum_congr rfl ht
        _ = _ := by rw [Finset.sum_const, show (N u).card = d from hd u]; simp
    exact hh.trans_eq ht'
  have hun : (Finset.univ : Finset (Fin n)) = insert u (N u ∪ W) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, true_iff]
    rcases hdiam u v with h | h | ⟨w,hw₁,hw₂⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    · by_cases h : v=u
      · exact Or.inl h
      · exact Or.inr (Or.inr (Finset.mem_biUnion.mpr
          ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw₁⟩,
            Finset.mem_erase.mpr ⟨h,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw₂⟩⟩⟩))
  have hcard : n ≤ d + d*(d-1)+1 := by
    have hcu := Finset.card_insert_le u (N u ∪ W)
    have hcw := Finset.card_union_le (N u) W
    rw [← hun, Finset.card_univ, Fintype.card_fin] at hcu
    rw [hd u] at hcw
    omega
  cases d with
  | zero => simpa using hcard
  | succ d =>
    simp only [Nat.add_sub_cancel] at hcard
    have hh : d+1+(d+1)*d+1 = (d+1)^2+1 := by ring
    exact hcard.trans_eq hh

private theorem moore_multiplicities (d m₁ m₂ : ℕ) (hd : 2 ≤ d) (hm : m₁+m₂=d^2)
    (htrace : (d : ℝ) + (m₁ : ℝ)*((-1+Real.sqrt (4*(d:ℝ)-3))/2) +
      (m₂ : ℝ)*((-1-Real.sqrt (4*(d:ℝ)-3))/2) = 0) :
    d=2 ∨ d=3 ∨ d=7 ∨ d=57 := by
  by_cases hd₂ : d=2
  · exact Or.inl hd₂
  have hd' : 2 < d := by omega
  have hcast : ((4*d-3 : ℕ) : ℝ) = 4*(d:ℝ)-3 := by push_cast [Nat.cast_sub (by omega : 3 ≤ 4*d)]; rfl
  have hmR : (m₁:ℝ)+(m₂:ℝ)=(d:ℝ)^2 := by exact_mod_cast hm
  have he : ((m₁:ℝ)-(m₂:ℝ))*Real.sqrt ((4*d-3:ℕ):ℝ) = (d:ℝ)^2-2*d := by
    rw [hcast]
    linarith only [htrace,hmR]
  have hmneq : m₁ ≠ m₂ := by
    intro h
    rw [h,sub_self,zero_mul] at he
    have hp : 0 < (d:ℝ) * ((d:ℝ)-2) :=
      mul_pos (by exact_mod_cast (show 0<d by omega)) (sub_pos.mpr (by exact_mod_cast hd'))
    nlinarith
  have hsquare : IsSquare (4*d-3) := by
    by_contra h
    have hirr := irrational_sqrt_natCast_iff.mpr h
    apply (irrational_iff_ne_rational _).mp hirr ((d:ℤ)^2-2*d) ((m₁:ℤ)-(m₂:ℤ)) (by omega)
    push_cast
    apply (eq_div_iff (by exact_mod_cast (show (m₁:ℤ)-(m₂:ℤ) ≠ 0 by omega))).2
    simpa [mul_comm] using he
  obtain ⟨s,hs⟩ := hsquare
  have hsr : (s:ℝ)*(s:ℝ) = 4*(d:ℝ)-3 := by
    rw [← hcast]
    exact_mod_cast hs.symm
  have hsqrt : Real.sqrt ((4*d-3:ℕ):ℝ) = (s:ℝ) := by
    rw [hcast, ← hsr, Real.sqrt_mul_self (by positivity)]
  rw [hsqrt] at he
  have heZ : ((m₁:ℤ)-(m₂:ℤ))*(s:ℤ) = (d:ℤ)^2-2*d := by exact_mod_cast he
  have hsZ : (s:ℤ)*(s:ℤ) = 4*(d:ℤ)-3 := by
    have hsz : ((4*d-3 : ℕ) : ℤ) = 4*(d:ℤ)-3 := by push_cast [Nat.cast_sub (by omega : 3 ≤ 4*d)]; rfl
    rw [← hsz]
    exact_mod_cast hs.symm
  have hex : (15:ℤ) = (s:ℤ)*((s:ℤ)^3-2*s-16*((m₁:ℤ)-(m₂:ℤ))) := by
    nlinarith only [heZ,hsZ, congrArg (fun z : ℤ => z*z) hsZ]
  have hsvZ : (s:ℤ) ∣ (15:ℤ) := ⟨_,hex⟩
  have hsv : s ∣ 15 := by exact_mod_cast hsvZ
  have hsle := Nat.le_of_dvd (by decide : 0 < 15) hsv
  interval_cases s <;> norm_num at hsv <;> norm_num at hsZ <;> omega

theorem target_theorem : target_conjecture := ⟨diameter_two_count, moore_multiplicities⟩

#print axioms target_theorem

end SharpBounds
