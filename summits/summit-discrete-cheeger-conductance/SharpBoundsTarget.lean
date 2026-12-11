/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-discrete-cheeger-conductance`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-discrete-cheeger-conductance/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Two-Sided Discrete Cheeger Inequality (μ₂ / 2 ≤ h(G) ≤ √(2 d μ₂)) (`summit-discrete-cheeger-conductance`):
    Decomposed into easy indicator Rayleigh quotient + eigenvector positive-part sweep-cut co-area: full spectral-gap ↔ bottleneck equivalence.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-discrete-cheeger-conductance/`. -/
def target_conjecture : Prop :=
  ∀ (n d : ℕ) (adj : Fin n → Fin n → Bool) (f : Fin n → ℝ) (μ₂ : ℝ),
    2 ≤ n → 1 ≤ d → 0 ≤ μ₂ →
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = d) →
    (∀ x : Fin n → ℝ, (∑ u : Fin n, x u = 0) →
      μ₂ * (∑ u : Fin n, (x u) ^ 2) ≤ (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, (if adj u v = true then (x u - x v) ^ 2 else 0)) →
    (∑ u : Fin n, f u = 0) → (∃ u : Fin n, f u ≠ 0) →
    (∀ u : Fin n, (d : ℝ) * f u - (∑ v : Fin n, if adj u v = true then f v else 0) = μ₂ * f u) →
    (∀ S : Finset (Fin n), 1 ≤ S.card → 2 * S.card ≤ n →
      (μ₂ / 2) * (S.card : ℝ) ≤ (((S ×ˢ (Finset.univ \ S)).filter (fun p => adj p.1 p.2 = true)).card : ℝ)) ∧
    (∃ S : Finset (Fin n), 1 ≤ S.card ∧ 2 * S.card ≤ n ∧
      ((((S ×ˢ (Finset.univ \ S)).filter (fun p => adj p.1 p.2 = true)).card : ℝ) ^ 2) ≤
        2 * (d : ℝ) * μ₂ * ((S.card : ℝ) ^ 2))

/- Rayleigh, truncation and Cauchy-Schwarz component proofs from ChubbyChaCha on CrowdSharp. -/
private def lemma_cheeger_easy_rayleigh_lower_spec : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (μ₂ : ℝ),
    2 ≤ n →
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ x : Fin n → ℝ, (∑ u : Fin n, x u = 0) →
      μ₂ * (∑ u : Fin n, (x u) ^ 2) ≤ (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, (if adj u v = true then (x u - x v) ^ 2 else 0)) →
    ∀ S : Finset (Fin n), 1 ≤ S.card → 2 * S.card ≤ n →
      (μ₂ / 2) * (S.card : ℝ) ≤ (((S ×ˢ (Finset.univ \ S)).filter (fun p => adj p.1 p.2 = true)).card : ℝ)


private theorem easyRayleigh : lemma_cheeger_easy_rayleigh_lower_spec := by
  classical
  intro n A m hn sym ray S hs small
  let s : ℝ := S.card
  let z : ℝ := n
  have hz : 0<z := by dsimp [z]; positivity
  have hs2 : 2*s ≤ z := by dsimp [s,z]; exact_mod_cast small
  let T := Finset.univ \ S
  have sumF (a b : ℝ) : (∑ u : Fin n, if u∈S then a else b)=s*a+(z-s)*b := by
    have neg : (Finset.univ.filter (fun i : Fin n => i∉S)) = Finset.univ \ S := by ext; simp
    simp [Finset.sum_ite,neg,Finset.card_sdiff_of_subset (Finset.subset_univ S),s,z,
      Nat.cast_sub (show S.card ≤ n by simpa using Finset.card_le_univ S),add_comm]
  let x (u : Fin n) : ℝ := if u∈S then z-s else -s
  have centered : ∑ u,x u=0 := by rw [show (∑ u,x u)=_ from sumF (z-s) (-s)]; ring
  have variance : ∑ u,x u^2=z*s*(z-s) := by
    simp only [x,apply_ite (fun t : ℝ => t^2)]
    rw [sumF]; ring
  let B (u v : Fin n) := if u∈S ∧ v∉S ∧ A u v=true then (1:ℝ) else 0
  let E := (S ×ˢ T).filter (fun p => A p.1 p.2=true)
  have count : ∑ u,∑ v,B u v=(E.card:ℝ) := by
    rw [← Fintype.sum_prod_type']
    change (∑ p : Fin n × Fin n, if p.1∈S ∧ p.2∉S ∧ A p.1 p.2=true then (1:ℝ) else 0)=_
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,one_mul,mul_one,nsmul_eq_mul]
    apply congrArg (fun t : Finset (Fin n × Fin n) => (t.card:ℝ))
    ext p
    simp [E,T,and_assoc]
  have contribution (u v : Fin n) :
      (if A u v=true then (x u-x v)^2 else 0) = z^2 * (B u v+B v u) := by
    by_cases hu : u∈S <;> by_cases hv : v∈S <;> cases ha : A u v <;>
      simp [ha,← sym u v,x,B,hu,hv] <;> ring
  have energy : (∑ u,∑ v,if A u v=true then (x u-x v)^2 else 0)=z^2*((E.card:ℝ)+E.card) := by
    simp_rw [contribution,← Finset.mul_sum,Finset.sum_add_distrib]
    rw [show (∑ u,∑ v,B v u)=(∑ u,∑ v,B u v) from Finset.sum_comm, count]
  have q := ray x centered
  rw [variance,energy] at q
  change m/2*s ≤ (E.card:ℝ)
  by_cases pos : 0≤m
  · have step : m*s*(z/2) ≤ m*s*(z-s) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg pos (Nat.cast_nonneg _))
    have b : z*(m/2*s) ≤ z*(E.card:ℝ) := by
      apply (mul_le_mul_iff_right₀ hz).mp
      nlinarith only [q,mul_le_mul_of_nonneg_left step hz.le]
    exact (mul_le_mul_iff_right₀ hz).mp b
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)


private def lemma_cheeger_positive_part_rayleigh_spec : Prop :=
  ∀ (n d : ℕ) (adj : Fin n → Fin n → Bool) (f : Fin n → ℝ) (μ₂ : ℝ),
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = d) →
    (∀ u : Fin n, (d : ℝ) * f u - (∑ v : Fin n, if adj u v = true then f v else 0) = μ₂ * f u) →
    let g : Fin n → ℝ := fun u => max (f u) 0
    ((1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, (if adj u v = true then (g u - g v) ^ 2 else 0)) ≤
      μ₂ * (∑ u : Fin n, (g u) ^ 2)


private theorem edgeSwap {n : ℕ} (A : Fin n → Fin n → Bool) (sym : ∀ u v,A u v=A v u)
    (F : Fin n → Fin n → ℝ) :
    (∑ u,∑ v,if A u v=true then F v u else 0) = ∑ u,∑ v,if A u v=true then F u v else 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [sym j i]))

private theorem degSum {n d : ℕ} (A : Fin n → Fin n → Bool)
    (deg : ∀ u,(Finset.univ.filter (fun v => A u v=true)).card=d) (f : Fin n → ℝ) :
    (∑ u,∑ v,if A u v=true then f u else 0) = (d:ℝ)*∑ u,f u := by
  simp only [← Finset.sum_filter,Finset.sum_const,deg,nsmul_eq_mul,Finset.mul_sum]

private theorem positivePartRayleigh : lemma_cheeger_positive_part_rayleigh_spec := by
  classical
  intro n d A f m sym deg eig
  let g (u : Fin n) := max (f u) 0
  change (1/2:ℝ)*(∑ u,∑ v,if A u v=true then (g u-g v)^2 else 0) ≤ m*∑ u,g u^2
  have edge (u v : Fin n) : (g u-g v)^2 ≤ (f u-f v)*(g u-g v) := by
    dsimp [g]
    rcases le_total (f u) 0 with hu|hu <;> rcases le_total (f v) 0 with hv|hv <;>
      simp [max_eq_left,max_eq_right, *] <;> first | nlinarith | nlinarith [mul_nonpos_of_nonpos_of_nonneg hu hv] | nlinarith [mul_nonpos_of_nonneg_of_nonpos hu hv]
  let t (u v : Fin n) := (f u-f v)*g u
  have calcE : (∑ u,∑ v,if A u v=true then (g u-g v)^2 else 0) ≤
      (∑ u,∑ v,if A u v=true then t u v else 0)+(∑ u,∑ v,if A u v=true then t v u else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro u _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v _
    cases h : A u v <;> simp [t] <;> nlinarith [edge u v]
  have one (u : Fin n) : (∑ v,if A u v=true then t u v else 0) = m*g u^2 := by
    have conv (v : Fin n) : (if A u v=true then t u v else 0) =
        ((if A u v=true then f u else 0)-(if A u v=true then f v else 0))*g u := by cases h : A u v <;> simp [t]
    simp_rw [conv]
    rw [← Finset.sum_mul,Finset.sum_sub_distrib]
    rw [← Finset.sum_filter,Finset.sum_const,deg,nsmul_eq_mul,eig]
    dsimp [g]
    rcases le_total (f u) 0 with hu|hu <;> simp [max_eq_left,max_eq_right, *] <;> ring
  rw [edgeSwap A sym t] at calcE
  simp_rw [one] at calcE
  rw [← Finset.mul_sum] at calcE
  linarith


private def CheegerCauchySweepFactorBound (C : ℝ) : Prop :=
  ∀ (n d : ℕ) (adj : Fin n → Fin n → Bool) (g : Fin n → ℝ),
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ u : Fin n, 0 ≤ g u ∧ (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = d) →
    (((1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, (if adj u v = true then |(g u) ^ 2 - (g v) ^ 2| else 0)) ^ 2) ≤
      C * (d : ℝ) * (∑ u : Fin n, (g u) ^ 2) *
        ((1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, (if adj u v = true then (g u - g v) ^ 2 else 0))


private theorem cauchySweep : CheegerCauchySweepFactorBound (2) := by
  classical
  intro n d A g sym hyp
  have deg := fun u => (hyp u).2
  let E := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => A p.1 p.2=true)
  have toE (F : Fin n → Fin n → ℝ) : (∑ u,∑ v,if A u v=true then F u v else 0) = ∑ p∈E,F p.1 p.2 := by
    simp [E,Finset.sum_filter,Fintype.sum_prod_type]
  let f (p : Fin n × Fin n) := |g p.1-g p.2|
  let h (p : Fin n × Fin n) := g p.1+g p.2
  have factor (u v : Fin n) : |g u^2-g v^2| = f (u,v)*h (u,v) := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (hyp u).1 (hyp v).1)]
    exact mul_comm _ _
  have minus (p : Fin n × Fin n) : f p^2 = (g p.1-g p.2)^2 := sq_abs _
  have plus : ∑ p∈E,h p^2 ≤ 4*(d:ℝ)*∑ u,g u^2 := by
    calc
      _ ≤ ∑ p∈E,2*(g p.1^2+g p.2^2) := Finset.sum_le_sum (fun p _ => by dsimp [h]; nlinarith [sq_nonneg (g p.1-g p.2)])
      _ = 2*((∑ p∈E,g p.1^2)+(∑ p∈E,g p.2^2)) := by rw [← Finset.mul_sum,Finset.sum_add_distrib]
      _ = _ := by
        rw [← toE (fun u _ => g u^2),← toE (fun _ v => g v^2),edgeSwap A sym (fun u _ => g u^2),degSum A deg (fun u => g u^2)]
        ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq E f h
  simp_rw [minus] at cs
  have non : 0 ≤ ∑ p∈E,(g p.1-g p.2)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have total := cs.trans (mul_le_mul_of_nonneg_left plus non)
  simp_rw [factor]
  rw [toE,toE]
  nlinarith only [total]

private noncomputable def positiveSupport {n : ℕ} (w : Fin n → ℝ) :
    Finset (Fin n) := Finset.univ.filter (fun u => 0 < w u)

private theorem mem_positiveSupport {n : ℕ} (w : Fin n → ℝ) (u : Fin n) :
    u ∈ positiveSupport w ↔ 0 < w u := by
  classical
  simp [positiveSupport]

private def cutSize {n : ℕ} (A : Fin n → Fin n → Bool) (S : Finset (Fin n)) : ℕ :=
  ((S ×ˢ (Finset.univ \ S)).filter (fun p => A p.1 p.2 = true)).card

private noncomputable def variation {n : ℕ} (A : Fin n → Fin n → Bool) (w : Fin n → ℝ) : ℝ :=
  (1/2 : ℝ) * ∑ u, ∑ v, if A u v = true then |w u - w v| else 0

private noncomputable def indicator {n : ℕ} (S : Finset (Fin n)) (u : Fin n) : ℝ :=
  if u ∈ S then 1 else 0

private theorem indicator_sum {n : ℕ} (S : Finset (Fin n)) :
    (∑ u, indicator S u) = (S.card : ℝ) := by
  classical
  have h : (Finset.univ.filter fun i : Fin n => i ∈ S) = S := by ext; simp
  unfold indicator
  rw [← Finset.sum_filter, h]
  simp

private theorem variation_indicator {n : ℕ} (A : Fin n → Fin n → Bool)
    (sym : ∀ u v, A u v = A v u) (S : Finset (Fin n)) :
    variation A (indicator S) = (cutSize A S : ℝ) := by
  classical
  let B (u v : Fin n) := if u ∈ S ∧ v ∉ S ∧ A u v = true then (1 : ℝ) else 0
  have hcount : (∑ u, ∑ v, B u v) = (cutSize A S : ℝ) := by
    rw [← Fintype.sum_prod_type']
    change (∑ p : Fin n × Fin n, if p.1 ∈ S ∧ p.2 ∉ S ∧ A p.1 p.2 = true then (1 : ℝ) else 0) = _
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    apply congrArg (fun s : Finset (Fin n × Fin n) => (s.card : ℝ))
    ext k
    simp [and_assoc]
  have hterm (u v : Fin n) :
      (if A u v = true then |indicator S u - indicator S v| else 0) = B u v + B v u := by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> cases ha : A u v <;>
      norm_num [ha, ← sym u v, indicator, B, hu, hv]
  unfold variation
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [show (∑ u, ∑ v, B v u) = (∑ u, ∑ v, B u v) from Finset.sum_comm, hcount]
  ring

private theorem peel_support {n : ℕ} (A : Fin n → Fin n → Bool)
    (sym : ∀ u v, A u v = A v u) (w : Fin n → ℝ) (hw : ∀ u, 0 ≤ w u)
    (hs : (positiveSupport w).Nonempty) :
    ∃ (a : ℝ) (r : Fin n → ℝ), 0 < a ∧ (∀ u, 0 ≤ r u) ∧
      positiveSupport r ⊂ positiveSupport w ∧
      (∑ u, w u) = (∑ u, r u) + a * ((positiveSupport w).card : ℝ) ∧
      variation A w = variation A r + a * (cutSize A (positiveSupport w) : ℝ) := by
  classical
  let S := positiveSupport w
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image S w hs
  let a := w j
  let r (u : Fin n) := w u - a * indicator S u
  have ha : 0 < a := (mem_positiveSupport w j).mp hj
  have hR (u : Fin n) (hu : u ∈ S) : r u = w u - a := by
    simp [r, indicator, hu]
  have hzero (u : Fin n) (hu : u ∉ S) : w u = 0 := by
    exact le_antisymm (le_of_not_gt (fun hp => hu ((mem_positiveSupport w u).mpr hp))) (hw u)
  have hR0 (u : Fin n) (hu : u ∉ S) : r u = 0 := by
    simp [r, indicator, hu, hzero u hu]
  have hr (u : Fin n) : 0 ≤ r u := by
    by_cases hu : u ∈ S
    · rw [hR u hu]
      exact sub_nonneg.mpr (hmin u hu)
    · rw [hR0 u hu]
  have hsub : positiveSupport r ⊂ S := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · intro u hu
      by_contra hnot
      have hp := (mem_positiveSupport r u).mp hu
      rw [hR0 u hnot] at hp
      exact (lt_irrefl 0) hp
    · intro he
      have hp := (mem_positiveSupport r j).mp (he.symm ▸ hj)
      rw [hR j hj, show w j = a from rfl, sub_self] at hp
      exact (lt_irrefl 0) hp
  refine ⟨a, r, ha, hr, hsub, ?_, ?_⟩
  · simp only [r, Finset.sum_sub_distrib, ← Finset.mul_sum, indicator_sum]
    ring
  · have hedge (u v : Fin n) :
        |w u - w v| = |r u - r v| + a * |indicator S u - indicator S v| := by
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · rw [hR u hu, hR v hv, show w u - a - (w v - a) = w u - w v by ring]
        simp [indicator, hu, hv]
      · rw [hzero v hv, hR0 v hv, sub_zero, sub_zero, abs_of_nonneg (hw u), abs_of_nonneg (hr u), hR u hu]
        norm_num [indicator, hu, hv]
      · rw [hzero u hu, hR0 u hu, zero_sub, zero_sub, abs_neg, abs_neg,
          abs_of_nonneg (hw v), abs_of_nonneg (hr v), hR v hv]
        norm_num [indicator, hu, hv]
      · simp [hzero u hu, hzero v hv, hR0 u hu, hR0 v hv, indicator, hu, hv]
    have hsplit (u v : Fin n) :
        (if A u v = true then |w u - w v| else 0) =
          (if A u v = true then |r u - r v| else 0) +
            a * (if A u v = true then |indicator S u - indicator S v| else 0) := by
      cases e : A u v <;> simp [hedge]
    change variation A w = variation A r + a * (cutSize A S : ℝ)
    rw [← variation_indicator A sym S]
    unfold variation
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

private theorem sweep_cut {n : ℕ} (A : Fin n → Fin n → Bool)
    (sym : ∀ u v, A u v = A v u) (w : Fin n → ℝ) (C : ℝ) (hw : ∀ u, 0 ≤ w u)
    (hsmall : 2 * (positiveSupport w).card ≤ n) (hpos : (positiveSupport w).Nonempty)
    (hvariation : variation A w ≤ C * (∑ u, w u)) :
    ∃ S : Finset (Fin n), 1 ≤ S.card ∧ 2 * S.card ≤ n ∧ (cutSize A S : ℝ) ≤ C * S.card := by
  classical
  by_contra! h
  have auxiliary (k : ℕ) (r : Fin n → ℝ) (hr : ∀ u, 0 ≤ r u)
      (hcard : (positiveSupport r).card = k) (hsmallr : 2*k ≤ n) :
      C * (∑ u, r u) ≤ variation A r ∧
      ((positiveSupport r).Nonempty → C * (∑ u, r u) < variation A r) := by
    induction k using Nat.strong_induction_on generalizing r with
    | ind k ih =>
      by_cases hne : (positiveSupport r).Nonempty
      · obtain ⟨a, s, ha, hs, hsub, hsum, hvar⟩ := peel_support A sym r hr hne
        have hc := Finset.card_lt_card hsub
        have hsmallS : 2 * (positiveSupport s).card ≤ n := by omega
        have hrec := (ih _ (hc.trans_le hcard.le) s hs rfl hsmallS).1
        have hcut := h (positiveSupport r) (Finset.card_pos.mpr hne) (by omega)
        have hstrict := mul_lt_mul_of_pos_left hcut ha
        have hb : C * (∑ u, r u) < variation A r := by
          rw [hsum, hvar]
          nlinarith only [hrec, hstrict]
        exact ⟨hb.le, fun _ => hb⟩
      · have hz (u : Fin n) : r u = 0 :=
          le_antisymm (le_of_not_gt (fun hu => hne ⟨u,(mem_positiveSupport r u).mpr hu⟩)) (hr u)
        exact ⟨by simp [variation, hz], fun he => (hne he).elim⟩
  exact (not_lt_of_ge hvariation) ((auxiliary _ w hw rfl hsmall).2 hpos)

private theorem small_positive_part {n d : ℕ} (A : Fin n → Fin n → Bool)
    (f : Fin n → ℝ) (m : ℝ) (hsum : ∑ u, f u = 0) (hnz : ∃ u, f u ≠ 0)
    (eig : ∀ u, (d : ℝ) * f u - (∑ v, if A u v = true then f v else 0) = m * f u) :
    ∃ F : Fin n → ℝ, (positiveSupport F).Nonempty ∧ 2 * (positiveSupport F).card ≤ n ∧
      (∀ u, (d : ℝ) * F u - (∑ v, if A u v = true then F v else 0) = m * F u) := by
  classical
  let N (u : Fin n) := -f u
  have hN : ∑ u, N u = 0 := by simp [N, Finset.sum_neg_distrib, hsum]
  have nonempty (g : Fin n → ℝ) (hg : ∑ u, g u = 0) (hgn : ∃ u, g u ≠ 0) :
      (positiveSupport g).Nonempty := by
    by_contra he
    have hl (u : Fin n) : 0 ≤ -g u :=
      neg_nonneg.mpr (le_of_not_gt (fun hp => he ⟨u,(mem_positiveSupport g u).mpr hp⟩))
    have hz : ∑ u, -g u = 0 := by simp [Finset.sum_neg_distrib, hg]
    have hall := (Fintype.sum_eq_zero_iff_of_nonneg hl).mp hz
    obtain ⟨u, hu⟩ := hgn
    exact hu (neg_eq_zero.mp (congrFun hall u))
  have hdis : Disjoint (positiveSupport f) (positiveSupport N) := by
    rw [Finset.disjoint_left]
    intro u hu hv
    have hp := (mem_positiveSupport f u).mp hu
    have hm := (mem_positiveSupport N u).mp hv
    dsimp [N] at hm
    linarith
  have hcards : (positiveSupport f).card + (positiveSupport N).card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdis]
    simpa using Finset.card_le_univ ((positiveSupport f) ∪ (positiveSupport N))
  by_cases h : 2 * (positiveSupport f).card ≤ n
  · exact ⟨f, nonempty f hsum hnz, h, eig⟩
  · have hnn : ∃ u, N u ≠ 0 := by
      obtain ⟨u, hu⟩ := hnz
      exact ⟨u, fun he => hu (neg_eq_zero.mp he)⟩
    refine ⟨N, nonempty N hN hnn, by omega, ?_⟩
    intro u
    have hk (v : Fin n) : (if A u v = true then N v else 0) =
        -(if A u v = true then f v else 0) := by cases e : A u v <;> simp [N]
    simp_rw [hk, Finset.sum_neg_distrib]
    dsimp [N]
    linarith [eig u]

theorem target_theorem : target_conjecture := by
  intro n d A f m hn hd hm hdia sym deg ray hf hnz eig
  classical
  refine ⟨easyRayleigh n A m hn sym ray, ?_⟩
  obtain ⟨F, hFpos, hFsmall, hFeig⟩ := small_positive_part A f m hf hnz eig
  let g (u : Fin n) := max (F u) 0
  let w (u : Fin n) := (g u)^2
  have hg (u : Fin n) : 0 ≤ g u := le_max_right _ _
  have hpos : positiveSupport w = positiveSupport F := by
    ext u
    simp only [mem_positiveSupport, w, g]
    rcases le_total (F u) 0 with h | h
    · simp [max_eq_right h, not_lt_of_ge h]
    · rw [max_eq_left h]
      constructor
      · intro hh
        by_contra h'
        have : F u = 0 := le_antisymm (le_of_not_gt h') h
        simp [this] at hh
      · intro hh
        positivity
  have hsmall : 2 * (positiveSupport w).card ≤ n := by simpa only [hpos] using hFsmall
  have hnonempty : (positiveSupport w).Nonempty := by simpa only [hpos] using hFpos
  have hw (u : Fin n) : 0 ≤ w u := sq_nonneg _
  have he := positivePartRayleigh n d A F m sym deg hFeig
  have hc := cauchySweep n d A g sym (fun u => ⟨hg u, deg u⟩)
  change (variation A w)^2 ≤ 2 * (d : ℝ) * (∑ u, w u) *
    ((1/2 : ℝ) * ∑ u, ∑ v, if A u v = true then (g u - g v)^2 else 0) at hc
  change (1/2 : ℝ) * (∑ u, ∑ v, if A u v = true then (g u - g v)^2 else 0) ≤ m * ∑ u, w u at he
  have hmass : 0 ≤ ∑ u, w u := Finset.sum_nonneg (fun u _ => hw u)
  let C := Real.sqrt (2 * (d : ℝ) * m)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hC2 : C^2 = 2 * (d : ℝ) * m := Real.sq_sqrt (by positivity)
  have hvar : variation A w ≤ C * (∑ u, w u) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (mul_nonneg hC hmass)
    rw [mul_pow, hC2]
    exact hc.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring))
  obtain ⟨S, hS, hSc, hbound⟩ := sweep_cut A sym w C hw hsmall hnonempty hvar
  refine ⟨S, hS, hSc, ?_⟩
  change (cutSize A S : ℝ)^2 ≤ _
  calc
    _ ≤ (C * (S.card : ℝ))^2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hbound 2
    _ = _ := by rw [mul_pow, hC2]

#print axioms target_theorem

end SharpBounds
