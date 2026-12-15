import AlonBoppanaSpectralDag.Specs
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF

namespace AlonBoppanaSpectralDag.NilliRadialProfile
open SimpleGraph

noncomputable section

/-- The quadratic factor vanishes at the first layer outside the ball. -/
def polynomial (D : ℝ) (R k : ℕ) : ℝ :=
  (D + (D - 2) * (k : ℝ)) * ((R : ℝ) + 1 - (k : ℝ))

def radial (D s : ℝ) (R k : ℕ) : ℝ := polynomial D R k / s ^ k

def rate (s : ℝ) (R : ℕ) : ℝ := 2 * s * (1 - 1 / ((R : ℝ) + 1))

theorem radial_nonneg {D s : ℝ} (hD : 3 ≤ D) (hs : 0 < s) {R k : ℕ}
    (hk : k ≤ R + 1) : 0 ≤ radial D s R k := by
  have hk' : (k : ℝ) ≤ (R : ℝ) + 1 := by exact_mod_cast hk
  have hd : 0 ≤ D + (D - 2) * (k : ℝ) :=
    add_nonneg (by linarith) (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  exact div_nonneg (mul_nonneg hd (sub_nonneg.mpr hk')) (pow_pos hs _).le

theorem radial_pos {D s : ℝ} (hD : 3 ≤ D) (hs : 0 < s) {R k : ℕ}
    (hk : k ≤ R) : 0 < radial D s R k := by
  have hk' : (k : ℝ) ≤ (R : ℝ) := by exact_mod_cast hk
  have hd : 0 < D + (D - 2) * (k : ℝ) :=
    add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  exact div_pos (mul_pos hd (by linarith)) (pow_pos hs _)

theorem radial_boundary (D s : ℝ) (R : ℕ) : radial D s R (R + 1) = 0 := by
  simp [radial, polynomial, Nat.cast_add]

private theorem radial_step {D s : ℝ} (hD : 3 ≤ D) (hs : 1 ≤ s) (hDsq : s ^ 2 = D - 1)
    {R k : ℕ} (hk : k ≤ R) : radial D s R (k + 1) ≤ radial D s R k := by
  have hs' : 0 < s := by linarith
  have hbase : 2 * (D - 1) ≤ s * D := by
    nlinarith only [hDsq, mul_nonneg hs'.le (sq_nonneg (s - 1))]
  have hk' : (k : ℝ) ≤ (R : ℝ) := by exact_mod_cast hk
  have hD2 : 0 ≤ D - 2 := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hfac : D + (D - 2) * ((k : ℝ) + 1) ≤ s * (D + (D - 2) * (k : ℝ)) := by
    nlinarith only [hbase, mul_nonneg (sub_nonneg.mpr hs)
      (mul_nonneg hD2 (Nat.cast_nonneg k))]
  have hp : polynomial D R (k + 1) ≤ s * polynomial D R k := by
    simp only [polynomial, Nat.cast_add, Nat.cast_one]
    have hTail : (R : ℝ) + 1 - ((k : ℝ) + 1) ≤ (R : ℝ) + 1 - (k : ℝ) := by linarith
    have h := mul_le_mul hfac hTail (by linarith : 0 ≤ (R : ℝ) + 1 - ((k : ℝ) + 1))
      (mul_nonneg hs'.le (add_nonneg hD0 (mul_nonneg hD2 (Nat.cast_nonneg k))))
    simpa [mul_assoc] using h
  unfold radial
  rw [pow_succ, ← div_div]
  apply (div_le_iff₀ hs').2
  rw [div_mul_eq_mul_div, mul_comm (polynomial D R k) s]
  exact div_le_div_of_nonneg_right hp (pow_nonneg hs'.le _)

theorem radial_antitone {D s : ℝ} (hD : 3 ≤ D) (hs : 1 ≤ s) (hDsq : s ^ 2 = D - 1)
    {R i j : ℕ} (hij : i ≤ j) (hR : j ≤ R + 1) :
    radial D s R j ≤ radial D s R i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hle ih =>
    exact (radial_step hD hs hDsq (by omega)).trans (ih (by omega))

theorem radial_root {D s : ℝ} (hs : 0 < s) (R : ℕ) :
    rate s R * radial D s R 0 = D * radial D s R 1
      + ((2 * s ^ 2 - (2 * D - 2)) * (R : ℝ) * D) / s := by
  have hR : (R : ℝ) + 1 ≠ 0 := by positivity
  simp only [rate, radial, polynomial, Nat.cast_zero, Nat.cast_one, pow_zero, pow_one]
  field_simp [hs.ne', hR]
  ring

theorem radial_interior {D s : ℝ} (hD : 3 ≤ D) (hs : 0 < s) (hDsq : s ^ 2 = D - 1)
    {R k : ℕ} (hk : k + 1 ≤ R) :
    rate s R * radial D s R (k + 1) ≤
      radial D s R k + (D - 1) * radial D s R (k + 2) := by
  let C : ℝ := (R : ℝ) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hk' : (k : ℝ) + 1 ≤ (R : ℝ) := by exact_mod_cast hk
  have hbound : (D - 2) * C ≤ polynomial D R (k + 1) := by
    simp only [C, polynomial, Nat.cast_add, Nat.cast_one]
    nlinarith only [mul_nonneg (show 0 ≤ D - 2 by linarith)
      (mul_nonneg (by positivity : 0 ≤ (k : ℝ) + 1) (by linarith : 0 ≤ (R : ℝ) - (k : ℝ) - 1)),
      show 0 ≤ 2 * ((R : ℝ) - (k : ℝ)) by linarith]
  have hsecond : polynomial D R k + polynomial D R (k + 2) =
      2 * polynomial D R (k + 1) - 2 * (D - 2) := by
    simp only [polynomial, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  have hweight : (1 - 1 / C) * (2 * polynomial D R (k + 1)) ≤
      polynomial D R k + polynomial D R (k + 2) := by
    rw [hsecond]
    have hdiv := (le_div_iff₀ hC).2 hbound
    rw [one_div, sub_mul, one_mul, ← div_eq_inv_mul, mul_div_assoc]
    linarith only [hdiv]
  apply (mul_le_mul_iff_of_pos_right (pow_pos hs (k + 2))).mp
  have hpow : s ^ (k + 2) = s ^ (k + 1) * s := by rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
  have hL : rate s R * radial D s R (k + 1) * s ^ (k + 2) =
      (D - 1) * ((1 - 1 / C) * (2 * polynomial D R (k + 1))) := by
    rw [hpow, mul_assoc _ _ (_ * _), ← mul_assoc _ (s ^ (k + 1)) s, radial, div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')]
    dsimp [rate, C]
    linear_combination (2 * (1 - 1 / ((R : ℝ) + 1)) * polynomial D R (k + 1)) * hDsq
  have hR' : (radial D s R k + (D - 1) * radial D s R (k + 2)) * s ^ (k + 2) =
      (D - 1) * (polynomial D R k + polynomial D R (k + 2)) := by
    have hscale (j : ℕ) : radial D s R j * s ^ j = polynomial D R j :=
      div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')
    have hfirst : radial D s R k * s ^ (k + 2) = polynomial D R k * (D - 1) := by
      rw [pow_add, ← mul_assoc, hscale, hDsq]
    rw [add_mul, mul_assoc (D - 1), hscale, hfirst]
    ring
  rw [hL, hR']
  exact mul_le_mul_of_nonneg_left hweight (by linarith)

end

end AlonBoppanaSpectralDag.NilliRadialProfile


namespace AlonBoppanaSpectralDag.NilliDistanceBall
open SimpleGraph

noncomputable section

variable {n : ℕ}

theorem predecessor (G : SimpleGraph (Fin n)) {r u : Fin n} (h : G.Reachable r u) (hne : u ≠ r) :
    ∃ v, G.Adj u v ∧ G.Reachable r v ∧ G.dist r v + 1 = G.dist r u := by
  obtain ⟨w, hw⟩ := h.symm.exists_walk_length_eq_dist
  obtain ⟨v, hv, p, rfl⟩ := w.exists_eq_cons_of_ne hne
  have hvr := p.reachable
  have hle := G.dist_le p
  have htri := hv.reachable.dist_triangle_left r
  rw [dist_eq_one_iff_adj.mpr hv] at htri
  simp only [Walk.length_cons] at hw
  rw [(G.dist_comm : G.dist v r = G.dist r v)] at hle htri
  rw [(G.dist_comm : G.dist u r = G.dist r u)] at hw htri
  exact ⟨v, hv, hvr.symm, by omega⟩

def ballFin (G : SimpleGraph (Fin n)) (r : Fin n) (R : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun u => G.Reachable r u ∧ G.dist r u ≤ R)

theorem mem_ball (G : SimpleGraph (Fin n)) (r u : Fin n) (R : ℕ) :
    u ∈ ballFin G r R ↔ G.Reachable r u ∧ G.dist r u ≤ R := by
  classical
  simp [ballFin]

theorem root_mem_ball (G : SimpleGraph (Fin n)) (r : Fin n) (R : ℕ) :
    r ∈ ballFin G r R := by simp [mem_ball]

theorem card_ball_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {d : ℕ}
    (hdeg : ∀ u, G.degree u = d) (r : Fin n) (R : ℕ) :
    (ballFin G r R).card ≤ (d + 1) ^ R := by
  classical
  induction R with
  | zero =>
    have he : ballFin G r 0 = {r} := by
      ext u
      simp only [mem_ball, nonpos_iff_eq_zero, Finset.mem_singleton]
      constructor
      · rintro ⟨hu, hz⟩
        exact (hu.dist_eq_zero_iff.mp hz).symm
      · rintro rfl
        simp
    simp [he]
  | succ R ih =>
    let S := ballFin G r R
    have hsub : ballFin G r (R + 1) ⊆ S.biUnion (fun v => insert v (G.neighborFinset v)) := by
      intro u hu
      by_cases hur : u = r
      · subst u
        exact Finset.mem_biUnion.mpr ⟨r, root_mem_ball G r R, Finset.mem_insert_self _ _⟩
      · obtain ⟨hr, hd⟩ := (mem_ball G r u (R + 1)).mp hu
        obtain ⟨v, hv, hvr, hdist⟩ := predecessor G hr hur
        exact Finset.mem_biUnion.mpr ⟨v, (mem_ball G r v R).mpr ⟨hvr, by omega⟩,
          Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hv.symm)⟩
    calc
      _ ≤ (S.biUnion fun v => insert v (G.neighborFinset v)).card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ S, (insert v (G.neighborFinset v)).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ S, (d + 1) := by
        apply Finset.sum_le_sum
        intro v _
        simpa [G.card_neighborFinset_eq_degree, hdeg] using (Finset.card_insert_le v (G.neighborFinset v))
      _ = S.card * (d + 1) := by simp
      _ ≤ (d + 1) ^ R * (d + 1) := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

theorem separated_ball (G : SimpleGraph (Fin n)) {r z u v : Fin n} {R : ℕ}
    (hz : z ∉ ballFin G r (2 * R + 1)) (hu : u ∈ ballFin G r R) (hv : v ∈ ballFin G z R) :
    u ≠ v ∧ ¬ G.Adj u v := by
  have ⟨hru, hdu⟩ := (mem_ball G r u R).mp hu
  have ⟨hzv, hdv⟩ := (mem_ball G z v R).mp hv
  have forbid (hUV : G.Reachable u v) (hdUV : G.dist u v ≤ 1) : False := by
    have hRZ := hru.trans (hUV.trans hzv.symm)
    have he1 := hru.dist_triangle_left z
    have he2 := hUV.dist_triangle_left z
    rw [(G.dist_comm : G.dist v z = G.dist z v)] at he2
    exact hz ((mem_ball G r z _).mpr ⟨hRZ, by omega⟩)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · subst v
    exact forbid (by simp) (by simp)
  · exact forbid h.reachable (dist_eq_one_iff_adj.mpr h).le

end

end AlonBoppanaSpectralDag.NilliDistanceBall

/- Adapted from CrowdSharp verified module record #4024, albenweeks. -/

open scoped Classical

namespace AlonBoppanaSpectralDag.DisjointBipolarMeanZeroRayleighAdapter


theorem disjoint_bipolar_rayleigh_ok : AlonBoppanaSpectralDag.Specs.DisjointBipolarMeanZeroRayleighAdapterSpec := by
  intro n adj y z lam hsym hy hz hdisj hcross hyR hzR
  let a := ∑ u : Fin n, z u
  let b := ∑ u : Fin n, y u
  let x (u : Fin n) := a * y u - b * z u
  have hb : 0 < b := hy
  have ha : 0 < a := hz
  refine ⟨x, ?_, ?_, ?_⟩
  · simp_rw [x, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change a * b - b * a = 0
    ring
  · have hn : ∃ u, y u ≠ 0 := by
      by_contra! h
      simp [h] at hy
    obtain ⟨u, hu⟩ := hn
    have hzu := (hdisj u).resolve_left hu
    exact ⟨u, by simpa only [x, hzu, mul_zero, sub_zero] using mul_ne_zero ha.ne' hu⟩
  · have hsq (u : Fin n) : (x u)^2 = a^2 * (y u)^2 + b^2 * (z u)^2 := by
      rcases hdisj u with h | h <;> simp [x, h, mul_pow]
    have henergy (u v : Fin n) :
        (if adj u v = true then x u * x v else 0) =
          a^2 * (if adj u v = true then y u * y v else 0) +
          b^2 * (if adj u v = true then z u * z v else 0) := by
      by_cases h : adj u v = true
      · have hrev : adj v u = true := (hsym v u).trans h
        have h₁ : y u * z v = 0 := hcross u v h
        have h₂ : z u * y v = 0 := by rw [mul_comm, hcross v u hrev]
        simp only [h, ite_true, x]
        calc
          _ = a^2 * (y u * y v) + b^2 * (z u * z v) -
              a * b * (y u * z v) - a * b * (z u * y v) := by ring
          _ = _ := by rw [h₁, h₂, mul_zero, sub_zero, sub_zero]
      · simp [h]
    simp_rw [hsq, henergy, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [mul_add]
    convert add_le_add (mul_le_mul_of_nonneg_left hyR (sq_nonneg a))
      (mul_le_mul_of_nonneg_left hzR (sq_nonneg b)) using 1 <;> ring

end AlonBoppanaSpectralDag.DisjointBipolarMeanZeroRayleighAdapter
namespace AlonBoppanaSpectralDag.DegreeThreePlusNilliRadialWitness

open SimpleGraph
open AlonBoppanaSpectralDag.NilliDistanceBall
open AlonBoppanaSpectralDag.NilliRadialProfile

noncomputable section

private def level {n : ℕ} (G : SimpleGraph (Fin n)) (R : ℕ) (r u : Fin n) : ℕ := by
  classical
  exact if G.Reachable r u then min (G.dist r u) (R + 1) else R + 1

private theorem insideLevel {n R : ℕ} {G : SimpleGraph (Fin n)} {r u : Fin n}
    (h : level G R r u ≤ R) : G.Reachable r u ∧ level G R r u = G.dist r u := by
  classical
  by_cases hr : G.Reachable r u
  · exact ⟨hr, by simp only [level, if_pos hr] at h ⊢; omega⟩
  · simp [level, hr] at h

private theorem level_bound {n R : ℕ} (G : SimpleGraph (Fin n)) (r u : Fin n) :
    level G R r u ≤ R + 1 := by
  classical
  unfold level
  split <;> omega

private theorem root_level {n R : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) :
    level G R r r = 0 := by
  classical
  simp [level]

private theorem neighborLevel {n R : ℕ} {G : SimpleGraph (Fin n)} {r u v : Fin n}
    (hu : level G R r u ≤ R) (hv : G.Adj u v) : level G R r v ≤ level G R r u + 1 := by
  classical
  obtain ⟨hru, he⟩ := insideLevel hu
  have hrv := hru.trans hv.reachable
  have hd := hv.diff_dist_adj (u := r)
  rw [he]
  change (if G.Reachable r v then min (G.dist r v) (R + 1) else R + 1) ≤ _
  rw [if_pos hrv]
  omega

/-- One predecessor and the remaining neighbor distances give a pointwise lower bound. -/
private theorem radialNeighborSum {n d R : ℕ} {s : ℝ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : 3 ≤ d) (hs : 1 ≤ s) (hDsq : s ^ 2 = (d : ℝ) - 1)
    (hDegree : ∀ u, G.degree u = d) (r u : Fin n) :
    let y := fun v => radial (d : ℝ) s R (level G R r v)
    rate s R * y u ≤ ∑ v ∈ G.neighborFinset u, y v := by
  classical
  intro y
  have hdc : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : 0 < s := by linarith
  have hy (v) : 0 ≤ y v := radial_nonneg hdc hs' (level_bound G r v)
  let N := G.neighborFinset u
  have hcard : N.card = d := (G.card_neighborFinset_eq_degree u).trans (hDegree u)
  by_cases hu : level G R r u ≤ R
  · have bound (v : Fin n) (hv : v ∈ N) : radial (d : ℝ) s R (level G R r u + 1) ≤ y v :=
      radial_antitone hdc hs hDsq (neighborLevel hu ((G.mem_neighborFinset _ _).mp hv)) (by omega)
    by_cases hzero : level G R r u = 0
    · have hh := Finset.sum_le_sum (fun v hv => bound v hv)
      simp only [hzero, zero_add, Finset.sum_const, hcard, nsmul_eq_mul] at hh
      have hr := radial_root (D := (d : ℝ)) hs' R
      rw [show 2 * s ^ 2 - (2 * (d : ℝ) - 2) = 0 by linarith only [hDsq],
        zero_mul, zero_mul, zero_div, add_zero] at hr
      simpa only [y, hzero, hr] using hh
    · obtain ⟨hReach, hdist⟩ := insideLevel hu
      have hne : u ≠ r := by
        intro he
        subst u
        exact hzero (root_level G r)
      obtain ⟨p, hadj, hrp, hpred⟩ := predecessor G hReach hne
      let k := G.dist r p
      have hk : k + 1 = level G R r u := hpred.trans hdist.symm
      have hkR : k + 1 ≤ R := by omega
      have hpLevel : level G R r p = k := by
        simp only [level, if_pos hrp, k]
        omega
      have hp : p ∈ N := (G.mem_neighborFinset _ _).mpr hadj
      have hcErase : (N.erase p).card = d - 1 := by rw [Finset.card_erase_of_mem hp, hcard]
      have hRest := Finset.sum_le_sum (s := N.erase p) (fun v hv => bound v (Finset.mem_of_mem_erase hv))
      rw [Finset.sum_const, hcErase, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, ← hk] at hRest
      have hSum := Finset.sum_erase_add N y hp
      have hInt := radial_interior hdc hs' hDsq hkR
      have hpVal : y p = radial (d : ℝ) s R k := by simp only [y, hpLevel]
      have huVal : y u = radial (d : ℝ) s R (k + 1) := by simp only [y, hk]
      rw [hpVal] at hSum
      rw [huVal]
      linarith only [hSum, hInt, hRest]
  · have he : level G R r u = R + 1 := by have hb := level_bound (R := R) G r u; omega
    have hy0 : y u = 0 := by simp only [y, he, radial_boundary]
    rw [hy0, mul_zero]
    exact Finset.sum_nonneg fun v _ => hy v

private theorem radialRayleigh {n d R : ℕ} {s : ℝ}
    (A : Fin n → Fin n → Bool) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hA : ∀ u v, G.Adj u v ↔ A u v = true)
    (hd : 3 ≤ d) (hs : 1 ≤ s) (hDsq : s ^ 2 = (d : ℝ) - 1)
    (hDegree : ∀ u, G.degree u = d) (r : Fin n) :
    let y := fun v => radial (d : ℝ) s R (level G R r v)
    (0 < ∑ u, y u) ∧
    (∀ u, u ∉ ballFin G r R → y u = 0) ∧
    (rate s R * (∑ u, (y u) ^ 2) ≤ ∑ u, ∑ v, if A u v = true then y u * y v else 0) := by
  classical
  intro y
  have hdc : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : 0 < s := by linarith
  have hy (v) : 0 ≤ y v := radial_nonneg hdc hs' (level_bound G r v)
  have hry : 0 < y r := by
    change 0 < radial (d : ℝ) s R (level G R r r)
    rw [root_level]
    exact radial_pos hdc hs' (Nat.zero_le _)
  refine ⟨Finset.sum_pos' (fun v _ => hy v) ⟨r, Finset.mem_univ _, hry⟩, ?_, ?_⟩
  · intro u hu
    have hlev : level G R r u = R + 1 := by
      have hmax := level_bound (R := R) G r u
      by_contra he
      have hle : level G R r u ≤ R := by omega
      obtain ⟨hreach, heq⟩ := insideLevel hle
      exact hu ((mem_ball G r u R).2 ⟨hreach, heq ▸ hle⟩)
    simp only [y, hlev, radial_boundary]
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u _
    have hsum := radialNeighborSum (R := R) G hd hs hDsq hDegree r u
    have hpoint := mul_le_mul_of_nonneg_left hsum (hy u)
    rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter] at hpoint
    simp only [hA] at hpoint
    have hRight : (∑ v, if A u v = true then y u * y v else 0) =
        y u * (∑ v, if A u v = true then y v else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : A u v = true <;> simp [h]
    rw [hRight]
    convert hpoint using 1 <;> ring

theorem deg_three_plus_nilli_ok : Specs.DegreeThreePlusNilliRadialWitnessSpec := by
  classical
  intro d ε hd hε
  let s := Real.sqrt ((d : ℝ) - 1)
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : s ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hs : 1 ≤ s := by
    have h0 : 0 ≤ s := Real.sqrt_nonneg _
    by_contra! hh
    nlinarith only [hsq, hd', mul_nonneg h0 (sub_nonneg.mpr hh.le)]
  obtain ⟨R, hR⟩ := exists_nat_gt ((2 * s) / ε)
  have hε' : 2 * s / ((R : ℝ) + 1) ≤ ε := by
    apply (div_le_iff₀ (by positivity : 0 < (R : ℝ) + 1)).2
    rw [mul_add, mul_one]
    linarith only [(div_lt_iff₀ hε).1 hR, hε]
  have hrate : 2 * s - ε ≤ rate s R := by
    unfold rate
    rw [mul_sub, mul_one, mul_one_div]
    linarith only [hε']
  let bound := (d + 1) ^ (2 * R + 1)
  refine ⟨bound + 1, ?_⟩
  intro n A hn hloop hsym hdeg
  let G : SimpleGraph (Fin n) := {
    Adj := fun u v => A u v = true
    symm := ⟨fun u v h => (hsym v u).trans h⟩
    loopless := ⟨fun u h => by rw [hloop u] at h; contradiction⟩ }
  letI : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (A u v = true))
  have hA (u v) : G.Adj u v ↔ A u v = true := Iff.rfl
  have hDegree (u) : G.degree u = d := by
    rw [← G.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    exact hdeg u
  let r : Fin n := ⟨0, by omega⟩
  have hb : (ballFin G r (2 * R + 1)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (card_ball_le G hDegree r _).trans_lt (by omega : bound < n)
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hb
  let w (a u : Fin n) := radial (d : ℝ) s R (level G R a u)
  obtain ⟨hposY, hballY, hRayY⟩ := radialRayleigh (R := R) A G hA hd hs hsq hDegree r
  obtain ⟨hposZ, hballZ, hRayZ⟩ := radialRayleigh (R := R) A G hA hd hs hsq hDegree z
  refine DisjointBipolarMeanZeroRayleighAdapter.disjoint_bipolar_rayleigh_ok n A (w r) (w z)
    (2 * s - ε) hsym hposY hposZ ?_ ?_ ?_ ?_
  · intro u
    by_cases h : u ∈ ballFin G r R
    · right
      exact hballZ u fun h' => (separated_ball G hz h h').1 rfl
    · exact Or.inl (hballY u h)
  · intro u v huv
    by_cases hu : u ∈ ballFin G r R
    · have hv : v ∉ ballFin G z R := fun h => (separated_ball G hz hu h).2 ((hA u v).mpr huv)
      change w r u * w z v = 0
      rw [show w z v = 0 from hballZ v hv, mul_zero]
    · change w r u * w z v = 0
      rw [show w r u = 0 from hballY u hu, zero_mul]
  · exact (mul_le_mul_of_nonneg_right hrate (Finset.sum_nonneg (fun u _ => sq_nonneg (w r u)))).trans hRayY
  · exact (mul_le_mul_of_nonneg_right hrate (Finset.sum_nonneg (fun u _ => sq_nonneg (w z u)))).trans hRayZ

end

end AlonBoppanaSpectralDag.DegreeThreePlusNilliRadialWitness

#print axioms AlonBoppanaSpectralDag.DegreeThreePlusNilliRadialWitness.deg_three_plus_nilli_ok
