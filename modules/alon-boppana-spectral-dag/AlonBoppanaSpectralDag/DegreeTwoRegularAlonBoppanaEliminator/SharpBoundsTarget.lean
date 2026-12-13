import AlonBoppanaSpectralDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace AlonBoppanaSpectralDag.DegreeTwoRegularAlonBoppanaEliminator


private def edgeWeight {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n) : ℝ :=
  if adj u v = true then 1 else 0

private noncomputable def internalWeight {n : ℕ} (adj : Fin n → Fin n → Bool)
    (S : Finset (Fin n)) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ S, edgeWeight adj u v

private theorem sparse_cut {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hloop : ∀ u : Fin n, adj u u = false) (hsym : ∀ u v : Fin n, adj u v = adj v u)
    (root : Fin n) (m : ℕ) (hm : 1 ≤ m) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ S.card ≤ m ∧
      ((∀ u ∈ S, ∀ v ∉ S, adj u v = false) ∨
        (S.card = m ∧ 2 * (S.card : ℝ) - 2 ≤ internalWeight adj S)) := by
  classical
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨{root}, Finset.singleton_nonempty _, by simp, Or.inr ⟨by simp, ?_⟩⟩
    simp [internalWeight, edgeWeight]
  | succ m hm ih =>
    obtain ⟨S, hS, hSm, hc⟩ := ih
    rcases hc with hclosed | ⟨hcard, hint⟩
    · exact ⟨S, hS, by omega, Or.inl hclosed⟩
    by_cases hclosed : ∀ u ∈ S, ∀ v ∉ S, adj u v = false
    · exact ⟨S, hS, by omega, Or.inl hclosed⟩
    push Not at hclosed
    obtain ⟨u, hu, v, hv, huv⟩ := hclosed
    have hEdge : adj v u = true := by rw [hsym]; cases h : adj u v <;> simp_all
    have hrow : (1 : ℝ) ≤ ∑ w ∈ S, edgeWeight adj v w := by
      simpa [edgeWeight, hEdge] using (Finset.single_le_sum
        (f := fun w => edgeWeight adj v w) (fun w _ => by
          simp only [edgeWeight]; split <;> norm_num) hu)
    have hSym (w : Fin n) : edgeWeight adj w v = edgeWeight adj v w := by
      simp [edgeWeight, hsym w v]
    have hins : internalWeight adj (insert v S) = internalWeight adj S +
        2 * (∑ w ∈ S, edgeWeight adj v w) := by
      unfold internalWeight
      rw [Finset.sum_insert hv, Finset.sum_insert hv]
      simp_rw [Finset.sum_insert hv, hSym, Finset.sum_add_distrib]
      simp [edgeWeight, hloop]
      ring
    refine ⟨insert v S, Finset.insert_nonempty _ _, by simp [hv, hcard], Or.inr ⟨by simp [hv, hcard], ?_⟩⟩
    rw [hins, Finset.card_insert_of_notMem hv, Nat.cast_succ]
    linarith only [hint, hrow]
theorem deg_two_alon_boppana_ok : AlonBoppanaSpectralDag.Specs.DegreeTwoRegularAlonBoppanaEliminatorSpec := by
  classical
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / ε)
  have hmR : 0 < (m : ℝ) := (div_pos (by norm_num) hε).trans hm
  have hmN : 1 ≤ m := by exact_mod_cast hmR
  refine ⟨2 * m, ?_⟩
  intro n adj hn hloop hsym hregular
  have hnN : 1 ≤ n := by omega
  let x₀ : Fin n := ⟨0, hnN⟩
  obtain ⟨S, hS, hSm, hcase⟩ := sparse_cut adj hloop hsym x₀ m hmN
  let s : ℝ := S.card
  let a : ℝ := s / (n : ℝ)
  let I (u : Fin n) : ℝ := if u ∈ S then 1 else 0
  let W (u v : Fin n) : ℝ := edgeWeight adj u v
  let x (u : Fin n) := I u - a
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hnN
  have hSpos : 0 < s := by
    dsimp only [s]
    exact_mod_cast hS.card_pos
  have hsmall : 2 * s ≤ (n : ℝ) := by
    dsimp only [s]
    exact_mod_cast (show 2 * S.card ≤ n by omega)
  have ha : a ≤ 1/2 := by
    apply (div_le_iff₀ hnR).2
    linarith
  have hI : (∑ u : Fin n, I u) = s := by
    change (∑ u : Fin n, if u ∈ S then (1 : ℝ) else 0) = _
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp [s]
  have row (u : Fin n) : (∑ v : Fin n, W u v) = 2 := by
    change (∑ v : Fin n, if adj u v = true then (1 : ℝ) else 0) = _
    rw [← Finset.sum_filter]
    simp [hregular u]
  have col (v : Fin n) : (∑ u : Fin n, W u v) = 2 := by
    have hs (u : Fin n) : W u v = W v u := by simp [W, edgeWeight, hsym u v]
    simpa only [hs] using row v
  have left (f : Fin n → ℝ) :
      (∑ u : Fin n, ∑ v : Fin n, f u * W u v) = (∑ u : Fin n, f u) * 2 := by
    simp_rw [← Finset.mul_sum, row, Finset.sum_mul]
  have right (f : Fin n → ℝ) :
      (∑ u : Fin n, ∑ v : Fin n, f v * W u v) = (∑ v : Fin n, f v) * 2 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, col, Finset.sum_mul]
  have hnorm : (∑ u : Fin n, (x u) ^ 2) = s * (1 - a) := by
    have hsquare (u : Fin n) : (x u) ^ 2 = (1 - 2 * a) * I u + a ^ 2 := by
      by_cases hu : u ∈ S <;> simp [x, I, hu] <;> ring
    simp_rw [hsquare, Finset.sum_add_distrib, ← Finset.mul_sum, hI,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [a]
    field_simp
    ring
  have hint : (∑ u : Fin n, ∑ v : Fin n, I u * I v * W u v) = internalWeight adj S := by
    calc
      _ = ∑ u : Fin n, if u ∈ S then
          ∑ v : Fin n, if v ∈ S then W u v else 0 else 0 := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases hu : u ∈ S
        · simp only [I, ite_eq_left hu, one_mul]
          apply Finset.sum_congr rfl
          intro v _
          by_cases hv : v ∈ S <;> simp [hv]
        · simp [I, hu]
      _ = _ := by
        simp_rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rfl
  have he : (∑ u : Fin n, ∑ v : Fin n,
      (if adj u v = true then x u * x v else 0)) = internalWeight adj S - 2 * s * a := by
    have hex (u v : Fin n) :
        (if adj u v = true then x u * x v else 0) =
          I u * I v * W u v - (I u * a) * W u v - (a * I v) * W u v + (a * a) * W u v := by
      by_cases h : adj u v = true <;> simp [x, W, edgeWeight, h] <;> ring
    simp_rw [hex, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hint, left (fun u => I u * a), right (fun v => a * I v), left (fun _ => a * a)]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hI]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [a]
    field_simp
    ring
  refine ⟨x, ?_, ?_, ?_⟩
  · simp only [x, Finset.sum_sub_distrib, hI, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, a]
    field_simp
    ring
  · obtain ⟨u, hu⟩ := hS
    exact ⟨u, by simp only [x, I, ite_eq_left hu]; linarith⟩
  · rw [hnorm, he, show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_one, mul_one]
    rcases hcase with hclosed | ⟨hSm', hweight⟩
    · have hfull : internalWeight adj S = 2 * s := by
        unfold internalWeight
        have hrow (u : Fin n) (hu : u ∈ S) : (∑ v ∈ S, W u v) = 2 := by
          rw [← row u]
          exact Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => by
            simp [W, edgeWeight, hclosed u hu v hv])
        change (∑ u ∈ S, ∑ v ∈ S, W u v) = _
        calc
          _ = ∑ _u ∈ S, (2 : ℝ) := Finset.sum_congr rfl hrow
          _ = _ := by simp [s]; ring
      rw [hfull]
      nlinarith only [mul_nonneg hε.le (mul_nonneg hSpos.le (by linarith : 0 ≤ 1 - a))]
    · have hsize : 4 < ε * s := by
        have hmul := (div_lt_iff₀ hε).mp hm
        simpa only [s, hSm', mul_comm ε] using hmul
      have hgap : 2 ≤ ε * (s * (1 - a)) := by
        nlinarith only [hsize, mul_nonneg (mul_nonneg hε.le hSpos.le)
          (show 0 ≤ 1 / 2 - a by linarith)]
      nlinarith only [hweight, hgap]

end AlonBoppanaSpectralDag.DegreeTwoRegularAlonBoppanaEliminator
