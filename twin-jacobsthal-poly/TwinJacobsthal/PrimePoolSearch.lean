import TwinJacobsthal.CoverSearch
import Mathlib.Data.Finset.Card

namespace TwinJacobsthal

theorem NatCoversOn.mono {ps xs ys : List ℕ} (hc : NatCoversOn ps xs)
    (hsub : ∀ x ∈ ys, x ∈ xs) : NatCoversOn ps ys := by
  obtain ⟨U, V, he, hc⟩ := hc
  exact ⟨U, V, he, fun x hx => hc x (hsub x hx)⟩

/-- Large primes jointly cover at most two positions per prime. -/
theorem NatCoversOn.card_le_of_large {ps xs : List ℕ} {w : ℕ}
    (hc : NatCoversOn ps xs) (hp : ∀ p ∈ ps, w ≤ p)
    (hx : ∀ x ∈ xs, x < w) : xs.toFinset.card ≤ 2 * ps.length := by
  obtain ⟨U, V, _, hc⟩ := hc
  let labels := ps.flatMap (fun p => [U p % p, V p % p])
  have hsub : xs.toFinset ⊆ labels.toFinset := by
    intro x hmem
    have hxs := List.mem_toFinset.mp hmem
    obtain ⟨p, hps, hu | hv⟩ := hc x hxs
    · have he : x % p = x := Nat.mod_eq_of_lt ((hx x hxs).trans_le (hp p hps))
      apply List.mem_toFinset.mpr
      exact List.mem_flatMap.mpr ⟨p, hps, by simp only [List.mem_cons, List.mem_singleton]; exact Or.inl (he.symm.trans hu)⟩
    · have he : x % p = x := Nat.mod_eq_of_lt ((hx x hxs).trans_le (hp p hps))
      apply List.mem_toFinset.mpr
      exact List.mem_flatMap.mpr ⟨p, hps, by simp only [List.mem_cons, List.mem_singleton]; exact Or.inr (Or.inl (he.symm.trans hv))⟩
  calc
    xs.toFinset.card ≤ labels.toFinset.card := Finset.card_le_card hsub
    _ ≤ labels.length := List.toFinset_card_le _
    _ = 2 * ps.length := by
      dsimp [labels]
      induction ps with
      | nil => simp
      | cons p ps ih => simp [ih, Nat.mul_add]; omega

/-- Remove a chosen modulus after deleting the positions it covers. -/
theorem natCoversOn_erase {p : ℕ} {ps xs : List ℕ} (hc : NatCoversOn ps xs)
    (_hp : p ∈ ps) (hpos : 0 < p) :
    ∃ u < p, ∃ v < p, NatCoversOn (ps.erase p) (uncovered p u v xs) := by
  obtain ⟨U, V, he, hc⟩ := hc
  refine ⟨U p % p, Nat.mod_lt _ hpos, V p % p, Nat.mod_lt _ hpos, U, V, ?_, ?_⟩
  · intro h2; exact he (List.mem_of_mem_erase h2)
  · intro x hx
    obtain ⟨hxs, hxu, hxv⟩ := (mem_uncovered _ _ _ _ _).mp hx
    obtain ⟨q, hq, hh⟩ := hc x hxs
    have hqp : q ≠ p := by intro heq; subst q; exact hh.elim hxu hxv
    exact ⟨q, (List.mem_erase_of_ne hqp).mpr hq, hh⟩

/-- Process small primes once in fixed order, then use a proved capacity bound
for the remaining large-prime budget. This is an upper-bound checker. -/
def poolSearch (w : ℕ) : List ℕ → ℕ → List ℕ → Bool
  | [], k, xs => decide (xs.toFinset.card ≤ 2 * k)
  | p :: pool, k, xs => poolSearch w pool k xs ||
      if k = 0 then false else
        (List.range p).any fun u => (List.range p).any fun v =>
          poolSearch w pool (k - 1) (uncovered p u v xs)

/-- Every covering is represented in the finite search. -/
theorem poolSearch_complete {w : ℕ} (_hw : 0 < w) {ps : List ℕ}
    (hn : ps.Nodup) (hp : ∀ p ∈ ps, 0 < p) (pool xs : List ℕ)
    (hpool : ∀ p ∈ ps, p ∈ pool ∨ w ≤ p)
    (hx : ∀ x ∈ xs, x < w) (hc : NatCoversOn ps xs) :
    poolSearch w pool ps.length xs = true := by
  induction pool generalizing ps xs with
  | nil =>
    have hlarge : ∀ p ∈ ps, w ≤ p := by simpa using hpool
    simpa [poolSearch] using hc.card_le_of_large hlarge hx
  | cons p pool ih =>
    by_cases hmem : p ∈ ps
    · obtain ⟨u, hu, v, hv, ht⟩ := natCoversOn_erase hc hmem (hp p hmem)
      have hlen : ps.length ≠ 0 := by intro hz; have := List.length_eq_zero_iff.mp hz; simp_all
      simp only [poolSearch, Bool.or_eq_true]
      right
      rw [if_neg hlen]
      simp only [List.any_eq_true, List.mem_range]
      refine ⟨u, hu, v, hv, ?_⟩
      have hrec := ih (List.Nodup.erase p hn)
        (fun q hq => hp q (List.mem_of_mem_erase hq)) (uncovered p u v xs) ?_ ?_ ht
      · simpa [List.length_erase_of_mem hmem] using hrec
      · intro q hq
        have hne := (hn.mem_erase_iff.mp hq).1
        rcases hpool q (List.mem_of_mem_erase hq) with hsmall | hlarge
        · exact Or.inl (by simpa [hne] using hsmall)
        · exact Or.inr hlarge
      · intro x hxx; exact hx x ((mem_uncovered _ _ _ _ _).mp hxx).1
    · rw [poolSearch, Bool.or_eq_true]
      left
      apply ih hn hp xs ?_ hx hc
      intro q hq
      have hne : q ≠ p := by intro he; subst q; exact hmem hq
      rcases hpool q hq with hsmall | hlarge
      · exact Or.inl (by simpa [hne] using hsmall)
      · exact Or.inr hlarge

theorem not_coverable_of_poolSearch_false {w : ℕ} (hw : 0 < w)
    {ps pool : List ℕ} (hps : PrimeSupport ps)
    (hpool : ∀ p ∈ ps, p ∈ pool ∨ w ≤ p)
    (hno : poolSearch w pool ps.length (List.range w) = false) :
    ¬ Coverable ps w := by
  intro hc
  have hnat := (natCoversOn_range_iff hps w).mpr ((zeroBasedCoverable_iff ps w).mpr hc)
  have hyes := poolSearch_complete hw hps.1 (fun p hp => (hps.2 p hp).pos)
    pool (List.range w) hpool (fun _ hh => List.mem_range.mp hh) hnat
  simp [hno] at hyes

theorem maxCover_lt_of_poolSearch_false {w : ℕ} (hw : 0 < w)
    {ps pool : List ℕ} (hps : PrimeSupport ps)
    (hpool : ∀ p ∈ ps, p ∈ pool ∨ w ≤ p)
    (hno : poolSearch w pool ps.length (List.range w) = false) : maxCover ps < w := by
  by_contra hn
  exact not_coverable_of_poolSearch_false hw hps hpool hno (maxCover_coverable.mono (by omega))

end TwinJacobsthal
