import TwinJacobsthal.Pass129SeedLevel

/-! The seed's stored main value is exact, so its level monotonicity applies
to its actual weights and discharges the initializer interpolation hypothesis. -/
namespace TwinJacobsthal.Pass129
open Pass124 Pass128 Pass126 Pass127 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 2500000

theorem trivialUpper_main_exact (ps : List ℕ) (hn : ps.Nodup) :
    sieveMain ps.toFinset (trivialUpper ps hn).weights (fun p => 2 / (p : ℚ)) =
      (trivialUpper ps hn).main := by
  rw [(trivialUpper_fields ps hn).1]
  induction ps with
  | nil =>
    change sieveMain (∅ : Finset ℕ) (fun _ => 1) _ = 1
    simp [sieveMain]
  | cons p ps ih =>
    have hp : p ∉ ps.toFinset := by simpa using (List.nodup_cons.mp hn).1
    change sieveMain (p::ps).toFinset
      (buchstabStep p (trivialUpper ps hn.of_cons).weights (BuchstabCandidate.zero ps.toFinset).weights)
      (fun p => 2 / (p : ℚ)) = 1
    rw [List.toFinset_cons,sieveMain_buchstabStep _ _ hp]
    simp only [BuchstabCandidate.zero,sieveMain,zero_mul,Finset.sum_const_zero,mul_zero,sub_zero]
    exact ih hn.of_cons

theorem seed_upper_main_exact (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) (level : ℝ) :
    sieveMain ps.toFinset (seed ps hn h5 level).upper.weights (fun p => 2 / (p : ℚ)) =
      (seed ps hn h5 level).upper.main := by
  cases ps with
  | nil => simp [seed.eq_1,emptyCandidate,sieveMain]
  | cons p ps =>
    by_cases hx : 1 < Real.sqrt level
    · simp only [seed.eq_2, dif_pos hx, selbergCandidate]
      exact selbergPrimeSquare_main (Q := (p :: ps).toFinset) (by simpa only [List.mem_toFinset] using h5) hx
    · simpa only [seed.eq_2, dif_neg hx] using trivialUpper_main_exact (p::ps) hn

theorem seed_lower_main_exact (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) (level : ℝ) :
    sieveMain ps.toFinset (seed ps hn h5 level).lower.weights (fun p => 2 / (p : ℚ)) =
      (seed ps hn h5 level).lower.main := by
  cases ps with
  | nil => simp [seed.eq_1, emptyCandidate, sieveMain]
  | cons p ps => simp only [seed.eq_2, BuchstabCandidate.zero, sieveMain, zero_mul, Finset.sum_const_zero]

-- These named proofs are also used by the recovered seed certificates.
theorem strictSeed._proof_1 (z : ℝ) : ((strictSievePrimes z).sort (· ≤ ·)).Nodup :=
  Finset.sort_nodup (· ≤ ·) (strictSievePrimes z)

theorem strictSeed._proof_2 (z : ℝ) :
    ∀ p ∈ (strictSievePrimes z).sort (· ≤ ·), 5 ≤ p := by
  intro p hp
  exact (mem_strictSievePrimes z p |>.mp ((Finset.mem_sort (· ≤ ·)).mp hp)).2.1

theorem strictSeed._proof_3 (z : ℝ) :
    ((strictSievePrimes z).sort (· ≤ ·)).toFinset = strictSievePrimes z :=
  Finset.sort_toFinset _ _

def strictSeed (z level : ℝ) : SignedPair (strictSievePrimes z) :=
  let ps := (strictSievePrimes z).sort (· ≤ ·)
  let pair := seed ps (strictSeed._proof_1 z) (strictSeed._proof_2 z) level
  ⟨reindex (strictSeed._proof_3 z) pair.lower, reindex (strictSeed._proof_3 z) pair.upper⟩

theorem strictSeed_upper_exact (z level : ℝ) :
    sieveMain (strictSievePrimes z) (strictSeed z level).upper.weights (fun p => 2 / (p : ℚ)) =
      (strictSeed z level).upper.main := by
  unfold strictSeed
  simpa only [reindex,Finset.sort_toFinset] using
    seed_upper_main_exact ((strictSievePrimes z).sort (· ≤ ·))
      (Finset.sort_nodup _ _) (fun p hp =>
        (mem_strictSievePrimes z p |>.mp ((Finset.mem_sort (· ≤ ·)).mp hp)).2.1) level

theorem strictSeed_scaled_upper_antitone (z H : ℝ) (hH : 0 ≤ H) :
    Antitone (fun level => scaledMain H z (strictSeed z level).upper.weights) := by
  intro x y hxy
  simp only [scaledMain,strictSeed_upper_exact]
  apply mul_le_mul_of_nonneg_left _ hH
  apply div_le_div_of_nonneg_right _ (sieveV_pos z).le
  apply Rat.cast_le.mpr
  exact seed_upper_level_antitone _ _ _ hxy

theorem strictSeed_child_upper_from_grid {z : ℝ} (hz : 1 < z) {i k p : ℕ}
    (hi : 0 < i) (hk : 1024 ≤ k)
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k))
    (hgrid : scaledMain D p (strictSeed p ((p : ℝ)^((k-1024 : ℕ)/1024 : ℝ))).upper.weights ≤
      upper (k-1024)) :
    scaledMain D p (strictSeed p (z^((i : ℝ)/1024)/(p : ℝ))).upper.weights ≤ upper (k-1024) :=
  child_upper_from_left_grid hz hi hk hp (fun level => (strictSeed p level).upper.weights)
    (strictSeed_scaled_upper_antitone p D (Nat.cast_nonneg D)) hgrid

end
end TwinJacobsthal.Pass129
