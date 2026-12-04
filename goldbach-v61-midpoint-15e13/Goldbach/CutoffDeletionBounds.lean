import Goldbach.GridDeletionBounds
import Goldbach.CutoffRootMass

/-! Level-sensitive prime-power deletion estimates. The finite cutoff mass
controls the error without enlarging the support to the full powerset. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
open ArithmeticSupports SelbergCounting LogDP

theorem cutoff_deletion_error (M L W : ℕ) {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ 5≤p) (hL : 0<L) (hW : 1≤W) :
    (goldbachUpsilon M P W)^2/((L : ℝ)*goldbachDensity M P)≤
      (levelRootMass P W : ℝ)^2/((L : ℝ)*goldbachDensity M P) := by
  apply div_le_div_of_nonneg_right _
    (mul_pos (by exact_mod_cast hL) (goldbachDensity_pos M (fun p hp=>(hP p hp).2))).le
  exact pow_le_pow_left₀ (goldbachUpsilon_nonneg M P W)
    (goldbachUpsilon_le_levelRootMass M hP hW) 2

theorem cutoff_deletion_error_uniform (M L W L0 R : ℕ) {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ 5≤p) (hL0 : 0<L0) (hL : L0≤L) (hW : 1≤W)
    {d : ℝ} (hd : 0<d) (hdP : d≤goldbachDensity M P)
    (hR : levelRootMass P W≤R) :
    (goldbachUpsilon M P W)^2/((L : ℝ)*goldbachDensity M P)≤
      (R : ℝ)^2/((L0 : ℝ)*d) := by
  have hden : (L0 : ℝ)*d≤(L : ℝ)*goldbachDensity M P :=
    mul_le_mul (by exact_mod_cast hL) hdP hd.le (Nat.cast_nonneg L)
  have hpos : 0<(L0 : ℝ)*d := mul_pos (by exact_mod_cast hL0) hd
  have hr : (levelRootMass P W : ℝ)^2≤(R : ℝ)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hR) 2
  exact (cutoff_deletion_error M L W hP (by omega) hW).trans
    ((div_le_div_of_nonneg_right hr (hpos.trans_le hden).le).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hpos hden))

theorem capped_cutoff_selberg_normalized (M L q k W L0 R : ℕ) {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ 5≤p) (hL0 : 0<L0) (hL : L0≤L) (hq : 0<q)
    (hW : 1≤W) {B d : ℝ} (hB : 0<B) (hBj : B≤normalizedJ P W)
    (hd : 0<d) (hdP : d≤goldbachDensity M P) (hR : levelRootMass P W≤R) :
    cappedPrimePowerBound M P L q k W/((L : ℝ)*goldbachDensity M P)≤
      1/((q^k : ℕ)*B)+(R : ℝ)^2/((L0 : ℝ)*d) :=
  capped_selberg_normalized M L q k hP (by omega) hq (by exact_mod_cast hW)
    hB hBj (cutoff_deletion_error_uniform M L W L0 R hP hL0 hL hW hd hdP hR)

theorem capped_cutoff_selberg_raw (M L q k W L0 R : ℕ) {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ 5≤p) (hL0 : 0<L0) (hL : L0≤L) (hq : 0<q)
    (hW : 1≤W) {B d : ℝ} (hB : 0<B) (hBj : B≤normalizedJ P W)
    (hd : 0<d) (hdP : d≤goldbachDensity M P) (hR : levelRootMass P W≤R) :
    cappedPrimePowerBound M P L q k W≤
      (1/((q^k : ℕ)*B)+(R : ℝ)^2/((L0 : ℝ)*d))*((L : ℝ)*goldbachDensity M P) :=
  (div_le_iff₀ (mul_pos (by exact_mod_cast (show 0<L by omega))
    (goldbachDensity_pos M (fun p hp=>(hP p hp).2)))).mp
    (capped_cutoff_selberg_normalized M L q k W L0 R hP hL0 hL hq hW hB hBj hd hdP hR)

end LogGridDP
end Goldbach
