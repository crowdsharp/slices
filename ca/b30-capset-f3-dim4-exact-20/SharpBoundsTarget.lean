import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace SharpBounds

private abbrev F := ZMod 3
private abbrev Cube (n : ℕ) := Fin n → F
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem field_cases (a : F) : a = 0 ∨ a = 1 ∨ a = 2 := by decide +revert

private def Cap {n : ℕ} (A : Finset (Cube n)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y ∧ y = z

private def dot {n : ℕ} (u : Cube n) : Cube n →ₗ[F] F :=
  ∑ i, u i • LinearMap.proj i

private theorem dot_apply {n : ℕ} (u x : Cube n) :
    dot u x = ∑ i, u i * x i := by simp [dot, smul_eq_mul]

private theorem dot_single {n : ℕ} (u : Cube n) (i : Fin n) (y : F) :
    dot u (Pi.single i y) = u i * y := by
  classical
  rw [dot_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h
    exact (h (Finset.mem_univ i)).elim

private theorem dot_symm {n : ℕ} (u v : Cube n) : dot u v = dot v u := by
  simp only [dot_apply, mul_comm]

private theorem nonzero_coord {n : ℕ} {u : Cube n} (h : u ≠ 0) :
    ∃ i, u i ≠ 0 := by
  by_contra! hh
  exact h (funext hh)

private theorem dot_surjective {n : ℕ} {u : Cube n} (hu : u ≠ 0) :
    Function.Surjective (dot u) := by
  obtain ⟨i, hi⟩ := nonzero_coord hu
  intro x
  exact ⟨Pi.single i (x / u i), by rw [dot_single]; field_simp⟩

private theorem prod_surjective {n : ℕ} {u v : Cube n} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : v ≠ u) (hn : v ≠ -u) : Function.Surjective ((dot u).prod (dot v)) := by
  obtain ⟨i, hi⟩ := nonzero_coord hu
  let k := v i / u i
  have hdiff : ∃ j, v j - k * u j ≠ 0 := by
    by_contra! hh
    rcases field_cases k with hk | hk | hk
    · exact hv (funext fun j => by simpa [hk] using hh j)
    · exact he (funext fun j => by simpa [hk, sub_eq_zero] using hh j)
    · apply hn
      funext j
      have hm : (2 : F) = -1 := by decide
      exact eq_neg_of_add_eq_zero_left (by simpa [hk, hm] using hh j)
  obtain ⟨j, hj⟩ := hdiff
  rintro ⟨a, b⟩
  let y := (b - k * a) / (v j - k * u j)
  let x := (a - u j * y) / u i
  refine ⟨Pi.single i x + Pi.single j y, ?_⟩
  apply Prod.ext
  · change dot u (_ + _) = a
    rw [map_add, dot_single, dot_single]
    dsimp [x]
    field_simp
    <;> ring
  · change dot v (_ + _) = b
    rw [map_add, dot_single, dot_single]
    have hx : u i * x = a - u j * y := by dsimp [x]; field_simp
    have hy : (v j - k * u j) * y = b - k * a := by dsimp [y]; field_simp
    have hk : k * u i = v i := by dsimp [k]; field_simp
    calc
      v i * x + v j * y = k * (u i * x) + v j * y := by rw [← hk]; ring
      _ = k * a + (v j - k * u j) * y := by rw [hx]; ring
      _ = b := by rw [hy]; ring

private theorem ker_card {n : ℕ} {V : Type} [AddCommGroup V] [Module F V] [DecidableEq V]
    (f : Cube n →ₗ[F] V) (hf : Function.Surjective f) :
    (Finset.univ.filter (fun u => f u = 0)).card = 3 ^ (n - Module.finrank F V) := by
  classical
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_pi, Fintype.card_fin] at h
  letI : Fintype f.ker := Subtype.fintype (fun x => f x = 0)
  have hc := Module.card_eq_pow_finrank (K := F) (V := f.ker)
  rw [ZMod.card, show Module.finrank F f.ker = n - Module.finrank F V by omega] at hc
  exact (Fintype.card_subtype (fun u => f u = 0)).symm.trans hc

private theorem sub_dot {n : ℕ} (w x y : Cube n) :
    dot w (x - y) = dot x w - dot y w := by rw [map_sub, dot_symm w x, dot_symm w y]

private theorem count_pair {n : ℕ} {x y : Cube n} (hxy : x ≠ y) :
    (Finset.univ.filter (fun w => dot w x = dot w y)).card = 3 ^ (n - 1) := by
  have h := ker_card (dot (x - y)) (dot_surjective (sub_ne_zero.mpr hxy))
  simp only [Module.finrank_self] at h
  simpa only [dot_symm (x - y), sub_dot, sub_eq_zero, dot_symm x, dot_symm y] using h

private theorem count_triple {n : ℕ} {A : Finset (Cube n)} (hA : Cap A)
    {x y z : Cube n} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (Finset.univ.filter (fun w => dot w x = dot w y ∧ dot w x = dot w z)).card =
    3 ^ (n - 2) := by
  have hn : x - z ≠ -(x - y) := by
    intro he
    have h3 : (x + x + x : Cube n) = 0 := by
      ext j
      change x j + x j + x j = 0
      rcases field_cases (x j) with h | h | h <;> rw [h] <;> decide
    have he' : x + y + z = 0 := by
      calc
        x + y + z = (x + x + x) - ((x - z) + (x - y)) := by abel
        _ = 0 := by rw [he, neg_add_cancel, h3, sub_zero]
    exact hxy (hA x hx y hy z hz he').1
  have he : x - z ≠ x - y := fun h => hyz (sub_right_inj.mp h).symm
  have hs := prod_surjective (u := x - y) (v := x - z)
    (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxz) he hn
  have h := ker_card ((dot (x - y)).prod (dot (x - z))) hs
  simp only [Module.finrank_prod, Module.finrank_self] at h
  simpa only [LinearMap.prod_apply, Function.prod_apply, Prod.mk_eq_zero,
    dot_symm (x - y), dot_symm (x - z), sub_dot, sub_eq_zero, dot_symm x,
    dot_symm y, dot_symm z, (show (1 : ℕ) + 1 = 2 by rfl)] using h

private def sectionSet {n : ℕ} (A : Finset (Cube n)) (w : Cube n) (j : F) :=
  A.filter fun x => dot w x = j

private def cut {n : ℕ} (i : Fin (n+1)) (x : Cube (n+1)) : Cube n :=
  fun j => x (i.succAbove j)

private theorem cut_zero {n : ℕ} {w v : Cube (n+1)} {i : Fin (n+1)}
    (hw : w i ≠ 0) (hd : dot w v = 0) (hc : cut i v = 0) : v = 0 := by
  have hv (j : Fin (n+1)) (hj : j ≠ i) : v j = 0 := by
    obtain ⟨k, rfl⟩ := (Fin.exists_succAbove_eq_iff).2 hj
    exact congrFun hc k
  have hs : dot w v = w i * v i := by
    rw [dot_apply, Finset.sum_eq_single i]
    · intro j _ hj
      rw [hv j hj, mul_zero]
    · simp
  have hi : v i = 0 := by
    rw [hs] at hd
    exact (mul_eq_zero.mp hd).resolve_left hw
  ext j
  by_cases hj : j = i
  · rwa [hj]
  · exact hv j hj

private theorem section_card {n : ℕ} {m : ℕ}
    (lower : ∀ A : Finset (Cube n), Cap A → A.card ≤ m)
    {A : Finset (Cube (n+1))} (hA : Cap A) {w : Cube (n+1)} (hw : w ≠ 0) (j : F) :
    (sectionSet A w j).card ≤ m := by
  obtain ⟨i, hi⟩ := nonzero_coord hw
  let B := sectionSet A w j
  have hmem {x} (hx : x ∈ B) : x ∈ A ∧ dot w x = j := Finset.mem_filter.mp hx
  have hinj : Set.InjOn (cut i) B := by
    intro x hx y hy he
    apply sub_eq_zero.mp
    apply cut_zero hi
    · rw [map_sub, (hmem hx).2, (hmem hy).2, sub_self]
    · ext k
      exact sub_eq_zero.mpr (congrFun he k)
  rw [← Finset.card_image_of_injOn hinj]
  apply lower
  intro x hx y hy z hz he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
  have h3 : j + j + j = 0 := by
    rcases field_cases j with hj | hj | hj <;> rw [hj] <;> decide
  have hz0 : a + b + c = 0 :=
    cut_zero hi (by rw [map_add, map_add, (hmem ha).2, (hmem hb).2, (hmem hc).2, h3])
      (by exact he)
  obtain ⟨rfl, rfl⟩ := hA a (hmem ha).1 b (hmem hb).1 c (hmem hc).1 hz0
  exact ⟨rfl, rfl⟩

private theorem section_total {n : ℕ} (A : Finset (Cube n)) (w : Cube n) :
    ∑ j : F, (sectionSet A w j).card = A.card := by
  exact (Finset.card_eq_sum_card_fiberwise (t := Finset.univ)
    (f := dot w) fun _ _ => Finset.mem_univ _).symm

private def mark (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

private theorem card_mark {T : Type} (S : Finset T) (p : T → Prop) [DecidablePred p] :
    ((S.filter p).card : ℤ) = ∑ x ∈ S, mark (p x) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp [mark]

private theorem mark_pair {x y : F} :
    (∑ j : F, mark (x = j ∧ y = j)) = mark (x = y) := by
  by_cases h : x = y
  · subst y
    simp [mark, eq_comm]
  · rw [show mark (x = y) = 0 from if_neg h]
    exact Finset.sum_eq_zero fun j _ => if_neg (fun ⟨hx,hy⟩ => h (hx.trans hy.symm))

private theorem mark_triple {x y z : F} :
    (∑ j : F, mark (x = j ∧ y = j ∧ z = j)) = mark (x = y ∧ x = z) := by
  by_cases h : x = y ∧ x = z
  · rcases h with ⟨rfl, rfl⟩
    simp [mark, eq_comm]
  · rw [show mark (x = y ∧ x = z) = 0 from if_neg h]
    exact Finset.sum_eq_zero fun j _ =>
      if_neg (fun ⟨hx,hy,hz⟩ => h ⟨hx.trans hy.symm, hx.trans hz.symm⟩)

private theorem moment_pair_eq {n : ℕ} (A : Finset (Cube n)) (W : Finset (Cube n)) :
    (∑ w ∈ W, ∑ j : F, ((sectionSet A w j).card : ℤ)^2) =
      ∑ x ∈ A, ∑ y ∈ A, ((W.filter (fun w => dot w x = dot w y)).card : ℤ) := by
  have h (w : Cube n) (j : F) : ((sectionSet A w j).card : ℤ)^2 =
      ∑ x ∈ A, ∑ y ∈ A, mark (dot w x = j ∧ dot w y = j) := by
    rw [pow_two, sectionSet, card_mark, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hx : dot w x = j <;> by_cases hy : dot w y = j <;> simp [mark,hx,hy]
  simp_rw [h]
  conv_lhs =>
    enter [2, w]
    rw [Finset.sum_comm]
    enter [2, x]
    rw [Finset.sum_comm]
    simp only [mark_pair]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => (card_mark W _).symm

private theorem moment_triple_eq {n : ℕ} (A : Finset (Cube n)) (W : Finset (Cube n)) :
    (∑ w ∈ W, ∑ j : F, ((sectionSet A w j).card : ℤ)^3) =
      ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A,
        ((W.filter (fun w => dot w x = dot w y ∧ dot w x = dot w z)).card : ℤ) := by
  have h (w : Cube n) (j : F) : ((sectionSet A w j).card : ℤ)^3 =
      ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, mark (dot w x = j ∧ dot w y = j ∧ dot w z = j) := by
    simp_rw [pow_succ, pow_zero, one_mul, sectionSet, card_mark, Finset.sum_mul_sum,
      Finset.sum_mul]
    apply Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => ?_
    by_cases hx : dot w x = j <;> by_cases hy : dot w y = j <;> by_cases hz : dot w z = j <;>
      simp [mark,hx,hy,hz]
  simp_rw [h]
  conv_lhs =>
    enter [2, w]
    rw [Finset.sum_comm]
    enter [2, x]
    rw [Finset.sum_comm]
    enter [2, y]
    rw [Finset.sum_comm]
    simp only [mark_triple]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => (card_mark W _).symm

private theorem cube_card (n : ℕ) : Fintype.card (Cube n) = 3^n := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

private def normals (n : ℕ) : Finset (Cube n) := Finset.univ.erase 0

private theorem normal_card {n : ℕ} (p : Cube n → Prop) [DecidablePred p] (h : p 0) :
    (((normals n).filter p).card : ℤ) = ((Finset.univ.filter p).card : ℤ) - 1 := by
  have he : (normals n).filter p = (Finset.univ.filter p).erase 0 := by
    ext x
    simp [normals, and_comm]
  have hp : (0 : Cube n) ∈ (Finset.univ.filter p) := by simp [h]
  rw [he, Finset.card_erase_of_mem hp, Nat.cast_sub (Finset.card_pos.mpr ⟨0,hp⟩), Nat.cast_one]

private theorem sum_diag {T : Type} [DecidableEq T] {A : Finset T} {x : T} (hx : x ∈ A) :
    ∑ y ∈ A, mark (x = y) = 1 := by simp [mark, hx]

private theorem moment_pair {n : ℕ} (A : Finset (Cube n)) :
    (∑ w ∈ normals n, ∑ j : F, ((sectionSet A w j).card : ℤ)^2) =
      (3^(n-1)-1) * (A.card : ℤ)^2 + (3^n-3^(n-1)) * (A.card : ℤ) := by
  rw [moment_pair_eq]
  have hc (x y : Cube n) :
      (((normals n).filter (fun w => dot w x = dot w y)).card : ℤ) =
        (3^(n-1)-1) + (3^n-3^(n-1)) * mark (x = y) := by
    rw [normal_card _ (by simp [dot])]
    by_cases he : x = y
    · subst y
      simp [cube_card, mark]
    · simp [count_pair he, he, mark]
  simp only [hc, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hh (x) (hx : x ∈ A) :
      ∑ y ∈ A, (3^n-3^(n-1)) * mark (x = y) = (3:ℤ)^n-3^(n-1) := by
    rw [← Finset.mul_sum, sum_diag hx, mul_one]
  rw [Finset.sum_congr rfl hh]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

private theorem triple_normal_card (A : Finset (Cube 4)) (hA : Cap A)
    {x y z : Cube 4} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) :
    (((normals 4).filter (fun w => dot w x = dot w y ∧ dot w x = dot w z)).card : ℤ) =
      8 + 18 * (mark (x = y) + mark (x = z) + mark (y = z) + mark (x = y ∧ y = z)) := by
  rw [normal_card _ (by simp [dot])]
  by_cases hxy : x = y
  · subst y
    by_cases hxz : x = z
    · subst z
      norm_num [mark, cube_card]
    · norm_num [mark, hxz, count_pair hxz]
  · by_cases hxz : x = z
    · subst z
      norm_num [mark, hxy, Ne.symm hxy, count_pair hxy]
    · by_cases hyz : y = z
      · subst z
        norm_num [mark, hxy, count_pair hxy]
      · norm_num [mark, hxy, hxz, hyz, count_triple hA hx hy hz hxy hyz hxz]

private theorem moment_triple (A : Finset (Cube 4)) (hA : Cap A) :
    (∑ w ∈ normals 4, ∑ j : F, ((sectionSet A w j).card : ℤ)^3) =
      8*(A.card:ℤ)^3 + 54*(A.card:ℤ)^2 + 18*(A.card:ℤ) := by
  rw [moment_triple_eq]
  have h (x) (hx : x ∈ A) (y) (hy : y ∈ A) :
      (∑ z ∈ A,
        (((normals 4).filter (fun w => dot w x = dot w y ∧ dot w x = dot w z)).card : ℤ)) =
        (8*(A.card:ℤ)+36) + (18*(A.card:ℤ)+18)*mark (x = y) := by
    calc
      _ = ∑ z ∈ A, (8 + 18 * (mark (x = y) + mark (x = z) + mark (y = z) +
              mark (x = y ∧ y = z))) :=
        Finset.sum_congr rfl fun z hz => triple_normal_card A hA hx hy hz
      _ = _ := by
        by_cases he : x = y
        · subst y
          have hm (z : Cube 4) : mark (x = x ∧ x = z) = mark (x = z) := by simp [mark]
          simp only [hm, true_and, show mark True = 1 from if_pos trivial, mul_add,
            Finset.sum_add_distrib, ← Finset.mul_sum, sum_diag hx, Finset.sum_const, nsmul_eq_mul]
          ring
        · simp_rw [show mark (x = y) = 0 from if_neg he,
            show ∀ z, mark (x = y ∧ y = z) = 0 from fun _ => if_neg fun h => he h.1,
            zero_add, add_zero, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
            sum_diag hx, sum_diag hy, Finset.sum_const, nsmul_eq_mul]
          ring
  have hh (x) (hx : x ∈ A) :
      (∑ y ∈ A, ∑ z ∈ A,
        (((normals 4).filter (fun w => dot w x = dot w y ∧ dot w x = dot w z)).card : ℤ)) =
        (A.card:ℤ)*(8*(A.card:ℤ)+36) + (18*(A.card:ℤ)+18) := by
    rw [Finset.sum_congr rfl (h x hx), Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_diag hx, mul_one, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hh, Finset.sum_const, nsmul_eq_mul]
  ring

private theorem normal_size (n : ℕ) : ((normals n).card : ℤ) = 3^n-1 := by
  rw [normals, Finset.card_erase_of_mem (Finset.mem_univ _), Nat.cast_sub (by
    rw [Finset.card_univ, cube_card]
    exact Nat.one_le_pow n 3 (by decide)), Finset.card_univ, cube_card, Nat.cast_pow]
  rfl

private theorem sum_three (f : F → ℤ) : ∑ j : F, f j = f 0 + f 1 + f 2 := by
  rw [show (Finset.univ : Finset F) = {0,1,2} by decide]
  rw [Finset.sum_insert (by decide : (0 : F) ∉ ({1,2} : Finset F)),
    Finset.sum_insert (by decide : (1 : F) ∉ ({2} : Finset F)), Finset.sum_singleton]
  ring

private theorem cap_one (A : Finset (Cube 1)) (hA : Cap A) : A.card ≤ 2 := by
  by_contra! hh
  have hn : A.card = 3 := by
    have hc := A.card_le_univ
    rw [cube_card] at hc
    norm_num at hc
    omega
  have he : A = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    rw [Finset.card_univ, cube_card, hn]
    decide)
  subst A
  have h := hA (fun _ => 0) (Finset.mem_univ _) (fun _ => 1) (Finset.mem_univ _)
    (fun _ => 2) (Finset.mem_univ _) (by decide)
  have hn0 : (0:F) = 1 := congrFun h.1 0
  exact (by decide : (0:F) ≠ 1) hn0

private theorem cap_smaller {n m k : ℕ}
    (lower : ∀ A : Finset (Cube n), Cap A → A.card ≤ m)
    (hv : (3^(n+1)-1 : ℤ) * ((k:ℤ)^2-4*m*k+6*(m:ℤ)^2) <
      (3^n-1) * (k:ℤ)^2 + (3^(n+1)-3^n) * k)
    (A : Finset (Cube (n+1))) (hA : Cap A) :
    A.card < k := by
  by_contra! hn
  obtain ⟨B, hBA, hm⟩ := Finset.exists_subset_card_eq hn
  have hB : Cap B := fun x hx y hy z hz h =>
    hA x (hBA hx) y (hBA hy) z (hBA hz) h
  have hlimit (w : Cube (n+1)) (hw : w ∈ normals (n+1)) :
      (∑ j : F, ((sectionSet B w j).card : ℤ)^2) ≤ (k:ℤ)^2-4*m*k+6*(m:ℤ)^2 := by
    let x : F → ℤ := fun j => (sectionSet B w j).card
    have hx (j : F) : x j ≤ m := by
      change ((sectionSet B w j).card : ℤ) ≤ m
      exact_mod_cast section_card lower hB (Finset.mem_erase.mp hw).1 j
    have hsum : x 0 + x 1 + x 2 = k := by
      have hs : ∑ j, x j = (B.card:ℤ) := by
        change (∑ j, ((sectionSet B w j).card : ℤ)) = (B.card:ℤ)
        exact_mod_cast section_total B w
      rwa [sum_three, hm] at hs
    have hlo (a b c : ℤ) (ht : a + b + c = k) (hb : b ≤ m) (hc : c ≤ m) :
        (k:ℤ)-2*m ≤ a := by linarith
    have hsq (a : ℤ) (hlo : (k:ℤ)-2*m ≤ a) (hhi : a ≤ m) :
        a^2 ≤ ((k:ℤ)-m)*a - ((k:ℤ)-2*m)*m := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
    have h0 := hsq (x 0) (hlo _ _ _ hsum (hx 1) (hx 2)) (hx 0)
    have h1 := hsq (x 1) (hlo _ _ _ (by linarith) (hx 0) (hx 2)) (hx 1)
    have h2 := hsq (x 2) (hlo _ _ _ (by linarith) (hx 0) (hx 1)) (hx 2)
    rw [sum_three]
    -- This bound is specialized below at k = 5, m = 2 and k = 10, m = 4.
    nlinarith [congrArg (fun v : ℤ => ((k:ℤ)-m)*v) hsum]
  have h := Finset.sum_le_sum hlimit
  rw [moment_pair, hm, Finset.sum_const, nsmul_eq_mul, normal_size, Nat.add_sub_cancel] at h
  exact (not_lt_of_ge h) hv

private theorem cap_two (A : Finset (Cube 2)) (hA : Cap A) : A.card ≤ 4 :=
  Nat.le_of_lt_succ (cap_smaller (k := 5) cap_one (by norm_num) A hA)

private theorem cap_three (A : Finset (Cube 3)) (hA : Cap A) : A.card ≤ 9 :=
  Nat.le_of_lt_succ (cap_smaller (k := 10) cap_two (by norm_num) A hA)

private theorem moment_numerics (a b c : Fin 10) (h : a.val+b.val+c.val = 21) :
    0 ≤ (a.val:ℤ)^3+b.val^3+c.val^3 + 1764 - 19*((a.val:ℤ)^2+b.val^2+c.val^2) ∧
    ((a.val:ℤ)^3+b.val^3+c.val^3+1764=19*((a.val:ℤ)^2+b.val^2+c.val^2) →
      (a.val:ℤ)^2+b.val^2+c.val^2=147 ∨ (a.val:ℤ)^2+b.val^2+c.val^2=171) := by
  decide +kernel +revert

private theorem neg_closed_even {n : ℕ} (S : Finset (Cube n))
    (hn : ∀ w, -w ∈ S ↔ w ∈ S) (h0 : 0 ∉ S) : Even S.card := by
  classical
  let e := Fintype.equivFin (Cube n)
  let L := fun w : Cube n => e w < e (-w)
  have hne (w) (hw : w ∈ S) : e w ≠ e (-w) := by
    intro he
    have h := e.injective he
    have hz : w = 0 := by
      ext j
      have hj : w j = -(w j) := congrFun h j
      rcases field_cases (w j) with he | he | he
      · exact he
      · rw [he] at hj
        exact ((by decide : (1:F) ≠ -1) hj).elim
      · rw [he] at hj
        exact ((by decide : (2:F) ≠ -2) hj).elim
    exact h0 (hz ▸ hw)
  have he : (S.filter L).card = (S.filter fun w => ¬ L w).card := by
    apply Finset.card_bij (fun w _ => -w)
    · intro w hw
      obtain ⟨hs, hl⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨(hn w).mpr hs, ?_⟩
      simpa [L] using (not_lt_of_ge (le_of_lt hl))
    · intro x hx y hy he
      exact neg_injective he
    · intro w hw
      obtain ⟨hs, hl⟩ := Finset.mem_filter.mp hw
      refine ⟨-w, Finset.mem_filter.mpr ⟨(hn w).mpr hs, ?_⟩, neg_neg w⟩
      have hlt : e (-w) < e w := lt_of_le_of_ne (le_of_not_gt hl) (hne w hs).symm
      simpa [L] using hlt
  refine ⟨(S.filter L).card, ?_⟩
  rw [← Finset.card_filter_add_card_filter_not (s := S) L, ← he]

private theorem section_neg {n : ℕ} (A : Finset (Cube n)) (w : Cube n) (j : F) :
    sectionSet A (-w) j = sectionSet A w (-j) := by
  ext x
  simp only [sectionSet, Finset.mem_filter, dot_symm (-w) x, map_neg, dot_symm x w,
    neg_eq_iff_eq_neg]

private theorem cap_four (A : Finset (Cube 4)) (hA : Cap A) : A.card ≤ 20 := by
  by_contra! hh
  obtain ⟨B, hBA, hBsize⟩ := Finset.exists_subset_card_eq (show 21 ≤ A.card by omega)
  have hB : Cap B := fun x hx y hy z hz h =>
    hA x (hBA hx) y (hBA hy) z (hBA hz) h
  let Q (w : Cube 4) : ℤ := ∑ j : F, ((sectionSet B w j).card : ℤ)^2
  let T (w : Cube 4) : ℤ := ∑ j : F, ((sectionSet B w j).card : ℤ)^3
  have hlocal (w : Cube 4) (hw : w ∈ normals 4) :
      0 ≤ T w + 1764 - 19 * Q w ∧
      (T w + 1764 = 19 * Q w → Q w = 147 ∨ Q w = 171) := by
    have hu := (Finset.mem_erase.mp hw).1
    have cb (j : F) : (sectionSet B w j).card < 10 :=
      Nat.lt_succ_of_le (section_card cap_three hB hu j)
    let a (j : F) : Fin 10 := ⟨(sectionSet B w j).card, cb j⟩
    have hsum : (∑ j : F, ((sectionSet B w j).card : ℤ)) = 21 := by
      exact_mod_cast (section_total B w).trans hBsize
    rw [sum_three] at hsum
    have hs : (a 0).val + (a 1).val + (a 2).val = 21 := by
      exact_mod_cast hsum
    unfold T Q
    rw [sum_three, sum_three]
    exact moment_numerics (a 0) (a 1) (a 2) hs
  have hQ : ∑ w ∈ normals 4, Q w = 12600 := by
    dsimp [Q]
    rw [moment_pair, hBsize]
    norm_num
  have hT : ∑ w ∈ normals 4, T w = 98280 := by
    dsimp [T]
    rw [moment_triple B hB, hBsize]
    norm_num
  have hs : (∑ w ∈ normals 4, (T w + 1764 - 19 * Q w)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hT, hQ, Finset.sum_const, nsmul_eq_mul, normal_size]
    norm_num
  have hqs (w : Cube 4) (hw : w ∈ normals 4) : Q w = 147 ∨ Q w = 171 := by
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun v hv => (hlocal v hv).1)).mp hs w hw
    exact (hlocal w hw).2 (sub_eq_zero.mp hzero)
  let S := (normals 4).filter fun w => Q w = 171
  have hscore (w) (hw : w ∈ normals 4) : Q w = 147 + 24 * mark (Q w = 171) := by
    rcases hqs w hw with h | h <;> norm_num [h, mark]
  rw [Finset.sum_congr rfl hscore, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, normal_size, ← card_mark] at hQ
  change (3^4-1 : ℤ)*147 + 24*(S.card:ℤ) = 12600 at hQ
  have hclosed (w : Cube 4) : Q (-w) = Q w := by
    dsimp [Q]
    simp_rw [section_neg]
    exact Equiv.sum_comp (Equiv.neg F) (fun j : F => ((sectionSet B w j).card : ℤ)^2)
  have hev : Even S.card := neg_closed_even S (by
    intro w
    simp [S, normals, hclosed]) (by simp [S,normals])
  obtain ⟨k,hk⟩ := hev
  omega

def target_pred (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ A : Finset (Fin 4 → ZMod 3),
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y ∧ y = z) →
    (A.card : ℝ) ≤ C

theorem target_bound : target_pred 20 := by
  refine ⟨by norm_num, fun A hA => ?_⟩
  exact_mod_cast cap_four A hA

end SharpBounds

#print axioms SharpBounds.target_bound
