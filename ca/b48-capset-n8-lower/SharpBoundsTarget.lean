import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Chain
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

set_option maxRecDepth 8192

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ca/b48-capset-n8-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for cap set size `r_3(𝔽_3^8) ≥ C`:
    existence of a subset `A ⊆ (Fin 8 → ZMod 3)` of size `≥ C` containing no 3 distinct collinear points (`x + y + z = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ A : Finset (Fin 8 → ZMod 3), C ≤ (A.card : ℝ) ∧
    ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y ∧ y = z

private abbrev CapPoint := Fin 8 → ZMod 3
private def coord {n : ℕ} (x : Fin n → ZMod 3) : ℕ :=
  (List.finRange n).foldr (fun j acc => (x j).val + 3 * acc) 0

private abbrev capIndex (x : CapPoint) : ℕ := coord x

private theorem coord_succ {n : ℕ} (x : Fin (n+1) → ZMod 3) :
    coord x = (x 0).val + 3 * coord (Fin.tail x) := by
  simp only [coord, List.finRange_succ, List.foldr_cons, List.foldr_map, Fin.tail]

private def thirdCode : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, a, b => (6 - (a % 3 + b % 3)) % 3 + 3 * thirdCode n (a / 3) (b / 3)

private theorem thirdCode_comm (n a b : ℕ) : thirdCode n a b = thirdCode n b a := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    simp only [thirdCode]
    rw [Nat.add_comm (a % 3), ih]

private theorem thirdDigit (a b : ZMod 3) :
    (-(a + b)).val = (6 - (a.val + b.val)) % 3 := by
  have h : ∀ a b : ZMod 3, (-(a + b)).val = (6 - (a.val + b.val)) % 3 := by decide
  exact h a b

private theorem coord_third (n : ℕ) (x y : Fin n → ZMod 3) :
    coord (-(x + y)) = thirdCode n (coord x) (coord y) := by
  induction n with
  | zero => simp only [coord, List.finRange_zero, List.foldr_nil, thirdCode]
  | succ n ih =>
    simp only [thirdCode, coord_succ]
    have hm (z : ZMod 3) (k : ℕ) : (z.val + 3*k) % 3 = z.val := by
      have := z.val_lt
      omega
    have hd (z : ZMod 3) (k : ℕ) : (z.val + 3*k) / 3 = k := by
      have := z.val_lt
      omega
    rw [hm, hm, hd, hd]
    have h := ih (Fin.tail x) (Fin.tail y)
    change (-(x 0 + y 0)).val + 3 * coord (-(Fin.tail x + Fin.tail y)) = _
    rw [thirdDigit, h]

private def capBitmap : ℕ := 9655364418463625175401912465773424351840571332077378540744022519887807291706909952303191228819341742556826625175908774026028604761501715337591989206659071262951468669286193655657140932047587018441971943772787619160693474595663400526771158884645779450860636780434966144737314929543773161954810883407406249982413597729291354056559853751655542363003503643974825380357575003670467130467000948185351472566798604152850775000166594884525937768885174348872910032843744711566196193972743421249654522748630883476396081000180861209585549706910115421943817153423451511066582793392607234492906085039697475856619710233029381272575308099841306383506147630887741873846784667730445694031731337115248171619744306817599977236680588832953708717318146905639122871565908240323324430891067733657905763492904825628139397188011729616572664077026316504648199990372302601806080906731131903782196556145027638162764845695956120192090321904416932616472001327558020920131858300417717040153778709107202989153738755702067957242027256305746720458799337183702410841029304946782547087897518241875247351767926038838184829435093953599852247868428647516704991089977733321574073748077286989815072738216262607615202695527129305431973448964443033415370015984668926328984722961893596645155258548113174312044572030386002798735671601640776388060556889465718666290499560923586311597845100136421072647046470358984734350149147827630940772103102035256267788088533246785393666083994584314821227021122058943508132612324565703890429545126841741544215081324366778005586978005862331019879857610940701521893535384265572934606858417005446871421316437449696129959492649019533598319473985189956492088605181374214244876000125273314587238011767947323267671465567187114258248743729699418242246594156309799761739372994865536038546172070208428020820226657775667424480340517259183393563504343471590002517067931399800092455623675127551309979663899437387282827535580807044330759694386717575670336840270199599040696742861140903796888618139648

private def block0 : List CapPoint := [
  ![1, 1, 1, 1, 0, 0, 0, 0],
  ![2, 1, 1, 1, 0, 0, 0, 0],
  ![1, 2, 1, 1, 0, 0, 0, 0],
  ![2, 2, 1, 1, 0, 0, 0, 0],
  ![1, 1, 2, 1, 0, 0, 0, 0],
  ![2, 1, 2, 1, 0, 0, 0, 0],
  ![1, 2, 2, 1, 0, 0, 0, 0],
  ![2, 2, 2, 1, 0, 0, 0, 0]
]

private def block1 : List CapPoint := [
  ![1, 1, 1, 2, 0, 0, 0, 0],
  ![2, 1, 1, 2, 0, 0, 0, 0],
  ![1, 2, 1, 2, 0, 0, 0, 0],
  ![2, 2, 1, 2, 0, 0, 0, 0],
  ![1, 1, 2, 2, 0, 0, 0, 0],
  ![2, 1, 2, 2, 0, 0, 0, 0],
  ![1, 2, 2, 2, 0, 0, 0, 0],
  ![2, 2, 2, 2, 0, 0, 0, 0]
]

private def block2 : List CapPoint := [
  ![1, 1, 1, 0, 0, 1, 0, 0],
  ![2, 1, 1, 0, 0, 1, 0, 0],
  ![1, 2, 1, 0, 0, 1, 0, 0],
  ![2, 2, 1, 0, 0, 1, 0, 0],
  ![1, 1, 2, 0, 0, 1, 0, 0],
  ![2, 1, 2, 0, 0, 1, 0, 0],
  ![1, 2, 2, 0, 0, 1, 0, 0],
  ![2, 2, 2, 0, 0, 1, 0, 0]
]

private def block3 : List CapPoint := [
  ![1, 1, 0, 2, 1, 1, 0, 0],
  ![2, 1, 0, 2, 1, 1, 0, 0],
  ![1, 2, 0, 2, 1, 1, 0, 0],
  ![2, 2, 0, 2, 1, 1, 0, 0],
  ![1, 0, 1, 2, 1, 1, 0, 0],
  ![2, 0, 1, 2, 1, 1, 0, 0],
  ![1, 0, 2, 2, 1, 1, 0, 0],
  ![2, 0, 2, 2, 1, 1, 0, 0]
]

private def block4 : List CapPoint := [
  ![1, 1, 0, 2, 2, 1, 0, 0],
  ![2, 1, 0, 2, 2, 1, 0, 0],
  ![1, 2, 0, 2, 2, 1, 0, 0],
  ![2, 2, 0, 2, 2, 1, 0, 0],
  ![1, 0, 1, 2, 2, 1, 0, 0],
  ![2, 0, 1, 2, 2, 1, 0, 0],
  ![1, 0, 2, 2, 2, 1, 0, 0],
  ![2, 0, 2, 2, 2, 1, 0, 0]
]

private def block5 : List CapPoint := [
  ![1, 1, 1, 0, 0, 2, 0, 0],
  ![2, 1, 1, 0, 0, 2, 0, 0],
  ![1, 2, 1, 0, 0, 2, 0, 0],
  ![2, 2, 1, 0, 0, 2, 0, 0],
  ![1, 1, 2, 0, 0, 2, 0, 0],
  ![2, 1, 2, 0, 0, 2, 0, 0],
  ![1, 2, 2, 0, 0, 2, 0, 0],
  ![2, 2, 2, 0, 0, 2, 0, 0]
]

private def block6 : List CapPoint := [
  ![1, 1, 0, 1, 1, 2, 0, 0],
  ![2, 1, 0, 1, 1, 2, 0, 0],
  ![1, 2, 0, 1, 1, 2, 0, 0],
  ![2, 2, 0, 1, 1, 2, 0, 0],
  ![1, 0, 1, 1, 1, 2, 0, 0],
  ![2, 0, 1, 1, 1, 2, 0, 0],
  ![1, 0, 2, 1, 1, 2, 0, 0],
  ![2, 0, 2, 1, 1, 2, 0, 0]
]

private def block7 : List CapPoint := [
  ![1, 1, 0, 1, 2, 2, 0, 0],
  ![2, 1, 0, 1, 2, 2, 0, 0],
  ![1, 2, 0, 1, 2, 2, 0, 0],
  ![2, 2, 0, 1, 2, 2, 0, 0],
  ![1, 0, 1, 1, 2, 2, 0, 0],
  ![2, 0, 1, 1, 2, 2, 0, 0],
  ![1, 0, 2, 1, 2, 2, 0, 0],
  ![2, 0, 2, 1, 2, 2, 0, 0]
]

private def block8 : List CapPoint := [
  ![1, 1, 2, 0, 0, 0, 1, 0],
  ![2, 1, 2, 0, 0, 0, 1, 0],
  ![1, 2, 2, 0, 0, 0, 1, 0],
  ![2, 2, 2, 0, 0, 0, 1, 0],
  ![1, 0, 2, 1, 0, 0, 1, 0],
  ![2, 0, 2, 1, 0, 0, 1, 0],
  ![1, 0, 2, 2, 0, 0, 1, 0],
  ![2, 0, 2, 2, 0, 0, 1, 0]
]

private def block9 : List CapPoint := [
  ![0, 1, 2, 0, 1, 0, 1, 0],
  ![0, 2, 2, 0, 1, 0, 1, 0],
  ![0, 1, 0, 1, 1, 0, 1, 0],
  ![0, 2, 0, 1, 1, 0, 1, 0],
  ![0, 0, 2, 1, 1, 0, 1, 0],
  ![0, 1, 0, 2, 1, 0, 1, 0],
  ![0, 2, 0, 2, 1, 0, 1, 0],
  ![0, 0, 2, 2, 1, 0, 1, 0]
]

private def block10 : List CapPoint := [
  ![0, 1, 2, 0, 2, 0, 1, 0],
  ![0, 2, 2, 0, 2, 0, 1, 0],
  ![0, 1, 0, 1, 2, 0, 1, 0],
  ![0, 2, 0, 1, 2, 0, 1, 0],
  ![0, 0, 2, 1, 2, 0, 1, 0],
  ![0, 1, 0, 2, 2, 0, 1, 0],
  ![0, 2, 0, 2, 2, 0, 1, 0],
  ![0, 0, 2, 2, 2, 0, 1, 0]
]

private def block11 : List CapPoint := [
  ![1, 0, 2, 0, 0, 1, 1, 0],
  ![2, 0, 2, 0, 0, 1, 1, 0],
  ![0, 1, 2, 1, 0, 1, 1, 0],
  ![0, 2, 2, 1, 0, 1, 1, 0],
  ![0, 1, 2, 2, 0, 1, 1, 0],
  ![0, 2, 2, 2, 0, 1, 1, 0],
  ![0, 1, 0, 0, 1, 1, 1, 0],
  ![0, 2, 0, 0, 1, 1, 1, 0]
]

private def block12 : List CapPoint := [
  ![0, 0, 2, 0, 1, 1, 1, 0],
  ![1, 0, 0, 2, 1, 1, 1, 0],
  ![2, 0, 0, 2, 1, 1, 1, 0],
  ![0, 1, 0, 0, 2, 1, 1, 0],
  ![0, 2, 0, 0, 2, 1, 1, 0],
  ![0, 0, 2, 0, 2, 1, 1, 0],
  ![1, 0, 0, 2, 2, 1, 1, 0],
  ![2, 0, 0, 2, 2, 1, 1, 0]
]

private def block13 : List CapPoint := [
  ![1, 0, 2, 0, 0, 2, 1, 0],
  ![2, 0, 2, 0, 0, 2, 1, 0],
  ![0, 1, 2, 1, 0, 2, 1, 0],
  ![0, 2, 2, 1, 0, 2, 1, 0],
  ![0, 1, 2, 2, 0, 2, 1, 0],
  ![0, 2, 2, 2, 0, 2, 1, 0],
  ![0, 1, 0, 0, 1, 2, 1, 0],
  ![0, 2, 0, 0, 1, 2, 1, 0]
]

private def block14 : List CapPoint := [
  ![0, 0, 2, 0, 1, 2, 1, 0],
  ![1, 0, 0, 1, 1, 2, 1, 0],
  ![2, 0, 0, 1, 1, 2, 1, 0],
  ![0, 1, 0, 0, 2, 2, 1, 0],
  ![0, 2, 0, 0, 2, 2, 1, 0],
  ![0, 0, 2, 0, 2, 2, 1, 0],
  ![1, 0, 0, 1, 2, 2, 1, 0],
  ![2, 0, 0, 1, 2, 2, 1, 0]
]

private def block15 : List CapPoint := [
  ![1, 1, 1, 0, 0, 0, 2, 0],
  ![2, 1, 1, 0, 0, 0, 2, 0],
  ![1, 2, 1, 0, 0, 0, 2, 0],
  ![2, 2, 1, 0, 0, 0, 2, 0],
  ![1, 0, 1, 1, 0, 0, 2, 0],
  ![2, 0, 1, 1, 0, 0, 2, 0],
  ![1, 0, 1, 2, 0, 0, 2, 0],
  ![2, 0, 1, 2, 0, 0, 2, 0]
]

private def block16 : List CapPoint := [
  ![0, 1, 1, 0, 1, 0, 2, 0],
  ![0, 2, 1, 0, 1, 0, 2, 0],
  ![0, 1, 0, 1, 1, 0, 2, 0],
  ![0, 2, 0, 1, 1, 0, 2, 0],
  ![0, 0, 1, 1, 1, 0, 2, 0],
  ![0, 1, 0, 2, 1, 0, 2, 0],
  ![0, 2, 0, 2, 1, 0, 2, 0],
  ![0, 0, 1, 2, 1, 0, 2, 0]
]

private def block17 : List CapPoint := [
  ![0, 1, 1, 0, 2, 0, 2, 0],
  ![0, 2, 1, 0, 2, 0, 2, 0],
  ![0, 1, 0, 1, 2, 0, 2, 0],
  ![0, 2, 0, 1, 2, 0, 2, 0],
  ![0, 0, 1, 1, 2, 0, 2, 0],
  ![0, 1, 0, 2, 2, 0, 2, 0],
  ![0, 2, 0, 2, 2, 0, 2, 0],
  ![0, 0, 1, 2, 2, 0, 2, 0]
]

private def block18 : List CapPoint := [
  ![1, 0, 1, 0, 0, 1, 2, 0],
  ![2, 0, 1, 0, 0, 1, 2, 0],
  ![0, 1, 1, 1, 0, 1, 2, 0],
  ![0, 2, 1, 1, 0, 1, 2, 0],
  ![0, 1, 1, 2, 0, 1, 2, 0],
  ![0, 2, 1, 2, 0, 1, 2, 0],
  ![0, 1, 0, 0, 1, 1, 2, 0],
  ![0, 2, 0, 0, 1, 1, 2, 0]
]

private def block19 : List CapPoint := [
  ![0, 0, 1, 0, 1, 1, 2, 0],
  ![1, 0, 0, 2, 1, 1, 2, 0],
  ![2, 0, 0, 2, 1, 1, 2, 0],
  ![0, 1, 0, 0, 2, 1, 2, 0],
  ![0, 2, 0, 0, 2, 1, 2, 0],
  ![0, 0, 1, 0, 2, 1, 2, 0],
  ![1, 0, 0, 2, 2, 1, 2, 0],
  ![2, 0, 0, 2, 2, 1, 2, 0]
]

private def block20 : List CapPoint := [
  ![1, 0, 1, 0, 0, 2, 2, 0],
  ![2, 0, 1, 0, 0, 2, 2, 0],
  ![0, 1, 1, 1, 0, 2, 2, 0],
  ![0, 2, 1, 1, 0, 2, 2, 0],
  ![0, 1, 1, 2, 0, 2, 2, 0],
  ![0, 2, 1, 2, 0, 2, 2, 0],
  ![0, 1, 0, 0, 1, 2, 2, 0],
  ![0, 2, 0, 0, 1, 2, 2, 0]
]

private def block21 : List CapPoint := [
  ![0, 0, 1, 0, 1, 2, 2, 0],
  ![1, 0, 0, 1, 1, 2, 2, 0],
  ![2, 0, 0, 1, 1, 2, 2, 0],
  ![0, 1, 0, 0, 2, 2, 2, 0],
  ![0, 2, 0, 0, 2, 2, 2, 0],
  ![0, 0, 1, 0, 2, 2, 2, 0],
  ![1, 0, 0, 1, 2, 2, 2, 0],
  ![2, 0, 0, 1, 2, 2, 2, 0]
]

private def block22 : List CapPoint := [
  ![1, 2, 1, 0, 0, 0, 0, 1],
  ![2, 2, 1, 0, 0, 0, 0, 1],
  ![1, 2, 2, 0, 0, 0, 0, 1],
  ![2, 2, 2, 0, 0, 0, 0, 1],
  ![1, 2, 0, 1, 0, 0, 0, 1],
  ![2, 2, 0, 1, 0, 0, 0, 1],
  ![1, 2, 0, 2, 0, 0, 0, 1],
  ![2, 2, 0, 2, 0, 0, 0, 1]
]

private def block23 : List CapPoint := [
  ![0, 2, 1, 0, 1, 0, 0, 1],
  ![0, 2, 2, 0, 1, 0, 0, 1],
  ![0, 2, 0, 1, 1, 0, 0, 1],
  ![0, 0, 1, 1, 1, 0, 0, 1],
  ![0, 0, 2, 1, 1, 0, 0, 1],
  ![0, 2, 0, 2, 1, 0, 0, 1],
  ![0, 0, 1, 2, 1, 0, 0, 1],
  ![0, 0, 2, 2, 1, 0, 0, 1]
]

private def block24 : List CapPoint := [
  ![0, 2, 1, 0, 2, 0, 0, 1],
  ![0, 2, 2, 0, 2, 0, 0, 1],
  ![0, 2, 0, 1, 2, 0, 0, 1],
  ![0, 0, 1, 1, 2, 0, 0, 1],
  ![0, 0, 2, 1, 2, 0, 0, 1],
  ![0, 2, 0, 2, 2, 0, 0, 1],
  ![0, 0, 1, 2, 2, 0, 0, 1],
  ![0, 0, 2, 2, 2, 0, 0, 1]
]

private def block25 : List CapPoint := [
  ![1, 2, 0, 0, 0, 1, 0, 1],
  ![2, 2, 0, 0, 0, 1, 0, 1],
  ![0, 2, 1, 1, 0, 1, 0, 1],
  ![0, 2, 2, 1, 0, 1, 0, 1],
  ![0, 2, 1, 2, 0, 1, 0, 1],
  ![0, 2, 2, 2, 0, 1, 0, 1],
  ![0, 2, 0, 0, 1, 1, 0, 1],
  ![0, 0, 1, 0, 1, 1, 0, 1]
]

private def block26 : List CapPoint := [
  ![0, 0, 2, 0, 1, 1, 0, 1],
  ![1, 0, 0, 2, 1, 1, 0, 1],
  ![2, 0, 0, 2, 1, 1, 0, 1],
  ![0, 2, 0, 0, 2, 1, 0, 1],
  ![0, 0, 1, 0, 2, 1, 0, 1],
  ![0, 0, 2, 0, 2, 1, 0, 1],
  ![1, 0, 0, 2, 2, 1, 0, 1],
  ![2, 0, 0, 2, 2, 1, 0, 1]
]

private def block27 : List CapPoint := [
  ![1, 2, 0, 0, 0, 2, 0, 1],
  ![2, 2, 0, 0, 0, 2, 0, 1],
  ![0, 2, 1, 1, 0, 2, 0, 1],
  ![0, 2, 2, 1, 0, 2, 0, 1],
  ![0, 2, 1, 2, 0, 2, 0, 1],
  ![0, 2, 2, 2, 0, 2, 0, 1],
  ![0, 2, 0, 0, 1, 2, 0, 1],
  ![0, 0, 1, 0, 1, 2, 0, 1]
]

private def block28 : List CapPoint := [
  ![0, 0, 2, 0, 1, 2, 0, 1],
  ![1, 0, 0, 1, 1, 2, 0, 1],
  ![2, 0, 0, 1, 1, 2, 0, 1],
  ![0, 2, 0, 0, 2, 2, 0, 1],
  ![0, 0, 1, 0, 2, 2, 0, 1],
  ![0, 0, 2, 0, 2, 2, 0, 1],
  ![1, 0, 0, 1, 2, 2, 0, 1],
  ![2, 0, 0, 1, 2, 2, 0, 1]
]

private def block29 : List CapPoint := [
  ![1, 2, 0, 0, 0, 0, 1, 1],
  ![2, 2, 0, 0, 0, 0, 1, 1],
  ![1, 0, 2, 0, 0, 0, 1, 1],
  ![2, 0, 2, 0, 0, 0, 1, 1],
  ![1, 0, 0, 1, 0, 0, 1, 1],
  ![2, 0, 0, 1, 0, 0, 1, 1],
  ![1, 0, 0, 2, 0, 0, 1, 1],
  ![2, 0, 0, 2, 0, 0, 1, 1]
]

private def block30 : List CapPoint := [
  ![0, 2, 0, 0, 1, 0, 1, 1],
  ![0, 0, 2, 0, 1, 0, 1, 1],
  ![0, 2, 0, 0, 2, 0, 1, 1],
  ![0, 0, 2, 0, 2, 0, 1, 1],
  ![1, 0, 0, 0, 0, 1, 1, 1],
  ![2, 0, 0, 0, 0, 1, 1, 1],
  ![0, 2, 0, 1, 0, 1, 1, 1],
  ![0, 0, 2, 1, 0, 1, 1, 1]
]

private def block31 : List CapPoint := [
  ![0, 2, 0, 2, 0, 1, 1, 1],
  ![0, 0, 2, 2, 0, 1, 1, 1],
  ![1, 1, 1, 1, 1, 1, 1, 1],
  ![2, 1, 1, 1, 1, 1, 1, 1],
  ![1, 2, 1, 1, 1, 1, 1, 1],
  ![2, 2, 1, 1, 1, 1, 1, 1],
  ![1, 1, 2, 1, 1, 1, 1, 1],
  ![2, 1, 2, 1, 1, 1, 1, 1]
]

private def block32 : List CapPoint := [
  ![1, 1, 1, 2, 1, 1, 1, 1],
  ![2, 1, 1, 2, 1, 1, 1, 1],
  ![1, 1, 1, 1, 2, 1, 1, 1],
  ![2, 1, 1, 1, 2, 1, 1, 1],
  ![1, 2, 1, 1, 2, 1, 1, 1],
  ![2, 2, 1, 1, 2, 1, 1, 1],
  ![1, 1, 2, 1, 2, 1, 1, 1],
  ![2, 1, 2, 1, 2, 1, 1, 1]
]

private def block33 : List CapPoint := [
  ![1, 1, 1, 2, 2, 1, 1, 1],
  ![2, 1, 1, 2, 2, 1, 1, 1],
  ![1, 0, 0, 0, 0, 2, 1, 1],
  ![2, 0, 0, 0, 0, 2, 1, 1],
  ![0, 2, 0, 1, 0, 2, 1, 1],
  ![0, 0, 2, 1, 0, 2, 1, 1],
  ![0, 2, 0, 2, 0, 2, 1, 1],
  ![0, 0, 2, 2, 0, 2, 1, 1]
]

private def block34 : List CapPoint := [
  ![1, 1, 1, 1, 1, 2, 1, 1],
  ![2, 1, 1, 1, 1, 2, 1, 1],
  ![1, 1, 1, 2, 1, 2, 1, 1],
  ![2, 1, 1, 2, 1, 2, 1, 1],
  ![1, 2, 1, 2, 1, 2, 1, 1],
  ![2, 2, 1, 2, 1, 2, 1, 1],
  ![1, 1, 2, 2, 1, 2, 1, 1],
  ![2, 1, 2, 2, 1, 2, 1, 1]
]

private def block35 : List CapPoint := [
  ![1, 1, 1, 1, 2, 2, 1, 1],
  ![2, 1, 1, 1, 2, 2, 1, 1],
  ![1, 1, 1, 2, 2, 2, 1, 1],
  ![2, 1, 1, 2, 2, 2, 1, 1],
  ![1, 2, 1, 2, 2, 2, 1, 1],
  ![2, 2, 1, 2, 2, 2, 1, 1],
  ![1, 1, 2, 2, 2, 2, 1, 1],
  ![2, 1, 2, 2, 2, 2, 1, 1]
]

private def block36 : List CapPoint := [
  ![1, 2, 0, 0, 0, 0, 2, 1],
  ![2, 2, 0, 0, 0, 0, 2, 1],
  ![1, 0, 1, 0, 0, 0, 2, 1],
  ![2, 0, 1, 0, 0, 0, 2, 1],
  ![1, 0, 0, 1, 0, 0, 2, 1],
  ![2, 0, 0, 1, 0, 0, 2, 1],
  ![1, 0, 0, 2, 0, 0, 2, 1],
  ![2, 0, 0, 2, 0, 0, 2, 1]
]

private def block37 : List CapPoint := [
  ![0, 2, 0, 0, 1, 0, 2, 1],
  ![0, 0, 1, 0, 1, 0, 2, 1],
  ![0, 2, 0, 0, 2, 0, 2, 1],
  ![0, 0, 1, 0, 2, 0, 2, 1],
  ![1, 0, 0, 0, 0, 1, 2, 1],
  ![2, 0, 0, 0, 0, 1, 2, 1],
  ![0, 2, 0, 1, 0, 1, 2, 1],
  ![0, 0, 1, 1, 0, 1, 2, 1]
]

private def block38 : List CapPoint := [
  ![0, 2, 0, 2, 0, 1, 2, 1],
  ![0, 0, 1, 2, 0, 1, 2, 1],
  ![1, 1, 1, 1, 1, 1, 2, 1],
  ![2, 1, 1, 1, 1, 1, 2, 1],
  ![1, 1, 2, 1, 1, 1, 2, 1],
  ![2, 1, 2, 1, 1, 1, 2, 1],
  ![1, 2, 2, 1, 1, 1, 2, 1],
  ![2, 2, 2, 1, 1, 1, 2, 1]
]

private def block39 : List CapPoint := [
  ![1, 1, 2, 2, 1, 1, 2, 1],
  ![2, 1, 2, 2, 1, 1, 2, 1],
  ![1, 1, 1, 1, 2, 1, 2, 1],
  ![2, 1, 1, 1, 2, 1, 2, 1],
  ![1, 1, 2, 1, 2, 1, 2, 1],
  ![2, 1, 2, 1, 2, 1, 2, 1],
  ![1, 2, 2, 1, 2, 1, 2, 1],
  ![2, 2, 2, 1, 2, 1, 2, 1]
]

private def block40 : List CapPoint := [
  ![1, 1, 2, 2, 2, 1, 2, 1],
  ![2, 1, 2, 2, 2, 1, 2, 1],
  ![1, 0, 0, 0, 0, 2, 2, 1],
  ![2, 0, 0, 0, 0, 2, 2, 1],
  ![0, 2, 0, 1, 0, 2, 2, 1],
  ![0, 0, 1, 1, 0, 2, 2, 1],
  ![0, 2, 0, 2, 0, 2, 2, 1],
  ![0, 0, 1, 2, 0, 2, 2, 1]
]

private def block41 : List CapPoint := [
  ![1, 1, 2, 1, 1, 2, 2, 1],
  ![2, 1, 2, 1, 1, 2, 2, 1],
  ![1, 1, 1, 2, 1, 2, 2, 1],
  ![2, 1, 1, 2, 1, 2, 2, 1],
  ![1, 1, 2, 2, 1, 2, 2, 1],
  ![2, 1, 2, 2, 1, 2, 2, 1],
  ![1, 2, 2, 2, 1, 2, 2, 1],
  ![2, 2, 2, 2, 1, 2, 2, 1]
]

private def block42 : List CapPoint := [
  ![1, 1, 2, 1, 2, 2, 2, 1],
  ![2, 1, 2, 1, 2, 2, 2, 1],
  ![1, 1, 1, 2, 2, 2, 2, 1],
  ![2, 1, 1, 2, 2, 2, 2, 1],
  ![1, 1, 2, 2, 2, 2, 2, 1],
  ![2, 1, 2, 2, 2, 2, 2, 1],
  ![1, 2, 2, 2, 2, 2, 2, 1],
  ![2, 2, 2, 2, 2, 2, 2, 1]
]

private def block43 : List CapPoint := [
  ![1, 1, 1, 0, 0, 0, 0, 2],
  ![2, 1, 1, 0, 0, 0, 0, 2],
  ![1, 1, 2, 0, 0, 0, 0, 2],
  ![2, 1, 2, 0, 0, 0, 0, 2],
  ![1, 1, 0, 1, 0, 0, 0, 2],
  ![2, 1, 0, 1, 0, 0, 0, 2],
  ![1, 1, 0, 2, 0, 0, 0, 2],
  ![2, 1, 0, 2, 0, 0, 0, 2]
]

private def block44 : List CapPoint := [
  ![0, 1, 1, 0, 1, 0, 0, 2],
  ![0, 1, 2, 0, 1, 0, 0, 2],
  ![0, 1, 0, 1, 1, 0, 0, 2],
  ![0, 0, 1, 1, 1, 0, 0, 2],
  ![0, 0, 2, 1, 1, 0, 0, 2],
  ![0, 1, 0, 2, 1, 0, 0, 2],
  ![0, 0, 1, 2, 1, 0, 0, 2],
  ![0, 0, 2, 2, 1, 0, 0, 2]
]

private def block45 : List CapPoint := [
  ![0, 1, 1, 0, 2, 0, 0, 2],
  ![0, 1, 2, 0, 2, 0, 0, 2],
  ![0, 1, 0, 1, 2, 0, 0, 2],
  ![0, 0, 1, 1, 2, 0, 0, 2],
  ![0, 0, 2, 1, 2, 0, 0, 2],
  ![0, 1, 0, 2, 2, 0, 0, 2],
  ![0, 0, 1, 2, 2, 0, 0, 2],
  ![0, 0, 2, 2, 2, 0, 0, 2]
]

private def block46 : List CapPoint := [
  ![1, 1, 0, 0, 0, 1, 0, 2],
  ![2, 1, 0, 0, 0, 1, 0, 2],
  ![0, 1, 1, 1, 0, 1, 0, 2],
  ![0, 1, 2, 1, 0, 1, 0, 2],
  ![0, 1, 1, 2, 0, 1, 0, 2],
  ![0, 1, 2, 2, 0, 1, 0, 2],
  ![0, 1, 0, 0, 1, 1, 0, 2],
  ![0, 0, 1, 0, 1, 1, 0, 2]
]

private def block47 : List CapPoint := [
  ![0, 0, 2, 0, 1, 1, 0, 2],
  ![1, 0, 0, 2, 1, 1, 0, 2],
  ![2, 0, 0, 2, 1, 1, 0, 2],
  ![0, 1, 0, 0, 2, 1, 0, 2],
  ![0, 0, 1, 0, 2, 1, 0, 2],
  ![0, 0, 2, 0, 2, 1, 0, 2],
  ![1, 0, 0, 2, 2, 1, 0, 2],
  ![2, 0, 0, 2, 2, 1, 0, 2]
]

private def block48 : List CapPoint := [
  ![1, 1, 0, 0, 0, 2, 0, 2],
  ![2, 1, 0, 0, 0, 2, 0, 2],
  ![0, 1, 1, 1, 0, 2, 0, 2],
  ![0, 1, 2, 1, 0, 2, 0, 2],
  ![0, 1, 1, 2, 0, 2, 0, 2],
  ![0, 1, 2, 2, 0, 2, 0, 2],
  ![0, 1, 0, 0, 1, 2, 0, 2],
  ![0, 0, 1, 0, 1, 2, 0, 2]
]

private def block49 : List CapPoint := [
  ![0, 0, 2, 0, 1, 2, 0, 2],
  ![1, 0, 0, 1, 1, 2, 0, 2],
  ![2, 0, 0, 1, 1, 2, 0, 2],
  ![0, 1, 0, 0, 2, 2, 0, 2],
  ![0, 0, 1, 0, 2, 2, 0, 2],
  ![0, 0, 2, 0, 2, 2, 0, 2],
  ![1, 0, 0, 1, 2, 2, 0, 2],
  ![2, 0, 0, 1, 2, 2, 0, 2]
]

private def block50 : List CapPoint := [
  ![1, 1, 0, 0, 0, 0, 1, 2],
  ![2, 1, 0, 0, 0, 0, 1, 2],
  ![1, 0, 2, 0, 0, 0, 1, 2],
  ![2, 0, 2, 0, 0, 0, 1, 2],
  ![1, 0, 0, 1, 0, 0, 1, 2],
  ![2, 0, 0, 1, 0, 0, 1, 2],
  ![1, 0, 0, 2, 0, 0, 1, 2],
  ![2, 0, 0, 2, 0, 0, 1, 2]
]

private def block51 : List CapPoint := [
  ![0, 1, 0, 0, 1, 0, 1, 2],
  ![0, 0, 2, 0, 1, 0, 1, 2],
  ![0, 1, 0, 0, 2, 0, 1, 2],
  ![0, 0, 2, 0, 2, 0, 1, 2],
  ![1, 0, 0, 0, 0, 1, 1, 2],
  ![2, 0, 0, 0, 0, 1, 1, 2],
  ![0, 1, 0, 1, 0, 1, 1, 2],
  ![0, 0, 2, 1, 0, 1, 1, 2]
]

private def block52 : List CapPoint := [
  ![0, 1, 0, 2, 0, 1, 1, 2],
  ![0, 0, 2, 2, 0, 1, 1, 2],
  ![1, 1, 1, 1, 1, 1, 1, 2],
  ![2, 1, 1, 1, 1, 1, 1, 2],
  ![1, 2, 1, 1, 1, 1, 1, 2],
  ![2, 2, 1, 1, 1, 1, 1, 2],
  ![1, 2, 2, 1, 1, 1, 1, 2],
  ![2, 2, 2, 1, 1, 1, 1, 2]
]

private def block53 : List CapPoint := [
  ![1, 2, 1, 2, 1, 1, 1, 2],
  ![2, 2, 1, 2, 1, 1, 1, 2],
  ![1, 1, 1, 1, 2, 1, 1, 2],
  ![2, 1, 1, 1, 2, 1, 1, 2],
  ![1, 2, 1, 1, 2, 1, 1, 2],
  ![2, 2, 1, 1, 2, 1, 1, 2],
  ![1, 2, 2, 1, 2, 1, 1, 2],
  ![2, 2, 2, 1, 2, 1, 1, 2]
]

private def block54 : List CapPoint := [
  ![1, 2, 1, 2, 2, 1, 1, 2],
  ![2, 2, 1, 2, 2, 1, 1, 2],
  ![1, 0, 0, 0, 0, 2, 1, 2],
  ![2, 0, 0, 0, 0, 2, 1, 2],
  ![0, 1, 0, 1, 0, 2, 1, 2],
  ![0, 0, 2, 1, 0, 2, 1, 2],
  ![0, 1, 0, 2, 0, 2, 1, 2],
  ![0, 0, 2, 2, 0, 2, 1, 2]
]

private def block55 : List CapPoint := [
  ![1, 2, 1, 1, 1, 2, 1, 2],
  ![2, 2, 1, 1, 1, 2, 1, 2],
  ![1, 1, 1, 2, 1, 2, 1, 2],
  ![2, 1, 1, 2, 1, 2, 1, 2],
  ![1, 2, 1, 2, 1, 2, 1, 2],
  ![2, 2, 1, 2, 1, 2, 1, 2],
  ![1, 2, 2, 2, 1, 2, 1, 2],
  ![2, 2, 2, 2, 1, 2, 1, 2]
]

private def block56 : List CapPoint := [
  ![1, 2, 1, 1, 2, 2, 1, 2],
  ![2, 2, 1, 1, 2, 2, 1, 2],
  ![1, 1, 1, 2, 2, 2, 1, 2],
  ![2, 1, 1, 2, 2, 2, 1, 2],
  ![1, 2, 1, 2, 2, 2, 1, 2],
  ![2, 2, 1, 2, 2, 2, 1, 2],
  ![1, 2, 2, 2, 2, 2, 1, 2],
  ![2, 2, 2, 2, 2, 2, 1, 2]
]

private def block57 : List CapPoint := [
  ![1, 1, 0, 0, 0, 0, 2, 2],
  ![2, 1, 0, 0, 0, 0, 2, 2],
  ![1, 0, 1, 0, 0, 0, 2, 2],
  ![2, 0, 1, 0, 0, 0, 2, 2],
  ![1, 0, 0, 1, 0, 0, 2, 2],
  ![2, 0, 0, 1, 0, 0, 2, 2],
  ![1, 0, 0, 2, 0, 0, 2, 2],
  ![2, 0, 0, 2, 0, 0, 2, 2]
]

private def block58 : List CapPoint := [
  ![0, 1, 0, 0, 1, 0, 2, 2],
  ![0, 0, 1, 0, 1, 0, 2, 2],
  ![0, 1, 0, 0, 2, 0, 2, 2],
  ![0, 0, 1, 0, 2, 0, 2, 2],
  ![1, 0, 0, 0, 0, 1, 2, 2],
  ![2, 0, 0, 0, 0, 1, 2, 2],
  ![0, 1, 0, 1, 0, 1, 2, 2],
  ![0, 0, 1, 1, 0, 1, 2, 2]
]

private def block59 : List CapPoint := [
  ![0, 1, 0, 2, 0, 1, 2, 2],
  ![0, 0, 1, 2, 0, 1, 2, 2],
  ![1, 2, 1, 1, 1, 1, 2, 2],
  ![2, 2, 1, 1, 1, 1, 2, 2],
  ![1, 1, 2, 1, 1, 1, 2, 2],
  ![2, 1, 2, 1, 1, 1, 2, 2],
  ![1, 2, 2, 1, 1, 1, 2, 2],
  ![2, 2, 2, 1, 1, 1, 2, 2]
]

private def block60 : List CapPoint := [
  ![1, 2, 2, 2, 1, 1, 2, 2],
  ![2, 2, 2, 2, 1, 1, 2, 2],
  ![1, 2, 1, 1, 2, 1, 2, 2],
  ![2, 2, 1, 1, 2, 1, 2, 2],
  ![1, 1, 2, 1, 2, 1, 2, 2],
  ![2, 1, 2, 1, 2, 1, 2, 2],
  ![1, 2, 2, 1, 2, 1, 2, 2],
  ![2, 2, 2, 1, 2, 1, 2, 2]
]

private def block61 : List CapPoint := [
  ![1, 2, 2, 2, 2, 1, 2, 2],
  ![2, 2, 2, 2, 2, 1, 2, 2],
  ![1, 0, 0, 0, 0, 2, 2, 2],
  ![2, 0, 0, 0, 0, 2, 2, 2],
  ![0, 1, 0, 1, 0, 2, 2, 2],
  ![0, 0, 1, 1, 0, 2, 2, 2],
  ![0, 1, 0, 2, 0, 2, 2, 2],
  ![0, 0, 1, 2, 0, 2, 2, 2]
]

private def block62 : List CapPoint := [
  ![1, 2, 2, 1, 1, 2, 2, 2],
  ![2, 2, 2, 1, 1, 2, 2, 2],
  ![1, 2, 1, 2, 1, 2, 2, 2],
  ![2, 2, 1, 2, 1, 2, 2, 2],
  ![1, 1, 2, 2, 1, 2, 2, 2],
  ![2, 1, 2, 2, 1, 2, 2, 2],
  ![1, 2, 2, 2, 1, 2, 2, 2],
  ![2, 2, 2, 2, 1, 2, 2, 2]
]

private def block63 : List CapPoint := [
  ![1, 2, 2, 1, 2, 2, 2, 2],
  ![2, 2, 2, 1, 2, 2, 2, 2],
  ![1, 2, 1, 2, 2, 2, 2, 2],
  ![2, 2, 1, 2, 2, 2, 2, 2],
  ![1, 1, 2, 2, 2, 2, 2, 2],
  ![2, 1, 2, 2, 2, 2, 2, 2],
  ![1, 2, 2, 2, 2, 2, 2, 2],
  ![2, 2, 2, 2, 2, 2, 2, 2]
]

private def capPoints : List CapPoint := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45 ++ block46 ++ block47 ++ block48 ++ block49 ++ block50 ++ block51 ++ block52 ++ block53 ++ block54 ++ block55 ++ block56 ++ block57 ++ block58 ++ block59 ++ block60 ++ block61 ++ block62 ++ block63

private def codes0 : List ℕ := [40, 41, 43, 44, 49, 50, 52, 53]
private theorem codeMap0 : block0.map capIndex = codes0 := rfl
private def codes1 : List ℕ := [67, 68, 70, 71, 76, 77, 79, 80]
private theorem codeMap1 : block1.map capIndex = codes1 := rfl
private def codes2 : List ℕ := [256, 257, 259, 260, 265, 266, 268, 269]
private theorem codeMap2 : block2.map capIndex = codes2 := rfl
private def codes3 : List ℕ := [382, 383, 385, 386, 388, 389, 397, 398]
private theorem codeMap3 : block3.map capIndex = codes3 := rfl
private def codes4 : List ℕ := [463, 464, 466, 467, 469, 470, 478, 479]
private theorem codeMap4 : block4.map capIndex = codes4 := rfl
private def codes5 : List ℕ := [499, 500, 502, 503, 508, 509, 511, 512]
private theorem codeMap5 : block5.map capIndex = codes5 := rfl
private def codes6 : List ℕ := [598, 599, 601, 602, 604, 605, 613, 614]
private theorem codeMap6 : block6.map capIndex = codes6 := rfl
private def codes7 : List ℕ := [679, 680, 682, 683, 685, 686, 694, 695]
private theorem codeMap7 : block7.map capIndex = codes7 := rfl
private def codes8 : List ℕ := [751, 752, 754, 755, 775, 776, 802, 803]
private theorem codeMap8 : block8.map capIndex = codes8 := rfl
private def codes9 : List ℕ := [831, 834, 840, 843, 855, 867, 870, 882]
private theorem codeMap9 : block9.map capIndex = codes9 := rfl
private def codes10 : List ℕ := [912, 915, 921, 924, 936, 948, 951, 963]
private theorem codeMap10 : block10.map capIndex = codes10 := rfl
private def codes11 : List ℕ := [991, 992, 1020, 1023, 1047, 1050, 1056, 1059]
private theorem codeMap11 : block11.map capIndex = codes11 := rfl
private def codes12 : List ℕ := [1071, 1108, 1109, 1137, 1140, 1152, 1189, 1190]
private theorem codeMap12 : block12.map capIndex = codes12 := rfl
private def codes13 : List ℕ := [1234, 1235, 1263, 1266, 1290, 1293, 1299, 1302]
private theorem codeMap13 : block13.map capIndex = codes13 := rfl
private def codes14 : List ℕ := [1314, 1324, 1325, 1380, 1383, 1395, 1405, 1406]
private theorem codeMap14 : block14.map capIndex = codes14 := rfl
private def codes15 : List ℕ := [1471, 1472, 1474, 1475, 1495, 1496, 1522, 1523]
private theorem codeMap15 : block15.map capIndex = codes15 := rfl
private def codes16 : List ℕ := [1551, 1554, 1569, 1572, 1575, 1596, 1599, 1602]
private theorem codeMap16 : block16.map capIndex = codes16 := rfl
private def codes17 : List ℕ := [1632, 1635, 1650, 1653, 1656, 1677, 1680, 1683]
private theorem codeMap17 : block17.map capIndex = codes17 := rfl
private def codes18 : List ℕ := [1711, 1712, 1740, 1743, 1767, 1770, 1785, 1788]
private theorem codeMap18 : block18.map capIndex = codes18 := rfl
private def codes19 : List ℕ := [1791, 1837, 1838, 1866, 1869, 1872, 1918, 1919]
private theorem codeMap19 : block19.map capIndex = codes19 := rfl
private def codes20 : List ℕ := [1954, 1955, 1983, 1986, 2010, 2013, 2028, 2031]
private theorem codeMap20 : block20.map capIndex = codes20 := rfl
private def codes21 : List ℕ := [2034, 2053, 2054, 2109, 2112, 2115, 2134, 2135]
private theorem codeMap21 : block21.map capIndex = codes21 := rfl
private def codes22 : List ℕ := [2203, 2204, 2212, 2213, 2221, 2222, 2248, 2249]
private theorem codeMap22 : block22.map capIndex = codes22 := rfl
private def codes23 : List ℕ := [2283, 2292, 2301, 2304, 2313, 2328, 2331, 2340]
private theorem codeMap23 : block23.map capIndex = codes23 := rfl
private def codes24 : List ℕ := [2364, 2373, 2382, 2385, 2394, 2409, 2412, 2421]
private theorem codeMap24 : block24.map capIndex = codes24 := rfl
private def codes25 : List ℕ := [2437, 2438, 2472, 2481, 2499, 2508, 2517, 2520]
private theorem codeMap25 : block25.map capIndex = codes25 := rfl
private def codes26 : List ℕ := [2529, 2566, 2567, 2598, 2601, 2610, 2647, 2648]
private theorem codeMap26 : block26.map capIndex = codes26 := rfl
private def codes27 : List ℕ := [2680, 2681, 2715, 2724, 2742, 2751, 2760, 2763]
private theorem codeMap27 : block27.map capIndex = codes27 := rfl
private def codes28 : List ℕ := [2772, 2782, 2783, 2841, 2844, 2853, 2863, 2864]
private theorem codeMap28 : block28.map capIndex = codes28 := rfl
private def codes29 : List ℕ := [2923, 2924, 2935, 2936, 2944, 2945, 2971, 2972]
private theorem codeMap29 : block29.map capIndex = codes29 := rfl
private def codes30 : List ℕ := [3003, 3015, 3084, 3096, 3160, 3161, 3192, 3204]
private theorem codeMap30 : block30.map capIndex = codes30 := rfl
private def codes31 : List ℕ := [3219, 3231, 3280, 3281, 3283, 3284, 3289, 3290]
private theorem codeMap31 : block31.map capIndex = codes31 := rfl
private def codes32 : List ℕ := [3307, 3308, 3361, 3362, 3364, 3365, 3370, 3371]
private theorem codeMap32 : block32.map capIndex = codes32 := rfl
private def codes33 : List ℕ := [3388, 3389, 3403, 3404, 3435, 3447, 3462, 3474]
private theorem codeMap33 : block33.map capIndex = codes33 := rfl
private def codes34 : List ℕ := [3523, 3524, 3550, 3551, 3553, 3554, 3559, 3560]
private theorem codeMap34 : block34.map capIndex = codes34 := rfl
private def codes35 : List ℕ := [3604, 3605, 3631, 3632, 3634, 3635, 3640, 3641]
private theorem codeMap35 : block35.map capIndex = codes35 := rfl
private def codes36 : List ℕ := [3652, 3653, 3655, 3656, 3673, 3674, 3700, 3701]
private theorem codeMap36 : block36.map capIndex = codes36 := rfl
private def codes37 : List ℕ := [3732, 3735, 3813, 3816, 3889, 3890, 3921, 3924]
private theorem codeMap37 : block37.map capIndex = codes37 := rfl
private def codes38 : List ℕ := [3948, 3951, 4009, 4010, 4018, 4019, 4021, 4022]
private theorem codeMap38 : block38.map capIndex = codes38 := rfl
private def codes39 : List ℕ := [4045, 4046, 4090, 4091, 4099, 4100, 4102, 4103]
private theorem codeMap39 : block39.map capIndex = codes39 := rfl
private def codes40 : List ℕ := [4126, 4127, 4132, 4133, 4164, 4167, 4191, 4194]
private theorem codeMap40 : block40.map capIndex = codes40 := rfl
private def codes41 : List ℕ := [4261, 4262, 4279, 4280, 4288, 4289, 4291, 4292]
private theorem codeMap41 : block41.map capIndex = codes41 := rfl
private def codes42 : List ℕ := [4342, 4343, 4360, 4361, 4369, 4370, 4372, 4373]
private theorem codeMap42 : block42.map capIndex = codes42 := rfl
private def codes43 : List ℕ := [4387, 4388, 4396, 4397, 4405, 4406, 4432, 4433]
private theorem codeMap43 : block43.map capIndex = codes43 := rfl
private def codes44 : List ℕ := [4467, 4476, 4485, 4491, 4500, 4512, 4518, 4527]
private theorem codeMap44 : block44.map capIndex = codes44 := rfl
private def codes45 : List ℕ := [4548, 4557, 4566, 4572, 4581, 4593, 4599, 4608]
private theorem codeMap45 : block45.map capIndex = codes45 := rfl
private def codes46 : List ℕ := [4621, 4622, 4656, 4665, 4683, 4692, 4701, 4707]
private theorem codeMap46 : block46.map capIndex = codes46 := rfl
private def codes47 : List ℕ := [4716, 4753, 4754, 4782, 4788, 4797, 4834, 4835]
private theorem codeMap47 : block47.map capIndex = codes47 := rfl
private def codes48 : List ℕ := [4864, 4865, 4899, 4908, 4926, 4935, 4944, 4950]
private theorem codeMap48 : block48.map capIndex = codes48 := rfl
private def codes49 : List ℕ := [4959, 4969, 4970, 5025, 5031, 5040, 5050, 5051]
private theorem codeMap49 : block49.map capIndex = codes49 := rfl
private def codes50 : List ℕ := [5107, 5108, 5122, 5123, 5131, 5132, 5158, 5159]
private theorem codeMap50 : block50.map capIndex = codes50 := rfl
private def codes51 : List ℕ := [5187, 5202, 5268, 5283, 5347, 5348, 5376, 5391]
private theorem codeMap51 : block51.map capIndex = codes51 := rfl
private def codes52 : List ℕ := [5403, 5418, 5467, 5468, 5470, 5471, 5479, 5480]
private theorem codeMap52 : block52.map capIndex = codes52 := rfl
private def codes53 : List ℕ := [5497, 5498, 5548, 5549, 5551, 5552, 5560, 5561]
private theorem codeMap53 : block53.map capIndex = codes53 := rfl
private def codes54 : List ℕ := [5578, 5579, 5590, 5591, 5619, 5634, 5646, 5661]
private theorem codeMap54 : block54.map capIndex = codes54 := rfl
private def codes55 : List ℕ := [5713, 5714, 5737, 5738, 5740, 5741, 5749, 5750]
private theorem codeMap55 : block55.map capIndex = codes55 := rfl
private def codes56 : List ℕ := [5794, 5795, 5818, 5819, 5821, 5822, 5830, 5831]
private theorem codeMap56 : block56.map capIndex = codes56 := rfl
private def codes57 : List ℕ := [5836, 5837, 5842, 5843, 5860, 5861, 5887, 5888]
private theorem codeMap57 : block57.map capIndex = codes57 := rfl
private def codes58 : List ℕ := [5916, 5922, 5997, 6003, 6076, 6077, 6105, 6111]
private theorem codeMap58 : block58.map capIndex = codes58 := rfl
private def codes59 : List ℕ := [6132, 6138, 6199, 6200, 6205, 6206, 6208, 6209]
private theorem codeMap59 : block59.map capIndex = codes59 := rfl
private def codes60 : List ℕ := [6235, 6236, 6280, 6281, 6286, 6287, 6289, 6290]
private theorem codeMap60 : block60.map capIndex = codes60 := rfl
private def codes61 : List ℕ := [6316, 6317, 6319, 6320, 6348, 6354, 6375, 6381]
private theorem codeMap61 : block61.map capIndex = codes61 := rfl
private def codes62 : List ℕ := [6451, 6452, 6469, 6470, 6475, 6476, 6478, 6479]
private theorem codeMap62 : block62.map capIndex = codes62 := rfl
private def codes63 : List ℕ := [6532, 6533, 6550, 6551, 6556, 6557, 6559, 6560]
private theorem codeMap63 : block63.map capIndex = codes63 := rfl

private def allCodes : List ℕ := codes0 ++ codes1 ++ codes2 ++ codes3 ++ codes4 ++ codes5 ++ codes6 ++ codes7 ++ codes8 ++ codes9 ++ codes10 ++ codes11 ++ codes12 ++ codes13 ++ codes14 ++ codes15 ++ codes16 ++ codes17 ++ codes18 ++ codes19 ++ codes20 ++ codes21 ++ codes22 ++ codes23 ++ codes24 ++ codes25 ++ codes26 ++ codes27 ++ codes28 ++ codes29 ++ codes30 ++ codes31 ++ codes32 ++ codes33 ++ codes34 ++ codes35 ++ codes36 ++ codes37 ++ codes38 ++ codes39 ++ codes40 ++ codes41 ++ codes42 ++ codes43 ++ codes44 ++ codes45 ++ codes46 ++ codes47 ++ codes48 ++ codes49 ++ codes50 ++ codes51 ++ codes52 ++ codes53 ++ codes54 ++ codes55 ++ codes56 ++ codes57 ++ codes58 ++ codes59 ++ codes60 ++ codes61 ++ codes62 ++ codes63
private theorem allCodes_eq : capPoints.map capIndex = allCodes := by
  simp only [capPoints, allCodes, List.map_append, codeMap0, codeMap1, codeMap2, codeMap3, codeMap4, codeMap5, codeMap6, codeMap7, codeMap8, codeMap9, codeMap10, codeMap11, codeMap12, codeMap13, codeMap14, codeMap15, codeMap16, codeMap17, codeMap18, codeMap19, codeMap20, codeMap21, codeMap22, codeMap23, codeMap24, codeMap25, codeMap26, codeMap27, codeMap28, codeMap29, codeMap30, codeMap31, codeMap32, codeMap33, codeMap34, codeMap35, codeMap36, codeMap37, codeMap38, codeMap39, codeMap40, codeMap41, codeMap42, codeMap43, codeMap44, codeMap45, codeMap46, codeMap47, codeMap48, codeMap49, codeMap50, codeMap51, codeMap52, codeMap53, codeMap54, codeMap55, codeMap56, codeMap57, codeMap58, codeMap59, codeMap60, codeMap61, codeMap62, codeMap63]

private def capPair (x y : ℕ) : Bool :=
  decide (y < x) || (!(capBitmap.testBit (thirdCode 8 x y)) || decide (x = y))

private def checkBlock (l : List ℕ) : Bool :=
  l.all fun x => allCodes.all fun y => capPair x y

private theorem checked_0 : checkBlock codes0 = true := rfl
private theorem checked_1 : checkBlock codes1 = true := rfl
private theorem checked_2 : checkBlock codes2 = true := rfl
private theorem checked_3 : checkBlock codes3 = true := rfl
private theorem checked_4 : checkBlock codes4 = true := rfl
private theorem checked_5 : checkBlock codes5 = true := rfl
private theorem checked_6 : checkBlock codes6 = true := rfl
private theorem checked_7 : checkBlock codes7 = true := rfl
private theorem checked_8 : checkBlock codes8 = true := rfl
private theorem checked_9 : checkBlock codes9 = true := rfl
private theorem checked_10 : checkBlock codes10 = true := rfl
private theorem checked_11 : checkBlock codes11 = true := rfl
private theorem checked_12 : checkBlock codes12 = true := rfl
private theorem checked_13 : checkBlock codes13 = true := rfl
private theorem checked_14 : checkBlock codes14 = true := rfl
private theorem checked_15 : checkBlock codes15 = true := rfl
private theorem checked_16 : checkBlock codes16 = true := rfl
private theorem checked_17 : checkBlock codes17 = true := rfl
private theorem checked_18 : checkBlock codes18 = true := rfl
private theorem checked_19 : checkBlock codes19 = true := rfl
private theorem checked_20 : checkBlock codes20 = true := rfl
private theorem checked_21 : checkBlock codes21 = true := rfl
private theorem checked_22 : checkBlock codes22 = true := rfl
private theorem checked_23 : checkBlock codes23 = true := rfl
private theorem checked_24 : checkBlock codes24 = true := rfl
private theorem checked_25 : checkBlock codes25 = true := rfl
private theorem checked_26 : checkBlock codes26 = true := rfl
private theorem checked_27 : checkBlock codes27 = true := rfl
private theorem checked_28 : checkBlock codes28 = true := rfl
private theorem checked_29 : checkBlock codes29 = true := rfl
private theorem checked_30 : checkBlock codes30 = true := rfl
private theorem checked_31 : checkBlock codes31 = true := rfl
private theorem checked_32 : checkBlock codes32 = true := rfl
private theorem checked_33 : checkBlock codes33 = true := rfl
private theorem checked_34 : checkBlock codes34 = true := rfl
private theorem checked_35 : checkBlock codes35 = true := rfl
private theorem checked_36 : checkBlock codes36 = true := rfl
private theorem checked_37 : checkBlock codes37 = true := rfl
private theorem checked_38 : checkBlock codes38 = true := rfl
private theorem checked_39 : checkBlock codes39 = true := rfl
private theorem checked_40 : checkBlock codes40 = true := rfl
private theorem checked_41 : checkBlock codes41 = true := rfl
private theorem checked_42 : checkBlock codes42 = true := rfl
private theorem checked_43 : checkBlock codes43 = true := rfl
private theorem checked_44 : checkBlock codes44 = true := rfl
private theorem checked_45 : checkBlock codes45 = true := rfl
private theorem checked_46 : checkBlock codes46 = true := rfl
private theorem checked_47 : checkBlock codes47 = true := rfl
private theorem checked_48 : checkBlock codes48 = true := rfl
private theorem checked_49 : checkBlock codes49 = true := rfl
private theorem checked_50 : checkBlock codes50 = true := rfl
private theorem checked_51 : checkBlock codes51 = true := rfl
private theorem checked_52 : checkBlock codes52 = true := rfl
private theorem checked_53 : checkBlock codes53 = true := rfl
private theorem checked_54 : checkBlock codes54 = true := rfl
private theorem checked_55 : checkBlock codes55 = true := rfl
private theorem checked_56 : checkBlock codes56 = true := rfl
private theorem checked_57 : checkBlock codes57 = true := rfl
private theorem checked_58 : checkBlock codes58 = true := rfl
private theorem checked_59 : checkBlock codes59 = true := rfl
private theorem checked_60 : checkBlock codes60 = true := rfl
private theorem checked_61 : checkBlock codes61 = true := rfl
private theorem checked_62 : checkBlock codes62 = true := rfl
private theorem checked_63 : checkBlock codes63 = true := rfl

private theorem checkBlock_point (block : List ℕ) (h : checkBlock block = true)
    (x : ℕ) (hx : x ∈ block) : allCodes.all (capPair x) = true :=
  List.all_eq_true.mp h x hx

private theorem checkedPoint {x : ℕ} (hx : x ∈ allCodes) :
    allCodes.all (capPair x) = true := by
  have h : x ∈ codes0 ∨ x ∈ codes1 ∨ x ∈ codes2 ∨ x ∈ codes3 ∨ x ∈ codes4 ∨ x ∈ codes5 ∨ x ∈ codes6 ∨ x ∈ codes7 ∨ x ∈ codes8 ∨ x ∈ codes9 ∨ x ∈ codes10 ∨ x ∈ codes11 ∨ x ∈ codes12 ∨ x ∈ codes13 ∨ x ∈ codes14 ∨ x ∈ codes15 ∨ x ∈ codes16 ∨ x ∈ codes17 ∨ x ∈ codes18 ∨ x ∈ codes19 ∨ x ∈ codes20 ∨ x ∈ codes21 ∨ x ∈ codes22 ∨ x ∈ codes23 ∨ x ∈ codes24 ∨ x ∈ codes25 ∨ x ∈ codes26 ∨ x ∈ codes27 ∨ x ∈ codes28 ∨ x ∈ codes29 ∨ x ∈ codes30 ∨ x ∈ codes31 ∨ x ∈ codes32 ∨ x ∈ codes33 ∨ x ∈ codes34 ∨ x ∈ codes35 ∨ x ∈ codes36 ∨ x ∈ codes37 ∨ x ∈ codes38 ∨ x ∈ codes39 ∨ x ∈ codes40 ∨ x ∈ codes41 ∨ x ∈ codes42 ∨ x ∈ codes43 ∨ x ∈ codes44 ∨ x ∈ codes45 ∨ x ∈ codes46 ∨ x ∈ codes47 ∨ x ∈ codes48 ∨ x ∈ codes49 ∨ x ∈ codes50 ∨ x ∈ codes51 ∨ x ∈ codes52 ∨ x ∈ codes53 ∨ x ∈ codes54 ∨ x ∈ codes55 ∨ x ∈ codes56 ∨ x ∈ codes57 ∨ x ∈ codes58 ∨ x ∈ codes59 ∨ x ∈ codes60 ∨ x ∈ codes61 ∨ x ∈ codes62 ∨ x ∈ codes63 := by
    simpa only [allCodes, List.mem_append, or_assoc] using hx
  rcases h with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx
  · exact checkBlock_point codes0 checked_0 x hx
  · exact checkBlock_point codes1 checked_1 x hx
  · exact checkBlock_point codes2 checked_2 x hx
  · exact checkBlock_point codes3 checked_3 x hx
  · exact checkBlock_point codes4 checked_4 x hx
  · exact checkBlock_point codes5 checked_5 x hx
  · exact checkBlock_point codes6 checked_6 x hx
  · exact checkBlock_point codes7 checked_7 x hx
  · exact checkBlock_point codes8 checked_8 x hx
  · exact checkBlock_point codes9 checked_9 x hx
  · exact checkBlock_point codes10 checked_10 x hx
  · exact checkBlock_point codes11 checked_11 x hx
  · exact checkBlock_point codes12 checked_12 x hx
  · exact checkBlock_point codes13 checked_13 x hx
  · exact checkBlock_point codes14 checked_14 x hx
  · exact checkBlock_point codes15 checked_15 x hx
  · exact checkBlock_point codes16 checked_16 x hx
  · exact checkBlock_point codes17 checked_17 x hx
  · exact checkBlock_point codes18 checked_18 x hx
  · exact checkBlock_point codes19 checked_19 x hx
  · exact checkBlock_point codes20 checked_20 x hx
  · exact checkBlock_point codes21 checked_21 x hx
  · exact checkBlock_point codes22 checked_22 x hx
  · exact checkBlock_point codes23 checked_23 x hx
  · exact checkBlock_point codes24 checked_24 x hx
  · exact checkBlock_point codes25 checked_25 x hx
  · exact checkBlock_point codes26 checked_26 x hx
  · exact checkBlock_point codes27 checked_27 x hx
  · exact checkBlock_point codes28 checked_28 x hx
  · exact checkBlock_point codes29 checked_29 x hx
  · exact checkBlock_point codes30 checked_30 x hx
  · exact checkBlock_point codes31 checked_31 x hx
  · exact checkBlock_point codes32 checked_32 x hx
  · exact checkBlock_point codes33 checked_33 x hx
  · exact checkBlock_point codes34 checked_34 x hx
  · exact checkBlock_point codes35 checked_35 x hx
  · exact checkBlock_point codes36 checked_36 x hx
  · exact checkBlock_point codes37 checked_37 x hx
  · exact checkBlock_point codes38 checked_38 x hx
  · exact checkBlock_point codes39 checked_39 x hx
  · exact checkBlock_point codes40 checked_40 x hx
  · exact checkBlock_point codes41 checked_41 x hx
  · exact checkBlock_point codes42 checked_42 x hx
  · exact checkBlock_point codes43 checked_43 x hx
  · exact checkBlock_point codes44 checked_44 x hx
  · exact checkBlock_point codes45 checked_45 x hx
  · exact checkBlock_point codes46 checked_46 x hx
  · exact checkBlock_point codes47 checked_47 x hx
  · exact checkBlock_point codes48 checked_48 x hx
  · exact checkBlock_point codes49 checked_49 x hx
  · exact checkBlock_point codes50 checked_50 x hx
  · exact checkBlock_point codes51 checked_51 x hx
  · exact checkBlock_point codes52 checked_52 x hx
  · exact checkBlock_point codes53 checked_53 x hx
  · exact checkBlock_point codes54 checked_54 x hx
  · exact checkBlock_point codes55 checked_55 x hx
  · exact checkBlock_point codes56 checked_56 x hx
  · exact checkBlock_point codes57 checked_57 x hx
  · exact checkBlock_point codes58 checked_58 x hx
  · exact checkBlock_point codes59 checked_59 x hx
  · exact checkBlock_point codes60 checked_60 x hx
  · exact checkBlock_point codes61 checked_61 x hx
  · exact checkBlock_point codes62 checked_62 x hx
  · exact checkBlock_point codes63 checked_63 x hx

private theorem markedPoints : allCodes.all (fun x => capBitmap.testBit x) = true := rfl

private theorem orderedCodes : allCodes.IsChain (· < ·) :=
  of_decide_eq_true rfl

private theorem orderedCodes_nodup : allCodes.Nodup :=
  List.isChain_iff_pairwise.mp orderedCodes |>.imp (fun h => ne_of_lt h)

private theorem noDuplicates : capPoints.Nodup :=
  List.Nodup.of_map capIndex (allCodes_eq ▸ orderedCodes_nodup)

private theorem mapInjectiveOn {α β : Type*} (f : α → β) {l : List α} (nd : (l.map f).Nodup)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (he : f x = f y) : x = y := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons j l ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact False.elim (nd.1 (by rw [he]; exact List.mem_map.mpr ⟨_, hy, rfl⟩))
    · exact False.elim (nd.1 (by rw [← he]; exact List.mem_map.mpr ⟨_, hx, rfl⟩))
    · exact ih nd.2 hx hy

private theorem ourCap (x y z : CapPoint) (hx : x ∈ capPoints) (hy : y ∈ capPoints)
    (hz : z ∈ capPoints) (h : x + y + z = 0) : x = y ∧ y = z := by
  have hc (v : CapPoint) (hv : v ∈ capPoints) : capIndex v ∈ allCodes :=
    allCodes_eq ▸ List.mem_map.mpr ⟨v, hv, rfl⟩
  have he := List.all_eq_true.mp (checkedPoint (hc x hx)) _ (hc y hy)
  have hb := List.all_eq_true.mp markedPoints _ (hc z hz)
  have hsum : capIndex z = thirdCode 8 (capIndex x) (capIndex y) := by
    rw [eq_neg_of_add_eq_zero_right h]
    exact coord_third 8 x y
  have eqOfPair (a b : ℕ) (hab : a ≤ b) (hpair : capPair a b = true)
      (hthird : capIndex z = thirdCode 8 a b) : a = b := by
    unfold capPair at hpair
    simp only [← hthird, hb, Bool.not_true, Bool.false_or, Nat.not_lt_of_ge hab,
      decide_false] at hpair
    exact of_decide_eq_true hpair
  have hcodes : capIndex x = capIndex y := by
    rcases le_total (capIndex x) (capIndex y) with hle | hle
    · exact eqOfPair _ _ hle he hsum
    · have hrev := List.all_eq_true.mp (checkedPoint (hc y hy)) _ (hc x hx)
      rw [thirdCode_comm] at hsum
      exact (eqOfPair _ _ hle hrev hsum).symm
  have hxy := mapInjectiveOn capIndex (allCodes_eq ▸ orderedCodes_nodup) hx hy hcodes
  refine ⟨hxy, ?_⟩
  subst x
  funext i
  have hi := congrFun h i
  change y i + y i + z i = 0 at hi
  calc
    y i = (3 : ZMod 3) * y i - (y i + y i) := by ring
    _ = -(y i + y i) := by rw [show (3 : ZMod 3) = 0 by decide, zero_mul, zero_sub]
    _ = z i := (eq_neg_of_add_eq_zero_right hi).symm

theorem target_bound : target_pred (512) := by
  classical
  refine ⟨capPoints.toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup noDuplicates, show capPoints.length = 512 from rfl]
    exact le_rfl
  · intro x hx y hy z hz h
    exact ourCap x y z (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) (List.mem_toFinset.mp hz) h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
