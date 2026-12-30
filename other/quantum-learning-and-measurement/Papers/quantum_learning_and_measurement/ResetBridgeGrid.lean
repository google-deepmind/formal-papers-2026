/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.ResetBridgeFringe

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From linear one-copy programs to one preselected schedule

Only lengths appearing in the finite family are queried. Repeated
occurrences count separately in the squared path norm.
-/
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

open Archive Records

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y : Mat n} {M : ℕ} {L : Set (List ℕ)}
variable {Z : ℕ → Mat n}

/-- `onGrid` is given by `∀ l ∈ L, ∀ i ∈ l, ∃ (W : Fin 32 → Mat n) (j : Fin 32), phaseGrid V (mid
X Y) (Y-X) i W ∧ W j = Z i ∧ (∀ k, signal (Y-X) i (W k) ≤ signal (Y-X) i (Z i))`. -/
def onGrid (V : Submodule ℝ (Mat n)) (X Y : Mat n) (L : Set (List ℕ)) (Z : ℕ → Mat n) :
    Prop :=
  ∀ l ∈ L, ∀ i ∈ l, ∃ (W : Fin 32 → Mat n) (j : Fin 32),
    phaseGrid V (mid X Y) (Y-X) i W ∧ W j = Z i ∧
    (∀ k, signal (Y-X) i (W k) ≤ signal (Y-X) i (Z i))

/-- `gridSignal` is given by `signal (Y-X) i (Z i)`. -/
def gridSignal (X Y : Mat n) (Z : ℕ → Mat n) (i : ℕ) := signal (Y-X) i (Z i)

theorem choose_grid (hv : traceless V) (hx : proc V X) (hy : proc V Y) (L : Set (List ℕ)) :
    ∃ Z : ℕ → Mat n, onGrid V X Y L Z := by
  have hc := hx.mid hy
  choose W hw using fun i => grid_exists hv hc (Y-X) i
  choose j hj using fun i => grid_optimal hv hc (hw i)
  exact ⟨fun i => W i (j i),fun _ _ i _ => ⟨W i,j i,hw i,rfl,(hj i).2.1⟩⟩

theorem onGrid.bounds (hz : onGrid V X Y L Z) (hv : traceless V)
    (hx : proc V X) (hy : proc V Y) {l : List ℕ} (h : l ∈ L) {i : ℕ} (hi : i ∈ l) :
    Z i ∈ phaseSet V (mid X Y) i ∧
    63/64 * blockValue V (mid X Y) (Y-X) i ≤ gridSignal X Y Z i ∧
    gridSignal X Y Z i ≤ blockValue V (mid X Y) (Y-X) i := by
  obtain ⟨W,j,hg,he,hm⟩ := hz l h i hi
  obtain ⟨k,_,_,hh,_⟩ := grid_optimal hv (hx.mid hy) hg
  have ha := he ▸ (hg j).1
  exact ⟨ha,hh.trans (hm k),(block_greatest hv (hx.mid hy) _ i).2 ⟨_,ha,rfl⟩⟩

theorem onGrid.family (hz : onGrid V X Y L Z) (hv : traceless V)
    (hx : proc V X) (hy : proc V Y) (hl : Schedules M L) :
    63/64 * phaseValue V X Y L ≤ familyNorm L (gridSignal X Y Z) ∧
      familyNorm L (gridSignal X Y Z) ≤ phaseValue V X Y L := by
  let b := blockValue V (mid X Y) (Y-X)
  let c := gridSignal X Y Z
  constructor
  · obtain ⟨l,h,he⟩ := (family_greatest hl b).1
    change 63/64*familyNorm L b ≤ _
    rw [← he,← path_scale b l (by norm_num : (0:ℝ) ≤ 63/64)]
    refine (path_mono ?_ ?_).trans (path_le hl h c)
    · exact fun i _ => mul_nonneg (by norm_num) (block_nonneg hv (hx.mid hy) _ i)
    · exact fun _ hi => (hz.bounds hv hx hy h hi).2.1
  · obtain ⟨l,h,he⟩ := (family_greatest hl c).1
    change familyNorm L c ≤ _
    rw [← he]
    exact (path_mono (fun i _ => signal_nonneg _ i (Z i))
      (fun _ hi => (hz.bounds hv hx hy h hi).2.2)).trans (path_le hl h b)

/-- `diluteAt` is given by `t • Z + (1-t) • ((Fintype.card n : ℝ)⁻¹ • (1 : Mat n))`. -/
def diluteAt (Z : Mat n) (t : ℝ) : Mat n :=
  t • Z + (1-t) • ((Fintype.card n : ℝ)⁻¹ • (1 : Mat n))

theorem onGrid.diluted (hz : onGrid V X Y L Z) (hv : traceless V) (hx : proc V X)
    (hy : proc V Y) (hl : Schedules M L) {l : List ℕ} (h : l ∈ L)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hc : t * pathNorm (gridSignal X Y Z) l ≤ 9 / 50)
    {i : ℕ} (hi : i ∈ l) :
    cross V (diluteAt (Z i) t) ∧ ∃ u : ℂ, u * conj u = 1 ∧
      fringeRate * (t * gridSignal X Y Z i) ≤
        |chance (diluteAt (Z i) t) u i Y - chance (diluteAt (Z i) t) u i X| := by
  have hg := (hz.bounds hv hx hy h hi).1
  have hf := uniform_tester hv
  have hw : diluteAt (Z i) t ∈ phaseSet V (mid X Y) i := by
    refine ⟨hg.1.mix hf.cross_self ht.1 (sub_nonneg.mpr ht.2) (by ring),?_⟩
    rw [diluteAt,dilute_loss hf (hx.mid hy)]
    exact (mul_le_of_le_one_left (hg.1.scaledLoss_nonneg i (hx.mid hy)) ht.2).trans hg.2
  have he : signal (Y-X) i (diluteAt (Z i) t) = t * gridSignal X Y Z i :=
    dilute_signal (difference_zero hx hy _ hf) ht.1 _ i
  have hs := mul_le_mul_of_nonneg_left (member_le_path (gridSignal X Y Z) hi) ht.1
  obtain ⟨u,hu,h'⟩ := chance_optimal X Y (diluteAt (Z i) t) i
  exact ⟨hw.1,u,hu,by
    rw [← he,h']
    exact (fringe_lower hx hy (hl.positive l h _ hi) hw (he.trans_le (hs.trans hc))).trans
      (le_abs_self _)⟩

end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
