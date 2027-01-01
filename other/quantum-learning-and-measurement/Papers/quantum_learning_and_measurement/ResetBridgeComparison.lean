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

public import Papers.quantum_learning_and_measurement.ResetBridgeReadout

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A common decision attaining the one-in-thirty-two comparison

The choice between the classical and qubit experiments uses only their
computed lower guarantees. It is independent of the archive to be bounded.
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

/-- Small in A common decision attaining the one-in-thirty-two comparison. -/
inductive Small (V : Submodule ℝ (Mat n)) (M : ℕ) (L : Set (List ℕ)) : (Mat n → ℝ) → Prop
  | fresh {l : List ℕ} (h : l ∈ L) {H : n → Mat n} (hH : ∀ i, (H i).PosSemidef)
      (hT : tester V (∑ i, H i)) {d : (Fin M → n) → ℝ} (hd : Decision d) :
      Small V M L (fun X => avg (repetitions M H X) d)
  | phase {l : List ℕ} (h : l ∈ L) {W : ℕ → Mat n} (hw : ∀ i ∈ l, cross V (W i))
      {u : Fin l.length → ℂ} (hu : ∀ i, u i * conj (u i) = 1)
      {d : (Fin l.length → Bool) → ℝ} (hd : Decision d) :
      Small V M L (fun X => avg (bitLaw W l u X) d)

variable {p : Mat n → ℝ}

omit [Nonempty n] in
theorem Small.valid (hp : Small V M L p) (hx : proc V X) : p X ∈ Set.Icc (0:ℝ) 1 := by
  cases hp with
  | fresh _ hH hT hd =>
    exact avg_bounds (independent_is_law fun _ => weights_law hH hT hx) hd
  | phase _ hw hu hd =>
    exact avg_bounds (independent_is_law fun i => bit_law (chance_valid
      (hw _ (List.mem_iff_get.mpr ⟨i,rfl⟩)) (hu i) _ hx)) hd

/-- `lowerGuarantees` is given by `4/15 * min (reportValue V (mid X Y) (Y-X) M) (1/8) ≤ t ∧ 8/45 *
min (phaseValue V X Y L) (9/50) ≤ t`. -/
def lowerGuarantees (V : Submodule ℝ (Mat n)) (M : ℕ) (L : Set (List ℕ))
    (X Y : Mat n) (t : ℝ) : Prop :=
  4/15 * min (reportValue V (mid X Y) (Y-X) M) (1/8) ≤ t ∧
  8/45 * min (phaseValue V X Y L) (9/50) ≤ t

theorem reset_decision (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hm : 0 < M) (hl : Schedules M L) :
    ∃ p, Small V M L p ∧ lowerGuarantees V M L X Y (p Y-p X) := by
  obtain ⟨Z,hz⟩ := choose_grid hv hx hy L
  obtain ⟨l,h,t,_,hw,u,d,hu,hd,h₁,h₂⟩ := phase_decision hv hx hy hl hz
  rcases le_total (4/15 * min (reportValue V (mid X Y) (Y-X) M) (1/8))
      (gridGuarantee L X Y Z) with ha|ha
  · exact ⟨_,Small.phase h hw hu hd,ha.trans h₂,h₁.trans h₂⟩
  · obtain ⟨_,_,_,hk,hg,_,hr⟩ := report_decision hv hx hy hm
    exact ⟨_,Small.fresh h hk.1 hk.2.1 hg,hr,h₁.trans (ha.trans hr)⟩

/-- `dominates` is given by `∀ {α : Type} [Fintype α] [DecidableEq α] {P : Mat n → Mat α → ℝ} {Z :
Mat α}, Plan V L P → Z.PosSemidef → Z.trace = 1 → contrast P X Y Z / 32 ≤ t`. -/
def dominates (V : Submodule ℝ (Mat n)) (L : Set (List ℕ)) (X Y : Mat n) (t : ℝ) : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] {P : Mat n → Mat α → ℝ} {Z : Mat α},
    Plan V L P → Z.PosSemidef → Z.trace = 1 → contrast P X Y Z / 32 ≤ t

theorem reset_comparison (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hm : 0 < M) (hl : Schedules M L) :
    ∃ p, Small V M L p ∧ lowerGuarantees V M L X Y (p Y-p X) ∧
      dominates V L X Y (p Y-p X) := by
  obtain ⟨p,hp,h⟩ := reset_decision hv hx hy hm hl
  refine ⟨p,hp,h,?_⟩
  intro α _ _ P Z ha hz ht
  exact reset_fraction (contrast_le_one ha hx hy hz ht) (family_nonneg hl _)
    (archive_upper ha hv hx hy hm hl hz ht) h.1 h.2

end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
