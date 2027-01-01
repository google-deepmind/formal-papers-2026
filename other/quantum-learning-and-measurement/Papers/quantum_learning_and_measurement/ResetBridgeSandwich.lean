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

public import Papers.quantum_learning_and_measurement.ResetBridgeSequence

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The schedule sandwich, as a theorem about the archive supremum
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


/-- `archiveSet` is given by `{t | ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (P : Mat n →
Mat α → ℝ) (Z : Mat α), Plan V L P ∧ Z.PosSemidef ∧ Z.trace = 1 ∧ contrast P X Y Z = t}`. -/
def archiveSet (V : Submodule ℝ (Mat n)) (L : Set (List ℕ)) (X Y : Mat n) : Set ℝ :=
  {t | ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (P : Mat n → Mat α → ℝ)
     (Z : Mat α), Plan V L P ∧ Z.PosSemidef ∧ Z.trace = 1 ∧ contrast P X Y Z = t}

/-- `archiveValue` is given by `sSup (archiveSet V L X Y)`. -/
def archiveValue (V : Submodule ℝ (Mat n)) (L : Set (List ℕ)) (X Y : Mat n) : ℝ :=
  sSup (archiveSet V L X Y)

omit [Nonempty n] in
lemma archive_bdd (hx : proc V X) (hy : proc V Y) :
    BddAbove (archiveSet V L X Y) := by
  refine ⟨1,?_⟩
  rintro t ⟨α,_,_,P,Z,hp,hz,ht,rfl⟩
  exact contrast_le_one hp hx hy hz ht

omit [Nonempty n] in
theorem Archive.Fixed.readout {Ω : Type} [Fintype Ω] {p : Mat n → Ω → ℝ}
    {l : List ℕ} (h : l ∈ L) (hp : Fixed V l p) {d : Ω → ℝ} (hd : Decision d)
    (hl : ∀ X, proc V X → Law (p X)) (hx : proc V X) (hy : proc V Y) :
    |avg (p Y) d - avg (p X) d| ∈ archiveSet V L X Y := by
  let f := fun _ : Unit => fun y => 2*d y - 1
  have hf (i : Unit) (y : Ω) : |f i y| ≤ 1 := by
    unfold f
    rw [abs_le]
    obtain ⟨ha,hb⟩ := hd y
    constructor <;> linarith
  obtain ⟨P,hP,he⟩ := hp (E := fun _ : Unit => (1 : Mat Unit)) h
    (fun _ => PosSemidef.one) (by simp) hf
  have hr {A} (ha : proc V A) : P A 1 = 2 * avg (p A) d - 1 := by
    rw [he _ ha 1 PosSemidef.one,Fintype.sum_unique,rp_one]
    simp only [trace_one,Fintype.card_unit,Nat.cast_one,Complex.one_re,one_mul,avg,
      f,mul_sub,mul_one,mul_left_comm (p A _),Finset.sum_sub_distrib,← Finset.mul_sum,
      (hl _ ha).2]
  refine ⟨Unit,inferInstance,inferInstance,P,1,hP,PosSemidef.one,by simp,?_⟩
  rw [contrast,hr hy,hr hx,show 2*avg (p Y) d - 1 - (2*avg (p X) d - 1) =
      2*(avg (p Y) d-avg (p X) d) by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem Small.member {p : Mat n → ℝ} (hp : Small V M L p) (hl : Schedules M L)
    (hx : proc V X) (hy : proc V Y) : |p Y-p X| ∈ archiveSet V L X Y := by
  cases hp with
  | @fresh l h H hH hT d hd =>
    have hr : Fixed V l (repetitions l.sum H) := Fixed.reports hH hT (hl.positive l h)
    rw [hl.total l h] at hr
    exact hr.readout h hd (fun _ ha => independent_is_law fun _ => weights_law hH hT ha) hx hy
  | @phase l h W hw u hu d hd =>
    have hr : Fixed V l (bitLaw W l u) := Fixed.control hw (hl.positive l h) hu
    exact hr.readout h hd (fun _ ha => independent_is_law fun i => bit_law (chance_valid
      (hw _ (List.mem_iff_get.mpr ⟨i,rfl⟩)) (hu i) _ ha)) hx hy

theorem schedule_sandwich (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hm : 0 < M) (hl : Schedules M L) :
    (∃ p, Small V M L p ∧ lowerGuarantees V M L X Y (p Y-p X) ∧
      archiveValue V L X Y / 32 ≤ p Y-p X ∧ p Y-p X ≤ archiveValue V L X Y) ∧
    lowerGuarantees V M L X Y (archiveValue V L X Y) ∧
    (phaseValue V X Y L ≤ 9/50 →
      archiveValue V L X Y ≤ 109/20 * reportValue V (mid X Y) (Y-X) M +
        phaseWeight * phaseValue V X Y L) := by
  obtain ⟨p,hp,hg,h⟩ := reset_comparison hv hx hy hm hl
  have hin := hp.member hl hx hy
  have hne : (archiveSet V L X Y).Nonempty := ⟨_,hin⟩
  have ht : p Y-p X ≤ archiveValue V L X Y :=
    (le_abs_self _).trans (le_csSup (archive_bdd hx hy) hin)
  refine ⟨⟨p,hp,hg,?_,ht⟩,⟨hg.1.trans ht,hg.2.trans ht⟩,?_⟩
  · apply (div_le_iff₀ (by norm_num : (0:ℝ) < 32)).mpr
    refine csSup_le hne ?_
    rintro t ⟨α,_,_,P,Z,ha,hz,h₁,rfl⟩
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 32)).mp (h ha hz h₁)
  intro hb
  refine csSup_le hne ?_
  rintro t ⟨α,_,_,P,Z,ha,hz,h₁,rfl⟩
  exact archive_upper ha hv hx hy hm hl hz h₁ hb

end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
