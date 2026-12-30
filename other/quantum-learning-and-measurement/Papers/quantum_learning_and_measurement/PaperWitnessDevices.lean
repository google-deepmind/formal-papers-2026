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

public import Papers.quantum_learning_and_measurement.WordSelectionFisherNetwork
public import Papers.quantum_learning_and_measurement.WordSelectionBinaryNetwork
public import Papers.quantum_learning_and_measurement.WordBinaryZero
public import Papers.quantum_learning_and_measurement.ResetBridgePortTrivial

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
The two possible sequences are (0,1) and (0,2). Device i prepares
a bit with probabilities (1 ± aᵢ x)/2. The first two slopes are 1
and the last is 1/2. X and Y use opposite interior values of x.
-/

open Matrix Phase Phase.Metrology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.PaperWitness.Devices
open CombFactor WordFamily WordBinary WordSelection

/-- Abbreviation for `Bool × Unit × Unit`. -/
abbrev Bit := Bool × Unit × Unit
/-- Abbreviation for `[⟨⟨Unit⟩, ⟨Bool⟩⟩]`. -/
abbrev P (_ : Fin 3) : List Port := [⟨⟨Unit⟩, ⟨Bool⟩⟩]
/-- Abbreviation for `spaces P`. -/
abbrev S := spaces P

/-- `words` in the companion construction. -/
def words : Bool → Finset (Fin 3)
  | false => {0,1}
  | true => {0,2}

theorem size (w : Bool) : (words w).card = 2 := by cases w <;> decide

/-- `order` has type `Fin 2 ≃ words w` in the companion construction. -/
def order (w : Bool) : Fin 2 ≃ words w :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, size])).symm

theorem input (i : Fin 3) : inputDim (P i) ≠ 0 := by unfold P; decide
theorem output (i : Fin 3) : outputDim (P i) ≠ 0 := by unfold P; decide
theorem traceFree (i : Fin 3) : traceless (S i) := portSpace_traceless _

/-- `Z` is given by `diagonal fun b => if b.1 then 1 else -1`. -/
def Z : Mat Bit := diagonal fun b => if b.1 then 1 else -1
/-- `slope` is given by `if i = 2 then 1/2 else 1`. -/
def slope (i : Fin 3) : ℝ := if i = 2 then 1/2 else 1
/-- `D` is given by `slope i • Z`. -/
def D (i : Fin 3) : Mat Bit := slope i • Z
/-- `state` is given by `if x ∈ Set.Ioo (-1 : ℝ) 1 then 1 + x • D i else 1`. -/
def state (x : ℝ) (i : Fin 3) : Mat Bit :=
  if x ∈ Set.Ioo (-1 : ℝ) 1 then 1 + x • D i else 1

theorem physical (x : ℝ) (i : Fin 3) : proc (S i) (state x i) := by
  unfold state
  split
  next hx =>
    have h : -1 < x * slope i ∧ x * slope i < 1 := by
      obtain ⟨a,b⟩ := hx
      unfold slope
      split <;> constructor <;> linarith
    constructor
    · rw [D, smul_smul, Z, ← diagonal_smul, ← diagonal_one, diagonal_add,
        posSemidef_diagonal_iff]
      rintro ⟨b,_,_⟩
      cases b <;> norm_num [Complex.real_smul, Complex.nonneg_iff] <;> try linarith [h.1,h.2]
      exact_mod_cast h.2.le
    · apply Reset.Reuse.Compete.states_in (P := P i) (by unfold P; decide)
      rw [add_sub_cancel_left, D, smul_smul, trace_smul]
      simp [Z, trace_diagonal, Fintype.sum_prod_type]
  exact proc_one _

theorem atZero (i : Fin 3) : state 0 i = 1 := by norm_num [state, Set.mem_Ioo]

theorem tangent (i : Fin 3) : HasDerivAt (fun x => state x i) (D i) 0 := by
  have h := (((hasDerivAt_id' (0 : ℝ)).smul_const (D i)).const_add 1)
  rw [one_smul] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ Set.Ioo (-1) 1 by norm_num)] with x hx
  exact ite_eq_left hx

/-- `device` is given by `Classical.choose (portProcess_realized (input i) (output i) (physical x
i))`. -/
def device (x : ℝ) (i : Fin 3) : Circuit (P i) :=
  Classical.choose (portProcess_realized (input i) (output i) (physical x i))

theorem device_spec (x : ℝ) (i : Fin 3) (z : ℂ) :
    (device x i).ValidAt z ∧ (device x i).scaled z = state x i :=
  Classical.choose_spec (portProcess_realized (input i) (output i) (physical x i)) z

/-- `testPoint` is given by `1`. -/
def testPoint (_ : ℝ) (_ : Fin 3) : ℂ := 1
theorem device_curve :
    (fun x i => (device x i).scaled (testPoint x i)) = state :=
  funext fun x => funext fun i => (device_spec x i _).2

theorem device_tangent (i : Fin 3) :
    HasDerivAt (fun x => (device x i).scaled (testPoint x i)) (D i) 0 := by
  simpa only [(device_spec _ _ _).2] using tangent i

/-- Abbreviation for `state (-(1/2))`. -/
abbrev X := state (-(1/2))
/-- Abbreviation for `state (1/2)`. -/
abbrev Y := state (1/2)
/-- Abbreviation for `familyT words S X Y`. -/
abbrev T := familyT words S X Y
/-- Abbreviation for `WordFamily.optimum words S state 0`. -/
abbrev J := WordFamily.optimum words S state 0

theorem signal : X 0 ≠ Y 0 := by
  intro h
  have he := congrArg (fun A : Mat Bit => (A (true,(),()) (true,(),())).re) h
  norm_num [X,Y,state,Set.mem_Ioo,D,Z,slope,Complex.real_smul] at he

theorem binary_pos : 0 < T := by
  have h := maxK_nonneg words traceFree (physical (-(1/2))) (physical (1/2))
  have hl := familyT_lower words traceFree (physical (-(1/2))) (physical (1/2))
  have hn : 0 ≤ T := (div_nonneg (le_min h (by norm_num)) (by norm_num)).trans hl
  refine lt_of_le_of_ne hn ?_
  intro ht
  exact signal ((familyT_zero_iff words traceFree (physical (-(1/2))) (physical (1/2))).mp
    ht.symm false 0 (by decide))

/-- `effects` is given by `diagonal fun b => if b.1 = y then 1/2 else 0`. -/
def effects (y : Bool) : Mat Bit := diagonal fun b => if b.1 = y then 1/2 else 0

theorem measurement : (∀ y, (effects y).PosSemidef) ∧ tester (S 0) (∑ y, effects y) := by
  constructor
  · intro y
    rw [effects, posSemidef_diagonal_iff]
    intro i
    split <;> norm_num [Complex.nonneg_iff]
  have he : ∑ y, effects y = ((Fintype.card Bit : ℝ)⁻¹) • (1 : Mat Bit) := by
    rw [Fintype.sum_bool, effects, effects, diagonal_add, ← diagonal_one, ← diagonal_smul]
    congr 1
    funext ⟨b,_,_⟩
    cases b <;> norm_num [Complex.real_smul, Bit]
  rw [he]
  exact uniform_tester (traceFree 0)

theorem measured : oneFisher effects (state 0 0) (D 0) = 1 := by
  rw [atZero]
  norm_num [oneFisher, rp, D, slope, Z, effects, diagonal_mul_diagonal, trace_diagonal,
    Fintype.sum_prod_type, Fintype.sum_bool, Complex.real_smul]

theorem unit_information : 499/500 ≤ jStar (S 0) (state 0 0) (D 0) := by
  have hx : state 0 0 = (1 : Mat Bit) * (1 : Mat Bit)ᴴ := by simp [atZero]
  have hd : D 0 = ((1/2:ℝ) • Z) * (1 : Mat Bit)ᴴ + 1 * ((1/2:ℝ) • Z)ᴴ := by
    have hz : Zᴴ = Z := by
      rw [Z, diagonal_conjTranspose]
      congr 1
      funext ⟨b,_,_⟩
      cases b <;> simp
    simp [D, slope, hz, ← add_smul]
    norm_num
  have h := oneFisher_le_jOne hx hd measurement.1 measurement.2
  rw [measured] at h
  exact le_trans (by linarith only [h]) (regular_fraction (traceFree 0) hx ⟨_,hd⟩)

theorem fisher_lower : 499/250 ≤ benchmark words S (state 0) D := by
  refine le_trans ?_ (score_le words S (state 0) D false)
  apply le_trans _ (le_max_left _ _)
  have he : D 1 = D 0 := by norm_num [D, slope]
  have h := unit_information
  rw [atZero] at h
  simp [words, atZero, he]
  linarith only [h]

theorem fisher_pos : 0 < J := by
  have h := WordFamily.lower (f := state) traceFree
    (show (0:ℝ) ∈ Set.Ioo (-1) 1 by norm_num)
    (fun x _ => physical x) tangent words
  exact lt_of_lt_of_le (by norm_num) (fisher_lower.trans h)


end QuantumLearning.PaperWitness.Devices
end

end Papers.quantum_learning_and_measurement
