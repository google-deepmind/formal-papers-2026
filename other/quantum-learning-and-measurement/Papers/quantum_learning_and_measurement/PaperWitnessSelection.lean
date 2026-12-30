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

public import Papers.quantum_learning_and_measurement.PaperWitnessDevices

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
S7 and S8 on a fixed three-device menu. The scheduler can
lose a factor of two. Both readouts are taken on explicit two-slot orders
and the hypotheses on the circuit realizations hold at the test point.
The closed applications are fixed_binary, scheduled_binary and information.
The theorem positive_thresholds excludes a zero guarantee in each case.
-/

open Matrix Phase Phase.Metrology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.PaperWitness.Devices
open CombFactor WordFamily WordBinary WordSelection

/-- `endpoint` has type `Prop` in the companion construction. -/
def endpoint {ι : Type} (A : ι → List Port) (X Y : ∀ i, Sq (A i) ℂ)
    (e : Fin 2 ≃ ι) (q : ℝ) : Prop :=
  let z := fun _ : ι => (1:ℂ)
  ∃ (a b : ∀ i, Arm (A i)) (u : ℂ) (c₀ c₁ : ∀ i, Circuit (A i)),
    u * conj u = 1 ∧ realizes A X c₀ z ∧ realizes A Y c₁ z ∧
    q/6 ≤ sequential e a b c₁ z u - sequential e a b c₀ z u ∧
    q/6 ≤ parallel e a b c₁ z u - parallel e a b c₀ z u

theorem applied {ι : Type} {A : ι → List Port} {X Y : ∀ i, Sq (A i) ℂ}
    (e : Fin 2 ≃ ι) {q : ℝ}
    (h : Physical A X Y q ∧ (∃ c, ∀ z, realizes A X c z) ∧ ∃ c, ∀ z, realizes A Y c z) :
    endpoint A X Y e q := by
  obtain ⟨⟨a,b,u,hu,_,h⟩,⟨c,hc⟩,⟨d,hd⟩⟩ := h
  let z := fun _ : ι => (1:ℂ)
  exact ⟨a,b,u,c,d,hu,hc z,hd z,h 2 e c d z z (hc z) (hd z)⟩

/-- `fixedStatement` is given by `∃ w, endpoint (fun i : words w => A i) (onWord (words w) V)
(onWord (words w) W) (order w) (familyT words (spaces A) V W)`. -/
def fixedStatement (A : Fin 3 → List Port) (V W : ∀ i, Sq (A i) ℂ) : Prop :=
  ∃ w, endpoint (fun i : words w => A i) (onWord (words w) V) (onWord (words w) W)
      (order w) (familyT words (spaces A) V W)

theorem collect {A : Fin 3 → List Port} {V W : ∀ i, Sq (A i) ℂ}
    (ha : ∀ i, inputDim (A i) ≠ 0) (ho : ∀ i, outputDim (A i) ≠ 0)
    (hx : ∀ i, proc (portSpace (A i)) (V i))
    (hy : ∀ i, proc (portSpace (A i)) (W i)) :
    fixedStatement A V W := by
  obtain ⟨w,h⟩ := network_sixth (P := A) (X := V) (Y := W) words ha ho hx hy
  exact ⟨w,applied (A := fun i : words w => A i)
    (X := onWord (words w) V) (Y := onWord (words w) W) (order w) h⟩

theorem fixed_binary : fixedStatement P X Y :=
  collect (A := P) (V := X) (W := Y) input output (physical (-(1/2))) (physical (1/2))

/-- `half` in the companion construction. -/
def half : Scheduler words (1/2) where
  pick z := if z 1 ≤ 2 * z 2 then true else false
  range := by norm_num
  works z hz w := by
    cases w <;> split <;> norm_num [words] <;> linarith [hz 0,hz 1,hz 2]

theorem imperfect :
    ∃ z : Fin 3 → ℝ, (∀ i, 0 < z i) ∧
      (∑ i ∈ words (half.pick z), z i) < ∑ i ∈ words false, z i := by
  let z (i : Fin 3) : ℝ := if i = 1 then 2 else 1
  refine ⟨z,fun i => ?_,?_⟩
  · unfold z
    split <;> norm_num
  norm_num [half, z, words]

section Models
variable {A : Fin 3 → List Port} {V W : ∀ i, Sq (A i) ℂ}

/-- `selectedStatement` has type `Prop` in the companion construction. -/
def selectedStatement (A : Fin 3 → List Port) (V W : ∀ i, Sq (A i) ℂ)
    (ha : ∀ i, inputDim (A i) ≠ 0) (ho : ∀ i, outputDim (A i) ≠ 0)
    (hx : ∀ i, proc (portSpace (A i)) (V i)) (hy : ∀ i, proc (portSpace (A i)) (W i)) : Prop :=
  let _ : ∀ i, Nonempty (wiresOf A i) := fun i => history_nonempty _ (ha i) (ho i)
  let hV : ∀ i, traceless (spaces A i) := fun i => portSpace_traceless (A i)
  ∃ (F : ∀ j, Local (WordSelection.binary hV hx hy j)) (j : Fin 32),
    (∀ k, WordSelection.contrast hV hx hy half F (rounds 2) k ≤
      WordSelection.contrast hV hx hy half F (rounds 2) j) ∧
    let w := (F j).chosen half (rounds 2)
    endpoint (fun i : words w => A i) (onWord (words w) V) (onWord (words w) W)
      (order w) ((1/2) * familyT words (spaces A) V W)

theorem selectPair (ha : ∀ i, inputDim (A i) ≠ 0) (ho : ∀ i, outputDim (A i) ≠ 0)
    (hx : ∀ i, proc (portSpace (A i)) (V i)) (hy : ∀ i, proc (portSpace (A i)) (W i)) :
    selectedStatement A V W ha ho hx hy := by
  let _ : ∀ i, Nonempty (wiresOf A i) := fun i => history_nonempty _ (ha i) (ho i)
  let hV : ∀ i, traceless (spaces A i) := fun i => portSpace_traceless (A i)
  let F := fun j => Classical.choice (binary_local hV hx hy j)
  obtain ⟨j,hj,h⟩ := binary_physical half (fun w => (size w).le) ha ho hx hy F
  let w := (F j).chosen half (rounds 2)
  exact ⟨F,j,hj,applied (A := fun i : words w => A i)
    (X := onWord (words w) V) (Y := onWord (words w) W) (order w) h⟩

theorem scheduled_binary :
    selectedStatement P X Y input output (physical (-(1/2))) (physical (1/2)) :=
  selectPair (A := P) (V := X) (W := Y) input output (physical (-(1/2))) (physical (1/2))

end Models

section Information
variable {A : Fin 3 → List Port} {c : ℝ → ∀ i, Circuit (A i)}
    {z : ℝ → Fin 3 → ℂ} {B : ∀ i, Sq (A i) ℂ}

/-- `readings` in the companion construction. -/
def readings (A : Fin 3 → List Port) (c : ℝ → ∀ i, Circuit (A i))
    (z : ℝ → Fin 3 → ℂ) (B : ∀ i, Sq (A i) ℂ) (w : Bool) (q : ℝ) : Prop :=
  Readout (P := fun i : Fin 2 => A (order w i)) (by decide)
    (fun x i => c x (order w i)) (fun x i => z x (order w i))
    (fun i => B (order w i)) 0 q

/-- `fixedPrecision` in the companion construction. -/
def fixedPrecision (A : Fin 3 → List Port) (c : ℝ → ∀ i, Circuit (A i))
    (z : ℝ → Fin 3 → ℂ) (B : ∀ i, Sq (A i) ℂ) : Prop :=
  let f := fun x i => (c x i).scaled (z x i)
  let j := benchmark words (spaces A) (f 0) B
  let best := WordFamily.optimum words (spaces A) f 0
  ∃ w, j = WordFamily.score (spaces A) (f 0) B (words w) ∧ j ≤ best ∧ best/10 ≤ j ∧
    readings A c z B w j

/-- `selectedPrecision` in the companion construction. -/
def selectedPrecision (A : Fin 3 → List Port) (c : ℝ → ∀ i, Circuit (A i))
    (z : ℝ → Fin 3 → ℂ) (B : ∀ i, Sq (A i) ℂ) : Prop :=
  let f := fun x i => (c x i).scaled (z x i)
  let j := (1/2)^2 * WordFamily.optimum words (spaces A) f 0 / 10
  ∃ V U, (∀ i, f 0 i = V i * (V i)ᴴ) ∧
    (∀ i, WordSelection.Base (spaces A i) (f 0 i) (B i) (V i) (U i)) ∧
    let w := schedule half (spaces A) (f 0) B V U 2
    j ≤ WordFamily.score (spaces A) (f 0) B (words w) ∧ readings A c z B w j

theorem compare (ha : ∀ i, inputDim (A i) ≠ 0) (ho : ∀ i, outputDim (A i) ≠ 0)
    (hc : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, ∀ i, (c x i).ValidAt (z x i))
    (hf : ∀ i, HasDerivAt (fun x => (c x i).scaled (z x i)) (B i) 0) :
    fixedPrecision A c z B ∧ selectedPrecision A c z B := by
  have ht : (0:ℝ) ∈ Set.Ioo (-1) 1 := by norm_num
  constructor
  · obtain ⟨w,_,he,hl,hu,hr⟩ := circuit_ten (slots := words) ha ho ht hc hf ⟨false,0,by decide⟩
    exact ⟨w,he,hl,hu,hr (order w) (by decide)⟩
  obtain ⟨V,U,hv,hu,hl,_,hr⟩ := estimated ha ho ht hc hf half (fun w => (size w).le)
  let f := fun x i => (c x i).scaled (z x i)
  let w := schedule half (spaces A) (f 0) B V U 2
  exact ⟨V,U,hv,hu,hl,hr (order w) (by decide)⟩

theorem information :
    fixedPrecision P device testPoint D ∧ selectedPrecision P device testPoint D :=
  compare (A := P) (c := device) (z := testPoint) (B := D)
    input output (fun x _ i => (device_spec x i _).1) device_tangent

theorem positive_thresholds :
    0 < T / 6 ∧ 0 < (1/2) * T / 6 ∧
    let f := fun x i => (device x i).scaled (testPoint x i)
    let j := WordFamily.optimum words S f 0
    0 < j / 10 ∧ 0 < (1/2)^2 * j / 10 := by
  have hp := binary_pos
  have hq := fisher_pos
  dsimp only
  rw [device_curve]
  change 0 < T/6 ∧ 0 < (1/2)*T/6 ∧ 0 < J/10 ∧ 0 < (1/2)^2*J/10
  exact ⟨div_pos hp (by norm_num),div_pos (mul_pos (by norm_num) hp) (by norm_num),
    div_pos hq (by norm_num),div_pos (mul_pos (by norm_num) hq) (by norm_num)⟩

end Information


end QuantumLearning.PaperWitness.Devices
end

end Papers.quantum_learning_and_measurement
