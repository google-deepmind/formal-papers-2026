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

public import Papers.quantum_learning_and_measurement.StopBridgePlanPower

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}

namespace Build
open Bits
variable {B₀ C₀ Z₀ : Type} [Fintype B₀] [DecidableEq B₀] [Fintype C₀] [DecidableEq C₀]
  {b k j t L : ℕ} {Q s d p : ℝ} {fresh : Bool}
  {P₁ P₂ : Mat (D × D) → Mat B → ℝ} {J : Mat (D × D)}
  {V : I → Matrix C B ℂ} {U : Run D Y}

variable {P R : Mat (D × D) → ℝ}

open Phase.Certification.Finite
variable {A : Type} [Fintype A] [DecidableEq A] {r₀ : Ket D} {V₀ : Matrix D A ℂ}
  {K : I → Mat D} {o : Aux D → Lab A} {ρ : Mat (Lab A)}


theorem complement_pos {X : Mat B} (hx : X.PosSemidef) (hi : X * X = X) :
    (1 - X).PosSemidef := by
  have he : (1-X)ᴴ * (1-X) = 1-X := by
    rw [conjTranspose_sub,conjTranspose_one,hx.isHermitian.eq,Matrix.mul_sub,
      Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,hi,sub_self,sub_zero]
  exact he ▸ posSemidef_conjTranspose_mul_self (1-X)

theorem bell_trial [Nonempty D] (hs : 0 ≤ S) (hq : 0 ≤ Q) :
    Trial b k S Q 1 (accepts (D := D)) := by
  have hx : (bell (1:Mat D)).PosSemidef := bell_psd _
  have hc := complement_pos hx (bell_idem (by simp : (1:Mat D)ᴴ * 1 = 1))
  have hh : Single b k true S Q 1 (fun (J : Mat (D × D)) X =>
      rp (bell (1:Mat D)) (send J (push (1:Mat (D × D)) X))) := by
    refine Single.call (n := 0) (W := (1:Mat (D × D))) inferInstance (.inl rfl) (.inl rfl)
      (by simp [edge]) (by simp) (G := fun _ X => rp (bell (1:Mat D)) X) ?_
    exact Single.measurement (by simpa [edge]) (by simpa [fee]) hx hc
  refine hh.trial hs hq hx (bell_trace (by simp)) (fun J _ => ?_)
  simp only [push,Matrix.one_mul,conjTranspose_one,Matrix.mul_one]
  rfl

theorem bell_plan [Nonempty D] (hl : 0 < L) (hs : 0 ≤ S) (hq : 0 ≤ Q) (n : ℕ) :
    Plan b k L S Q n (fun J : Mat (D × D) => accepts J ^ n) := by
  have ht : Plan b k L S Q 1 (accepts (D := D)) := (bell_trial hs hq).plan hl
  simpa only [mul_one] using ht.power hs hq n

end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
