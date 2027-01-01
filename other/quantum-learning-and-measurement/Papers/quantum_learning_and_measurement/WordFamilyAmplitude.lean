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

public import Papers.quantum_learning_and_measurement.WordFamilyBase
public import Papers.quantum_learning_and_measurement.WordFamilyHilbert
public import Papers.quantum_learning_and_measurement.WordFamilyTensor

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One entire amplitude for all words

The direct sum uses a square root of each total effect. Its constant
term is normalized by the full experiment. Its complex derivative
controls all the outcome scores, including records of zero weight.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordFamily

variable {ι Ω : Type} {n : ι → Type} {A : Ω → Type}
    {slots : Ω → Finset ι} {S : Stream.Spaces n} {X D V U : ∀ i, Mat (n i)}
    {H : ∀ w, A w → Mat (Row n (slots w))}
    {B T : ∀ w, Mat (Row n (slots w))}
variable [Fintype Ω] [∀ w, Fintype (A w)] [∀ i, Fintype (n i)]
    [DecidableEq ι]

/-- The vector polynomial evaluated at a complex argument. -/
def amplitude (slots : Ω → Finset ι) (B : ∀ w, Mat (Row n (slots w)))
    (V U : ∀ i, Mat (n i)) (z : ℂ) : Space (fun w => Row n (slots w)) :=
  pack fun w => B w * Stream.tensor (onWord (slots w) (fun i => V i + z • U i))

omit [Fintype Ω] in
theorem amplitude_deriv [Finite Ω] (slots : Ω → Finset ι) (B : ∀ w, Mat (Row n (slots w)))
    (V U : ∀ i, Mat (n i)) (z : ℂ) :
    let _ := Fintype.ofFinite Ω
    HasDerivAt (amplitude slots B V U)
      (pack (fun w => B w * Stream.velocity Finset.univ
        (onWord (slots w) (fun i => V i + z • U i)) (onWord (slots w) U))) z := by
  let _ := Fintype.ofFinite Ω
  exact pack_deriv
    (A := fun a w => Stream.tensor (onWord (slots w) (fun i => V i + a • U i)))
    (A' := fun w => Stream.velocity Finset.univ
      (onWord (slots w) (fun i => V i + z • U i)) (onWord (slots w) U))
    (fun w => tensor_deriv (onWord (slots w) V) (onWord (slots w) U) z) B

theorem amplitude_entire (slots : Ω → Finset ι) (B : ∀ w, Mat (Row n (slots w)))
    (V U : ∀ i, Mat (n i)) : ∀ z, AnalyticAt ℂ (amplitude slots B V U) z :=
  Differentiable.analyticAt fun z => (amplitude_deriv slots B V U z).differentiableAt

theorem amplitude_norm (hb : ∀ w, (B w)ᴴ * B w = T w) (V U : ∀ i, Mat (n i)) (z : ℂ) :
    ‖amplitude slots B V U z‖^2 =
      ∑ w, rp (T w) (Stream.tensor (onWord (slots w)
        (fun i => (V i + z • U i)*(V i + z • U i)ᴴ))) := by
  rw [amplitude, pack_weight hb]
  exact Finset.sum_congr rfl fun w _ => congrArg (rp (T w)) (Stream.tensor_overlap _ _)

variable [∀ i, DecidableEq (n i)]

theorem Test.nominal (h : Test slots S H) (hx : ∀ i, proc (S i) (X i))
    (hv : ∀ i, X i = V i * (V i)ᴴ)
    (hb : ∀ w, (B w)ᴴ * B w = ∑ y, H w y) (U : ∀ i, Mat (n i)) :
    ‖amplitude slots B V U 0‖^2 = 1 := by
  rw [amplitude_norm hb]
  simpa only [zero_smul, add_zero, ← funext hv] using h.mass hx

/-- Cauchy applied before summing the different records. -/
theorem Test.derivative_bound (h : Test slots S H)
    (hv : ∀ i, X i = V i * (V i)ᴴ)
    (hu : ∀ i, D i = U i * (V i)ᴴ + V i * (U i)ᴴ)
    (hb : ∀ w, (B w)ᴴ * B w = ∑ y, H w y) :
    fisher slots H X D ≤ 4 * ‖deriv (amplitude slots B V U) 0‖^2 := by
  rw [(amplitude_deriv slots B V U 0).deriv, pack_weight hb, Finset.mul_sum]
  simp only [zero_smul, add_zero]
  refine Finset.sum_le_sum fun w _ => ?_
  exact Stream.fisher_le_energy (U := onWord (slots w) V) (W := onWord (slots w) U)
    (fun i => hv i) (fun i => hu i) (h.positive w)

/-- The same assignment of majorants produces every word weight.
The assignment may depend on the argument z. -/
theorem Test.weighted_norm (h : Test slots S H)
    (hb : ∀ w, (B w)ᴴ * B w = ∑ y, H w y)
    {Y : ∀ i, Mat (n i)} {z : ℂ} {a : ι → ℝ}
    (hy : ∀ i, proc (S i) (Y i))
    (he : ∀ i, (a i • Y i - (V i + z • U i) * (V i + z • U i)ᴴ).PosSemidef) :
    ∃ p : Ω → ℝ, (∀ w, 0 ≤ p w) ∧ ∑ w, p w = 1 ∧
      ‖amplitude slots B V U z‖^2 ≤ ∑ w, p w * ∏ i ∈ slots w, a i := by
  refine ⟨fun w => rp (∑ y, H w y) (Stream.tensor (onWord (slots w) Y)),
    fun w => rp_nonneg (h.total_psd w) (Stream.tensor_psd fun i => (hy i).1), h.mass hy, ?_⟩
  rw [amplitude_norm hb]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← Finset.prod_coe_sort (slots w) a]
  exact tensor_bound (h.total_psd w) (onWord (slots w) a)
    (fun _ => posSemidef_self_mul_conjTranspose _) (fun i => he i)

end QuantumLearning.WordFamily

end

end Papers.quantum_learning_and_measurement
