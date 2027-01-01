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

public import Papers.quantum_learning_and_measurement.LearnBridgeProjEntry

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Projection fixes the full signed polynomial integrated against the spectrum
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Project
open ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}

open scoped Classical in
/-- `project` is given by `∑ a, entry s i a • F a`. -/
def project (s : ℝ) (F : Index ℓ → Feature ι) (i : Index ℓ) : Feature ι :=
  ∑ a, entry s i a • F a

omit [Fintype ι] in
open scoped Classical in
theorem project_apply (s : ℝ) (F : Index ℓ → Feature ι) (i : Index ℓ) (u : Dark.Index ι) :
    project s F i u = ∑ a, (entry s i a : ℂ) * F a u := by
  simp only [project,Finset.sum_apply,Pi.smul_apply,Complex.real_smul]

omit [Fintype ι] in
open scoped Classical in
theorem project_sub (s : ℝ) (F H : Index ℓ → Feature ι) :
    project s (F-H) = project s F - project s H := by
  funext i
  simp only [project,Pi.sub_apply,smul_sub,sum_sub_distrib]

omit [Fintype ι] in
open scoped Classical in
theorem project_zero (h : ¬Active s ℓ) (F : Index ℓ → Feature ι) (i : Index ℓ) :
    project s F i = 0 := by
  simp [project,inactive h]

open Leak

open scoped Classical in
theorem smooth_mem (h : Active s ℓ) (e : Bool) (w : ℝ) :
    (WithLp.toLp 2 (fun i : Index ℓ => smooth s (signed i.val e) w) : E ℓ) ∈ space s ℓ := by
  rw [space,ite_eq_left h]
  refine ⟨fun m k => numerator m w * direction e ^ 2 * ((k:ℝ)+1) * (w * direction e)^k,
    fun m n he => by simp only [numerator_match he],fun i => ?_⟩
  simp only [term,smooth,partialSum,numerator_signed,inverse_signed,
    ← mul_assoc w (direction e),mul_pow,mul_sum]
  exact sum_congr rfl fun k _ => by ring

open scoped Classical in
theorem project_filter (P : Spectrum ι M) (h : Active s ℓ) (e : Bool) (i j : ι)
    (a : Index ℓ) (w : ℝ) :
    ∑ b, (entry s a b : ℂ) * Leak.filter P s (signed b.val e) i j w =
      Leak.filter P s (signed a.val e) i j w := by
  have he := fixed (smooth_mem h e w) a
  simp only [Leak.filter,← mul_assoc,← sum_mul,← Complex.ofReal_mul,← Complex.ofReal_sum,he]

open scoped Classical in
theorem project_stencil (hp : Moment P s) (h : Active s ℓ) (a : Index ℓ) :
    project s (fun b : Index ℓ => stencil P s b.val) a = stencil P s a.val := by
  funext u
  rw [project_apply]
  simp only [stencil,Leak.coefficient,← integral_const_mul]
  rw [← integral_finsetSum]
  · simp only [project_filter _ h]
  intro b _
  refine (filter_int hp (zero_lt_one.trans h.1) ?_ _ _).const_mul _
  rw [signed_abs]
  exact (size_one ℓ).trans (freq b h.2)


end Project
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
