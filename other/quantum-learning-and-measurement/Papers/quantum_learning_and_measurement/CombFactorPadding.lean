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

public import Papers.quantum_learning_and_measurement.CombFactorPlan

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The clean copy of the analytic device

A retained flag register contributes zero in every nonclean column of
the reference. Padding the amplitude by these zero columns preserves its
Gram matrix exactly.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder

variable {P : List Port} {G : Register} {κ : ℝ} {c : Circuit P}

section

variable {A B H R D F : Type} [DecidableEq F]

/-- `pad` is given by `Matrix.of fun h r => if r.2 = e then W h r.1 else 0`. -/
def pad (W : Matrix H R ℂ) (e : F) : Matrix H (R × F) ℂ :=
  Matrix.of fun h r => if r.2 = e then W h r.1 else 0

theorem pad_gram [Fintype R] [Fintype F] (W : Matrix H R ℂ) (e : F) :
    pad W e * (pad W e)ᴴ = W * Wᴴ := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_prod_type, pad]

theorem pad_step [Fintype A] [DecidableEq A] [Fintype R]
    (W : Matrix H R ℂ) (U : Matrix (B × D) (A × R) ℂ)
    (e : Bool) (f f₀ : F) (b : B) (a : A) (h : H) (d : D) :
    pad (assemble W U) (false,f₀) (b,a,h) (d,e,f) =
      ∑ r, pad W f₀ h (r,f) * (if e then 0 else U (b,d) (a,r)) := by
  cases e <;> by_cases hf : f = f₀ <;> simp [pad, hf, assemble_apply]

end

theorem Plan.padded (q : Plan κ c) (n : ℕ) :
    (q.build n).amplitude κ 1 = pad (c.amplitude 1) (clean P) := by
  induction q with
  | start =>
    ext i ⟨j,f⟩
    cases i
    cases j
    cases f
    simp [build, Apparatus.amplitude, pad, clean, Circuit.amplitude]
  | @add P p pre U old g h aux ih =>
    ext ⟨b,a,k⟩ ⟨d,e,f⟩
    simp only [build, Apparatus.amplitude, Circuit.amplitude, clean,
      assemble_flags, ih, pad_step]
    refine sum_congr rfl (fun r _ => ?_)
    have hh : (g.cut aux n).branch κ e 1 (b,d) (a,r) =
        if e then 0 else U 1 (b,d) (a,r) := by
      rw [LiveGate.branch_reference, show (g.cut aux n).program = g from rfl, h.reference,
          act_basisKet]
    exact congrArg (fun t => pad (pre.amplitude 1) (clean P) k (r,f) * t) hh

theorem Plan.response_reference (q : Plan κ c) (n : ℕ) :
    ((q.build n).response κ).top 1 = c.response.top 1 := by
  rw [Apparatus.response_top, q.padded, pad_gram, Circuit.response_top]

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
