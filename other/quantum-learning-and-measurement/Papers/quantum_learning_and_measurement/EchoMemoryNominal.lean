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

public import Papers.quantum_learning_and_measurement.EchoMemoryChoi

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Rigidity of a Kraus representation of a pure output Choi matrix
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.EchoMemory

variable {a b ω : Type} [Fintype ω]

/-- `output` is given by `∑ h, outer (B h) (B h)`. -/
def output (B : ω → Matrix b a ℂ) : Mat (b × a) := ∑ h, outer (B h) (B h)

/-- `outputD` is given by `∑ h, response (B h) (Y h)`. -/
def outputD (B Y : ω → Matrix b a ℂ) : Mat (b × a) := ∑ h, response (B h) (Y h)

variable [Fintype a] [Fintype b] {B : ω → Matrix b a ℂ} {P : Matrix b a ℂ}

lemma trace_outer (P Q : Matrix b a ℂ) : (outer P Q).trace = hs Q P := by
  rw [outer,trace_mul_comm,trace,Fintype.sum_unique]
  exact hs_vec Q P

lemma nominal_mass (h : output B = outer P P) :
    ∑ h, hs (B h) (B h) = hs P P := by
  simpa only [output,trace_sum,trace_outer] using congrArg Matrix.trace h

lemma hs_scale (c : ℂ) (P : Matrix b a ℂ) :
    hs (c • P) (c • P) = conj c * c * hs P P := by
  rw [hs_smul_left,hs_smul_right,mul_assoc]

/-- The coefficients are computed directly from the nominal Kraus matrices. -/
theorem pure_branches (h : output B = outer P P)
    (hn : hs P P ≠ 0) :
    ∃ c : ω → ℂ, (∑ h, conj (c h)*c h) = 1 ∧ ∀ h, B h = c h • P := by
  let c := fun h => hs P (B h) / hs P P
  have he (h : ω) : hs P (B h) = c h * hs P P := (div_mul_cancel₀ _ hn).symm
  have he' (h : ω) : hs (B h) P = conj (c h) * hs P P := by
    rw [← hs_conj,he,map_mul,hs_conj]
  have hu : ∑ h, conj (c h)*c h = 1 := by
    apply mul_right_cancel₀ (mul_ne_zero hn hn)
    have ht := congrArg (probe P P) h
    simp only [output,probe_sum,probe_outer,he,he'] at ht
    rw [one_mul,Finset.sum_mul]
    apply Eq.trans _ ht
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hp : ∑ h, hs (c h • P) (c h • P) = hs P P := by
    simp only [hs_scale,← Finset.sum_mul,hu,one_mul]
  refine ⟨c,hu,rigidity ((nominal_mass h).trans hp.symm) ?_⟩
  exact Finset.sum_congr rfl fun i _ => by rw [hs_smul_left,hs_smul_left,he,hs_smul_right]

lemma nonzero_branch {c : ω → ℂ} (h : ∑ i, conj (c i) * c i = 1) : ∃ i, c i ≠ 0 := by
  by_contra! hz
  simp [hz] at h


end Phase.EchoMemory
end

end Papers.quantum_learning_and_measurement
