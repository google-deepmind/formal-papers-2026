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

public import Papers.quantum_learning_and_measurement.EchoMemoryNominal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Simultaneous rigidity of all single-insertion paths

Only one complex matrix coefficient of each output derivative is needed.
The proof sums the squared errors over the calls, parameters and paths.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.EchoMemory

variable {a b : Type} [Fintype a] [Fintype b] {ω : Type} [Fintype ω]
variable {P W Y : Matrix b a ℂ} {B : ω → Matrix b a ℂ}

lemma probe_insert (hp : hs W P = 0) (Y : Matrix b a ℂ) (c : ℂ) :
    probe W P (response (c • P) Y) = hs (c • W) Y * hs P P := by
  rw [response,probe_add,probe_outer,probe_outer,hs_smul_left,hs_smul_left,hs_smul_right,hp]
  ring

lemma probe_nominal (hp : hs W P = 0) :
    probe W P (response P W) = hs W W * hs P P := by
  rw [response,probe_add,probe_outer,probe_outer,hp,zero_mul,add_zero]

variable {m : ℕ} {c : ω → ℂ}

lemma directional_mass {Y : Fin m → ω → Matrix b a ℂ} (hp : hs W P = 0)
    (hn : hs P P ≠ 0) (hc : ∀ h, B h = c h • P)
    (hd : (∑ j, outputD B (Y j)) = (m : ℂ) • response P W) :
    (∑ j, ∑ h, hs (c h • W) (Y j h)) = (m:ℂ) * hs W W := by
  have h := congrArg (probe W P) hd
  simp only [probe_sum,probe_smul,probe_nominal hp,outputD,hc,probe_insert hp,
    ← Finset.sum_mul,← mul_assoc] at h
  exact mul_right_cancel₀ hn h

variable {ι : Type} [Fintype ι]

/-- `frameEnergy` is given by `∑ i, hs (W i) (W i)`. -/
def frameEnergy (W : ι → Matrix b a ℂ) := ∑ i, hs (W i) (W i)

lemma scaled_energy (W : ι → Matrix b a ℂ) (hc : ∑ h, conj (c h) * c h = 1) :
    (∑ i, ∑ h, hs (c h • W i) (c h • W i)) = frameEnergy W := by
  simp only [frameEnergy,hs_scale,← Finset.sum_mul,hc,one_mul]

/-- All refined branches have the same scalar on the nominal path and every
insertion. No division by a branch mass is used. -/
theorem rigid_insertions {W : ι → Matrix b a ℂ}
    {Y : Fin m → ι → ω → Matrix b a ℂ}
    (hn : hs P P ≠ 0) (hp : ∀ i, hs (W i) P = 0)
    (he : ∀ j, ∑ i, ∑ h, hs (Y j i h) (Y j i h) = frameEnergy W)
    (h0 : output B = outer P P)
    (hd : ∀ i, (∑ j, outputD B (Y j i)) = (m : ℂ) • response P (W i)) :
    ∃ c : ω → ℂ, (∑ h, conj (c h)*c h) = 1 ∧ (∀ h, B h = c h • P) ∧
      ∀ j i h, Y j i h = c h • W i := by
  obtain ⟨c,hc,hb⟩ := pure_branches h0 hn
  let A := fun z : Fin m × ι × ω => Y z.1 z.2.1 z.2.2
  let C := fun z : Fin m × ι × ω => c z.2.2 • W z.2.1
  have hE : ∑ z, hs (A z) (A z) = ∑ z, hs (C z) (C z) := by
    simp only [A,C,Fintype.sum_prod_type,he,scaled_energy W hc]
  have hM : ∑ z, hs (C z) (A z) = ∑ z, hs (C z) (C z) := by
    simp only [A,C,Fintype.sum_prod_type,scaled_energy W hc,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [Finset.sum_comm,frameEnergy,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => directional_mass (Y := fun j => Y j i)
      (hp i) hn hb (hd i)
  exact ⟨c,hc,hb,fun j i h => rigidity hE hM (j,i,h)⟩


end Phase.EchoMemory
end

end Papers.quantum_learning_and_measurement
