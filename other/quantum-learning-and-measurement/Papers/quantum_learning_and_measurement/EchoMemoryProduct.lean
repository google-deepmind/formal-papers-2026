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

public import Papers.quantum_learning_and_measurement.EchoMemoryDifferential

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The exact one-insertion formula from ordinary derivatives
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.EchoMemory

variable {n a b ω : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [Fintype ω] {budget m : ℕ} {K : Paths n a b ω m}
variable {V : ℝ → Mat n} {Z : Mat n}

/-- All adaptive labels are retained in the derivative calculation. -/
theorem Runs.path_derivative (hk : Runs n b budget K)
    (hv : V 0 = 1) (hz : HasDerivAt V Z 0) (h : ω) :
    HasDerivAt (fun t => K (fun _ => V t) h) (∑ j, K (place j Z) h) 0 := by
  induction hk with
  | @finish a ω _ _ _ L hL =>
    rw [Fin.sum_univ_one]
    simp only [last,place_head]
    exact matrix_action (L h) hz
  | @step a d ω _ _ _ _ _ η _ m L R hd hL hR ih =>
    have hprod := matrix_product (ih h.1 h.2) (matrix_action (L h.1) hz)
    rw [hv,add_comm] at hprod
    rw [Fin.sum_univ_succ]
    simp only [prepend,place_head,place_tail,place_succ_head,place_succ_tail,← Matrix.sum_mul]
    exact hprod

/-- The derivative of the output Choi matrix is a sum of individual slot responses. -/
theorem Runs.choi_derivative (hk : Runs n b budget K)
    (hv : V 0 = 1) (hz : HasDerivAt V Z 0) :
    HasDerivAt (fun t => output (K (fun _ => V t)))
      (∑ j, outputD (K (fun _ => 1)) (K (place j Z))) 0 := by
  have h := output_derivative (B := fun t => K (fun _ => V t)) (hk.path_derivative hv hz)
  rw [hv,outputD_sum] at h
  exact h

variable {ι : Type} [Fintype ι] [Nonempty a] {P : Matrix b a ℂ} {W : ι → Matrix b a ℂ}

/-- Matching actual first derivatives along the chosen directions is enough.
The target curves are matrix amplitudes with derivative m times the frame.
No higher-order agreement or restriction on the remaining directions is used. -/
theorem Runs.derivative_bound (hk : Runs n b budget K) (hm : 2 ≤ m)
    {V : ι → ℝ → Mat n} {Z : ι → Mat n} {T : ι → ℝ → Matrix b a ℂ}
    (hv : ∀ i, V i 0 = 1) (hd : ∀ i, HasDerivAt (V i) (Z i) 0)
    (hz : ∑ i, (Z i)ᴴ * Z i = (Fintype.card ι : ℂ) • (1 : Mat n))
    (hf : Frame P W) (ht : ∀ i, T i 0 = P)
    (ht' : ∀ i, HasDerivAt (T i) ((m : ℂ) • W i) 0)
    (h0 : output (K (fun _ => 1)) = outer P P)
    (he : ∀ i, deriv (fun t => output (K (fun _ => V i t))) 0 =
      deriv (fun t => outer (T i t) (T i t)) 0) :
    Fintype.card a * (Fintype.card ι + 1) ≤ budget := by
  refine hk.memory_bound hm hz hf h0 ?_
  intro i
  have h := he i
  rwa [(hk.choi_derivative (hv i) (hd i)).deriv,
    (outer_derivative (ht' i)).deriv,ht i,response_smul_nat] at h


end Phase.EchoMemory
end

end Papers.quantum_learning_and_measurement
