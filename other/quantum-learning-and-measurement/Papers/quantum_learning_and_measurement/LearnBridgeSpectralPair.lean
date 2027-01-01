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

public import Papers.quantum_learning_and_measurement.LearnBridgeModeExpansion

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The ordered dual estimate applied to actual differences of stationary kernels
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Spectrum

variable (P : Spectrum ι M)
variable (Q : Spectrum ι M)
variable {p : ℕ} {d : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {f g : ℝ → E}

open QuantumLearning.Stationary.Dual

/-- `Close` is given by `∀ i j, Price p d (fun n => P.mode i j n - Q.mode i j n)`. -/
def Close (p : ℕ) (d : ℝ) : Prop :=
  ∀ i j, Price p d (fun n => P.mode i j n - Q.mode i j n)

theorem kernel_reverse (i j : ι) (t s : ℝ) :
    conj (P.kernel i j (t-s)) = P.kernel j i (s-t) := by
  rw [← P.field_pair,← P.field_pair,inner_conj_symm]

theorem diff_reverse (i j : ι) (t s : ℝ) :
    conj (P.diff Q i j (t-s)) = P.diff Q j i (s-t) := by
  rw [diff,diff,map_sub,P.kernel_reverse,Q.kernel_reverse]

variable {P Q}

theorem Close.half (h : P.Close Q p d) (i j : ι) :
    Price p d (fun n => P.half i j n - Q.half i j n) := by
  intro s
  refine le_trans (sum_le_sum fun n _ => ?_) (h i j s)
  simp only [Spectrum.half,← smul_sub,norm_smul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)) _

theorem Close.ordered (h : P.Close Q p d) (hp : 1 ≤ p) (hd : 0 ≤ d)
    (hf : Test time f 1) (hg : Test time g 1) (i j : ι) :
    ‖∫ z in triangle 0 1, P.diff Q i j (z.1-z.2) * inner ℂ (f z.1) (g z.2)‖ ≤
      constant p * d :=
  Dual.ordered (P.diff_expansion Q i j) hp hd (h.half i j) hf hg

theorem Close.reversed (h : P.Close Q p d) (hp : 1 ≤ p) (hd : 0 ≤ d)
    (hf : Test time f 1) (hg : Test time g 1) (i j : ι) :
    ‖∫ z in triangle 0 1, P.diff Q i j (z.2-z.1) * inner ℂ (f z.2) (g z.1)‖ ≤
      constant p * d := by
  rw [← RCLike.norm_conj (K := ℂ),← integral_conj]
  simp only [map_mul,diff_reverse,inner_conj_symm]
  exact h.ordered hp hd hg hf j i


end Spectrum
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
