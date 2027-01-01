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

public import Papers.quantum_learning_and_measurement.LearnBridgeWeightedProduct

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact pairings of both quadratures with independently chosen filters
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series Volterra Mesh ProductTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x a : ℝ} {m n k : ℕ}
variable {M : Bath E a} {f : ℝ → ℝ} {j : Fin 3} {l r T : ℝ}
variable {p q : ℕ} {J : Letters n} {s : Fin n → Bool}
  {g : Fin n → ℝ → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {N : Bath F a} {δ : ℝ}

/-- `tested` is given by `amp (M.couplings J) M.e M.e x * test g x`. -/
def tested (M : Bath E a) (J : Letters n) (g : Fin n → ℝ → ℝ) (x : Times n) :=
  amp (M.couplings J) M.e M.e x * test g x

omit [CompleteSpace E] in
theorem tested_integrable (M : Bath E a) (J : Letters n) (hg : Legal g) (T : ℝ)
    (r : Cells n m) : IntegrableOn (tested M J g) (box T r) := by
  have hf := (expect M.e).integrable_comp (product_on_box M J hg T r)
  simp_rw [weighted_expect] at hf
  exact hf

theorem coeff_integral (M : Bath E a) (J : Letters n) {r : Cells n m} (hs : Compatible s r)
    (hT : 0 < T) (hg : Legal g) :
    coeff (program M J s hT r hg) M.e n = ∫ x in box T r, tested M J g x := by
  have hh := coeff_lead (program M J s hT r hg) M.e
  rw [program_length, lead_integral M J hs,
    ← (expect M.e).integral_comp_comm (product_on_box M J hg T r)] at hh
  simp_rw [weighted_expect] at hh
  exact hh

/-- `difference` is given by `coeff (program M J s hT r hg) M.e d - coeff (program N J s hT r hg)
N.e d`. -/
def difference (M : Bath E a) (N : Bath F a) (J : Letters n) (s : Fin n → Bool)
    (hT : 0 < T) (r : Cells n m) (hg : Legal g) (d : ℕ) :=
  coeff (program M J s hT r hg) M.e d - coeff (program N J s hT r hg) N.e d

theorem leading_pair (M : Bath E a) (N : Bath F a) (J : Letters n)
    {r : Cells n m} (hs : Compatible s r) (hT : 0 < T) (hm : 0 < m)
    (hg : Legal g) (imag : Bool) :
    report imag (difference M N J s hT r hg n) = step T m ^ n *
      pairing (distribution T r) (fun x => report imag
        (amp (M.couplings J) M.e M.e x - amp (N.couplings J) N.e N.e x)) g := by
  have hf := tested_integrable M J hg T r
  have hf' := tested_integrable N J hg T r
  rw [difference, coeff_integral M J hs, coeff_integral N J hs,
    ← integral_sub hf hf', ← (report imag).integral_comp_comm
      (φ := fun x => tested M J g x - tested N J g x) (hf.sub hf'),
    box_integral hT hm]
  simp only [pairing, tested, ← sub_mul, report_mul_real]


end QuantumLearning.Control.Probe
end

end Papers.quantum_learning_and_measurement
