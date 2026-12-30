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

public import Papers.quantum_learning_and_measurement.FisherConstant

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The thirty rational coefficients in the preliminary information bound
-/

noncomputable section
namespace QuantumLearning.PaperDetail

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

/-- Difference after clearing denominators in the preliminary information bound. -/
def polynomial (x : ℝ) : ℝ :=
  let D := (1-3*x^2/20)^3
  2*(547/100)^2*(1+x^2)*D^2 - ((547/100+31*x/12)*D+5/3)^2

/-- Common denominator of the thirty rational coefficients. -/
def scale : ℕ := (300*8000*128)^2
/-- Two rows of fifteen integer numerators in ascending order of degree. -/
def coeffNum (i : Fin 2) : Fin 15 → ℕ :=
  if i = 0 then ![840833171456000000,
    10031788457984000000,
    54710076204646400000,
    180450449870028800000,
    401277477515264000000,
    634806215315456000000,
    734519260973383680000,
    629351413677834240000,
    399895564425861504000,
    187122256328065664000,
    63657391975237312640,
    15536956743561714560,
    2706652336199009156,
    331516941592093292,
    23340735962970929]
  else ![23340735962970929,
    322023665371092720,
    2583239745326001720,
    13957636672652743328,
    51715025193650956272,
    134350308221581835136,
    250638110924623772160,
    341709556923373040640,
    343385244126782168832,
    253974161502464811008,
    136441699130165139456,
    51706863666608087040,
    13071933555414732800,
    1971532999204503552,
    133490242818736128]

/-- The coefficient of degree k in the expansion on subinterval i. -/
def coeff (i : Fin 2) (k : Fin 15) : ℝ := (coeffNum i k : ℝ)/scale

theorem coefficient_bound (i : Fin 2) (k : Fin 15) : 1/5 < coeff i k := by
  have hh : ∀ i k, scale < 5 * coeffNum i k := by decide +kernel
  rw [coeff,div_lt_div_iff₀ (by norm_num) (by norm_num [scale]),one_mul,mul_comm]
  exact_mod_cast hh i k

theorem coefficients (i : Fin 2) (t : ℝ) (ht : 0 ≤ t) :
    (1+t)^14 * polynomial ((i.val + (i.val + 1:ℝ)*t)/(2*(1+t))) =
      ∑ k : Fin 15, coeff i k * t^k.val := by
  have he : 1+t ≠ 0 := by positivity
  fin_cases i <;> norm_num [coeff,coeffNum,scale,Fin.sum_univ_succ,polynomial] <;>
    field_simp <;> ring

end QuantumLearning.PaperDetail


end

end Papers.quantum_learning_and_measurement
