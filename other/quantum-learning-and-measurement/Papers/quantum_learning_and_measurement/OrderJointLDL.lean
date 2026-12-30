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

public import Papers.quantum_learning_and_measurement.OrderComplex
public import Papers.quantum_learning_and_measurement.OrderJointWitness

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Positive pivots for the joint matrix
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


/-- `jointchol` has type `QMatrix` in positive pivots for the joint matrix. -/
def jointchol : QMatrix := !![1, 0, 0, 0, 0, 0, 0, 0;
  -6927/121550, 1, 0, 0, 0, 0, 0, 0;
  -6927/121550, -431849961/16019942539, 1, 0, 0, 0, 0, 0;
  0, 7577791650/16019942539, 3788895825/7794046289, 1, 0, 0, 0, 0;
  -6927/121550, -431849961/16019942539, -431849961/15588092578, 26922822118623/582501900380200, 1,
      0, 0, 0;
  0, 7577791650/16019942539, 26922822118623/2109848330432300, -9448445296719/23300076015208,
      38136917962280620125/76564417584721522439, 1, 0, 0;
  0, 0, 998731277708877/2109848330432300, -9448445296719/23300076015208,
      38136917962280620125/76564417584721522439, -65620803044887146189/87508032124555898689, 1, 0;
  0, 0, 0, -485904227795127/582501900380200, 1678449499341313689/76564417584721522439,
      -127890270490385255850/87508032124555898689, -944885633471631/161708378867150, 1]

/-- `jointpivots` has type `Fin 8 → ℚ` in positive pivots for the joint matrix. -/
def jointpivots : Fin 8 → ℚ := ![7293/20000, 16019942539/364650000000,
    21098483304323/480598276170000, 2912509501901/116910694335000,
    76564417584721522439/1747505701140600000000,
    1263001051898151136210243492339/62177963520552348372711900000000,
    46678652839375961714893/5250481927473353921340000, 59955306384356067/161708378867150000000]

/-- `jointinv` has type `QMatrix` in positive pivots for the joint matrix. -/
def jointinv : QMatrix := !![1, 0, 0, 0, 0, 0, 0, 0;
  6927/121550, 1, 0, 0, 0, 0, 0, 0;
  937569450/16019942539, 431849961/16019942539, 1, 0, 0, 0, 0, 0;
  -431849961/7794046289, -3788895825/7794046289, -3788895825/7794046289, 1, 0, 0, 0, 0;
  36527190410127/582501900380200, 1169017844427/23300076015208, 1169017844427/23300076015208,
      -26922822118623/582501900380200, 1, 0, 0, 0;
  -6232878762818408811/76564417584721522439, -14414661416616763222698327/20725987840184116124237300,
      -4868150445648175475869173/20725987840184116124237300,
      65620803044887146189/153128835169443044878, -38136917962280620125/76564417584721522439, 1, 0,
      0;
  -12465757525636817622/87508032124555898689, -66192450460846507800/87508032124555898689,
      -76273835924561240250/87508032124555898689, 65620803044887146189/87508032124555898689,
      -76273835924561240250/87508032124555898689, 65620803044887146189/87508032124555898689, 1, 0;
  -80768466355869/80854189433575, -18896890593438/3234167577343, -18896890593438/3234167577343,
      944885633471631/161708378867150, -18896890593438/3234167577343,
      944885633471631/161708378867150, 944885633471631/161708378867150, 1]

theorem joint_pd : (toC jointF).PosDef := by
  apply factor_positive (L:=jointchol) (W:=jointinv) (d:=jointpivots)
    (M:= Matrix.of fun i j => jointchol i j * jointpivots j)
  · decide +kernel
  · apply check8
    decide +kernel
  · ext i j
    rw [mul_diagonal,Matrix.of_apply]
  · apply check8
    decide +kernel

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
