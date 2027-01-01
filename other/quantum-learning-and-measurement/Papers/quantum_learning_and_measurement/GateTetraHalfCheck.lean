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

public import Papers.quantum_learning_and_measurement.GateTetraDigits

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Crossing one half on the next device
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

private lemma finishHalfCheck {x l u : ℝ} {n : ℕ} (h : covers x n l u) (r s : ℝ) (hl : r < l) (hu :
    u < s) :
    r < x^n ∧ x^n < s := ⟨hl.trans_le h.2.1,h.2.2.trans_lt hu⟩

theorem before_half : 0.500002 < (0.99984505079:ℝ)^4473 ∧ (0.99984505079:ℝ)^4473 < 0.500004 := by
  have z1 := covers_first 0.99984505079 (by norm_num)
  have z2 : covers 0.99984505079 2 0.99969012558925 0.99969012558926 :=
    covers_mul z1 z1 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z4 : covers 0.99984505079 4 0.99938034720065 0.99938034720068 :=
    covers_mul z2 z2 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z8 : covers 0.99984505079 8 0.99876107837089 0.99876107837096 :=
    covers_mul z4 z4 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z3 : covers 0.99984505079 3 0.99953522439404 0.99953522439406 :=
    covers_mul z1 z2 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z5 : covers 0.99984505079 5 0.99922549400535 0.99922549400539 :=
    covers_mul z2 z3 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z9 : covers 0.99984505079 9 0.99860632113080 0.99860632113088 :=
    covers_mul z4 z5 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z17 : covers 0.99984505079 17 0.99736912616058 0.99736912616074 :=
    covers_mul z8 z9 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z34 : covers 0.99984505079 34 0.99474517381831 0.99474517381864 :=
    covers_mul z17 z17 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z18 : covers 0.99984505079 18 0.99721458460239 0.99721458460256 :=
    covers_mul z9 z9 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z35 : covers 0.99984505079 35 0.99459103883947 0.99459103883981 :=
    covers_mul z17 z18 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z69 : covers 0.99984505079 69 0.98936463580850 0.98936463580917 :=
    covers_mul z34 z35 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z70 : covers 0.99984505079 70 0.98921133453977 0.98921133454046 :=
    covers_mul z35 z35 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z139 : covers 0.99984505079 139 0.97869071173457 0.97869071173593 :=
    covers_mul z69 z70 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z140 : covers 0.99984505079 140 0.97853906438195 0.97853906438332 :=
    covers_mul z70 z70 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z279 : covers 0.99984505079 279 0.95768709338005 0.95768709338273 :=
    covers_mul z139 z140 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z280 : covers 0.99984505079 280 0.95753870052150 0.95753870052419 :=
    covers_mul z140 z140 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z559 : covers 0.99984505079 559 0.91702245490134 0.91702245490649 :=
    covers_mul z279 z280 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z1118 : covers 0.99984505079 1118 0.84093018279328 0.84093018280273 :=
    covers_mul z559 z559 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z2236 : covers 0.99984505079 2236 0.70716357233273 0.70716357234864 :=
    covers_mul z1118 z1118 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z560 : covers 0.99984505079 560 0.91688036299640 0.91688036300156 :=
    covers_mul z280 z280 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z1119 : covers 0.99984505079 1119 0.84079988132579 0.84079988133525 :=
    covers_mul z559 z560 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z2237 : covers 0.99984505079 2237 0.70705399789586 0.70705399791177 :=
    covers_mul z1118 z1119 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z4473 : covers 0.99984505079 4473 0.50000283098417 0.50000283100668 :=
    covers_mul z2236 z2237 _ _ (by norm_num) (by norm_num) (by norm_num)
  exact finishHalfCheck z4473 0.500002 0.500004 (by norm_num) (by norm_num)

theorem after_half : 0.49992 < (0.99984505080:ℝ)^4474 ∧ (0.99984505080:ℝ)^4474 < 0.49993 := by
  have z1 := covers_first 0.99984505080 (by norm_num)
  have z2 : covers 0.99984505080 2 0.99969012560925 0.99969012560926 :=
    covers_mul z1 z1 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z4 : covers 0.99984505080 4 0.99938034724063 0.99938034724066 :=
    covers_mul z2 z2 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z8 : covers 0.99984505080 8 0.99876107845080 0.99876107845087 :=
    covers_mul z4 z4 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z3 : covers 0.99984505080 3 0.99953522442403 0.99953522442405 :=
    covers_mul z1 z2 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z5 : covers 0.99984505080 5 0.99922549405532 0.99922549405536 :=
    covers_mul z2 z3 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z9 : covers 0.99984505080 9 0.99860632122069 0.99860632122077 :=
    covers_mul z4 z5 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z17 : covers 0.99984505080 17 0.99736912633016 0.99736912633032 :=
    covers_mul z8 z9 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z34 : covers 0.99984505080 34 0.99474517415658 0.99474517415691 :=
    covers_mul z17 z17 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z18 : covers 0.99984505080 18 0.99721458478191 0.99721458478208 :=
    covers_mul z9 z9 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z35 : covers 0.99984505080 35 0.99459103918762 0.99459103918796 :=
    covers_mul z17 z18 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z69 : covers 0.99984505080 69 0.98936463649126 0.98936463649193 :=
    covers_mul z34 z35 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z70 : covers 0.99984505080 70 0.98921133523230 0.98921133523299 :=
    covers_mul z35 z35 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z139 : covers 0.99984505080 139 0.97869071309513 0.97869071309649 :=
    covers_mul z69 z70 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z140 : covers 0.99984505080 140 0.97853906575206 0.97853906575344 :=
    covers_mul z70 z70 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z279 : covers 0.99984505080 279 0.95768709605232 0.95768709605501 :=
    covers_mul z139 z140 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z280 : covers 0.99984505080 280 0.95753870320291 0.95753870320562 :=
    covers_mul z140 z140 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z559 : covers 0.99984505080 559 0.91702246002809 0.91702246003328 :=
    covers_mul z279 z280 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z1118 : covers 0.99984505080 1118 0.84093019219596 0.84093019220549 :=
    covers_mul z559 z559 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z560 : covers 0.99984505080 560 0.91688036813151 0.91688036813671 :=
    covers_mul z280 z280 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z1119 : covers 0.99984505080 1119 0.84079989073541 0.84079989074495 :=
    covers_mul z559 z560 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z2237 : covers 0.99984505080 2237 0.70705401371447 0.70705401373051 :=
    covers_mul z1118 z1119 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z4474 : covers 0.99984505080 4474 0.49992537830974 0.49992537833243 :=
    covers_mul z2237 z2237 _ _ (by norm_num) (by norm_num) (by norm_num)
  exact finishHalfCheck z4474 0.49992 0.49993 (by norm_num) (by norm_num)

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
