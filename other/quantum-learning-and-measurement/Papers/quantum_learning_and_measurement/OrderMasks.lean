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

public import Papers.quantum_learning_and_measurement.OrderNormalize

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The twenty-seven independent coefficients
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


theorem mask000 {F : CM} (h : Normal F) :
    F 0 0 + F 1 1 + F 2 2 + F 3 3 + F 4 4 + F 5 5 + F 6 6 + F 7 7 = 1 := by
  have w := cancel h 0 0 0
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask001 {F : CM} (h : Normal F) :
    F 0 1 + F 2 3 + F 4 5 + F 6 7 = 0 := by
  have w := cancel h 0 0 1
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask002 {F : CM} (h : Normal F) :
    F 1 0 + F 3 2 + F 5 4 + F 7 6 = 0 := by
  have w := cancel h 0 0 2
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask010 {F : CM} (h : Normal F) :
    F 0 2 + F 1 3 + F 4 6 + F 5 7 = 0 := by
  have w := cancel h 0 1 0
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask011 {F : CM} (h : Normal F) :
    F 0 3 + F 4 7 = 0 := by
  have w := cancel h 0 1 1
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask012 {F : CM} (h : Normal F) :
    F 1 2 + F 5 6 = 0 := by
  have w := cancel h 0 1 2
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask020 {F : CM} (h : Normal F) :
    F 2 0 + F 3 1 + F 6 4 + F 7 5 = 0 := by
  have w := cancel h 0 2 0
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask021 {F : CM} (h : Normal F) :
    F 2 1 + F 6 5 = 0 := by
  have w := cancel h 0 2 1
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask022 {F : CM} (h : Normal F) :
    F 3 0 + F 7 4 = 0 := by
  have w := cancel h 0 2 2
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask100 {F : CM} (h : Normal F) :
    F 0 4 + F 1 5 + F 2 6 + F 3 7 = 0 := by
  have w := cancel h 1 0 0
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask101 {F : CM} (h : Normal F) :
    F 0 5 + F 2 7 = 0 := by
  have w := cancel h 1 0 1
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask102 {F : CM} (h : Normal F) :
    F 1 4 + F 3 6 = 0 := by
  have w := cancel h 1 0 2
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask110 {F : CM} (h : Normal F) :
    F 0 6 + F 1 7 = 0 := by
  have w := cancel h 1 1 0
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask111 {F : CM} (h : Normal F) :
    F 0 7 = 0 := by
  have w := cancel h 1 1 1
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask112 {F : CM} (h : Normal F) :
    F 1 6 = 0 := by
  have w := cancel h 1 1 2
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask120 {F : CM} (h : Normal F) :
    F 2 4 + F 3 5 = 0 := by
  have w := cancel h 1 2 0
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask121 {F : CM} (h : Normal F) :
    F 2 5 = 0 := by
  have w := cancel h 1 2 1
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask122 {F : CM} (h : Normal F) :
    F 3 4 = 0 := by
  have w := cancel h 1 2 2
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask200 {F : CM} (h : Normal F) :
    F 4 0 + F 5 1 + F 6 2 + F 7 3 = 0 := by
  have w := cancel h 2 0 0
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask201 {F : CM} (h : Normal F) :
    F 4 1 + F 6 3 = 0 := by
  have w := cancel h 2 0 1
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask202 {F : CM} (h : Normal F) :
    F 5 0 + F 7 2 = 0 := by
  have w := cancel h 2 0 2
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask210 {F : CM} (h : Normal F) :
    F 4 2 + F 5 3 = 0 := by
  have w := cancel h 2 1 0
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask211 {F : CM} (h : Normal F) :
    F 4 3 = 0 := by
  have w := cancel h 2 1 1
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask212 {F : CM} (h : Normal F) :
    F 5 2 = 0 := by
  have w := cancel h 2 1 2
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask220 {F : CM} (h : Normal F) :
    F 6 0 + F 7 1 = 0 := by
  have w := cancel h 2 2 0
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask221 {F : CM} (h : Normal F) :
    F 6 1 = 0 := by
  have w := cancel h 2 2 1
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask222 {F : CM} (h : Normal F) :
    F 7 0 = 0 := by
  have w := cancel h 2 2 2
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
