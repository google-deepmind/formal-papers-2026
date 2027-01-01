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

public import Papers.quantum_learning_and_measurement.ResetBridgeDesignRows

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}

/-- `space` is given by `V ⊓ selfAdjoint.submodule ℝ (Mat n)`. -/
def space (V : Submodule ℝ (Mat n)) : Submodule ℝ (Mat n) :=
  V ⊓ selfAdjoint.submodule ℝ (Mat n)

/-- `dim` is given by `Module.finrank ℝ (space V)`. -/
def dim (V : Submodule ℝ (Mat n)) := Module.finrank ℝ (space V)

/-- Abbreviation for `Fin (Design.slots (dim V))`. -/
abbrev Slots (V : Submodule ℝ (Mat n)) := Fin (Design.slots (dim V))

omit [Nonempty n] [Fintype n] in
lemma difference (hx : proc V X) (hy : proc V Y) : X - Y ∈ space V := by
  have h := V.sub_mem hx.2 hy.2
  rw [sub_sub_sub_cancel_right] at h
  exact ⟨h, hx.1.isHermitian.sub hy.1.isHermitian⟩

omit [Nonempty n] in
omit [Fintype n] in
lemma constant [Finite n] (hd : dim V = 0) (hx : proc V X) (hy : proc V Y) : X = Y := by
  let _ := Fintype.ofFinite n
  have hs := Submodule.finrank_eq_zero.mp hd
  have h := difference hx hy
  rwa [hs,Submodule.mem_bot,sub_eq_zero] at h

omit [DecidableEq n] in
theorem compact_trace (h : 0 < t) :
    IsCompact {T : Mat n | T.PosSemidef ∧ T.trace.re = t} := by
  classical
  have he : {T : Mat n | T.PosSemidef ∧ T.trace.re = t} =
      (fun T => (t/2) • T) '' {T | T.PosSemidef ∧ T.trace.re = 2} := by
    ext T
    constructor
    · rintro ⟨hp,ht⟩
      refine ⟨(2/t) • T, ⟨hp.smul (by positivity), ?_⟩, ?_⟩
      · rw [trace_smul, Complex.smul_re, smul_eq_mul, ht]
        field_simp
      · dsimp only
        rw [smul_smul,show t/2*(2/t) = 1 by field_simp,one_smul]
    · rintro ⟨A, ⟨ha,ht⟩,rfl⟩
      exact ⟨ha.smul (by positivity), by rw [trace_smul, Complex.smul_re, smul_eq_mul, ht]; ring⟩
  rw [he]
  exact psd_trace_two_compact.image (by fun_prop)

theorem compact_processes (hv : traceless V) : IsCompact {X | proc V X} := by
  apply (compact_trace (n := n) (show 0 < (Fintype.card n : ℝ) by positivity)).of_isClosed_subset
  · exact isClosed_setOfPred_posSemidef.inter
      (V.isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const))
  · exact fun _ hx => ⟨hx.1, proc.trace_re hv hx⟩

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
