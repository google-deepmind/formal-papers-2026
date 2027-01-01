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

public import Papers.quantum_learning_and_measurement.StopBridgeScheduled

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

/-- The list contains internal cuts only. A final free instrument is
allowed, and the stochastic report may merge any refined histories. -/
def Observed (ks : List ℕ) {Ω : Type} [Fintype Ω] (P : Ω → Params p → ℝ) :=
  ∃ (k : ℕ) (E H : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : FiniteDimensional ℂ E) (_ : Fintype H)
    (X : H → Params p → E) (R : Reporting H Ω),
    Scheduled p (ks ++ [k]) X ∧ P = recordLaw (fun a θ => ‖X a θ‖^2) R

variable {E H Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Fintype H] [Fintype Ω]
  {ks : List ℕ} {k : ℕ} {X : H → Params p → E} {P : Ω → Params p → ℝ}

theorem Scheduled.observe (h : Scheduled p (ks ++ [k]) X) (R : Reporting H Ω) :
    Observed ks (recordLaw (fun a θ => ‖X a θ‖^2) R) :=
  ⟨k,E,H,inferInstance,inferInstance,inferInstance,inferInstance,X,R,h,rfl⟩

theorem Scheduled.direct (h : Scheduled p (ks ++ [k]) X) :
    Observed ks (fun a θ => ‖X a θ‖^2) := by
  classical
  have hh := h.observe (Reporting.forget id)
  convert hh using 1
  funext a θ
  simp [recordLaw,Reporting.forget]

theorem Observed.bound (h : Observed ks P) :
    RegularLaw P ∧ traceFI P ≤ 4 * precision p ks := by
  obtain ⟨k,E,H,_,_,_,_,X,R,hx,rfl⟩ := h
  refine ⟨report_regular hx.regular R,?_⟩
  have hh := hx.budget
  rw [final_info] at hh
  exact (record_trace_le hx.regular.nonneg hx.regular.partials R).trans hh

theorem Observed.variance (h : Observed ks P) (hp : 0 < p)
    {T : Ω → Params p} (ht : LocallyUnbiased P T) :
    ∃ u, u ⬝ᵥ u = 1 ∧ (p:ℝ) / (4 * precision p ks) ≤ varianceAtZero P T u :=
  precision_lower hp (mul_pos (by norm_num) (precision_pos hp ks)) h.bound.1 h.bound.2 ht

theorem Observed.strict (h : Observed ks P) (hc : ∃ k ∈ ks, k < p) :
    traceFI P < 4 * (p * ((ks.length:ℝ)+1)^2) :=
  h.bound.2.trans_lt (mul_lt_mul_of_pos_left (constrained hc) (by norm_num))

theorem Observed.full_required (h : Observed ks P)
    (ht : 4 * (p * ((ks.length : ℝ) + 1) ^ 2) ≤ traceFI P) :
    ∀ k ∈ ks, p ≤ k :=
  fun k hk => le_of_not_gt fun hl => (h.strict ⟨k,hk,hl⟩).not_ge ht

end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
