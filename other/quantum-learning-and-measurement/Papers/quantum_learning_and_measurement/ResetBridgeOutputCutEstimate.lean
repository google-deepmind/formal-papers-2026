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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputCutLoss

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory
    _root_.Papers.quantum_learning_and_measurement.Phase.Operations
  _root_.Papers.quantum_learning_and_measurement.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
variable {R : Paths n a b ω m} {Q : Fin m → Mat n}
variable {cap : ℕ → ℕ}
open EchoMemory.Probes
variable {C : Mat n} {H : ι → Mat n} {u : ι ↪ Fin p}
variable {S : Schedule n a (a × n × n) m}

variable [DecidableEq ι] [Nonempty a]

theorem cut_robust (hs : Suitable C H) (u : ι ↪ Fin p)
    (hr : Broad n (a × n × n) cap S) (k : Fin m) (hk : k.val + 1 < m) :
    let P := attach a C
    let W := Probes.directions a C H
    let F := responseAt S (sensor u H)
    let r := evaluation P P (F 0)
    let τ := deficit P W (cap k.val)
    r ∈ Set.Icc (0 : ℝ) 1 ∧
    ((Fintype.card a * (Fintype.card ι + 1) - cap k.val : ℕ) : ℝ) /
      (2 * Fintype.card a) ≤ τ ∧
    localScore P W u F ≤ margin m (Fintype.card ι) r τ := by
  obtain ⟨ω,_,R,hR,rfl⟩ := hr.finite
  have hq := hs.quality a
  have ht := hR.runs (bounded _ _)
  dsimp only
  have hz : experiment R u H 0 = output (R (fun _ => 1)) := by rw [experiment,sensor_zero]
  rw [show responseAt (result R) (sensor u H) = experiment R u H from rfl,hz]
  refine ⟨?_,pack_deficit hq.nominal hq.center hq.products hq.stable _,?_⟩
  · rw [eval_nominal]
    exact ⟨Score.mass_nonnegative _ _,Score.mass_bound hq.normalized.unit (normalized_paths ht)⟩
  simp only [localScore,(measured_partial ht u H _).deriv]
  exact hR.cut_bound hq (kick_balance hs.hermitian hs.balanced) k hk

omit [DecidableEq ι] [Nonempty a] in
theorem margin_mono {r u v : ℝ} (hr : 0 ≤ r) (h : u ≤ v) (m t : ℕ) :
    margin m t r v ≤ margin m t r u := by
  unfold margin
  linarith only [mul_le_mul_of_nonneg_left h hr]

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
