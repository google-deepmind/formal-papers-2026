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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockTensor

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Strong approximation by the amplified particle projections
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Series (bound)
variable {a b c t r : ℝ}
open QuantumLearning.Control.Setting
open QuantumLearning.Control.Readout (sendL send_le atom_eq)

omit [CompleteSpace H] in
theorem closed_limit (A : ℕ → Op H) (hA : ∀ k, ‖A k‖ ≤ 1) :
    IsClosed {v | Tendsto (fun k => A k v) atTop (𝓝 v)} := by
  refine isClosed_of_closure_subset fun v hv => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < ε/3 := by positivity
  obtain ⟨u,hu,huv⟩ := Metric.mem_closure_iff.mp hv (ε/3) hp
  change Tendsto (fun k => A k u) atTop (𝓝 u) at hu
  filter_upwards [Metric.tendsto_nhds.mp hu _ hp] with k hk
  refine (dist_triangle4 (A k v) (A k u) u v).trans_lt ?_
  have hb : dist (A k v) (A k u) ≤ dist v u := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact ((A k).le_of_opNorm_le (hA k) _).trans_eq (one_mul _)
  rw [dist_comm u v]
  linarith

omit [CompleteSpace H] in
theorem amplify_tends (A : ℕ → Op E) (hA : ∀ k, ‖A k‖ ≤ 1)
    (h : ∀ x, Tendsto (fun k => A k x) atTop (𝓝 x)) (v : Joint E H) :
    Tendsto (fun k => amplify (A k) v) atTop (𝓝 v) := by
  refine Completion.induction_on v (p := fun v => Tendsto
    (fun k => amplify (A k) v) atTop (𝓝 v))
    (closed_limit _ (fun k => (amplify_norm (A k)).trans (hA k))) ?_
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul x u =>
    change Tendsto (fun k => action (A k) 1 (atom x u)) atTop (𝓝 (atom x u))
    simp_rw [action_atom]
    exact ((pair u).continuous.tendsto _).comp (h x)
  | add _ _ h₁ h₂ =>
    simp_rw [Completion.coe_add,map_add]
    exact h₁.add h₂

/-- `ceiling` is given by `amplify (cut E q)`. -/
def ceiling (E H : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (q : ℕ) : Op (Joint (Space E) H) :=
  amplify (cut E q)

omit [CompleteSpace H] in
theorem ceiling_idem (q : ℕ) :
    ceiling E H q * ceiling E H q = ceiling E H q := by
  change action (cut E q) (1 : Op H) * action (cut E q) 1 = action (cut E q) 1
  rw [tensor_mul,cut_idem,one_mul]

omit [CompleteSpace H] in
theorem ceiling_contract (q : ℕ) : ‖ceiling E H q‖ ≤ 1 :=
  (amplify_norm (cut E q)).trans (cut_norm _)

omit [CompleteSpace H] in
theorem ceiling_dense (v : Joint (Space E) H) :
    Tendsto (fun k => ceiling E H k v) atTop (𝓝 v) :=
  amplify_tends _ cut_norm cut_tends v


end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
