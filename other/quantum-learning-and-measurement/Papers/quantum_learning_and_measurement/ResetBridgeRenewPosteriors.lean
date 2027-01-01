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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewAmplitude

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Reuse Reuse.Compete
open QuantumLearning.GatePair QuantumLearning.CombFactor Phase.UnitaryMemory

variable {A B D J : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype D] [Fintype J]
  {V : Submodule ℝ (Mat A)} {M : ℝ → Mat A} {X Y Z : Mat A}
  {m n k : ℕ} {L : Set (List ℕ)} {γ : GatePair.Angle}
variable {G Q : Gram} {ι : Type} [Fintype ι] {P : ι → Gram}
  {H : ι → Mat Bool} {u : ι → Mat A → ℝ} {r : Mat A → ℝ} {v : ℝ}

lemma measured_mass {T : Mat Bool} (x : Ket Bool) :
    rp (Tᴴ * T) (projector x) = (projector (act T x)).trace.re := by
  rw [rp,← projector_act,trace_mul_cycle T]

theorem posteriors [Nonempty ι] (hp : ((G.keep false).schur Q).Parts P) :
    ∃ H : ι → Mat Bool, POVM H ∧ ∀ i s,
      priorMass G s * rp (H i) (projector (Q.state s)) = priorMass (P i) s := by
  obtain ⟨K,hk,he⟩ := hp.instrument
  obtain ⟨T,ht,hw⟩ := (weighted_pair G Q).encode ((G.keep false).schur Q).code
    (Function.Embedding.refl Bool)
  refine ⟨fun i => (K i*T)ᴴ * (K i*T),⟨fun _ => posSemidef_conjTranspose_mul_self _,?_⟩,
    fun i s => ?_⟩
  · simp only [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_sum]
    simp only [← Matrix.mul_assoc,← Matrix.sum_mul,hk,Matrix.one_mul,ht]
  have hh := measured_mass (T := K i*T) (amplitude G Q s)
  rw [act_mul,hw,he,projection_trace,Complex.ofReal_re,weighted_projection,rp_smul] at hh
  exact hh

/-- `valueOf` is given by `G.b * (2*y-1) - G.a * (2*x-1)`. -/
def valueOf (G : Gram) (x y : ℝ) := G.b * (2*y-1) - G.a * (2*x-1)

/-- `earn` is given by `∑ i, G.b * rp (H i) (projector (Q.state true)) * (2 * u i Y - 1) - ∑ i,
G.a * rp (H i) (projector (Q.state false)) * (2 * u i X - 1)`. -/
def earn (G Q : Gram) (H : ι → Mat Bool) (u : ι → Mat A → ℝ) (X Y : Mat A) :=
  ∑ i, G.b * rp (H i) (projector (Q.state true)) * (2 * u i Y - 1) -
       ∑ i, G.a * rp (H i) (projector (Q.state false)) * (2 * u i X - 1)

omit [Fintype A] [DecidableEq A] in
theorem earn_eq (h : ∀ i s, priorMass G s * rp (H i) (projector (Q.state s)) =
    priorMass (P i) s) (u : ι → Mat A → ℝ) (X Y : Mat A) :
    earn G Q H u X Y = ∑ i, valueOf (P i) (u i X) (u i Y) := by
  rw [earn,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht : G.b * rp (H i) (projector (Q.state true)) = (P i).b := h i true
  have hf : G.a * rp (H i) (projector (Q.state false)) = (P i).a := h i false
  rw [ht,hf,valueOf]

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
