module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Transfer.LoadBound

/-!
# Normed objects in Section 5

Spatially weighted norms are supplied by the discretization, exactly as in
Section 2. They are seminorms with definiteness recorded for H, X, F and the
control space Y; observations and differential expressions can have kernels.
`derivative j t v` means ‖θ(t) 𝒟_{j+1}v‖, and `gradient k t v` means
‖θ(t) D^k v‖. Their order relation is an explicit bridge below, never inferred
merely from these names. These are functions of the actual reconstructed and
continuous states, not independent scalar energies. Concrete spatial/PDE
realizations remain part of the downstream manuscript assumptions.
-/
public noncomputable section

open scoped BigOperators
namespace Papers.arxiv_2610_02983
variable {H X F Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup Y] [Module ℝ Y]

/-- The time weight and families of seminorms measuring discrete data, continuous states and
observations in the transfer estimate. -/
structure TransferGeometry (V : Submodule ℝ H) (X F Y : Type*)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup Y] [Module ℝ Y]
    (a : CarlemanExponents) where
  /-- The time weight supplying the powers in the continuous and nodal Carleman estimates. -/
  weight : TimeWeight
  /-- The time-dependent seminorm measuring a discrete state in `X`. -/
  state : ℝ → Seminorm ℝ X
  /-- The time-dependent seminorm measuring the discrete load in `F`. -/
  load : ℝ → Seminorm ℝ F
  /-- The time-dependent seminorm of a control or discrete observation in `Y`. -/
  control : ℝ → Seminorm ℝ Y
  /-- The time-dependent spatial seminorm of a state in the ambient Hilbert space `H`. -/
  space : ℝ → Seminorm ℝ H
  /-- The time-dependent observation seminorm of a state in the ambient space `H`. -/
  observation : ℝ → Seminorm ℝ H
  /-- The time-dependent seminorms of the derivative terms entering the Carleman state energy. -/
  derivative : Fin a.m → ℝ → Seminorm ℝ V
  /-- The time-dependent family of gradient seminorms indexed by orders zero through `a.m` in
  the graph quantity. -/
  gradient : Fin (a.m + 1) → ℝ → Seminorm ℝ V
  state_definite : ∀ t x, state t x = 0 → x = 0
  load_definite : ∀ t x, load t x = 0 → x = 0
  control_definite : ∀ t x, control t x = 0 → x = 0
  space_definite : ∀ t x, space t x = 0 → x = 0
  observation_le : ∀ t x, observation t x ≤ space t x
  gradient_zero : ∀ t v, gradient 0 t v = space t (v : H)

namespace TransferGeometry
variable {V : Submodule ℝ H} {a : CarlemanExponents}
  (p : TransferGeometry V X F Y a) (g : TimeGrid)

/-- Samples a time-indexed family of seminorms at the nodes of `g`. -/
@[expose]
def node (_p : TransferGeometry V X F Y a) (g : TimeGrid) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℝ → Seminorm ℝ E) :
    g.Index → Seminorm ℝ E := fun i => s (g.nodeTime i)

/-- The discrete weighted energy summing nodal state terms and derivative terms of the
reconstructed nodal states. -/
@[expose] def nodeEnergy (r : Reconstruction V X) (z : g.Sequence X) : ℝ :=
  g.powerSq (p.weight.nodes g) a.c₀ (p.node g p.state) z +
    ∑ j, g.powerSq (p.weight.nodes g) (a.c j) (p.node g (p.derivative j)) (fun i => r.R (z i))

/-- The weighted energy of a continuous trajectory, summing its spatial state term and its
derivative terms. -/
@[expose] def continuousEnergy (u : ℝ → V) : ℝ :=
  timeSq g p.weight.q a.c₀ p.space (fun t => (u t : H)) +
    ∑ j, timeSq g p.weight.q (a.c j) (p.derivative j) u

/-- The squared graph quantity summing the weighted gradient seminorms at orders zero through
`a.m`. -/
@[expose] def graphSq (s : ℝ) (u : ℝ → V) : ℝ :=
  ∑ k : Fin (a.m + 1), timeSq g p.weight.q
    (2 * (a.m - k.val : ℕ) + s) (p.gradient k) u

/-- The time step times the sum of squared nodal load seminorms along the sequence `f`. -/
@[expose] def loadSq (f : g.Sequence F) : ℝ := g.weightedSq (p.node g p.load) f

/-- The squared discrete observation cost of `Bstar (z i)` with the observation power of the
nodal weight. -/
@[expose] def observationSq (Bstar : X →ₗ[ℝ] Y) (z : g.Sequence X) : ℝ :=
  g.powerSq (p.weight.nodes g) a.o (p.node g p.control) (fun i => Bstar (z i))

/-- The trajectory obtained by extending the nodal sequence using orientation `s` and applying
`r.R` at each time. -/
@[expose]
def reconstruction (_p : TransferGeometry V X F Y a) (g : TimeGrid) (r : Reconstruction V X)
    (s : Orientation) (z : g.Sequence X) : ℝ → V :=
  fun t => r.R (s.extension g z t)

/-- The domain-valued periodic weak trajectory viewed in `V` through the given inclusion. -/
@[expose]
def trajectory (_p : TransferGeometry V X F Y a) (g : TimeGrid) {D : Submodule ℝ H} {A : D →ₗ[ℝ] H}
    (hDV : D ≤ V)
    (u : PeriodicWeakTrajectory g D A) : ℝ → V :=
  fun t => D.inclusion hDV (u.domainValue t)

/-- The trajectory in `V` obtained by subtracting the reconstructed nodal states from the
continuous trajectory. -/
@[expose] def error {D : Submodule ℝ H} {A : D →ₗ[ℝ] H} (hDV : D ≤ V)
    (u : PeriodicWeakTrajectory g D A) (r : Reconstruction V X)
    (s : Orientation) (z : g.Sequence X) : ℝ → V :=
  p.trajectory g hDV u - p.reconstruction g r s z

/-- The actual derivative error sum, before using B4. -/
@[expose] def derivativeError (e : ℝ → V) : ℝ :=
  ∑ j, timeSq g p.weight.q (a.c j) (p.derivative j) e

/-- The sum of weighted squared spatial and observation errors and the squared spatial error
multiplied by the frozen potential. -/
@[expose] def lowerErrors (s : Orientation) (μ : g.Sequence ℝ) (e : ℝ → V) : ℝ :=
  timeSq g p.weight.q a.c₀ p.space (fun t => (e t : H)) +
  timeSq g p.weight.q a.o p.observation (fun t => (e t : H)) +
  timeSq g p.weight.q 0 p.space (fun t => s.extension g μ t • (e t : H))

omit [CompleteSpace H] in
theorem nodeEnergy_nonneg (r : Reconstruction V X) (z : g.Sequence X) :
    0 ≤ p.nodeEnergy g r z := by
  apply add_nonneg (g.powerSq_nonneg _ (fun _ => p.weight.nonneg _) _ _ _)
  exact Finset.sum_nonneg fun _ _ => g.powerSq_nonneg _ (fun _ => p.weight.nonneg _) _ _ _

omit [CompleteSpace H] in
theorem zeroth_le_nodeEnergy (r : Reconstruction V X) (z : g.Sequence X) :
    g.powerSq (p.weight.nodes g) a.c₀ (p.node g p.state) z ≤ p.nodeEnergy g r z := by
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg fun _ _ => g.powerSq_nonneg _ (fun _ => p.weight.nonneg _) _ _ _

end TransferGeometry
end Papers.arxiv_2610_02983

public noncomputable section
namespace Papers.arxiv_2610_02983.TransferGeometry
open scoped BigOperators
variable {H X F Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup Y] [Module ℝ Y]
  {V : Submodule ℝ H} {a : CarlemanExponents}
  (p : TransferGeometry V X F Y a) (g : TimeGrid)

omit [CompleteSpace H] in
theorem continuousEnergy_sub_le (u v : ℝ → V)
    (hu₀ : TimeSquareIntegrable g p.weight.q a.c₀ p.space (fun t => (u t : H)))
    (hv₀ : TimeSquareIntegrable g p.weight.q a.c₀ p.space (fun t => (v t : H)))
    (huD : ∀ j, TimeSquareIntegrable g p.weight.q (a.c j) (p.derivative j) u)
    (hvD : ∀ j, TimeSquareIntegrable g p.weight.q (a.c j) (p.derivative j) v) :
    p.continuousEnergy g (u - v) ≤ 2 * (p.continuousEnergy g u + p.continuousEnergy g v) := by
  have h₀ := timeSq_sub_le g p.weight.q p.weight.nonneg a.c₀ p.space
    (fun t => (u t : H)) (fun t => (v t : H)) hu₀ hv₀
  have hD := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    timeSq_sub_le g p.weight.q p.weight.nonneg (a.c j) (p.derivative j) u v (huD j) (hvD j)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hD
  change _ + _ ≤ _
  dsimp only [continuousEnergy]
  have heq : (fun t => ((u - v) t : H)) = (fun t => (u t : H)) - (fun t => (v t : H)) := rfl
  rw [heq]
  linarith

end Papers.arxiv_2610_02983.TransferGeometry

end
