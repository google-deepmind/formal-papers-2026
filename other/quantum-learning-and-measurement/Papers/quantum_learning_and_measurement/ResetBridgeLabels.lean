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

public import Papers.quantum_learning_and_measurement.ResetBridgeLabelOptimize
public import Papers.quantum_learning_and_measurement.FisherLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite hidden-label bound on joint Fisher information

The restrictions apply to arbitrary positive product-normalized
measurements. No assumption about the order of the slots is made.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Labels

universe u v w
variable {n : Type u} [Fintype n] [DecidableEq n] {V : Submodule ℝ (Mat n)}
  {Ω : Type v} [Fintype Ω] {Λ : Type w} [Fintype Λ] {M : ℕ}


variable [Nonempty n] (s : Source Λ V) {H : Ω → Mat (Fin M → n)}

theorem Source.per_test (hv : traceless V) (hk : 0 < s.K)
    (hh : ∀ y, (H y).PosSemidef) (ht : normalized V (∑ y, H y)) :
    fisher H s.X s.D ≤ (M:ℝ)^2*s.J / (1 + ((M:ℝ)-1)*s.J/s.K) := by
  cases M with
  | zero => simp [fisher,tangent,rp]
  | succ M => simpa using s.record_finite hv hk hh ht

theorem Source.classical_test (hv : traceless V)
    (hh : ∀ y, (H y).PosSemidef) (ht : normalized V (∑ y, H y)) :
    fisher H s.X s.D ≤ M*s.K := by
  cases M with
  | zero => simp [fisher,tangent,rp]
  | succ M => simpa using s.record_upper hv hh ht

theorem Source.finite (hv : traceless V) (hk : 0 < s.K) (M : ℕ) :
    jAll V M s.X s.D ≤ (M:ℝ)^2*s.J / (1 + ((M:ℝ)-1)*s.J/s.K) :=
  jAll_le hv fun _ _ hh ht => s.per_test hv hk hh ht

theorem Source.classical (hv : traceless V) (M : ℕ) :
    jAll V M s.X s.D ≤ M*s.K :=
  jAll_le hv fun _ _ hh ht => s.classical_test hv hh ht

theorem Source.observable (hv : traceless V) (hk : 0 < s.K)
    {f : ℝ → Mat n} {t : ℝ} (hx : f t = s.X) (hf : HasDerivAt f s.D t)
    (hh : ∀ y, (H y).PosSemidef) (ht : normalized V (∑ y, H y)) :
    lawInformation H f t ≤ (M:ℝ)^2*s.J / (1 + ((M:ℝ)-1)*s.J/s.K) := by
  rw [lawInformation_eq (hx.symm ▸ s.nominal.1) hf hh,hx]
  exact s.per_test hv hk hh ht

theorem mixture (hv : traceless V) (M : ℕ) (p d : Λ → ℝ) (Z : Λ → Mat n)
    (hpos : ∀ z, 0 < p z) (hp : ∑ z, p z = 1) (hd : ∑ z, d z = 0)
    (hz : ∀ z, proc V (Z z)) {X D : Mat n}
    (hx : X = ∑ z, p z • Z z) (hs : D = ∑ z, d z • Z z)
    {K : ℝ} (he : K = ∑ z, (d z) ^ 2 / p z) (hk : 0 < K) :
    jAll V M X D ≤ M*K ∧
    jAll V M X D ≤ (M:ℝ)^2*jOne V X D / (1 + ((M:ℝ)-1)*jOne V X D/K) := by
  let r : Source Λ V := ⟨p,d,Z,hpos,hp,hd,hz⟩
  subst X D K
  exact ⟨r.classical hv M,r.finite hv hk M⟩

end QuantumLearning.Reset.Labels

end

end Papers.quantum_learning_and_measurement
