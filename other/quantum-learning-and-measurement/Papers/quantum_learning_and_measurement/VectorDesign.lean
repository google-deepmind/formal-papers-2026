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

public import Papers.quantum_learning_and_measurement.VectorMerge
public import Papers.quantum_learning_and_measurement.VectorPrecision

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Achievable local laws with a quantum register and arbitrary feedback
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.VectorMemory


open Module

variable {p m d : ℕ} {Ω : Type} [Fintype Ω] {P : Ω → Params p → ℝ}

/-- The set of attainable record laws, including finite adaptive
histories, arbitrary terminal instruments and stochastic reporting. -/
inductive Achieved (p d m : ℕ) : {Ω : Type} → [Fintype Ω] → (Ω → Params p → ℝ) → Prop
  | direct {H G : Type} [Fintype H] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
      [FiniteDimensional ℂ G] (hd : finrank ℂ G ≤ d)
      {X : H → Params p → G} (hc : Adaptive p G m X) :
      Achieved p d m (fun h θ => ‖X h θ‖^2)
  | observed {Ω H G F : Type} [Fintype Ω] [Fintype H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F] (hd : finrank ℂ G ≤ d)
      {X : H → Params p → G} (hc : Adaptive p G m X)
      {B : H → Type} [∀ h, Fintype (B h)] (A : ∀ h, Instrument G F (B h))
      (R : Reporting (Σ h, B h) Ω) :
      Achieved p d m (recordLaw (fun a θ => ‖process X A a θ‖ ^ 2) R)

theorem Achieved.bound (ha : Achieved p d m P) :
    RegularLaw P ∧ traceFI P ≤ 4 * f p (min p (d-1)) m := by
  cases ha with
  | direct hd hc => exact ⟨adaptive_regular hc,adaptive_trace hd hc⟩
  | observed hd hc A R => exact ⟨measured_regular hc A R,measured_trace hd hc A R⟩

theorem Achieved.variance (ha : Achieved p d m P) (hp : 0 < p) (hm : 0 < m)
    {T : Ω → Params p} (hT : LocallyUnbiased P T) :
    ∃ u, u ⬝ᵥ u = 1 ∧ (p:ℝ) / (4 * f p (min p (d-1)) m) ≤ varianceAtZero P T u :=
  precision_lower hp (mul_pos (by norm_num) (f_pos hp hm _)) ha.bound.1 ha.bound.2 hT

theorem positive_design (hp : 0 < p) (hd : 1 < d) (m : ℕ) :
    ∃ (Ω : Type) (_inst : Fintype Ω) (P : Ω → Params p → ℝ),
      Achieved p d m P ∧
      Fintype.card Ω = p * (min p (d-1)+1) ∧
      infoMatrix P = (4 * f p (min p (d-1)) m / p : ℝ) • 1 := by
  let _ : NeZero p := ⟨hp.ne'⟩
  let k := min p (d-1)
  have hk : k ≤ p := min_le_left _ _
  let S := Finset.univ.map (Fin.castLEEmb hk)
  have hs : S.card = k := by simp [S]
  have hs' : 0 < S.card := by rw [hs]; exact lt_min hp (by omega)
  obtain ⟨H,hH,l,u,X,ht⟩ := tracks_exist hs' m
  refine ⟨Fin p × Option S,inferInstance,compressedLaw X l,?_,?_,?_⟩
  · have hd' : finrank ℂ (Register S) ≤ d := by simp [Register,hs,k]; omega
    exact Achieved.observed hd' ht.circuit (B := fun _ => Option S)
      (fun _ => lastRead S) (lastReport S l)
  · simp [hs,k]
  simpa only [hs,k] using ht.merged_matrix hs'

end Phase.VectorMemory


end

end Papers.quantum_learning_and_measurement
