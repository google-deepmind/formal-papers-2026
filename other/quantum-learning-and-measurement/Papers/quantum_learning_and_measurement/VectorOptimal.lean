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

public import Papers.quantum_learning_and_measurement.VectorDesign
public import Papers.quantum_learning_and_measurement.VectorFresh
public import Papers.quantum_learning_and_measurement.VectorGrowth

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Sharp trace and simultaneous variance for every finite register and query budget
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.VectorMemory


variable {p d m : ℕ}

theorem isotropic_design (hp : 0 < p) (hd : 0 < d) (m : ℕ) :
    ∃ (Ω : Type) (_inst : Fintype Ω) (P : Ω → Params p → ℝ), Achieved p d m P ∧
      infoMatrix P = (4 * f p (min p (d-1)) m / p : ℝ) • 1 := by
  by_cases h : 1 < d
  · obtain ⟨Ω,hΩ,P,ha,_,hf⟩ := positive_design hp h m
    exact ⟨Ω,hΩ,P,ha,hf⟩
  have hd1 : d = 1 := by omega
  subst d
  obtain ⟨H,hH,a,b,X,hf⟩ := fresh_exists hp m
  refine ⟨H,hH,_,Achieved.direct (by simp [TrivialMem]) hf.circuit,?_⟩
  rw [hf.info]
  have hp' : (0:ℝ) < p := by positivity
  simp only [Nat.sub_self,Nat.min_zero,f_classical]
  congr 1
  field_simp

/-- Full matrix, optimal trace and all direction variances are achieved
on an actual adaptive circuit and its differentiable probability law. -/
theorem optimal_experiment (hp : 0 < p) (hd : 0 < d) (hm : 0 < m) :
    ∃ (Ω : Type) (_inst : Fintype Ω) (P : Ω → Params p → ℝ) (T : Ω → Params p),
      Achieved p d m P ∧ RegularLaw P ∧ LocallyUnbiased P T ∧
      infoMatrix P = (4 * f p (min p (d-1)) m / p : ℝ) • 1 ∧
      traceFI P = 4 * f p (min p (d-1)) m ∧
      (∀ u : Params p, u ⬝ᵥ u = 1 →
         varianceAtZero P T u = p / (4 * f p (min p (d-1)) m)) := by
  obtain ⟨Ω,hΩ,P,ha,hf⟩ := isotropic_design hp hd m
  obtain ⟨T,ht,hv⟩ := precision_score hp (mul_pos (by norm_num) (f_pos hp hm _)) ha.bound.1 hf
  refine ⟨Ω,hΩ,P,T,ha,ha.bound.1,ht,hf,?_,hv⟩
  rw [traceFI,hf,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,Fintype.card_fin]
  have hp' : (0:ℝ) < p := by positivity
  field_simp

/-- `obtainable` is given by `{t | ∃ (Ω : Type) (_inst : Fintype Ω) (P : Ω → Params p → ℝ),
Achieved p d m P ∧ traceFI P = t}`. -/
def obtainable (p d m : ℕ) : Set ℝ :=
  {t | ∃ (Ω : Type) (_inst : Fintype Ω) (P : Ω → Params p → ℝ),
      Achieved p d m P ∧ traceFI P = t}

theorem maximum_trace (hp : 0 < p) (hd : 0 < d) (hm : 0 < m) :
    IsGreatest (obtainable p d m) (4 * f p (min p (d-1)) m) := by
  obtain ⟨Ω,hΩ,P,_,ha,_,_,_,he,_⟩ := optimal_experiment hp hd hm
  refine ⟨⟨Ω,hΩ,P,ha,he⟩,?_⟩
  rintro _ ⟨Ω,hΩ,P,ha,rfl⟩
  exact ha.bound.2

end Phase.VectorMemory


end

end Papers.quantum_learning_and_measurement
