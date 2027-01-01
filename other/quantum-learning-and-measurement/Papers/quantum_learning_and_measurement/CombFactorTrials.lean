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

public import Papers.quantum_learning_and_measurement.CombFactorIntegrals

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact concave maximization on each finite space of trials

A normal-equation solution is a maximizer and the achieved value is
a rigorous lower bound against all physical protocol sequences.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

open MeasureTheory Real Module
open scoped Matrix.Norms.Elementwise

variable {E I : Type} [AddCommGroup E] [Module ℝ E] [Fintype I] [DecidableEq I]
    {F : Matrix I I ℂ} {J : ℂ → Matrix I I ℂ}
    {Z : E →ₗ[ℝ] (ℝ → Matrix I I ℂ)}

namespace TrialData
variable (h : TrialData κ F J Z)

/-- `L` in exact concave maximization on each finite space of trials. -/
def L : Dual ℝ E where
  toFun := linearScore κ F J Z
  map_add' v w := by
    simp only [linearScore, map_add, Pi.add_apply, linearTerm_add]
    rw [integral_add (h.linear_integrable v) (h.linear_integrable w), add_div]
  map_smul' c v := by
    simp only [linearScore, map_smul, Pi.smul_apply, linearTerm_smul, RingHom.id_apply,
      smul_eq_mul, integral_const_mul, mul_div_assoc]

include h in
omit [DecidableEq I] in
theorem gram_add (v w u : E) :
    gramScore κ F J Z (v+w) u = gramScore κ F J Z v u + gramScore κ F J Z w u := by
  classical
  simp only [gramScore, map_add, Pi.add_apply, gramTerm_add]
  rw [integral_add (h.gram_integrable v u) (h.gram_integrable w u), add_div]

omit [DecidableEq I] in
theorem gram_smul (c : ℝ) (v u : E) :
    gramScore κ F J Z (c • v) u = c * gramScore κ F J Z v u := by
  simp only [gramScore, map_smul, Pi.smul_apply, gramTerm_smul, integral_const_mul, mul_div_assoc]

/-- `B` in exact concave maximization on each finite space of trials. -/
def B : E →ₗ[ℝ] Dual ℝ E :=
  LinearMap.mk₂ ℝ (gramScore κ F J Z) h.gram_add (gram_smul (Z := Z) (F := F) (κ := κ) (J := J))
    (fun u v w => by rw [h.symm, h.gram_add, h.symm u v, h.symm u w])
    (fun c v w => by rw [h.symm, gram_smul, h.symm v w, smul_eq_mul])

/-- `design` is given by `⟨h.L, h.B, h.parts, h.symm, h.nonneg, h.null⟩`. -/
def design : QuadraticDesign (fun v => score κ F J (Z v)) :=
  ⟨h.L, h.B, h.parts, h.symm, h.nonneg, h.null⟩

include h in
omit [DecidableEq I] in
theorem concave : ConcaveOn ℝ Set.univ (fun v => score κ F J (Z v)) := by
  classical
  exact h.design.concave

include h in
omit [DecidableEq I] in
theorem maximum [FiniteDimensional ℝ E] :
    ∃ y, (∀ v, gramScore κ F J Z v y = linearScore κ F J Z v) ∧
      (∀ v, score κ F J (Z y) - score κ F J (Z v) = gramScore κ F J Z (v-y) (v-y)) ∧
      IsGreatest (Set.range (fun v => score κ F J (Z v))) (score κ F J (Z y)) ∧
      score κ F J (Z y) ∈ dualValues κ F J := by
  classical
  obtain ⟨y,hy,he,hm⟩ := h.design.maximum
  exact ⟨y,hy,he,hm,Z y,h.trials y,rfl⟩

end TrialData

theorem finite_lower_bound {J : Response P} (hk : 0 < κ) (hj : ContinuousOn J.top boundary)
    (hs : ∀ z ∈ boundary, (J.top z).PosSemidef) (t : Tester P G)
    [FiniteDimensional ℝ E] (Z : E →ₗ[ℝ] (ℝ → Sq P ℂ)) (hz : ∀ v, Admissible (Z v)) :
    ConcaveOn ℝ Set.univ (fun v => score κ t.F J.top (Z v)) ∧
      ∃ y, (∀ v, gramScore κ t.F J.top Z v y = linearScore κ t.F J.top Z v) ∧
        IsGreatest (Set.range (fun v => score κ t.F J.top (Z v))) (score κ t.F J.top (Z y)) ∧
        ∀ a ∈ protocolCosts κ J, score κ t.F J.top (Z y) ≤ a := by
  have h : TrialData κ t.F J.top Z := ⟨hk,t.positive,hj,hs,hz⟩
  obtain ⟨y,hy,_,hm,hd⟩ := h.maximum
  exact ⟨h.concave,y,hy,hm,fun _ ha => protocol_lower hk hj ha ⟨t.F,t.mem,hd⟩⟩

end QuantumLearning.CombFactor

end

end Papers.quantum_learning_and_measurement
