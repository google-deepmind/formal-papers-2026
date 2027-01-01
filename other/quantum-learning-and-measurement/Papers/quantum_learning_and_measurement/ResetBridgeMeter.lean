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

public import Papers.quantum_learning_and_measurement.ResetBridgeOptimalInfo

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Block experiments with no intertrial memory or one retained qubit
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}

open QuantumLearning.StopBridge
open scoped Kronecker
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → Mat n} {A : E →L[ℝ] Mat n} {v : E}
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]
variable {L : Set (List ℕ)} {l : List ℕ} {P : Ω → E → ℝ}


/-- `binary` is given by `if i then p x else 1-p x`. -/
def binary (p : E → ℝ) (i : Bool) (x : E) := if i then p x else 1-p x

/-- `probability` is given by `(1 + (u * (f x * Z).trace^m).re)/2`. -/
def probability (m : ℕ) (Z : Mat n) (u : ℂ) (f : E → Mat n) (x : E) :=
  (1 + (u * (f x * Z).trace^m).re)/2

/-- Meter in block experiments with no intertrial memory or one retained qubit. -/
inductive Meter (V : Submodule ℝ (Mat n)) (f : E → Mat n) (m : ℕ) : Procedures E
  | fresh {ι : Type} [Fintype ι] {G : ι → Mat n} (hg : ∀ i, (G i).PosSemidef)
      (ht : tester V (∑ i, G i)) (hb : testerFloor n ≤ ∑ i, G i) :
      Meter V f m (Fin m → ι) (outcomes (Phase.Metrology.independent m G) f)
  | phase {Z : Mat n} {u : ℂ} (hz : cross V Z) (hu : u * conj u = 1) :
      Meter V f m Bool (binary (probability m Z u f))

omit [Nonempty n] [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma binary_effects {Z : Mat n} {u : ℂ} {H K : Mat (Fin M → n)}
    (hf : ∀ x, proc V (f x)) (hj : joint V H K)
    (he : ∀ Y, proc V Y → rp H (copies M Y) = (1 + (u * (Y * Z).trace ^ M).re) / 2) :
    binary (probability M Z u f) = outcomes (bitEffects H K) f := by
  funext i x
  cases i
  · change 1-((1+(u*(f x*Z).trace^M).re)/2) = rp K (copies M (f x))
    rw [← he _ (hf x)]
    exact sub_eq_of_eq_add (hj.bit_total (hf x) |>.symm.trans (add_comm _ _))
  · exact (he _ (hf x)).symm

omit [Nonempty n] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Meter.test (h : Meter V f M Ω P) (hf : ∀ x, proc V (f x)) :
    tests V f M Ω P := by
  cases h with
  | fresh hg ht _ =>
    exact ⟨_,independent_psd _ hg,independent_normalized _ ht,rfl⟩
  | @phase Z u hz hu =>
    obtain ⟨F,G,hF,hG,hb⟩ := hz
    have hj := quadrature_joint M hF hG hb hu
    exact ⟨_,hj.bit_test.1,hj.bit_test.2,binary_effects hf hj
      (fun _ hy => quadrature_probability M hF hG hy Z u)⟩

omit [Nonempty n] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Run.tests_of_meter (hp : Run (Meter V f) l P) (hf : ∀ x, proc V (f x)) :
    Run (tests V f) l P := hp.transfer (fun _ _ _ _ _ h => h.test hf)

omit [Nonempty n] in
theorem Surface.meter (h : Surface V f A) (hp : Meter V f M Ω P) : Law P :=
  h.test (hp.test h.valid)

theorem Surface.setting (h : Surface V f A) (v : E) (hm : 0 < M) :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ),
      Meter V f M Ω P ∧ two V f A v M ≤ earned P v := by
  have ht : (0:ℝ) ∈ Set.Ioo (-1) 1 := by norm_num
  have hp (x : ℝ) (_ : x ∈ Set.Ioo (-1) 1) : proc V (StopBridge.line v f x) :=
    h.valid (x • v)
  unfold two design
  rcases le_total (R V M (f 0) (A v)^2) (M*jStar V (f 0) (A v)) with hle|hle
  · obtain ⟨G,_,_,hg,hg',hb,_,_,_,he,_⟩ := attained_curve_designs h.proper ht hp (h.slope v) hm
    rw [at_origin] at he
    rw [max_eq_left hle]
    exact ⟨_,_,_,Meter.fresh hg hg' hb,he.ge⟩
  · obtain ⟨_,U,W,hU,hW⟩ := h.tangent_data v
    obtain ⟨Z,hz,hy,he⟩ := R_attained M h.proper (h.valid 0) (A v)
    obtain ⟨u,H,K,hu,hj,hp',_,hb⟩ :=
      R_fisher_of_optimizer (h.valid 0) hU ⟨W,hW⟩ h.proper hm hz hy he
    refine ⟨_,_,_,Meter.phase hz hu,?_⟩
    rw [max_eq_right hle,binary_effects h.valid hj hp',h.outcome_info hj.bit_test.1]
    exact hb

end Precision
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
