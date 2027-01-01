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

public import Papers.quantum_learning_and_measurement.UnitaryPureTester
public import Papers.quantum_learning_and_measurement.UnitaryReports

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The exact covariance region in the common tester model

A finite joint tester, the one-density Gram program, and the specific
purified circuit with a terminal isometry all give the same region of
attainable means, responses and covariances. The circuit uses a fixed
outcome space and has no zero-probability outcomes at the nominal point.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {n : Type} [Fintype n] [DecidableEq n] {m p r : ℕ}
  {A : Option (Fin p) → Mat n} {ρ : Mat n}
  {G : Matrix (Fin r) (Fin p) ℝ} {V : Matrix (Fin r) (Fin r) ℝ}
  {L : Matrix (Fin r) (Option (Fin p)) ℂ}

variable {f : (Fin p → ℝ) → Mat n} {Ω : Type} [Fintype Ω]

lemma JointTester.nonempty_input {H : Ω → Mat (Slots m n)}
    (ht : JointTester H) (hm : 0 < m) : Nonempty n := by
  by_contra hn
  have : IsEmpty n := not_nonempty_iff.mp hn
  have : IsEmpty (Slots m n) := ⟨fun s => isEmptyElim (s ⟨0,hm⟩).1⟩
  have he := ht.normalized _ (fun _ => unitary_channel (1 : Mat n) (by simp))
  simp [Matrix.trace] at he

/-- The exact centered-estimator program with the same notion of a
product-normalized tester on both sides of the construction. -/
theorem joint_estimates_iff (hm : 0 < m) (hs : Sensor f A) :
    (∃ (ω : Type) (_ : Fintype ω) (H : ω → Mat (Slots m n)) (Y : Fin r → ω → ℝ),
      JointTester H ∧ Estimates (outputLaw H f) Y G V) ↔
    ∃ ρ L, Feasible m A G V ρ L := by
  constructor
  · rintro ⟨ω,hω,H,Y,ht,he⟩
    have := ht.nonempty_input hm
    exact tester_feasible hm ht hs he
  · rintro ⟨ρ,L,hf⟩
    obtain ⟨B,R,Y,_,hb,hr,_,_,_,he⟩ := hf.sufficient hm hs
    obtain ⟨H,ht,hp⟩ := pureLaw_joint hm (hs.unitary 0) hb hr
    refine ⟨_,inferInstance,H,Y,ht,?_⟩
    rw [hp]
    exact he

lemma Estimates.translate {P : (Fin p → ℝ) → Ω → ℝ}
    {Y : Fin r → Ω → ℝ} (he : Estimates P Y G V) (hn : ∀ θ, ∑ y, P θ y = 1)
    (μ : Fin r → ℝ) :
    ∃ X : Fin r → Ω → ℝ, reportedMean P X 0 = μ ∧ reportedGain P X = G ∧ reportedCov P X = V ∧
      ∀ a i, HasDerivAt (fun t : ℝ => reportedMean P X (Pi.single i t) a) (G a i) 0 := by
  let X := fun a y => Y a y + μ a
  have hw (θ : Fin p → ℝ) (a : Fin r) :
      reportedMean P X θ a = reportedMean P Y θ a + μ a := by
    simp only [reportedMean, X, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hn, one_mul]
  have hμ (a : Fin r) : reportedMean P X 0 a = μ a := by
    rw [hw, reportedMean, he.centered, zero_add]
  have hx : centerReports P X = Y := by
    funext a y
    rw [centerReports, hμ]
    exact add_sub_cancel_right _ _
  have hd (a : Fin r) (i : Fin p) :
      HasDerivAt (fun t : ℝ => reportedMean P X (Pi.single i t) a) (G a i) 0 := by
    simp_rw [hw]
    exact (he.response a i).add_const (μ a)
  refine ⟨X,funext hμ,?_,?_,hd⟩
  · ext a i
    exact (hd a i).deriv
  · ext a b
    rw [reportedCov, Matrix.of_apply, hx]
    exact he.covariance a b

/-- Real reports with prescribed mean, derivative and covariance, on an
arbitrary finite joint tester. -/
def JointReports (m : ℕ) (f : (Fin p → ℝ) → Mat n) (μ : Fin r → ℝ)
    (G : Matrix (Fin r) (Fin p) ℝ) (V : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  ∃ (ω : Type) (_ : Fintype ω) (H : ω → Mat (Slots m n)) (Y : Fin r → ω → ℝ),
    JointTester H ∧ reportedMean (outputLaw H f) Y 0 = μ ∧
    reportedGain (outputLaw H f) Y = G ∧ reportedCov (outputLaw H f) Y = V

/-- The same requirements on the explicit circuit. Its two auxiliary
dimensions depend only on n, r and p. -/
def PureReports (m : ℕ) (f : (Fin p → ℝ) → Mat n) (μ : Fin r → ℝ)
    (G : Matrix (Fin r) (Fin p) ℝ) (V : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  ∃ (B : Matrix n (PureAux n r p) ℂ)
    (R : Matrix (PureOut (n × PureAux n r p)) (n × PureAux n r p) ℂ)
    (Y : Fin r → PureOut (n × PureAux n r p) → ℝ),
    ‖pureVec B‖ = 1 ∧ Rᴴ * R = 1 ∧ (∀ y, 0 < pureLaw m f B R 0 y) ∧
    reportedMean (pureLaw m f B R) Y 0 = μ ∧ reportedGain (pureLaw m f B R) Y = G ∧
    reportedCov (pureLaw m f B R) Y = V ∧
    ∀ a i, HasDerivAt (fun t : ℝ => reportedMean (pureLaw m f B R) Y (Pi.single i t) a)
      (G a i) 0

variable {μ : Fin r → ℝ}

theorem Feasible.pureReports (hf : Feasible m A G V ρ L) (hm : 0 < m)
    (hs : Sensor f A) (μ : Fin r → ℝ) : PureReports m f μ G V := by
  obtain ⟨B,R,Y,_,hb,hr,_,hn,hp,he⟩ := hf.sufficient hm hs
  obtain ⟨X,hμ,hg,hv,hd⟩ := he.translate hn μ
  exact ⟨B,R,X,hb,hr,hp,hμ,hg,hv,hd⟩

theorem PureReports.joint (hp : PureReports m f μ G V) (hm : 0 < m)
    (hs : Sensor f A) : JointReports m f μ G V := by
  obtain ⟨B,R,Y,hb,hr,_,hμ,hg,hv,_⟩ := hp
  obtain ⟨H,ht,hw⟩ := pureLaw_joint hm (hs.unitary 0) hb hr
  refine ⟨_,inferInstance,H,Y,ht,?_⟩
  rw [hw]
  exact ⟨hμ,hg,hv⟩

theorem jointReports_iff_feasible (hm : 0 < m) (hs : Sensor f A) :
    JointReports m f μ G V ↔ ∃ ρ L, Feasible m A G V ρ L := by
  constructor
  · rintro ⟨ω,hω,H,Y,ht,_,hg,hv⟩
    have := ht.nonempty_input hm
    rw [← hg, ← hv]
    exact reports_feasible hm ht hs Y
  · rintro ⟨ρ,L,hf⟩
    exact (hf.pureReports hm hs μ).joint hm hs

theorem jointReports_iff_pureReports (hm : 0 < m) (hs : Sensor f A) :
    JointReports m f μ G V ↔ PureReports m f μ G V := by
  refine ⟨fun h => ?_, fun h => h.joint hm hs⟩
  obtain ⟨ρ,L,hf⟩ := (jointReports_iff_feasible hm hs).mp h
  exact hf.pureReports hm hs μ

/-- Equality of the full covariance regions after scaling at fixed
response and arbitrary fixed nominal mean. -/
theorem jointReports_one_iff (hm : 0 < m) (hs : Sensor f A) :
    JointReports m f μ G V ↔ JointReports 1 f μ G ((m : ℝ) ^ 2 • V) := by
  rw [jointReports_iff_feasible hm hs, jointReports_iff_feasible (by decide : 0 < 1) hs]
  exact feasible_one_iff hm


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
