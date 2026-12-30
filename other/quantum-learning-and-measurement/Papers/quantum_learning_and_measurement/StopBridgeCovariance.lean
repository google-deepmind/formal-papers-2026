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

public import Papers.quantum_learning_and_measurement.StopBridgeLabelLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix QuantumLearning.CombFactor Finset
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.UnitaryMemory
open Phase.VectorMemory

variable {r p m h l : ℕ} {K : MatrixPath r p} {D : Matrix (Fin r) (Fin p) ℝ}
  {M : Matrix (Fin l) (Direction r) ℝ} {R : Matrix (Fin h) (Fin l) ℝ}
  {B : Matrix (Fin h) (Fin r) ℝ} {V : Matrix (Fin h) (Fin h) ℝ}
  {G : Matrix (Fin h) (Fin p) ℝ}

theorem Adapted.covariance (hk : Adapted K D) (hm : Mᵀ * M = 1)
    (hn : ∀ w, M w none ≠ 0) (hr : R * M = expanded B) (hc : R * Rᵀ = V)
    (hg : B * (((2 : ℝ) * m) • D) = G) :
    Estimates (repeatedLaw K M m) (ratioReport M R) G V := by
  have he := hk.labels hm m
  constructor
  · intro a
    rw [he.nominal]
    refine Eq.trans ?_ (show ∑ w, R a w * M w none = 0 from Matrix.ext_iff.mpr hr a none)
    refine sum_congr rfl fun w _ => ?_
    have hz := hn w
    unfold ratioReport
    field_simp
  · intro a b
    rw [he.nominal,← hc,Matrix.mul_apply]
    refine sum_congr rfl fun w _ => ?_
    have hz := hn w
    rw [Matrix.transpose_apply]
    unfold ratioReport
    field_simp
  intro a i
  rw [← hg,← label_response hn hr]
  exact HasDerivAt.fun_sum (fun w _ => (he.diff i w).mul_const (ratioReport M R a w))

variable {n : Type} [Fintype n] [DecidableEq n]
  {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
  {ρ : Mat n} {L : Matrix (Fin h) (Option (Fin p)) ℂ} {μ : Fin h → ℝ}

/-- All inter-call operations use one fixed rank-plus-one register.
The unobserved components are returned to the vacuum. -/
def RegisterReports (f : (Fin p → ℝ) → Mat n) (m r : ℕ) (μ : Fin h → ℝ)
    (G : Matrix (Fin h) (Fin p) ℝ) (V : Matrix (Fin h) (Fin h) ℝ) : Prop :=
  ∃ (l : ℕ) (W : Matrix (n × PureAux n r p) (Direction r) ℂ)
    (M : Matrix (Fin l) (Direction r) ℝ) (T : Fin h → Fin l → ℝ),
    Wᴴ * W = 1 ∧ Mᵀ * M = 1 ∧
    let P := repeatedLaw (controlledGate W f) M m
    (∀ w, 0 < P 0 w) ∧ reportedMean P T 0 = μ ∧ reportedGain P T = G ∧
      reportedCov P T = V ∧
      ∀ a i, HasDerivAt (fun t : ℝ => reportedMean P T (Pi.single i t) a) (G a i) 0

theorem Feasible.register (hu : Sensor f A) (hf : Feasible m A G V ρ L)
    (hr : G.rank = r) (μ : Fin h → ℝ) : RegisterReports f m r μ G V := by
  obtain ⟨B,W,D,hw,hk,hg,hv⟩ := hf.adapted hu hr
  obtain ⟨l,M,N,hh⟩ := panel_exists r h
  obtain ⟨R,hr',hc⟩ := hh.coefficients hv
  have he := hk.covariance hh.active hh.base hr' hc hg
  have hl := hk.labels hh.active m
  obtain ⟨T,hm,ht,hs,hd⟩ := he.translate hl.total μ
  refine ⟨l,W,M,T,hw,hh.active,?_,hm,ht,hs,hd⟩
  intro w
  rw [hl.nominal]
  exact sq_pos_of_ne_zero (hh.base w)

theorem RegisterReports.joint (hu : Sensor f A) (hr : RegisterReports f m r μ G V) :
    JointReports m f μ G V := by
  obtain ⟨l,W,M,T,hw,hm,_,ha,hg,hv,_⟩ := hr
  obtain ⟨J,hj,hl⟩ := repeated_joint hu hw hm m
  refine ⟨Fin l,inferInstance,J,T,hj,?_⟩
  rw [hl]
  exact ⟨ha,hg,hv⟩

theorem covariance_register_iff (hu : Sensor f A) (hm : 0 < m) :
    JointReports m f μ G V ↔ RegisterReports f m G.rank μ G V := by
  refine ⟨fun he => ?_,fun he => he.joint hu⟩
  obtain ⟨_,_,hf⟩ := (jointReports_iff_feasible hm hu).mp he
  exact hf.register hu rfl μ

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
