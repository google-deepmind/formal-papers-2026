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

public import Papers.quantum_learning_and_measurement.StopBridgeSurvive

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}
open Phase.UnitaryMemory

open QuantumLearning.CombFactor

variable {r t s m : ℕ} {H B R : Type} [Fintype H] [Fintype B] [Fintype R]
  {ks : List ℕ} {K : MatrixPath p r} {D : Matrix (Fin p) (Fin r) ℝ}
  {X : H → Params r → Direction t → ℂ}
variable {n q : Type} [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
  {W : Matrix (n × q) (Direction p) ℂ}
  {f : Params r → Mat n} {A : Option (Fin r) → Mat n}

variable {h : ℕ} {μ : Fin h → ℝ} {G : Matrix (Fin h) (Fin r) ℝ}
  {V : Matrix (Fin h) (Fin h) ℝ} {ρ : Mat n}
  {L : Matrix (Fin h) (Option (Fin r)) ℂ}

/-- A register realization with an explicit controller, including its
probability on the discarded branches for all parameters. -/
def ScheduleReports (f : Params r → Mat n) (p : ℕ) (ks : List ℕ) (μ : Fin h → ℝ)
    (G : Matrix (Fin h) (Fin r) ℝ) (V : Matrix (Fin h) (Fin h) ℝ) : Prop :=
  ∃ (H : Type) (_ : Fintype H)
      (W : Matrix (n × PureAux n p r) (Direction p) ℂ)
      (Y : H → Params r → Direction 0 → ℂ) (T : Fin h → Option H → ℝ),
    Wᴴ * W = 1 ∧ Controlled (controlledGate W f) (ks ++ [0]) Y ∧
    survivalLaw Y 0 none = 0 ∧ reportedMean (survivalLaw Y) T 0 = μ ∧
    reportedGain (survivalLaw Y) T = G ∧ reportedCov (survivalLaw Y) T = V ∧
    ∀ a i, HasDerivAt (fun x : ℝ => reportedMean (survivalLaw Y) T (Pi.single i x) a)
      (G a i) 0

theorem ScheduleReports.joint (hu : Sensor f A) (hs : ScheduleReports f p ks μ G V) :
    JointReports (ks.length+1) f μ G V := by
  obtain ⟨H,hH,W,Y,T,hw,hy,_,ha,hg,hv,_⟩ := hs
  have hj' := hy.joint hu hw
  rw [List.length_append,List.length_singleton] at hj'
  obtain ⟨J,hj,hp⟩ := hj'
  refine ⟨_,_,J,T,hj,?_⟩
  rw [hp]
  exact ⟨ha,hg,hv⟩

theorem schedule_from_program (hu : Sensor f A) (hp : 0 < p) (hr : G.rank = p)
    (hf : Feasible (ks.length + 1) A G V ρ L) (μ : Fin h → ℝ) :
    ∃ C, ScheduleReports f p ks μ G C ∧ (multiplier p ks • V - C).PosSemidef := by
  obtain ⟨M,W,D,hw,hk,hg,hv⟩ := hf.adapted hu hr
  obtain ⟨H,hH,u,b,hc,hs⟩ := arrangement hp ks
  obtain ⟨Y,hy,hr'⟩ := hs.realize hk
  obtain ⟨h0,he⟩ := survival_estimates hc (div_pos (precision_pos hp _) (by positivity)) hr'
  have he' := restore M hg he
  obtain ⟨T,ha,hg',hv',hd⟩ := he'.translate (survival_total Y) μ
  refine ⟨_,⟨H,hH,W,Y,T,hw,hy,h0,ha,hg',hv',hd⟩,?_⟩
  rw [← smul_sub]
  exact hv.smul (multiplier_pos hp _).le

theorem schedule_emulate (hu : Sensor f A) (ks : List ℕ) (hp : 0 < p) (hr : G.rank = p)
    (hj : JointReports (ks.length + 1) f μ G V) :
    ∃ C, ScheduleReports f p ks μ G C ∧ (multiplier p ks • V - C).PosSemidef := by
  obtain ⟨_,_,hf⟩ := (jointReports_iff_feasible (Nat.succ_pos _) hu).mp hj
  exact schedule_from_program hu hp hr hf μ

end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
