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

public import Papers.quantum_learning_and_measurement.ResetBridgePredictOptimal

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.CalibrationDecisions
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open QuantumLearning.Block.Lower
variable {G : Type} [Fintype G] [DecidableEq G]
  {r : Mat A → ℝ} {δ η : ℝ}
  {B : Procedures (Mat A)} {Y' : Mat A → Mat G} {H : Ω → Mat A}

/-- `archive` is given by `fun _ _ Q => Records.Future V L Q`. -/
def archive (V : Submodule ℝ (Mat A)) (L : Set (List ℕ)) : Procedures (Mat A) :=
  fun _ _ Q => Records.Future V L Q

/-- `stopped` is given by `fun _ _ Q => Renewal.Broad V L Q`. -/
def stopped (V : Submodule ℝ (Mat A)) (L : Set (List ℕ)) : Procedures (Mat A) :=
  fun _ _ Q => Renewal.Broad V L Q

omit [Nonempty A] in
theorem archive_law (hx : proc V X) (L : Set (List ℕ)) : Laws (archive V L) X := by
  intro Ω _ P h
  obtain ⟨Q,hq,he,_⟩ := Records.Future.reduce h hx hx
  simpa only [he] using hq.law hx

omit [Nonempty A] in
theorem stopped_law (hx : proc V X) (hl : Schedules m L) : Laws (stopped V L) X := by
  intro Ω _ P h
  obtain ⟨Q,hq,he,_⟩ := Renewal.Broad.endpoints h hl hx hx
  simpa only [he] using hq.law hx

omit [Nonempty A] in
theorem archive_iff (hx : proc V X) (hy : proc V Y) (he : 0 ≤ ε) :
    Accuracy (archive V L) X Y ε ↔ distance V L X Y ≤ ε := by
  rw [← Records.exact_distance hx hy]
  constructor
  · intro h
    refine Real.sSup_le ?_ he
    rintro _ ⟨Ω,_,P,d,hp,hd,rfl⟩
    exact h.bound (P := P) hp hd
  rw [Records.exact_distance hx hy]
  rintro h _ ⟨Ω,_,P,d,hp,hd,rfl⟩
  exact (Records.Future.bound hp hx hy hd).trans h

omit [Nonempty A] in
theorem stopped_iff (hx : proc V X) (hy : proc V Y) (hl : Schedules m L) (he : 0 ≤ ε) :
    Accuracy (stopped V L) X Y ε ↔ Renewal.dstop V L X Y ≤ ε := by
  constructor
  · intro h
    rw [Renewal.dstop,← Renewal.errors_eq hl hx hy]
    refine Real.sSup_le ?_ he
    rintro _ ⟨Ω,_,P,d,hp,hd,rfl⟩
    exact h.bound (P := P) hp hd
  rintro h _ ⟨Ω,_,P,d,hp,hd,rfl⟩
  exact (Renewal.Broad.bound hp hl hx hy hd).trans h

theorem segment (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hb : 0 < b) (hw : 0 ≤ w) (hl : Paths b L w) :
    Certified (archive V L) X Y (min 1 (√(10*w)*proxy V X Y b)) := by
  refine ⟨archive_law hx _,archive_law hy _,?_⟩
  exact (archive_iff hx hy (le_min zero_le_one
    (mul_nonneg (Real.sqrt_nonneg _) (proxy_nonneg _ _ _ _)))).mpr
    (Reuse.segment hv hx hy hb hw hl)

theorem renew_segment (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hl : Schedules m L) (hb : 0 < b) :
    Certified (stopped V L) X Y (min 1 (√(60*Renewal.price m b L)*proxy V X Y b)) := by
  refine ⟨stopped_law hx hl,stopped_law hy hl,?_⟩
  exact (stopped_iff hx hy hl (le_min zero_le_one
    (mul_nonneg (Real.sqrt_nonneg _) (proxy_nonneg _ _ _ _)))).mpr
    (Renewal.segment hv hx hy hl hb)

end QuantumLearning.Reset.CalibrationDecisions

end

end Papers.quantum_learning_and_measurement
