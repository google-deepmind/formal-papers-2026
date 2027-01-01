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

public import Papers.quantum_learning_and_measurement.StopBridgeJoint
public import Papers.quantum_learning_and_measurement.StopBridgeBenchmark

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One calibrated quantity, predeclared paths, and compact menus

The maximum over paths is inside the minimum over directions. The upper
bound includes quantum archives and adaptive instructions. A recorded
choice of fixed paths with a single sign per block attains the bound.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


namespace Declared.Schedules
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (σ : I → Segment E) (S : Schedules I)

/-- `simple` is given by `fun _ _ P => ∃ l ∈ S.paths, ∃ T, Fits σ l T ∧ QubitTree T P`. -/
def simple : Procedures E := fun _ _ P =>
  ∃ l ∈ S.paths, ∃ T, Fits σ l T ∧ QubitTree T P

/-- `all` is given by `fun _ _ P => Physical B S.paths P`. -/
def all (B : Blocks I E) : Procedures E := fun _ _ P => Physical B S.paths P

theorem allows {B : Blocks I E} (hb : Includes σ B)
    {Ω : Type} [Fintype Ω] {P : Ω → E → ℝ} (hd : Draw (S.simple σ) Ω P) :
    S.all B Ω P := by
  classical
  cases hd with
  | @mix ι f Z k w R _ hw ht hn =>
    have happ (i) : ∃ l ∈ S.paths, ∃ T, Fits σ l T ∧ QubitTree T (R i) := hn i
    choose l hl T hf hp using happ
    let H := fun i => w i • (1 : Mat Unit)
    have hh : POVM H := ⟨fun i => PosSemidef.one.smul (hw i).le, by
      rw [show H = _ from rfl, ← Finset.sum_smul, ht, one_smul]⟩
    have he (i) : rp (H i) 1 = w i := by simp [H,rp,trace_smul,Complex.real_smul]
    obtain ⟨C,hc,hc'⟩ := hh.instrument
    refine ⟨Unit,inferInstance,inferInstance,1,PosSemidef.one,by simp,?_⟩
    let Q (i) (z : Z i) (x : E) := w i * R i z x
    change Protocol B (Σ i, Z i) S.paths (fun _ => (1 : Mat Unit)) (fun y x => Q y.1 y.2 x)
    rw [← merge_tags Q]
    refine .process hc fun i => from_archive hb ?_ (hf i) (hl i)
    apply Archive.relabel
    have hu : (C i).push ∘ (fun _ : E => (1 : Mat Unit)) =
        fun _ => w i • (1 : Mat Unit) := by
      ext x
      simp only [Function.comp_apply, hc' i 1 PosSemidef.one, he]
    rw [hu]
    exact Archive.scale (hp i).starts (fun _ => w i)

theorem benchmark {B : Blocks I E} (hb : Includes σ B)
    (hu : ∀ v, Bounded B v (price σ v)) :
    Benchmark (S.simple σ) (S.all B) (S.attainable σ) (S.value σ) := by
  refine ⟨S.supports σ, ?_, fun h => S.allows σ hb h, fun h =>
    Physical.lawBound h hu (S.dominates σ)⟩
  intro z hz
  obtain ⟨l,hl,T,ht,hd⟩ := Set.mem_iUnion₂.mp hz
  obtain ⟨Ω,f,P,Y,hp,hm⟩ := hd.realized
  exact ⟨Ω,f,P,Y,⟨l,hl,T,ht,hp⟩,hp.physical.lawBound.toLaw,hm⟩

theorem sharp {B : Blocks I E} (hb : Includes σ B) (hu : ∀ v, Bounded B v (price σ v))
    (v : E) :
    IsGreatest {r : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ),
      Physical B S.paths P ∧ StopFilter.information (observe v P) = r} (S.value σ v) := by
  constructor
  · obtain ⟨T, ht, he⟩ := path_best σ v (S.best σ v)
    obtain ⟨Ω, f, P, hp, _, hf⟩ := T.attain v
    refine ⟨Ω,f,P,⟨Unit,inferInstance,inferInstance,1,PosSemidef.one,by simp,?_⟩,hf.trans he⟩
    exact from_archive hb hp.starts ht (S.best_mem σ v)
  · rintro _ ⟨_,_,_,hh,rfl⟩
    exact (hh.upper (hu v) (S.dominates σ v)).2.2

theorem joint : Benchmark (S.simple σ) (S.all (Joint σ)) (S.attainable σ) (S.value σ) :=
  S.benchmark σ (by intro i α f d Y h; exact h) (joint_bound σ)

theorem profile (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ v : E, g v = 1 ∧ (∀ w, g w = 1 → S.value σ v ≤ S.value σ w) ∧
      ((S.value σ v = 0 ∧ risks (S.all (Joint σ)) g = ∅) ∨
       (0 < S.value σ v ∧ IsLeast (risks (S.all (Joint σ)) g) (1 / S.value σ v) ∧
         1 / S.value σ v ∈ risks (Draw (S.simple σ)) g)) := (S.joint σ).exact g hg

end Declared.Schedules
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
