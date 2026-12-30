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

public import Papers.quantum_learning_and_measurement.StopBridgeAllSamples

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter MeasureTheory Finset
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Phase.Certification.Integrated.Sampling
variable {A B C T U Ω : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    {n : ℕ} {f : A → B} {g : B → C}


/-- `Flat` is given by `∀ (r : ℝ) (x y : A), f (r • x + y) = r • f x + f y - r • f 0`. -/
def Flat (f : A → B) :=
  ∀ (r : ℝ) (x y : A), f (r • x + y) = r • f x + f y - r • f 0

theorem Small.pull {F : T → B} (h : Small F) (φ : U → T) : Small (fun t => F (φ t)) := by
  apply Submodule.FG.of_le h
  exact Submodule.span_mono (by rintro _ ⟨t,rfl⟩; exact ⟨φ t,rfl⟩)

theorem Small.flat [FiniteDimensional ℝ A] {F : A → T → B}
    (h : ∀ x, Small (F x)) (hl : ∀ t, Flat (fun x => F x t)) :
    Small (fun p : A × T => F p.1 p.2) := by
  let b := Module.finBasis ℝ A
  let M := fun x => Submodule.span ℝ (Set.range (F x))
  let N := M 0 ⊔ ⨆ i, M (b i)
  have hfg : N.FG := Submodule.FG.sup (h 0) (Submodule.fg_iSup _ (fun i => h (b i)))
  apply hfg.of_le
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x,t⟩,rfl⟩
  change F x t ∈ N
  have h₀ : F 0 t ∈ N := (show M 0 ≤ N from le_sup_left) (Submodule.subset_span ⟨t,rfl⟩)
  have hx : x ∈ Submodule.span ℝ (Set.range b) := by rw [b.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact (show M (b i) ≤ N from (le_iSup (fun i => M (b i)) i).trans le_sup_right)
      (Submodule.subset_span ⟨t,rfl⟩)
  | zero => exact h₀
  | add x y _ _ hx hy =>
    have he := hl t 1 x y
    simp only [one_smul] at he
    rw [he]
    exact N.sub_mem (N.add_mem hx hy) h₀
  | smul r x _ hx =>
    have he := hl t r x 0
    simp only [add_zero] at he
    rw [he]
    exact N.sub_mem (N.add_mem (N.smul_mem r hx) h₀) (N.smul_mem r h₀)

theorem Flat.comp (hg : Flat g) (hf : Flat f) : Flat (fun x => g (f x)) := by
  intro r x y
  dsimp only
  rw [hf]
  have h : g (r • f x + f y - r • f 0) = r • g (f x) + g (f y) - r • g (f 0) := by
    have e := hg r (f 0) (r • f x + f y - r • f 0)
    rw [show r • f 0 + (r • f x + f y - r • f 0) = r • f x + f y by abel, hg r (f x) (f y)] at e
    exact ((sub_eq_iff_eq_add').mpr (sub_left_inj.mp e)).symm
  exact h

end Phase.Certification.Integrated.Sampling
end

end Papers.quantum_learning_and_measurement
