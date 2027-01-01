/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Forcing.FirstAtom

/-!
# All slope laws minimizing in an open interval of parameters

Each rounded law is supported on n consecutive integers. The start of
its support equals the floor of the shifted minimum of the original
support. This identifies the masses of every half-open unit interval.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

open MeasureTheory Filter _root_.Set
open scoped ENNReal Topology

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {l : ℝ}

variable {n : ℕ}

theorem optimal_law (hn : 2 ≤ n) (h₁ : cut (n + 1) < l) (h₂ : l < cut n)
    (hμ : Integrable (fun x => x) μ) (he : lawCost l μ = 2 * g l) :
    ∃ t, μ = atomic (weights n (profile n (argument l))) (locations n t) := by
  have hl := (cut_pos (Nat.succ_pos n)).trans h₁
  have hr (r : ℝ) := (integer_optimal_iff hn h₁ h₂).mp (equality_all hl hμ he r)
  obtain ⟨b, _, hb, _⟩ := hr 0
  have hbd : BddBelow μ.support :=
    ⟨(b : ℝ) - 0, fun _ hx => support_bound (fun j hj => hb j (.inl hj)) hx⟩
  let t := sInf μ.support
  have ht : IsLeast μ.support t :=
    ⟨μ.isClosed_support.csInf_mem (Measure.nonempty_support (NeZero.ne μ)) hbd,
      fun _ hx => csInf_le hbd hx⟩
  let w := weights n (profile n (argument l))
  have hw : Law w := (phase_optimal hn h₁.le h₂.le).toPath.law
  let : IsProbabilityMeasure (atomic w (locations n t)) := hw.atomic_probability _
  refine ⟨t, same_law (ν := atomic w (locations n t)) ?_⟩
  intro r j
  obtain ⟨a, ha, hz, hv⟩ := hr r
  have hs : ⌊t + r⌋ = a :=
    first_occupied ht (fun i hi => hz i (.inl hi)) ((ha a).mpr ⟨le_rfl, by omega⟩)
  rw [atoms_mass hw, hs]
  by_cases hj : j < a ∨ a + (n : ℤ) ≤ j
  · rw [hz _ hj]
    symm
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)
  let i : Fin n := ⟨(j - a).toNat, by omega⟩
  have hi : a + (i.val : ℤ) = j := by unfold i; simp; omega
  rw [Finset.sum_eq_single i, ite_eq_left hi]
  · have h := hv i.val i.isLt
    rw [hi] at h
    exact h.trans (profile_weights n (argument l) i.val).symm
  · intro k _ hki
    apply ite_eq_right
    intro hk
    exact hki (Fin.ext (by omega))
  simp

end Papers.HeineShephard.Arithmetic.Forcing
