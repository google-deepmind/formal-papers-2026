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

public import Papers.quantum_learning_and_measurement.DustContrast

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Isolating equal positions by one component of the acceleration
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set Filter Topology
open scoped ComplexConjugate

/-- `IsolatedZero` is given by `∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc 0 T, |s-t| < δ → s ≠ t → f s ≠ 0`. -/
def IsolatedZero {X : Type} [Zero X] (f : ℝ → X) (T t : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc 0 T, |s-t| < δ → s ≠ t → f s ≠ 0

theorem first_isolation {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} {a : X} {t T : ℝ} (h : HasDerivAt f a t) (ha : a ≠ 0) :
    IsolatedZero f T t := by
  have hr := eventually_nhdsWithin_iff.mp (h.eventually_ne (c := 0) ha)
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hr
  exact ⟨δ,hδ,fun s _ hs hn => hd (by rwa [Real.dist_eq]) hn⟩

theorem rolle_point {T s t : ℝ} {f v : ℝ → ℝ}
    (h : ∀ r ∈ Icc 0 T, HasDerivAt f (v r) r)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hlt : s < t) (he : f s = f t) :
    ∃ r ∈ Ioo s t, v r = 0 := by
  have sub := Icc_subset_Icc hs.1 ht.2
  exact exists_hasDerivAt_eq_zero hlt
    (fun r hr => (h r (sub hr)).continuousAt.continuousWithinAt) he
    (fun r hr => h r (sub (Ioo_subset_Icc_self hr)))

theorem second_isolation {f v : ℝ → ℝ} {a t T : ℝ}
    (h : ∀ r ∈ Icc 0 T, HasDerivAt f (v r) r)
    (ht : t ∈ Icc 0 T) (hf : f t = 0) (hd : HasDerivAt v a t) (ha : a ≠ 0) :
    IsolatedZero f T t := by
  obtain ⟨δ,hδ,hv⟩ := first_isolation (T := T) hd ha
  refine ⟨δ,hδ,fun s hs hsδ hn hh => ?_⟩
  obtain ⟨u,w⟩ := abs_lt.mp hsδ
  rcases lt_or_gt_of_ne hn with hst | hts
  · obtain ⟨r,⟨hl,hr⟩,he⟩ := rolle_point h hs ht hst (hh.trans hf.symm)
    exact hv r ⟨hs.1.trans hl.le,hr.le.trans ht.2⟩
      (abs_lt.mpr ⟨by linarith, by linarith⟩) hr.ne he
  · obtain ⟨r,⟨hl,hr⟩,he⟩ := rolle_point h ht hs hts (hf.trans hh.symm)
    exact hv r ⟨ht.1.trans hl.le,hr.le.trans hs.2⟩
      (abs_lt.mpr ⟨by linarith, by linarith⟩) hl.ne' he

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
