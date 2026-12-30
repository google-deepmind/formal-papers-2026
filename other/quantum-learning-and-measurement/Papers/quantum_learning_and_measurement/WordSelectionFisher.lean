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

public import Papers.quantum_learning_and_measurement.WordSelectionAnswer

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One chosen word attains the tenth with a squared scheduling fraction
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate

open WordFamily WordArms WordContour

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, Nonempty (n i)] {slots : Ω → Finset ι} {S : Stream.Spaces n}
    {X Y D : ∀ i, Mat (n i)} {α : ℝ} {s m : ℕ}

variable {V U : ∀ i, Mat (n i)}
    (hv : ∀ i, traceless (S i)) {f : ℝ → ∀ i, Mat (n i)} {t l u : ℝ}
    (ht : t ∈ Set.Ioo l u) (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t)
    (hV : ∀ i, f t i = V i * (V i)ᴴ)
    (hU : ∀ i, Base (S i) (f t i) (D i) (V i) (U i))
    (hr : ∀ i F, tester (S i) F → rp F (D i) = 0)
    {M : ℝ}

variable [Fintype Ω] [Nonempty Ω] [DecidableEq ι] (O : Scheduler slots α)

/-- `schedule` is given by `(search (testScale O S V U) (steps m) (initial O S X D, initialWord O
S X D)).2`. -/
def schedule (S : Stream.Spaces n) (X D V U : ∀ i, Mat (n i)) (m : ℕ) : Ω :=
  (search (testScale O S V U) (steps m) (initial O S X D, initialWord O S X D)).2

include hv ht hp hf hV hU hr in
theorem chosen_score (hm : ∀ w, (slots w).card ≤ m) :
    α^2 * optimum slots S f t / 10 ≤
      WordFamily.score S (f t) D (slots (schedule O S (f t) D V U m)) := by
  have ha := price_answer hv ht hp hf hV hU hr O
  have ha' := warm hv (hp t ht) hV (fun i => (hU i).1) O hm (upper hv ht hp hf slots)
  exact choose_scale (m := m) ha (by simp [testScale]) _ ha'
    (fun w => score_nonneg _ _ _ _)

include hv ht hp hf hV hU hr in
theorem selected_information (hm : ∀ w, (slots w).card ≤ m)
    (d : Design (slots (schedule O S (f t) D V U m)) S f D t) :
    d.earned ∈ values slots S f t ∧ α^2 * optimum slots S f t / 10 ≤ d.earned :=
  ⟨d.mem slots _, (chosen_score hv ht hp hf hV hU hr O hm).trans d.score_le⟩

include hv ht hp hf in
theorem fisher_tenth (hm : ∀ w, (slots w).card ≤ m) :
    ∃ V U, (∀ i, f t i = V i * (V i)ᴴ) ∧
      (∀ i, Base (S i) (f t i) (D i) (V i) (U i)) ∧
      ∃ d : Design (slots (schedule O S (f t) D V U m)) S f D t,
        d.earned ∈ values slots S f t ∧ α^2 * optimum slots S f t / 10 ≤ d.earned := by
  obtain ⟨B,W,he,hd,hr'⟩ := Stream.curve_data ht hp hf
  choose C hc using fun i => base_exists (hv i) (he i) (hd i)
  obtain ⟨d⟩ := design hv ht hp hf (slots (schedule O S (f t) D B C m))
  exact ⟨B,C,he,hc,d,selected_information hv ht hp hf he hc hr' O hm d⟩

end QuantumLearning.WordSelection


end

end Papers.quantum_learning_and_measurement
