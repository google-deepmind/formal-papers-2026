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

public import Papers.quantum_learning_and_measurement.PaperAuditJointMargin

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A common comparison for the full family of directional derivatives
-/

noncomputable section
namespace QuantumLearning.Several

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open Nine WordArms WordContour
variable {ι Ω : Type} {n : ι → Type} {A : Ω → Type}
    {slots : Ω → Finset ι} {S : Stream.Spaces n} {X D V U : ∀ i, Mat (n i)}
    {H : ∀ w, A w → Mat (Row n (slots w))}
    {B T : ∀ w, Mat (Row n (slots w))}
variable [Fintype Ω] [∀ w, Fintype (A w)] [∀ i, Fintype (n i)]
    [DecidableEq ι] [∀ i, DecidableEq (n i)] [∀ i, Nonempty (n i)]
variable {M : ℝ}

theorem fisher_cap (h : Test slots S H) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hV : ∀ i, X i = V i * (V i)ᴴ)
    (hD : ∀ i, D i = U i * (V i)ᴴ + V i * (U i)ᴴ)
    (hr : ∀ i F, tester (S i) F → rp F (D i) = 0)
    (hM : 0 ≤ M) (hm : ∀ w, score S X D (slots w) ≤ M ^ 2) :
    fisher slots H X D ≤ 8.982*M^2 := by
  apply strict_limit (slots := slots) (E := Space (fun w => Row n (slots w))) hM
  intro m h'
  obtain ⟨W,B,_,_,hc⟩ := certificate_nine h hv hx hV hD hr (hM.trans_lt h')
    (fun w => (hm w).trans (pow_le_pow_left₀ hM h'.le 2))
  exact ⟨amplitude slots B V W,hc⟩

/-- Upper bound for ordinary differentiated outcome laws, including
singular processes and words of probability zero. -/
theorem information_cap [Nonempty Ω] (h : Test slots S H)
    {f : ℝ → ∀ i, Mat (n i)} {t l u : ℝ}
    (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) :
    information slots H f t ≤ 8.982 * benchmark slots S (f t) D := by
  obtain ⟨V,U,hV,hD,hr⟩ := Stream.curve_data ht hp hf
  have he := Real.sq_sqrt (benchmark_nonneg slots S (f t) D)
  have h' := fisher_cap h hv (hp t ht) hV hD hr (Real.sqrt_nonneg _)
    (fun w => (score_le slots S (f t) D w).trans_eq he.symm)
  rwa [he, ← h.information_eq (hp t ht) hf] at h'

end QuantumLearning.Several
end

end Papers.quantum_learning_and_measurement
