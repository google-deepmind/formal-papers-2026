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

public import Papers.quantum_learning_and_measurement.WordFamilyUpper
public import Papers.quantum_learning_and_measurement.PaperAuditNineAssign
public import Papers.quantum_learning_and_measurement.PaperAuditNineAnalytic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The information of any admissible joint test is at most nine times the design score
-/

noncomputable section
namespace QuantumLearning.Nine

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordArms WordContour
    WordFamily
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate


variable {ι Ω : Type} {n : ι → Type} {A : Ω → Type}
    {slots : Ω → Finset ι} {S : Stream.Spaces n} {X D V U : ∀ i, Mat (n i)}
    {H : ∀ w, A w → Mat (Row n (slots w))}
    {B T : ∀ w, Mat (Row n (slots w))}
variable [Fintype Ω] [∀ w, Fintype (A w)] [∀ i, Fintype (n i)]
    [DecidableEq ι] [∀ i, DecidableEq (n i)] [∀ i, Nonempty (n i)]
variable {M : ℝ}

/-- Build the entire contour certificate from the actual positive effects,
without auxiliary assumptions on branch probabilities or derivatives. -/
theorem certificate_nine (h : Test slots S H) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hV : ∀ i, X i = V i * (V i)ᴴ)
    (hD : ∀ i, D i = U i * (V i)ᴴ + V i * (U i)ᴴ)
    (hr : ∀ i F, tester (S i) F → rp F (D i) = 0)
    (hM : 0 < M) (hm : ∀ w, score S X D (slots w) ≤ M ^ 2) :
    ∃ (W : ∀ i, Mat (n i)) (B : ∀ w, Mat (Row n (slots w))),
      (∀ i, D i = W i * (V i)ᴴ + V i * (W i)ᴴ) ∧
      (∀ w, (B w)ᴴ * B w = ∑ y, H w y) ∧
      Controlled slots M (fisher slots H X D) (amplitude slots B V W) := by
  have h0 (i : ι) (F : Mat (n i)) (hf : tester (S i) F) : (D i * F).trace = 0 := by
    rw [trace_mul_comm, ← trace_real hf.1.isHermitian (Stream.tangent_hermitian hD i),
      hr i F hf, Complex.ofReal_zero]
  obtain ⟨W,K,d,hw,hk,_,ha,hy⟩ := assign_prices (slots := slots) hv hx hV
    (fun i => ⟨U i,hD i⟩) h0 hM (fun w => phase_of_score hv hx hM.le (hm w))
  obtain ⟨B,hb⟩ := factors h.total_psd
  refine ⟨W,B,hw,hb,amplitude_entire slots B V W,h.nominal hx hV hb W,
    h.derivative_bound hV hw hb,K,_,d,hk,fun w => one_of_score hv hV hD (hm w),ha,?_⟩
  intro z
  obtain ⟨Y,hY⟩ := hy z
  have hz := h.weighted_norm (V := V) (U := W) (Y := Y) (z := z)
    (a := fun i => 1+angular (radius M) z*K i) hb (fun i => (hY i).1) (fun i => (hY i).2)
  exact hz

theorem fisher_lt_nine (h : Test slots S H) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hV : ∀ i, X i = V i * (V i)ᴴ)
    (hD : ∀ i, D i = U i * (V i)ᴴ + V i * (U i)ᴴ)
    (hr : ∀ i F, tester (S i) F → rp F (D i) = 0)
    (hM : 0 < M) (hm : ∀ w, score S X D (slots w) ≤ M ^ 2) :
    fisher slots H X D < 9*M^2 := by
  obtain ⟨_,_,_,_,hc⟩ := certificate_nine h hv hx hV hD hr hM hm
  exact measurement_bound hM hc

theorem fisher_le_nine (h : Test slots S H) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hV : ∀ i, X i = V i * (V i)ᴴ)
    (hD : ∀ i, D i = U i * (V i)ᴴ + V i * (U i)ᴴ)
    (hr : ∀ i F, tester (S i) F → rp F (D i) = 0)
    (hM : 0 ≤ M) (hm : ∀ w, score S X D (slots w) ≤ M ^ 2) :
    fisher slots H X D ≤ 9*M^2 := by
  apply measurement_bound_limit (slots := slots) (E := Space (fun w => Row n (slots w))) hM
  intro m h'
  obtain ⟨W,B,_,_,hc⟩ := certificate_nine h hv hx hV hD hr (hM.trans_lt h')
    (fun w => (hm w).trans (pow_le_pow_left₀ hM h'.le 2))
  exact ⟨amplitude slots B V W,hc⟩

/-- Upper bound for ordinary differentiated outcome laws, including
singular processes and words of probability zero. -/
theorem information_le_nine [Nonempty Ω] (h : Test slots S H)
    {f : ℝ → ∀ i, Mat (n i)} {t l u : ℝ}
    (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) :
    information slots H f t ≤ 9 * benchmark slots S (f t) D := by
  obtain ⟨V,U,hV,hD,hr⟩ := Stream.curve_data ht hp hf
  have he := Real.sq_sqrt (benchmark_nonneg slots S (f t) D)
  have h' := fisher_le_nine h hv (hp t ht) hV hD hr (Real.sqrt_nonneg _)
    (fun w => (score_le slots S (f t) D w).trans_eq he.symm)
  rwa [he, ← h.information_eq (hp t ht) hf] at h'

end QuantumLearning.Nine
end

end Papers.quantum_learning_and_measurement
