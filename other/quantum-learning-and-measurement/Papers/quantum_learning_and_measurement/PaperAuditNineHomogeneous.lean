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

public import Papers.quantum_learning_and_measurement.PaperAuditNineList
public import Papers.quantum_learning_and_measurement.ResetBridgeTen

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Repetition on a single device with a fixed physical readout
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}


variable {f : ℝ → Mat n} {t l r : ℝ}

theorem bounds_nine (hv : traceless V) (ht : t ∈ Set.Ioo l r)
    (hp : ∀ x ∈ Set.Ioo l r, proc V (f x)) (hf : HasDerivAt f D t) (hm : 1 ≤ M) :
    design V (f t) D M ≤ jAll V M (f t) D ∧
    jAll V M (f t) D ≤ 9 * design V (f t) D M := by
  have hx := hp t ht
  obtain ⟨U,hU⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hx.1.nonneg
  rw [star_eq_conjTranspose] at hU
  obtain ⟨_,_,hd,_,_,_⟩ := curve_data ht hp hf hU
  constructor
  · obtain ⟨G,H,K,_,_,_,_,_,_,he,_,hi,_,hj⟩ := attained_curve_designs hv ht hp hf hm
    exact le_trans (max_le_max he.ge hi) hj
  · have h := (Nine.list_nine (n := fun _ : Fin M => n) (S := fun _ => V)
      (D := fun _ => D) (f := fun x _ => f x)
      (fun _ => hv) ht (fun x hx _ => hp x hx) (fun _ => hf)).2
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      word_information] at h
    have hn : 0 ≤ wordR V M (f t) D := Phase.Stream.rSigma_nonneg
      (n := fun _ : Fin M => n) (fun _ => hv) (fun _ => hx) (fun _ => hd)
    exact h.trans (mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (pow_le_pow_left₀ hn (phase_shrink hv hx hm D) 2)) (by norm_num))

theorem factor_nine (hv : traceless V) (ht : t ∈ Set.Ioo l r)
    (hp : ∀ x ∈ Set.Ioo l r, proc V (f x)) (hf : HasDerivAt f D t) (hm : 1 ≤ M) :
    let J := sSup {j | ∃ (q : ℕ) (H : Fin q → Mat (Fin M → n)),
      (∀ i, (H i).PosSemidef) ∧ normalized V (∑ i, H i) ∧ j = lawInformation H f t}
    design V (f t) D M ≤ J ∧ J ≤ 9 * design V (f t) D M := by
  dsimp only
  rw [lawValues_eq V M (hp t ht).1 hf]
  exact bounds_nine hv ht hp hf hm

open QuantumLearning.CombFactor

theorem receiver_nine {P : List Port} {c : ℝ → Circuit P} {z : ℝ → ℂ} {D : Sq P ℂ}
    (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0) (ht : t ∈ Set.Ioo l r)
    (hc : ∀ x ∈ Set.Ioo l r, (c x).ValidAt (z x))
    (hf : HasDerivAt (fun x => (c x).scaled (z x)) D t) (hm : 1 ≤ M) :
    let X := (c t).scaled (z t)
    let V := portSpace P
    ∃ (T : Tester P (history P)) (E : history P → Sq P ℂ)
      (a d : Arm P) (u : ℂ) (j : ℝ),
      (∀ i, (E i).PosSemidef) ∧ (∑ i, E i) = 1 ∧ u * conj u = 1 ∧
      (∀ i, axes hm u i * conj (axes hm u i) = 1) ∧
      repeatedInformation M T E c z t = M * jStar V X D ∧
      bitInformation (fun x => circuitAccept a d u M (c x) (z x)) t = j ∧
      bitInformation (fun x => parallelAccept a d u hm (c x) (z x)) t = j ∧
      R V M X D ^ 2 ≤ j ∧ j ≤ jAll V M X D ∧
      jAll V M X D ≤ 9 * (if R V M X D ^ 2 ≤ M*jStar V X D
        then repeatedInformation M T E c z t else j) := by
  let _ := history_nonempty P ha ho
  obtain ⟨T,E,a,d,u,j,hE,hT,hu,hs,hr,hb,hb',hl,hh,_⟩ := physical_thirty ha ho ht hc hf hm
  refine ⟨T,E,a,d,u,j,hE,hT,hu,hs,hr,hb,hb',hl,hh,?_⟩
  have hp (x : ℝ) (hx : x ∈ Set.Ioo l r) : proc (portSpace P) ((c x).scaled (z x)) :=
    (c x).physical _ (hc x hx)
  refine (bounds_nine (portSpace_traceless P) ht hp hf hm).2.trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  unfold design
  split
  · rw [hr]
    exact max_le le_rfl (by assumption)
  · exact max_le ((le_of_not_ge (by assumption)).trans hl) hl

end Precision
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
