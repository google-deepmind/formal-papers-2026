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

public import Papers.quantum_learning_and_measurement.ResetBridgeAccount

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A differential bound for the full adaptive laboratory

All probabilities and old archive states are unnormalized.  The signed
residual is passed linearly to the next readout.  Only the true branch
mass weights a new contribution.
-/
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

open scoped Kronecker
namespace Archive

variable {n α β γ ι : Type} [Fintype n] [DecidableEq n]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype ι]
variable {V : Submodule ℝ (Mat n)} {X Y E R : Mat n} {M : ℕ}

variable [Nonempty n] {f : ℝ → Mat n} {t : ℝ} {L : Set (List ℕ)}
  {b : ℕ → ℝ} {q m : ℝ}

omit [DecidableEq α] in
lemma child_sensitive {κ : Type} [Fintype κ]
    {U W : Matrix α κ ℂ} {Z : Mat α} {ρ : ℝ → Mat α}
    (hv : traceless V) (hx : proc V (f t)) (he : E.IsHermitian)
    (hs : respects (f t) E) (hz : ∀ F, tester V F → rp F (E + R) = 0)
    (hd : HasDerivAt f (E + R) t) (hblock : BlockBounds V (f t) E L b)
    (A : Matrix β α ℂ) {B : Matrix γ (Fin M → n) ℂ}
    (hb : normalized V (Bᴴ * B)) {P : Mat n → Mat (β × γ) → ℝ}
    (hp : Plan V {l | M :: l ∈ L} P)
    (hi : Sensitive P f t (support V R) {l | M :: l ∈ L} b)
    (hρ : ρ t = U * Uᴴ) (h : HasDerivAt ρ (velocityOf U W + Z) t)
    (hq : Budget L b q m) :
    ∃ d, HasDerivAt (fun u => P (f u) (branch A B (f u) (ρ u))) d t ∧
      |d - P (f t) (branch A B (f t) Z)| ≤ bill (mass (A*U)) (mass (A*W)) q m (support V R) := by
  classical
  obtain ⟨l,hl⟩ := hp.permitted
  obtain ⟨D,T,hD,h₁,h₂,hT,ht⟩ :=
    fresh_lift hb hx hs he (hblock (M::l) hl M (List.mem_cons_self ..))
  obtain ⟨hu,hw⟩ := product_derivative A hρ h hd hD hT
  obtain ⟨d,hd',hd''⟩ := hi hu hw (hq.tail M)
  have hr := hp.readout hx
  rw [hr.add,product_mass _ h₁,product_energy _ _ h₁ h₂] at hd''
  exact ⟨d,hd',extend_bill (mass_nonneg _) ht hd''
    (centered_residual hv hb hx E R hz (posSemidef_self_mul_conjTranspose (A*U)) hr)⟩

theorem Plan.sensitive {P : Mat n → Mat α → ℝ} (hp : Plan V L P)
    (hv : traceless V) (hx : proc V (f t)) (he : E.IsHermitian)
    (hs : respects (f t) E) (hz : ∀ F, tester V F → rp F (E + R) = 0)
    (hd : HasDerivAt f (E + R) t) (hblock : BlockBounds V (f t) E L b) :
    Sensitive P f t (support V R) L b := by
  induction hp with
  | finish done meas => exact end_sensitive meas f t (support_nonneg hv R) done b
  | @next α ι _ _ _ _ β γ _ _ _ _ L ℓ A B P ha _ hb hchild ih =>
    intro κ _ U W Z ρ q m hρ h hq
    choose d hd' h' using fun i => child_sensitive hv hx he hs hz hd hblock (A i) (hb i)
      (hchild i) (ih i (hblock.tail _)) hρ h hq
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨l,hl⟩ := (hchild i).permitted
    have hq' := (squaredSum_nonneg b _).trans (hq (ℓ i :: l) hl).1
    refine ⟨∑ i, d i,HasDerivAt.fun_sum (fun i _ => hd' i),?_⟩
    have hh := sum_bill (fun i => mass_nonneg (A i * U)) (fun i => mass_nonneg (A i * W)) hq' h'
    rw [instrument_mass ha,instrument_mass ha] at hh
    exact hh

theorem Plan.derivative {P : Mat n → Mat α → ℝ} (hp : Plan V L P)
    (hv : traceless V) (hx : proc V (f t)) (he : E.IsHermitian)
    (hs : respects (f t) E) (hz : ∀ F, tester V F → rp F (E + R) = 0)
    (hd : HasDerivAt f (E + R) t) (hblock : BlockBounds V (f t) E L b)
    (hq : Budget L b q m) {Z : Mat α} (hZ : Z.PosSemidef) (h₁ : Z.trace = 1) :
    ∃ d, HasDerivAt (fun u => P (f u) Z) d t ∧ |d| ≤ Real.sqrt q + 2*m*support V R := by
  obtain ⟨U,hU⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hZ.nonneg
  rw [star_eq_conjTranspose] at hU
  have h : HasDerivAt (fun _ : ℝ => Z) (velocityOf U 0 + 0) t := by
    simpa only [velocityOf,conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero,add_zero] using
      hasDerivAt_const t Z
  obtain ⟨d,hd',hh⟩ := hp.sensitive hv hx he hs hz hd hblock hU h hq
  have hp0 : P (f t) 0 = 0 := by
    obtain ⟨_,_,_,_,_,h⟩ := hp.readout hx
    simp [h]
  simp only [hp0,sub_zero,bill,mass,← hU,h₁,Complex.one_re,Matrix.zero_mul,
    trace_zero,Complex.zero_re,Real.sqrt_one,mul_one,one_mul,mul_zero,zero_add] at hh
  exact ⟨d,hd',hh⟩

end Archive
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
