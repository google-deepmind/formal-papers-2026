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

public import Papers.quantum_learning_and_measurement.StopBridgeSLD

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Independent fresh output next to a stored state

The information of a product has an extra cross term for two
subnormalized branches. It vanishes after summing the fresh durations,
without requiring their individual trace derivatives to vanish.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {f : ℝ → Mat α} {g : ℝ → Mat β} {L : Mat α} {K : Mat β}

/-- `attach` is given by `f x ⊗ₖ g x`. -/
def attach (f : ℝ → Mat α) (g : ℝ → Mat β) (x : ℝ) := f x ⊗ₖ g x

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
theorem Regular.attach_deriv [Finite α] [Finite β] (hf : Regular f) (hg : Regular g) :
    HasDerivAt (attach f g) ((deriv f 0 ⊗ₖ g 0) + (f 0 ⊗ₖ deriv g 0)) 0 := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  have hd : HasDerivAt (fun t i j => (f t ⊗ₖ g t) i j)
      (fun i j => ((deriv f 0 ⊗ₖ g 0) + (f 0 ⊗ₖ deriv g 0)) i j) 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
      (derivative_entry hf.diff.hasDerivAt i.1 j.1).fun_mul
        (derivative_entry hg.diff.hasDerivAt i.2 j.2)
  exact hd

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
theorem Regular.product [Finite α] [Finite β] (hf : Regular f) (hg : Regular g) : Regular (attach f
    g) := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  exact ⟨fun x => (hf.psd x).kronecker (hg.psd x),(hf.attach_deriv hg).differentiableAt⟩

omit [DecidableEq α] [DecidableEq β] in
theorem mass_attach (f : ℝ → Mat α) (hg : Regular g) (x : ℝ) :
    mass (attach f g) x = mass f x * mass g x := by
  have hz := (Complex.nonneg_iff.mp (hg.psd x).trace_nonneg).2
  simp [mass,attach,trace_kronecker,Complex.mul_re,← hz]

theorem LogSlope.product (hl : LogSlope f L) (hk : LogSlope g K)
    (hf : Regular f) (hg : Regular g) :
    LogSlope (attach f g) ((L ⊗ₖ (1 : Mat β)) + ((1 : Mat α) ⊗ₖ K)) := by
  constructor
  · rw [Matrix.IsHermitian,conjTranspose_add,conjTranspose_kronecker,
      conjTranspose_kronecker,hl.herm.eq,hk.herm.eq,conjTranspose_one,conjTranspose_one]
  · rw [(hf.attach_deriv hg).deriv,hl.equation,hk.equation]
    simp only [attach,add_kronecker,kronecker_add,Matrix.add_mul,Matrix.mul_add,
      ← mul_kronecker_mul,one_mul,mul_one]
    abel

omit [DecidableEq α] [DecidableEq β] in
theorem tensor_pair {A B : Mat α} {C D : Mat β} (ha : A.IsHermitian)
    (hb : B.IsHermitian) :
    rp (A ⊗ₖ C) (B ⊗ₖ D) = rp A B * rp C D := by
  rw [rp,← mul_kronecker_mul,trace_kronecker,← trace_real ha hb]
  simp [Complex.mul_re,rp]

/-- `changeMass` is given by `rp 1 (deriv f 0)`. -/
def changeMass (f : ℝ → Mat α) := rp 1 (deriv f 0)

theorem Regular.mass_deriv (hf : Regular f) :
    HasDerivAt (mass f) (changeMass f) 0 := by
  rw [show mass f = fun t => rp 1 (f t) from funext (mass_rp f)]
  exact hasDerivAt_rp hf.diff.hasDerivAt 1

theorem LogSlope.changeMass_eq (hl : LogSlope f L) :
    changeMass f = 2 * rp L (f 0) := by
  rw [changeMass,hl.equation,rp,one_mul,trace_add,trace_mul_comm (f 0) L,Complex.add_re,rp]
  ring

theorem qfi_attach (hf : Regular f) (hg : Regular g) :
    qfi (attach f g) = qfi f * mass g 0 + mass f 0 * qfi g +
      2 * changeMass f * changeMass g := by
  obtain ⟨L,hl⟩ := hf.slope
  obtain ⟨K,hk⟩ := hg.slope
  have hd := derivative_hermitian (Filter.Eventually.of_forall hf.psd) hf.diff.hasDerivAt
  have hx := (hf.psd 0).isHermitian
  rw [(hl.product hk hf hg).qfi_eq (hf.product hg), (hf.attach_deriv hg).deriv,
    rp_comm, rp_add, rp_comm,rp_comm _ ((1 : Mat α) ⊗ₖ K),rp_add,rp_add,
    tensor_pair hl.herm hd,tensor_pair hl.herm hx,tensor_pair isHermitian_one hd,
    tensor_pair isHermitian_one hx,hl.qfi_eq hf,hk.qfi_eq hg,mass_rp,mass_rp]
  change 2 * ((rp L (deriv f 0) * rp 1 (g 0) + rp L (f 0) * changeMass g) +
      (changeMass f * rp K (g 0) + rp 1 (f 0) * rp K (deriv g 0))) = _
  rw [hl.changeMass_eq,hk.changeMass_eq]
  ring

variable {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] {s : ∀ i, ℝ → Mat (A i)}

theorem normalized_change (hs : ∀ i, Regular (s i)) (hn : ∀ t, ∑ i, mass (s i) t = 1) :
    ∑ i, changeMass (s i) = 0 := by
  have hd := HasDerivAt.fun_sum (u := univ) fun i _ => (hs i).mass_deriv
  rw [show (fun t => ∑ i, mass (s i) t) = fun _ => 1 from funext hn] at hd
  exact hd.unique (hasDerivAt_const 0 _)

omit [∀ i, DecidableEq (A i)] [DecidableEq α] in
theorem archive_additivity (hf : Regular f) (hs : ∀ i, Regular (s i))
    (hn : ∀ t, ∑ i, mass (s i) t = 1) :
    ∑ i, qfi (attach f (s i)) = qfi f + mass f 0 * ∑ i, qfi (s i) := by
  classical
  simp only [fun i => qfi_attach hf (hs i), sum_add_distrib,← Finset.mul_sum,
    hn,normalized_change hs hn, mul_one,mul_zero,add_zero]


end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
