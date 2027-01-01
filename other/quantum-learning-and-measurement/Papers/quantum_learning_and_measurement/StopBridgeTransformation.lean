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

public import Papers.quantum_learning_and_measurement.StopBridgeCommutator

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
variable {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}

variable {H : Fin p → Mat n} {G : Fin p → Mat a}

/-- `images` is given by `fun i => fixed a * Φ (tangent H i)`. -/
def images (Φ : Operation n a) (H : Fin p → Mat n) : Images p a (a × Unit) :=
  fun i => fixed a * Φ (tangent H i)

theorem Transforms.implementation [Nonempty a] (hf : Sensor f (tangent H)) (hm : 0 < m)
    (hh : ∀ i, (H i).IsHermitian) (hg : ∀ i, (G i).IsHermitian) (ht : Transforms m H G) :
    ∃ Φ : Operation n a, UCP Φ ∧
      LabelFree m f (tangent H) (fixed a) (shifts G) (images Φ H) a (n × a) := by
  obtain ⟨Φ,hc,he⟩ := ht
  obtain ⟨L,hl,hd⟩ := hc.dilate
  have hy : images Φ H none = fixed a := by
    change fixed a * Φ 1 = fixed a
    rw [hc.unit,Matrix.mul_one]
  let c : Encoding (tangent H) (images Φ H) a (n × a) :=
    { state := 1
      embed := L
      readout := fixed a
      launch := by rw [conjTranspose_one,Matrix.one_mul]
      isometry := hl
      defect := by rw [fixed_left,sub_self]; exact Matrix.PosSemidef.zero
      nominal := by rw [hy,Matrix.mul_one]
      inserts := fun i => by
        have hn : tangent H none = 1 := rfl
        rw [Matrix.mul_one,roundTrip,hn,conjTranspose_one,Matrix.mul_one,
          images,hd,compress_apply,Matrix.mul_assoc Lᴴ] }
  have hs : IsSelfAdjoint (m : ℂ) := by simp [IsSelfAdjoint]
  have hs' : ∀ i, shifts G i = changeMap m (images Φ H (some i)) (fixed a) := by
    intro i
    change infinitesimal (G i) = changeMap m (fixed a * Φ (Complex.I • H i)) (fixed a)
    have hi := hc.hermitian (hh i)
    rw [map_smul,infinitesimal_change m hi]
    exact ((commutator_iff (hi.smul hs) (hg i)).mpr (he i)).symm
  obtain ⟨R⟩ := c.decoder_exists (by rw [hy,fixed_left])
  exact ⟨Φ,hc,c,R,c.realized hf hm fixed_left hy hs' R⟩

theorem fixed_requests (m : ℕ) (f : (Fin p → ℝ) → Mat n) (D : Fin p → Operation a a) :
    Requests m f LinearMap.id D ↔ Realizes m f (fixed a) D := by
  constructor
  · rintro ⟨_,_,K,hk,hz,hd⟩
    exact ⟨_,_,K,hk,hz.trans fixed_cross.symm,hd⟩
  rintro ⟨_,_,K,hh⟩
  exact ⟨_,_,K,hh.test,hh.nominal.trans fixed_cross,hh.changes⟩

/-- Necessary and sufficient compression of all infinitesimal generators, up to phases. -/
theorem unitary_iff [Nonempty a] (hf : Sensor f (tangent H)) (hm : 0 < m)
    (hh : ∀ i, (H i).IsHermitian) (hg : ∀ i, (G i).IsHermitian) :
    Requests m f LinearMap.id (shifts G) ↔ Transforms m H G := by
  rw [fixed_requests]
  constructor
  · exact fun ht => unitary_necessary hh hg
      ((operation_iff hf hm fixed_left fixed_minimal).mp ht)
  intro ht
  obtain ⟨_,_,hc⟩ := ht.implementation hf hm hh hg
  exact hc.realizes

end Phase.Operations
end

end Papers.quantum_learning_and_measurement
