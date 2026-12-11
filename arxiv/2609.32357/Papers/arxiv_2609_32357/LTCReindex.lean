/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.SystematicCoordinates

/-! # Put a binary linear tester in systematic coordinates

A single permutation simultaneously moves an information set to the message
prefix and transports every local test. The tester keeps its width, degree,
and detection probability under this relabeling.
-/

namespace Papers.arxiv_2609_32357

public section

open BooleanFunction

/-- Relabel a uniform finite-field tester so that its encoder is systematic.
The reordered code has the same dimension, distance, and detection bound,
and remains linear in its field-valued representation. -/
theorem exists_systematic_binaryLTC {n m q D : ℕ} {δ κ : ℝ}
    (P : TauCeti.LinearCode (ZMod 2) (Fin n))
    (Q : Fin m → Finset (Fin n)) (allowed : (i : Fin m) → Finset (↥(Q i) → ZMod 2))
    (hpos : 0 < Module.finrank (ZMod 2) P)
    (hm : 0 < m) (hq : 0 < q) (hD : 0 < D) (hκ : 0 < κ)
    (hquery : ∀ i, (Q i).card ≤ q)
    (hdegree : ∀ j, (Finset.univ.filter fun i => j ∈ Q i).card ≤ D)
    (hcomplete : ∀ (x : P) (i : Fin m), (fun j : ↥(Q i) => x.val j.val) ∈ allowed i)
    (hsound : ∀ w : Fin n → ZMod 2,
      κ * (TauCeti.hammingDistInf w (P : Set (Fin n → ZMod 2)) : ℝ) / n ≤
        ((Finset.univ.filter fun i => (fun j : ↥(Q i) => w j.val) ∉ allowed i).card : ℝ) / m)
    (hdist : ∀ x y : P, x ≠ y → δ * n ≤ (hammingDist x.val y.val : ℝ)) :
    ∃ L : BoundedBinaryLTC n (Module.finrank (ZMod 2) P) m q D κ,
      L.code.Systematic ∧
      (∀ σ τ, σ ≠ τ → δ * n ≤ (hammingDist (L.code.encode σ) (L.code.encode τ) : ℝ)) ∧
      ∃ P' : TauCeti.LinearCode (ZMod 2) (Fin n),
        ∀ w, w ∈ Set.range L.code.encode ↔ boolFunEquivZMod2 (Fin n) w ∈ P' := by
  classical
  obtain ⟨π, B, hB, hBmem⟩ := exists_systematic_binaryCode P hpos
  let H : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
    (boolFunEquivZMod2 (Fin n)).trans (Equiv.arrowCongr π (Equiv.refl (ZMod 2)))
  have hH (w : Fin n → Bool) : H w = boolFunEquivZMod2 (Fin n) w ∘ π.symm := rfl
  have hrange : H '' Set.range B.encode = (P : Set (Fin n → ZMod 2)) := by
    ext u
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (hBmem w).mp hw
    · intro hu
      obtain ⟨w, rfl⟩ := H.surjective u
      exact ⟨w, (hBmem w).mpr hu, rfl⟩
  let Q' (i : Fin m) := (Q i).map π.symm.toEmbedding
  let view (i : Fin m) (a : ↥(Q' i) → Bool) (j : ↥(Q i)) : ZMod 2 :=
    boolEquivZMod2 (a ⟨π.symm j.val, Finset.mem_map_of_mem _ j.property⟩)
  let T (i : Fin m) : BinaryLocalTest n :=
    ⟨Q' i, Finset.univ.filter fun a => view i a ∈ allowed i⟩
  have haccept (w : Fin n → Bool) (i : Fin m) :
      (T i).Accepts w ↔ (fun j : ↥(Q i) => H w j.val) ∈ allowed i := by
    change (fun j : ↥(Q' i) => w j.val) ∈
      Finset.univ.filter (fun a => view i a ∈ allowed i) ↔ _
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    rfl
  have hQ' (i : Fin m) (j : Fin n) : j ∈ Q' i ↔ π j ∈ Q i := by
    change j ∈ (Q i).map π.symm.toEmbedding ↔ _
    rw [Finset.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using hx
    · intro hj
      exact ⟨π j, hj, π.symm_apply_apply j⟩
  have hnear (w : Fin n → Bool) :
      TauCeti.hammingDistInf (H w) (P : Set (Fin n → ZMod 2)) =
        TauCeti.hammingDistInf w (Set.range B.encode) := by
    rw [← hrange]
    exact hammingDistInf_boolFunEquivZMod2_comp π.symm w (Set.range B.encode)
  let L : BoundedBinaryLTC n (Module.finrank (ZMod 2) P) m q D κ := {
    code := B
    tests_pos := hm
    queries_pos := hq
    degree_pos := hD
    soundness_pos := hκ
    test := T
    query_count_le := fun i => (Finset.card_map _).trans_le (hquery i)
    degree_bound := fun j => by simpa only [T, hQ'] using hdegree (π j)
    completeness := fun σ i =>
      (haccept (B.encode σ) i).mpr (hcomplete ⟨_, (hBmem _).mp ⟨σ, rfl⟩⟩ i)
    soundness := fun w => by simpa only [hnear, haccept] using hsound (H w)
  }
  refine ⟨L, hB, ?_, P.comap (LinearMap.funLeft (ZMod 2) (ZMod 2) π.symm), hBmem⟩
  intro σ τ hne
  let x : P := ⟨H (B.encode σ), (hBmem _).mp ⟨σ, rfl⟩⟩
  let y : P := ⟨H (B.encode τ), (hBmem _).mp ⟨τ, rfl⟩⟩
  have hxy : x ≠ y := fun hxy =>
    hne (B.encode_injective (H.injective (congrArg Subtype.val hxy)))
  change δ * n ≤ (hammingDist (B.encode σ) (B.encode τ) : ℝ)
  simpa only [x, y, hH, hammingDist_boolFunEquivZMod2_comp] using hdist x y hxy

end

end Papers.arxiv_2609_32357
