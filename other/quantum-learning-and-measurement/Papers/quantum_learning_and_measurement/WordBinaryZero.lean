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

public import Papers.quantum_learning_and_measurement.WordBinaryChoice

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two-sided comparison and the zero-score case

The exact maximizer gives a second lower bound in terms of the clipped
score. The two assignments are indistinguishable precisely when they
agree on every slot used in any permissible word.
-/

open Matrix Phase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace QuantumLearning.WordBinary
open WordFamily

private theorem zero_cross {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    {V : Submodule ℝ (Mat d)} (hv : traceless V) : cross V 0 := by
  have hf := uniform_tester hv
  exact ⟨_, _, hf, hf, by rw [conjTranspose_zero]; exact block_diag_psd hf.1 hf.1⟩

/-- A dual completion of value zero has zero trace, including in the singular case. -/
theorem zero_of_dual {d : Type} [Finite d] [DecidableEq d] {V : Submodule ℝ (Mat d)}
    {J : Mat d} (h : dual V J 0) : J = 0 := by
  let _ := Fintype.ofFinite d
  obtain ⟨a,b,P,Q,ha,hb,_,_,hp,he⟩ := h
  rw [show a = 0 by linarith, show b = 0 by linarith, zero_smul, zero_smul] at hp
  have hh := trace_re_zero hp (by simp [trace_fromBlocks])
  rw [← fromBlocks_zero, fromBlocks_inj] at hh
  exact hh.2.1

section List

variable {ι : Type} {n : ι → Type} [Fintype ι] [∀ i, Fintype (n i)]
  [∀ i, DecidableEq (n i)] [∀ i, Nonempty (n i)]
  {V : Stream.Spaces n} {X Y : ∀ i, Mat (n i)}

theorem kappa_zero_iff (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i)) :
    Stream.kappa V X Y = 0 ↔ X = Y := by
  classical
  constructor
  · intro hk
    funext i
    symm
    apply sub_eq_zero.mp
    apply zero_of_dual (V := V i)
    apply dual_of_bound (hv i)
    intro Z hz
    let W : ∀ j, Mat (n j) := Pi.single i Z
    have he : W i = Z := Pi.single_eq_same _ _
    have hn (j) (h : j ≠ i) : W j = 0 := Pi.single_eq_of_ne h _
    have hw (j) : cross (V j) (W j) := by
      by_cases hj : j = i
      · subst j
        rwa [he]
      · rw [hn j hj]
        exact zero_cross (hv j)
    have hb := Stream.binaryScore_le_kappa hv hx hy hw
    rw [hk, Stream.binaryScore, div_le_iff₀ (Stream.binaryCharge_pos hx hy hw), zero_mul,
      Stream.binaryContrast, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), he] at hb
    · exact (Complex.re_le_norm _).trans hb
    · intro j _ hj
      simp [hn j hj]
  · rintro rfl
    obtain ⟨Z, _, he⟩ := Stream.kappa_attained hv hx hx
    rw [← he]
    simp [Stream.binaryScore, Stream.binaryContrast]

variable [DecidableEq ι]

theorem exact_score_lower (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i)) :
    clip (Stream.kappa V X Y) / 9 ≤ Stream.tAll V X Y := by
  obtain ⟨W, hw, he⟩ := Stream.kappa_attained hv hx hy
  let F : ∀ i, Mat (n i) := fun i => ((Fintype.card (n i) : ℝ)⁻¹) • 1
  have hf (i) : tester (V i) (F i) := uniform_tester (hv i)
  have hc := contrast (c := centers X Y W) (d := halves X Y W)
    (fun i => pair_of_cross (hx i) (hy i) (hw i))
  rw [score_eq, he, ← design_gap hx hy hf] at hc
  let T := 6 * (clip (Stream.kappa V X Y) / 9)
  obtain ⟨_, _, _, h⟩ := readout (X := X) (Y := Y) (T := T) (design_cross hx hy hw hf)
    (by unfold T; linarith only [hc])
  have hb := (h.advantage hx hy).trans (h.valid.le_tAll hv X Y)
  unfold T at hb
  linarith only [hb]

end List

variable {ι Ω : Type} {n : ι → Type} [Fintype Ω] [Nonempty Ω] [∀ i, Fintype (n i)]
  [∀ i, DecidableEq (n i)] [∀ i, Nonempty (n i)]
  {S : Stream.Spaces n} {X Y : ∀ i, Mat (n i)}

theorem maxK_zero_iff (slots : Ω → Finset ι) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hy : ∀ i, proc (S i) (Y i)) :
    maxK slots S X Y = 0 ↔ ∀ w, ∀ i ∈ slots w, X i = Y i := by
  have hw (w) : wordK S X Y (slots w) = 0 ↔ onWord (slots w) X = onWord (slots w) Y :=
    kappa_zero_iff (V := onWord (slots w) S) (fun i => hv i) (fun i => hx i) (fun i => hy i)
  constructor
  · intro hk w i hi
    have hp : 0 ≤ wordK S X Y (slots w) :=
      Stream.kappa_nonneg (V := onWord (slots w) S)
        (fun i => hv i) (fun i => hx i) (fun i => hy i)
    have hz := le_antisymm ((wordK_le slots S X Y w).trans_eq hk) hp
    exact congrFun ((hw w).mp hz) ⟨i, hi⟩
  · intro h
    obtain ⟨w, he⟩ := maxK_eq slots S X Y
    rw [he, hw]
    exact funext fun i => h w i i.property

variable [DecidableEq ι]

theorem familyT_lower (slots : Ω → Finset ι) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hy : ∀ i, proc (S i) (Y i)) :
    clip (maxK slots S X Y) / 9 ≤ familyT slots S X Y := by
  obtain ⟨w, he⟩ := maxK_eq slots S X Y
  rw [he, wordK]
  apply le_trans (exact_score_lower (V := onWord (slots w) S)
    (fun i => hv i) (fun i => hx i) (fun i => hy i))
  obtain ⟨A, B, hj, he'⟩ := Stream.tAll_attained (V := onWord (slots w) S)
    (fun i => hv i) (onWord (slots w) X) (onWord (slots w) Y)
  obtain ⟨H, ht, ha⟩ := single_test slots w hj
  rw [← he', ← ha X, ← ha Y]
  exact le_familyT ht hx hy

theorem familyT_zero_iff (slots : Ω → Finset ι) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hy : ∀ i, proc (S i) (Y i)) :
    familyT slots S X Y = 0 ↔ ∀ w, ∀ i ∈ slots w, X i = Y i := by
  rw [← maxK_zero_iff slots hv hx hy]
  have hk := maxK_nonneg slots hv hx hy
  have hl := familyT_lower slots hv hx hy
  have hu := familyT_upper slots hv hx hy
  constructor
  · intro ht
    by_contra hn
    have hp : 0 < clip (maxK slots S X Y) := lt_min (lt_of_le_of_ne hk (Ne.symm hn)) (by norm_num)
    linarith only [ht, hl, hp]
  · intro he
    rw [he] at hu hl
    norm_num [clip] at hu hl
    exact le_antisymm hu hl


end QuantumLearning.WordBinary
end

end Papers.quantum_learning_and_measurement
