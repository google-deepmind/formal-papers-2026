/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Reduction.Recurrence

/-!
# Effective rational solutions for the column-norm estimates of Lemma 6.4

The existing adjugate solver applies to rational matrices. Its nonsingularity
criterion is stated for row sums. Applying that criterion to the transpose
also covers the convention for the matrices acting on columns in §6.3.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Arithmetic.Radix
open Matrix MixedVolume MixedVolume.RationalSystems

variable {α ι : Type} [Primcodable α]

/-- An exact rational value with a primitive recursive output code. -/
def Exact (f : α → ℝ) : Prop :=
  ∃ g : α → ℚ, RationalPrimrec g ∧ ∀ x, f x = (g x : ℝ)

namespace Exact

variable {f g : α → ℝ}

theorem of_eq (hf : Exact f) (h : ∀ x, f x = g x) : Exact g := (funext h) ▸ hf

theorem cast {u : α → ℚ} (h : RationalPrimrec u) :
    Exact (fun x => (u x : ℝ)) := ⟨_, h, fun _ => rfl⟩

theorem zero : Exact (fun _ : α => 0) :=
  ⟨_, RationalPrimrec.const 0, fun _ => Rat.cast_zero.symm⟩

theorem nat (k : ℕ) : Exact (fun _ : α => (k : ℝ)) :=
  ⟨_, RationalPrimrec.const k, fun _ => by simp⟩

theorem three : Exact (fun _ : α => 3) := (nat 3).of_eq fun _ => by norm_num

theorem four : Exact (fun _ : α => 4) := (nat 4).of_eq fun _ => by norm_num

theorem add (hf : Exact f) (hg : Exact g) : Exact (fun x => f x + g x) := by
  obtain ⟨u, hu, he⟩ := hf
  obtain ⟨v, hv, hh⟩ := hg
  exact ⟨_, hu.add hv, fun _ => by simp only [Rat.cast_add, he, hh]⟩

theorem sub (hf : Exact f) (hg : Exact g) : Exact (fun x => f x - g x) := by
  obtain ⟨u, hu, he⟩ := hf
  obtain ⟨v, hv, hh⟩ := hg
  exact ⟨_, hu.sub hv, fun _ => by simp only [Rat.cast_sub, he, hh]⟩

theorem mul (hf : Exact f) (hg : Exact g) : Exact (fun x => f x * g x) := by
  obtain ⟨u, hu, he⟩ := hf
  obtain ⟨v, hv, hh⟩ := hg
  exact ⟨_, hu.mul hv, fun _ => by simp only [Rat.cast_mul, he, hh]⟩

theorem neg (hf : Exact f) : Exact (fun x => -f x) := by
  obtain ⟨u, hu, he⟩ := hf
  exact ⟨_, hu.neg, fun _ => by simp only [Rat.cast_neg, he]⟩

variable [Fintype ι]

theorem sum {v : α → ι → ℝ} (h : ∀ i, Exact (fun x => v x i)) :
    Exact (fun x => ∑ i, v x i) := by
  choose q hq he using h
  exact ⟨_, RationalPrimrec.finite_sum hq, fun _ => by simp only [Rat.cast_sum, he]⟩

private theorem fixed [DecidableEq ι] (A : Matrix ι ι ℚ) (b : ι → ℚ)
    (hA : ∀ j, (∑ i, |(A i j : ℝ)|) ≤ 1 / 2)
    (x : ι → ℝ) (hx : x = castVector b + castMatrix A *ᵥ x) :
    x = castVector (rationalSolution A b) := by
  have hd : (1 - A).det ≠ 0 := by
    rw [← det_transpose, transpose_sub, transpose_one]
    exact rational_det_ne_zero Aᵀ (1 / 2) (by norm_num) (by norm_num) hA
  have he : (1 - castMatrix A).det ≠ 0 := by
    have hu : (1 - castMatrix A) = (1 - A).map (fun q => (q : ℝ)) := by
      ext i j
      simp [castMatrix, Matrix.one_apply, apply_ite Rat.cast]
    rw [hu, ← Rat.cast_det]
    exact_mod_cast hd
  have hy := congrArg castVector (rationalSolution_eq A b hd)
  rw [castVector_add, cast_mulVec] at hy
  apply Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr he))
  rw [sub_mulVec, sub_mulVec, one_mulVec, one_mulVec,
    sub_eq_iff_eq_add.mpr hx, sub_eq_iff_eq_add.mpr hy]

/-- A rational fixed-point system with absolute column sums bounded by 1/2
can be solved uniformly in the discrete input. -/
theorem solve {A : α → Matrix ι ι ℝ} {b x : α → ι → ℝ}
    (hA : ∀ i j, Exact (fun s => A s i j))
    (hcol : ∀ s j, ∑ i, |A s i j| ≤ 1 / 2)
    (hb : ∀ i, Exact (fun s => b s i))
    (hx : ∀ s i, x s i = b s i + ∑ j, A s i j * x s j)
    (i : ι) : Exact (fun s => x s i) := by
  classical
  choose M hM h₁ using hA
  choose u hu h₂ using hb
  let B (s : α) : Matrix ι ι ℚ := Matrix.of fun i j => M i j s
  refine ⟨_, RationalPrimrec.rationalSolution (M := B) (b := fun s i => u i s) hM hu i, ?_⟩
  intro s
  have h₃ (j) : (∑ i, |(B s i j : ℝ)|) ≤ 1 / 2 := by
    simpa only [B, Matrix.of_apply, ← h₁] using hcol s j
  have h₄ : x s = castVector (fun i => u i s) + castMatrix (B s) *ᵥ x s := by
    funext j
    simpa only [castVector, Pi.add_apply, castMatrix, B, Matrix.of_apply, mulVec,
      dotProduct, h₁, h₂] using hx s j
  exact congrFun (fixed _ _ h₃ _ h₄) i

end Exact
end Papers.HeineShephard.Arithmetic.Radix

end
