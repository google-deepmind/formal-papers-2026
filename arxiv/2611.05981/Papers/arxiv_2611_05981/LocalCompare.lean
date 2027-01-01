module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.LocalConvergence

/-!
# Induction step for the simultaneous graph to tree comparison
-/

namespace Papers.arxiv_2611_05981.LocalLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw

open Filter
open scoped Topology

variable {d r l b N : ℕ} {α C : ℝ}

/-- The ordinary tree pair at the indicated observation radius. -/
@[expose] def model (h : Regime d α) (r : ℕ) (j : Params) :=
  Ordinary.boundary h.dpos h.window.rate j.2 j.1 r

theorem model_succ (h : Regime d α) (r : ℕ) (j : Params) :
    model h (r + 1) j = advance (model h r j) h.dpos h.window.rate j.2 := by
  rw [model, Ordinary.boundary, tree]
  rfl

theorem model_bound (h : Regime d α) (r : ℕ) (j : Params) :
    (model h r j).envelope ≤ 4 :=
  (h.window.boundary_envelope h.dpos j.2 j.1 r).trans (by norm_num)

/-- Product experiment on the independent finite trees, in tuple order. -/
@[expose] def target (h : Regime d α) (r b : ℕ) (f : Test l) (j : Params) :=
  tuple (model h (r + 1) j) (model h r j) b f

/-- Treating the first root separately at a prescribed incident degree. -/
@[expose] def front (h : Regime d α) (r b : ℕ) (f : Test (l + 1)) (N : ℕ) (j : Params) :=
  target h r b (leading (step (model h r j) h.dpos N) f) j

theorem target_succ (h : Regime d α) (r b : ℕ) (f : Test (l + 1)) (j : Params) :
    target h r (b + 1) f j = avg h.window.rate j.2 (fun N ↦ front h r b f N j) := by
  simp only [target, front, model_succ]
  exact tuple_succ _ _ _ _ _ _

/-- Agreement for all tuple lengths with b roots of radius r+1
and every remaining root of radius r. -/
@[expose] def Agreement (h : Regime d α) (r b : ℕ) : Prop :=
  ∀ {l : ℕ}, b ≤ l → ∀ (f : Test l), Regular f → Matches α (graph d r b f) (target h r b f)

theorem Agreement.signs {h : Regime d α} (ih : Agreement h r b) (hb : b ≤ l)
    (g : (Fin N → Signs d) → Test l) (hg : ∀ s, Regular (g s)) :
    Matches α (fun i ↦ E (iid (literals d) N) fun s ↦ graph d r b (g s) i)
      (fun j ↦ E (iid (literals d) N) fun s ↦ target h r b (g s) j) :=
  average_matches _ (u := fun s ↦ graph d r b (g s)) (v := fun s ↦ target h r b (g s))
    fun s ↦ ih hb _ (hg s)

private def Near (f g e : Index → ℝ) (C : ℝ) := ∀ i, |f i - g i| ≤ C * e i

private def Side (f : Params → ℝ) (b : ℝ) := ∀ j, f j ≤ b

private def UniformGap (f g : Params → ℝ) (b : ℝ) := ∀ j, |f j - g j| ≤ b

private def GapBound (α : ℝ) (f : Index → ℝ) (g : Params → ℝ) (C B : ℝ) :=
  UpperLimit (jointFilter α) (fun z ↦ |f z.2 - g z.1|) (C * B + C * B)

private theorem close_all {u : Index → ℝ} {v : Params → ℝ} {D : ℝ}
    (h : ∀ a ∈ Set.Ioc (0 : ℝ) 1, GapBound α u v C (a * D)) : Matches α u v :=
  remove_cutoff (C := C) (D := D) h

private theorem close_gap {f f' e : Index → ℝ} {g g' u : Params → ℝ} {B : ℝ} (hC : 0 ≤ C)
    (hf : Matches α f' g') (he : Matches α e u) (h₁ : Near f f' e C) (h₂ : Side u B)
    (h₃ : UniformGap g g' (C * B)) :
    GapBound α f g C B :=
  cutoff_comparison hC hf he h₁ h₂ h₃

private theorem target_loss (h : Regime d α) {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (r : ℕ) (hb : b ≤ l) (N : ℕ) :
    Side (fun j ↦ E (iid (literals d) N) fun s ↦ target h r b (loss (threshold a N) l s) j)
      (a * (↑(N * d) * 4)) := by
  intro j
  unfold target
  exact E_le fun s _ ↦ tuple_loss _ _ (model_bound h r j) hb h.dpos ha s

private theorem front_cut (h : Regime d α) {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (r : ℕ) (hb : b ≤ l) {f : Test (l + 1)} (hf : Controls C f) (N : ℕ) :
    UniformGap (front h r b f N)
      (fun j ↦ E (iid (literals d) N) fun s ↦ target h r b (cut (threshold a N) l s f) j)
      (C * (a * (↑(N * d) * 4))) := by
  intro j
  unfold front target
  exact tuple_cut h.dpos _ _ (model_bound h r j) hb N ha hf.bound hf.pos

private theorem graph_error (d r b : ℕ) {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    {f : Test (l + 1)} (hf : Controls C f) (N : ℕ) :
    Near (fun i ↦ E (iid (literals d) N) fun s ↦ graph d r b (pull l s f) i)
      (fun i ↦ E (iid (literals d) N) fun s ↦ graph d r b (cut (threshold a N) l s f) i)
      (fun i ↦ E (iid (literals d) N) fun s ↦ graph d r b (loss (threshold a N) l s) i) C :=
  fun i ↦ average_error _ fun s ↦ graph_pull_error d r b s hf (threshold_pos ha.1 N) i

theorem Agreement.cutoff {h : Regime d α} (ih : Agreement h r b) (hb : b ≤ l)
    {f : Test (l + 1)} (hf : Controls C f) (N : ℕ) {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    Matches α
      (fun i ↦ E (iid (literals d) N) fun s ↦ graph d r b (cut (threshold a N) l s f) i)
      (fun j ↦ E (iid (literals d) N) fun s ↦ target h r b (cut (threshold a N) l s f) j) :=
  ih.signs (hb.trans (Nat.le_add_right l (N * d)))
    (fun s ↦ cut (threshold a N) l s f)
    (fun s ↦ regular_cut (threshold_pos ha.1 N) l s ⟨C, hf⟩)

theorem Agreement.omission {h : Regime d α} (ih : Agreement h r b) (hb : b ≤ l)
    (N : ℕ) {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    Matches α
      (fun i ↦ E (iid (literals d) N) fun s ↦ graph d r b (loss (threshold a N) l s) i)
      (fun j ↦ E (iid (literals d) N) fun s ↦ target h r b (loss (threshold a N) l s) j) :=
  ih.signs (hb.trans (Nat.le_add_right l (N * d)))
    (fun s ↦ loss (threshold a N) l s)
    (fun s ↦ regular_loss (threshold_pos ha.1 N) l s)

theorem Agreement.pull {h : Regime d α} (ih : Agreement h r b) (hb : b ≤ l)
    {f : Test (l + 1)} (hf : Controls C f) (N : ℕ) :
    Matches α (fun i ↦ E (iid (literals d) N) fun s ↦ graph d r b (LocalLaw.pull l s f) i)
      (front h r b f N) :=
  close_all (C := C) (D := ↑(N * d) * 4) fun a ha ↦
    close_gap (B := a * (↑(N * d) * 4)) hf.pos (ih.cutoff hb hf N ha) (ih.omission hb N ha)
      (graph_error d r b ha hf N) (target_loss h ha r hb N) (front_cut h ha r hb hf N)

theorem Agreement.fixed {h : Regime d α} (ih : Agreement h r b) (hb : b ≤ l)
    {f : Test (l + 1)} (hf : Controls C f) (N : ℕ) :
    Matches α (LocalLaw.fixed d r b f N) (front h r b f N) :=
  ((ih.pull hb hf N).fewer N).of_error ((sampleError_zero d N l C).comp (size_limit d α))
    (fixed_compare d r hb hf N)

theorem Agreement.succ {h : Regime d α} (ih : Agreement h r b) : Agreement h r (b + 1) := by
  intro l hl f hf
  cases l with
  | zero => omega
  | succ l =>
    obtain ⟨C, hC⟩ := hf
    refine Matches.shift ?_
    have he := matches_average h.window.rate (f := LocalLaw.fixed d r b f)
      (g := front h r b f) (fixed_abs d r b hC)
      (fun _ _ ↦ tuple_abs _ _ _ (leading_abs _ hC.bound)) (ih.fixed (by omega) hC)
    have ht : target h r (b + 1) f = fun j ↦ avg h.window.rate j.2
        (fun N ↦ front h r b f N j) := funext (target_succ _ _ _ _)
    simp only [graph_eq, ht]
    exact he

end

end

end Papers.arxiv_2611_05981.LocalLaw
