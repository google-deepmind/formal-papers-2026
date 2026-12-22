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

public import Papers.arxiv_2611_05981.BallCode
public import Papers.arxiv_2611_05981.TreeGibbsProduct

/-!
# Reading finite trees from independent labels

The root spin, the root star and the ordered subtrees are independent. A depth-limited
observation factors through a countable measurable space, even though the space of
infinite trees need not be countable.
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory PoissonTree TreeUpdate
open scoped NNReal

variable {X Y M : Type} {d N : ℕ}

section Products

variable [MeasurableSpace X] [MeasurableSpace Y] {U V : Type}
  [MeasurableSpace U] [MeasurableSpace V]

theorem swap_middle (a : Measure X) (b : Measure Y) (c : Measure U) (e : Measure V)
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure c]
    [IsProbabilityMeasure e] :
    MeasurePreserving (fun t : (X × Y) × U × V ↦ ((t.1.1, t.2.1), t.1.2, t.2.2))
      ((a.prod b).prod (c.prod e)) ((a.prod c).prod (b.prod e)) := by
  have h := (measurePreserving_prodAssoc c b e).comp
    ((measurePreserving_swap.prod (.id e)).comp (measurePreserving_prodAssoc b c e).symm)
  exact (measurePreserving_prodAssoc a c (b.prod e)).symm.comp
    (((MeasurePreserving.id a).prod h).comp (measurePreserving_prodAssoc a b (c.prod e)))

/-- Simultaneously split off the root of two independently labelled trees. -/
theorem split_both (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    MeasurePreserving (fun t : (Node d → X) × (Node d → Y) ↦
      ((t.1 [], t.2 []), fun i : Fin (N * d) ↦ (shift (child i) t.1, shift (child i) t.2)))
      ((infinitePi fun _ ↦ μ).prod (infinitePi fun _ ↦ ν))
      ((μ.prod ν).prod (Measure.pi fun _ ↦
        (infinitePi fun _ : Node d ↦ μ).prod (infinitePi fun _ : Node d ↦ ν))) := by
  have hs {Z : Type} [MeasurableSpace Z] (m : Measure Z) [IsProbabilityMeasure m] :
      MeasurePreserving (fun t : Node d → Z ↦
        (t [], fun i : Fin (N * d) ↦ shift (child i) t)) (infinitePi fun _ ↦ m)
        (m.prod (Measure.pi fun _ ↦ infinitePi fun _ : Node d ↦ m)) :=
    ⟨by unfold shift; fun_prop, TreeGibbs.split_law m⟩
  let a := infinitePi fun _ : Node d ↦ μ
  let b := infinitePi fun _ : Node d ↦ ν
  have ht := (measurePreserving_arrowProdEquivProdArrow _ _ (Fin (N * d))
    (fun _ ↦ a) (fun _ ↦ b)).symm
  exact ((MeasurePreserving.id (μ.prod ν)).prod ht).comp
    ((swap_middle μ _ ν _).comp ((hs μ).prod (hs ν)))

end Products

/-- A function computed from countably many possible records. -/
@[expose] def Recorded [MeasurableSpace X] (q : X → Y) : Prop :=
  ∃ (A : Type) (_ : MeasurableSpace A) (_ : Countable A) (_ : MeasurableSingletonClass A)
    (u : X → A) (v : A → Y), Measurable u ∧ ∀ x, q x = v (u x)

/-- The underlying spins and marked offspring labels. -/
abbrev Labelled (d : ℕ) (M : Type) := (Node d → Bool) × Sample d M

/-- Read an ordered tree after translating each mark. -/
@[expose] def readTree (f : M → Signs d) (r : ℕ) (x : Labelled d M) : Tree d :=
  code r x.1 (mapMarks f x.2)

variable [MeasurableSpace M] [MeasurableSingletonClass M] [Finite M]

theorem recorded_tree (f : M → Signs d) (r : ℕ) : Recorded (readTree f r) := by
  induction r with
  | zero =>
    refine ⟨Bool, inferInstance, inferInstance, inferInstance, fun x ↦ x.1 [],
      fun b ↦ .node b [] [], by fun_prop, ?_⟩
    intro x
    rw [readTree, code]
  | succ r ih =>
    obtain ⟨A, m, c, h, u, v, hu, hv⟩ := ih
    let T := Σ n : ℕ, Bool × (Fin n → Signs d) × (Fin (n * d) → A)
    let : MeasurableSpace T := ⊤
    let : MeasurableSingletonClass T := ⟨fun _ ↦ trivial⟩
    let record (n : ℕ) (x : Labelled d M) : T :=
      ⟨n, x.1 [], fun i ↦ f ((x.2 []).2 i),
        fun i ↦ u (shift (child i) x.1, shift (child i) x.2)⟩
    let output (z : T) := Tree.node z.2.1 (List.ofFn z.2.2.1)
      (List.ofFn fun i ↦ v (z.2.2.2 i))
    have hr (n : ℕ) : Measurable (record n) := by
      have hf := measurable_of_finite f
      have hz : Measurable (fun x : Labelled d M ↦
          ((x.1 [], fun i ↦ f ((x.2 []).2 i),
            fun i ↦ u (shift (child i) x.1, shift (child i) x.2)) :
            Bool × (Fin n → Signs d) × (Fin (n * d) → A))) := by
        unfold shift
        fun_prop
      exact (measurable_of_countable (fun z : Bool × (Fin n → Signs d) ×
        (Fin (n * d) → A) ↦ (⟨n, z⟩ : T))).comp hz
    have ht : Measurable fun z : ℕ × Labelled d M ↦ record z.1 z.2 :=
      measurable_from_prod_countable_right hr
    refine ⟨T, inferInstance, inferInstance, inferInstance, fun x ↦ record (x.2 []).1 x,
      output, ht.comp (by fun_prop : Measurable fun x : Labelled d M ↦ ((x.2 []).1, x)), ?_⟩
    intro x
    rw [readTree, code]
    refine congrArg (Tree.node _ _) (congrArg List.ofFn (funext fun i ↦ ?_))
    exact hv (shift (child i) x.1, shift (child i) x.2)

theorem Recorded.measurable [MeasurableSpace X] {q : X → Y} (hq : Recorded q)
    (g : Y → ℝ) : Measurable (fun x ↦ g (q x)) := by
  obtain ⟨A, m, c, h, u, v, hu, hv⟩ := hq
  simp only [hv]
  exact (measurable_of_countable (g ∘ v)).comp hu

theorem Recorded.list [MeasurableSpace X] {q : X → Y} (hq : Recorded q)
    (n : ℕ) (g : List Y → ℝ) :
    Measurable fun x : Fin n → X ↦ g (List.ofFn fun i ↦ q (x i)) := by
  obtain ⟨A, m, c, h, u, v, hu, hv⟩ := hq
  simp only [hv]
  exact (measurable_of_countable (fun t : Fin n → A ↦ g (List.ofFn fun i ↦ v (t i)))).comp
    (.of_eval fun i ↦ hu.comp (measurable_pi_apply i))

end

end

end Papers.arxiv_2611_05981.BallLimit
