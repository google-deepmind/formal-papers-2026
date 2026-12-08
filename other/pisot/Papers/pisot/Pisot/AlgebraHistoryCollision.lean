/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.AlgebraSharedParentMetric
public import Papers.pisot.Pisot.MefHistory

public section

/-! A shared level-zero tile makes two genuine inverse histories
asymptotic under forward inflation in the topology of the entire history. -/

noncomputable section

namespace Papers.pisot.Pisot.Native.NativeHistory

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Set Filter Function
open scoped Topology

variable {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ}
variable {hp : IsPrimitive σ} {hl : IsPerronLength σ β ℓ}

theorem inflation_iterate_head (x : NativeHistory hp hl) (n : ℕ) :
    (((inflation hp hl)^[n]) x).val 0 = ((nativeInflation σ β ℓ hp.nonerasing hl)^[n])
        (x.val 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',inflation_zero,ih,iterate_succ_apply']

theorem inflation_iterate_matching_level (x : NativeHistory hp hl) (n : ℕ) :
    (((inflation hp hl)^[n]) x).val n = x.val 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',inflation_succ,ih]

theorem inflation_iterate_level_of_ge (x : NativeHistory hp hl) {k n : ℕ} (h : k ≤ n) :
    (((inflation hp hl)^[n]) x).val k =
      ((nativeInflation σ β ℓ hp.nonerasing hl)^[n-k]) (x.val 0) := by
  have h' : k+(n-k)=n := by omega
  calc
    _ = (((inflation hp hl)^[k+(n-k)]) x).val k := by rw [h']
    _ = _ := by rw [iterate_add_apply,inflation_iterate_matching_level,inflation_iterate_head]

/-- Coordinatewise convergence of distances for every scalar continuous
observation implies convergence for every continuous observation of the
whole compact history, by a finite open cover away from its diagonal. -/
theorem observed_distance_of_level_distances {E : Type*} [PseudoMetricSpace E]
    (x y : ℕ → NativeHistory hp hl) (F : C(NativeHistory hp hl, E))
    (hobs : ∀ k : ℕ, ∀ g : C(Suspension σ ℓ,ℝ),
      Tendsto (fun n : ℕ ↦ dist (g ((x n).val k)) (g ((y n).val k))) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ dist (F (x n)) (F (y n))) atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let H := NativeHistory hp hl
  let K : Set (H × H) := {p | ε ≤ dist (F p.1) (F p.2)}
  have hK : IsCompact K := (isClosed_le continuous_const
    ((F.continuous.comp continuous_fst).dist (F.continuous.comp continuous_snd))).isCompact
  have hsep (p : K) : ∃ k : ℕ, ∃ g : C(Suspension σ ℓ,ℝ),
      0 < dist (g (p.val.1.val k)) (g (p.val.2.val k)) := by
    have hn : p.val.1 ≠ p.val.2 := by
      intro he
      have hh := p.property
      change ε ≤ dist (F p.val.1) (F p.val.2) at hh
      rw [he,dist_self] at hh
      linarith
    obtain ⟨k,hk⟩ : ∃ k, p.val.1.val k ≠ p.val.2.val k := by
      by_contra! he
      exact hn (Subtype.ext (funext he))
    obtain ⟨_,_,g,hg,_⟩ := exists_separating_patch_probe σ ℓ hl.1 _ _ hk
    exact ⟨k,g,dist_pos.mpr hg⟩
  choose k g hpos using hsep
  let obs (p : K) : C(H,ℝ) := ⟨fun z ↦ g p (z.val (k p)),
    (g p).continuous.comp (continuous_level (k p))⟩
  let δ (p : K) := dist (obs p p.val.1) (obs p p.val.2) / 2
  have hδ (p : K) : 0 < δ p := half_pos (hpos p)
  let U (p : K) : Set (H × H) := {q | δ p < dist (obs p q.1) (obs p q.2)}
  have hopen (p : K) : IsOpen (U p) := isOpen_lt continuous_const
    (((obs p).continuous.comp continuous_fst).dist ((obs p).continuous.comp continuous_snd))
  have hmem (p : K) : p.val ∈ U p := half_lt_self (hpos p)
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover U hopen (fun q hq ↦ mem_iUnion.mpr ⟨⟨q,hq⟩,hmem _⟩)
  have hsmall (p : K) : ∃ N : ℕ, ∀ n ≥ N, dist (obs p (x n)) (obs p (y n)) < δ p := by
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (hobs (k p) (g p)) (δ p) (hδ p)
    refine ⟨N,fun n hn ↦ ?_⟩
    change dist (g p ((x n).val (k p))) (g p ((y n).val (k p))) < δ p
    simpa only [Real.dist_eq,sub_zero,abs_abs] using hN n hn
  choose N hN using hsmall
  refine ⟨∑ p ∈ T,N p,fun n hn ↦ ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  by_contra! hd
  obtain ⟨p,hpT,hpU⟩ := mem_iUnion₂.mp (hT (show (x n,y n) ∈ K from hd))
  exact (not_lt_of_ge (hN p n ((Finset.single_le_sum (fun j _ ↦ Nat.zero_le (N j)) hpT).trans
      hn)).le) hpU

/-- If two level-zero rows share a positioned tile containing the origin
in its interior, forward inflation sends their entire histories to distance
zero after applying any continuous map to a pseudometric space. -/
theorem shared_parent_distance_tendsto {E : Type*} [PseudoMetricSpace E] (hβ : 1 < β)
    (x y : NativeHistory hp hl) {a : ℝ} {i : Letter}
    (hx : nativeTileAt σ ℓ (x.val 0) a i) (hy : nativeTileAt σ ℓ (y.val 0) a i)
    (ha : a < 0) (he : 0 < a + ℓ i) (F : C(NativeHistory hp hl, E)) :
    Tendsto (fun n : ℕ ↦ dist (F (((inflation hp hl)^[n]) x))
      (F (((inflation hp hl)^[n]) y))) atTop (𝓝 0) := by
  apply observed_distance_of_level_distances _ _ F
  intro k g
  have hnative := shared_parent_native_distance_tendsto σ β ℓ hβ hp.nonerasing hl
    _ _ hx hy ha he g
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hnative ε hε
  refine ⟨N+k,fun n hn ↦ ?_⟩
  have hk : k ≤ n := by omega
  change dist (dist (g ((((inflation hp hl)^[n]) x).val k))
    (g ((((inflation hp hl)^[n]) y).val k))) 0 < ε
  rw [inflation_iterate_level_of_ge x hk,inflation_iterate_level_of_ge y hk]
  exact hN (n-k) (by omega)

end Papers.pisot.Pisot.Native.NativeHistory
