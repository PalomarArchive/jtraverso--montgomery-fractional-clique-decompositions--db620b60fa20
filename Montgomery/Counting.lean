/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Montgomery.Basic

/-!
# Numbers of cliques (Section 3)

Under `δ̂(G) ≥ (1 − δ)n`, the clique counts `k_I` satisfy `k_I / n ≤ k_{I∖{i}} ≤ (1 + 2δr) k_I / n`
(Proposition 3.2), and every edge lies in `k/n² · (1 ± 9δr)` cliques (Lemma 3.3).

The cliques of `cl I` containing a clique `s ∈ cl I₀` correspond to the cliques of `cl (I \ I₀)`
inside the common neighbourhood of `s` (`card_cl_superset`); all counts below go through it.
-/

@[expose] public section

namespace Montgomery

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

/-- The standing hypotheses: `G` is `r`-partite with parts of size `n` and every vertex has at least
`(1 − δ)n` neighbours in every other part. -/
structure Dense (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin r) (n : ℕ) (δ : ℝ) :
    Prop where
  partite : IsPartite G part
  card_part : ∀ i, #(P part i) = n
  deg : ∀ v j, j ≠ part v → (1 - δ) * n ≤ #(nbrIn G part v j)
  δ_nonneg : 0 ≤ δ

theorem Dense.mono {n : ℕ} {δ δ' : ℝ} (hD : Dense G part n δ) (h : δ ≤ δ') :
    Dense G part n δ' where
  partite := hD.partite
  card_part := hD.card_part
  deg v j hj := le_trans (by gcongr) (hD.deg v j hj)
  δ_nonneg := hD.δ_nonneg.trans h

theorem Dense.pos {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (x : V) : 0 < n := by
  rw [← hD.card_part (part x)]
  exact card_pos.2 ⟨x, by simp [P]⟩

theorem mem_nbrIn_iff {v u : V} {i : Fin r} : u ∈ nbrIn G part v i ↔ G.Adj v u ∧ part u = i := by
  simp [nbrIn]

theorem nbrIn_subset (v : V) (i : Fin r) : nbrIn G part v i ⊆ P part i := by
  intro u hu
  simp only [nbrIn, P, mem_filter, mem_univ, true_and] at hu ⊢
  exact hu.2

/-- At most `δn` vertices of part `l` are not adjacent to `v`. -/
theorem card_sdiff_nbrIn_le {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (v : V) (l : Fin r)
    (hl : l ≠ part v) : (#(P part l \ nbrIn G part v l) : ℝ) ≤ δ * n := by
  rw [card_sdiff_of_subset (nbrIn_subset v l), Nat.cast_sub (card_le_card (nbrIn_subset v l)),
    hD.card_part l]
  have := hD.deg v l hl
  linarith

/-! ### Cliques with prescribed parts -/

theorem mem_cl_iff (hG : IsPartite G part) {I : Finset (Fin r)} {t : Finset V} :
    t ∈ cl G part I ↔ G.IsClique (t : Set V) ∧ t.image part = I := by
  simp only [cl, mem_filter, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    rw [← h3, card_image_of_injOn (injOn_part_of_isClique hG h1)]

theorem disjoint_of_disjoint_image {s t : Finset V}
    (h : Disjoint (s.image part) (t.image part)) : Disjoint s t := by
  rw [disjoint_left] at h ⊢
  intro x hxs hxt
  exact h (mem_image_of_mem part hxs) (mem_image_of_mem part hxt)

/-- The cliques of `cl I` containing `s ∈ cl I₀` are the cliques of `cl (I \ I₀)` in the common
neighbourhood of `s`, plus `s`. -/
theorem card_cl_superset (hG : IsPartite G part) {I I₀ : Finset (Fin r)} (hI : I₀ ⊆ I)
    {s : Finset V} (hs : s ∈ cl G part I₀) :
    #{K ∈ cl G part I | s ⊆ K} = #{T ∈ cl G part (I \ I₀) | ∀ t ∈ T, ∀ a ∈ s, G.Adj a t} := by
  rw [mem_cl_iff hG] at hs
  obtain ⟨hsc, hsI⟩ := hs
  apply card_nbij' (fun K => K \ s) (fun T => T ∪ s)
  · intro K hK
    simp only [mem_coe] at hK ⊢
    rw [mem_filter, mem_cl_iff hG] at hK
    obtain ⟨⟨hKc, hKI⟩, hsK⟩ := hK
    have hinj := injOn_part_of_isClique hG hKc
    rw [mem_filter, mem_cl_iff hG]
    refine ⟨⟨SimpleGraph.IsClique.subset (coe_subset.2 sdiff_subset) hKc, ?_⟩, ?_⟩
    · ext i
      simp only [mem_image, mem_sdiff]
      constructor
      · rintro ⟨x, ⟨hxK, hxs⟩, rfl⟩
        refine ⟨by rw [← hKI]; exact mem_image_of_mem part hxK, ?_⟩
        rw [← hsI, mem_image]
        rintro ⟨a, has, hax⟩
        exact hxs (hinj (hsK has) hxK hax ▸ has)
      · rintro ⟨hiI, hiI₀⟩
        rw [← hKI, mem_image] at hiI
        obtain ⟨x, hxK, rfl⟩ := hiI
        refine ⟨x, ⟨hxK, fun hxs => hiI₀ ?_⟩, rfl⟩
        rw [← hsI]
        exact mem_image_of_mem part hxs
    · intro t ht a ha
      rw [mem_sdiff] at ht
      exact hKc (hsK ha) ht.1 fun h => ht.2 (h ▸ ha)
  · intro T hT
    simp only [mem_coe] at hT ⊢
    rw [mem_filter, mem_cl_iff hG] at hT
    obtain ⟨⟨hTc, hTI⟩, hadj⟩ := hT
    rw [mem_filter, mem_cl_iff hG]
    refine ⟨⟨?_, ?_⟩, subset_union_right⟩
    · rw [coe_union]
      exact Set.pairwise_union.2
        ⟨hTc, hsc, fun a ha b hb _ => ⟨(hadj a ha b hb).symm, hadj a ha b hb⟩⟩
    · rw [image_union, hTI, hsI, sdiff_union_of_subset hI]
  · intro K hK
    exact sdiff_union_of_subset (mem_filter.1 hK).2
  · intro T hT
    simp only [mem_coe] at hT ⊢
    rw [mem_filter, mem_cl_iff hG] at hT
    apply union_sdiff_cancel_right
    apply disjoint_of_disjoint_image (part := part)
    rw [hT.1.2, hsI]
    exact sdiff_disjoint

theorem singleton_mem_cl (hG : IsPartite G part) (z : V) :
    ({z} : Finset V) ∈ cl G part {part z} := by
  rw [mem_cl_iff hG]
  exact ⟨by simp, by simp⟩

/-- The cliques of `cl I` through a vertex `z` of part `i ∈ I` are at most `k_{I∖{i}}`. -/
theorem card_cl_through_le (hG : IsPartite G part) (I : Finset (Fin r)) (z : V)
    (hz : part z ∈ I) :
    #{t ∈ cl G part I | z ∈ t} ≤ k G part (I.erase (part z)) := by
  have h := card_cl_superset hG (singleton_subset_iff.2 hz) (singleton_mem_cl hG z)
  simp only [singleton_subset_iff, sdiff_singleton_eq_erase] at h
  rw [h]
  exact card_filter_le _ _

/-- The `r`-cliques are the cliques of `cl univ`. -/
theorem cl_univ (hG : IsPartite G part) : cl G part univ = G.cliqueFinset r := by
  unfold cl
  rw [card_univ, Fintype.card_fin]
  exact filter_true_of_mem fun t ht => image_part_eq_univ hG ht

theorem k_empty : k G part ∅ = 1 := by
  unfold k cl
  rw [card_eq_one]
  refine ⟨∅, ?_⟩
  ext t
  simp only [mem_filter, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff, card_empty,
    image_eq_empty, mem_singleton, card_eq_zero]
  constructor
  · rintro ⟨⟨_, rfl⟩, _⟩
    rfl
  · rintro rfl
    exact ⟨⟨by simp, rfl⟩, rfl⟩

/-! ### Proposition 3.2 -/

/-- The vertices of part `i` adjacent to every vertex of `t`. -/
def ext (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin r) (t : Finset V) (i : Fin r) :
    Finset V :=
  {x ∈ P part i | ∀ y ∈ t, G.Adj y x}

/-- Each clique of `cl I` has exactly one vertex in part `i ∈ I`. -/
theorem k_eq_sum_through (hG : IsPartite G part) (I : Finset (Fin r)) {i : Fin r} (hi : i ∈ I) :
    k G part I = ∑ x ∈ P part i, #{K ∈ cl G part I | x ∈ K} := by
  unfold k
  rw [card_eq_sum_ones]
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun K hK => ?_
  rw [mem_cl_iff hG] at hK
  rw [← card_filter]
  rw [← hK.2] at hi
  obtain ⟨x, hxK, rfl⟩ := mem_image.1 hi
  symm
  rw [card_eq_one]
  refine ⟨x, ?_⟩
  ext y
  simp only [P, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨hy, hyK⟩
    exact injOn_part_of_isClique hG hK.1 hyK hxK hy
  · rintro rfl
    exact ⟨rfl, hxK⟩

/-- Each clique of `cl I` is a clique of `cl (I.erase i)` plus one vertex of part `i` adjacent to
all of it: `k_I = ∑_{K ∈ cl (I.erase i)} #(ext K i)`. -/
theorem k_eq_sum_ext (hG : IsPartite G part) (I : Finset (Fin r)) {i : Fin r} (hi : i ∈ I) :
    k G part I = ∑ t ∈ cl G part (I.erase i), #(ext G part t i) := by
  rw [k_eq_sum_through hG I hi]
  have h : ∀ x ∈ P part i, #{K ∈ cl G part I | x ∈ K} =
      #{T ∈ cl G part (I.erase i) | ∀ t ∈ T, G.Adj x t} := by
    intro x hx
    have hx' : part x = i := by simpa [P] using hx
    have := card_cl_superset hG (singleton_subset_iff.2 (hx' ▸ hi)) (singleton_mem_cl hG x)
    simpa only [singleton_subset_iff, mem_singleton, forall_eq, sdiff_singleton_eq_erase,
      hx'] using this
  rw [sum_congr rfl h]
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  simp only [ext, card_filter, G.adj_comm]

/-- The common neighbourhood in part `i` of a set `t` of vertices outside part `i`. -/
theorem card_ext_ge {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (t : Finset V) (i : Fin r)
    (ht : ∀ y ∈ t, part y ≠ i) :
    (1 - #t * δ) * n ≤ #(ext G part t i) := by
  have hsub : P part i ⊆ ext G part t i ∪ t.biUnion fun y => P part i \ nbrIn G part y i := by
    intro x hx
    by_cases h : ∀ y ∈ t, G.Adj y x
    · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
    · push Not at h
      obtain ⟨y, hy, hyx⟩ := h
      refine mem_union_right _ (mem_biUnion.2 ⟨y, hy, mem_sdiff.2 ⟨hx, ?_⟩⟩)
      simp only [nbrIn, mem_filter, mem_univ, true_and, not_and]
      exact fun h _ => hyx h
  have h1 : (n : ℝ) ≤ #(ext G part t i) + ∑ y ∈ t, (#(P part i \ nbrIn G part y i) : ℝ) := by
    have := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
    rw [hD.card_part i] at this
    exact_mod_cast this
  have h3 : ∑ y ∈ t, (#(P part i \ nbrIn G part y i) : ℝ) ≤ ∑ _y ∈ t, δ * n :=
    sum_le_sum fun y hy => card_sdiff_nbrIn_le hD y i (Ne.symm (ht y hy))
  rw [sum_const, nsmul_eq_mul] at h3
  linarith

theorem card_ext_le {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (t : Finset V) (i : Fin r) :
    #(ext G part t i) ≤ n := by
  rw [← hD.card_part i]
  exact card_le_card (filter_subset _ _)

/-- **Proposition 3.2, lower half.** `k_I ≤ n · k_{I∖{i}}`. -/
theorem k_le_mul_k_erase {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (I : Finset (Fin r))
    {i : Fin r} (hi : i ∈ I) : (k G part I : ℝ) ≤ n * k G part (I.erase i) := by
  rw [k_eq_sum_ext hD.partite I hi]
  push_cast
  calc ∑ t ∈ cl G part (I.erase i), (#(ext G part t i) : ℝ)
      ≤ ∑ _t ∈ cl G part (I.erase i), (n : ℝ) :=
        sum_le_sum fun t _ => by exact_mod_cast card_ext_le hD t i
    _ = n * k G part (I.erase i) := by rw [sum_const, nsmul_eq_mul, mul_comm]; rfl

/-- **Proposition 3.2, upper half.** For `δ ≤ 1/(2r)`, `n · k_{I∖{i}} ≤ (1 + 2δr) k_I`. -/
theorem mul_k_erase_le {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (hδ : δ * r ≤ 1 / 2)
    (I : Finset (Fin r)) {i : Fin r} (hi : i ∈ I) :
    (n : ℝ) * k G part (I.erase i) ≤ (1 + 2 * δ * r) * k G part I := by
  have hG := hD.partite
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hδ0 := hD.δ_nonneg
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hsum : (1 - r * δ) * n * k G part (I.erase i) ≤ (k G part I : ℝ) := by
    rw [k_eq_sum_ext hG I hi]
    push_cast
    calc (1 - r * δ) * n * (k G part (I.erase i) : ℝ)
        = ∑ _t ∈ cl G part (I.erase i), (1 - r * δ) * (n : ℝ) := by
          rw [sum_const, nsmul_eq_mul]; simp only [k]; ring
      _ ≤ _ := sum_le_sum fun t ht => by
          have ht' := (mem_cl_iff hG).1 ht
          have hpart : ∀ y ∈ t, part y ≠ i := fun y hy h => by
            have : part y ∈ t.image part := mem_image_of_mem part hy
            rw [ht'.2, h] at this
            simp at this
          have hcard : (#t : ℝ) ≤ r := by
            have : #t ≤ r := by
              calc #t = #(t.image part) :=
                    (card_image_of_injOn (injOn_part_of_isClique hG ht'.1)).symm
                _ ≤ #(univ : Finset (Fin r)) := card_le_card (subset_univ _)
                _ = r := by simp
            exact_mod_cast this
          have := card_ext_ge hD t i hpart
          nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hcard) hδ0) hn]
  have hk : (0 : ℝ) ≤ k G part (I.erase i) := Nat.cast_nonneg _
  have h1p : (0 : ℝ) ≤ 1 + 2 * δ * r := by nlinarith [mul_nonneg hδ0 hr0]
  have h1 := mul_le_mul_of_nonneg_left hsum h1p
  have h2 : 0 ≤ (δ * r) * (1 - 2 * (δ * r)) * (n * k G part (I.erase i)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hδ0 hr0) (by linarith)) (mul_nonneg hn hk)
  nlinarith [h1, h2]

theorem k_pos {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (hδ : δ * r ≤ 1 / 2) (hn : 0 < n)
    (I : Finset (Fin r)) : 0 < k G part I := by
  induction I using Finset.induction_on with
  | empty => simp [k_empty]
  | insert i I hi ih =>
    have h := mul_k_erase_le hD hδ (insert i I) (mem_insert_self i I)
    rw [erase_insert hi] at h
    have h1 : (0 : ℝ) < n * k G part I :=
      mul_pos (by exact_mod_cast hn) (by exact_mod_cast ih)
    have h2 : (0 : ℝ) < (1 + 2 * δ * r) * k G part (insert i I) := h1.trans_le h
    have h3 : (0 : ℝ) < k G part (insert i I) := by
      by_contra hc
      push Not at hc
      have : (k G part (insert i I) : ℝ) = 0 := le_antisymm hc (Nat.cast_nonneg _)
      rw [this, mul_zero] at h2
      exact lt_irrefl _ h2
    exact_mod_cast h3

/-- The cliques of `cl J` meeting a set `B` with at most `βn` vertices in each part of `J` are at
most `#J · β(1 + 2δr) · k_J`. -/
theorem card_cl_meet_le {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (hδr : δ * r ≤ 1 / 2)
    (J : Finset (Fin r)) (B : Finset V) {β : ℝ} (hβ : 0 ≤ β)
    (hB : ∀ l ∈ J, (#{z ∈ B | part z = l} : ℝ) ≤ β * n) :
    (#{T ∈ cl G part J | ∃ z ∈ T, z ∈ B} : ℝ) ≤ #J * (β * (1 + 2 * δ * r)) * k G part J := by
  have hG := hD.partite
  have hδ0 := hD.δ_nonneg
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h1p : (0 : ℝ) ≤ 1 + 2 * δ * r := by nlinarith [mul_nonneg hδ0 hr0]
  have hcover : {T ∈ cl G part J | ∃ z ∈ T, z ∈ B} ⊆
      J.biUnion fun l => {z ∈ B | part z = l}.biUnion fun z => {T ∈ cl G part J | z ∈ T} := by
    intro T hT
    obtain ⟨hTJ, z, hzT, hzB⟩ := mem_filter.1 hT
    have hTJ' := (mem_cl_iff hG).1 hTJ
    refine mem_biUnion.2 ⟨part z, ?_, mem_biUnion.2 ⟨z, mem_filter.2 ⟨hzB, rfl⟩,
      mem_filter.2 ⟨hTJ, hzT⟩⟩⟩
    rw [← hTJ'.2]
    exact mem_image_of_mem part hzT
  have h2 : ∀ l ∈ J, #({z ∈ B | part z = l}.biUnion fun z => {T ∈ cl G part J | z ∈ T}) ≤
      #{z ∈ B | part z = l} * k G part (J.erase l) := by
    intro l hl
    refine card_biUnion_le.trans ?_
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun z hz => ?_
    have hzl : part z = l := (mem_filter.1 hz).2
    have := card_cl_through_le hG J z (by rw [hzl]; exact hl)
    rwa [hzl] at this
  have h3 : ∀ l ∈ J, (#{z ∈ B | part z = l} : ℝ) * k G part (J.erase l) ≤
      β * (1 + 2 * δ * r) * k G part J := by
    intro l hl
    have hs := mul_k_erase_le hD hδr J hl
    have hk0 : (0 : ℝ) ≤ k G part (J.erase l) := Nat.cast_nonneg _
    calc (#{z ∈ B | part z = l} : ℝ) * k G part (J.erase l)
        ≤ (β * n) * k G part (J.erase l) := mul_le_mul_of_nonneg_right (hB l hl) hk0
      _ = β * (n * k G part (J.erase l)) := by ring
      _ ≤ β * ((1 + 2 * δ * r) * k G part J) := mul_le_mul_of_nonneg_left hs hβ
      _ = _ := by ring
  calc (#{T ∈ cl G part J | ∃ z ∈ T, z ∈ B} : ℝ)
      ≤ ∑ l ∈ J, (#{z ∈ B | part z = l} : ℝ) * k G part (J.erase l) := by
        exact_mod_cast ((card_le_card hcover).trans card_biUnion_le).trans (sum_le_sum h2)
    _ ≤ ∑ _l ∈ J, β * (1 + 2 * δ * r) * (k G part J : ℝ) := sum_le_sum h3
    _ = #J * (β * (1 + 2 * δ * r)) * k G part J := by
        rw [sum_const, nsmul_eq_mul]
        ring

/-! ### Cliques through vertices and edges -/

/-- The number of `r`-cliques through the pair `{x, y}`. -/
def zPair (r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℕ :=
  #{K ∈ G.cliqueFinset r | x ∈ K ∧ y ∈ K}

/-- The number of `r`-cliques through `x`. -/
def zVert (r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : ℕ :=
  #{K ∈ G.cliqueFinset r | x ∈ K}

theorem zPair_comm (x y : V) : zPair r G x y = zPair r G y x := by
  unfold zPair
  congr 1
  ext K
  simp only [mem_filter]
  tauto

theorem zPair_eq_zero {x y : V} (hne : x ≠ y) (h : ¬ G.Adj x y) : zPair r G x y = 0 := by
  unfold zPair
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro K hK ⟨hx, hy⟩
  exact h ((SimpleGraph.mem_cliqueFinset_iff.1 hK).1 hx hy hne)

theorem load_const (c : ℝ) (p q : V) : load r G (fun _ => c) p q = c * zPair r G p q := by
  simp [load, zPair, sum_const, nsmul_eq_mul, mul_comm]

theorem vload_const (c : ℝ) (p : V) : vload r G (fun _ => c) p = c * zVert r G p := by
  simp [vload, zVert, sum_const, nsmul_eq_mul, mul_comm]

/-- The cliques through `v` are counted by the cliques through the edges from `v` to part `i`. -/
theorem sum_zPair_nbrIn (hG : IsPartite G part) {v : V} {i : Fin r} (hi : i ≠ part v) :
    ∑ u ∈ nbrIn G part v i, (zPair r G v u : ℝ) = zVert r G v := by
  have h := sum_load_part hG (fun _ => (1 : ℝ)) v i hi
  simp only [load_const, vload_const, one_mul] at h
  rw [← h]
  apply sum_subset (nbrIn_subset v i)
  intro u hu hnot
  simp only [nbrIn, P, mem_filter, mem_univ, true_and, not_and] at hu hnot
  have hne : v ≠ u := by
    rintro rfl
    exact hi hu.symm
  simp [zPair_eq_zero hne fun h => hnot h hu]

/-- The loads at `v` towards part `i` sum to the weight on the cliques through `v`. -/
theorem sum_load_nbrIn (hG : IsPartite G part) (ψ : Finset V → ℝ) {v : V} {i : Fin r}
    (hi : i ≠ part v) : ∑ u ∈ nbrIn G part v i, load r G ψ v u = vload r G ψ v := by
  rw [← sum_load_part hG ψ v i hi]
  apply sum_subset (nbrIn_subset v i)
  intro u hu hnot
  simp only [nbrIn, P, mem_filter, mem_univ, true_and, not_and] at hu hnot
  have hne : v ≠ u := by
    rintro rfl
    exact hi hu.symm
  exact load_eq_zero_of_not_adj ψ hne fun h => hnot h hu

/-- The `r`-cliques are the cliques of `cl univ`, and each has one vertex in each part. -/
theorem sum_zVert_part (hG : IsPartite G part) (i : Fin r) :
    ∑ v ∈ P part i, zVert r G v = #(G.cliqueFinset r) := by
  unfold zVert
  simp_rw [card_filter]
  rw [sum_comm, card_eq_sum_ones]
  refine sum_congr rfl fun K hK => ?_
  rw [← card_filter, ← card_filter_part_eq_one hG hK i]
  congr 1
  ext x
  simp [P, and_comm]

/-- **Lemma 3.3.** For `δ ≤ 1/(8r)` and every edge `xy`,
`|z_{xy} − k/n²| ≤ 9δr · k/n²`, `k = k_{[r]}`. -/
theorem abs_zPair_sub_le {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (hr : 3 ≤ r)
    (hδ : δ * (8 * r) ≤ 1) (hn : 0 < n) {x y : V} (hxy : G.Adj x y) :
    |(zPair r G x y : ℝ) - k G part univ / n ^ 2| ≤
      9 * δ * r * (k G part univ / n ^ 2) := by
  have hG := hD.partite
  have hδ0 := hD.δ_nonneg
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hδr8 : δ * r ≤ 1 / 8 := by linarith
  have hδr : δ * r ≤ 1 / 2 := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := hn'.le
  have h1p : (0 : ℝ) ≤ 1 + 2 * δ * r := by nlinarith [mul_nonneg hδ0 hr0]
  obtain ⟨i, hi⟩ : ∃ i, part x = i := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, part y = j := ⟨_, rfl⟩
  have hij : i ≠ j := by rw [← hi, ← hj]; exact hG x y hxy
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin r), J = (univ.erase i).erase j := ⟨_, rfl⟩
  have hjmem : j ∈ univ.erase i := mem_erase.2 ⟨hij.symm, mem_univ _⟩
  -- the cliques through `xy` are the cliques of `cl J` in the common neighbourhood
  have hzA : zPair r G x y = #{T ∈ cl G part J | ∀ t ∈ T, G.Adj x t ∧ G.Adj y t} := by
    have hs : ({x, y} : Finset V) ∈ cl G part {i, j} := by
      rw [mem_cl_iff hG]
      refine ⟨?_, by simp [image_insert, hi, hj]⟩
      rw [coe_pair]
      exact SimpleGraph.isClique_pair.2 fun _ => hxy
    have h := card_cl_superset hG (subset_univ {i, j}) hs
    have hJ' : (univ : Finset (Fin r)) \ {i, j} = J := by
      ext l
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, hJ, mem_erase]
      tauto
    have e1 : ({K ∈ G.cliqueFinset r | x ∈ K ∧ y ∈ K} : Finset (Finset V)) =
        {K ∈ G.cliqueFinset r | {x, y} ⊆ K} := by
      ext K
      simp [insert_subset_iff]
    have e2 : ({T ∈ cl G part J | ∀ t ∈ T, ∀ a ∈ ({x, y} : Finset V), G.Adj a t} :
        Finset (Finset V)) = {T ∈ cl G part J | ∀ t ∈ T, G.Adj x t ∧ G.Adj y t} := by
      ext T
      simp
    rw [hJ'] at h
    rw [zPair, e1, ← cl_univ hG, h, e2]
  -- the cliques of `cl J` that are not in the common neighbourhood
  have hfil := card_filter_add_card_filter_not
    (s := cl G part J) (fun T => ∀ t ∈ T, G.Adj x t ∧ G.Adj y t)
  have hbad : ∀ l ∈ J, (#{z ∈ P part l | ¬ (G.Adj x z ∧ G.Adj y z)} : ℝ) ≤ 2 * δ * n := by
    intro l hl
    rw [hJ] at hl
    have hlj : l ≠ j := (mem_erase.1 hl).1
    have hli : l ≠ i := (mem_erase.1 (mem_erase.1 hl).2).1
    have hsub : {z ∈ P part l | ¬ (G.Adj x z ∧ G.Adj y z)} ⊆
        (P part l \ nbrIn G part x l) ∪ (P part l \ nbrIn G part y l) := by
      intro z hz
      simp only [mem_filter, P, mem_univ, true_and, nbrIn, mem_union, mem_sdiff,
        not_and_or] at hz ⊢
      tauto
    have hx := card_sdiff_nbrIn_le hD x l (by rw [hi]; exact hli)
    have hy := card_sdiff_nbrIn_le hD y l (by rw [hj]; exact hlj)
    calc (#{z ∈ P part l | ¬ (G.Adj x z ∧ G.Adj y z)} : ℝ)
        ≤ #((P part l \ nbrIn G part x l) ∪ (P part l \ nbrIn G part y l)) := by
          exact_mod_cast card_le_card hsub
      _ ≤ #(P part l \ nbrIn G part x l) + #(P part l \ nbrIn G part y l) := by
          exact_mod_cast card_union_le _ _
      _ ≤ δ * n + δ * n := add_le_add hx hy
      _ = 2 * δ * n := by ring
  have hcover : {T ∈ cl G part J | ¬ ∀ t ∈ T, G.Adj x t ∧ G.Adj y t} ⊆
      J.biUnion fun l => {z ∈ P part l | ¬ (G.Adj x z ∧ G.Adj y z)}.biUnion
        fun z => {T ∈ cl G part J | z ∈ T} := by
    intro T hT
    rw [mem_filter] at hT
    obtain ⟨hTJ, hnot⟩ := hT
    push Not at hnot
    obtain ⟨t, htT, ht⟩ := hnot
    have hTJ' := (mem_cl_iff hG).1 hTJ
    rw [mem_biUnion]
    refine ⟨part t, ?_, ?_⟩
    · rw [← hTJ'.2]
      exact mem_image_of_mem part htT
    · rw [mem_biUnion]
      refine ⟨t, mem_filter.2 ⟨by simp [P], fun h => ht h.1 h.2⟩, mem_filter.2 ⟨hTJ, htT⟩⟩
  have hbadcard : (#{T ∈ cl G part J | ¬ ∀ t ∈ T, G.Adj x t ∧ G.Adj y t} : ℝ) ≤
      r * (2 * δ * (1 + 2 * δ * r)) * k G part J := by
    have h1 := (card_le_card hcover).trans card_biUnion_le
    have h2 : ∀ l ∈ J, #({z ∈ P part l | ¬ (G.Adj x z ∧ G.Adj y z)}.biUnion
        fun z => {T ∈ cl G part J | z ∈ T}) ≤
          #{z ∈ P part l | ¬ (G.Adj x z ∧ G.Adj y z)} * k G part (J.erase l) := by
      intro l hl
      refine card_biUnion_le.trans ?_
      rw [← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun z hz => ?_
      have hzl : part z = l := by
        simp only [mem_filter, P, mem_univ, true_and] at hz
        exact hz.1
      have := card_cl_through_le hG J z (by rw [hzl]; exact hl)
      rwa [hzl] at this
    have h3 : ∀ l ∈ J, (#{z ∈ P part l | ¬ (G.Adj x z ∧ G.Adj y z)} : ℝ) *
        k G part (J.erase l) ≤ 2 * δ * (1 + 2 * δ * r) * k G part J := by
      intro l hl
      have hs := mul_k_erase_le hD hδr J hl
      have hk0 : (0 : ℝ) ≤ k G part (J.erase l) := Nat.cast_nonneg _
      calc (#{z ∈ P part l | ¬ (G.Adj x z ∧ G.Adj y z)} : ℝ) * k G part (J.erase l)
          ≤ (2 * δ * n) * k G part (J.erase l) := mul_le_mul_of_nonneg_right (hbad l hl) hk0
        _ = 2 * δ * (n * k G part (J.erase l)) := by ring
        _ ≤ 2 * δ * ((1 + 2 * δ * r) * k G part J) :=
            mul_le_mul_of_nonneg_left hs (by linarith)
        _ = _ := by ring
    have hJcard : (#J : ℝ) ≤ r := by
      have : #J ≤ r := (card_le_univ J).trans (by simp)
      exact_mod_cast this
    have hKJ0 : (0 : ℝ) ≤ k G part J := Nat.cast_nonneg _
    calc (#{T ∈ cl G part J | ¬ ∀ t ∈ T, G.Adj x t ∧ G.Adj y t} : ℝ)
        ≤ ∑ l ∈ J, (#{z ∈ P part l | ¬ (G.Adj x z ∧ G.Adj y z)} : ℝ) * k G part (J.erase l) := by
          exact_mod_cast h1.trans (sum_le_sum h2)
      _ ≤ ∑ _l ∈ J, 2 * δ * (1 + 2 * δ * r) * (k G part J : ℝ) := sum_le_sum h3
      _ = #J * (2 * δ * (1 + 2 * δ * r) * k G part J) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ r * (2 * δ * (1 + 2 * δ * r) * k G part J) :=
          mul_le_mul_of_nonneg_right hJcard
            (mul_nonneg (mul_nonneg (by linarith) h1p) hKJ0)
      _ = _ := by ring
  -- `k_J` against `k / n²`
  have u1 := mul_k_erase_le hD hδr (univ.erase i) hjmem
  have u2 := mul_k_erase_le hD hδr univ (mem_univ i)
  have l1 := k_le_mul_k_erase hD univ (mem_univ i)
  have l2 := k_le_mul_k_erase hD (univ.erase i) hjmem
  rw [← hJ] at u1 l2
  have hup : (n : ℝ) ^ 2 * k G part J ≤ (1 + 2 * δ * r) ^ 2 * k G part univ := by
    have a1 := mul_le_mul_of_nonneg_left u1 hn0
    have a2 := mul_le_mul_of_nonneg_left u2 h1p
    nlinarith [a1, a2]
  have hlo : (k G part univ : ℝ) ≤ n ^ 2 * k G part J := by
    have a1 := mul_le_mul_of_nonneg_left l2 hn0
    nlinarith [l1, a1]
  have hn2 : (0 : ℝ) < n ^ 2 := pow_pos hn' 2
  have hA0 : (0 : ℝ) ≤ k G part univ / n ^ 2 := div_nonneg (Nat.cast_nonneg _) hn2.le
  have hKJ_up : (k G part J : ℝ) ≤ (1 + 2 * δ * r) ^ 2 * (k G part univ / n ^ 2) := by
    rw [← mul_div_assoc, le_div_iff₀ hn2]
    nlinarith [hup]
  have hKJ_lo : (k G part univ / n ^ 2 : ℝ) ≤ k G part J := by
    rw [div_le_iff₀ hn2]
    nlinarith [hlo]
  have hfilR : (k G part J : ℝ) = zPair r G x y +
      #{T ∈ cl G part J | ¬ ∀ t ∈ T, G.Adj x t ∧ G.Adj y t} := by
    rw [hzA]
    unfold k
    exact_mod_cast hfil.symm
  have hbad0 : (0 : ℝ) ≤ #{T ∈ cl G part J | ¬ ∀ t ∈ T, G.Adj x t ∧ G.Adj y t} :=
    Nat.cast_nonneg _
  rw [abs_le]
  constructor
  · -- lower bound
    have f2 : r * (2 * δ * (1 + 2 * δ * r)) ≤ 3 * (δ * r) := by
      nlinarith [mul_nonneg hδ0 hr0]
    have f3 := mul_le_mul_of_nonneg_right f2 (Nat.cast_nonneg (k G part J) : (0 : ℝ) ≤ _)
    have f4 : (1 - 3 * (δ * r)) * (k G part univ / n ^ 2) ≤ (1 - 3 * (δ * r)) * k G part J :=
      mul_le_mul_of_nonneg_left hKJ_lo (by linarith)
    have f5 : 0 ≤ δ * r * (k G part univ / n ^ 2) := mul_nonneg (mul_nonneg hδ0 hr0) hA0
    nlinarith [f3, f4, f5, hbadcard, hfilR]
  · -- upper bound
    have e3 : (1 + 2 * δ * r) ^ 2 ≤ 1 + 9 * (δ * r) := by
      nlinarith [mul_nonneg hδ0 hr0]
    have e4 := mul_le_mul_of_nonneg_right e3 hA0
    nlinarith [e4, hKJ_up, hfilR, hbad0]

end Montgomery
