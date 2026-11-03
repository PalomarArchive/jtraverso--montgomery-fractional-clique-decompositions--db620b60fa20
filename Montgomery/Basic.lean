/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# The partite setting

An `r`-partite graph `G` with `part : V → Fin r`; its `r`-cliques meet every part exactly once.
Weightings of the cliques are functions `ψ : Finset V → ℝ`; the weight they put on a pair of
vertices (`load`), on a vertex (`vload`) and in total (`total`) are linear in `ψ`.
-/

@[expose] public section

namespace Montgomery

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

section Setting

variable (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin r)

/-- Adjacent vertices lie in different parts. -/
def IsPartite : Prop := ∀ u v, G.Adj u v → part u ≠ part v

/-- The part `i`. -/
def P (i : Fin r) : Finset V := {v | part v = i}

/-- The neighbours of `v` in part `i`. -/
def nbrIn (v : V) (i : Fin r) : Finset V := {u | G.Adj v u ∧ part u = i}

/-- The cliques with exactly one vertex in each part of `I`. -/
def cl (I : Finset (Fin r)) : Finset (Finset V) :=
  (G.cliqueFinset I.card).filter fun t => t.image part = I

/-- `k_I`. -/
def k (I : Finset (Fin r)) : ℕ := #(cl G part I)

end Setting

/-- The weight a clique weighting puts on the pair `{p, q}`. -/
def load (r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : Finset V → ℝ) (p q : V) : ℝ :=
  ∑ K ∈ G.cliqueFinset r with p ∈ K ∧ q ∈ K, ψ K

/-- The weight on the cliques through `p`. -/
def vload (r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : Finset V → ℝ) (p : V) : ℝ :=
  ∑ K ∈ G.cliqueFinset r with p ∈ K, ψ K

/-- The total weight. -/
def total (r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : Finset V → ℝ) : ℝ :=
  ∑ K ∈ G.cliqueFinset r, ψ K


section Linear

variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem load_add (ψ φ : Finset V → ℝ) (p q : V) :
    load r G (ψ + φ) p q = load r G ψ p q + load r G φ p q := by
  simp [load, sum_add_distrib]

theorem load_smul (c : ℝ) (ψ : Finset V → ℝ) (p q : V) :
    load r G (c • ψ) p q = c * load r G ψ p q := by
  simp [load, mul_sum]

theorem load_sum {ι : Type*} (s : Finset ι) (ψ : ι → Finset V → ℝ) (p q : V) :
    load r G (∑ i ∈ s, ψ i) p q = ∑ i ∈ s, load r G (ψ i) p q := by
  simp only [load, Finset.sum_apply]
  exact sum_comm

theorem load_sub (ψ φ : Finset V → ℝ) (p q : V) :
    load r G (ψ - φ) p q = load r G ψ p q - load r G φ p q := by
  simp [load, sum_sub_distrib]

theorem load_comm (ψ : Finset V → ℝ) (p q : V) :
    load r G ψ p q = load r G ψ q p := by
  simp only [load, and_comm]

/-- The load of the indicator of one clique. -/
theorem load_single (T : Finset V) (p q : V) :
    load r G (Pi.single T 1) p q =
      if T ∈ G.cliqueFinset r ∧ p ∈ T ∧ q ∈ T then 1 else 0 := by
  unfold load
  rw [sum_filter]
  by_cases hT : T ∈ G.cliqueFinset r
  · rw [sum_eq_single_of_mem T hT]
    · by_cases h : p ∈ T ∧ q ∈ T <;> simp [h, hT]
    · intro K _ hK
      simp [Pi.single_apply, hK]
  · rw [sum_eq_zero]
    · simp [hT]
    · intro K hK
      have : K ≠ T := fun h => hT (h ▸ hK)
      simp [Pi.single_apply, this]

theorem vload_add (ψ φ : Finset V → ℝ) (p : V) :
    vload r G (ψ + φ) p = vload r G ψ p + vload r G φ p := by
  simp [vload, sum_add_distrib]

theorem total_add (ψ φ : Finset V → ℝ) :
    total r G (ψ + φ) = total r G ψ + total r G φ := by
  simp [total, sum_add_distrib]

theorem total_smul (c : ℝ) (ψ : Finset V → ℝ) :
    total r G (c • ψ) = c * total r G ψ := by
  simp [total, mul_sum]

theorem total_sum {ι : Type*} (s : Finset ι) (ψ : ι → Finset V → ℝ) :
    total r G (∑ i ∈ s, ψ i) = ∑ i ∈ s, total r G (ψ i) := by
  simp only [total, Finset.sum_apply]
  exact sum_comm

theorem total_sub (ψ φ : Finset V → ℝ) :
    total r G (ψ - φ) = total r G ψ - total r G φ := by
  simp [total, sum_sub_distrib]

theorem total_single (T : Finset V) :
    total r G (Pi.single T 1) = if T ∈ G.cliqueFinset r then 1 else 0 := by
  unfold total
  by_cases hT : T ∈ G.cliqueFinset r
  · rw [sum_eq_single_of_mem T hT]
    · simp [hT]
    · intro K _ hK
      simp [Pi.single_apply, hK]
  · rw [sum_eq_zero]
    · simp [hT]
    · intro K hK
      have : K ≠ T := fun h => hT (h ▸ hK)
      simp [Pi.single_apply, this]

theorem load_eq_zero_of_not_adj (ψ : Finset V → ℝ) {p q : V} (hne : p ≠ q) (h : ¬ G.Adj p q) :
    load r G ψ p q = 0 := by
  unfold load
  rw [sum_eq_zero]
  intro K hK
  rw [mem_filter] at hK
  exact absurd ((SimpleGraph.mem_cliqueFinset_iff.1 hK.1).1 hK.2.1 hK.2.2 hne) h

end Linear

section Transversal

variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

/-- `part` is injective on a clique of a partite graph. -/
theorem injOn_part_of_isClique (hG : IsPartite G part) {K : Finset V}
    (hK : G.IsClique (K : Set V)) : Set.InjOn part K := by
  intro x hx y hy hxy
  by_contra hne
  exact hG x y (hK hx hy hne) hxy

/-- An `r`-clique of an `r`-partite graph meets every part. -/
theorem image_part_eq_univ (hG : IsPartite G part) {K : Finset V}
    (hK : K ∈ G.cliqueFinset r) : K.image part = univ := by
  rw [SimpleGraph.mem_cliqueFinset_iff] at hK
  apply eq_univ_of_card
  rw [card_image_of_injOn (injOn_part_of_isClique hG hK.1), hK.2, Fintype.card_fin]

/-- An `r`-clique of an `r`-partite graph has exactly one vertex in each part. -/
theorem card_filter_part_eq_one (hG : IsPartite G part) {K : Finset V}
    (hK : K ∈ G.cliqueFinset r) (i : Fin r) : #{x ∈ K | part x = i} = 1 := by
  have himg := image_part_eq_univ hG hK
  have hi : i ∈ K.image part := himg ▸ mem_univ i
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
  rw [card_eq_one]
  refine ⟨x, ?_⟩
  ext y
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hy, hxy⟩
    rw [SimpleGraph.mem_cliqueFinset_iff] at hK
    exact injOn_part_of_isClique hG hK.1 hy hx hxy
  · rintro rfl
    exact ⟨hx, rfl⟩

/-- **The vertex identity.** For `i ≠ part p`, summing the loads of `p` with the vertices of part
`i` gives the weight on the cliques through `p`. -/
theorem sum_load_part (hG : IsPartite G part) (ψ : Finset V → ℝ) (p : V) (i : Fin r)
    (hi : i ≠ part p) :
    ∑ q ∈ P part i, load r G ψ p q = vload r G ψ p := by
  unfold load vload
  rw [sum_comm' (t' := (G.cliqueFinset r).filter (p ∈ ·))
    (s' := fun K => K.filter fun q => part q = i)]
  · apply sum_congr rfl
    intro K hK
    rw [sum_const, card_filter_part_eq_one hG (mem_filter.1 hK).1 i, one_smul]
  · intro q K
    simp only [P, mem_filter, mem_univ, true_and]
    tauto

end Transversal

end Montgomery
