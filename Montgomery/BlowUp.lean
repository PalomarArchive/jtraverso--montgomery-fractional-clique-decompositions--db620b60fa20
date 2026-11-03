/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Montgomery.Main

/-!
# The non-partite consequence

The `r`-fold blow-up `Ĝ` of `G` has vertex set `V × Fin r` and `(x, i) ~ (y, j)` iff `i ≠ j` and
`x ~ y`. It is `r`-partite (by the second coordinate), `K_r`-divisible, with parts of size `#V`,
and every vertex `(x, i)` has `deg x` neighbours in every other part. An `r`-clique of `Ĝ` projects
to an `r`-clique of `G`, and the `r(r − 1)` edges `(x, i)(y, j)`, `i ≠ j`, over an edge `xy` of `G`
have total load `r(r − 1)`, so averaging a fractional decomposition of `Ĝ` over the fibres gives one
of `G`.
-/

@[expose] public section

namespace Montgomery

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

/-- The `r`-fold blow-up of `G`. -/
def blowUp (G : SimpleGraph V) (r : ℕ) : SimpleGraph (V × Fin r) where
  Adj a b := a.2 ≠ b.2 ∧ G.Adj a.1 b.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (blowUp G r).Adj :=
  fun a b => inferInstanceAs (Decidable (a.2 ≠ b.2 ∧ G.Adj a.1 b.1))

variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem blowUp_adj {a b : V × Fin r} : (blowUp G r).Adj a b ↔ a.2 ≠ b.2 ∧ G.Adj a.1 b.1 :=
  Iff.rfl

theorem blowUp_isPartite : IsPartite (blowUp G r) Prod.snd := fun _ _ h => h.1

theorem card_P_blowUp (i : Fin r) : #(P (Prod.snd : V × Fin r → Fin r) i) = Fintype.card V := by
  have : P (Prod.snd : V × Fin r → Fin r) i = (univ : Finset V) ×ˢ {i} := by
    ext ⟨x, j⟩
    simp [P, eq_comm]
  rw [this, card_product, card_singleton, mul_one, card_univ]

theorem nbrIn_blowUp {x : V} {i j : Fin r} (hj : j ≠ i) :
    nbrIn (blowUp G r) Prod.snd (x, i) j = G.neighborFinset x ×ˢ {j} := by
  ext ⟨y, l⟩
  simp only [nbrIn, mem_filter, mem_univ, true_and, blowUp_adj, mem_product,
    SimpleGraph.mem_neighborFinset, mem_singleton]
  constructor
  · rintro ⟨⟨_, h⟩, rfl⟩
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨⟨Ne.symm hj, h⟩, rfl⟩

theorem card_nbrIn_blowUp {x : V} {i j : Fin r} (hj : j ≠ i) :
    #(nbrIn (blowUp G r) Prod.snd (x, i) j) = G.degree x := by
  rw [nbrIn_blowUp hj, card_product, card_singleton, mul_one,
    SimpleGraph.card_neighborFinset_eq_degree]

theorem blowUp_divisible : Divisible (blowUp G r) Prod.snd := by
  rintro ⟨x, i⟩ j l hj hl
  rw [card_nbrIn_blowUp hj, card_nbrIn_blowUp hl]

/-- The projection of an `r`-clique of the blow-up is an `r`-clique of `G`. -/
theorem image_fst_mem_cliqueFinset {T : Finset (V × Fin r)}
    (hT : T ∈ (blowUp G r).cliqueFinset r) : T.image Prod.fst ∈ G.cliqueFinset r := by
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hT ⊢
  obtain ⟨hTc, hTr⟩ := hT
  have hinj : Set.InjOn Prod.fst (T : Set (V × Fin r)) := by
    intro a ha b hb hab
    by_contra hne
    have := (hTc ha hb hne).2
    rw [hab] at this
    exact G.irrefl this
  refine ⟨?_, by rw [card_image_of_injOn hinj, hTr]⟩
  intro x hx y hy hxy
  simp only [coe_image, Set.mem_image, mem_coe] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact (hTc ha hb fun h => hxy (h ▸ rfl)).2

/-- In a clique of the blow-up, `x` lies in at most one fibre. -/
theorem card_fibre {T : Finset (V × Fin r)} (hT : (blowUp G r).IsClique (T : Set (V × Fin r)))
    (x : V) : #{i | (x, i) ∈ T} = if x ∈ T.image Prod.fst then 1 else 0 := by
  split_ifs with hx
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    rw [card_eq_one]
    refine ⟨a.2, ?_⟩
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hi
      by_contra hne
      have := (hT hi ha fun h => hne (congrArg Prod.snd h)).2
      exact G.irrefl this
    · rintro rfl
      exact ha
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro i _ hi
    exact hx (mem_image.2 ⟨_, hi, rfl⟩)

/-- Averaging a fractional decomposition of the blow-up over the fibres. -/
theorem exists_fracDecomp_of_blowUp (hr : 2 ≤ r) {ŵ : Finset (V × Fin r) → ℝ}
    (hŵ0 : ∀ t, 0 ≤ ŵ t) (hŵ : ∀ a b, (blowUp G r).Adj a b → load r (blowUp G r) ŵ a b = 1) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ p q, G.Adj p q → load r G w p q = 1 := by
  have hrr : (0 : ℝ) < r * (r - 1) := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  refine ⟨fun K => (∑ T ∈ (blowUp G r).cliqueFinset r with T.image Prod.fst = K, ŵ T) /
      (r * (r - 1)), fun K => div_nonneg (sum_nonneg fun T _ => hŵ0 T) hrr.le,
    fun x y hxy => ?_⟩
  have hne : x ≠ y := G.ne_of_adj hxy
  -- the cliques of the blow-up over `x` and `y`
  set S := ((blowUp G r).cliqueFinset r).filter
    fun T => x ∈ T.image Prod.fst ∧ y ∈ T.image Prod.fst with hS
  have hfib : ∑ K ∈ G.cliqueFinset r with x ∈ K ∧ y ∈ K,
      ∑ T ∈ (blowUp G r).cliqueFinset r with T.image Prod.fst = K, ŵ T = ∑ T ∈ S, ŵ T := by
    rw [← sum_fiberwise_of_maps_to (s := S) (g := fun T => T.image Prod.fst)
      (t := (G.cliqueFinset r).filter fun K => x ∈ K ∧ y ∈ K) ?_ ŵ]
    · refine sum_congr rfl fun K hK => ?_
      rw [hS, filter_filter]
      congr 1
      ext T
      rw [mem_filter, mem_filter]
      constructor
      · rintro ⟨hT, hTK⟩
        refine ⟨hT, ?_, hTK⟩
        rw [hTK]
        exact (mem_filter.1 hK).2
      · rintro ⟨hT, _, hTK⟩
        exact ⟨hT, hTK⟩
    · intro T hT
      rw [hS, mem_filter] at hT
      exact mem_filter.2 ⟨image_fst_mem_cliqueFinset hT.1, hT.2⟩
  -- each such clique meets the fibres of `x` and `y` once
  have hpairs : ∑ T ∈ S, ŵ T = ∑ i : Fin r, ∑ j : Fin r, load r (blowUp G r) ŵ (x, i) (y, j) := by
    have hR : ∑ i : Fin r, ∑ j : Fin r, load r (blowUp G r) ŵ (x, i) (y, j) =
        ∑ T ∈ (blowUp G r).cliqueFinset r, ∑ i : Fin r, ∑ j : Fin r,
          (if (x, i) ∈ T ∧ (y, j) ∈ T then ŵ T else 0) := by
      unfold load
      simp_rw [sum_filter]
      calc ∑ i : Fin r, ∑ j : Fin r, ∑ T ∈ (blowUp G r).cliqueFinset r,
            (if (x, i) ∈ T ∧ (y, j) ∈ T then ŵ T else 0)
          = ∑ i : Fin r, ∑ T ∈ (blowUp G r).cliqueFinset r, ∑ j : Fin r,
            (if (x, i) ∈ T ∧ (y, j) ∈ T then ŵ T else 0) := sum_congr rfl fun i _ => sum_comm
        _ = _ := sum_comm
    rw [hR, hS, sum_filter]
    refine sum_congr rfl fun T hT => ?_
    have hTc := (SimpleGraph.mem_cliqueFinset_iff.1 hT).1
    have h1 : ∑ i : Fin r, ∑ j : Fin r, (if (x, i) ∈ T ∧ (y, j) ∈ T then ŵ T else 0) =
        ((#{i | (x, i) ∈ T} : ℕ) * (#{j | (y, j) ∈ T} : ℕ) : ℝ) * ŵ T := by
      simp_rw [card_filter]
      push_cast
      rw [sum_mul, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : (x, i) ∈ T
      · simp only [hi, true_and, ite_true, one_mul, sum_mul]
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : (y, j) ∈ T <;> simp [hj]
      · simp [hi]
    rw [h1, card_fibre hTc x, card_fibre hTc y]
    by_cases hx : x ∈ T.image Prod.fst <;> by_cases hy : y ∈ T.image Prod.fst <;> simp [hx, hy]
  have hloads : ∀ i j : Fin r, load r (blowUp G r) ŵ (x, i) (y, j) = if i ≠ j then 1 else 0 := by
    intro i j
    split_ifs with hij
    · exact hŵ _ _ ⟨hij, hxy⟩
    · exact load_eq_zero_of_not_adj ŵ (fun h => hne (congrArg Prod.fst h))
        fun h => h.1 (not_not.1 hij)
  have hcount : ∑ i : Fin r, ∑ j : Fin r, (if i ≠ j then (1 : ℝ) else 0) = r * (r - 1) := by
    have : ∀ i : Fin r, ∑ j : Fin r, (if i ≠ j then (1 : ℝ) else 0) = r - 1 := by
      intro i
      rw [sum_boole]
      have hf : (univ.filter fun j : Fin r => i ≠ j) = univ.erase i := by
        ext j
        simp [eq_comm]
      have h1 : 1 ≤ r := by omega
      rw [hf, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.cast_sub h1,
        Nat.cast_one]
    rw [sum_congr rfl fun i _ => this i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold load
  rw [← sum_div, hfib, hpairs]
  simp_rw [hloads]
  rw [hcount, div_self hrr.ne']

/-- **Non-partite consequence.** -/
theorem exists_fracDecomp_of_minDegree (hr : 3 ≤ r) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, (1 - 1 / (10 ^ 6 * (r : ℝ) ^ 3)) * Fintype.card V ≤ G.degree v) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ p q, G.Adj p q → load r G w p q = 1 := by
  have hD : Dense (blowUp G r) Prod.snd (Fintype.card V) (1 / (10 ^ 6 * (r : ℝ) ^ 3)) := by
    refine ⟨blowUp_isPartite, card_P_blowUp, ?_, by positivity⟩
    rintro ⟨x, i⟩ j hj
    rw [card_nbrIn_blowUp hj]
    exact hdeg x
  obtain ⟨ŵ, hŵ0, hŵ⟩ := exists_fracDecomp hr hD blowUp_divisible
  exact exists_fracDecomp_of_blowUp (by omega) hŵ0 hŵ

end Montgomery
