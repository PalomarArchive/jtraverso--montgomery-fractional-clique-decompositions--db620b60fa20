/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Montgomery.Counting

/-!
# Splitting the corrections at a vertex (Lemma 4.4)

Corrections `z u` on the edges `v u` whose sums over the neighbours of `v` in each other part are
equal split into transversal corrections (one vertex in each other part, a common coefficient of
the same sign as each `z u`) and transfers `u₁ → u₂` inside one part (positive coefficient,
`z u₁ > 0 > z u₂`). Transversals are given as functions `w : Fin r → V` (only `w i`, `i ≠ j`,
matter).

The proof is the induction of the paper on the number of nonzero corrections: a correction of least
absolute value is cancelled either by a transfer from (or to) a vertex of opposite sign in the same
part, or, if there is none, by a transversal through vertices of the same sign. A negative least
correction is handled by negating `z`. All terms at a vertex `u` then have the sign of `z u`, which
gives the absolute identity (5.1).
-/

@[expose] public section

namespace Montgomery

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

/-- `u` is one of the vertices `w i`, `i ≠ j`, of a transversal. -/
def InTransversal (j : Fin r) (w : Fin r → V) (u : V) : Prop := ∃ i, i ≠ j ∧ w i = u

open Classical in
/-- The term of a transversal correction at `u`. -/
noncomputable def termA (j : Fin r) (u : V) (p : (Fin r → V) × ℝ) : ℝ :=
  if InTransversal j p.1 u then p.2 else 0

open Classical in
/-- The term of a transfer at `u`. -/
noncomputable def termB (u : V) (p : V × V × ℝ) : ℝ :=
  p.2.2 * ((if u = p.1 then 1 else 0) - (if u = p.2.1 then 1 else 0))

/-- The value of a decomposition at `u`. -/
noncomputable def splitValue (j : Fin r) (𝒜 : List ((Fin r → V) × ℝ)) (ℬ : List (V × V × ℝ))
    (u : V) : ℝ :=
  (𝒜.map (termA j u)).sum + (ℬ.map (termB u)).sum

/-- The total absolute value of a decomposition at `u`. -/
noncomputable def splitAbs (j : Fin r) (𝒜 : List ((Fin r → V) × ℝ)) (ℬ : List (V × V × ℝ))
    (u : V) : ℝ :=
  (𝒜.map fun p => |termA j u p|).sum + (ℬ.map fun p => |termB u p|).sum

/-- The structural conditions on a decomposition at `v ∈ P j`. -/
def SplitOK (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin r) (v : V) (j : Fin r)
    (𝒜 : List ((Fin r → V) × ℝ)) (ℬ : List (V × V × ℝ)) : Prop :=
  (∀ p ∈ 𝒜, ∀ i, i ≠ j → p.1 i ∈ nbrIn G part v i) ∧
    ∀ p ∈ ℬ, ∃ i, i ≠ j ∧ p.1 ∈ nbrIn G part v i ∧ p.2.1 ∈ nbrIn G part v i

/-- Sign compatibility of a decomposition with `z`. -/
def SignOK (j : Fin r) (z : V → ℝ) (𝒜 : List ((Fin r → V) × ℝ)) (ℬ : List (V × V × ℝ)) :
    Prop :=
  (∀ p ∈ 𝒜, ∀ i, i ≠ j → 0 < p.2 * z (p.1 i)) ∧ ∀ p ∈ ℬ, 0 < p.2.2 ∧ 0 < z p.1 ∧ z p.2.1 < 0

/-! ### Bookkeeping -/

theorem list_sum_map_neg {α : Type*} (L : List α) (f : α → ℝ) :
    (L.map fun x => -f x).sum = -(L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem splitValue_append (j : Fin r) (𝒜₁ 𝒜₂ : List ((Fin r → V) × ℝ))
    (ℬ₁ ℬ₂ : List (V × V × ℝ)) (u : V) :
    splitValue j (𝒜₁ ++ 𝒜₂) (ℬ₁ ++ ℬ₂) u = splitValue j 𝒜₁ ℬ₁ u + splitValue j 𝒜₂ ℬ₂ u := by
  simp only [splitValue, List.map_append, List.sum_append]
  ring

/-- Negated coefficients, reversed transfers. -/
def negA (𝒜 : List ((Fin r → V) × ℝ)) : List ((Fin r → V) × ℝ) := 𝒜.map fun p => (p.1, -p.2)

def negB (ℬ : List (V × V × ℝ)) : List (V × V × ℝ) := ℬ.map fun p => (p.2.1, p.1, p.2.2)

theorem splitValue_neg (j : Fin r) (𝒜 : List ((Fin r → V) × ℝ)) (ℬ : List (V × V × ℝ))
    (u : V) : splitValue j (negA 𝒜) (negB ℬ) u = -splitValue j 𝒜 ℬ u := by
  have hA : (negA 𝒜).map (termA j u) = 𝒜.map fun p => -termA j u p := by
    simp only [negA, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, termA]
    split_ifs <;> simp
  have hB : (negB ℬ).map (termB u) = ℬ.map fun p => -termB u p := by
    simp only [negB, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, termB]
    ring
  rw [splitValue, splitValue, hA, hB, list_sum_map_neg, list_sum_map_neg]
  ring

theorem SplitOK.append {v : V} {j : Fin r} {𝒜₁ 𝒜₂ : List ((Fin r → V) × ℝ)}
    {ℬ₁ ℬ₂ : List (V × V × ℝ)} (h₁ : SplitOK G part v j 𝒜₁ ℬ₁)
    (h₂ : SplitOK G part v j 𝒜₂ ℬ₂) : SplitOK G part v j (𝒜₁ ++ 𝒜₂) (ℬ₁ ++ ℬ₂) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    exacts [h₁.1 p hp, h₂.1 p hp]
  · rcases List.mem_append.1 hp with hp | hp
    exacts [h₁.2 p hp, h₂.2 p hp]

theorem SignOK.append {j : Fin r} {z : V → ℝ} {𝒜₁ 𝒜₂ : List ((Fin r → V) × ℝ)}
    {ℬ₁ ℬ₂ : List (V × V × ℝ)} (h₁ : SignOK j z 𝒜₁ ℬ₁) (h₂ : SignOK j z 𝒜₂ ℬ₂) :
    SignOK j z (𝒜₁ ++ 𝒜₂) (ℬ₁ ++ ℬ₂) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    exacts [h₁.1 p hp, h₂.1 p hp]
  · rcases List.mem_append.1 hp with hp | hp
    exacts [h₁.2 p hp, h₂.2 p hp]

theorem SplitOK.neg {v : V} {j : Fin r} {𝒜 : List ((Fin r → V) × ℝ)} {ℬ : List (V × V × ℝ)}
    (h : SplitOK G part v j 𝒜 ℬ) : SplitOK G part v j (negA 𝒜) (negB ℬ) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact h.1 q hq
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨i, hij, h1, h2⟩ := h.2 q hq
    exact ⟨i, hij, h2, h1⟩

theorem SignOK.neg {j : Fin r} {z : V → ℝ} {𝒜 : List ((Fin r → V) × ℝ)}
    {ℬ : List (V × V × ℝ)} (h : SignOK j (fun u => -z u) 𝒜 ℬ) :
    SignOK j z (negA 𝒜) (negB ℬ) := by
  refine ⟨fun p hp i hi => ?_, fun p hp => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have := h.1 q hq i hi
    simp only at this ⊢
    linarith
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨h1, h2, h3⟩ := h.2 q hq
    simp only at h2 h3 ⊢
    exact ⟨h1, by linarith, by linarith⟩

/-- Sign compatibility passes from `z'` to `z` when every nonzero `z' u` has the sign of `z u`. -/
theorem SignOK.mono {j : Fin r} {z z' : V → ℝ} (hR : ∀ u, z' u = 0 ∨ 0 < z' u * z u)
    {𝒜 : List ((Fin r → V) × ℝ)} {ℬ : List (V × V × ℝ)} (h : SignOK j z' 𝒜 ℬ) :
    SignOK j z 𝒜 ℬ := by
  refine ⟨fun p hp i hi => ?_, fun p hp => ?_⟩
  · have h1 := h.1 p hp i hi
    rcases hR (p.1 i) with h0 | h2
    · rw [h0, mul_zero] at h1
      exact absurd h1 (lt_irrefl 0)
    · nlinarith [mul_pos h1 h2, sq_nonneg (z' (p.1 i))]
  · obtain ⟨h1, h2, h3⟩ := h.2 p hp
    refine ⟨h1, ?_, ?_⟩
    · rcases hR p.1 with h0 | h4
      · linarith
      · nlinarith
    · rcases hR p.2.1 with h0 | h4
      · linarith
      · nlinarith

/-- **(5.1).** All terms at `u` have the sign of `z u`. -/
theorem abs_eq_splitAbs {j : Fin r} {z : V → ℝ} {𝒜 : List ((Fin r → V) × ℝ)}
    {ℬ : List (V × V × ℝ)} (hS : SignOK j z 𝒜 ℬ) {u : V} (hu : z u = splitValue j 𝒜 ℬ u) :
    |z u| = splitAbs j 𝒜 ℬ u := by
  rcases le_total 0 (z u) with hz | hz
  · have hA : ∀ p ∈ 𝒜, 0 ≤ termA j u p := by
      intro p hp
      unfold termA
      split_ifs with hT
      · obtain ⟨i, hi, rfl⟩ := hT
        have := hS.1 p hp i hi
        rcases hz.lt_or_eq with hz' | hz'
        · exact (pos_of_mul_pos_left this hz'.le).le
        · rw [← hz', mul_zero] at this
          exact absurd this (lt_irrefl 0)
      · exact le_rfl
    have hB : ∀ p ∈ ℬ, 0 ≤ termB u p := by
      intro p hp
      obtain ⟨h1, h2, h3⟩ := hS.2 p hp
      unfold termB
      have hu2 : u ≠ p.2.1 := fun h => by rw [h] at hz; linarith
      rw [ite_eq_right hu2]
      split_ifs <;> linarith
    rw [abs_of_nonneg hz, hu, splitValue, splitAbs,
      List.map_congr_left fun p hp => abs_of_nonneg (hA p hp),
      List.map_congr_left fun p hp => abs_of_nonneg (hB p hp)]
  · have hA : ∀ p ∈ 𝒜, termA j u p ≤ 0 := by
      intro p hp
      unfold termA
      split_ifs with hT
      · obtain ⟨i, hi, rfl⟩ := hT
        have := hS.1 p hp i hi
        rcases hz.lt_or_eq with hz' | hz'
        · nlinarith
        · rw [hz', mul_zero] at this
          exact absurd this (lt_irrefl 0)
      · exact le_rfl
    have hB : ∀ p ∈ ℬ, termB u p ≤ 0 := by
      intro p hp
      obtain ⟨h1, h2, h3⟩ := hS.2 p hp
      unfold termB
      have hu1 : u ≠ p.1 := fun h => by rw [h] at hz; linarith
      rw [ite_eq_right hu1]
      split_ifs <;> linarith
    rw [abs_of_nonpos hz, hu, splitValue, splitAbs,
      List.map_congr_left fun p hp => abs_of_nonpos (hA p hp),
      List.map_congr_left fun p hp => abs_of_nonpos (hB p hp), list_sum_map_neg,
      list_sum_map_neg]
    ring

/-! ### The induction step -/

theorem card_nonzero_lt {v : V} {z z' : V → ℝ} (hR : ∀ u, z' u = 0 ∨ 0 < z' u * z u) {us : V}
    (hus : G.Adj v us) (hz : z us ≠ 0) (hz' : z' us = 0) :
    #{u ∈ G.neighborFinset v | z' u ≠ 0} < #{u ∈ G.neighborFinset v | z u ≠ 0} := by
  have hsub : ({u ∈ G.neighborFinset v | z' u ≠ 0} : Finset V) ⊆
      {u ∈ G.neighborFinset v | z u ≠ 0} := by
    intro u hu
    rw [mem_filter] at hu ⊢
    refine ⟨hu.1, fun h => ?_⟩
    rcases hR u with h0 | h1
    · exact hu.2 h0
    · rw [h, mul_zero] at h1
      exact lt_irrefl 0 h1
  apply card_lt_card
  rw [ssubset_iff_of_subset hsub]
  exact ⟨us, mem_filter.2 ⟨by simpa using hus, hz⟩, fun h => (mem_filter.1 h).2 hz'⟩

/-- One step for a least correction `z us > 0`. -/
theorem step_pos (hG : IsPartite G part) {v : V} {j : Fin r} (hv : part v = j) (z : V → ℝ)
    (s : ℝ) (hs : ∀ i, i ≠ j → ∑ u ∈ nbrIn G part v i, z u = s) {us : V} (husN : G.Adj v us)
    (hpos : 0 < z us) (hmin : ∀ u, G.Adj v u → z u ≠ 0 → |z us| ≤ |z u|) :
    ∃ (z' : V → ℝ) (s' : ℝ) (𝒜₀ : List ((Fin r → V) × ℝ)) (ℬ₀ : List (V × V × ℝ)),
      SplitOK G part v j 𝒜₀ ℬ₀ ∧ SignOK j z 𝒜₀ ℬ₀ ∧ (∀ u, z' u = 0 ∨ 0 < z' u * z u) ∧
      z' us = 0 ∧ (∀ i, i ≠ j → ∑ u ∈ nbrIn G part v i, z' u = s') ∧
      ∀ u, z u = splitValue j 𝒜₀ ℬ₀ u + z' u := by
  classical
  set istar := part us with histar
  have histar_ne : istar ≠ j := by
    rw [← hv]
    exact (hG v us husN).symm
  have hus_mem : us ∈ nbrIn G part v istar := mem_nbrIn_iff.2 ⟨husN, rfl⟩
  have habs : ∀ u, G.Adj v u → 0 < z u → z us ≤ z u := by
    intro u hu hzu
    have := hmin u hu hzu.ne'
    rwa [abs_of_pos hpos, abs_of_pos hzu] at this
  have habs' : ∀ u, G.Adj v u → z u < 0 → z u ≤ -z us := by
    intro u hu hzu
    have := hmin u hu hzu.ne
    rw [abs_of_pos hpos, abs_of_neg hzu] at this
    linarith
  by_cases hopp : ∃ u', u' ∈ nbrIn G part v istar ∧ z u' < 0
  · -- a transfer `us → u'`
    obtain ⟨u', hu'mem, hu'neg⟩ := hopp
    have hu'adj := (mem_nbrIn_iff.1 hu'mem).1
    have hne : us ≠ u' := fun h => by rw [h] at hpos; linarith
    set b := z us with hb
    refine ⟨fun u => z u - b * ((if u = us then 1 else 0) - (if u = u' then 1 else 0)), s, [],
      [(us, u', b)], ⟨by simp, ?_⟩, ⟨by simp, ?_⟩, fun u => ?_, ?_, fun i hi => ?_,
      fun u => ?_⟩
    · intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact ⟨istar, histar_ne, hus_mem, hu'mem⟩
    · intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact ⟨hpos, hpos, hu'neg⟩
    · by_cases h1 : u = us
      · left
        subst h1
        simp [hne, hb]
      · by_cases h2 : u = u'
        · subst h2
          simp only [h1, ite_false, ite_true]
          have := habs' u hu'adj hu'neg
          rcases (show z u + b ≤ 0 by linarith).lt_or_eq with h3 | h3
          · right
            nlinarith
          · left
            linarith
        · simp only [h1, h2, ite_false, sub_zero, mul_zero, sub_zero]
          rcases eq_or_ne (z u) 0 with h0 | h0
          · exact Or.inl h0
          · exact Or.inr (mul_self_pos.2 h0)
    · simp [hne, hb]
    · have hsum := hs i hi
      simp only [sum_sub_distrib, ← mul_sum, sum_ite_eq', hsum]
      have e : (us ∈ nbrIn G part v i) ↔ (u' ∈ nbrIn G part v i) := by
        rw [mem_nbrIn_iff, mem_nbrIn_iff]
        have := (mem_nbrIn_iff.1 hu'mem).2
        constructor
        · rintro ⟨_, h⟩
          exact ⟨hu'adj, by rw [this, ← h]⟩
        · rintro ⟨_, h⟩
          exact ⟨husN, by rw [← h, this]⟩
      by_cases h : us ∈ nbrIn G part v i
      · simp [h, e.1 h]
      · simp [h, mt e.2 h]
    · simp only [splitValue, termA, termB, List.map_nil, List.sum_nil, List.map_cons,
        List.sum_cons, add_zero, zero_add]
      ring
  · -- a transversal through vertices with positive corrections
    push Not at hopp
    have hs_pos : 0 < s := by
      rw [← hs istar histar_ne]
      exact lt_of_lt_of_le hpos (single_le_sum (fun u hu => hopp u hu) hus_mem)
    have hex : ∀ l : Fin r, ∃ u : V, l ≠ j → u ∈ nbrIn G part v l ∧ 0 < z u := by
      intro l
      by_cases hl : l = j
      · exact ⟨v, fun h => absurd hl h⟩
      · by_contra hc
        push Not at hc
        have : ∑ u ∈ nbrIn G part v l, z u ≤ 0 :=
          sum_nonpos fun u hu => (hc u).2 hu
        rw [hs l hl] at this
        linarith
    choose w₀ hw₀ using hex
    let w : Fin r → V := fun l => if l = istar then us else w₀ l
    have hw : ∀ l, l ≠ j → w l ∈ nbrIn G part v l ∧ 0 < z (w l) := by
      intro l hl
      by_cases h : l = istar
      · simp only [w, h, ite_true]
        exact ⟨hus_mem, hpos⟩
      · simp only [w, h, ite_false]
        exact hw₀ l hl
    have hwus : InTransversal j w us := ⟨istar, histar_ne, by simp [w]⟩
    set a := z us with ha
    refine ⟨fun u => z u - a * (if InTransversal j w u then 1 else 0), s - a, [(w, a)], [],
      ⟨?_, by simp⟩, ⟨?_, by simp⟩, fun u => ?_, ?_, fun i hi => ?_, fun u => ?_⟩
    · intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact fun i hi => (hw i hi).1
    · intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact fun i hi => mul_pos hpos (hw i hi).2
    · by_cases hT : InTransversal j w u
      · obtain ⟨l, hl, rfl⟩ := hT
        have h1 := hw l hl
        have h2 := habs (w l) (mem_nbrIn_iff.1 h1.1).1 h1.2
        simp only [show InTransversal j w (w l) from ⟨l, hl, rfl⟩, ite_true, mul_one]
        rcases (show 0 ≤ z (w l) - a by linarith).lt_or_eq with h3 | h3
        · right
          exact mul_pos h3 h1.2
        · left
          linarith
      · simp only [hT, ite_false, mul_zero, sub_zero]
        rcases eq_or_ne (z u) 0 with h0 | h0
        · exact Or.inl h0
        · exact Or.inr (mul_self_pos.2 h0)
    · simp [hwus, ha]
    · have hsum := hs i hi
      have hone : ({u ∈ nbrIn G part v i | InTransversal j w u} : Finset V) = {w i} := by
        ext u
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hu, l, hl, rfl⟩
          have h1 := (mem_nbrIn_iff.1 (hw l hl).1).2
          have h2 := (mem_nbrIn_iff.1 hu).2
          rw [show l = i from h1.symm.trans h2]
        · rintro rfl
          exact ⟨(hw i hi).1, i, hi, rfl⟩
      rw [sum_sub_distrib, hsum, ← mul_sum, sum_boole, hone, card_singleton]
      push_cast
      ring
    · simp only [splitValue, termA, termB, List.map_nil, List.sum_nil, List.map_cons,
        List.sum_cons, add_zero]
      split_ifs <;> ring

/-! ### Lemma 4.4 -/

theorem exists_split_aux (hG : IsPartite G part) {v : V} {j : Fin r} (hv : part v = j) :
    ∀ m : ℕ, ∀ (z : V → ℝ) (s : ℝ), #{u ∈ G.neighborFinset v | z u ≠ 0} ≤ m →
      (∀ i, i ≠ j → ∑ u ∈ nbrIn G part v i, z u = s) →
      ∃ (𝒜 : List ((Fin r → V) × ℝ)) (ℬ : List (V × V × ℝ)),
        SplitOK G part v j 𝒜 ℬ ∧ SignOK j z 𝒜 ℬ ∧
          ∀ u, G.Adj v u → z u = splitValue j 𝒜 ℬ u := by
  intro m
  induction m with
  | zero =>
    intro z s hm _
    refine ⟨[], [], ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, fun u hu => ?_⟩
    have : z u = 0 := by
      by_contra h
      have hmem : u ∈ ({u ∈ G.neighborFinset v | z u ≠ 0} : Finset V) :=
        mem_filter.2 ⟨by simpa using hu, h⟩
      have := card_pos.2 ⟨u, hmem⟩
      omega
    simp [splitValue, this]
  | succ m ih =>
    intro z s hm hs
    by_cases hall : ∀ u, G.Adj v u → z u = 0
    · refine ⟨[], [], ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, fun u hu => ?_⟩
      simp [splitValue, hall u hu]
    push Not at hall
    obtain ⟨u₀, hu₀, hz₀⟩ := hall
    have hne : ({u ∈ G.neighborFinset v | z u ≠ 0} : Finset V).Nonempty :=
      ⟨u₀, mem_filter.2 ⟨by simpa using hu₀, hz₀⟩⟩
    obtain ⟨us, hus, hmin⟩ := exists_min_image _ (fun u => |z u|) hne
    obtain ⟨husN, husz⟩ := mem_filter.1 hus
    have husN' : G.Adj v us := by simpa using husN
    have hmin' : ∀ u, G.Adj v u → z u ≠ 0 → |z us| ≤ |z u| :=
      fun u hu hzu => hmin u (mem_filter.2 ⟨by simpa using hu, hzu⟩)
    rcases lt_or_gt_of_ne husz with hneg | hpos
    · -- a negative least correction: negate
      obtain ⟨z'', s'', 𝒜₀, ℬ₀, hOK₀, hS₀, hR, hz0, hsum'', hdec⟩ :=
        step_pos hG hv (fun u => -z u) (-s)
          (fun i hi => by rw [sum_neg_distrib, hs i hi]) husN' (by linarith)
          (fun u hu hzu => by
            simp only [abs_neg]
            exact hmin' u hu (neg_ne_zero.1 hzu))
      have hcount : #{u ∈ G.neighborFinset v | -z'' u ≠ 0} ≤ m := by
        have h1 := card_nonzero_lt hR husN' (neg_ne_zero.2 husz) hz0
        simp only [neg_ne_zero] at h1 ⊢
        omega
      obtain ⟨𝒜', ℬ', hOK', hS', hval'⟩ :=
        ih (fun u => -z'' u) (-s'') hcount (fun i hi => by rw [sum_neg_distrib, hsum'' i hi])
      have hR' : ∀ u, -z'' u = 0 ∨ 0 < -z'' u * z u := by
        intro u
        rcases hR u with h | h
        · left
          rw [h, neg_zero]
        · right
          linarith [show -z'' u * z u = z'' u * -z u by ring]
      refine ⟨negA 𝒜₀ ++ 𝒜', negB ℬ₀ ++ ℬ', hOK₀.neg.append hOK', hS₀.neg.append (hS'.mono hR'),
        fun u hu => ?_⟩
      rw [splitValue_append, splitValue_neg, ← hval' u hu]
      have := hdec u
      linarith
    · obtain ⟨z', s', 𝒜₀, ℬ₀, hOK₀, hS₀, hR, hz0, hsum', hdec⟩ :=
        step_pos hG hv z s hs husN' hpos hmin'
      have hcount : #{u ∈ G.neighborFinset v | z' u ≠ 0} ≤ m := by
        have := card_nonzero_lt hR husN' husz hz0
        omega
      obtain ⟨𝒜', ℬ', hOK', hS', hval'⟩ := ih z' s' hcount hsum'
      refine ⟨𝒜₀ ++ 𝒜', ℬ₀ ++ ℬ', hOK₀.append hOK', hS₀.append (hS'.mono hR), fun u hu => ?_⟩
      rw [splitValue_append, ← hval' u hu]
      exact hdec u

/-- **Lemma 4.4**, with the absolute identity (5.1). -/
theorem exists_split (hG : IsPartite G part) {v : V} {j : Fin r} (hv : part v = j) (s : ℝ)
    (z : V → ℝ) (hz : ∀ i, i ≠ j → ∑ u ∈ nbrIn G part v i, z u = s) :
    ∃ (𝒜 : List ((Fin r → V) × ℝ)) (ℬ : List (V × V × ℝ)),
      SplitOK G part v j 𝒜 ℬ ∧ SignOK j z 𝒜 ℬ ∧
      ∀ u, G.Adj v u → z u = splitValue j 𝒜 ℬ u ∧ |z u| = splitAbs j 𝒜 ℬ u := by
  obtain ⟨𝒜, ℬ, hOK, hS, hval⟩ := exists_split_aux hG hv _ z s le_rfl hz
  exact ⟨𝒜, ℬ, hOK, hS, fun u hu => ⟨hval u hu, abs_eq_splitAbs hS (hval u hu)⟩⟩

end Montgomery
