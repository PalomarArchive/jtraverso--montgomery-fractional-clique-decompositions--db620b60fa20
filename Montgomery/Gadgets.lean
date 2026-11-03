/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Montgomery.Counting

/-!
# Gadgets (Section 4)

Two zero-sum clique weightings that move weight between edges:

* `gadget_one` (Lemma 4.2): for `v ≠ v'` in part `j` and common neighbours `u i` in the other
  parts, `+1` on every edge `v u_i` and `−1` on every edge `v' u_i`;
* `gadget_two` (Lemma 4.3): for `v ≠ v'` in part `i` and `u₁ ≠ u₂` in part `j`, all four adjacent,
  `+1` on `v u₁`, `v' u₂` and `−1` on `v u₂`, `v' u₁`.

Each is the average over a large family `ℋ` of cliques `A` of an explicit combination `ψ_A` of
indicator functions of cliques built from `A`. The load of an indicator on a pair `{p, q}` is a
product of membership indicators, so the loads of `ψ_A` are identities between polynomials in
these indicators.

In Lemma 4.2 the family `ℋ` is required to avoid the vertices `u i`; the paper's count tacitly
assumes it (otherwise a clique of the construction can contain two of the `u i`), and the extra
condition costs one vertex per part in the count of `ℋ`.
-/

@[expose] public section

namespace Montgomery

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

/-! ### Indicators -/

/-- `1` if `P` holds, `0` otherwise. -/
def ind (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

theorem ind_pos {P : Prop} [Decidable P] (h : P) : ind P = 1 := ite_eq_left h

theorem ind_neg {P : Prop} [Decidable P] (h : ¬ P) : ind P = 0 := ite_eq_right h

theorem ind_nonneg (P : Prop) [Decidable P] : 0 ≤ ind P := by
  unfold ind
  split_ifs <;> norm_num

theorem ind_le_one (P : Prop) [Decidable P] : ind P ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

theorem ind_and (P Q : Prop) [Decidable P] [Decidable Q] : ind (P ∧ Q) = ind P * ind Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [ind, hP, hQ]

theorem abs_ind_sub_ind_le (P Q : Prop) [Decidable P] [Decidable Q] :
    |ind P - ind Q| ≤ ind (P ∨ Q) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [ind, hP, hQ]

theorem ind_mem_insert {x : V} {s : Finset V} (hx : x ∉ s) (p : V) :
    ind (p ∈ insert x s) = ind (p = x) + ind (p ∈ s) := by
  by_cases h : p = x
  · subst h
    simp [ind, hx]
  · simp [ind, h]

theorem load_single_of_mem {T : Finset V} (hT : T ∈ G.cliqueFinset r) (p q : V) :
    load r G (Pi.single T 1) p q = ind (p ∈ T) * ind (q ∈ T) := by
  rw [load_single]
  change ind (T ∈ G.cliqueFinset r ∧ p ∈ T ∧ q ∈ T) = _
  rw [ind_and, ind_and, ind_pos hT, one_mul]

theorem total_single_of_mem {T : Finset V} (hT : T ∈ G.cliqueFinset r) :
    total r G (Pi.single T 1) = 1 := by
  rw [total_single, ite_eq_left hT]

theorem single_apply_eq_ind (T K : Finset V) :
    (Pi.single T (1 : ℝ) : Finset V → ℝ) K = ind (K = T) := by
  rw [Pi.single_apply]
  rfl

theorem sum_ind_eq_le_one (ℋ : Finset (Finset V)) (S : Finset V) :
    ∑ A ∈ ℋ, ind (A = S) ≤ 1 := by
  unfold ind
  rw [sum_boole]
  have : #{A ∈ ℋ | A = S} ≤ 1 := by
    refine (card_le_card fun A hA => mem_singleton.2 (mem_filter.1 hA).2).trans ?_
    simp
  exact_mod_cast this

/-- An average of `#ℋ` weightings, each of absolute value at most `b A` at `K`. -/
theorem abs_avg_le {ℋ : Finset (Finset V)} (ψA : Finset V → Finset V → ℝ) (K : Finset V)
    (b : Finset V → ℝ) (hb : ∀ A ∈ ℋ, |ψA A K| ≤ b A) :
    |((#ℋ : ℝ)⁻¹ • ∑ A ∈ ℋ, ψA A) K| ≤ (#ℋ : ℝ)⁻¹ * ∑ A ∈ ℋ, b A := by
  rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, abs_mul, abs_inv, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hb))
    (by positivity)

theorem inv_card_le {ℋ : Finset (Finset V)} {a : ℝ} (ha : 0 < a) (h : a ≤ #ℋ) :
    (#ℋ : ℝ)⁻¹ ≤ 1 / a := by
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le ha h

/-! ### Lemma 4.3 -/

/-- The target of the second gadget on the pair `{p, q}`. -/
def target₂ (v v' u₁ u₂ p q : V) : ℝ :=
  ind (p = v) * ind (q = u₁) + ind (p = u₁) * ind (q = v) + ind (p = v') * ind (q = u₂) +
    ind (p = u₂) * ind (q = v') - ind (p = v) * ind (q = u₂) - ind (p = u₂) * ind (q = v) -
    ind (p = v') * ind (q = u₁) - ind (p = u₁) * ind (q = v')

/-- **Lemma 4.3 (second gadget).** -/
theorem gadget_two {n : ℕ} (hD : Dense G part n (1 / (16 * (r : ℝ)))) {i j : Fin r}
    {v v' u₁ u₂ : V} (hij : i ≠ j) (hv : part v = i) (hv' : part v' = i) (hu₁ : part u₁ = j)
    (hu₂ : part u₂ = j) (hvv' : v ≠ v') (huu : u₁ ≠ u₂) (h₁ : G.Adj v u₁) (h₂ : G.Adj v u₂)
    (h₃ : G.Adj v' u₁) (h₄ : G.Adj v' u₂) :
    ∃ ψ : Finset V → ℝ, total r G ψ = 0 ∧
      (∀ p q, load r G ψ p q = target₂ v v' u₁ u₂ p q) ∧
      ∀ K ∈ G.cliqueFinset r,
        |ψ K| ≤ if #(K ∩ {v, v', u₁, u₂}) = 2 then (2 : ℝ) * n ^ 2 / k G part univ else 0 := by
  have hG := hD.partite
  have hn : 0 < n := hD.pos v
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hrpos : 0 < r := Fin.pos i
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hδ0 : (0 : ℝ) ≤ 1 / (16 * (r : ℝ)) := by positivity
  have hδr : 1 / (16 * (r : ℝ)) * r = 1 / 16 := by field_simp
  have hδr' : 1 / (16 * (r : ℝ)) * r ≤ 1 / 2 := by rw [hδr]; norm_num
  have hk : (0 : ℝ) < k G part univ := by exact_mod_cast k_pos hD hδr' hn univ
  -- the parts and the special vertices
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin r), J = (univ.erase i).erase j := ⟨_, rfl⟩
  have hmemJ : ∀ l, l ∈ J ↔ l ≠ i ∧ l ≠ j := by
    intro l
    rw [hJ, mem_erase, mem_erase]
    simp only [mem_univ, and_true]
    tauto
  obtain ⟨X, hX⟩ : ∃ X : Finset V, X = {v, v', u₁, u₂} := ⟨_, rfl⟩
  have hvu₁ : v ≠ u₁ := fun h => hij (by rw [← hv, ← hu₁, h])
  have hvu₂ : v ≠ u₂ := fun h => hij (by rw [← hv, ← hu₂, h])
  have hv'u₁ : v' ≠ u₁ := fun h => hij (by rw [← hv', ← hu₁, h])
  have hv'u₂ : v' ≠ u₂ := fun h => hij (by rw [← hv', ← hu₂, h])
  -- the family `ℋ`
  obtain ⟨ℋ, hℋ⟩ : ∃ ℋ : Finset (Finset V), ℋ = {A ∈ cl G part J |
      ∀ a ∈ A, G.Adj v a ∧ G.Adj v' a ∧ G.Adj u₁ a ∧ G.Adj u₂ a} := ⟨_, rfl⟩
  have hmemℋ : ∀ A, A ∈ ℋ ↔ A ∈ cl G part J ∧
      ∀ a ∈ A, G.Adj v a ∧ G.Adj v' a ∧ G.Adj u₁ a ∧ G.Adj u₂ a := by
    intro A
    rw [hℋ, mem_filter]
  have hApart : ∀ A ∈ ℋ, ∀ a ∈ A, part a ∈ J := by
    intro A hA a ha
    have := ((mem_cl_iff hG).1 ((hmemℋ A).1 hA).1).2
    rw [← this]
    exact mem_image_of_mem part ha
  have hAX : ∀ A ∈ ℋ, ∀ a ∈ A, a ∉ X := by
    intro A hA a ha haX
    have h := (hmemJ _).1 (hApart A hA a ha)
    rw [hX] at haX
    simp only [mem_insert, mem_singleton] at haX
    rcases haX with rfl | rfl | rfl | rfl
    exacts [h.1 hv, h.1 hv', h.2 hu₁, h.2 hu₂]
  have hxX : ∀ x, (x = v ∨ x = v') → x ∈ X := by
    rintro x (rfl | rfl) <;> simp [hX]
  have hyX : ∀ y, (y = u₁ ∨ y = u₂) → y ∈ X := by
    rintro y (rfl | rfl) <;> simp [hX]
  have hxy : ∀ x y, (x = v ∨ x = v') → (y = u₁ ∨ y = u₂) → x ≠ y := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> assumption
  -- the four cliques
  have hTmem : ∀ A ∈ ℋ, ∀ x y, (x = v ∨ x = v') → (y = u₁ ∨ y = u₂) →
      insert x (insert y A) ∈ G.cliqueFinset r := by
    intro A hA x y hx hy
    have hA' := (hmemℋ A).1 hA
    have hAc := (mem_cl_iff hG).1 hA'.1
    have hxyadj : G.Adj x y := by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> assumption
    have hxa : ∀ a ∈ A, G.Adj x a := fun a ha => by
      rcases hx with rfl | rfl
      exacts [(hA'.2 a ha).1, (hA'.2 a ha).2.1]
    have hya : ∀ a ∈ A, G.Adj y a := fun a ha => by
      rcases hy with rfl | rfl
      exacts [(hA'.2 a ha).2.2.1, (hA'.2 a ha).2.2.2]
    have hpx : part x = i := by rcases hx with rfl | rfl <;> assumption
    have hpy : part y = j := by rcases hy with rfl | rfl <;> assumption
    rw [← cl_univ hG, mem_cl_iff hG]
    constructor
    · have c1 : G.IsClique (insert y (A : Set V)) := hAc.1.insert fun b hb _ => hya b hb
      have c2 : G.IsClique (insert x (insert y (A : Set V))) := c1.insert fun b hb _ => by
        rcases hb with rfl | hb
        exacts [hxyadj, hxa b hb]
      rw [coe_insert, coe_insert]
      exact c2
    · rw [image_insert, image_insert, hAc.2, hpx, hpy]
      refine eq_univ_of_forall fun l => ?_
      by_cases h1 : l = i
      · simp [h1]
      by_cases h2 : l = j
      · simp [h2]
      simp [(hmemJ l).2 ⟨h1, h2⟩]
  have hind : ∀ A ∈ ℋ, ∀ x y, (x = v ∨ x = v') → (y = u₁ ∨ y = u₂) → ∀ p,
      ind (p ∈ insert x (insert y A)) = ind (p = x) + ind (p = y) + ind (p ∈ A) := by
    intro A hA x y hx hy p
    have hxA : x ∉ A := fun h => hAX A hA x h (hxX x hx)
    have hyA : y ∉ A := fun h => hAX A hA y h (hyX y hy)
    rw [ind_mem_insert (by simp [hxy x y hx hy, hxA]), ind_mem_insert hyA]
    ring
  -- the weighting
  let ψA : Finset V → Finset V → ℝ := fun A =>
    Pi.single (insert v (insert u₁ A)) 1 + Pi.single (insert v' (insert u₂ A)) 1 -
      Pi.single (insert v (insert u₂ A)) 1 - Pi.single (insert v' (insert u₁ A)) 1
  have hload : ∀ A ∈ ℋ, ∀ p q, load r G (ψA A) p q = target₂ v v' u₁ u₂ p q := by
    intro A hA p q
    simp only [ψA, load_sub, load_add]
    rw [load_single_of_mem (hTmem A hA v u₁ (Or.inl rfl) (Or.inl rfl)),
      load_single_of_mem (hTmem A hA v' u₂ (Or.inr rfl) (Or.inr rfl)),
      load_single_of_mem (hTmem A hA v u₂ (Or.inl rfl) (Or.inr rfl)),
      load_single_of_mem (hTmem A hA v' u₁ (Or.inr rfl) (Or.inl rfl)),
      hind A hA v u₁ (Or.inl rfl) (Or.inl rfl) p, hind A hA v u₁ (Or.inl rfl) (Or.inl rfl) q,
      hind A hA v' u₂ (Or.inr rfl) (Or.inr rfl) p, hind A hA v' u₂ (Or.inr rfl) (Or.inr rfl) q,
      hind A hA v u₂ (Or.inl rfl) (Or.inr rfl) p, hind A hA v u₂ (Or.inl rfl) (Or.inr rfl) q,
      hind A hA v' u₁ (Or.inr rfl) (Or.inl rfl) p, hind A hA v' u₁ (Or.inr rfl) (Or.inl rfl) q]
    unfold target₂
    ring
  have htotal : ∀ A ∈ ℋ, total r G (ψA A) = 0 := by
    intro A hA
    simp only [ψA, total_sub, total_add]
    rw [total_single_of_mem (hTmem A hA v u₁ (Or.inl rfl) (Or.inl rfl)),
      total_single_of_mem (hTmem A hA v' u₂ (Or.inr rfl) (Or.inr rfl)),
      total_single_of_mem (hTmem A hA v u₂ (Or.inl rfl) (Or.inr rfl)),
      total_single_of_mem (hTmem A hA v' u₁ (Or.inr rfl) (Or.inl rfl))]
    norm_num
  -- each `ψ_A` is supported on cliques `K` with `A = K \ X` and `#(K ∩ X) = 2`
  have hbound : ∀ A ∈ ℋ, ∀ K : Finset V, |ψA A K| ≤ ind (A = K \ X ∧ #(K ∩ X) = 2) := by
    intro A hA K
    have hdisj : Disjoint A X := disjoint_left.2 fun a ha => hAX A hA a ha
    have key : ∀ x y, (x = v ∨ x = v') → (y = u₁ ∨ y = u₂) → K = insert x (insert y A) →
        ind (A = K \ X ∧ #(K ∩ X) = 2) = 1 := by
      intro x y hx hy hK
      subst hK
      apply ind_pos
      constructor
      · rw [insert_sdiff_of_mem _ (hxX x hx), insert_sdiff_of_mem _ (hyX y hy),
          sdiff_eq_self_of_disjoint hdisj]
      · rw [insert_inter_of_mem (hxX x hx), insert_inter_of_mem (hyX y hy),
          disjoint_iff_inter_eq_empty.1 hdisj, insert_empty, card_pair (hxy x y hx hy)]
    have hTinj : ∀ x y x' y', (x = v ∨ x = v') → (y = u₁ ∨ y = u₂) → (x' = v ∨ x' = v') →
        (y' = u₁ ∨ y' = u₂) → insert x (insert y A) = insert x' (insert y' A) →
          x = x' ∧ y = y' := by
      intro x y x' y' hx hy hx' hy' h
      have h1 : x ∈ insert x' (insert y' A) := h ▸ mem_insert_self _ _
      have h2 : y ∈ insert x' (insert y' A) := h ▸ mem_insert_of_mem (mem_insert_self _ _)
      simp only [mem_insert] at h1 h2
      refine ⟨?_, ?_⟩
      · rcases h1 with h1 | h1 | h1
        · exact h1
        · exact absurd (h1 ▸ hxy x y' hx hy') (by simp)
        · exact absurd (hxX x hx) (hAX A hA x h1)
      · rcases h2 with h2 | h2 | h2
        · exact absurd h2.symm (hxy x' y hx' hy)
        · exact h2
        · exact absurd (hyX y hy) (hAX A hA y h2)
    simp only [ψA, Pi.add_apply, Pi.sub_apply, single_apply_eq_ind]
    by_cases e1 : K = insert v (insert u₁ A)
    · have n2 : ¬ K = insert v' (insert u₂ A) := fun h =>
        hvv' (hTinj _ _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (e1.symm.trans h)).1
      have n3 : ¬ K = insert v (insert u₂ A) := fun h =>
        huu (hTinj _ _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (e1.symm.trans h)).2
      have n4 : ¬ K = insert v' (insert u₁ A) := fun h =>
        hvv' (hTinj _ _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (e1.symm.trans h)).1
      rw [ind_pos e1, ind_neg n2, ind_neg n3, ind_neg n4,
        key v u₁ (Or.inl rfl) (Or.inl rfl) e1]
      norm_num
    by_cases e2 : K = insert v' (insert u₂ A)
    · have n3 : ¬ K = insert v (insert u₂ A) := fun h =>
        hvv' (hTinj _ _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
          (e2.symm.trans h)).1.symm
      have n4 : ¬ K = insert v' (insert u₁ A) := fun h =>
        huu (hTinj _ _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
          (e2.symm.trans h)).2.symm
      rw [ind_neg e1, ind_pos e2, ind_neg n3, ind_neg n4,
        key v' u₂ (Or.inr rfl) (Or.inr rfl) e2]
      norm_num
    by_cases e3 : K = insert v (insert u₂ A)
    · have n4 : ¬ K = insert v' (insert u₁ A) := fun h =>
        hvv' (hTinj _ _ _ _ (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (e3.symm.trans h)).1
      rw [ind_neg e1, ind_neg e2, ind_pos e3, ind_neg n4,
        key v u₂ (Or.inl rfl) (Or.inr rfl) e3]
      norm_num
    by_cases e4 : K = insert v' (insert u₁ A)
    · rw [ind_neg e1, ind_neg e2, ind_neg e3, ind_pos e4,
        key v' u₁ (Or.inr rfl) (Or.inl rfl) e4]
      norm_num
    rw [ind_neg e1, ind_neg e2, ind_neg e3, ind_neg e4]
    simpa using ind_nonneg _
  -- `ℋ` is large
  have hcard : (k G part univ : ℝ) / (2 * n ^ 2) ≤ #ℋ := by
    obtain ⟨B, hB⟩ : ∃ B : Finset V, B = (univ.filter fun z => ¬ (G.Adj v z ∧ G.Adj v' z ∧
        G.Adj u₁ z ∧ G.Adj u₂ z)) := ⟨_, rfl⟩
    have hBl : ∀ l ∈ J, (#{z ∈ B | part z = l} : ℝ) ≤ (4 * (1 / (16 * (r : ℝ)))) * n := by
      intro l hl
      have hl' := (hmemJ l).1 hl
      have hsub : {z ∈ B | part z = l} ⊆ (P part l \ nbrIn G part v l) ∪
          (P part l \ nbrIn G part v' l) ∪ (P part l \ nbrIn G part u₁ l) ∪
          (P part l \ nbrIn G part u₂ l) := by
        intro z hz
        rw [hB] at hz
        simp only [mem_filter, mem_univ, true_and] at hz
        obtain ⟨hbad, hzl⟩ := hz
        simp only [mem_union, mem_sdiff, P, nbrIn, mem_filter, mem_univ, true_and, hzl,
          and_true]
        tauto
      have e1 : #((P part l \ nbrIn G part v l) ∪ (P part l \ nbrIn G part v' l) ∪
          (P part l \ nbrIn G part u₁ l) ∪ (P part l \ nbrIn G part u₂ l)) ≤
          #(P part l \ nbrIn G part v l) + #(P part l \ nbrIn G part v' l) +
            #(P part l \ nbrIn G part u₁ l) + #(P part l \ nbrIn G part u₂ l) := by
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        exact card_union_le _ _
      have b1 := card_sdiff_nbrIn_le hD v l (by rw [hv]; exact hl'.1)
      have b2 := card_sdiff_nbrIn_le hD v' l (by rw [hv']; exact hl'.1)
      have b3 := card_sdiff_nbrIn_le hD u₁ l (by rw [hu₁]; exact hl'.2)
      have b4 := card_sdiff_nbrIn_le hD u₂ l (by rw [hu₂]; exact hl'.2)
      have e2 : (#{z ∈ B | part z = l} : ℝ) ≤ #(P part l \ nbrIn G part v l) +
          #(P part l \ nbrIn G part v' l) + #(P part l \ nbrIn G part u₁ l) +
          #(P part l \ nbrIn G part u₂ l) := by
        exact_mod_cast (card_le_card hsub).trans e1
      linarith
    have hbad := card_cl_meet_le hD hδr' J B (by positivity) hBl
    have hsplit := card_filter_add_card_filter_not (s := cl G part J)
      (fun A => ∀ a ∈ A, G.Adj v a ∧ G.Adj v' a ∧ G.Adj u₁ a ∧ G.Adj u₂ a)
    have heq : ({A ∈ cl G part J | ¬ ∀ a ∈ A, G.Adj v a ∧ G.Adj v' a ∧ G.Adj u₁ a ∧
        G.Adj u₂ a} : Finset (Finset V)) = {T ∈ cl G part J | ∃ z ∈ T, z ∈ B} := by
      ext T
      simp only [mem_filter, hB, mem_univ, true_and]
      push Not
      rfl
    rw [heq, ← hℋ] at hsplit
    have hJcard : (#J : ℝ) ≤ r := by
      have : #J ≤ r := (card_le_univ J).trans (by simp)
      exact_mod_cast this
    have hkJ0 : (0 : ℝ) ≤ k G part J := Nat.cast_nonneg _
    have hbad' : (#{T ∈ cl G part J | ∃ z ∈ T, z ∈ B} : ℝ) ≤ 9 / 32 * k G part J := by
      refine hbad.trans ?_
      have : (#J : ℝ) * (4 * (1 / (16 * (r : ℝ))) * (1 + 2 * (1 / (16 * (r : ℝ))) * r)) ≤
          9 / 32 := by
        have e : (4 * (1 / (16 * (r : ℝ))) * (1 + 2 * (1 / (16 * (r : ℝ))) * r)) =
            9 / (32 * r) := by
          field_simp
          ring
        rw [e, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      nlinarith
    have hkJ : (k G part univ : ℝ) ≤ n ^ 2 * k G part J := by
      have hjmem : j ∈ univ.erase i := mem_erase.2 ⟨hij.symm, mem_univ _⟩
      have l1 := k_le_mul_k_erase hD univ (mem_univ i)
      have l2 := k_le_mul_k_erase hD (univ.erase i) hjmem
      rw [← hJ] at l2
      nlinarith [mul_le_mul_of_nonneg_left l2 hn'.le]
    have hsplitR : (k G part J : ℝ) = #ℋ + #{T ∈ cl G part J | ∃ z ∈ T, z ∈ B} := by
      unfold k
      exact_mod_cast hsplit.symm
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hinv : (#ℋ : ℝ)⁻¹ ≤ 2 * n ^ 2 / k G part univ := by
    refine (inv_card_le (by positivity) hcard).trans (le_of_eq ?_)
    rw [one_div_div]
  -- the gadget
  refine ⟨(#ℋ : ℝ)⁻¹ • ∑ A ∈ ℋ, ψA A, ?_, fun p q => ?_, fun K _ => ?_⟩
  · rw [total_smul, total_sum, sum_eq_zero htotal, mul_zero]
  · have hℋpos : (0 : ℝ) < #ℋ := lt_of_lt_of_le (by positivity) hcard
    rw [load_smul, load_sum, sum_congr rfl fun A hA => hload A hA p q, sum_const, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hℋpos.ne', one_mul]
  · refine (abs_avg_le ψA K _ fun A hA => hbound A hA K).trans ?_
    have hsum : ∑ A ∈ ℋ, ind (A = K \ X ∧ #(K ∩ X) = 2) ≤ ind (#(K ∩ X) = 2) := by
      simp_rw [ind_and]
      rw [← sum_mul]
      exact mul_le_of_le_one_left (ind_nonneg _) (sum_ind_eq_le_one ℋ _)
    have hinv0 : (0 : ℝ) ≤ (#ℋ : ℝ)⁻¹ := by positivity
    refine (mul_le_mul_of_nonneg_left hsum hinv0).trans ?_
    rw [← hX]
    by_cases hc : #(K ∩ X) = 2
    · rw [ind_pos hc, ite_eq_left hc, mul_one]
      exact hinv
    · rw [ind_neg hc, ite_eq_right hc, mul_zero]

/-! ### Lemma 4.2 -/

/-- The target of the first gadget on the pair `{p, q}`: `+1` on the edges from `v` to `U`, `−1` on
the edges from `v'` to `U`. -/
def target₁ (U : Finset V) (v v' p q : V) : ℝ :=
  ind (p = v) * ind (q ∈ U) + ind (p ∈ U) * ind (q = v) - ind (p = v') * ind (q ∈ U) -
    ind (p ∈ U) * ind (q = v')

set_option maxHeartbeats 1000000 in
/-- **Lemma 4.2 (first gadget).** -/
theorem gadget_one {n : ℕ} (hD : Dense G part n (1 / (8 * (r : ℝ) ^ 2))) (hr : 3 ≤ r)
    (hn : 8 * r ^ 2 ≤ n) {j : Fin r} {v v' : V} (hv : part v = j) (hv' : part v' = j)
    (hne : v ≠ v') (u : Fin r → V)
    (hu : ∀ i, i ≠ j → part (u i) = i ∧ G.Adj v (u i) ∧ G.Adj v' (u i)) :
    ∃ ψ : Finset V → ℝ, total r G ψ = 0 ∧
      (∀ p q, p ≠ q → load r G ψ p q = target₁ ((univ.erase j).image u) v v' p q) ∧
      ∀ K ∈ G.cliqueFinset r,
        |ψ K| ≤ if #(K ∩ (univ.erase j).image u) = 1 ∧ #(K ∩ {v, v'}) = 1 then
            (2 : ℝ) * n ^ 2 / k G part univ
          else if #(K ∩ (univ.erase j).image u) = 0 ∧ #(K ∩ {v, v'}) = 1 then
            2 * r * n / k G part univ
          else 0 := by
  have hG := hD.partite
  have hn0 : 0 < n := hD.pos v
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hnR : 8 * (r : ℝ) ^ 2 ≤ n := by exact_mod_cast hn
  set δ : ℝ := 1 / (8 * (r : ℝ) ^ 2) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδr : δ * r = 1 / (8 * r) := by
    rw [hδ]
    field_simp
  have hδr' : δ * r ≤ 1 / 2 := by
    rw [hδr, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hk : (0 : ℝ) < k G part univ := by exact_mod_cast k_pos hD hδr' hn0 univ
  -- notation
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin r), J = univ.erase j := ⟨_, rfl⟩
  have hmemJ : ∀ l, l ∈ J ↔ l ≠ j := by
    intro l
    simp [hJ]
  obtain ⟨U, hU⟩ : ∃ U : Finset V, U = (univ.erase j).image u := ⟨_, rfl⟩
  rw [← hJ] at hU
  rw [← hJ, ← hU]
  have hcardJ : #J = r - 1 := by
    rw [hJ, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
  have hcardJR : (#J : ℝ) = r - 1 := by
    rw [hcardJ, Nat.cast_sub (by omega), Nat.cast_one]
  have hupart : ∀ l ∈ J, part (u l) = l := fun l hl => (hu l ((hmemJ l).1 hl)).1
  have huinj : ∀ l ∈ J, ∀ l' ∈ J, u l = u l' → l = l' := by
    intro l hl l' hl' h
    rw [← hupart l hl, ← hupart l' hl', h]
  have hmemU : ∀ z, z ∈ U ↔ ∃ l ∈ J, u l = z := by
    intro z
    rw [hU, mem_image]
  have hUpart : ∀ z ∈ U, part z ≠ j := by
    intro z hz
    obtain ⟨l, hl, rfl⟩ := (hmemU z).1 hz
    rw [hupart l hl]
    exact (hmemJ l).1 hl
  have hvU : v ∉ U := fun h => hUpart v h hv
  have hv'U : v' ∉ U := fun h => hUpart v' h hv'
  -- the family `ℋ`
  obtain ⟨ℋ, hℋ⟩ : ∃ ℋ : Finset (Finset V), ℋ = {A ∈ cl G part J | ∀ a ∈ A,
      G.Adj v a ∧ G.Adj v' a ∧ (∀ l, l ≠ j → l ≠ part a → G.Adj (u l) a) ∧ a ∉ U} :=
    ⟨_, rfl⟩
  have hmemℋ : ∀ A, A ∈ ℋ ↔ A ∈ cl G part J ∧ ∀ a ∈ A,
      G.Adj v a ∧ G.Adj v' a ∧ (∀ l, l ≠ j → l ≠ part a → G.Adj (u l) a) ∧ a ∉ U := by
    intro A
    rw [hℋ, mem_filter]
  have hAc : ∀ A ∈ ℋ, G.IsClique (A : Set V) ∧ A.image part = J :=
    fun A hA => (mem_cl_iff hG).1 ((hmemℋ A).1 hA).1
  have hApart : ∀ A ∈ ℋ, ∀ a ∈ A, part a ∈ J := by
    intro A hA a ha
    rw [← (hAc A hA).2]
    exact mem_image_of_mem part ha
  have hvA : ∀ A ∈ ℋ, v ∉ A := fun A hA h => (hmemJ _).1 (hApart A hA v h) hv
  have hv'A : ∀ A ∈ ℋ, v' ∉ A := fun A hA h => (hmemJ _).1 (hApart A hA v' h) hv'
  have hAU : ∀ A ∈ ℋ, ∀ a ∈ A, a ∉ U := fun A hA a ha => (((hmemℋ A).1 hA).2 a ha).2.2.2
  have hxne : ∀ x, (x = v ∨ x = v') → ∀ l ∈ J, x ≠ u l := by
    rintro x hx l hl rfl
    have := hupart l hl
    rcases hx with hx | hx
    · rw [hx, hv] at this
      exact (hmemJ l).1 hl this.symm
    · rw [hx, hv'] at this
      exact (hmemJ l).1 hl this.symm
  -- the cliques `A_l^x` and `A^x`
  let Al : Finset V → Fin r → V → Finset V := fun A l x =>
    insert x (insert (u l) (A.filter fun a => part a ≠ l))
  have hAlmem : ∀ A ∈ ℋ, ∀ l ∈ J, ∀ x, (x = v ∨ x = v') → Al A l x ∈ G.cliqueFinset r := by
    intro A hA l hl x hx
    have hA' := (hmemℋ A).1 hA
    have hxa : ∀ a ∈ A, G.Adj x a := fun a ha => by
      rcases hx with rfl | rfl
      exacts [(hA'.2 a ha).1, (hA'.2 a ha).2.1]
    have hxu : G.Adj x (u l) := by
      rcases hx with rfl | rfl
      exacts [(hu l ((hmemJ l).1 hl)).2.1, (hu l ((hmemJ l).1 hl)).2.2]
    have hpx : part x = j := by rcases hx with rfl | rfl <;> assumption
    rw [← cl_univ hG, mem_cl_iff hG]
    constructor
    · have c0 : G.IsClique ((A.filter fun a => part a ≠ l : Finset V) : Set V) :=
        SimpleGraph.IsClique.subset (coe_subset.2 (filter_subset _ _)) (hAc A hA).1
      have c1 : G.IsClique (insert (u l) ((A.filter fun a => part a ≠ l : Finset V) : Set V)) :=
        c0.insert fun b hb _ => by
          have hb' := mem_filter.1 hb
          exact (hA'.2 b hb'.1).2.2.1 l ((hmemJ l).1 hl) (Ne.symm hb'.2)
      have c2 : G.IsClique (insert x (insert (u l)
          ((A.filter fun a => part a ≠ l : Finset V) : Set V))) :=
        c1.insert fun b hb _ => by
          rcases hb with rfl | hb
          · exact hxu
          · exact hxa b (mem_filter.1 hb).1
      simp only [Al, coe_insert]
      exact c2
    · refine eq_univ_of_forall fun m => ?_
      simp only [Al, image_insert, mem_insert]
      by_cases h1 : m = j
      · exact Or.inl (h1.trans hpx.symm)
      by_cases h2 : m = l
      · exact Or.inr (Or.inl (h2.trans (hupart l hl).symm))
      right; right
      have : m ∈ A.image part := by rw [(hAc A hA).2]; exact (hmemJ m).2 h1
      obtain ⟨a, ha, rfl⟩ := mem_image.1 this
      exact mem_image_of_mem part (mem_filter.2 ⟨ha, h2⟩)
  have hAxmem : ∀ A ∈ ℋ, ∀ x, (x = v ∨ x = v') → insert x A ∈ G.cliqueFinset r := by
    intro A hA x hx
    have hA' := (hmemℋ A).1 hA
    have hpx : part x = j := by rcases hx with rfl | rfl <;> assumption
    rw [← cl_univ hG, mem_cl_iff hG]
    constructor
    · rw [coe_insert]
      refine (hAc A hA).1.insert fun b hb _ => ?_
      rcases hx with rfl | rfl
      exacts [(hA'.2 b hb).1, (hA'.2 b hb).2.1]
    · rw [image_insert, (hAc A hA).2, hpx, hJ, insert_erase (mem_univ j)]
  -- membership indicators
  have hindAl : ∀ A ∈ ℋ, ∀ l ∈ J, ∀ x, (x = v ∨ x = v') → ∀ p,
      ind (p ∈ Al A l x) = ind (p = x) + ind (p = u l) + ind (p ∈ A) -
        ind (p ∈ A ∧ part p = l) := by
    intro A hA l hl x hx p
    have hx1 : x ∉ insert (u l) (A.filter fun a => part a ≠ l) := by
      rw [mem_insert, mem_filter, not_or]
      refine ⟨hxne x hx l hl, fun h => ?_⟩
      rcases hx with rfl | rfl
      exacts [hvA A hA h.1, hv'A A hA h.1]
    have hx2 : u l ∉ A.filter fun a => part a ≠ l := fun h =>
      (mem_filter.1 h).2 (hupart l hl)
    simp only [Al]
    rw [ind_mem_insert hx1, ind_mem_insert hx2]
    have : ind (p ∈ A.filter fun a => part a ≠ l) = ind (p ∈ A) - ind (p ∈ A ∧ part p = l) := by
      by_cases h1 : p ∈ A <;> by_cases h2 : part p = l <;> simp [ind, h1, h2]
    rw [this]
    ring
  have hindAx : ∀ A ∈ ℋ, ∀ x, (x = v ∨ x = v') → ∀ p,
      ind (p ∈ insert x A) = ind (p = x) + ind (p ∈ A) := by
    intro A hA x hx p
    refine ind_mem_insert ?_ p
    rcases hx with rfl | rfl
    exacts [hvA A hA, hv'A A hA]
  have hsumα : ∀ A ∈ ℋ, ∀ p, ∑ l ∈ J, ind (p ∈ A ∧ part p = l) = ind (p ∈ A) := by
    intro A hA p
    simp_rw [ind_and]
    rw [← mul_sum]
    by_cases hp : p ∈ A
    · have : ∑ l ∈ J, ind (part p = l) = 1 := by
        unfold ind
        rw [sum_ite_eq, ite_eq_left (hApart A hA p hp)]
      rw [this, mul_one]
    · rw [ind_neg hp, zero_mul]
  have hsumμ : ∀ p, ∑ l ∈ J, ind (p = u l) = ind (p ∈ U) := by
    intro p
    unfold ind
    rw [sum_boole]
    by_cases hp : p ∈ U
    · obtain ⟨l₀, hl₀, rfl⟩ := (hmemU p).1 hp
      have : ({l ∈ J | u l₀ = u l} : Finset (Fin r)) = {l₀} := by
        ext l
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hl, h⟩
          exact (huinj l₀ hl₀ l hl h).symm
        · rintro rfl
          exact ⟨hl₀, rfl⟩
      rw [this, card_singleton, ite_eq_left hp]
      norm_num
    · have : ({l ∈ J | p = u l} : Finset (Fin r)) = ∅ := by
        rw [filter_eq_empty_iff]
        intro l hl h
        exact hp ((hmemU p).2 ⟨l, hl, h.symm⟩)
      rw [this, card_empty, ite_eq_right hp]
      norm_num
  -- the weighting
  let ψA : Finset V → Finset V → ℝ := fun A =>
    ∑ l ∈ J, (Pi.single (Al A l v) 1 - Pi.single (Al A l v') 1) -
      ((r : ℝ) - 2) • (Pi.single (insert v A) 1 - Pi.single (insert v' A) 1)
  have hload : ∀ A ∈ ℋ, ∀ p q, p ≠ q → load r G (ψA A) p q = target₁ U v v' p q := by
    intro A hA p q hpq
    simp only [ψA, load_sub, load_sum, load_smul]
    have hper : ∀ l ∈ J, load r G (Pi.single (Al A l v) 1) p q -
        load r G (Pi.single (Al A l v') 1) p q =
        (ind (p = v) * ind (q = v) - ind (p = v') * ind (q = v')) +
          (ind (p = u l) + ind (p ∈ A) - ind (p ∈ A ∧ part p = l)) *
            (ind (q = v) - ind (q = v')) +
          (ind (p = v) - ind (p = v')) *
            (ind (q = u l) + ind (q ∈ A) - ind (q ∈ A ∧ part q = l)) := by
      intro l hl
      rw [load_single_of_mem (hAlmem A hA l hl v (Or.inl rfl)),
        load_single_of_mem (hAlmem A hA l hl v' (Or.inr rfl)),
        hindAl A hA l hl v (Or.inl rfl) p, hindAl A hA l hl v (Or.inl rfl) q,
        hindAl A hA l hl v' (Or.inr rfl) p, hindAl A hA l hl v' (Or.inr rfl) q]
      ring
    rw [sum_congr rfl hper, sum_add_distrib, sum_add_distrib, sum_const, ← sum_mul, ← mul_sum,
      sum_sub_distrib, sum_add_distrib, sum_sub_distrib, sum_add_distrib, sum_const, sum_const,
      hsumμ p, hsumμ q, hsumα A hA p, hsumα A hA q, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul,
      hcardJR, load_single_of_mem (hAxmem A hA v (Or.inl rfl)),
      load_single_of_mem (hAxmem A hA v' (Or.inr rfl)), hindAx A hA v (Or.inl rfl) p,
      hindAx A hA v (Or.inl rfl) q, hindAx A hA v' (Or.inr rfl) p,
      hindAx A hA v' (Or.inr rfl) q]
    have h0 : ind (p = v) * ind (q = v) = 0 := by
      by_cases h : p = v
      · rw [ind_neg (show ¬ q = v from fun h' => hpq (h.trans h'.symm)), mul_zero]
      · rw [ind_neg h, zero_mul]
    have h0' : ind (p = v') * ind (q = v') = 0 := by
      by_cases h : p = v'
      · rw [ind_neg (show ¬ q = v' from fun h' => hpq (h.trans h'.symm)), mul_zero]
      · rw [ind_neg h, zero_mul]
    unfold target₁
    linear_combination h0 - h0'
  have htotal : ∀ A ∈ ℋ, total r G (ψA A) = 0 := by
    intro A hA
    simp only [ψA, total_sub, total_sum, total_smul]
    rw [sum_eq_zero fun l hl => by
      rw [total_single_of_mem (hAlmem A hA l hl v (Or.inl rfl)),
        total_single_of_mem (hAlmem A hA l hl v' (Or.inr rfl)), sub_self],
      total_single_of_mem (hAxmem A hA v (Or.inl rfl)),
      total_single_of_mem (hAxmem A hA v' (Or.inr rfl))]
    ring
  -- the support of `ψ_A`
  obtain ⟨Y, hY⟩ : ∃ Y : Finset V, Y = {v, v'} := ⟨_, rfl⟩
  rw [← hY]
  have hvY : v ∈ Y := by simp [hY]
  have hv'Y : v' ∈ Y := by simp [hY]
  have hAlK : ∀ A ∈ ℋ, ∀ l ∈ J, ∀ x, (x = v ∨ x = v') → ∀ K, K = Al A l x →
      u l ∈ K ∧ #(K ∩ U) = 1 ∧ #(K ∩ Y) = 1 ∧
        A ∈ (P part l).image fun a => insert a (K \ insert v (insert v' {u l})) := by
    intro A hA l hl x hx K hK
    subst hK
    have hxU : x ∉ U := by rcases hx with rfl | rfl; exacts [hvU, hv'U]
    have hulY : u l ∉ Y := by
      rw [hY, mem_insert, mem_singleton, not_or]
      exact ⟨(hxne v (Or.inl rfl) l hl).symm, (hxne v' (Or.inr rfl) l hl).symm⟩
    refine ⟨by simp [Al], ?_, ?_, ?_⟩
    · have : Al A l x ∩ U = {u l} := by
        ext z
        simp only [Al, mem_inter, mem_insert, mem_filter, mem_singleton]
        constructor
        · rintro ⟨h1 | h1 | ⟨h1, _⟩, h2⟩
          · exact absurd (h1 ▸ h2) hxU
          · exact h1
          · exact absurd h2 (hAU A hA z h1)
        · rintro rfl
          exact ⟨Or.inr (Or.inl rfl), (hmemU _).2 ⟨l, hl, rfl⟩⟩
      rw [this, card_singleton]
    · have : Al A l x ∩ Y = {x} := by
        ext z
        simp only [Al, mem_inter, mem_insert, mem_filter, mem_singleton]
        constructor
        · rintro ⟨h1 | h1 | ⟨h1, _⟩, h2⟩
          · exact h1
          · exact absurd (h1 ▸ h2) hulY
          · rw [hY, mem_insert, mem_singleton] at h2
            rcases h2 with rfl | rfl
            exacts [absurd h1 (hvA A hA), absurd h1 (hv'A A hA)]
        · rintro rfl
          exact ⟨Or.inl rfl, by rcases hx with rfl | rfl; exacts [hvY, hv'Y]⟩
      rw [this, card_singleton]
    · have hlA : l ∈ A.image part := by rw [(hAc A hA).2]; exact hl
      obtain ⟨a, ha, hal⟩ := mem_image.1 hlA
      refine mem_image.2 ⟨a, by simp [P, hal], ?_⟩
      ext z
      simp only [Al, mem_insert, mem_sdiff, mem_filter, mem_singleton, not_or]
      constructor
      · rintro (rfl | ⟨h1 | h1 | ⟨h1, h1'⟩, h2, h3, h4⟩)
        · exact ha
        · exact absurd h1 (by rcases hx with rfl | rfl; exacts [h2, h3])
        · exact absurd h1 h4
        · exact h1
      · intro hz
        by_cases hza : z = a
        · exact Or.inl hza
        · right
          have hzl : part z ≠ l := fun h => hza (injOn_part_of_isClique hG (hAc A hA).1 hz ha
            (h.trans hal.symm))
          refine ⟨Or.inr (Or.inr ⟨hz, hzl⟩), fun h => hvA A hA (h ▸ hz),
            fun h => hv'A A hA (h ▸ hz), fun h => hzl (h ▸ hupart l hl)⟩
  have hAxK : ∀ A ∈ ℋ, ∀ x, (x = v ∨ x = v') → ∀ K, K = insert x A →
      #(K ∩ U) = 0 ∧ #(K ∩ Y) = 1 ∧ A = K \ Y := by
    intro A hA x hx K hK
    subst hK
    have hxU : x ∉ U := by rcases hx with rfl | rfl; exacts [hvU, hv'U]
    have hxY : x ∈ Y := by rcases hx with rfl | rfl; exacts [hvY, hv'Y]
    have hdisjY : Disjoint A Y := by
      rw [disjoint_left]
      intro a ha haY
      rw [hY, mem_insert, mem_singleton] at haY
      rcases haY with rfl | rfl
      exacts [hvA A hA ha, hv'A A hA ha]
    refine ⟨?_, ?_, ?_⟩
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro z hz
      rw [mem_inter, mem_insert] at hz
      rcases hz with ⟨rfl | hz, hzU⟩
      exacts [hxU hzU, hAU A hA z hz hzU]
    · rw [insert_inter_of_mem hxY, disjoint_iff_inter_eq_empty.1 hdisjY, insert_empty,
        card_singleton]
    · rw [insert_sdiff_of_mem _ hxY, sdiff_eq_self_of_disjoint hdisjY]
  -- bounds on `|ψ_A K|`
  have hbound : ∀ A ∈ ℋ, ∀ K : Finset V, |ψA A K| ≤
      ∑ l ∈ J, ind (K = Al A l v ∨ K = Al A l v') +
        ((r : ℝ) - 2) * ind (K = insert v A ∨ K = insert v' A) := by
    intro A hA K
    simp only [ψA, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      single_apply_eq_ind]
    have hr2 : (0 : ℝ) ≤ r - 2 := by linarith
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => abs_ind_sub_ind_le _ _)
    · rw [abs_mul, abs_of_nonneg hr2]
      exact mul_le_mul_of_nonneg_left (abs_ind_sub_ind_le _ _) hr2
  -- `ℋ` is large
  have hcard : (k G part univ : ℝ) / (2 * n) ≤ #ℋ := by
    obtain ⟨B, hB⟩ : ∃ B : Finset V, B = (univ.filter fun z => ¬ (G.Adj v z ∧ G.Adj v' z ∧
        (∀ l, l ≠ j → l ≠ part z → G.Adj (u l) z) ∧ z ∉ U)) := ⟨_, rfl⟩
    have hBl : ∀ m ∈ J, (#{z ∈ B | part z = m} : ℝ) ≤ 1 / (4 * r) * n := by
      intro m hm
      have hmj := (hmemJ m).1 hm
      have hsub : {z ∈ B | part z = m} ⊆ (P part m \ nbrIn G part v m) ∪
          (P part m \ nbrIn G part v' m) ∪
          ((J.erase m).biUnion fun l => P part m \ nbrIn G part (u l) m) ∪ {u m} := by
        intro z hz
        rw [hB] at hz
        simp only [mem_filter, mem_univ, true_and] at hz
        obtain ⟨hbad, hzm⟩ := hz
        have hzP : z ∈ P part m := by simp [P, hzm]
        by_cases a1 : G.Adj v z
        · by_cases a2 : G.Adj v' z
          · by_cases a3 : ∀ l, l ≠ j → l ≠ part z → G.Adj (u l) z
            · have a4 : z ∈ U := by
                by_contra h
                exact hbad ⟨a1, a2, a3, h⟩
              obtain ⟨l, hl, rfl⟩ := (hmemU _).1 a4
              have : l = m := (hupart l hl).symm.trans hzm
              subst this
              exact mem_union_right _ (mem_singleton_self _)
            · push Not at a3
              obtain ⟨l, hlj, hlz, hadj⟩ := a3
              refine mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨l,
                mem_erase.2 ⟨by rw [← hzm]; exact hlz, (hmemJ l).2 hlj⟩,
                mem_sdiff.2 ⟨hzP, fun h => hadj (mem_nbrIn_iff.1 h).1⟩⟩))
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _
              (mem_sdiff.2 ⟨hzP, fun h => a2 (mem_nbrIn_iff.1 h).1⟩)))
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _
            (mem_sdiff.2 ⟨hzP, fun h => a1 (mem_nbrIn_iff.1 h).1⟩)))
      have e1 : (#{z ∈ B | part z = m} : ℝ) ≤ #(P part m \ nbrIn G part v m) +
          #(P part m \ nbrIn G part v' m) +
          ∑ l ∈ J.erase m, (#(P part m \ nbrIn G part (u l) m) : ℝ) + 1 := by
        have := (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add
          ((card_union_le _ _).trans (add_le_add (card_union_le _ _) card_biUnion_le))
          (card_singleton _).le))
        exact_mod_cast this
      have b1 := card_sdiff_nbrIn_le hD v m (by rw [hv]; exact hmj)
      have b2 := card_sdiff_nbrIn_le hD v' m (by rw [hv']; exact hmj)
      have b3 : ∑ l ∈ J.erase m, (#(P part m \ nbrIn G part (u l) m) : ℝ) ≤
          (r - 2) * (δ * n) := by
        calc ∑ l ∈ J.erase m, (#(P part m \ nbrIn G part (u l) m) : ℝ)
            ≤ ∑ _l ∈ J.erase m, δ * n := sum_le_sum fun l hl => by
              have hl' := mem_erase.1 hl
              exact card_sdiff_nbrIn_le hD (u l) m (by rw [hupart l hl'.2]; exact hl'.1.symm)
          _ = (r - 2) * (δ * n) := by
              rw [sum_const, nsmul_eq_mul, card_erase_of_mem hm, hcardJ,
                Nat.cast_sub (by omega : 1 ≤ r - 1), Nat.cast_sub (by omega : 1 ≤ r)]
              ring
      have hδn : δ * n * r = n / (8 * r) := by
        rw [mul_right_comm, hδr]
        ring
      have h1 : (1 : ℝ) ≤ n / (8 * r) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h2 : 1 / (4 * (r : ℝ)) * n = n / (8 * r) + n / (8 * r) := by
        field_simp
        ring
      nlinarith
    have hbad := card_cl_meet_le hD hδr' J B (by positivity) hBl
    have hsplit := card_filter_add_card_filter_not (s := cl G part J)
      (fun A => ∀ a ∈ A, G.Adj v a ∧ G.Adj v' a ∧ (∀ l, l ≠ j → l ≠ part a → G.Adj (u l) a) ∧
        a ∉ U)
    have heq : ({A ∈ cl G part J | ¬ ∀ a ∈ A, G.Adj v a ∧ G.Adj v' a ∧
        (∀ l, l ≠ j → l ≠ part a → G.Adj (u l) a) ∧ a ∉ U} : Finset (Finset V)) =
        {T ∈ cl G part J | ∃ z ∈ T, z ∈ B} := by
      ext T
      simp only [mem_filter, hB, mem_univ, true_and]
      push Not
      rfl
    rw [heq, ← hℋ] at hsplit
    have hkJ0 : (0 : ℝ) ≤ k G part J := Nat.cast_nonneg _
    have hbad' : (#{T ∈ cl G part J | ∃ z ∈ T, z ∈ B} : ℝ) ≤ 1 / 2 * k G part J := by
      refine hbad.trans ?_
      have : (#J : ℝ) * (1 / (4 * r) * (1 + 2 * δ * r)) ≤ 1 / 2 := by
        rw [hcardJR, mul_assoc 2 δ, hδr]
        rw [show ((r : ℝ) - 1) * (1 / (4 * r) * (1 + 2 * (1 / (8 * r)))) =
          (r - 1) * (4 * r + 1) / (16 * r ^ 2) by field_simp; ring]
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith
    have hkJ : (k G part univ : ℝ) ≤ n * k G part J := by
      have := k_le_mul_k_erase hD univ (mem_univ j)
      rwa [← hJ] at this
    have hsplitR : (k G part J : ℝ) = #ℋ + #{T ∈ cl G part J | ∃ z ∈ T, z ∈ B} := by
      unfold k
      exact_mod_cast hsplit.symm
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hinv : (#ℋ : ℝ)⁻¹ ≤ 2 * n / k G part univ := by
    refine (inv_card_le (by positivity) hcard).trans (le_of_eq ?_)
    rw [one_div_div]
  -- the gadget
  refine ⟨(#ℋ : ℝ)⁻¹ • ∑ A ∈ ℋ, ψA A, ?_, fun p q hpq => ?_, fun K _ => ?_⟩
  · rw [total_smul, total_sum, sum_eq_zero htotal, mul_zero]
  · have hℋpos : (0 : ℝ) < #ℋ := lt_of_lt_of_le (by positivity) hcard
    rw [load_smul, load_sum, sum_congr rfl fun A hA => hload A hA p q hpq, sum_const,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hℋpos.ne', one_mul]
  · refine (abs_avg_le ψA K _ fun A hA => hbound A hA K).trans ?_
    rw [sum_add_distrib, sum_comm, ← mul_sum]
    -- the transversal cliques
    have hT1 : ∀ l ∈ J, ∑ A ∈ ℋ, ind (K = Al A l v ∨ K = Al A l v') ≤
        n * ind (u l ∈ K ∧ #(K ∩ U) = 1 ∧ #(K ∩ Y) = 1) := by
      intro l hl
      by_cases hc : u l ∈ K ∧ #(K ∩ U) = 1 ∧ #(K ∩ Y) = 1
      · rw [ind_pos hc, mul_one]
        unfold ind
        rw [sum_boole]
        have hsub : ({A ∈ ℋ | K = Al A l v ∨ K = Al A l v'} : Finset (Finset V)) ⊆
            (P part l).image fun a => insert a (K \ insert v (insert v' {u l})) := by
          intro A hA
          obtain ⟨hA, hK⟩ := mem_filter.1 hA
          rcases hK with hK | hK
          · exact (hAlK A hA l hl v (Or.inl rfl) K hK).2.2.2
          · exact (hAlK A hA l hl v' (Or.inr rfl) K hK).2.2.2
        have := (card_le_card hsub).trans card_image_le
        rw [hD.card_part l] at this
        exact_mod_cast this
      · rw [ind_neg hc, mul_zero]
        refine sum_nonpos fun A hA => ?_
        rw [ind_neg]
        rintro (hK | hK)
        · obtain ⟨a1, a2, a3, _⟩ := hAlK A hA l hl v (Or.inl rfl) K hK
          exact hc ⟨a1, a2, a3⟩
        · obtain ⟨a1, a2, a3, _⟩ := hAlK A hA l hl v' (Or.inr rfl) K hK
          exact hc ⟨a1, a2, a3⟩
    have hT1sum : ∑ l ∈ J, ∑ A ∈ ℋ, ind (K = Al A l v ∨ K = Al A l v') ≤
        n * ind (#(K ∩ U) = 1 ∧ #(K ∩ Y) = 1) := by
      refine (sum_le_sum hT1).trans ?_
      simp_rw [ind_and]
      by_cases hc : #(K ∩ U) = 1 ∧ #(K ∩ Y) = 1
      · rw [ind_pos hc.1, ind_pos hc.2]
        simp only [mul_one]
        rw [← mul_sum]
        refine (mul_le_mul_of_nonneg_left ?_ hn'.le).trans (le_of_eq (mul_one _))
        unfold ind
        rw [sum_boole]
        have : #{l ∈ J | u l ∈ K} ≤ 1 := by
          rw [← hc.1]
          rw [← card_image_of_injOn (s := {l ∈ J | u l ∈ K}) (f := u) fun l hl l' hl' h =>
            huinj l (mem_filter.1 hl).1 l' (mem_filter.1 hl').1 h]
          refine card_le_card fun z hz => ?_
          obtain ⟨l, hl, rfl⟩ := mem_image.1 hz
          exact mem_inter.2 ⟨(mem_filter.1 hl).2, (hmemU _).2 ⟨l, (mem_filter.1 hl).1, rfl⟩⟩
        exact_mod_cast this
      · rw [not_and_or] at hc
        rcases hc with hc | hc
        · rw [ind_neg hc]
          simp
        · rw [ind_neg hc]
          simp
    -- the cliques `A^x`
    have hT2 : ∑ A ∈ ℋ, ind (K = insert v A ∨ K = insert v' A) ≤
        ind (#(K ∩ U) = 0 ∧ #(K ∩ Y) = 1) := by
      by_cases hc : #(K ∩ U) = 0 ∧ #(K ∩ Y) = 1
      · rw [ind_pos hc]
        refine le_trans ?_ (sum_ind_eq_le_one ℋ (K \ Y))
        refine sum_le_sum fun A hA => ?_
        by_cases h : K = insert v A ∨ K = insert v' A
        · rw [ind_pos h, ind_pos]
          rcases h with h | h
          exacts [(hAxK A hA v (Or.inl rfl) K h).2.2, (hAxK A hA v' (Or.inr rfl) K h).2.2]
        · rw [ind_neg h]
          exact ind_nonneg _
      · rw [ind_neg hc]
        refine sum_nonpos fun A hA => ?_
        rw [ind_neg]
        rintro (h | h)
        · exact hc ⟨(hAxK A hA v (Or.inl rfl) K h).1, (hAxK A hA v (Or.inl rfl) K h).2.1⟩
        · exact hc ⟨(hAxK A hA v' (Or.inr rfl) K h).1, (hAxK A hA v' (Or.inr rfl) K h).2.1⟩
    have hinv0 : (0 : ℝ) ≤ (#ℋ : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    have hr2 : (0 : ℝ) ≤ r - 2 := by linarith
    have hsum := add_le_add hT1sum (mul_le_mul_of_nonneg_left hT2 hr2)
    refine (mul_le_mul_of_nonneg_left hsum hinv0).trans ?_
    by_cases c1 : #(K ∩ U) = 1 ∧ #(K ∩ Y) = 1
    · have c0 : ¬ (#(K ∩ U) = 0 ∧ #(K ∩ Y) = 1) := fun h => by omega
      rw [ind_pos c1, ind_neg c0, ite_eq_left c1, mul_zero, add_zero, mul_one]
      calc (#ℋ : ℝ)⁻¹ * n ≤ 2 * n / k G part univ * n := mul_le_mul_of_nonneg_right hinv hn'.le
        _ = 2 * n ^ 2 / k G part univ := by ring
    · rw [ind_neg c1, ite_eq_right c1, mul_zero, zero_add]
      by_cases c0 : #(K ∩ U) = 0 ∧ #(K ∩ Y) = 1
      · rw [ind_pos c0, ite_eq_left c0, mul_one]
        calc (#ℋ : ℝ)⁻¹ * (r - 2) ≤ 2 * n / k G part univ * (r - 2) :=
              mul_le_mul_of_nonneg_right hinv hr2
          _ ≤ 2 * r * n / k G part univ := by
              rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hk]
              nlinarith
      · rw [ind_neg c0, ite_eq_right c0, mul_zero, mul_zero]

end Montgomery
