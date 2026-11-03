/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Montgomery.Clique

/-!
# Theorem 1.1

For `n < 10⁶r³` the degree condition forces `G` to be complete `r`-partite and the uniform weight
`n²/k` works (Lemma 3.3 with `δ = 0`). Otherwise every clique gets the weight `c = E/k`, where `E`
is the number of edges between two parts (the same for all pairs of parts, by divisibility), and the
corrections `c·z_e − 1` are made by the average over all `r`-cliques `K` of the weightings of
Lemma 5.6; the overlap counts of Section 3 keep the result nonnegative.
-/

@[expose] public section

namespace Montgomery

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

/-- `K_r`-divisibility: each vertex has as many neighbours in each of the other parts. -/
def Divisible (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin r) : Prop :=
  ∀ v i j, i ≠ part v → j ≠ part v → #(nbrIn G part v i) = #(nbrIn G part v j)

/-- The number of edges between parts `i` and `j`. -/
def eBetween (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin r) (i j : Fin r) : ℕ :=
  ∑ v ∈ P part i, #(nbrIn G part v j)

theorem eBetween_eq (i j : Fin r) :
    eBetween G part i j = ∑ v ∈ P part i, ∑ u ∈ P part j, if G.Adj v u then 1 else 0 := by
  unfold eBetween
  refine sum_congr rfl fun v _ => ?_
  simp only [nbrIn, P, card_filter, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases h1 : G.Adj v u <;> by_cases h2 : part u = j <;> simp [h1, h2]

theorem eBetween_comm (i j : Fin r) : eBetween G part i j = eBetween G part j i := by
  rw [eBetween_eq, eBetween_eq, sum_comm]
  simp only [G.adj_comm]

theorem eBetween_eq_of_divisible (hdiv : Divisible G part) {i j l : Fin r} (hj : j ≠ i)
    (hl : l ≠ i) : eBetween G part i j = eBetween G part i l := by
  unfold eBetween
  refine sum_congr rfl fun v hv => ?_
  have h : part v = i := by simpa [P] using hv
  exact hdiv v j l (by rw [h]; exact hj) (by rw [h]; exact hl)

/-- By divisibility, any two parts span the same number of edges. -/
theorem eBetween_eq_eBetween (hdiv : Divisible G part) {i j i' j' : Fin r} (hij : i ≠ j)
    (hij' : i' ≠ j') : eBetween G part i j = eBetween G part i' j' := by
  have key : ∀ a b c : Fin r, a ≠ b → a ≠ c → eBetween G part a b = eBetween G part a c :=
    fun a b c hb hc => eBetween_eq_of_divisible hdiv (Ne.symm hb) (Ne.symm hc)
  by_cases h1 : i = i'
  · subst h1
    exact key _ _ _ hij hij'
  · rw [key i j i' hij h1, eBetween_comm, key i' i j' (Ne.symm h1) hij']

/-- A part different from `i`. -/
def oth (hr : 2 ≤ r) (i : Fin r) : Fin r :=
  if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩

theorem oth_ne (hr : 2 ≤ r) (i : Fin r) : oth hr i ≠ i := by
  unfold oth
  split_ifs with h
  · rw [h]
    simp [Fin.ext_iff]
  · exact Ne.symm h

/-! ### Overlap counts -/

theorem sum_card_inter (K' : Finset V) :
    ∑ K ∈ G.cliqueFinset r, #(K' ∩ K) = ∑ x ∈ K', zVert r G x := by
  unfold zVert
  simp_rw [← filter_mem_eq_inter, card_filter]
  exact sum_comm

theorem sum_choose_two_card_inter (K' : Finset V) :
    ∑ K ∈ G.cliqueFinset r, (#(K' ∩ K)).choose 2 =
      ∑ e ∈ K'.powersetCard 2, #{K ∈ G.cliqueFinset r | e ⊆ K} := by
  have h : ∀ K : Finset V, (K' ∩ K).powersetCard 2 = (K'.powersetCard 2).filter (· ⊆ K) := by
    intro K
    ext e
    simp only [mem_powersetCard, mem_filter, subset_inter_iff]
    tauto
  simp_rw [← card_powersetCard, h, card_filter]
  exact sum_comm

/-- The pointwise bound of Lemma 5.6 by a sum of overlap terms. -/
theorem cliqueBound_le {n : ℕ} (hk : (0 : ℝ) < k G part univ) (K K' : Finset V) :
    cliqueBound G part n K K' ≤
      (10 ^ 3 * n ^ 2 * r ^ 2 + 10 ^ 4 * n ^ 3 * r * (#(K' ∩ K) : ℝ) +
        10 ^ 4 * n ^ 4 * ((#(K' ∩ K)).choose 2 : ℝ)) / k G part univ := by
  have hm0 : (0 : ℝ) ≤ #(K' ∩ K) := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ ((#(K' ∩ K)).choose 2 : ℝ) := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have t1 : (0 : ℝ) ≤ 10 ^ 3 * n ^ 2 * r ^ 2 := by positivity
  have t2 : (0 : ℝ) ≤ 10 ^ 4 * n ^ 3 * r * (#(K' ∩ K) : ℝ) := by positivity
  have t3 : (0 : ℝ) ≤ 10 ^ 4 * n ^ 4 * ((#(K' ∩ K)).choose 2 : ℝ) := by positivity
  unfold cliqueBound
  split_ifs with h0 h1
  · exact div_le_div_of_nonneg_right (by linarith) hk.le
  · apply div_le_div_of_nonneg_right _ hk.le
    rw [h1, Nat.choose_eq_zero_of_lt (by norm_num)]
    push_cast
    linarith
  · rw [div_le_div_iff₀ (by positivity) hk]
    have hm2 : (2 : ℝ) ≤ #(K' ∩ K) := by
      have : 2 ≤ #(K' ∩ K) := by omega
      exact_mod_cast this
    rw [Nat.cast_choose_two]
    have key : 10 ^ 4 * (n : ℝ) ^ 4 * (#(K' ∩ K) : ℝ) ^ 2 ≤
        4 * (10 ^ 3 * n ^ 2 * r ^ 2 + 10 ^ 4 * n ^ 3 * r * (#(K' ∩ K) : ℝ) +
          10 ^ 4 * n ^ 4 * ((#(K' ∩ K) : ℝ) * ((#(K' ∩ K) : ℝ) - 1) / 2)) := by
      nlinarith [mul_nonneg (pow_nonneg hn0 4) (mul_nonneg hm0 (by linarith : (0 : ℝ) ≤
        (#(K' ∩ K) : ℝ) - 2))]
    nlinarith [mul_le_mul_of_nonneg_right key hk.le]

/-- The total change of the weight of a clique `K'` over all the weightings of Lemma 5.6. -/
theorem sum_cliqueBound_le {n : ℕ} (hG : IsPartite G part) (hn : 0 < n)
    (hk : (0 : ℝ) < k G part univ)
    (hz2 : ∀ x y, G.Adj x y → (zPair r G x y : ℝ) ≤ 2 * (k G part univ / n ^ 2))
    (hv2 : ∀ x, (zVert r G x : ℝ) ≤ 2 * (k G part univ / n))
    {K' : Finset V} (hK' : K' ∈ G.cliqueFinset r) :
    ∑ K ∈ G.cliqueFinset r, cliqueBound G part n K K' ≤ 31000 * n ^ 2 * r ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hcardK' : #K' = r := (SimpleGraph.mem_cliqueFinset_iff.1 hK').2
  have hC : (#(G.cliqueFinset r) : ℝ) = k G part univ := by
    rw [k, cl_univ hG]
  -- the first overlap sum
  have hS1 : ∑ K ∈ G.cliqueFinset r, (#(K' ∩ K) : ℝ) ≤ r * (2 * (k G part univ / n)) := by
    have := sum_card_inter (G := G) (r := r) K'
    have hcast : ∑ K ∈ G.cliqueFinset r, (#(K' ∩ K) : ℝ) = ∑ x ∈ K', (zVert r G x : ℝ) := by
      exact_mod_cast this
    rw [hcast]
    calc ∑ x ∈ K', (zVert r G x : ℝ) ≤ ∑ _x ∈ K', 2 * (k G part univ / n : ℝ) :=
          sum_le_sum fun x _ => hv2 x
      _ = r * (2 * (k G part univ / n)) := by rw [sum_const, nsmul_eq_mul, hcardK']
  -- the second overlap sum
  have hS2 : ∑ K ∈ G.cliqueFinset r, ((#(K' ∩ K)).choose 2 : ℝ) ≤
      r ^ 2 * (k G part univ / n ^ 2) := by
    have := sum_choose_two_card_inter (G := G) (r := r) K'
    have hcast : ∑ K ∈ G.cliqueFinset r, ((#(K' ∩ K)).choose 2 : ℝ) =
        ∑ e ∈ K'.powersetCard 2, (#{K ∈ G.cliqueFinset r | e ⊆ K} : ℝ) := by
      exact_mod_cast this
    rw [hcast]
    have he : ∀ e ∈ K'.powersetCard 2,
        (#{K ∈ G.cliqueFinset r | e ⊆ K} : ℝ) ≤ 2 * (k G part univ / n ^ 2) := by
      intro e he
      rw [mem_powersetCard, card_eq_two] at he
      obtain ⟨heK, a, b, hab, rfl⟩ := he
      have ha : a ∈ K' := heK (by simp)
      have hb : b ∈ K' := heK (by simp)
      have hadj : G.Adj a b := (SimpleGraph.mem_cliqueFinset_iff.1 hK').1 ha hb hab
      have : ({K ∈ G.cliqueFinset r | {a, b} ⊆ K} : Finset (Finset V)) =
          {K ∈ G.cliqueFinset r | a ∈ K ∧ b ∈ K} := by
        ext K
        simp [insert_subset_iff]
      rw [this]
      exact hz2 a b hadj
    have hch : ((r.choose 2 : ℕ) : ℝ) * 2 ≤ r ^ 2 := by
      rw [Nat.cast_choose_two]
      nlinarith
    have hA0 : (0 : ℝ) ≤ k G part univ / n ^ 2 := by positivity
    calc ∑ e ∈ K'.powersetCard 2, (#{K ∈ G.cliqueFinset r | e ⊆ K} : ℝ)
        ≤ ∑ _e ∈ K'.powersetCard 2, 2 * (k G part univ / n ^ 2 : ℝ) := sum_le_sum he
      _ = (r.choose 2 : ℕ) * (2 * (k G part univ / n ^ 2)) := by
          rw [sum_const, nsmul_eq_mul, card_powersetCard, hcardK']
      _ ≤ r ^ 2 * (k G part univ / n ^ 2) := by nlinarith
  have hsplit : ∑ K ∈ G.cliqueFinset r, (10 ^ 3 * n ^ 2 * r ^ 2 + 10 ^ 4 * n ^ 3 * r *
        (#(K' ∩ K) : ℝ) + 10 ^ 4 * n ^ 4 * ((#(K' ∩ K)).choose 2 : ℝ)) / k G part univ =
      (10 ^ 3 * n ^ 2 * r ^ 2 * #(G.cliqueFinset r) +
        10 ^ 4 * n ^ 3 * r * ∑ K ∈ G.cliqueFinset r, (#(K' ∩ K) : ℝ) +
        10 ^ 4 * n ^ 4 * ∑ K ∈ G.cliqueFinset r, ((#(K' ∩ K)).choose 2 : ℝ)) /
        k G part univ := by
    rw [← sum_div, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
      ← mul_sum]
    ring
  calc ∑ K ∈ G.cliqueFinset r, cliqueBound G part n K K'
      ≤ ∑ K ∈ G.cliqueFinset r, (10 ^ 3 * n ^ 2 * r ^ 2 + 10 ^ 4 * n ^ 3 * r *
        (#(K' ∩ K) : ℝ) + 10 ^ 4 * n ^ 4 * ((#(K' ∩ K)).choose 2 : ℝ)) / k G part univ :=
        sum_le_sum fun K _ => cliqueBound_le hk K K'
    _ = _ := hsplit
    _ ≤ (10 ^ 3 * n ^ 2 * r ^ 2 * k G part univ +
          10 ^ 4 * n ^ 3 * r * (r * (2 * (k G part univ / n))) +
          10 ^ 4 * n ^ 4 * (r ^ 2 * (k G part univ / n ^ 2))) / k G part univ := by
        rw [hC]
        gcongr
    _ = 31000 * n ^ 2 * r ^ 2 := by
        field_simp
        ring

/-! ### The two cases -/

theorem dense_zero_of_small {n : ℕ} (hD : Dense G part n (1 / (10 ^ 6 * (r : ℝ) ^ 3)))
    (hr : 1 ≤ r) (hsmall : n < 10 ^ 6 * r ^ 3) : Dense G part n 0 where
  partite := hD.partite
  card_part := hD.card_part
  δ_nonneg := le_rfl
  deg v j hj := by
    have h := hD.deg v j hj
    have hpos : (0 : ℝ) < 10 ^ 6 * (r : ℝ) ^ 3 :=
      mul_pos (by norm_num) (pow_pos (by exact_mod_cast hr) 3)
    have hlt : (n : ℝ) - 1 < #(nbrIn G part v j) := by
      have h1 : (n : ℝ) < 10 ^ 6 * (r : ℝ) ^ 3 := by exact_mod_cast hsmall
      have h2 : (n : ℝ) / (10 ^ 6 * (r : ℝ) ^ 3) < 1 := (div_lt_one hpos).2 h1
      calc (n : ℝ) - 1 < n - n / (10 ^ 6 * (r : ℝ) ^ 3) := by linarith
        _ = (1 - 1 / (10 ^ 6 * (r : ℝ) ^ 3)) * n := by ring
        _ ≤ _ := h
    have : n ≤ #(nbrIn G part v j) := by
      by_contra hc
      push Not at hc
      have h3 : ((#(nbrIn G part v j) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hc
      push_cast at h3
      linarith
    simp only [sub_zero, one_mul]
    exact_mod_cast this

/-- **Theorem 1.1, small case**: a complete `r`-partite graph. -/
theorem exists_fracDecomp_small (hr : 3 ≤ r) {n : ℕ}
    (hD : Dense G part n (1 / (10 ^ 6 * (r : ℝ) ^ 3))) (hsmall : n < 10 ^ 6 * r ^ 3) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ p q, G.Adj p q → load r G w p q = 1 := by
  have hD0 := dense_zero_of_small hD (by omega) hsmall
  refine ⟨fun _ => (n : ℝ) ^ 2 / k G part univ, fun _ => by positivity, fun p q hpq => ?_⟩
  have hn : 0 < n := hD0.pos p
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hk : (0 : ℝ) < k G part univ := by
    exact_mod_cast k_pos hD0 (by norm_num) hn univ
  have h33 := abs_zPair_sub_le hD0 hr (by simp) hn hpq
  simp only [mul_zero, zero_mul] at h33
  have hz : (zPair r G p q : ℝ) = k G part univ / n ^ 2 := by
    have := abs_nonpos_iff.1 h33
    linarith
  rw [load_const, hz]
  field_simp

set_option maxHeartbeats 4000000 in
/-- **Theorem 1.1, large case.** -/
theorem exists_fracDecomp_large (hr : 3 ≤ r) {n : ℕ}
    (hD : Dense G part n (1 / (10 ^ 6 * (r : ℝ) ^ 3))) (hdiv : Divisible G part)
    (hbig : 10 ^ 6 * r ^ 3 ≤ n) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ p q, G.Adj p q → load r G w p q = 1 := by
  have hG := hD.partite
  have h2 : 2 ≤ r := by omega
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = 1 / (10 ^ 6 * (r : ℝ) ^ 3) := ⟨_, rfl⟩
  rw [← hδ_def] at hD
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hδ0 : 0 ≤ δ := hD.δ_nonneg
  have hδr : δ * r = 1 / (10 ^ 6 * (r : ℝ) ^ 2) := by
    rw [hδ_def]
    field_simp
  have hδr_small : δ * r ≤ 1 / 900000 := by
    rw [hδr]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hδ_small : δ ≤ 1 / 2700000 := by
    have : δ * 3 ≤ δ * r := mul_le_mul_of_nonneg_left hr3 hδ0
    linarith
  have hn : 0 < n := lt_of_lt_of_le (by positivity) hbig
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hbigR : 10 ^ 6 * (r : ℝ) ^ 3 ≤ n := by exact_mod_cast hbig
  have hk : (0 : ℝ) < k G part univ := by
    exact_mod_cast k_pos hD (by linarith) hn univ
  have hk' : (k G part univ : ℝ) ≠ 0 := hk.ne'
  have hδ8 : δ * (8 * r) ≤ 1 := by nlinarith
  have hn2 : (0 : ℝ) < n ^ 2 := pow_pos hn' 2
  have hA0 : (0 : ℝ) ≤ k G part univ / n ^ 2 := div_nonneg hk.le hn2.le
  -- Lemma 3.3 in the form used below
  have h33 := fun p q (h : G.Adj p q) => abs_zPair_sub_le hD hr hδ8 hn h
  have hz_up : ∀ p q, G.Adj p q →
      (zPair r G p q : ℝ) ≤ (1 + 9 * (δ * r)) * (k G part univ / n ^ 2) := by
    intro p q h
    have := (abs_le.1 (h33 p q h)).2
    nlinarith
  have hz_lo : ∀ p q, G.Adj p q →
      (1 - 9 * (δ * r)) * (k G part univ / n ^ 2) ≤ (zPair r G p q : ℝ) := by
    intro p q h
    have := (abs_le.1 (h33 p q h)).1
    nlinarith
  have hz2 : ∀ x y, G.Adj x y → (zPair r G x y : ℝ) ≤ 2 * (k G part univ / n ^ 2) := by
    intro x y h
    have := hz_up x y h
    nlinarith
  have hv2 : ∀ x, (zVert r G x : ℝ) ≤ 2 * (k G part univ / n) := by
    intro x
    rw [← sum_zPair_nbrIn hG (oth_ne h2 (part x))]
    calc ∑ u ∈ nbrIn G part x (oth h2 (part x)), (zPair r G x u : ℝ)
        ≤ ∑ _u ∈ nbrIn G part x (oth h2 (part x)), 2 * (k G part univ / n ^ 2 : ℝ) :=
          sum_le_sum fun u hu => hz2 x u (by
            simp only [nbrIn, mem_filter, mem_univ, true_and] at hu
            exact hu.1)
      _ = #(nbrIn G part x (oth h2 (part x))) * (2 * (k G part univ / n ^ 2)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ n * (2 * (k G part univ / n ^ 2)) := by
          gcongr
          have := card_le_card (nbrIn_subset (G := G) (part := part) x (oth h2 (part x)))
          rw [hD.card_part] at this
          exact_mod_cast this
      _ = 2 * (k G part univ / n) := by
          field_simp
  -- the edges between two parts
  set i₀ : Fin r := ⟨0, by omega⟩ with hi₀
  set j₀ : Fin r := ⟨1, by omega⟩ with hj₀
  have hij₀ : i₀ ≠ j₀ := by simp [hi₀, hj₀, Fin.ext_iff]
  obtain ⟨E, hE_def⟩ : ∃ E : ℝ, E = eBetween G part i₀ j₀ := ⟨_, rfl⟩
  have hEsum : E = ∑ v ∈ P part i₀, (#(nbrIn G part v j₀) : ℝ) := by
    rw [hE_def, eBetween]
    push_cast
    rfl
  have hE_lo : (1 - δ) * n ^ 2 ≤ E := by
    rw [hEsum]
    calc (1 - δ) * (n : ℝ) ^ 2 = ∑ _v ∈ P part i₀, (1 - δ) * (n : ℝ) := by
          rw [sum_const, nsmul_eq_mul, hD.card_part]
          ring
      _ ≤ _ := sum_le_sum fun v hv => hD.deg v j₀ (by
          have : part v = i₀ := by simpa [P] using hv
          rw [this]
          exact hij₀.symm)
  have hE_up : E ≤ n ^ 2 := by
    rw [hEsum]
    calc ∑ v ∈ P part i₀, (#(nbrIn G part v j₀) : ℝ) ≤ ∑ _v ∈ P part i₀, (n : ℝ) :=
          sum_le_sum fun v _ => by
            have := card_le_card (nbrIn_subset (G := G) (part := part) v j₀)
            rw [hD.card_part] at this
            exact_mod_cast this
      _ = n ^ 2 := by
          rw [sum_const, nsmul_eq_mul, hD.card_part]
          ring
  have hE0 : 0 ≤ E := by nlinarith
  -- the initial weight and the corrections
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = E / k G part univ := ⟨_, rfl⟩
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = 10 ^ 5 * (r : ℝ) ^ 2 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM_def]; positivity
  have hMδr : M * (δ * r) = 1 / 10 := by
    rw [hM_def, hδr]
    field_simp
  have hMδ : M * δ ≤ 1 / 30 := by
    have : M * δ * r = 1 / 10 := by rw [mul_assoc, hMδr]
    have h3 : M * δ * 3 ≤ M * δ * r :=
      mul_le_mul_of_nonneg_left hr3 (mul_nonneg hM0.le hδ0)
    linarith
  let z : V → V → ℝ := fun p q => M * (c * zPair r G p q - 1)
  let zv : V → ℝ := fun v => M * (c * zVert r G v - #(nbrIn G part v (oth h2 (part v))))
  have hcorr : Corrections G part zv z := by
    refine ⟨fun p q => by simp only [z, zPair_comm], fun p q hpq => ?_, fun v i hi => ?_⟩
    · -- `|c·z_e − 1| ≤ 1/M`
      have hct : c * zPair r G p q = E * zPair r G p q / k G part univ := by
        rw [hc_def]
        ring
      have ht0 : (0 : ℝ) ≤ zPair r G p q := Nat.cast_nonneg _
      have hup : E * zPair r G p q ≤ (1 + 9 * (δ * r)) * k G part univ := by
        have := mul_le_mul hE_up (hz_up p q hpq) ht0 (by positivity)
        calc E * zPair r G p q ≤ n ^ 2 * ((1 + 9 * (δ * r)) * (k G part univ / n ^ 2)) :=
              this
          _ = (1 + 9 * (δ * r)) * k G part univ := by field_simp
      have hlo : (1 - δ) * (1 - 9 * (δ * r)) * k G part univ ≤ E * zPair r G p q := by
        have h9 : 0 ≤ 1 - 9 * (δ * r) := by linarith
        have := mul_le_mul hE_lo (hz_lo p q hpq) (mul_nonneg h9 hA0) hE0
        calc (1 - δ) * (1 - 9 * (δ * r)) * k G part univ
            = (1 - δ) * n ^ 2 * ((1 - 9 * (δ * r)) * (k G part univ / n ^ 2)) := by
              field_simp
          _ ≤ _ := this
      have hu_up : c * zPair r G p q - 1 ≤ 9 * (δ * r) := by
        rw [hct, sub_le_iff_le_add, div_le_iff₀ hk]
        linarith
      have hu_lo : -(δ + 9 * (δ * r)) ≤ c * zPair r G p q - 1 := by
        rw [hct, le_sub_iff_add_le, le_div_iff₀ hk]
        nlinarith [mul_nonneg hδ0 (mul_nonneg hδ0 hr0.le)]
      have a1 := mul_le_mul_of_nonneg_left hu_up hM0.le
      have a2 := mul_le_mul_of_nonneg_left hu_lo hM0.le
      simp only [z]
      rw [abs_le]
      constructor <;> nlinarith [a1, a2, hMδr, hMδ]
    · -- the vertex sums
      simp only [z, zv]
      rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_zPair_nbrIn hG hi, sum_const,
        nsmul_eq_mul, mul_one, hdiv v i (oth h2 (part v)) hi (oth_ne h2 (part v))]
  have hC : (#(G.cliqueFinset r) : ℝ) = k G part univ := by
    rw [k, cl_univ hG]
  have hzero : ∀ i, ∑ v ∈ P part i, zv v = 0 := by
    intro i
    have h1 : ∑ v ∈ P part i, (#(nbrIn G part v (oth h2 (part v))) : ℝ) = E := by
      rw [hE_def, ← eBetween_eq_eBetween hdiv (oth_ne h2 i).symm hij₀, eBetween]
      push_cast
      refine sum_congr rfl fun v hv => ?_
      have : part v = i := by simpa [P] using hv
      rw [this]
    have h2' : ∑ v ∈ P part i, (zVert r G v : ℝ) = k G part univ := by
      rw [← hC]
      exact_mod_cast sum_zVert_part hG i
    simp only [zv]
    rw [← mul_sum, sum_sub_distrib, ← mul_sum, h1, h2', hc_def, div_mul_cancel₀ _ hk', sub_self,
      mul_zero]
  -- Lemma 5.6 for every clique
  have hD16 : Dense G part n (1 / (16 * (r : ℝ) ^ 2)) := by
    refine hD.mono ?_
    rw [hδ_def, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hn16 : 16 * r ^ 2 ≤ n := by
    have : 16 * r ^ 2 ≤ 10 ^ 6 * r ^ 3 := by nlinarith
    omega
  have hφ : ∀ K ∈ G.cliqueFinset r, ∃ φ : Finset V → ℝ,
      (∀ p q, G.Adj p q → load r G φ p q = z p q) ∧
        ∀ K' ∈ G.cliqueFinset r, |φ K'| ≤ cliqueBound G part n K K' :=
    fun K hK => move_to_clique hD16 hr hn16 hcorr hzero hK
  choose! φ hφ1 hφ2 using hφ
  -- the decomposition
  refine ⟨fun K' => if K' ∈ G.cliqueFinset r then
      c - (∑ K ∈ G.cliqueFinset r, φ K K') / (M * k G part univ) else 0, fun K' => ?_,
    fun p q hpq => ?_⟩
  · dsimp only
    split_ifs with hK'
    · rw [sub_nonneg, div_le_iff₀ (mul_pos hM0 hk)]
      have hS : ∑ K ∈ G.cliqueFinset r, φ K K' ≤ 31000 * n ^ 2 * r ^ 2 :=
        calc ∑ K ∈ G.cliqueFinset r, φ K K' ≤ ∑ K ∈ G.cliqueFinset r, |φ K K'| :=
              sum_le_sum fun K _ => le_abs_self _
          _ ≤ ∑ K ∈ G.cliqueFinset r, cliqueBound G part n K K' :=
              sum_le_sum fun K hK => hφ2 K hK K' hK'
          _ ≤ _ := sum_cliqueBound_le hG hn hk hz2 hv2 hK'
      have hcMk : c * (M * k G part univ) = M * E := by
        rw [hc_def]
        field_simp
      rw [hcMk]
      have hME := mul_le_mul_of_nonneg_left hE_lo hM0.le
      have hMr : M * ((1 - δ) * n ^ 2) ≥ 31000 * n ^ 2 * r ^ 2 := by
        rw [hM_def]
        have : (1 - δ) ≥ 4 / 5 := by linarith
        nlinarith [pow_nonneg hn'.le 2, pow_nonneg hr0.le 2,
          mul_nonneg (pow_nonneg hn'.le 2) (pow_nonneg hr0.le 2)]
      linarith
    · exact le_rfl
  · unfold load
    have e1 : ∑ K' ∈ G.cliqueFinset r with p ∈ K' ∧ q ∈ K',
        (if K' ∈ G.cliqueFinset r then
          c - (∑ K ∈ G.cliqueFinset r, φ K K') / (M * k G part univ) else 0) =
        ∑ K' ∈ G.cliqueFinset r with p ∈ K' ∧ q ∈ K',
          (c - (∑ K ∈ G.cliqueFinset r, φ K K') / (M * k G part univ)) :=
      sum_congr rfl fun K' hK' => ite_eq_left (mem_filter.1 hK').1
    have e2 : ∑ K' ∈ G.cliqueFinset r with p ∈ K' ∧ q ∈ K', ∑ K ∈ G.cliqueFinset r, φ K K' =
        k G part univ * z p q := by
      rw [sum_comm, ← hC, ← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun K hK => hφ1 K hK p q hpq
    rw [e1, sum_sub_distrib, sum_const, ← sum_div, e2]
    simp only [z, nsmul_eq_mul]
    change (zPair r G p q : ℝ) * c - _ = 1
    field_simp
    ring

/-- **Theorem 1.1.** -/
theorem exists_fracDecomp (hr : 3 ≤ r) {n : ℕ}
    (hD : Dense G part n (1 / (10 ^ 6 * (r : ℝ) ^ 3))) (hdiv : Divisible G part) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ p q, G.Adj p q → load r G w p q = 1 := by
  rcases lt_or_ge n (10 ^ 6 * r ^ 3) with hsmall | hbig
  · exact exists_fracDecomp_small hr hD hsmall
  · exact exists_fracDecomp_large hr hD hdiv hbig

end Montgomery
