/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import Montgomery.BlowUp

/-!
# Proofs of the statements in `MontgomeryChallenge.lean`

The definitions are copied verbatim from `MontgomeryChallenge.lean`; they agree definitionally with
the library definitions in the namespace `Montgomery` (`Montgomery/`). `theorem_1_1` is
`Montgomery.exists_fracDecomp` and `fracCliqueDecomp_of_minDegree` is
`Montgomery.exists_fracDecomp_of_minDegree`, both stated there with the clique loads
`Montgomery.load`; `isFracCliqueDecomp_of_load` translates.
-/

@[expose] public section

namespace Montgomery2016

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edges of `G` with both endpoints in the vertex set `t`. -/
def edgesIn (G : SimpleGraph V) [DecidableRel G.Adj] (t : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ t

/-- A fractional `K_r`-decomposition of `G`: nonnegative weights on vertex sets such that the
`r`-cliques through each edge have total weight one. -/
def IsFracCliqueDecomp (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (w : Finset V → ℝ) :
    Prop :=
  (∀ t, 0 ≤ w t) ∧ ∀ e ∈ G.edgeFinset, ∑ t ∈ G.cliqueFinset r with e ∈ edgesIn G t, w t = 1

/-- `G` is `r`-partite with parts `part ⁻¹' {i}`. -/
def IsPartite {r : ℕ} (G : SimpleGraph V) (part : V → Fin r) : Prop :=
  ∀ u v, G.Adj u v → part u ≠ part v

/-- The number of neighbours of `v` in part `i`. -/
def degTo {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin r) (v : V)
    (i : Fin r) : ℕ :=
  #{u | G.Adj v u ∧ part u = i}

/-- `K_r`-divisibility: every vertex has as many neighbours in each of the other parts. -/
def IsKrDivisible {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin r) : Prop :=
  ∀ v i j, i ≠ part v → j ≠ part v → degTo G part v i = degTo G part v j

/-- Loads one on every edge give a fractional decomposition. -/
theorem isFracCliqueDecomp_of_load {r : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Finset V → ℝ} (h0 : ∀ t, 0 ≤ w t)
    (h1 : ∀ p q, G.Adj p q → Montgomery.load r G w p q = 1) :
    IsFracCliqueDecomp G r w := by
  refine ⟨h0, fun e he => ?_⟩
  induction e using Sym2.ind with
  | h p q =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    rw [← h1 p q he]
    unfold Montgomery.load
    refine sum_congr ?_ fun _ _ => rfl
    ext t
    simp only [mem_filter, edgesIn, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
      SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    tauto

/-- **Theorem 1.1.** Let `r ≥ 3`. Every `K_r`-divisible `r`-partite graph whose parts have `n`
vertices each and in which every vertex has at least `(1 − 1/(10⁶r³))n` neighbours in every other
part has a fractional `K_r`-decomposition. -/
theorem theorem_1_1 (r n : ℕ) (hr : 3 ≤ r) (G : SimpleGraph V) [DecidableRel G.Adj]
    (part : V → Fin r) (hG : IsPartite G part) (hn : ∀ i, #{v | part v = i} = n)
    (hdiv : IsKrDivisible G part)
    (hdeg : ∀ v j, j ≠ part v → (1 - 1 / (10 ^ 6 * (r : ℝ) ^ 3)) * n ≤ degTo G part v j) :
    ∃ w, IsFracCliqueDecomp G r w := by
  have hD : Montgomery.Dense G part n (1 / (10 ^ 6 * (r : ℝ) ^ 3)) :=
    { partite := hG
      card_part := hn
      deg := hdeg
      δ_nonneg := by positivity }
  obtain ⟨w, h0, h1⟩ := Montgomery.exists_fracDecomp hr hD hdiv
  exact ⟨w, isFracCliqueDecomp_of_load h0 h1⟩

/-- **Non-partite consequence.** Let `r ≥ 3`. Every graph on `n` vertices with minimum degree at
least `(1 − 1/(10⁶r³))n` has a fractional `K_r`-decomposition. -/
theorem fracCliqueDecomp_of_minDegree (r : ℕ) (hr : 3 ≤ r) (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hdeg : ∀ v, (1 - 1 / (10 ^ 6 * (r : ℝ) ^ 3)) * Fintype.card V ≤ G.degree v) :
    ∃ w, IsFracCliqueDecomp G r w := by
  obtain ⟨w, h0, h1⟩ := Montgomery.exists_fracDecomp_of_minDegree hr G hdeg
  exact ⟨w, isFracCliqueDecomp_of_load h0 h1⟩

end Montgomery2016
