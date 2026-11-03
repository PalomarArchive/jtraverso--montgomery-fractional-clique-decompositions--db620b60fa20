/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Fractional clique decompositions of dense partite graphs (Montgomery)

R. Montgomery, *Fractional clique decompositions of dense partite graphs*, arXiv:1603.01039.

An `r`-partite graph is a simple graph `G` on a finite type `V` together with `part : V → Fin r`
such that adjacent vertices lie in different parts; it is balanced with parts of size `n` when every
part has `n` vertices. `G` is `K_r`-divisible when every vertex has as many neighbours in each of
the other parts, and `δ̂(G)` is the least number of neighbours a vertex has in another part. A
fractional `K_r`-decomposition is a family of nonnegative weights on the `r`-cliques of `G` such
that the cliques through each edge have total weight one.

Statements, in the namespace `Montgomery2016`:

* `theorem_1_1`: for `r ≥ 3`, every balanced `K_r`-divisible `r`-partite graph with parts of size
  `n` and `δ̂(G) ≥ (1 − 1/(10⁶r³))n` has a fractional `K_r`-decomposition (Theorem 1.1);
* `fracCliqueDecomp_of_minDegree`: for `r ≥ 3`, every graph on `n` vertices with minimum degree at
  least `(1 − 1/(10⁶r³))n` has a fractional `K_r`-decomposition (the non-partite consequence noted
  in the introduction, through the `r`-fold blow-up).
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

/-- **Theorem 1.1.** Let `r ≥ 3`. Every `K_r`-divisible `r`-partite graph whose parts have `n`
vertices each and in which every vertex has at least `(1 − 1/(10⁶r³))n` neighbours in every other
part has a fractional `K_r`-decomposition. -/
theorem theorem_1_1 (r n : ℕ) (hr : 3 ≤ r) (G : SimpleGraph V) [DecidableRel G.Adj]
    (part : V → Fin r) (hG : IsPartite G part) (hn : ∀ i, #{v | part v = i} = n)
    (hdiv : IsKrDivisible G part)
    (hdeg : ∀ v j, j ≠ part v → (1 - 1 / (10 ^ 6 * (r : ℝ) ^ 3)) * n ≤ degTo G part v j) :
    ∃ w, IsFracCliqueDecomp G r w := by
  sorry

/-- **Non-partite consequence.** Let `r ≥ 3`. Every graph on `n` vertices with minimum degree at
least `(1 − 1/(10⁶r³))n` has a fractional `K_r`-decomposition. -/
theorem fracCliqueDecomp_of_minDegree (r : ℕ) (hr : 3 ≤ r) (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hdeg : ∀ v, (1 - 1 / (10 ^ 6 * (r : ℝ) ^ 3)) * Fintype.card V ≤ G.degree v) :
    ∃ w, IsFracCliqueDecomp G r w := by
  sorry

end Montgomery2016
