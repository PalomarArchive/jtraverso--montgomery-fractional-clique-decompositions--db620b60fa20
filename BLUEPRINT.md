# Blueprint: Montgomery, fractional K_r-decompositions of dense partite graphs

Source: R. Montgomery, arXiv:1603.01039 (29 pp., v1 3 Mar 2016). Target: Theorem 1.1 and the
non-partite consequence (r-fold blow-up, introduction p. 3). Theorem 1.2 (integral) is out of scope:
it needs BKLOT for general r.

## Setting and representation

* `part : V → Fin r`, `IsPartite`, parts `P i = {v | part v = i}` with `#P i = n`,
  `δ̂`-hypothesis `(1 - δ) n ≤ degTo v j` for `j ≠ part v`.
* `𝒦 = G.cliqueFinset r`. In an r-partite graph every `K ∈ 𝒦` meets every part in exactly one
  vertex (`part` is injective on a clique, `#K = r = #Fin r`).
* `cl I` (I : Finset (Fin r)): cliques of size `#I` whose image under `part` is `I`; `k I = #cl I`.
  `k univ = #𝒦`.
* Weightings are functions `ψ : Finset V → ℝ`; only values on `𝒦` matter.
  `load ψ p q = ∑ K ∈ 𝒦 with p ∈ K ∧ q ∈ K, ψ K`, `vload ψ p = ∑ K ∈ 𝒦 with p ∈ K, ψ K`,
  `total ψ = ∑ K ∈ 𝒦, ψ K` (zero-sum: `total ψ = 0`). All three are linear in `ψ`.
* Vertex identity: for `i ≠ part p`, `∑ q ∈ P i ∩ N(p), load ψ p q = vload ψ p` (each clique
  through `p` has exactly one vertex in `P i`, adjacent to `p`).
* **Gadgets as explicit combinations.** Instead of the paper's `ψ(K) = α_K φ(K)/|ℋ|`, a gadget is
  `ψ = (1/|ℋ|) ∑_{A ∈ ℋ} ψ_A` with `ψ_A = ∑_T c_T • Pi.single T 1` over a few explicit cliques.
  `load (Pi.single T 1) p q = [T ∈ 𝒦 ∧ p ∈ T ∧ q ∈ T]`, so loads are pure membership counts and the
  cancellation arguments do not use adjacency.

## §3 Counting cliques

* **Prop 3.2** (`δ ≤ 1/(2r)`): `k I / n ≤ k (I.erase i) ≤ (1 + 2δr) k I / n` for `i ∈ I`.
  Proof: each `K ∈ cl (I.erase i)` extends by between `(1 - #(I.erase i) δ) n` and `n` vertices of
  `P i`; each `K ∈ cl I` restricts to one clique of `cl (I.erase i)` (double counting).
  Also: cliques of `cl I` through a fixed `z` (part `i ∈ I`) inject into `cl (I.erase i)`.
* **Lemma 3.3** (`δ ≤ 1/(8r)`): `|z_e - k/n²| ≤ 9δr k/n²`, `z_e = #{K ∈ 𝒦 | e ⊆ K}`.

## §4 Gadgets

* **Lemma 4.2** (`n ≥ 8r²`, `δ = 1/(8r²)`): `v ≠ v'` in `P j`, `u i ∈ P i ∩ N(v) ∩ N(v')`
  (`i ≠ j`). `ℋ` = cliques `A ∈ cl (univ.erase j)` with `A ⊆ N(v) ∩ N(v')` and `a ~ u i` for
  `a ∈ A`, `i ≠ part a`. With `A_i^x = (A.erase a_i) ∪ {u_i, x}`, `A^x = insert x A`:
  `ψ_A = ∑_i (δ_{A_i^v} − δ_{A_i^{v'}}) − (r − 2)(δ_{A^v} − δ_{A^{v'}})`.
  Load: `[{p,q} = {v,u_i}] − [{p,q} = {v',u_i}]` (cases: `v u_i`; `v a_i` gets `(r−2) − (r−2)`;
  pairs avoiding `v, v'` cancel in pairs). Zero-sum (each `ψ_A` has total 0).
  Bound: `|ψ K| ≤ 2n²/k` if `|K ∩ U| = 1`, `|K ∩ {v,v'}| = 1`; `≤ 2rn/k` if `K ∩ U = ∅`,
  `|K ∩ {v,v'}| = 1`; else `0`. Counting: `K = A_i^x` determines `A` up to `a_i` (≤ n choices),
  `K = A^x` determines `A`. `|ℋ| ≥ k(univ.erase j)/2 ≥ k/(2n)`: bad vertices
  `≤ (r+1)(r−1)n/(8r²)`, each in `≤ 2 k(univ.erase j)/n` cliques of `cl (univ.erase j)`.
* **Lemma 4.3** (`n ≥ 16r`, `δ = 1/(16r)`): `v ≠ v'` in `P i`, `u₁ ≠ u₂` in `P j`, all four edges.
  `ℋ` = cliques `A ∈ cl ((univ.erase i).erase j)` inside the common neighbourhood of the four.
  `ψ_A = δ_{A∪{v,u₁}} + δ_{A∪{v',u₂}} − δ_{A∪{v,u₂}} − δ_{A∪{v',u₁}}`.
  Load `[pq ∈ {vu₁, v'u₂}] − [pq ∈ {vu₂, v'u₁}]`; bound `2n²/k` if `|K ∩ {v,v',u₁,u₂}| = 2`, else 0;
  `|ℋ| ≥ k/(2n²)`.
* **Lemma 4.4** (pure real combinatorics, induction on the number of nonzero `z_{vu}`): decomposition
  of `z : N(v) → ℝ` with equal part sums into lists `𝒜` of transversals with sign-consistent
  coefficients and `ℬ` of positive transfers `u₁ → u₂` inside a part. State it with (5.1):
  `|z u| = ∑ |a| [u ∈ A] + ∑ |b| |[u = u₁] − [u = u₂]|`.

## §5 Moving weight

* **Def 5.1** `j`-neighbour-rich `W ⊆ P j`: for every `X ⊆ Vᶜ \ P j`, `#X ≤ r`,
  `#(W ∩ ⋂_{x ∈ X} N x) ≥ #W / 2`.
* **Lemma 5.2** (A1–A4), **Lemma 5.3** (E1–E3, Claims 5.4–5.5), **Lemma 5.6** (H1–H2): as in the
  paper, with the same constants (the final inequality `∑_K |ψ_K(K')| ≤ 4n²/5 ≤ e(G)/C(r,2)` has
  only a factor 5/4 of slack, so intermediate constants are kept).

## Theorem 1.1

* `n < 10⁶r³`: the hypothesis forces `degTo v j = n` (complete r-partite); weight `1/n^(r−2)`.
* Otherwise: initial weight `c = e(G)/(C(r,2) k)`; corrections `z_e = z_e^cl c − 1` with
  `|z_e| ≤ 1/(10⁵ r²)` (Lemma 3.3 and `n² C(r,2)(1 − δ) ≤ e(G) ≤ n² C(r,2)`); divisibility gives
  (5.26) and equal edge counts between parts, so `∑_{v ∈ P i} z_v = 0`. For each `K ∈ 𝒦`, Lemma 5.6
  (scaled by `10⁵ r²`) gives `ψ_K` with (5.31); `w K' = (c·... − ∑_K ψ_K K')/k ≥ 0` by the overlap
  counts (Prop 3.2) and `n ≥ 10⁶ r³`.

## Corollary (non-partite)

Blow-up `Ĝ` on `V × Fin r`: `(x,i) ~ (y,j) ↔ i ≠ j ∧ x ~ y`. `Ĝ` is `K_r`-divisible, parts of size
`n`, `δ̂(Ĝ) = δ(G)`. From a decomposition `ω̂` of `Ĝ`:
`ω K = (∑_{transversal lifts K̂ of K} ω̂ K̂) / (r(r−1))`; the r(r−1) lifts of an edge `xy` give load 1.

## Modules (planned)

`Basic` (setting, loads, transversality), `Counting` (§3), `Gadgets` (4.2, 4.3), `Split` (4.4),
`Move` (5.2), `MoveAll` (5.3), `Clique` (5.6), `Main` (Theorem 1.1), `BlowUp` (corollary).
