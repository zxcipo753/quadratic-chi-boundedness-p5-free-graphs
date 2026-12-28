# Coloring P₅-free graphs with at most ω² colors

[Qian Peng](https://orcid.org/0009-0009-2486-2485) and Peiwei Wu

[Manuscript v1.1.0](https://doi.org/10.5281/zenodo.25704293) · [Correspondence to Qian Peng](mailto:qianpeng@student.unimelb.edu.au) · [GitHub](https://github.com/zxcipo753/quadratic-chi-boundedness-p5-free-graphs)

Every finite simple graph $G$ with no induced five-vertex path satisfies
**$\chi(G)\leq\omega(G)^2$**. The exponent is sharp. For every real $d<2$
and every $K>0$, some nonempty finite $P_5$-free graph has
$\chi(G)>K\omega(G)^d$. The single vertex $K_1$ forces $c\geq 1$ in
$\chi\leq c\,\omega^2$ if the bound must hold for every graph in this
class. The optimal asymptotic leading constant as $\omega$ grows and
possible logarithmic refinements remain outside these claims.

## Relation to earlier bounds

Structural graph theorists studying $\chi$-bounded hereditary classes ask
how large the chromatic number can be at a given clique number. For graphs
with no induced $P_5$, [Gyárfás, Problem 2.7, p. 422](https://doi.org/10.4064/am-19-3-4-413-441)
asks for the order of growth of the smallest binding function.
[Scott, Seymour and Spirkl](https://doi.org/10.1007/s00493-023-00015-w)
gave $\chi\leq\omega^{\log_2\omega}$ for $\omega\geq3$.
[Nguyen, Theorem 1.3 and Section 10](https://arxiv.org/abs/2512.24907v4)
proved $\chi\leq\omega^d$ for some absolute $d$ without optimizing $d$.
The conjecture attributed to
[Choudum, Karthick and Shalu](https://doi.org/10.1002/jgt.20212)
asks for $\chi\leq c\,\omega^2$ with an absolute $c>0$.
`PFive.quadratic` gives $c=1$, and `PFive.sharp` rules out every
smaller power even with an arbitrary fixed positive multiplier.

For researchers working on multicoloring and modular decomposition, the
distinction between graph classes and demands matters.
[Chen, Wu and Xu, Conjecture 1.2 and Theorems 1.1–1.2](https://arxiv.org/abs/2612.22449v2)
state the conjecture above and prove $\chi\leq\omega^2$ and
$\chi_d\leq W(d)^2$ for graphs excluding **both** induced $P_5$ and $C_5$.
Here $d_v$ may be any nonnegative integer and
$W(d)=\max_{C\text{ clique}}\sum_{v\in C}\sqrt{d_v}$.
Theorem 1.1 below allows induced pentagons and prescribes lists. Its
constant-one bound applies to $d_v=b_v^2$, where $W(d)=\omega_b(G)$.
For instance, $C_5$ has $\chi=3$ and $\omega=2$ and is covered here.

## Prescribed lists

Give each vertex a nonnegative integer weight $b_v$. Write $b(C)$ for
the sum over a clique $C$ and $\omega_b(G)$ for the largest such sum.
Choose **any** clique $Q$ of maximum weight $\omega_b(G)$ and **any**
pairwise disjoint sets
$A_q$ of $b_q$ labels for $q\in Q$. Define

$$
S_v=\bigcup_{\substack{q\in Q\\qv\notin E(G)}} A_q .
$$

Theorem 1.1 (`PFive.integral`) assigns exactly $b_v^2$ distinct ordered
pairs from $S_v\times S_v$ to each vertex. Adjacent vertices receive disjoint
sets. Diagonal pairs are allowed. Each $q\in Q$ is its own nonneighbor and
uses all of $A_q\times A_q$. Labels assigned outside $Q$ are ignored.
All pairs lie in the square of the union of the clique labels, so
$\chi_{b^2}(G)\leq\omega_b(G)^2$. **Only these clique-derived tables are
prescribed.** Here $\chi_d$ is the minimum number of colors used for exact
demands $d_v$. A finite palette can be reduced to the union of the colors
used and relabeled by consecutive integers, as in `multi_le`.

The choice number can exceed $\omega^2$. Arbitrary lists of that size
need not admit a proper coloring.
For example, $K_{35,35}$ has $\omega=2$ and no induced $P_4$, hence
no induced $P_5$. Assign all 35 four-element subsets of seven colors
once on each side. Any three colors miss one list,
so each side needs at least four colors. Complete adjacency across the two
sides would require eight distinct colors. With unit weights and an edge
as $Q$, the theorem gives one diagonal pair per side. This example in
Section 1 uses the [Property B construction](https://doi.org/10.1002/jgt.22013)
and is outside the compared declarations.

`PFive.weighted` allows any *single common finite palette* of at least
$\omega_b(G)^2$ colors for the square demands. Unit weights give Corollary
1.2 (`PFive.quadratic`). Zero weights require empty color sets. The empty
clique participates in every clique maximum, and the graph with no vertices
has $\chi=\omega=0$. The predicate `Free` excludes four consecutive edges
with all six nonconsecutive pairs absent. `PFive.free_iff` proves the
equivalence with exclusion of an induced path on five distinct vertices,
even without assuming a finite vertex type.

## Statements and proofs

[PFiveChallenge.lean](PFiveChallenge.lean) states the 15 declarations in
[comparator.json](comparator.json). [PFiveSolution.lean](PFiveSolution.lean)
imports the proofs via [PFive.lean](PFive.lean). Both sides use the namespace
`PFive` and are compiled separately. The coloring proofs are in
[Main.lean](PFive/Main.lean).

The structural statements work on finite vertex sets in a simple graph.
For Lemmas 2.1 and 2.3 the graph is $P_5$-free and the owners belong to a
common clique, which need not maximize any weight. The row $B_i$ of a
first label $i$ consists of the vertices with $i\in S_v$, precisely the
nonneighbors of its owner in the current vertex set. Labels with the same
owner give the same row. A module is a set on which every outside vertex
has uniform adjacency. A *stop* is a nonempty module connected in both the
graph and its complement. A *first stop* is maximal by inclusion and can
be the entire set.

The support of a token is the set of vertices where it is available.
Write $S_D$ for the labels common to a nonempty set $D$ and $U(C)$ for
the labels present somewhere on $C$. The deficit of $D$ relative to $R$ is

$$
\delta(D,R)=\max_{\substack{C\subseteq D\\ C\text{ a clique}}}\bigl(b(C)-|U(C)\setminus R|\bigr).
$$

The residual $r(D)$ is $\delta(D,S_D)$. Natural subtraction truncates
negative differences at zero, which leaves the maximum unchanged because
the empty clique contributes zero.

| Paper | Declaration | What the statement gives |
| --- | --- | --- |
| Lemma 2.1 | [`row_modules`](PFive/Graph.lean) | Every component of the row intersection is a module in the first row. Interchanging owners gives the assertion in the other row. |
| Lemma 2.1 | [`row_restriction`](PFive/Sync.lean) | For every $H\subseteq B_i$, each component of $H\cap B_j$ is a module in $H$, where $B_i,B_j$ are the two rows. |
| Lemma 2.2 | [`tree`](PFive/Tree.lean) | At a nonsingleton (`1 < s.card`) the children partition the node into proper nonempty modules. At a prime step every proper nonempty module lies in a child. At a union or join a module meeting several children contains each one it meets. Singletons are leaves. |
| Lemma 2.3 | [`sync`](PFive/Sync.lean) | Given a stop $D$ in one row, it is a stop in another exactly when that row contains $D$. Given its nearest strictly containing stop $X$ in the first row, the same predecessor relation holds exactly in rows containing $X$. |
| Lemma 3.1 | [`tokens`](PFive/Tokens.lean) | If each component of each token support is a module and every clique meets at least its weight in distinct tokens, each first stop $D$ receives exactly $r(D)$ tokens covering all of $D$. Distinct first stops joined by an edge receive disjoint sets. |
| Lemma 4.1 | [`quotient_bound`](PFive/Quotient.lean) | Suppose the graph on $X$ and its complement are connected and each component of each label support in $X$ is a module there. Adjacent children can share only labels in $S_X$. The quotient with child weights $\delta(Y,S_X)$ has clique weight at most $r(X)$. |
| Lemma 5.1 | [`budget`](PFive/Numbers.lean) | For natural numbers with $x\le r$, $x\le a\le s$ and $r-x\le s-a$, we have $ar^2\le s(x^2+a(r-x))$. |
| Proof of Lemma 5.1 | [`budget_identity`](PFive/Numbers.lean) | With $x\le r$, $x\le a$ and $a+(r-x)\le s$, the exact excess is $x^2w+(a-x)^2(r-x)+a(r-x)w$, where $w=s-a-(r-x)$. These conditions are equivalent to the preceding ones. |

At a union the children are connected components. At a join they are
components in the complement. At a prime step they are the inclusion-maximal
proper nonempty modules. Two disjoint modules with a cross edge are
completely joined. The quotient uses these joins as edges. The structural
lemmas on the tree, tokens and quotient need no path exclusion of their own.
Both budget statements allow $s=0$. Pooling uses $s>0$ when canceling
the common factor.

### How the coloring proof works

[`weighted`](PFive/Main.lean) inducts on graph order, choosing a maximum
clique by weight and labeling each owner with its own block. It renames
the resulting pairs into the requested palette. `integral` applies the
same construction to the supplied clique and labels, using `weighted`
on smaller quotients. [`list_rows`](PFive/Lists.lean) establishes the
clique inequalities and row properties. The owner is isolated in its row,
so any nonsingleton stop there omits the owner and has fewer vertices
than the whole graph. [`allocate`](PFive/Tokens.lean) reuses tokens at unions
and uses [Hall's theorem](PFive/Cuts.lean) at joins to match copies of children
to common labels. Tokens are distinguished by identity even when their
supports coincide. [`start_rows`](PFive/Start.lean) delivers the pairs
with first coordinate $i$ and allocated second labels to first stops in row $i$.

[`pool`](PFive/Finish.lean) processes a largest active stop. A packet records
a stop, a group of first labels and the pairs delivered to it. Disjoint first
coordinates and the budget inequality let [`supply`](PFive/Packets.lean)
retain $r(D)^2$ pairs. At a nonsingleton, [`split_node`](PFive/Split.lean)
uses one coloring of the smaller quotient for all the rows at that stop.
[`deliver`](PFive/Delivery.lean) uses one injective renaming of the
placeholder square per child, together
with pairs using new second labels. [`advance`](PFive/Advance.lean) traces
possible uses of a pair back to the parent whenever its second label was
already common. This preserves separation on edges and strictly decreases
the family of subsets contained in active nodes. At singletons `finish`
extracts the color sets. An empty list forces zero weight by the singleton
clique inequality.

## Sharpness and probability

Lemma A.2 ([`avoidance`](PFive/Avoidance.lean)) takes an **`Experiment`**
as a hypothesis. This is a finitely additive probability interface for events
observable from groups of variables. It assumes normalization, observability
of the whole space, closure under differences, monotonicity in the group,
nonnegativity, finite additivity and independence for disjoint groups.
Only the family of events must be finite. If each event $A_i$ is observable
on its support, $0\le x_i<1$ and
$\Pr(A_i)\le x_i\prod_{j\sim i}(1-x_j)$, avoidance has positive probability.
Here neighbors are other indexed events with intersecting supports. The
proof inducts on finite subfamilies and uses independence from the joint
avoidance of the nonneighbors. For an empty family the probability is one.

Lemma A.3 ([`ramsey`](PFive/Ramsey.lean)) proves that for every integer $k\ge12$ and
$m=2^k$ there is a triangle-free graph on $m^2$ vertices with independence
number strictly below $256km$. [Local.lean](PFive/Local.lean) independently
proves the needed probability and independence facts for a finite Bernoulli
product by summing weights and flipping coordinates. Its specialized
avoidance proof (`Random.lll`) proceeds directly, without instantiating
`Experiment` or invoking `avoidance`. The edge probability is $1/(10m)$.
[Bounds.lean](PFive/Bounds.lean) supplies estimates for the triangle and
stable-set events.

In the complement, every stable set has size at most two. Each color therefore
covers at most two vertices. An induced five-vertex path would give a stable
triple at positions 1, 3 and 5, so the complement is $P_5$-free.
Proposition A.1 ([`sharp`](PFive/Sharp.lean)) chooses a sufficiently large
index and uses $\max(d,0)$ to include negative exponents. **Neither graph
existence theorem assumes a probability model or a Ramsey bound.**

## Sources and scope

The comparison covers the eleven numbered results of
[v1.1.0](https://doi.org/10.5281/zenodo.25704293), including the explicit
nonsingleton qualification in Lemma 2.2. Lemmas 2.1 and 5.1 each have
two entries, counting the remainder identity from the proof of Lemma 5.1.
`weighted` and `free_iff` are supplementary. The [original preprint](https://doi.org/10.5281/zenodo.25694271)
and [v1.0.1](https://doi.org/10.5281/zenodo.25695468) appeared as
*Sharp Quadratic Integral List-Coloring and χ(G) ≤ ω(G)² for All Finite
P₅-Free Graphs*. All three versions are dated 28 December 2026 and share
[one concept DOI](https://doi.org/10.5281/zenodo.25694270). This repository
retains the companion proof library distributed with v1.0.1 and v1.1.0
and adds the Challenge, Solution import and comparison configuration.

Outside the Lean statements are the $K_{35,35}$ list obstruction in Section 1,
the eleven-vertex worked example in Section 6, and the companion Python checks.
The unnumbered Section 7 deductions in v1.1.0 are also outside scope. These
include the extension to other label sets satisfying the clique and row
intersection conditions, the arbitrary-demand bounds $2W(d)^2$ and
$(40/21)W(d)^2$, the rounding inequality and optimality within the specified
fixed-coefficient rounding rule.

Wu and Peng ([v1.0.0](https://doi.org/10.5281/zenodo.25693308),
[v1.0.1](https://doi.org/10.5281/zenodo.25694498)) give a fractional coloring
of cost at most $\omega_b(G)^2$ for real nonnegative weights and square
demands. The present proof coordinates whole pairs across rows for integral
weights. It uses their row formulation and adapts their elementary Ramsey
argument. The corresponding lemmas are proved here. [formalization.yaml](formalization.yaml)
records the sources and their roles. Novelty and priority are unknown.

## Verification and authorship

The [toolchain](lean-toolchain) selects Lean 4.35.0. The [Lake configuration](lakefile.toml)
and [manifest](lake-manifest.json) pin Mathlib and its dependencies. The comparison permits only
`propext`, `Quot.sound` and `Classical.choice`. The statement file has
15 deliberate proof holes, one per selected theorem.

The project reports a **six-kernel Comparator PASS** on Colab on
2026-12-28 for commit `575406de6c792b96f9b92610139d47d6b04d2d58`.
The log lists the 15 theorems in both exports, records acceptance by Lean
paranoid, lean4lean, nanoda, con-leche, con-ron and Lean default, and ends
with exit code 0. The sandbox was disabled and Comparator warned that the
run was untrusted. The date and commit come from the project’s account
of the run. The log itself prints neither. This evidence applies to that
revision only. No Palomar verification, registration or independent human
review is claimed.

Qian Peng and Peiwei Wu conceived the research program, shaped the
mathematical framework and proof strategy, reviewed and revised the
manuscript and the Lean 4 formalization scope, and take responsibility
for the paper. Antigravity and Codex assisted with proof exploration,
Lean 4 formalization, verification scripting and manuscript drafting.
Codex also prepared the comparison files and checked the statements
against the manuscript and proof sources.

The Lean project is distributed under the [MIT License](LICENSE).

Copyright (c) 2026 Qian Peng and Peiwei Wu.
