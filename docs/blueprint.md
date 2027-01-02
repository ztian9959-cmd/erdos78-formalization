# How the three Ramsey graph proofs fit together

[Solution](../Solution.lean) exports three theorems. Each rules out both a clique and an independent set of a specified size for all sufficiently large $n$. The useful intermediate object is a Boolean query on pairs of vertices. The proofs must control both its running time and the distribution of its answers.

## Li · from two colors to a graph

```mermaid
flowchart TD
  S["Leaves 01–10 · seeded extraction"] --> B["Balanced two-source oracle"]
  T["Leaves 11–15 · conversion"] --> B
  B --> P["Leaf 16 · pad the input"]
  P --> G["Leaf 17 · order the pair"]
  G --> L["Strong Li"]
  L --> U["Leaf 18 · read unary length"]
  U --> W["Ordinary Li"]
```

**1. Find both colors.** [The extractor reduction](../Li/OMAReductions/R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1.lean) combines a seeded non-malleable extractor with a conversion to a two-source oracle. For sufficiently large bit width $w$, take sets $A,B$ in $[0,2^w)$ of size at least $w^D$. For either color $c$, the oracle satisfies

$$
4\,|\{(x,y)\in A\times B:f(2^w,x,y)=c\}|\ \ge\ |A|\,|B|.
$$

For nonempty sets this guarantees at least one pair of each color. The quantitative margin also matters for the optional robustness result below.

**2. Remove the power-of-two restriction.** Put $w=\mathrm{Nat.size}(n)$. Then $n<2^w$, so all vertices fit. Eventually $w\le(\log n)^2$. Thus sets of size $r=\lceil(\log n)^{2D}\rceil$ meet the preceding threshold. [The padding reduction](../Li/OMAReductions/R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1.lean) uses [Leaf16](../Li/LiLeaves/Leaf16.lean) to preserve polynomial time.

**3. Enforce the direction of each query.** Sort a candidate homogeneous set of size $2r$ and split it into two consecutive halves. Every pair crossing from the first half to the second has $x<y$. The query returns false when the order is reversed, so the graph edge on such a pair is determined by the forward color alone. A false pair rules out a clique. A true pair rules out an independent set. [The graph reduction](../Li/OMAReductions/R_Erdos78_erdos_78_variants_li_strongly_explicit_R1.lean) absorbs the factor two into exponent $2D+1$ for sufficiently large $n$. [Leaf17](../Li/LiLeaves/Leaf17.lean) supplies the running-time bound.

**4. Change the input encoding.** [Leaf18](../Li/LiLeaves/Leaf18.lean) computes the length of a Boolean list in polynomial time. For a list of $n$ copies of true this recovers $n$ exactly. [Reduction R4](../Li/OMAReductions/R_Erdos78_erdos_78_variants_li_R4.lean) therefore keeps the same graph and exponent. [Complete](../Li/Complete.lean) shows the strong proof passed directly to R4.

## Cohen · from RAM preparation through `cohen49` to the Ramsey graph

```mermaid
flowchart TD
  P["Mod2y135 · guvParams135_spec"] --> F["Mod2y136 · clock136 / cohen136"]
  F --> B["Mod2y129 · cohen129"]
  B --> R["Mod2y128 · cohen128"]
  R --> C["Mod2y49 · cohen49 (C = 140)"]
  C --> TM["AG_RAMToTM2 · ramProg_to_isPolyTime"]
  C --> D["AG_ExplicitColor · explicitAdj_instances"]
  D --> G["Mod2y36_Graph · rectangle_to_graph"]
```

**1. Prepare the bounded RAM program.** For the exported upstream theorem, [VerifyUpstream](../Cohen/VerifyUpstream.lean) asks Lean to infer the target type from `Erdos78.erdos_78.variants.cohen` and applies `cohen136`. [guvParams135_spec](../Cohen/Proofs/Mod2y135_GUVParams.lean) supplies the GUV parameter-initialization RAM program, and [clock136](../Cohen/Proofs/Mod2y136_FinishPrep.lean) converts its execution bound into a polynomial in the encoded input length. With 242 registers, `cohen136` invokes [cohen129](../Cohen/Proofs/Mod2y129_Bridge.lean) and [cohen128](../Cohen/Proofs/Mod2y128_Frontend.lean), reducing both obligations (total bounded RAM execution and ordered-pair agreement with `explicitAdjCore`) to [cohen49](../Cohen/Proofs/Mod2y49_RAM.lean).

**2. Polynomial-time adjacency via bounded RAM-to-TM2 simulation.** Inside [Mod2y49_RAM](../Cohen/Proofs/Mod2y49_RAM.lean), `cohen49` sets the adjacency query to `adj := out49 R prog pF pB`, which executes `evalRAMB` with polynomial fuel `pF.eval L` and polynomial register bound `pB.eval L` (in the encoded input length `L`) and outputs `decide (rs.getD 0 0 ≠ 0)`. From totality and the register bound, [ramProg_to_isPolyTime](../Cohen/Proofs/AG_RAMToTM2.lean) simulates the bounded RAM execution on a polynomial-time `TM2` Turing machine, establishing `IsPolyTime adj`.

**3. Identifying the RAM graph with the disperser graph.** Combining [explicitAdj_instances](../Cohen/Proofs/AG_ExplicitColor.lean) with the frontend correctness hypothesis, for all sufficiently large $N$ and distinct $x, y \in \mathrm{Fin}\,N$, `out49` evaluates to `explicitAdjCore N x.val y.val` when $x < y$ and `false` otherwise. Because `explicitAdjCore` is symmetric on $\mathrm{Fin}\,N$ and `SimpleGraph.fromRel` symmetrizes the adjacency relation for $x \neq y$, `cohen49` proves by graph extensionality (`ext x y`) that `SimpleGraph.fromRel (adj ...)` is equal to `SimpleGraph.fromRel (explicitAdj ...)`, the graph defined by the two-source disperser construction.

**4. Excluding cliques and independent sets via ordered rectangles.** [rectangle_to_graph](../Cohen/Proofs/Mod2y36_Graph.lean) takes any candidate vertex subset $s \subseteq \mathrm{Fin}\,N$ of size $m$ and splits it via `ordered_rectangle` into two subsets $A, B \subseteq s$ of sizes $a, b$ ($a + b \le m$) such that $x < y$ for every $x \in A$ and $y \in B$. Applying the two-source disperser property to the embedded images of $A$ and $B$ guarantees that for each color $c \in \{\mathrm{false}, \mathrm{true}\}$ there exist $x \in A, y \in B$ with $x < y$ and edge color $c$. A `false` pair rules out an $m$-clique (`G.CliqueFree m`); a `true` pair rules out an $m$-independent set (`Gᶜ.CliqueFree m`).

**5. Exponent witness `140` and optional concrete bounds.** The exported route through `cohen49` already supplies **`140`** as the witness for the existential exponent `∃ C > 0` (`refine ⟨140, by norm_num, ...⟩`). Separately, the optional concrete module [Mod2y140_Concrete](../Cohen/Proofs/Mod2y140_Concrete.lean) (built on [exponent140](../Cohen/Proofs/Mod2y138_Exponent140.lean), [Mod2y139_FuelBound](../Cohen/Proofs/Mod2y139_FuelBound.lean), and the [local statement definitions](../Cohen/Proofs/Mod2y137_Cohen.lean)) exposes that exponent explicitly in `concrete140`, bounding the forbidden homogeneous size by $\lceil 2^{(\log\log n)^{140}}\rceil$, and proves in `concreteFuel140` the numerical RAM clock bound $252688(L+1)^6$ for encoded input length $L$. Here `140` is the Ramsey graph exponent and `6` is the RAM clock polynomial degree.

## Optional extension · why overlap helps

Use $r=w^D$ here. Take the first and last $r$ vertices of a sorted set of size $r+m$, where $m\le r$. The two windows share $q=r-m$ vertices. At most $q(q+1)/2$ pairs lie on or below the diagonal. After discarding them, [mass](../Overlap/Overlap.lean) gives at least $r^2/4-q(q+1)/2$ forward hits of each color.

For $m=\lceil r/3\rceil$ and $r\ge25$, this lower bound exceeds $r^2/72$. Indeed $q\le 2r/3$ gives a margin of at least $r(r-24)/72$ above the edit budget. Thus each color survives when at most $r^2/72$ forward answers change on **each** candidate subset. [Robust](../Overlap/Robust.lean) expresses this local condition. The three upstream theorems do not use it.
