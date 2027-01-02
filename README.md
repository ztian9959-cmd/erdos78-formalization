# Erdős Problem 78 · three Lean formalizations

This repository proves the Cohen (2015) and two Li (2023) explicit Ramsey graph variants of Erdős Problem 78 in Lean 4.36.0. The original conjecture asking for a logarithmic bound ($c \log n$) remains open.

[Mathematical guide](docs/blueprint.md) · [Challenge](Challenge.lean) · [Solution](Solution.lean) · [Pinned upstream statement](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/ErdosProblems/78.lean)

| Declaration in `Erdos78Formalization` | Forbidden homogeneous size | Size input | Proof |
| :--- | :--- | :--- | :--- |
| `cohen` | $\lceil 2^{(\log\log n)^C}\rceil$ | Unary | [cohenProof](Cohen/VerifyUpstream.lean) |
| `li_strongly_explicit` | $\lceil(\log n)^C\rceil$ | Binary | [strongProof](Li/Complete.lean) |
| `li` | $\lceil(\log n)^C\rceil$ | Unary | [ordinaryProof](Li/Complete.lean) |

Each theorem supplies a positive constant $C$ and a polynomial-time adjacency query, holding for all sufficiently large $n$, with only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Build and verify

With `elan` installed, run from the repository root (toolchain and upstream `formal-conjectures` revision are pinned in [lean-toolchain](lean-toolchain) and [lakefile.toml](lakefile.toml)):

```bash
# 1. Palomar source check (module headers, UTF-8, ≤ 10,000 lines/file)
python3 scripts/check-lean-sources.py

# 2. Build Challenge and Solution
lake exe cache get
lake build Challenge Solution

# 3. Local multi-kernel Comparator check (toolchain Lean kernel + nanoda_bin + con-ron)
./scripts/verify-comparator.sh
```

Note: `./scripts/verify-comparator.sh` runs a sandboxed local multi-kernel check (requiring Linux, `bubblewrap` (`bwrap`), and permission to create unprivileged user namespaces) using the `con-ron` binary bundled in `lean-toolchain`. Palomar's registry verification workflow uses a separately pinned `con-ron` release rather than the toolchain-bundled binary.

To inspect axioms directly in a separate Lean file (import `Solution` separately from `Challenge` since both declare the same names):

```lean
import Solution

#print axioms Erdos78Formalization.cohen
#print axioms Erdos78Formalization.li_strongly_explicit
#print axioms Erdos78Formalization.li
```

The optional [Overlap](Overlap/) modules and [concrete Cohen bounds](Cohen/Proofs/Mod2y140_Concrete.lean) are outside the default build.
