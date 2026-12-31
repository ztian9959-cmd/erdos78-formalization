# Erdős Problem 78 — Lean 4 Formalization (Cohen & Li Variants)

Machine-checked **Lean 4.36.0** formalizations of all three solved explicit Ramsey graph
variants of Erdős Problem 78 against `google-deepmind/formal-conjectures` commit
`384a0d0e79b08027ae992a3feda8fa75c794806a`, packaged for **Palomar Registry** verification:

| Variant | `Challenge.lean` / `Solution.lean` Declaration | Upstream Target (`FormalConjectures/ErdosProblems/78.lean`) | Axioms |
| :--- | :--- | :--- | :--- |
| **Cohen (2015)** | `Erdos78Formalization.cohen` | `Erdos78.erdos_78.variants.cohen` | `propext`, `Classical.choice`, `Quot.sound` |
| **Li Weakly Explicit (2023)** | `Erdos78Formalization.li` | `Erdos78.erdos_78.variants.li` | `propext`, `Classical.choice`, `Quot.sound` |
| **Li Strongly Explicit (2023)** | `Erdos78Formalization.li_strongly_explicit` | `Erdos78.erdos_78.variants.li_strongly_explicit` | `propext`, `Classical.choice`, `Quot.sound` |

> **Scope note:** All three results are polylogarithmic / super-polylogarithmic explicit Ramsey graph constructions (`[Co15]`, `[Li23b]`). The main open conjecture `Erdos78.erdos_78` ($c \log n$) remains open.

## Repository Structure

- `Challenge.lean` — Minimal trusted statement surface (aligned definitionally with `FormalConjectures/ErdosProblems/78.lean`).
- `Solution.lean` — Proved counterparts discharging all three theorems via `VerifyUpstream` (`Audit78.cohenProof`) and `Li.Complete` (`Audit78.ordinaryProof`, `Audit78.strongProof`).
- `comparator.json` & `formalization.yaml` — Palomar Registry Comparator configuration and v0.4 metadata.
- `Cohen/` — 207 audited Lean modules + `VerifyUpstream.lean` for the Cohen (2015) construction.
- `Li/` — 12 reductions (`Li/OMAReductions/`) + 21 leaf modules (`Li/LiLeaves/`, all ≤ 10,000 lines) + `Li/Complete.lean` for both Li (2023) constructions.
- `Overlap/` — Follow-up robustness / overlap obstruction lemmas (`Overlap78`).

## Verification

```bash
# 1. Palomar source compliance check (module headers, UTF-8, ≤ 10,000 lines/file)
python3 scripts/check-lean-sources.py

# 2. Standard Lake build (fetches Mathlib cache and builds Challenge & Solution)
lake exe cache get
lake build

# 3. Full Palomar multi-kernel Comparator check (Lean kernel + nanoda_bin + con-ron)
./scripts/verify-comparator.sh
```
