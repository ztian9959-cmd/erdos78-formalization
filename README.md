# Erdős Problem 78 — Lean 4 Formalization (Cohen & Li Variants)

Machine-checked Lean 4.33.1 formalizations of three solved variants of Erdős Problem 78
against `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`:

| Variant | Upstream Target (`FormalConjectures/ErdosProblems/78.lean`) | Entrypoint | Axioms |
| :--- | :--- | :--- | :--- |
| **Cohen (2015)** | `Erdos78.erdos_78.variants.cohen` | `Cohen/VerifyUpstream.lean` (`Audit78.cohenProof`) + `Cohen/Proofs/Mod2y137_Cohen.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| **Li Strongly Explicit (2023)** | `Erdos78.erdos_78.variants.li_strongly_explicit` | `Li/Complete.lean` (`Audit78.strongProof`) | `propext`, `Classical.choice`, `Quot.sound` |
| **Li Weakly Explicit (2023)** | `Erdos78.erdos_78.variants.li` | `Li/Complete.lean` (`Audit78.ordinaryProof`) | `propext`, `Classical.choice`, `Quot.sound` |

> **Scope note:** All three results are polylogarithmic / super-polylogarithmic explicit Ramsey graph constructions (`[Co15]`, `[Li23b]`). The main open conjecture `Erdos78.erdos_78` ($c \log n$) remains open.

## Repository Structure

- `Cohen/` — 207 audited Lean modules for the Cohen variant (including concrete exponent `140` in `Mod2y140_Concrete.lean` and bounded RAM clock bound in `Mod2y139_FuelBound.lean`), plus `VerifyUpstream.lean` proving `type_of% @Erdos78.erdos_78.variants.cohen`.
- `Li/` — 12 reductions + 18 leaf proofs closing both `li_strongly_explicit` and `li` via `Complete.lean` (with deterministic `maxHeartbeats 800000` on `Leaf07`), plus `replay_li.py` for clean from-source rebuild.
- `Overlap/` — Follow-up robustness / overlap obstruction lemmas (`Overlap78`) built on top of the verified Li assembly.

## Verification

```bash
# Fast structural & integrity check (LF line endings, file counts, no sorry)
python3 verify.py

# Full Li replay against a built formal-conjectures checkout (Lean 4.33.1)
cd Li && python3 replay_li.py /path/to/formal-conjectures

# Full Cohen build via Lake
lake exe cache get
lake build
```
