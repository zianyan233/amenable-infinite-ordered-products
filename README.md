# Infinite ordered products in amenable groups

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25554445.svg)](https://doi.org/10.5281/zenodo.25554445)

**Partial results on JAMS Question 8.6** · Yuanhongde Wang · 15 December 2026

[Research note](paper/main.pdf) · [TeX](paper/main.tex) · [Target](TARGET.md) · [Status and open steps](STATUS.md) · [Audit](REVIEW.md)

Kra, Moreira, Richter and Robertson [ask in §8.3](https://par.nsf.gov/servlets/purl/10501685#page=43) whether every set $A$ of positive upper density along a two-sided Følner sequence in a countably infinite amenable group contains $B_1\cdots B_k$ with all factors infinite. The order of multiplication is fixed and every choice of one element per factor must work.

| Scope | Sufficient condition proved in the draft |
| --- | --- |
| Three factors | Positive density and a finite-index subgroup with only countably many finite-dimensional irreducible unitary representations up to equivalence |
| All $k\ge2$ | Upper density greater than $\sqrt{1-2/k!}$, or a compact conditional density exceeding that threshold on a set of positive Haar measure |
| All finite orders | Open returns to a compact distal action up to mean-zero deletions, or the invariant distal subsystem condition of Corollary 5.2 |

The three-factor result includes finitely generated amenable torsion groups and $\bigoplus_{n\ge1}A_5$. The latter has arbitrarily large nonabelian finite quotients and no finite-index minimally almost periodic subgroup.

## Main arguments

Section 2 constructs a common law for arrays indexed by orders of taking limits. Section 3 pairs orders that differ in the first two letters. Section 4 retains compact coordinates through three simultaneous trials. Section 5 tests several proposed obstructions and gives the ultrafilter argument. The quadratic example on page 12 shows exactly where the proof breaks down without the countability assumption.

## Reproduction

Run from the repository root with Python 3.10 or newer, Lean 4.33.1, Mathlib, util-linux and a TeX installation.

```sh
./verification/run.sh
./lean/verify.sh
(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

* [Verification](verification/run.sh) runs [order and extraction checks](verification/verify.py) and [quotient and phase tests](verification/obstructions.py) with integer and rational arithmetic. [Run log](verify.log)
* [Lean source](lean/Rectangle.lean) verifies infinite extraction from finite extension tests and the last matching implication of §4.5. Both theorems report only `propext`, `Classical.choice` and `Quot.sound`. [Build log](lean/build.log)

This AI-assisted research draft has had an internal audit. The main analytic constructions are proved in the note and have not been independently certified. The full problem remains unresolved here.
