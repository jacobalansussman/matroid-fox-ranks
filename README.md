# Fox ranks under iterated reduction

**Jacob A. Sussman** · [Paper](paper/Fox-Ranks.pdf) · [pdfLaTeX source](paper/main.tex) · [Four formal statements](Challenge.lean) · [Proofs](Solution.lean)

How can we keep a bound when we repeatedly pass to smaller pieces of a matrix tuple? The paper tracks the cokernel dimension of a right Fox matrix. Across an invariant flag this dimension is at most the sum on the pieces, while the relator error dominates the sum on the pieces. Applying the moved-space comparison once at the root avoids a loss for every level.

For a constructed simple connected rank-three matroid, the approximation question reduces to nontrivial irreducible tuples with relative relator rank tending to zero. The paper proves a gap for each fixed positive characteristic. A sequence in characteristic zero or with unbounded positive characteristics remains possible. [Bérczi et al., Section 8, Question 5(c)](https://arxiv.org/abs/2507.10709v2) remains unresolved here.

## What Lean proves

The substantive Lean development is at the repository root. It uses Lean 4.37.1 and Std with no external dependencies. The mathematical article in this snapshot is the source for this partial formalization. The suffix identity is classical. The application of the numerical induction to the reduction argument is developed in the paper.

| Declaration in FoxRanks | Meaning | Source |
| --- | --- | --- |
| `fox` | The generator-difference row applied to a suffix column gives the word action minus the input. The inverse and additive laws are explicit. | Equation (4), one column |
| `propagate` | One bound passes through every finite reduction tree, charging a linear cost for each local change. | Lemma 4.1 |
| `descent` | A single comparison at the root converts the cokernel bound into a bound on the moved dimension. | Lemma 4.1 |
| `select` | A binary flag with positive cokernel and a rational threshold has a child with both properties, even at equality. | Selection step of Proposition 5.1 |

The constructors of `Tree` give the numerical premises. They stand for small-width, prime and orbit bounds, a split, a monotone reduction and a change costing rank. Variables `z, a, u, t` denote cokernel, total residual, moved dimension and cumulative cost. All are unnormalized. The Lean proofs do not construct the group, derive the local rank inequalities for matrices, or verify the matroid transfer. Those arguments appear in the paper, including both appendices.

## Reproduce the checks

From a trusted checkout with the pinned Lean toolchain and Python 3.9 or later, run

```sh
sh check.sh
python3 check-exports.py
python3 checks/check.py > actual.txt
diff -u checks/expected.txt actual.txt
```

The four intentional holes in `Challenge.lean` are independent statement targets. `Solution.lean` has complete proofs and does not import Challenge. `Audit.lean` lists the dependencies on axioms. The export script rebuilds, checks the kernel, compares both exports using con-ron in verified mode, then checks the solution with NanoDa, lean4lean and leanchecker-paranoid. See [the verification record](VERIFICATION.md).

On Linux with working user namespaces and bubblewrap, run `sh check.sh --comparator` for the sandboxed check. The Palomar project directory is the repository root with standard [configuration](comparator.json) and [metadata](formalization.yaml). The [research mission draft](prove2me/README.md) has a broader scope and separate open targets.

Build the article by running `pdflatex -no-shell-escape -halt-on-error main.tex` three times in `paper/`. The bibliography is included.

## Contributions and license

Jacob A. Sussman directed the investigation. OpenAI ChatGPT and Codex generated the mathematical arguments, text, Lean proofs and computational checks. This is a research draft awaiting independent mathematical review. The repository is released under the [Apache License 2.0](LICENSE).
