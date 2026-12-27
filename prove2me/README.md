# Fox ranks under iterated reduction

One **ResearchPaper** mission for [the article](https://github.com/jacobalansussman/matroid-fox-ranks/blob/23091c74a9735bd6cfede96c3389ddac7273c27d/paper/Fox-Ranks.pdf). This is an offline draft. No mission, proof or proposal has been sent to the platform.

## What the goals say

* **FoxRanks.candidate** asks for one common presentation and one simple connected rank-three matroid. The group is infinite and perfect, every exact finite-dimensional evaluation is trivial, and in each positive characteristic the dimension moved is at most a characteristic-dependent multiple of the rank error. The matroid admits all finite tensor depths. Approximation is equivalent to the existence of nontrivial irreducible tests of arbitrarily small relative error. When possible these tests can be made stable under every same-width change improving both inequalities. This is an open formalization of Theorem 1.1, parts 1 and 3.
* **FoxRanks.descent** proves the numerical induction behind part 2, including paid rank changes. Its tree constructors assume the local inequalities. Deriving the constructors from actual local rings, flags and block orbits is outside this target. The archived solution proves this conditional theorem.

The code uses left vector spaces over a division ring. Passing to the opposite ring recovers the right-space convention of the article, since the quantification runs over all division rings. In `inLimit`, ambient dimension and denominator are independent. The integer-rank axioms on all subsets of a finite set specify the matroid, and strict rank increase across proper partitions expresses connectedness. In `tests` the condition for every positive integer n is strict, n times the relator rank being less than the width. `tests R true` quantifies over every same-width, weakly improving tuple, including the input. It suffices to choose a least-width witness at a sufficiently small threshold as in Proposition 5.1. No theorem here asserts a uniform gap across characteristics or a counterexample to the unrestricted equality.

## Draft order and checks

1. Read `proposal.json`. Confirm the live mathematics fields and environment before staging. The platform assigns their identifiers. Field suggestions are group theory and combinatorics.
2. Use the definition bundle in `items/00-FoxRankData.json` first. The other nine files under `items/` are individual theorem drafts with that bundle as their only custom import. The single name-based `manifest.json` records the two goals and seven milestones. Map their names to server-assigned item IDs after staging. It is an ordering aid, not a request body.
3. The five targets `construction`, `compareRank`, `minimal`, `realization` and `candidate` are open. The remaining four targets have separately tested top-level `theorem solution` files. Their proof texts are also in `solutions.json`, keyed by filename. Treat statements and proof uploads as separate operations.
4. Before publication, audit the definitions and hypotheses against the paper. No blind independent read-back has been obtained. Recheck at the assigned Mathlib revision and present the editable draft to the captain. A public mission requires review.

Local verification used Lean 4.37.0 with cached [Mathlib b19a33d](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a). We compiled the common definition file, the four complete milestone proofs and five open statements. We also extracted the JSON statement bodies and compiled them together, then compiled each standalone proof against the imported definitions. A placeholder in an open statement is intentional. These checks do not establish acceptance by the live harness.

The accompanying offline ZIP additionally includes a Lake project, separate proof files and the source article. In that project run `lake update`, `lake exe cache get`, `lake build` and then `lake env lean proofs/fox.lean` for a standalone proof. Other standalone proofs must be compiled separately because each declares the name `solution`.

[Captain guide](https://prove2.me/tour/mission-captain) · [Proposal specification](https://prove2.me/references/mission_captain.md)
