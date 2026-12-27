# Verification record

## Lean project

Lean 4.37.1 with Std. The local build and fresh kernel replay succeeded. The project uses a separate statement module with four intentional holes. The solution contains no holes. All four target names are listed in comparator.json.

| Test | Result |
|---|---|
| `lake build` and `lake env leanchecker --fresh Solution` | Passed |
| `#print axioms FoxRanks.fox` | propext |
| `#print axioms` for propagate, descent and select | propext, Classical.choice, Quot.sound |
| con-ron with `--verified --compare` | All four targets justified |
| NanoDa with a hard error for unpermitted axioms | Passed |
| lean4lean on the solution export | Passed |
| leanchecker-paranoid on the solution export | Passed |

Run `python3 check-exports.py` to reproduce. The script prints source hashes and checks the two exports in a temporary directory. The local machine used macOS. Sandboxed Lake Comparator requires Linux namespaces. For any hosted result see the [checks on the specific commit](https://github.com/jacobalansussman/matroid-fox-ranks/actions). None of these local results constitute registration.

## Finite examples

On the perfect triangle presentation with relations of orders 2, 3 and 5 and a redundant inverse relation, the script enumerated 36 ordered pairs in GL(2,2), 2,304 in GL(2,3) and 28,224 in GL(3,2). The counts of positive Fox cokernel were 8, 261 and 3,584. This is a test of the general identities on a different presentation. It supplies no estimate on the infinite group in the paper.

The script additionally checks 120 extensions and perturbations, ten unitriangular depths, 60 permutations of blocks and 30 rational reductions. Compare its deterministic output to [expected.txt](checks/expected.txt). It uses Python integer and fraction arithmetic.

## What remains open

The group construction, the transfer between equation systems and matroids, and their applications have not been formalized here. The current result is compatible both with successful approximation and with a positive uniform gap in the remaining class of tuples. Independent mathematical and bibliographic review is still needed.
