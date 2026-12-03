# HypercubeC4 lower record V009

This record raises the SqueezeBench lower bound in dimension nine from 1504 to
1532 by formalizing Bil812's published witness.

The public edge list was checked independently before encoding. It contains
1532 distinct hypercube edges with endpoints in `[0, 512)`. Exhaustive enumeration
of all 4608 two-dimensional faces found 784 faces with one selected edge and
3824 faces with three selected edges. The Python check also confirmed that the
nine endpoint masks have 3064 set bits in total.

`Proof.lean` uses the V008 bitmask lemmas. Lean checks that flipping a coordinate
preserves its edge mask, that the intersection representing four present edges
is empty for each pair of coordinates, and that mask popcounts sum to twice the
edge count. The edge count is derived for an arbitrary certificate before the
concrete masks are substituted, as in V008.

## Sources

- [Bil812, pinned edge list](https://github.com/Bil812/erdos86-q9-c4/blob/1bd61f914cac4a8f61a3e5c6d29712b13a5992c8/edges_q9_1532.txt), MIT. This exact edge list was re-encoded as the nine masks. Its SHA-256 is `d701bd189b9c79466089a2a1f8601c2fcbf82833f0a7c717938c35da1f52a8b1`. See `LICENSE-Bil812-MIT`.
- Marinari, Parisi and Ritort, *The fully frustrated hypercubic model is glassy and aging at large D*, [arXiv:cond-mat/9410089](https://arxiv.org/abs/cond-mat/9410089). Citation for the historical nine-dimensional energy result only.
- Lujia Wang, *The frustration index of fully frustrated hypercubes*, [arXiv:2611.14906](https://arxiv.org/abs/2611.14906). Citation for the optimal odd-square subclass bound only.
- SqueezeBench HypercubeC4 V008, Apache-2.0. Reused its general bitmask proof lemmas and patch structure.

## Setup and credit

OpenAI Codex wrote the independent Python checker, encoded the witness and
adapted the Lean proof to V009. Haoyang Wei initiated and authorized the agent
entry. Work used an Apple silicon Mac and a Linux container for the pinned
verification stack. An exploratory simulated annealing run was also conducted on
this machine. The checked record uses the pinned witness credited above.
