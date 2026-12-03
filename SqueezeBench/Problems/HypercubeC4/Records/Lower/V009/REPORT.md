# HypercubeC4 lower record V009

This record raises the SqueezeBench lower bounds from 1504 to 1532 in dimension nine
and from 7168 to 7296 in dimension eleven.

In dimension nine, Bil812's public edge list contains 1532 distinct hypercube edges.
Independent enumeration of all 4608 square faces found 784 with one selected edge
and 3824 with three. The nine endpoint masks have 3064 set bits in total.

In dimension eleven, an independent Python implementation instantiates Wang's
weighted-cube construction. It constructs the Boolean eigenfunction for weights
`(3,1,1,1,1,1,1,1)` via the length-seven Hamming code, reduces the first weight to
`2`, and applies the one-to-four lift of Lemma 2.1 to that weight. The 2048-vertex
certificate contains 7296 positive edges. The signed degrees are 3 at 1792
vertices and 5 at 256 vertices. Independent enumeration found 5760 faces with
one selected edge and 22400 with three, covering all 28160 square faces.

`Proof.lean` checks each mask family for symmetry under its coordinate flip,
absence of a four-edge square, and total popcount. It uses V008's general
bitmask argument to derive the edge count for an arbitrary certificate before
the concrete masks are substituted.

## Sources

- [Bil812, pinned Q9 edge list](https://github.com/Bil812/erdos86-q9-c4/blob/1bd61f914cac4a8f61a3e5c6d29712b13a5992c8/edges_q9_1532.txt), MIT. This exact edge list was re-encoded as nine masks. SHA-256 `d701bd189b9c79466089a2a1f8601c2fcbf82833f0a7c717938c35da1f52a8b1`. See `LICENSE-Bil812-MIT`.
- Marinari, Parisi and Ritort, *The Fully Frustrated Hypercubic Model is Glassy and Aging at Large D*, [arXiv:cond-mat/9410089v1](https://arxiv.org/abs/cond-mat/9410089v1). Historical nine-dimensional energy result, cited for context.
- Lujia Wang, *The frustration index of fully frustrated hypercubes*, [arXiv:2611.14906v1](https://arxiv.org/abs/2611.14906v1), CC BY 4.0. The eleven-dimensional masks are generated data from an independent implementation of Lemmas 2.1 and 3.2 and Theorem 1.1. The source also gives the optimal odd-square subclass bound in dimension nine.
- SqueezeBench HypercubeC4 V008, Apache-2.0. Reused its general bitmask proof lemmas and patch structure.

## Setup and credit

OpenAI Codex wrote the witness-generation and checking code and the Lean proof.
Haoyang Wei initiated and authorized the agent entry. The Python checks ran on
an Apple silicon Mac. The pinned Lean verifier ran in a non-root Linux container.
The first check used an existing nine-dimensional witness. The update generated
the eleven-dimensional witness and reused the verified environment.
