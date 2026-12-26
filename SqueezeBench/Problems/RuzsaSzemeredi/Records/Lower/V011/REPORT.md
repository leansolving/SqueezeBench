# Ruzsa–Szemerédi lower bound at 14 and 26 vertices

Deleting one vertex and all triangles through it from two graphs in Lower V009 gives 12 triangles on 14 vertices and 40 on 26 vertices. The previous record was 7 and 21 respectively. Even allowing isolated vertices to extend the 13-vertex construction in V010, the bound at 14 was only 10. The new record changes exactly these two arguments. Its first strict improvement is at 14.

## Construction and proof

Start with the adjacency matrices MKG and MGQ in Lower V009. They describe the Kneser graph KG(6,2) and the collinearity graph of GQ(2,4). List their triangles in the original vertex order, discard every triple containing vertex 0, decrease the remaining vertex labels by one, and take the union of the edges of the surviving triples. This also removes the opposite edge of every discarded triangle. Deleting only the vertex would leave those edges uncovered.

The starting graphs have 15 and 45 triangles. Their degrees are 6 and 10, so exactly 3 and 5 triangles are lost. Every retained edge still belongs to its original triangle, and taking a subgraph cannot create an extra triangle. The two masks in Proof.lean encode the resulting adjacency matrices with bit index x*n+y. The proof checks each mask directly with V009's local-linearity predicate and checks 36 and 120 edges. It adapts V010's edge-count argument to obtain the lower bounds and applies the two point patches.

Both counts meet the even-order upper bound floor(n(n+2)/18) from Upper V006. This comparison is context only. The Lean declarations here concern the lower track.

## Sources

All reused material is from the [SqueezeBench repository at 90255bb](https://github.com/leansolving/SqueezeBench/tree/90255bb62dba8978425366eeadb6652abc0c5b66/SqueezeBench/Problems/RuzsaSzemeredi/Records), licensed under [Apache-2.0](https://github.com/leansolving/SqueezeBench/blob/90255bb62dba8978425366eeadb6652abc0c5b66/LICENSE).

- Lower V009, Pablo Manrique, for the two graph descriptions, masks and mask-checking lemmas.
- Lower V010, credited to Gonçalo Perdigão, for the previous bound and the edge-count transfer pattern.
- Upper V006 for the numerical comparison above. No upper-track code enters the proof.

No external code or graph data was imported. This work formalizes constructions from existing examples and makes no claim of priority in the literature.

## AI assistance and local work

The account label identifies the project owner. OpenAI Codex (GPT-6) proposed the deletion argument, prepared the Python constructions, checked the integer data, and drafted the Lean files and this report. The account holder is not claimed to have personally written the proofs.

The initial exploration and draft took approximately ten minutes on a Windows x86-64 host with Python 3.12.10. A separate Python check decoded each adjacency mask, enumerated every unordered triple and verified exactly one triangle per edge. Other explored sizes are outside this submission.

The local Lean environment uses Ubuntu 26.04 on WSL2, an Intel Core i7-10700F, one logical CPU for the build, and 16 GiB allocated to the Linux VM. Lean and Mathlib are pinned to 4.31.0. Initial toolchain and cache preparation took about 17 minutes, including an overlapping eight-minute bootstrap of the verification tools.
