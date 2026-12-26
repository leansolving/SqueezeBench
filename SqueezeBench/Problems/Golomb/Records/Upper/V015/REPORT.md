# Golomb upper record V015

Natsuki Yamaguchi (Copull). This record improves V014 **at every mark
count m ≥ 102**. The theorem `strict_from_102` proves that comparison.
Smaller inputs retain V014 unchanged. For example, at 102 marks the
length bound drops from 10201 to 9218.

## A sharper cyclic window bound

Let p = m−1 and let q be the least prime power at least p. V011 constructs
a Singer set of k = q+1 residues modulo N = q²+q+1. List these in increasing
order a₀ through aₖ₋₁ and continue the list with a second period by setting
aᵢ₊ₖ = aᵢ + N. Consider the k spans

    dᵢ = aᵢ₊ₚ − aᵢ,   0 ≤ i < k.

Each span bounds f(m) from above. Translating its m consecutive marks
preserves the Sidon property because equality of their sums reduces to
equality of sums modulo N. The spans themselves are distinct. An equality
dᵢ = dⱼ implies equal pairs of endpoints modulo N by the modular Sidon
property, since p is strictly between 0 and k. Moreover the spans sum to
pN by cancellation over the two periods. The k distinct integers dᵢ are
all at least f(m), so

    k(2 f(m) + k−1) ≤ 2 p N.

The resulting bound is floor(pN/k − (k−1)/2). This saves about q/2
relative to the plain rotation average. We prove V014.record m ≥ pq−1
for m ≥ 102 by comparing all earlier components using the minimality
of q. The new formula is strictly smaller. A recursive offset scan
evaluates the same prime-power search as V011 without constructing the
full candidate list. The scan stops at its first success.

## Packed rulers

For the 500 mark counts 102 through 601, the record takes the smaller of the
new bound and a certified length. The following columns give the mark
count, V014, the window estimate and the final bound.

        102     10201     10151      9218
        105     11127     11075      9884
        117     14036     13976     12517
        129     16384     16320     15075
        200     39601     39502     37356
        300     91792     91640     85679
        400    159998    159799    153195
        500    249001    248752    240665
        601    360599    360300    350101

The table stores each length in twenty bits. Each certificate packs
consecutive positive gaps in thirteen-bit fields, with the first gap
least significant, grouped in batches of 10 rulers. Decoding starts
at mark zero. The first mask records the distances from the current
maximum x to all marks. The second mask holds zero and every previous
positive difference. For gap g, shifting the first mask left by g
creates a row of all differences from x+g to earlier marks. Require
this row to be disjoint from the second mask. Then insert it into
the second mask and take the row with bit zero added as the next first
mask. A repeated mark would collide at zero. An induction proves that
acceptance gives the required number of distinct marks, the Sidon
property and a maximum within the claimed length. Each step uses a
constant number of operations on masks whose widths grow with the ruler.
All individual certificates are checked by the Lean kernel.

## Computation and setup

OpenAI Codex (GPT-6) prepared this candidate in a conductor and
three-worker run on x86-64 Linux, Intel Core i7-6700, Lean 4.31.0
and Mathlib v4.31.0. Derivation, implementation and scratch checks took
about 16 minutes of active work. A deterministic Python script read the
published numerical archive, checked 36,008,500 positive differences
directly, checked the packed gaps, recomputed the previous bounds and
tested the mask procedure on all rulers and 1000 invalid variants.
The first variant duplicated zero, and the second repeated the first
gap at the end. No random seed is needed. Independent Lean evaluations
included the crossover and examples through 10¹² marks. Running time
for much larger m depends on the least-factor test for prime powers.

## Sources

- The benchmark's Apache-2.0 V000 through V014 give the preceding record
  components used for the global comparison. V006 provides the reduction
  from a Sidon set, V008 the modular Sidon predicate, and V011 the
  finite-field construction and prime-power search. The proof adapts
  V011's Singer construction to expose its cyclic set. The marked-window
  inequality and the gap checker were derived here.
- Tomas Rokicki and Gil Dogon, [Golomb rulers](https://cube20.org/golomb/),
  [rulers-all-00 archive](https://cube20.org/golomb/rulers-all-00.zip),
  SHA-256 `46882140622d84b005b98423d293d44e156992850b59140994b2bfe63f3cad02`.
  The lengths and marks for 102 through 601 are numerical data. The authors'
  page gives no explicit data license. No external code was used.
