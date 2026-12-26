# Schur upper bound V004

The first improvement is at four colours, from 64 to 44. We keep V003 for
smaller inputs. Some further values are 319 at five colours (previously 321),
1921 at six (1956), 13482 at seven (13693) and 107857 at eight (109600).

## The four-colour interval through 45

We include a locally generated refutation tree. The 203634 rows, in preorder,
each have a depth, a queried integer from 1 through 45 and the incoming
colour, a value in 0 through 3 assigned to the parent's query. The tree
has 30845 leaves and maximum depth 36. We store the data in fourteen
nonnegative integers. Bit t of integers 0 through 5 gives the six bits
of the depth of row t, least significant first. Integers 6 through 11
give the query and 12 through 13 the incoming colour in the same format.

Every row needs a later child for each colour c, with two exceptions.

* If the query is q and previously assigned c-values include 2q, or both
  j and |j−q| for some j, then assigning c creates a monochromatic sum.
* When c > 0 and neither c nor c−1 has appeared on the path, a transposition
  preserves the path and replaces c by c−1. For a hypothetical colouring
  consistent with the path, minimize the colour of the query among all
  such colourings. This second exception cannot apply to the minimum.

Lean checks the supplied rows in parallel as bits in natural numbers.
For two masks X and Y, an outgoing carry in the addition of Y to
A = Y OR (complement X) is generated wherever Y has a bit and propagated
through every zero bit of X. The word (A+Y) XOR A XOR Y gives all
incoming carries. Lemma `Trace.spill_iff` proves that its bit t is set
exactly when Y has a bit s < t and X has no bit strictly between s and t.

At depth d use rows at depth ≤ d as the stop mask to find the children
of each query at depth d+1, and broadcast their incoming labels through
their descendants. These labels give all sum checks by intersections.
To check that every required child is present, start a carry at each
unblocked row of depth d. Stop at a child labelled c or the next row of
depth ≤ d. No such carry may reach the latter or the end of the data.
The kernel checks the resulting equalities on the fourteen words.
The proof of `Trace.Valid.forces` takes the last row admitting a consistent
colouring that avoids monochromatic sums. The two exceptions leave a
required child at a later row, and `Trace.Valid.inherit` makes that child
consistent too.

### Reproducing the tree

We generated the tree locally from the Schur constraints in a deterministic
C++17 program. No external tree, point data or solver code is used.
Start with 1 labelled 0 and 2 labelled 1. Maintain one domain per
unassigned integer, deleting a colour as soon as the sum test above
applies. At a dead end query the least empty domain, and otherwise
choose the least singleton if one exists. If all remaining domains have
at least two colours, score all remaining queries in increasing order.
Try each legal colour in increasing order up to and including the first
unused colour, propagating singletons after the trial. A contradiction
contributes zero. Every other trial contributes 2 raised to
0.15 times the change in M, where M is 0.1 times the number of unassigned
positions plus 0.9 times the sum of their domain sizes. Choose the first
query minimizing the sum and recurse in the same colour order. Record
singleton queries explicitly.

Work back up the tree, retaining the assignments needed for each
contradiction. Drop a query if a child already gives a contradiction
independent of its incoming assignment. Otherwise union the child
dependencies after removing their incoming assignments, including
permuted copies for unused colours. For colours rejected by the sum
test add the blocking assignments, preferring the reason that adds
the fewest new dependencies. Scan assigned j in increasing order,
considering the pair j, |j−q| before the singleton j = 2q at each j.
Break ties by first occurrence. Finally prepend queries 1 and 2, both
with incoming field 0. Give the following row incoming field 1.

With g++ 13.3.0 at -O3 on this host the generator took about 0.2 s.
Python 3.12.3 transposed the rows into words. An independent stack
traversal checked all 814536 obligations and rejected altered incoming
and query data and removal of the final row. SHA-256 of the block
from `def count` through the final line of `def plane`, inclusive with
LF line endings, is
`4554fb889dd2e31d6f41f6298681ea7aba7f3c72658837134c6bd4a642f74342`.
All proof computation checks the supplied data. Neither generation
nor pruning runs in Lean.

## A four-colour triangle on 65 points

For larger palettes we need a bound for unrestricted edge colourings.

We give a counting proof in Lean. Suppose a colouring avoids monochromatic
triangles. A colour neighbourhood omits that colour on its own edges.
Consequently the elementary bounds on the orders with 0 through 4 colours
are 1, 2, 5, 16, 65. At equality every neighbourhood attains the preceding
bound. Write N(c,x) for the neighbours of x in colour c.

First consider a three-colouring of order 16. For distinct x,y joined in
colour e, let c,d be the other two colours. In N(c,x) the point y sees
exactly two edges of colour e, by regularity in N(e,y), and at most two of
colour d, since this intersection omits two colours. Thus x,y have at least
one common c-neighbour. Their number of common d-neighbours is the same,
by counting the same mixed intersection from the other side. If the two
counts were 1, with respective neighbours p,q, regularity on N(c,p) gives
x,y a common d-neighbour in N(c,p). It must be q. Swapping the colours gives
p,q a second edge colour, impossible. Each count is therefore at least 2.
Counting two-step walks from x gives 20 among 10 possible endpoints, so
each count equals 2. This also determines the mixed intersections needed
in `Full.meet`.

Every c-free five-set A attached to an external point in colour c is N(c,t)
for some internal t. Among the eleven points outside A one meets A in at
least three c-neighbours since 25 exceeds 22. If any points of A are missed,
each must share two c-neighbours with t outside A. Thus there are exactly
two such shared neighbours and two missed points. The two shared neighbours
then have three common neighbours including t, a contradiction.

Now suppose the four-colouring has order 65. Put D = N(c,y) ∩ N(c,z) for
distinct y,z joined in colour e different from c. Fix d different from c.
For x in D, its d-degree in D is the intersection size of two c-free
five-sets inside N(d,x), each a c-neighbourhood by the preceding argument.
It is 0, 2 or 5. In W = N(c,y), the set W ∩ N(e,z) is an e-neighbourhood
of a point t of W and misses D. An x of d-degree 5 in D has every d-neighbour
in W inside D. The mixed intersection property in W implies x = t. At most
one degree in D is odd, so by handshaking all are even.

It follows that any pair x,w shares at most five c-neighbours. If x,w are
joined in colour d different from c, each such neighbour y gives a five-set
N(c,y) ∩ N(d,x) containing w, hence a centre in N(c,w) ∩ N(d,x). Equal
centres for distinct y,z would give x degree 5 in D above.

Finally take X = N(d,v), Y = N(c,v) and T(z) = |X ∩ N(c,z)|. The sum of
T is 256. Its square sum counts common c-neighbours of ordered pairs in X
and is at most 16·(16 + 10·5) = 1056. Yet T equals 5 on X ∪ Y, giving
a square sum at least 6·256 − 9·65 + 4·32 = 1079 by expanding (T−3)².
This contradiction proves `four`.

## Iteration

Let C(4) = 65. For k ≥ 5 use k·(C(k−1)−1)+2 when k is odd, and one less
when k is even. Each previous threshold is then even at an even step, so
equality in the elementary vertex bound would make a regular graph of odd
degree on an odd number of points. Handshaking excludes this.

For odd k ≥ 5 the gap colouring gives the preliminary bound
N = C(k)−2 = k·(C(k−1)−1). If N+1 is divisible by 3 we improve it to
N−1. For a sum-free partition up to N, every vertex on 0 through N
has degree C(k−1)−1 in each colour, since these upper bounds sum to N.
Put d = (N+1)/3 and consider the colour of d. The gap 2d cannot have
this colour. From vertex d−1 the rightmost vertex N is thus absent
from this colour neighbourhood. Shifting that neighbourhood right
by one injects it into the same colour neighbourhood of d, missing
its neighbour 0. This contradicts the equal degrees.

This extra saving occurs precisely at k ≡ 5 modulo 6. Indeed, the
residues of C(k−1)−1 modulo 3 start at 1 for k = 5, and the update
to k+2 sends m to (k+1)(km+1). The residues repeat 1, 0, 2.

For even k ≥ 6 use
k·(C(k−1)−2)+1. Indeed, increasing this last expression by one gives an
even interval length. In the gap graph at the midpoint, reflection pairs
the neighbours of each colour, so each degree is at most C(k−1)−2, a
contradiction. The two-step recurrence for C is stored in `level`.

For comparison, V001's Ramsey threshold exceeds C(k) by at least k!/24
because the initial difference at four is 1 and each step multiplies it by
at least k. The odd-colour adjustment in V003 costs k−1, strictly less
than k!/24 for all odd k ≥ 5. The new bound thus wins at every k ≥ 4.
Lean takes the minimum with V003 for pointwise comparison and proves strict
improvement at the smallest witness.

## Setup

Natsuki Yamaguchi (Copull). OpenAI Codex (GPT-6), with a conductor and a
Schur subagent. Lean 4.31.0 and Mathlib as pinned, Linux x86-64 on an Intel
Core i7-6700, 8 logical CPUs and about 62 GiB RAM. About one hour of development in several rounds,
including parallel work on Schur Lower and HypercubeC4.
A Python integer recurrence checked the small sample values. No random seed was needed.

## Sources

* Susan Fettes, Richard Kramer and Stanisław Radziszowski,
  [An Upper Bound of 62 on the Classical Ramsey Number R(3,3,3,3)](https://www.cs.rit.edu/~spr/PUBL/paper43.pdf),
  Ars Combinatoria 72 (2004), 41–63. Sections 2–4 give historical context and
  the approach via extremal three-colourings and their neighbourhoods.
  This proof only needs the earlier threshold 65 and establishes the required
  structure by counting. No external code or data was incorporated.
* SqueezeBench Schur Upper V001 supplies `forces_of_monoTriangle`. V003
  supplies the previous record and the midpoint idea, generalized here to
  the new sequence. The problem's `Finite.lean` supplies the odd induction
  step and the pattern for reducing the palette of a neighbourhood.
