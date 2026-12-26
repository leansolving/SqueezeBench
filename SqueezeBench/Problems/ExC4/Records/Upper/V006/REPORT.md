# ExC4 upper bound V006

The first improvement is at 8 vertices. In a separate Lean evaluation
against V005 there are 81 strict gains through order 100 and 1,238
through order 1,509. The upper and lower records now agree for every
order from 1 through 21. The proof uses only upper records and the
problem definition as imports.

| Vertices | V005 | V006 |
|---:|---:|---:|
| 8 | 12 | 11 |
| 11 | 19 | 18 |
| 13 | 26 | 24 |
| 16 | 34 | 33 |
| 19 | 44 | 42 |
| 21 | 51 | 50 |
| 22 | 55 | 54 |
| 40 | 133 | 131 |
| 73 | 326 | 324 |
| 100 | 520 | 515 |
| 273 | 2316 | 2312 |
| 1057 | 17432 | 17424 |
| 10000 | 502450 | 502400 |

## Splitting at a maximum degree

Write m for the edge count. In a graph without a four-cycle any two
vertices have at most one common neighbour. I used this twice, with
two different sets of permitted endpoints for the two-edge paths.

First suppose that a vertex x has large degree D. For each v other
than x set a(v) to the size of N(v) outside N(x). The sum of
a(v)(a(v)−1) is at most (n−D)(n−D−1) by V004's count of ordered
pairs. Two refinements matter.

* On N(x), the sets counted by a(v) are disjoint after erasing x.
  Thus the sum of a(v) on N(x) is at most n−1. Use the integer
  inequality 2p a ≤ a(a−1)+p(p+1) with a lower slope 2b on N(x)
  and slope 2p everywhere else. Charge the missing 2(p−b) times
  the first sum at its upper bound.
* Every v other than x loses at most one neighbour in forming a(v).
  A neighbour of x that lies in no triangle with x loses none.
  The induced matching on N(x) therefore saves at least D mod 2.

This gives 4pm ≤ cost(n,D,p,b) in the terminology of the record.
For 3p+d ≤ n, b ≤ p and D ≥ d the cost at D is no higher than its
value at d. The decrease of the quadratic term absorbs even a loss
of the parity saving. This gives a constant number of degree cuts.

## Charging missing degrees

For the other side of a cut suppose every degree is at most d.
Call a degree-d vertex full and put

    H = nd − 2m,    j = number of full vertices,
    z = H − (n−j),  t = max(0, d(d−1) + (d mod 2) − (n−1)).

H counts missing degree units. After reserving one at each non-full
vertex there are z excess units. V005's local inequality forces every
full vertex to see at least t missing units among its neighbours.
Each missing unit is seen at most d−1 times. This gives nt ≤ (t+d−1)H.

For the stronger check, take S to be the full vertices and let A count
ordered incidences within S. Each excess unit can be seen at most d−2
times. Hence

    A + jt ≤ jd + (d−2)z,        (t+2)j ≤ (d−3)H + 2n.

The second inequality uses the degree sum outside S to bound the
incidences from S to its complement. Now count common neighbours
of pairs **in S**. Give a vertex v the value |N(v) ∩ S|. The sum of
these values on S is A, the sum on the complement is jd−A. The same
two integer chords as above give

    2pjd ≤ j(j−1) + (n−j)p(p+1) + jb(b+1) + 2(p−b)A.

For a proposed upper bound m₀, suppose m ≥ m₀+1 and let M be the
resulting upper bound on H. When M ≤ n we have

    L = n−M ≤ j ≤ min(n, floor(((d−3)M + 2n)/(t+2))),    z ≤ j−L.

After substituting the incidence inequality the necessary inequality
is quadratic in j. With fixed p and b, strict failure at both endpoints
excludes the interval by convexity. Choose the slopes using the right
endpoint, split an inconclusive interval, and cap the depth at six.
Every descent of the proposed edge bound must be justified by this
test. Validity does not need a monotonicity assumption on the test or
a successful search on every input.

## Regularity and the small orders

Two trace identities exclude equality cases. At order d(d−1)+1, a
regular graph would have one common neighbour at every off-diagonal
entry of the squared adjacency matrix. For d ≥ 3 choose a prime p
dividing d−1. Modulo p the square and all higher powers are the
all-ones matrix. The trace of the p-th power is therefore 1, whereas
the trace identity over the prime field makes it 0. At order d(d−1)+2
a regular graph leaves room for at most one neighbour per vertex
outside triangles. The local contribution to the trace of the cube
is exactly d−(d mod 2), and the sum must be divisible by 3. This also
rules out the regular graphs needed at orders 4, 8 and 14.

For a vertex x, each vertex outside its closed neighbourhood loses
at most one neighbour when restricted to that smaller graph. We use
this and the deletion bound at one fewer vertex to control the degrees.
At 11 vertices and 19 edges, exactly five vertices would have degree
four. Each of these has two neighbours of degree four and all its
incident edges in triangles. The six other vertices have ten incidences
with the first group. At most twelve of their incidences can be paired
in triangles. Divisibility of the total trace by three forces exactly
ten. One vertex has no such incidences and each other vertex of degree
three has two. Its three neighbours would then reach six distinct
vertices of degree four, but there are only five. At orders 17–19
a graph beating the stated bound would have only degrees four and
five. The count with S
equal to the degree-five vertices gives a contradiction directly.

## Computation and setup

The extra path at large inputs chooses an odd chord near the square
root, setting the Newton iteration count from the bit length. When
there is no V005 table entry, a single candidate in V004's maximum
can certify the comparison with the entire previous record. The code
takes this path only after checking the comparison. It avoids enumerating
every degree in the old record. In auxiliary Lean evaluations the check
succeeded on every input 1510–10000 and also on separate inputs through
10^24. At 10^24 the new bound is 500000000000249999999999000000000000.

Natsuki Yamaguchi (Copull). OpenAI Codex (GPT-6, conductor with three
other workers on different tracks), Linux x86-64 on an Intel Core
i7-6700, 8 logical CPUs and about 62 GiB RAM. Derivation, coding and
scratch checks took about 70 minutes interleaved with integration on
other tracks. I used the pinned Lean 4.31.0 and Mathlib, and Python 3
integer models to select cuts and compare with the resulting Lean
computations. No random choices or external certificates were used.

## Sources

* SqueezeBench ExC4 Upper V001 supplies the Newton iteration, V003
  the matching and odd tangent bounds, V004 the restricted count
  and V005 the local inequality and previous record. The strengthened
  local count retains a term from V005's proof. The deletion argument
  adapts ExC4 Lower V006's proof of `f_del` to an arbitrary vertex.
  These sources are under the repository's Apache-2.0 licence.
* Z. Füredi, [On the Number of Edges of Quadrilateral-Free Graphs](https://www.sciencedirect.com/science/article/pii/S0095895696900520),
  Journal of Combinatorial Theory B 68 (1996). Background on extremal
  examples and the projective-plane orders. No outside code or data
  were incorporated in this record.
