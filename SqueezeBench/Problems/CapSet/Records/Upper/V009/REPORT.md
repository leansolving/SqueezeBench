# CapSet upper bound V009

The first strict improvement is at n = 5, from 48 to the exact value 45.
This gives a short step from the previous exact value 20 at n = 4. We apply
V008's hyperplane recursion starting from 45. For larger dimensions we use
a second argument with two disjoint interpolation sets. We keep the minimum
of V008, the new chain and the polynomial bound

```
3^n − m(d) + floor(m(2d − 2n + 1)/2),    d = floor((4n − 1)/3),
```

where m(t) counts monomials with exponents in {0,1,2} of total degree at
most t. V007's digit extraction evaluates both counts.

| n | V008 | V009 |
|---|---:|---:|
| 5 | 48 | 45 |
| 6 | 121 | 114 |
| 7 | 312 | 296 |
| 8 | 820 | 783 |
| 10 | 5905 | 5691 |
| 20 | 174344722 | 171128986 |
| 22 | 1426452726 | 1402493991 |
| 23 | 4093294021 | 3835455736 |
| 25 | 33892400085 | 29155807839 |
| 30 | 6863182136529 | 4292066608654 |
| 31 | 18552946134132 | 11701373876548 |
| 32 | 52173049468941 | 30770649306310 |
| 33 | 142466774691303 | 86340405920071 |

## From 20 points in four dimensions to 45 in five

Call three caps A, B, C of the same ambient dimension compatible if no
x ∈ A, y ∈ B, z ∈ C satisfy x+y+z=0. They can be stacked in three
parallel slices of a cap one dimension higher. Conversely, split a cap
in three along a nonzero normal vector and delete a coordinate where
the normal is nonzero. This gives a compatible triple. Both directions
are proved in Lean.

Fix a compatible triple of sizes X,Y,Z in dimension d, and take a
nonzero normal r. The three parallel section sizes of A form the row
a = (a₀,a₁,a₂), using the three possible values of r·x. Define b and c
similarly. Then **each row and each transversal** (aᵢ,bⱼ,cₖ) with
i+j+k ≡ 0 modulo 3 gives the sizes of a compatible triple one dimension
lower. The constraints on these 12 lines of a 3 × 3 array will suffice.

Put M = 3^(d−2) and N = 9M−1. For a row a let S₂(a) and S₃(a) be the
sums of squares and cubes of its entries. Write T for the sum of the
nine transversal products aᵢ bⱼ cₖ. V008's double counts and a new mixed
count give the following sums over r ≠ 0.

```
sum S₂(a) = (3M−1) X² + 6M X
sum S₃(a) = (M−1) X³ + 6M X² + 2M X
sum T     = (3M−1) X Y Z
```

For the last identity, a choice x,y,z contributes once for each nonzero r
orthogonal to x+y+z, hence exactly 3M−1 times by compatibility.

### Certificates

For each row of the next table, take the indicated weighted sum Q of the
three S₃ values, minus the weighted sum of the three S₂ values, plus kT.
Let E be the sum of Q over all r, calculated by the three identities.
In *every* allowed array we have NQ > E. Summing this inequality over r
would give NE > NE, which excludes that triple of section sizes.

| d | (X,Y,Z) | S₃ weights | S₂ weights | k | arrays tested | least NQ−E |
|---|---|---|---|---:|---:|---:|
| 3 | (9,7,3) | (0,1,0) | (0,6,0) | 1 | 49 | 12 |
| 3 | (9,8,3) | (0,1,0) | (0,6,0) | 1 | 25 | 36 |
| 3 | (9,6,4) | (0,5,1) | (0,24,0) | 5 | 66 | 18 |
| 3 | (9,5,5) | (0,2,2) | (0,9,9) | 2 | 75 | 52 |
| 4 | (20,20,6) | (0,0,0) | (0,0,0) | 1 | 101 | 480 |
| 4 | (20,19,7) | (0,0,1) | (0,0,0) | 3 | 378 | 444 |
| 4 | (20,18,8) | (1,1,2) | (0,0,0) | 15 | 541 | 252 |
| 4 | (19,19,8) | (9,9,1) | (151,151,0) | 6 | 1392 | 816 |

To reproduce these checks, enumerate triples of nonnegative integers of
the prescribed sum in each row, each entry at most 4 for d=3 or 9 for d=4.
The first entry of each of the first two rows may be assumed minimal,
since shifting the three index origins by u,v,−u−v preserves T and
permutes the transversals. Retain arrays satisfying the line restrictions
below. No geometric configurations need be generated. We used a small
simplex solver written for this task to separate the moment vector from
the convex hull of these arrays. We then reduced the coefficients by
integer trials. The table suffices for deterministic reconstruction.
Lean checks each strict inequality by kernel reduction. A separate integer
calculation gave the counts and margins in the table. Setting the mixed
weight k to zero fails all eight certificates.

### Restrictions on lines

1. **Small lines (d = 3).** The total is at most 9. At total 9 the entries
   must be (4,4,1) or (3,3,3) in some order. Indeed for any nine-point cap
   in dimension three, 8 S₂ ≤ S₃+135 in every direction by checking triples
   summing to 9 with entries ≤ 4. Equality holds in the sum by the moment
   identities, so it holds everywhere. Only those two types give equality.
2. **Large lines (d = 4).** The total is at most 20. At 19, if one entry
   equals 9 then another is at most 2, by the first, third and fourth
   certificates at d=3. At 20 the possibilities are (9,9,2) or (8,6,6).
   To see this, take a cap D of size 20 in four dimensions. Put
   q = −∑_{x∈D} x. For each nonzero r let a be the row of its section sizes,
   and let g be the size of the section through q. Its index is
   −(a₁+2a₂) in the field of three elements. The type (9,8,3) is excluded
   by the second certificate at d=3. For all remaining triples summing to
   20 with entries ≤ 9 one checks

   ```
   104 g + 595 S₂ ≤ 50600 + 33 S₃.
   ```

   Each point of D belongs to at least 26 of these sections through q, so
   the sum of g is at least 520. Substitution of the moment identities
   forces equality everywhere. This gives precisely the two types claimed.

Finally suppose a cap in five dimensions has 46 points. For each nonzero r
the three parallel section sizes are ≤ 20. Their minimum must exceed 8
by the four d=4 certificates. For such rows summing to 46 we have

```
257 S₂ ≤ 6 S₃ + 116380.
```

But summing over all nonzero r contradicts the moment identities.
Thus the cap size is at most 45 by taking subsets. This proof only
addresses the upper bound. Existence at 45 is also known and was
formalized on the lower track.

## Two interpolation sets

We looked for another way to use the space W of degree ≤ d functions
supported on a cap A, which occurs in V007's polynomial method proof.
Let r be its dimension and put D = 2d − 2n. We show that 2r ≤ m(D+1).
The dimension cost of vanishing outside A gives m(d) ≤ r + 3^n − |A|,
so the claim follows.

1. For P,Q in W consider C(z) = ∑ₓ P(x) Q(−x−z). It has degree at most D.
   In fact, summing a monomial over x gives zero if some exponent is 0 or 1,
   and hence if the total degree in x is below 2n. The expansion of the
   summand has joint degree at most 2d. On A only x = z can contribute
   since a zero sum of three members of a cap forces equality. Thus C
   agrees with the pointwise product PQ on A.
2. Take B ⊆ A of size r on which W interpolates arbitrary values. Such
   a set can be chosen one evaluation at a time, lowering the dimension of
   the kernel by one. The complement A ∖ B also detects W. Indeed, suppose
   P in W vanishes there. For b in B choose Q in W interpolating the unit
   vector at b on B. The sum of P Q² over A is P(b), but also equals the
   sum over the ambient space of P times the convolution of Q with itself.
   This vanishes since d + D < 2n. Thus P vanishes on B as well.
3. Choose a second interpolating set C of size r inside A ∖ B. To isolate
   b in B, take P as the interpolating unit vector at b. Some interpolating
   unit vector Q for a point c in C is nonzero at b, because these vectors
   span W and P(b) = 1. Their convolution is nonzero at b and vanishes on
   B ∪ C outside {b,c}. Multiply by a linear coordinate minus its value at c,
   choosing a coordinate distinguishing b from c. The degree is at most D+1
   even after reducing by x³ = x. This isolates b. Swapping B and C isolates
   every other point too. A determining set of evaluations for degree D+1
   on B ∪ C must therefore contain all 2r points.

## Comparison

An independent integer recurrence for the coefficients of (1+x+x²)^n,
followed by prefix sums, checked all values from 1 through 300. The new
chain wins throughout 5–22 and the interpolation term throughout 23–300.
The Lean obligations prove validity for all inputs, pointwise non-regression
and strict improvement at 5. The previous records are exact below 5.

There are also infinitely many gains by elementary comparison. For n = 3s+1
and s ≥ 2 write t = 2s. Coefficient symmetry gives the new term at most
m(t) + m(t+1)/2. The five V007 candidates, in order, are

```
m(t+2) + 2m(t−1),  m(t+1) + 2m(t),  3m(t),
m(t−1) + 2m(t+1),  m(t−2) + 2m(t+1).
```

All exceed the new term. Write c(j) for the number of degree-j monomials.
Count edges of unit coordinate increment from degree t to t+1. The
outdegree lies between n−t/2 = t+1 and n, while the indegree lies between
(t+1)/2 and t+1. Hence c(t) ≤ c(t+1) ≤ 2n c(t)/(t+1) < 3c(t).
In particular m(t+1) < 4m(t), giving the middle comparison, and
m(t+1) ≥ 2m(t) − m(t−1), giving the first. The others follow directly
by monotonicity.

The hyperplane recurrence in V008 stays at least 3^n/(2n) for n ≥ 4. In
fact for M = 3^n and h ≥ M/(2n) its next value is at least
h(3M−1)/(M+h) ≥ (3M−1)/(2n+1) ≥ 3M/(2n+2). Meanwhile
m(t+1) ≤ 2^(t+1) (7/4)^n by evaluation at x = 1/2, exponentially smaller
than 3^n/(2n) and V006's 3^(n−1).

## Setup

Natsuki Yamaguchi (Copull). OpenAI Codex (GPT-6), with a conductor and a
CapSet subagent. Lean 4.31.0 and Mathlib as pinned, Linux x86-64 on an Intel
Core i7-6700, 8 logical CPUs and about 62 GiB RAM. About 45 minutes elapsed through scratch checks,
including the two separate arguments and shared-machine queue time.
We used C++17 for the small floating-point linear programmes and Python
for deterministic integer checks and degree choice. No random seed is
needed.

## Sources

* Y. Edel, S. Ferret, I. Landjev and L. Storme,
  [The classification of the largest caps in AG(5,3)](https://doi.org/10.1006/jcta.2002.3261),
  Journal of Combinatorial Theory A 99 (2002), 95–110, for the exact value
  45 and the role of large hyperplane sections. We derived the eight
  integer certificates and the centroid inequality for this record.
  We use no classification data.

* Jordan Ellenberg and Dion Gijswijt,
  [On large subsets of finite vector spaces with no three-term arithmetic
  progression](https://annals.math.princeton.edu/2017/185-1/p08),
  Annals of Mathematics 185 (2017), 339–343. The starting point is their
  use of the low-degree space supported on a cap.
* SqueezeBench CapSet Upper V007 supplies the monomial expansion, counting
  lemmas and dimension estimate for vanishing on a set. V006 supplies
  low-dimensional bounds and V008 the preceding record, hyperplane
  recursion and moment identities. These are under the repository's Apache-2.0 licence.
  The two-set interpolation argument was derived for this record. No
  external code or data was incorporated.
