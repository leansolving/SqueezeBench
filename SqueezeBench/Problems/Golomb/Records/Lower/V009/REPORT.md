# Golomb lower record V009

Natsuki Yamaguchi (Copull). V009 gives **17 for six marks**, up from
16 in V008. This is the first change. The new inequalities also help
with longer rulers. An integer replay of the V008 and V009 formulas
gave strict gains for all 2,043 mark counts from 6 through 2,048.

    marks        V008       V009
        6          16         17
        7          23         24
        8          32         33
        9          42         43
       10          53         54
       50        1888       1899
      100        8210       8243
      200       34820      34920
      400      145114     145413
      900      759101     760170
     1600     2438553    2441171
     2048     4018083    4021794

The Lean theorems prove validity and nonregression at every input
and strict improvement at the witness. The wider numerical comparison
above is a separate calculation.

## Adding rows on a shorter interval

Write the increasing marks as a₀ through aₘ₋₁. Put L = aₘ₋₁ − a₀ and
bᵣ = (aᵣ − a₀) + (aₘ₋₁ − aₘ₋₁₋ᵣ). The order of a pair is the number
of gaps it crosses. Begin with all orders through u and every pair
internal to either the first or the last s marks, as in V008. Add all
pairs of orders u+1 through v **in the interval obtained by removing p
marks at each end**. Take s = u+1 or 2s ≤ m. When v > u require
p ≥ s−u−1. This keeps the added rows disjoint from the initial pairs.

A new row of order j has m−2p−j pairs and telescopes to

    jL − (bₚ + bₚ₊₁ + … + bₚ₊ⱼ₋₁).

For the resulting set its cardinality N and boundary coefficients Bᵣ
are given by the following expressions. Here x₊ means max(x,0) and
brackets around a condition denote its indicator.

    N = vm − v(v+1)/2 + (s−1−u)(s−u) − 2p(v−u)
    Bᵣ = (u−r)₊ + (s−1−u−r)₊ − [r<s](r−u)₊
         + [p≤r](v−max(u,r−p))₊.

Distinct positive differences have sum at least N(N+1)/2. Thus

    v(v+1)L ≥ N(N+1) + 2 ∑ᵣ Bᵣ bᵣ.

Add these inequalities with nonnegative integer weights. Only the
**combined** coefficients of the bᵣ must be nonnegative. Then use
V008's lower bounds on bᵣ from V007's separated families. A Lean
checker verifies the admissibility of each set, every sign and the
positive denominator. It rounds the resulting quotient upward and
returns zero on a failed check. The record takes the maximum with V008.

## Four short rulers

For k equal to 1, 2 or 3 take the full rows through k and add only
the first and last pairs of order k+1. These two pairs contribute
bₖ₊₁, even in a short ruler where the two ends overlap. The resulting
sum inequalities, b₁ ≥ 3 and bᵣ + bₘ₋₁₋ᵣ = 2L give the claims at
six, seven and nine marks. At eight marks a span of 32 would force
b₁ = 3, b₂ = 13 and b₃ = 27. Equality for k = 1 forces the nine
chosen distances to be 1 through 9. The middle gap must be 5 and its
neighbors must be 6 and 8 in some order. The smaller of the two gaps
second from either end must then be 3. Whichever end this is, the
proof finds a repeated distance among the gaps and adjacent gap sums.

## Choosing the coefficients

The 130 profiles encode **inequalities**, with no claimed ruler lengths
stored in the data. There is one profile per input from 10 through 100,
then profiles for h² with h from 11 through 40 and h = 44,48,…,68.
Two additional profiles use the leading terms under dilation, with
reference scales 90 and 106. The selection rule in `choice` rounds the
square root and chooses a grid point and integer scale z. The fields
of each 44-bit term, from least significant upward, use 16 bits for
the weight, 9 for u+1, 7 for s−u−1, 5 for v−u and 7 for p. Scale u+1,
s, v+1 and p by z before validating the list.

To find the profiles I normalized the weighted denominator to one
and maximized the numerator subject to the sign constraints. A local
C99 simplex implementation and a column search priced new (u,s,v,p)
choices against the current dual variables. For larger inputs the
search also used restricted neighborhoods. There is no optimality
claim. I rescaled to a maximum weight of 65,535 and rounded. If a
coefficient became negative I added a plain full-row inequality to
cover all deficits. The floating-point search is outside the proof.

## Behavior under dilation

Here is a separate analytic interpretation of the large-scale choice.
Use (u,s,v,p) in this paragraph for the unscaled parameters **before**
subtracting one from u and v. At scale z they become
(zu−1,zs,zv−1,zp). Between successive multiples of z the coefficients
decrease weakly. At r = zj−1 the coefficient divided by z is at least

    (u−j)[j≤s] + (s−u−j)₊ + [p<j](v−max(u,j−p))₊.

For the final profile the weighted sums of these quantities are
nonnegative at all j from 1 to 270, and vanish beyond that range.
This finite check was repeated using integers on the decoded fields.
The profile has 169 terms. Eventually z = √m/106 + O(1). Dropping
the nonnegative boundary term and expanding the remaining quotient
gives a lower estimate m² − C m^(3/2) − O(m), where H = 106 and

    C = ∑ w v (H² + v² − 2(s−u)² + 4p(v−u)) / (H ∑ w v²)
      = 10099321979350 / 5306723613708
      ≈ 1.90311814.

The expansion is explanatory. The proof uses the checked integer
inequalities directly at each input. Evaluation still includes V008
and the separated-family estimates and can be costly for large m.

## Setup

OpenAI Codex (GPT-6) worked in a conductor and three-worker run on
x86-64 Linux, Intel Core i7-6700, Lean 4.31.0 and Mathlib v4.31.0.
The derivation, search and scratch checks took roughly half an hour
of elapsed time. The search was deterministic. A second Python pass
read the packed lists, expanded the added rows one at a time and
compared the integer results against the previous record formulas.

## Sources

The Apache-2.0 benchmark sources used are V001's integer square root,
V006's sorted rulers and difference sums, V007's interval identity,
and V008's extended sets, endpoint bounds and certificate framework.
The weighted-sum proof adapts V008. The extra rows, short-ruler
argument and search were developed here. No external data or code
is needed for these coefficient lists.
