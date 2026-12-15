# Adversarial review

This is an internal proof audit. The note gives sufficient conditions for Question 8.6. It does not assert priority.

## Does an order of limits permute the product?

No. In word 132 the first limit is over the variable in position 1, the second over position 3 and the last over position 2. The product is always $xyz$. At extraction the latest actual choice is the first letter of the corresponding word. In particular $W(y)$ and $J(y)$ are required at the same $y$. Dropping either of these tests would lose part of the Cartesian product.

## Could the joint construction have inconsistent conditional distributions?

Independently coupling each order on the singleton data would generally miss shared intermediate trials. Lemma 2.2 uses deletion-closed families. For an output ending in $j$ its kernel conditions on all earlier outputs ending in $j$ and on the relevant parent arrays. The marginal property follows by conditioning the test function of the input before taking the weak limit. The two possible last insertions with the same final letter are two disintegrations of a single averaged measure. With distinct final letters neither maximal word can be a parent of the other, and the last two kernels have no argument supplied by one another. The finite script checks the two cases in all 215 families for three positions. The proof by induction handles all sizes.

## Do we need a pointwise convergence theorem?

No. Interchanging a finitely additive mean and an integral in the wrong direction would create a gap. The integral in (1) is inside the mean. Tests of the input can be measurable because that marginal is fixed. For visits, a failure on a basic open set is tested against a measurable set of inputs and continuous functions below the open-set indicator. For the conditional argument in Lemma 4.1, the ordinary averages of absolute errors go to zero before bounded convergence and the ultralimit.

## Which compact information is retained?

For Theorem 1.1(1) the independent singleton records are enlarged *before* the conditional trials. This matters because enriching an observation after taking a relatively independent product can change the product. The two conditional success functions have the same expectation $d(pq)$ given the compact coordinates. Conditioned on these coordinates they depend on separate singleton records. The group order is $pq$ in both calculations. Arbitrary fixed offsets act by invertible translations on the enlarged records. For Corollary 3.2 integrating the previous Haar variables is necessary because $d$ can be merely measurable.

## Is the middle square actually symmetric?

The actions $L_g$ and $R_h$ commute with each other, and $R$ reverses composition. Inversion preserves the class of two-sided Følner sequences. [Chu–Zorin-Kranich, Corollary 2.8](https://arxiv.org/pdf/1309.6095#page=8) gives a common limit on every pair of subsequences. A diagonal choice of inner indices then yields equality of the two iterated integrals on product tests. The conditional law of the upper corner is only used almost everywhere over the same triple marginal. An equality of the one-point means alone would be insufficient.

## Does compact projection survive conditioning?

The argument requires more than a countable spectrum for the marginal Koopman representation. For each fixed irreducible representation the invariant projection after tensoring with its conjugate can be computed by the same mean ergodic averages in the marginal and conditional spaces. The subsequence giving convergence in conditional norm works almost everywhere for that representation. Taking the intersection and passing from all isotypic projections to the compact projection uses a common countable list. This is why having separable marginal $L^2$ alone is insufficient.

In the diagonal $x$ trial the conditioning variable is $Q$. Keeping $Q$ fixed, $S$ has law $\mu$ and the other two draws are conditionally independent given $S,Q$. Left multiplication commutes with right multiplication and carries the entire right invariant sigma-algebra to itself. It transports $S_z$ correctly. It preserves the left invariant label for $V$ and transports its phase from $bc$ to $\alpha(t)bc$. Hence the input law given $Q$ is diagonally invariant. The right trial has the analogous calculation with the other multiplication order.

One subtle point is projection of a diagonal kernel onto a single state. For a coordinate map intertwining the actions, compact functions pull back to compact functions and the weakly mixing summand pulls back to the weakly mixing summand by the matrix coefficient criterion. Equivalently, use the marginal input rule after (1) with a test of the retained phase. Thus the projected conditional law given the whole input and the new phase agrees with the corresponding single-state kernel.

## Are the three success tests compatible?

The two outer success weights need not be independent given only $a,b,c$. The proof conditions on the entire central record $C$. The $x$ weight uses only $C,V$ and the $z$ weight uses only $C,U$. Given $C$, the original singleton states $P,Q$ have independent conditional laws $\mu_a,\mu_c$, so the kernel draws give independent $U,V$ with laws $\mu_{ab},\mu_{bc}$. The shared square regression gives the product lower bound in §4.5.

Equation (5) only asserts positivity on the support of the outer weights. The projection in (6) forgets $W,J$ and retains the phase data needed for the central attachment. Neither equation implies equality of the weighted and unweighted measures on the full records. The approximation in (6) is valid because each pair $(c,R_tP)$ and $(a,L_tQ)$ has the same product marginal for all $t$. Positivity transfers through the projected density and domination transfers the almost-sure visit properties. This last step is separately checked by Lean.

## What does the quadratic example disprove?

A conditional character can be invisible in the marginal compact projection. On page 12 the frequency $c$ varies with $Q$. The tests on the retained outputs really do recover the multiplier. For the irrational sequence this uses joint equidistribution of a quadratic phase and the difference of two candidate phases. The compact graph argument permits either value on a boundary. The algebraic cancellation has also been checked with modular arithmetic. The bit test on a finite mesh need not recover arbitrary phases. At modulus 11 there are only 99 different strings among 121 parameter pairs. The script records this collision and tests the cancellation on phase coordinates. The injectivity proof for the irrational model is analytic.

This is a counterexample to the parameter replacement without its countability hypothesis. The original sets in that example satisfy the product conclusion by distality.

## Could a quotient, a central extension or a coloring avoid all products?

* A single finite quotient leaves infinite kernel fibers. A tower approximating the set in mean gives high conditional density in a fiber. An arbitrary Borel trace in a profinite completion is unrestricted on the countable image. Haar measure alone cannot identify its sequence density.
* For the direct sum of copies of $S_3$ the ordered fold has density $1/6$ in every cylinder. It is not a homomorphism, and both colors are syndetic. The disjoint inverse pairs still give products at every order. For the infinite bilinear central extension, every finite quotient kills the center. The compact distal action handles its central levels directly.
* In the ultrafilter argument, idempotence on a compact distal system fixes every point. Idempotence on an arbitrary shift need not do so. In Corollary 5.2 the lift is a subsemigroup because $\pi(pq)$ is a limit of left translates of $\pi(q)$. Distality for both separate actions permits removal of letters in both remaining gaps. The mere presence of a positive-measure cylinder in an arbitrary support does not imply this hypothesis.
* A finite power with a union of good coordinate events could have high density while different orders use different successful coordinates. Grouping letters into disjoint blocks is also insufficient as a general combinatorial device. For three blocks separated in value, fix the largest block last and swap the smaller two. The parity of the number of ascents changes, since the boundary to the largest block stays an ascent. This is an obstruction to that grouping argument only.
* At four factors the residual array after filling the outer two positions takes the product of the remaining two inputs. Matching both remaining orders while meeting the tests based on the interior positions is the unresolved joint positivity step. No finite search could establish absence of all infinite products.

## Verification boundary

`Rectangle.extract` uses $s$ for the filled positions and `ok s u` for the conjunction over residual words on the complement. `Rectangle.matchVisits` uses $p$ for projection to $(C,U,V)$, $H=h_xh_z$ and $w$ for the density in (6). The positive integral, density formula, support implications and almost-sure visits are hypotheses in Lean. Their analytic derivation, the construction of the joint laws and the distal argument remain paper proofs. The Python tests verify finite identities and enumerations only. This review is internal and the general question is still unresolved here.
