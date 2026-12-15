STATUS: PARTIAL

I have neither a proof nor a counterexample for the full [JAMS Question 8.6](TARGET.md). The [revised research note](paper/main.pdf) extends the previous three-factor result.

## What the arguments establish

* For $k=3$ and any positive upper density, Theorem 1.1(2) works when some finite-index subgroup has only countably many equivalence classes of irreducible finite-dimensional unitary representations. This covers virtually minimally almost periodic groups, the direct sum of countably many copies of $A_5$, and finitely generated torsion groups under the ambient amenability hypothesis.
* For every $k\ge 2$, the general bound remains $\delta>\sqrt{1-2/k!}$. The essential supremum of the compact conditional density in Corollary 3.2 can replace $\delta$.
* For every $k$, Proposition 5.1 handles open returns in a compact distal system even after deleting a set null for the selected two-sided mean. Corollary 5.2 gives another sufficient condition on the support of the limiting array distribution.

## Exact gaps

**Three factors in unrestricted groups.** In the first outer trial in §4.4, a single $t$ acts diagonally on $D=(S,S_z,V)$ and supplies the retained outputs $P_t=s_t$ and $J_t(j)=Q(tj,e)$. Lemma 4.1 lets us condition on $Q$ and use the same compact projection as on the marginal system. Its proof sums the isotypic projections over a countable common list of representations. If the conditional representation classes vary over an uncountable family, the projection identity can fail.

Page 12 gives a concrete instance on $\mathbb Z$ and on $\mathbb Z\times S_3$. For a quadratic coding, the outer diagonal has a function $f$ whose translates are globally orthonormal, while conditionally $f(T_tD)=\exp(2\pi itc)f(D)$, where $c$ is the phase of $Q$. The outputs $Q,P_t,J_t$ recover the inverse phase exactly. Testing the substitution against that multiplier and $\overline f$ gives **one before projection and zero after projection**. The example contains all the desired products. It refutes this extension of the proof technique. A general proof would have to control these conditional correlations or avoid the substitution.

**Four and more factors.** Even with a countable list of representations, the three-row matching argument uses the separation into $U$ and $V$ given the central square. After filling positions 1 and 4 of a four-factor product, the residual array depends on the ordered product in positions 2 and 3. It must be matched in both orders simultaneously with trials that begin in the interior. I have no positive lower bound for that joint event at arbitrary positive density. The visit construction in §2 alone does not give it. Failure of a particular law to match would not prove nonexistence of the rectangle.

## Checks

[Finite verification](verify.log) and [Lean](lean/build.log) passed. The formalized steps are extraction and the final measure-theoretic matching implication given the support, density and positivity hypotheses. The construction of those hypotheses remains a paper argument. [REVIEW.md](REVIEW.md) is an internal audit. No independent certification of a complete solution is claimed.
