# What is checked

The sections below follow the December 2026 article. A numbered module count measures files only. The mathematical boundaries below are more informative.

## Restoring shared observations in Section 2.3

In [Replica](lean/Replica.lean), take the common normalizer Z of the old replica average after inserting one or two rows. For the logarithm set A to one. For the m-replica test put A equal to the old expectation of the test multiplied by all m likelihood factors, integrating the independent terminal Gaussians. Use the same row disorder in A and Z. If b rows are added and each potential is bounded in absolute value by H, use the interval from exp(−bH) to exp(bH).

* `Moments` asks for matching limits of the differences of expectations of A times every fixed power of Z. Each extra power uses an extra old replica. The two sequences may live on different spaces. They can represent the finite system and successively finer comparison trees.
* `Moments.log` and `Moments.restore` give the log and inverse-power conclusion under this premise, a common positive lower bound and an L¹ bound on A. The polynomial approximation is a theorem applied in Lean. No coefficient file is needed.
* [Response](lean/Response.lean), `response`, takes the one-row continuous test identities and the two-row second moment. For the observed overlap pair x and a bounded measurable prediction p, the limiting entry equals p(x) almost everywhere. Approximation under the law of x suffices. The limit prediction need not be continuous.

The paper still supplies convergence of the old arrays, marked Gaussian moments, cascade invariance, plateau measurability, exchangeability and the one- and two-row identities. The three formal statements are separate implications.

## Deriving the price in Section 2.4

[Price](Price.md) gives the ordered product calculation, with [PriceCertificate](lean/PriceCertificate.lean) as the entry point. Start with the four-term conditional equation almost everywhere. Require integrability of both paths and their ordered product, right continuity, an upper bound on q and left limits at one. The eleven ordered-matrix modules give the root identity, positivity and inverse price equation, including the endpoint. The surface integration by parts, the probabilistic conditional equation, and the passage to the variational support lemma still use the text.

## Recovering a law in Section 3.3

In [Gradient](lean/Gradient.lean), `test_vector` puts a linear functional L in the closure of the derivative range of a differentiable convex function on a real finite-dimensional Hilbert space. The function vanishes at zero and its limit along each normalized ray after division by radius must dominate L on that ray. Use the log integral per row as the function, and the desired finite list of empirical averages as L. A compact sphere and a minimization on a closed ball give the required approximating sequence even at a boundary point. The differentiability argument for the pressure and the concentration under each fixed tilt remain written.

## Removing label moments in Section 4.2

[Labels](lean/Labels.lean) proves the clipped decoder continuous and correct on the retained labels, the probability tail limit for every measurable real label under a finite measure, and the factor-two integral bound. [LabelTransfer](lean/LabelTransfer.lean) transfers errors through suprema and infima and proves uniform convergence over arbitrary overlaps, given convergence for each cutoff, the uniform comparison estimates and convergence of the empirical tails for integer cutoffs. The paper instantiates the measures and parameter families, proves the countable empirical-frequency assertion and handles weak decoding and the variational limits.

## Overall limit

The marked pressure theorem, the common probability-one event, transport and separation, the complete optimal-value formula and the full description of empirical laws require the written proof. Lean does not certify them end to end.

