# Proof map

Theorem and section numbers follow the paper. "Assumed" means the statement is a hypothesis of the Lean theorem. "Written" means only the paper proves it.

## Status by result

| Result in the paper | Proved in Lean | Not proved in Lean |
|---|---|---|
| **Theorem 1**, marked pressure formula | The final comparison: convergence in mean and almost surely follows from the inputs listed below | Those inputs, for the actual random frames. **Theorem 1 is not certified** |
| **Lemma 2**, matrix support | The inverse price equations, the sign for two inverse pairs, the reverse equations and the cost identity | The finite spin minimization and its duality |
| **Lemma 3**, synchronized arrays | Synchronization of all finite arrays from the scalar identities, and convergence under refinement | The perturbation, the scalar Ghirlanda–Guerra identities and ultrametricity for the actual arrays |
| **Lemma 4**, observation response | Replica identities with shared disorder, the change of measure on finite cascades, and the response from the one-row and two-row tests | The Gaussian encodings of the actual system, existence of the ranked Poisson process, and the limit of the two-path recursion |
| **Lemma 5**, tangent equation | The horizontal integration by parts on the frame, and the price from the three-replica identity | The limiting stationarity identity for the random Hamiltonian |
| **Lemma 6**, increment on a frame | Nothing specific | Written |
| **Theorem 7**, feasible laws | Approximation of a prescribed vector by gradients at finite temperature | The rest is written |
| **Lemma 8**, trimming | The whole lemma, with no unproved input. See [Laws and their costs](#laws-and-their-costs) | Nothing |
| Equations (17)–(23), costs and cooling | Nothing yet | Written |
| **Theorem 9**, empirical risk | Nothing specific | Written |
| **Corollary 10**, unbounded labels | Clipping, tail limits and the transfer through suprema and infima | Instantiation with the models of the paper |

## Theorem 1

Start at [Compose](lean/Compose.lean), `Projection.Pressure.pressure_reduction`. For real random variables $F_n$ it assumes exponential concentration about the means and, for every tolerance, a `Smooth` certificate for a nearby sequence. It concludes convergence of the means and almost sure convergence. A certificate has three parts.

| Part | Content | What the paper supplies in writing |
|---|---|---|
| `Domain` in [Sandwich](lean/Sandwich.lean) | Paths, approximate dual supports, the channel estimate | Finite spin duality and the Lipschitz bound on the channel |
| `Dimensions` in [Compose](lean/Compose.lean) | Lower bounds for coordinate and row increments along a common subsequence | Perturbations at neighboring sizes, Lemma 6, and convergence of the row increments |
| `Trial` in [Endpoints](lean/Endpoints.lean) | Grid minimizers, inverse pairs, endpoint estimates, the interpolation identity | Existence of the minimizers, the derivative of the random pressure, and the linear field bound |

No theorem here constructs a certificate for the frame model.

**Arrays.** [ClockArray](lean/ClockArray.lean), `Old.synchronized`, takes the scalar identities, positivity of the scalar powers and ultrametricity of the scalar probes. It puts all overlap blocks on one uniform clock. [ColorBridge](lean/ColorBridge.lean) builds that clock from finite cascades. The Poisson input is [Rank.Source](lean/RankProduct.lean), a law on strictly ordered marked points with Poisson counts. Its existence is assumed.

**Cascades.** [LeafTree](lean/LeafTree.lean) and [LeafLaw](lean/LeafLaw.lean) build finite trees with a bounded terminal potential. [LeafValue](lean/LeafValue.lean) and [LeafInvariant](lean/LeafInvariant.lean) compute the change of normalizer and show that the depths keep their joint law under the tilt. [PathRecipe](lean/PathRecipe.lean) and [PathTransfer](lean/PathTransfer.lean) give the law of two paths sampled under the same disorder.

**Observations.** [Insertion](lean/Insertion.lean) and [Replica](lean/Replica.lean) pass from fixed replica moments to the shared normalizer and its logarithm. [ResponseLimit](lean/ResponseLimit.lean) identifies the limiting response entry in any joint weak limit satisfying its tests.

**Price.** [Price.md](Price.md) explains the ordered product argument, and [PriceCertificate](lean/PriceCertificate.lean) is its Lean form. [PriceReturn](lean/PriceReturn.lean) proves the reverse equations, [PriceStrict](lean/PriceStrict.lean) the strict sign and [PriceCost](lean/PriceCost.lean) the cost identity. No step assumes that matrices commute.

**Integration by parts on the frame.** [FrameIntegral](lean/FrameIntegral.lean) proves the exact weighted identity for a law on frames invariant under rotations.

## Theorem 7

[Gradient](lean/Gradient.lean), `test_vector`, takes a differentiable convex function on a finite-dimensional space that vanishes at zero. If its limit along every ray dominates a linear functional, that functional lies in the closure of the gradients. The paper applies it to the log integral as a function of the coefficients of the test functions.

## Laws and their costs

**Lemma 8.** [TrimFrames](lean/TrimFrames.lean), `trimming_frames`, is the lemma for orthonormal frames and Gaussian matrices. [Trimming](lean/Trimming.lean), `trimming`, is the same statement for any sets of contractions into a fixed Euclidean space.

The hypotheses are those of the paper, written out:

- the number of rows grows at least linearly in the index;
- the marks are deterministic, and their empirical laws converge in quadratic transport cost to a law of finite second moment;
- the target law has finite second moment;
- for every weak neighborhood of the target, the probability that some frame puts the joint empirical law in it tends to one.

The conclusion is that the infimum over frames of the $W_2$ error tends to zero almost surely. Nothing is assumed about how the Gaussian matrices of different sizes are coupled. The events in the hypothesis are not assumed measurable, and their probabilities are outer measures.

The proof has these parts.

| Step | File |
|---|---|
| $W_2$ as an infimum over couplings, its change under a change of the sample, and the bound for a split sample | [Wass](lean/Wass.lean) |
| A coupling built from a soft partition into small cells | [SoftCouple](lean/SoftCouple.lean) |
| A weak fit becomes a $W_2$ fit after deleting a small fraction of rows | [Retain](lean/Retain.lean) |
| The number of deletion sets is subexponential | [TrimCount](lean/TrimCount.lean) |
| A frame chosen from the kept rows is independent of the deleted ones | [TrimSelect](lean/TrimSelect.lean), [TrimRefit](lean/TrimRefit.lean) |
| Energy of the marks on the deleted rows, and concentration of the error at rate $n$ | [TrimTail](lean/TrimTail.lean) |
| Gaussian concentration of Lipschitz functions, with variance proxy $\pi^2L^2/4$ | [GaussConc](lean/GaussConc.lean) |

## Corollary 10

[Labels](lean/Labels.lean) proves that the clipped decoder is continuous and correct on retained labels, with the tail limit for every real label law. [LabelTransfer](lean/LabelTransfer.lean) passes the errors through suprema and infima uniformly over overlaps, given convergence at each cutoff.

## Reading an axiom report

A report lists the axioms behind one theorem. It says nothing about whether the hypotheses hold for the random frames of the paper. Check the types of the structures named above for that.
