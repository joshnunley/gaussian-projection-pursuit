# Proof map

Theorem and section numbers follow the paper. "Assumed" means the statement is a hypothesis of the Lean theorem. "Written" means only the paper proves it.

## Status by result

| Result in the paper | Proved in Lean | Not proved in Lean |
|---|---|---|
| **Theorem 1**, marked pressure formula | The whole theorem, with no unproved input: the limit in $L^1$ and almost surely, and the bound $\alpha rL^2/(2J)$ for steps of equal length. Marks are independent with any law, potentials are bounded and Lipschitz in the scores, row counts are proportional to the dimension, and there is at least one fitted score. See [The formula](#the-formula) | Nothing |
| **Lemma 2**, matrix support | The inverse price equations, the sign for two inverse pairs, the reverse equations and the cost identity. The supporting pair of every step path. The bound for a linear field on a frame, with its limit in the form of the paper, uniformly over the trees | The finite spin minimization and its duality |
| **Lemma 3**, synchronized arrays | Positivity and ultrametricity from the Ghirlanda–Guerra identities. Subsequential limits of overlap arrays are synchronized when the identities hold up to errors that tend to zero. Convergence under refinement. For every sequence of finite systems with bounded row changes and a base energy on a marked tree, the perturbed systems have synchronized limits along a common subsequence, for almost every choice of amplitudes. The interpolated systems of Section 3 are of this form | Nothing that the two bounds need |
| **Lemma 4**, observation response | The comparison of one row with its version on the tree, for tests with any number of replicas, and its limit for the systems of Section 3. Replica identities with shared disorder, the change of measure on finite cascades, and the response from the one-row and two-row tests | Nothing that the proof needs. Theorem 1 uses it for smooth potentials only. The lower bound uses the increment of a row in the form `Scene.row_free` in [Scene](lean/Scene.lean) and its limit |
| **Lemma 5**, tangent equation | The horizontal integration by parts on the frame, the limiting stationarity identity for the systems of Section 3, and the price of the limit path | Nothing that the proof needs |
| **Lemma 6**, increment on a frame | The change of the mean log normalizer from dimension $N$ to $N+1$ with explicit errors, and its limit along the systems of Section 3, which is at least $A(q)$ for the limit path $q$. See [Lower bound](#lower-bound) | Nothing that the proof needs |
| **Theorem 7**, feasible laws | The whole theorem, in the form of the paper, with no unproved input: almost surely the possible weak limits are exactly the laws with $I_{S,K}(\nu)\le V(S,K)$ for every schedule and compatible price, and each is approached along the full sequence. See [Theorem 7](#theorem-7) | Nothing |
| **Lemma 8**, trimming | The whole lemma, with no unproved input. See [Trimming](#trimming) | Nothing |
| Equations (18), (19), (21), (22), costs and cooling | The transport cost of a schedule with a compatible price, the tests (21) for one pair, the control formula (22), and convergence of the largest average to it, with no unproved input. See [Costs](#costs) | Nothing |
| Equation (20), lost second moments | The whole statement and the lower semicontinuity that follows it, for continuous schedules converging pointwise and any continuous nondecreasing positive price, with no unproved input. See [Costs](#costs) | Nothing. A process is part of the data for a general continuous schedule. Its existence is proved for piecewise linear schedules |
| Equation (23), cost of the frame | The identity of the paper for every step path, with the integrals along the segments: `integral_cost` in [IntegralCost](lean/IntegralCost.lean) | Nothing |
| **Theorem 9**, empirical risk | The whole theorem, with no unproved input: the possible laws of labels and fitted scores, with free, fixed and convergent overlaps, a fit that sees only labels and data, equation (24), and the limits of the overlaps and of the score at a new observation. See [Theorem 9](#theorem-9) | Nothing in the statement. The remarks after it, on auxiliary parameters and on convergence in probability with two moments, are written |
| **Equation (25)**, the variational value | The formula for every bounded continuous score and every overlap, singular or not, with the infimum over step functions $M$, $\lambda$ and positive definite $C$, and no unproved input. See [Equation (25)](#equation-25) | The remark that integrable $M$ and $\lambda$ and singular $C$ leave the infimum unchanged |
| The example of a nonconvex set of laws | The whole example, with no unproved input: `not_convex` in [Nonconvex](lean/Nonconvex.lean) | Nothing |
| **Corollary 10**, labels of any law | The whole corollary, with no unproved input and no moment of the label: the possible weak limits, the best scores for every bounded continuous $h$, formula (25) with the original label, and the score at a new observation. See [Corollary 10](#corollary-10) | Nothing |

## Theorem 1

### The formula

`marked_perceptron` in [TheoremOne](lean/TheoremOne.lean) is the theorem as the paper states it. Let $F(y,x)$ be jointly measurable, bounded by $B$, and $L$-Lipschitz in $x\in\mathbb R^r$ with $r\ge1$. Let the marks be independent with any law $\nu$ on any measurable space, independent of a Gaussian matrix with $n_k$ rows in dimension $d_k$, and let $n_k/d_k\to\alpha$. The frames have any rotation invariant probability laws, and there is only one in each dimension.

| Theorem | Conclusion |
|---|---|
| `marked_perceptron`, in [TheoremOne](lean/TheoremOne.lean) | If $d_k\ge ck$ for large $k$ with some $c>0$, then $\log Z_k/d_k\to\inf_q\{A(q)+\alpha\Phi(q)\}$ in $L^1$ and almost surely, for any joint law of the systems of different sizes. The infimum over paths with $J$ steps of equal length is larger by at most $\alpha rL^2/(2J)$ |
| `pressure_near`, in [TheoremOne](lean/TheoremOne.lean) | The limit in $L^1$ if only $d_k\to\infty$ |
| `equal_steps`, in [EqualSteps](lean/EqualSteps.lean) | The statement about steps of equal length, for every $J\ge1$ |
| `pressure_mean` | If $d_k\to\infty$, then $\mathbb E\log Z_k/d_k\to\inf_q\{A(q)+\alpha\Phi(q)\}$ |
| `pressure_sure` | The almost sure limit alone |
| `formula_sure` | The almost sure limit for marks in a finite-dimensional space and tests that are Lipschitz in both arguments, which is what Theorem 7 uses |
| `formula_plain`, in [NoMarks](lean/NoMarks.lean) | The same for rows without marks, for any number of fitted scores, zero included |

There is no unproved input. The infimum is over the step paths of the paper, `Law.Path`, with last value below $I$. $\Phi$ is the recursion `Law.chain` averaged over the marks. The proof goes through the two bounds below.

| Step | File |
|---|---|
| Existence of the invariant law on frames, and uniqueness of the state behind it | [FrameExist](lean/FrameExist.lean) |
| A bounded potential that is Lipschitz in the scores is within $\delta$ of one with three bounded derivatives, uniformly over the marks | [SmoothPot](lean/SmoothPot.lean) |
| Any dimensions and row counts in place of $\lfloor\alpha N\rfloor$ rows in dimension $N$ | [RowLimit](lean/RowLimit.lean) |
| Lipschitz potentials | [LipLimit](lean/LipLimit.lean) |
| Exponential concentration of $\log Z$ about its mean over rows and marks | [RowSure](lean/RowSure.lean), with [RowSteady](lean/RowSteady.lean) |
| The limits, and Theorem 7 and (22) without a hypothesis | [MarkedFormula](lean/MarkedFormula.lean) |
| More mass on a Gaussian step raises the logarithmic mean of an $L$-Lipschitz function by at most $(m'-m)L^2\operatorname{tr}a/2$ | [MassShift](lean/MassShift.lean) |
| Steps of equal mass may be put together, in the row term and in the cost | [Regroup](lean/Regroup.lean) |
| Steps of equal length | [EqualSteps](lean/EqualSteps.lean) |

For steps of equal length the proof differs from the paper. Restricting a path to the grid raises each jump time $s_j$ to the next grid point and leaves the increments unchanged. The cost then goes down, because $\{\log\det(R+sa)-\log\det R\}/s$ decreases in $R$ and in $s$. The row term is compared one step at a time, so neither the duality of Lemma 2 nor a minimizer is needed.

### An earlier reduction

This part was written before the proof above, which does not use it. Start at [Compose](lean/Compose.lean), `Projection.Pressure.pressure_reduction`. For real random variables $F_n$ it assumes exponential concentration about the means and, for every tolerance, a `Smooth` certificate for a nearby sequence. It concludes convergence of the means and almost sure convergence. A certificate has three parts.

| Part | Content | What the paper supplies in writing |
|---|---|---|
| `Domain` in [Sandwich](lean/Sandwich.lean) | Paths, approximate dual supports, the channel estimate | Finite spin duality and the Lipschitz bound on the channel |
| `Dimensions` in [Compose](lean/Compose.lean) | Lower bounds for coordinate and row increments along a common subsequence | Perturbations at neighboring sizes, Lemma 6, and convergence of the row increments |
| `Trial` in [Endpoints](lean/Endpoints.lean) | Grid minimizers, inverse pairs, endpoint estimates, the interpolation identity | Existence of the minimizers, the derivative of the random pressure, and the linear field bound |

No theorem here constructs a certificate for the frame model.

### Ingredients

**Arrays.** [ClockArray](lean/ClockArray.lean), `Old.synchronized`, takes the scalar identities, positivity of the scalar powers and ultrametricity of the scalar probes. It puts all overlap blocks on one uniform clock. [ColorBridge](lean/ColorBridge.lean) builds that clock from finite cascades. The Poisson input is [Rank.Source](lean/RankProduct.lean), a law on strictly ordered marked points with Poisson counts. `Rank.source` in [RankSource](lean/RankSource.lean) proves that it exists for every parameter $s>0$.

The input of `Old.synchronized` comes from these steps. The hypotheses are collected in the structures `Shape`, which holds the exact properties of an overlap array, and `Sync`, which adds the identities for a countable family of kernels. The kernels are finite products of the tree overlap and of real parts of powers $(z^*Rz)^p$ with rational $z$. The paper uses powers of rational convex combinations instead. Both families span the same functions.

| Step | File |
|---|---|
| A replica can be duplicated with positive probability, from the identities and exchangeability | `Replicas.duplicate` in [Duplicate](lean/Duplicate.lean) |
| Positivity and ultrametricity of a scalar array with the identities | `Replicas.nonneg` and `Replicas.similarity` in [Ultrametric](lean/Ultrametric.lean) |
| The functions that satisfy the identity form a closed linear space | [NewReplica](lean/NewReplica.lean) |
| The kernels are positive, and rational vectors determine a positive semidefinite matrix | [Kernels](lean/Kernels.lean) |
| The identity for every continuous function of the block, and the resulting synchronized array | `Sync.all` and `Sync.old` in [Bulk](lean/Bulk.lean) |
| Compactness, and the passage from vanishing errors to exact identities | `compact` and `Sync.limit` in [BulkLimit](lean/BulkLimit.lean) |
| The Poisson process: a bounded solution of the renewal equation, arrival times, joint law of the counts | [Renewal](lean/Renewal.lean), [Arrival](lean/Arrival.lean), [Counts](lean/Counts.lean), [PoissonExist](lean/PoissonExist.lean) |

**Perturbation.** These modules prepare the hypotheses of `Sync.limit` for finite systems. They are in the namespace `Projection.Gibbs`.

| Step | File |
|---|---|
| Gaussian integration by parts for averages with a random density. A Gaussian field is described by its shifts, and the direction may depend on the replicas | [Skew](lean/Skew.lean) |
| The same for $n$ replicas from one Gibbs measure, with an energy that depends smoothly on the field | `Energy.replica_parts` in [Replicas](lean/Replicas.lean), with [Energy](lean/Energy.lean) |
| The mean of a linear term is close to its disorder average, on average over its strength in $[1,2]$ | `Calm.drift_le` in [Thermostat](lean/Thermostat.lean), with [Thermal](lean/Thermal.lean) and [Fluct](lean/Fluct.lean) |
| The Ghirlanda–Guerra identity for one kernel, with its error bounded by that distance | `Probe.gap_le` in [Probe](lean/Probe.lean) |
| Constructions of such fields: products, countable copies, and marks on a Poisson process | [FieldMake](lean/FieldMake.lean), [FieldCloud](lean/FieldCloud.lean) |
| A random tree with marks at every level, which carries any measurable leaf energy bounded by a sum of functions of the marks with all exponential moments | `Bush.exists_bush` in [Bush](lean/Bush.lean) |
| The common depth of two leaves drawn from the masses is a uniform variable rounded down to the grid | `Bush.depth_law` in [BushLaw](lean/BushLaw.lean) |
| The reweighted masses are, after relabelling, masses with the original law times the exponential of the value at the root | `Bush.sway` in [Sway](lean/Sway.lean) |
| The mean of the log normalizer, its mean distance from the value at the root, and the unchanged law of the common depth | `Bush.press_mean`, `Bush.press_dist` and `Bush.tilted_depth` in [SwayMean](lean/SwayMean.lean) |

**Finite systems.** The next modules put these parts together. A system is given by independent rows, a law on frames, and a base energy that depends on the rows and on Gaussian marks of a random tree. It is described by `Core` in [StirMake](lean/StirMake.lean).

| Step | File |
|---|---|
| The log normalizer is close to its mean, for bounded changes in the rows and a Lipschitz dependence on the marks at the root | `Stir.steady` in [Stir](lean/Stir.lean), with [RowSteady](lean/RowSteady.lean) and [RootSteady](lean/RootSteady.lean) |
| The Gaussian field of all marks and its covariance | `Whole.add` in [TreeField](lean/TreeField.lean) |
| Every kernel is an inner product of finite vectors, so it is the covariance of a perturbation with marks of its own | `spins_gram` in [Gram](lean/Gram.lean), `Core.stir` in [StirMake](lean/StirMake.lean) |
| The linear term of each perturbation is close to its mean, on average over its amplitude | `Stir.drift_small` in [StirProbe](lean/StirProbe.lean) |
| The overlap array of a system, with the exact properties in `Shape` | [Drawn](lean/Drawn.lean), [StirMiss](lean/StirMiss.lean), `Stir.arr_shape` in [StirArray](lean/StirArray.lean) |
| The defect of each identity is at most the error of its perturbation, and the mean of that error over independent amplitudes | `Stir.defect_le` and `Stir.miss_mean` in [StirDefect](lean/StirDefect.lean) |
| One random tree serves all system sizes, and one subsequence serves countably many errors | [BushPush](lean/BushPush.lean), `exists_trees` and `common_subsequence` in [OneTree](lean/OneTree.lean) |
| All errors tend to zero in mean, and the arrays have synchronized limits wherever they tend to zero | `Series.err_tendsto` and `Series.exists_limit` in [SeriesLimit](lean/SeriesLimit.lean), with [Series](lean/Series.lean) |
| The limits keep the law of the tree overlap | `Series.limit_tree` in [SeriesTree](lean/SeriesTree.lean) |
| The perturbations change the mean log normalizer by at most a multiple of their total variance | `Series.level_near` in [SeriesFree](lean/SeriesFree.lean) |

The interpolated systems of Section 3 are sequences of this form, see the next tables.

**Interpolation.** Section 3 exchanges one Gaussian input for another in the lemmas on rows and coordinates. The next modules do this for a smooth potential of finitely many inputs, with any number of replicas.

| Step | File |
|---|---|
| The two inputs rotated into each other, and the slope of a replica average in the angle | [Blend](lean/Blend.lean), [BlendPart](lean/BlendPart.lean), [BlendFlow](lean/BlendFlow.lean) |
| The change of a replica average and of the mean log normalizer as integrals over the angle | `Blend.total` and `Blend.free_total` in [BlendRise](lean/BlendRise.lean) |
| Rules for replica averages, and the comparison of two energies at bounded distance | [Averages](lean/Averages.lean) |
| If the two covariances agree on the diagonal, both changes are at most a multiple of the mean distance of the covariances at two replicas | `Even.level_near` and `Even.free_near` in [Swap](lean/Swap.lean) |

**Two leaves of the reweighted tree.** To compare a row with its version on the tree, averages over drawn leaves are written with the marks along two branches.

| Step | File |
|---|---|
| The law of the marks along one branch and along two branches with a given common depth, independent of the masses | `Twofold.node` in [Branches](lean/Branches.lean), used in [Bush](lean/Bush.lean) |
| The same laws for marks mapped to a factor, and for sums of energies of independent marks | [BranchComp](lean/BranchComp.lean), [BranchAdd](lean/BranchAdd.lean) |
| Drawing the leaves first and the states afterwards | [LeafDraws](lean/LeafDraws.lean) |
| A replica average of a function of the common depths, times a function of the marks and states of two draws, as an average over the masses alone | `Bush.average` in [Turned](lean/Turned.lean) |
| If one part of the energy does not involve the state, its marks separate from the rest | `pair_split` and `pair_product` in [PairSplit](lean/PairSplit.lean), with [Mute](lean/Mute.lean) |

### Upper bound

`pressure_upper` in [UpperBound](lean/UpperBound.lean) says the following. Let $h$ be a bounded potential with three bounded derivatives in the scores, let the marks be independent with any law $\nu$, let the frames have rotation invariant laws, and let the number of rows divided by the dimension tend to $\alpha$. Then for every step path $q$ and every $\varepsilon>0$, for all large $N$,

$$\tfrac1N\,\mathbb E\log Z_N\le A(q)+\alpha\Phi(q)+\varepsilon .$$

There is no unproved input. The path and its cost are those of `Law.Path`, and the row term is the recursion `Law.chain` averaged over the marks. In the proof the trees get finer along the sequence, and the sizes are chosen after the trees.

**Systems of Section 3.** One system has rows that interpolate between the frame and the tree, and a Gaussian field on the frame with independent marks on the tree.

| Step | File |
|---|---|
| The kernels of the perturbation on such systems | [GramPoly](lean/GramPoly.lean) |
| Pairs of leaves on a tree with marks of two kinds | [Grove](lean/Grove.lean), [GroveBoth](lean/GroveBoth.lean) |
| One row against its version on the tree, for smooth tests of any number of replicas | `Rung` and the tests in [Coin](lean/Coin.lean), [Rung](lean/Rung.lean), [RungTest](lean/RungTest.lean), [RungFree](lean/RungFree.lean), [RungPush](lean/RungPush.lean), [RungMany](lean/RungMany.lean) |
| The interpolated systems, with their covariances and derivatives | [Rig](lean/Rig.lean), [RigCore](lean/RigCore.lean), [RigRow](lean/RigRow.lean) |
| They form a sequence to which Lemma 3 applies | [RigSeries](lean/RigSeries.lean), [SeriesFit](lean/SeriesFit.lean) |
| One perturbed system with any subset of its rows, and Lemma 4 for it | `Scene.compare` in [Scene](lean/Scene.lean), with [TurnedAll](lean/TurnedAll.lean) and [CropSplit](lean/CropSplit.lean) |
| Averages over two or three replicas as integrals over the ultrametric clock | [Track](lean/Track.lean), [TrackAvg](lean/TrackAvg.lean) |

**Lemma 5.** The tangent identity comes from rotations of the frame, applied to a finite system and then to the limits.

| Step | File |
|---|---|
| Rotation of the frame in one system | [Plain](lean/Plain.lean), [PlainPart](lean/PlainPart.lean), [PlainTurn](lean/PlainTurn.lean), [SceneTurn](lean/SceneTurn.lean) |
| The identity for one system, with its error | [SceneTangent](lean/SceneTangent.lean), [SceneNear](lean/SceneNear.lean) |
| Monotone matrix paths: selection of a convergent subsequence, and paths as covariances along the branches of a tree | [Helly](lean/Helly.lean), [LanesMono](lean/LanesMono.lean), [Climb](lean/Climb.lean) |
| Sequences on finer and finer trees, and their limits | [Sheeted](lean/Sheeted.lean), [March](lean/March.lean), [Settle](lean/Settle.lean), [Settled](lean/Settled.lean) |
| The identity for the limit paths, and the resulting supporting pair | [MarchTrace](lean/MarchTrace.lean), [MarchTangent](lean/MarchTangent.lean), [MarchPair](lean/MarchPair.lean) |

**The derivative along the interpolation.**

| Step | File |
|---|---|
| The derivative of a log normalizer when one Gaussian input is exchanged for another whose diagonal covariance may differ | [Swing](lean/Swing.lean), [SwingRise](lean/SwingRise.lean) |
| The same for the systems above | [SceneSwing](lean/SceneSwing.lean), [SceneFlow](lean/SceneFlow.lean), [SceneSeries](lean/SceneSeries.lean) |
| Its limit has the sign needed for the upper bound | [SceneChord](lean/SceneChord.lean), `Settled.pull_limit` in [MarchSlope](lean/MarchSlope.lean) |
| The choice of trees, sizes and amplitudes, and the inequality between the two ends | `Plan.change_le` in [Plan](lean/Plan.lean) |

**The two ends.**

| Step | File |
|---|---|
| Uniqueness of the rotation invariant law on frames | `Rotation.unique` in [FrameUnique](lean/FrameUnique.lean) |
| Gaussian integrals with a quadratic exponent, and the frame of a Gaussian array | [GaussTilt](lean/GaussTilt.lean), [GaussQuad](lean/GaussQuad.lean), [Polar](lean/Polar.lean) |
| A linear field on a frame against the Gaussian integral, with the event that the normalized Gram matrix is close to the identity | [FrameField](lean/FrameField.lean), [TightEvent](lean/TightEvent.lean) |
| The Gaussian recursion on the tree and its log determinants | [QuadStep](lean/QuadStep.lean), [QuadTree](lean/QuadTree.lean) |
| Sums over the levels of a tree as the integrals in the paper, and the limit of the bound | [TreeSum](lean/TreeSum.lean), [FieldValue](lean/FieldValue.lean), `Fits.cap_tendsto` in [FieldLimit](lean/FieldLimit.lean) |
| The end where rows and frame separate, and the end with the original rows | [SceneEnd](lean/SceneEnd.lean), [SceneRows](lean/SceneRows.lean) |
| The supporting pair of a step path | `Fits.exists_price` in [StepPrice](lean/StepPrice.lean) |
| Finer and finer trees that contain the jumps of a step path | [TreeGrid](lean/TreeGrid.lean) |
| The row term on a tree as the recursion of the paper, and its independence of the tree | [TreeChain](lean/TreeChain.lean), [StepMatch](lean/StepMatch.lean), [PathTree](lean/PathTree.lean) |

### Lower bound

`pressure_lower` in [LowerBound](lean/LowerBound.lean) says the following. Let $h$, $\nu$ and the laws of the frames be as in the upper bound, let $\alpha\ge0$, and take $\lfloor\alpha N\rfloor$ rows in dimension $N$. If $I\le A(q)+\alpha\Phi(q)$ for every step path $q$, then for every $\varepsilon>0$ and all large $N$,

$$\tfrac1N\,\mathbb E\log Z_N\ge I-\varepsilon .$$

There is no unproved input. The number of fitted scores is at least one.

The proof differs from the paper in two places. The number of rows is interpolated linearly between whole numbers, where the paper averages over a shift. The trees are fixed while the dimension grows, and the dimensions with a small increment are chosen after the tree.

**One more coordinate (Lemma 6).** The frame in dimension $N+1$ is that of a Gaussian array with one more row.

| Step | File |
|---|---|
| The overlaps of the larger frame to first order, and the laws of the two frames | [OneMore](lean/OneMore.lean), [Larger](lean/Larger.lean), [LargerLaw](lean/LargerLaw.lean) |
| Systems of rows that see a general frame, and one row against its version on the tree | [Band](lean/Band.lean), [BandTest](lean/BandTest.lean), [BandFlow](lean/BandFlow.lean) |
| The rotation between the two frames, with a linear field on the new coordinate, and the bound for its rate | [HoistForm](lean/HoistForm.lean), [Hoist](lean/Hoist.lean), [HoistFlow](lean/HoistFlow.lean) |
| The Gaussian integral over the new coordinate on a cube, uniformly over the trees | [QuadLow](lean/QuadLow.lean), [CubeLow](lean/CubeLow.lean), [Summit](lean/Summit.lean) |
| The two ends of the exchange | [TreeSwap](lean/TreeSwap.lean), [Knob](lean/Knob.lean), [SceneFlat](lean/SceneFlat.lean), [TwoSystems](lean/TwoSystems.lean), [RaiseEnds](lean/RaiseEnds.lean) |
| The inequality from $N$ to $N+1$, and its error as a constant times the small quantities | `Raise.step` in [RaiseStep](lean/RaiseStep.lean), with [Raise](lean/Raise.lean), and `Raise.loss_le` in [Loss](lean/Loss.lean) |

**The limit.**

| Step | File |
|---|---|
| The value of the Gaussian integral is at least the entropy term of the limit path | `Crown.low` in [Crown](lean/Crown.lean) |
| The price of a limit path is at least that of a step path, up to an error that vanishes | [SpinLow](lean/SpinLow.lean), `price_low` in [LowerPath](lean/LowerPath.lean) |
| Systems in all dimensions on one sequence of trees, and their changes by one row and by one dimension | [Floors](lean/Floors.lean), [RowBlend](lean/RowBlend.lean) |
| One more dimension adds at least the entropy term in the limit | [RaiseLow](lean/RaiseLow.lean) |
| The total increment, with its limit and a bound from below for all sizes | `Floor.gain_low` and `Floor.gain_floor` in [GainLow](lean/GainLow.lean) |
| The sum of the increments | [LevMeas](lean/LevMeas.lean), `Floor.quench_low` in [LowerBound](lean/LowerBound.lean) |

### Other inputs

**Cascades.** [LeafTree](lean/LeafTree.lean) and [LeafLaw](lean/LeafLaw.lean) build finite trees with a bounded terminal potential. [LeafValue](lean/LeafValue.lean) and [LeafInvariant](lean/LeafInvariant.lean) compute the change of normalizer and show that the depths keep their joint law under the tilt. [PathRecipe](lean/PathRecipe.lean) and [PathTransfer](lean/PathTransfer.lean) give the law of two paths sampled under the same disorder.

**Observations.** [Insertion](lean/Insertion.lean) and [Replica](lean/Replica.lean) pass from fixed replica moments to the shared normalizer and its logarithm. [ResponseLimit](lean/ResponseLimit.lean) identifies the limiting response entry in any joint weak limit satisfying its tests.

**Price.** [Price.md](Price.md) explains the ordered product argument, and [PriceCertificate](lean/PriceCertificate.lean) is its Lean form. [PriceReturn](lean/PriceReturn.lean) proves the reverse equations, [PriceStrict](lean/PriceStrict.lean) the strict sign and [PriceCost](lean/PriceCost.lean) the cost identity. No step assumes that matrices commute.

**Integration by parts on the frame.** [FrameIntegral](lean/FrameIntegral.lean) proves the exact weighted identity for a law on frames invariant under rotations.

## Theorem 7

`possible_laws_sure` in [MarkedFormula](lean/MarkedFormula.lean) is the theorem as the paper states it, with no unproved input. It combines `formula_sure`, which is Theorem 1, with `possible_laws_cost` in [Costform](lean/Costform.lean). [Marked](lean/Marked.lean), `possible_laws_marked`, is the first half of the proof, with the maximum tests in place of the price inequalities.

The setting is that of the paper: an $n\times d$ matrix with independent standard normal entries, $n/d\to\alpha\in(0,\infty)$, independent marks $\theta_i$ with law $\rho$ in a finite-dimensional space, and a rotation invariant law on orthonormal frames. The number of rows grows at least linearly in the index, and there is at least one fitted score.

`possible_laws_cost` and `possible_laws_marked` have a hypothesis `formula_holds` in place of the law of the marks. It says that for every bounded Lipschitz $H$, almost surely,

$$\tfrac1d\log Z\to\inf_q\{A(q)+\alpha\Phi(q)\}.$$

Step paths and $A$ are defined in [Marked](lean/Marked.lean), with the formulas of the paper. $\Phi$ is `value` in [Recur](lean/Recur.lean).

The conclusion is one event of probability one on which, for all laws $\nu$ on marks and scores at once, these are equivalent:

1. $I_{S,K}(\nu)\le V(S,K)$ for every piecewise linear schedule $S$ and every compatible price $K$;
2. some frames have joint empirical laws converging weakly to $\nu$ along the full sequence;
3. some frames have joint empirical laws converging weakly to $\nu$ along a subsequence.

Write $P(H)$ for the limit divided by $\alpha$, and $G(H)=\lim_{t\to\infty}P(tH)/t$. In `possible_laws_marked` the first condition is $\nu(H)\le G(H)$ for every bounded Lipschitz $H$. The steps of that half are these.

| Step | File |
|---|---|
| Logarithmic means, the recursion over steps, and its curvature bound | [LogMean](lean/LogMean.lean) |
| The recursion averaged over marks, and the curvature of the infimum over paths | [Recur](lean/Recur.lean) |
| A countable family of tests that decides weak convergence, with approximation from below | [Cones](lean/Cones.lean) |
| Size of a net, and a lower bound for the mass of a ball of frames | [Net](lean/Net.lean), [FrameBall](lean/FrameBall.lean) |
| The operator bound for the Gaussian matrix, almost surely from some size on | [OpBound](lean/OpBound.lean), [OpSure](lean/OpSure.lean) |
| Averages are Lipschitz in the frame, and the largest one is close to the log integral at low temperature | [Avg](lean/Avg.lean) |
| Order, growth along rays and the value at zero temperature, for any limit of the log integrals | [Limits](lean/Limits.lean) |
| Differentiability from the curvature bound, the penalized tilt, and concentration under it | [Approach](lean/Approach.lean), with `test_vector` from [Gradient](lean/Gradient.lean) |
| The equivalence, for any variational formula of this kind | [Feasible](lean/Feasible.lean) |

## Costs

[Sched](lean/Sched.lean) has the definitions. A schedule is a list of positive semidefinite increments $a_0,\dots,a_{m-1}$ with sum $I$, run in unit time each, so its clock goes from $0$ to $m$ and not from $0$ to $1$. A compatible price is given by nondecreasing coefficients $\lambda_j\ge0$ and $C\succ0$ through $K_t^{-1}=C+\int_t\lambda\,dS$. The structure `System` is a process with independent Gaussian increments of these covariances, with a mark and an independent uniform seed known at time zero. `System.cost` is $C_{S,K}$, `System.least` is $I_{S,K}$ and `Sched.budget` is $V$. Continuity of the process is not assumed, and the filtration may be larger than the one the process generates.

`system_exists` in [Exists](lean/Exists.lean) proves that every schedule has such a process. The main theorems hold for any choice of processes, one for each schedule.

| Result in the paper | Theorem |
|---|---|
| Theorem 7 | `possible_laws_sure` in [MarkedFormula](lean/MarkedFormula.lean) |
| (20), lost second moments along converging schedules | `least_lost` in [Lost](lean/Lost.lean) |
| Lower semicontinuity of $I_{S,K}$ along converging schedules, with no condition on second moments | `least_lsc` in [Lost](lean/Lost.lean) |
| The same two facts for the costs in Theorem 7 | `System.least_lost` and `System.least_lsc` in [Polygon](lean/Polygon.lean) |
| (21), the tests for one schedule and price, at any cost $b\ge0$ | `System.single_law` in [Costform](lean/Costform.lean) |
| (23), the cost of a step path in integral form | `integral_cost` in [IntegralCost](lean/IntegralCost.lean) |
| (22), $G(H)$ as an infimum over schedules and prices | `zero_temperature` in [Costform](lean/Costform.lean) |
| $G(H)$ is the almost sure limit of the largest average over frames | `maximum_sure` in [MarkedFormula](lean/MarkedFormula.lean) |

None of these has an unproved input. `zero_temperature` has as a hypothesis the order properties of $P$, which follow from Theorem 1 by `row_regular` in [Costform](lean/Costform.lean).

Equation (20) uses a second set of definitions, in [Flow](lean/Flow.lean). A `Clock` is a continuous nondecreasing matrix schedule on $[0,1]$ that ends at $I$ and may start at any $F\succeq0$. A `Price` is a continuous nondecreasing path of positive definite matrices, with no link to the schedule. A `Flow` is a process for a clock, with initial value of covariance $F$. The schedules in (20) need to converge only at each time, and the matrix $E$ need not be assumed positive. [Polygon](lean/Polygon.lean) shows that both sets of definitions give the same least cost for a piecewise linear schedule with a compatible price.

| Step | File |
|---|---|
| The cost as a sum over a grid, and its representation by predictable controls | [Predict](lean/Predict.lean), [Quad](lean/Quad.lean), [Compare](lean/Compare.lean) |
| Gaussian shifts, and the reward of a control against the recursion | [Shift](lean/Shift.lean), [Merge](lean/Merge.lean), [Control](lean/Control.lean), [Fit](lean/Fit.lean) |
| The cost of the frame as a finite sum of log determinants, and the budget of its schedule | [Scale](lean/Scale.lean), [LogDet](lean/LogDet.lean), [PathCost](lean/PathCost.lean), [PathSched](lean/PathSched.lean) |
| A law that passes every price inequality passes the maximum tests | [CostPass](lean/CostPass.lean) |
| The cooling limit for a fixed schedule and price | [Perturb](lean/Perturb.lean), [Push](lean/Push.lean), [Cool](lean/Cool.lean), [Cooled](lean/Cooled.lean) |
| Feedback controls that reach the recursion | [Flat](lean/Flat.lean), [Feed](lean/Feed.lean), [Ctrl](lean/Ctrl.lean), [Pick](lean/Pick.lean), [Reach](lean/Reach.lean) |
| Laws of increments and controls on a grid, their realization on a process, and their weak limits | [Walk](lean/Walk.lean), [Record](lean/Record.lean), [Plans](lean/Plans.lean), [PlanLimit](lean/PlanLimit.lean) |
| Continuous schedules and prices, their grids, and the limit of the costs | [Flow](lean/Flow.lean), [FlowPlan](lean/FlowPlan.lean), [Lost](lean/Lost.lean), [Polygon](lean/Polygon.lean) |
| Separation of a law from the laws of smaller cost | [Separate](lean/Separate.lean) |
| Gaussian variables indexed by a Hilbert space, and the process of a schedule | [Isonormal](lean/Isonormal.lean), [Exists](lean/Exists.lean) |

## Trimming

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

## Theorem 9

[HiddenRisk](lean/HiddenRisk.lean) states the theorem for the model of the paper, with no unproved input.

The rows $x_i$ are independent standard Gaussian vectors in dimension $d$, $n/d\to\alpha\in(0,\infty)$, and $u^2=1/\alpha$. For each size there is a frame $W_*$ of $k$ hidden directions, called `W₀`. The labels are $y_i=\phi(W_*^\top x_i,\epsilon_i)$ with a jointly measurable $\phi$ and independent noise of any law $\eta$ on any measurable space. They take values in a finite-dimensional space, and $\mathbb E|Y|^4<\infty$. The number of rows grows at least linearly in the index, there is at least one fitted score, and $k+r\le d$, so that frames with every overlap exist. Nothing is assumed about how the data of different sizes are coupled.

`Feasible Z u` is the set $\mathcal H$ of laws of $(G,Y,Z)$, defined by the price inequalities of Theorem 7 with the mark $(G,Y)$. `merge R ξ` is the law $\xi_R$ of $(Y,R^\top G+(I-R^\top R)^{1/2}Z)$, and `overlaps k r` is $\mathcal R$.

| Theorem | Conclusion |
|---|---|
| `hidden_laws` | Part 1. Almost surely, for all laws $\nu$ at once: $\nu=\xi_R$ for some $R\in\mathcal R$ and $\xi\in\mathcal H$ if and only if $\nu$ is a weak limit of labels and scores along a subsequence, and then it is approached along the full sequence in $W_2$. The same at each fixed $R$, for frames with $W_*^\top W=R$ and for frames with $W_*^\top W\to R$ |
| `hidden_fit`, `hidden_fit_sure` | For a prescribed law, a measurable rule picks a frame from the labels and the matrix alone. For every law of part 1 its fits converge in $W_2$ almost surely |
| `hidden_risk` | Part 2. Almost surely, for all continuous $h$ with $-c(1+\lvert y\rvert^2+\lVert z\rVert^2)\le h(y,z)\le c$ at once, the conclusions in the structure `BestScores` of [FreshScore](lean/FreshScore.lean) |

`BestScores` has these parts: the value $v_h(R)$ is an attained maximum over $\mathcal H$; $v_h$ is continuous; the best average score with overlap $R$ is attained; it converges to $v_h(R)$ uniformly in $R$, which is equation (24); the best average score over all frames converges to $\max_Rv_h(R)$; every limit point $R$ of the overlaps of asymptotic maximizers maximizes $v_h$; and along such a subsequence the mean score at a new observation tends to $\mathbb E\,h(Y,R^\top G+(I-R^\top R)^{1/2}Z_0)$ with an independent $Z_0\sim N(0,I_r)$.

| Step | File |
|---|---|
| A frame splits into its overlap and a residual frame, also when $I-R^\top R$ is singular | [Overlap](lean/Overlap.lean) |
| Hidden scores and labels are marks, independent of a Gaussian matrix with $k$ fewer columns | [TeacherLaw](lean/TeacherLaw.lean) |
| Averages of a function with a finite second moment converge completely | [FourthMoment](lean/FourthMoment.lean), [CompleteAverage](lean/CompleteAverage.lean) |
| Convergence in $W_2$ is weak convergence with second moments | [WeakMoment](lean/WeakMoment.lean) |
| From independent sizes to every coupling, by the second Borel–Cantelli lemma | [FreeCoupling](lean/FreeCoupling.lean) |
| The empirical laws of the marks converge in $W_2$ | [SureMarks](lean/SureMarks.lean) |
| Laws with bounded second moments are relatively compact, and contain all empirical laws at large sizes | [SquareBall](lean/SquareBall.lean) |
| Each law of Theorem 7 is approached in $W_2$, by Lemma 8 at fixed marks, and a measurable fit | [QuadFit](lean/QuadFit.lean) |
| All of them on one event, by a countable dense set | [AllFit](lean/AllFit.lean) |
| $\xi_R$ depends continuously on $R$ and $\xi$, weakly and with second moments | [OverlapLaw](lean/OverlapLaw.lean) |
| Part 1 on the event of `AllFit` | [LabelLaws](lean/LabelLaws.lean) |
| Uniform convergence from convergence along sequences | [SequenceUniform](lean/SequenceUniform.lean) |
| Equation (24), the maximum over all frames, and the limits of the overlaps | [BestLimit](lean/BestLimit.lean), [BestRisk](lean/BestRisk.lean) |
| The score at a new observation | [FreshScore](lean/FreshScore.lean) |
| The example of a nonconvex set of laws | [Nonconvex](lean/Nonconvex.lean) |

`not_convex` in [Nonconvex](lean/Nonconvex.lean) is the example after the theorem. For $k=r=1$, $Y=G$ and $u^2<2-4/\pi$ the laws of $(G,G)$ and $(G,-G)$ have the form $\xi_R$ with $\xi\in\mathcal H$, and their equal mixture does not. The mixture fails the test for one segment with the constant price $I$.

## Equation (25)

`value_formula` in [ValueFormula](lean/ValueFormula.lean) is the formula of the paper, with no unproved input. Let $h$ be bounded and continuous, $u^2=1/\alpha$, $\mathbb E|Y|^4<\infty$ and $R\in\mathcal R$. Then $v_h(R)$, the largest value over $\mathcal H$, is attained and is the infimum over all `Coefficients (1 - Rᵀ * R)` of

$$\mathbb E f_Y(0,R^\top G)+\frac1{2\alpha}\int_0^1\mathrm{tr}\Big[M(t)\Big(C+\int_t^1\lambda(s)M(s)\,ds\Big)^{-1}\Big]dt .$$

The statement concerns $\mathcal H$ only, so it needs no observations. `value_inf` writes it with an infimum, and `value_all` adds the maximum over $R$, the dual form of the conjecture that the paper cites.

`Coefficients Q` in [StepCoefficients](lean/StepCoefficients.lean) consists of a partition of $[0,1]$, step functions $M\succeq0$ with integral $Q$ and $\lambda\ge0$ nondecreasing on it, and $C\succ0$. `cost` is the integral above for these functions. `back` in [BackwardValue](lean/BackwardValue.lean) is $f_y(0,x)$: it starts from $\sup_z\{h(y,x+z)-z^\top C^{-1}z/2\}$ and takes the logarithmic mean of mass $\lambda$ over each interval, from the last to the first.

| Step | File |
|---|---|
| Equation (22) with the recursion in place of the process | [ScheduleForm](lean/ScheduleForm.lean) |
| Costs under $M=TST$ for a symmetric $T$, singular or not. No reduction to the range of $T$ is needed: one direction adds $\delta I$ to the terminal matrix, the other passes to the limit in $(TC^{-1}T+\kappa I)^{-1}$ | [Congruence](lean/Congruence.lean) |
| The cost integral as a sum over the intervals | [StepCoefficients](lean/StepCoefficients.lean) |
| The formula for bounded Lipschitz scores | [BackwardValue](lean/BackwardValue.lean) |
| The largest average over the feasible laws is attained and equals the value in (22) | [OverlapValue](lean/OverlapValue.lean) |
| Lipschitz functions that decrease to a bounded continuous one | [Majorant](lean/Majorant.lean) |
| The formula for bounded continuous scores | [ValueFormula](lean/ValueFormula.lean) |

## Corollary 10

[AnyLabels](lean/AnyLabels.lean) states the corollary for the model of Theorem 9 with real labels $Y=\phi(G,\epsilon)$ of any law, with no unproved input. The other hypotheses are those of Theorem 9, without the fourth moment.

`Coded Z u` in [CodedLabels](lean/CodedLabels.lean) is the set of laws of $(G,Y,Z)$ that pass the tests of Theorem 7 when $Y$ is represented by $\arctan Y$. `coded_mark` proves that their mark $(G,Y)$ has the law of the model.

| Theorem | Conclusion |
|---|---|
| `any_laws` | Almost surely, for all laws $\nu$ at once: $\nu=\xi_R$ for some $R\in\mathcal R$ and $\xi$ in `Coded Z u` if and only if $\nu$ is a weak limit of labels and scores along a subsequence, and then it is approached weakly along the full sequence. The same at each fixed $R$, for frames with $W_*^\top W=R$ and for frames with $W_*^\top W\to R$ |
| `any_fit`, `any_fit_sure` | For a prescribed law, a measurable rule picks a frame from the labels and the matrix alone, and for every law above its fits converge weakly almost surely. The rule compares the laws of $(\arctan Y,\cdot)$ |
| `any_risk` | Almost surely, for all bounded continuous $h$ at once, all parts of `BestScores` hold with the original label, and $v_h(R)$ is given by formula (25) with the original label for every $R\in\mathcal R$ |

The proof applies Theorem 9 and formula (25) to the label $\arctan Y$. The upper and lower bounds for the best scores need only weak limits, so they pass to $Y$ directly. Clipping enters in formula (25) alone. The paper clips in both places.

| Step | File |
|---|---|
| The clipped decoder is continuous and correct on retained labels, with the tail limit for every real label law | [Labels](lean/Labels.lean) |
| Errors pass through suprema and infima | [LabelTransfer](lean/LabelTransfer.lean) |
| Weak limits of coded laws decode to weak limits, because $\arctan$ is an embedding, and every feasible law of coded marks is the code of a law | [CodedLabels](lean/CodedLabels.lean) |
| Uniform convergence, the maximum over all frames and the limits of overlaps from two bounds along sequences. Theorem 9 uses this file too | [BestLimit](lean/BestLimit.lean) |
| The possible laws and the best scores with the original label | [CodedRisk](lean/CodedRisk.lean) |
| Formula (25) with the original label | [CodedFormula](lean/CodedFormula.lean) |
| The corollary for the model | [AnyLabels](lean/AnyLabels.lean) |

## Reading an axiom report

A report lists the axioms behind one theorem. It says nothing about whether the hypotheses hold for the random frames of the paper. Check the types of the structures named above for that.
