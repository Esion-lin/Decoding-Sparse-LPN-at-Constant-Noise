# Decoding Sparse LPN at Constant Noise

Lean 4 proofs for the paper of the same title. The source uses Lean 4.36.0 and the mathlib revision pinned in `lake-manifest.json`.

```sh
lake exe cache get
./verify.sh
```

The script elaborates every paper module from source with warnings treated as errors, checks the public theorem list against `#print axioms`, and rejects dependencies outside Lean's standard propositional extensionality, classical choice and quotient soundness.

## Correspondence with the paper

| Paper result | Checked statements | Scope |
| --- | --- | --- |
| Theorem 1 | Profile.profile_contraction, Profile.profile_lifts | Finite profile identity and coefficient recovery. The tensor-contraction algorithm and resource bounds are outside the formal proof. |
| Lemma 2 | ExactWeight.parity_bias, ExactWeight.parity_odd_lower, ExactWeight.bias_as_tally | Both inequalities for uniform exact-weight rows, including their constants. |
| Theorem 3 | Likelihood.exact_weight_competitor, Likelihood.far_competitor | Single-competitor and far-ball bounds. Uniform asymptotics over all competitors remain open in Lean. |
| Proposition 4 and Theorem 10 | Descent.total_gain, Descent.confined | Gain and confinement identities. The random basin estimate and operational complexity remain outside the formalization. |
| Theorem 5 | Decoding.restricted_row_count, Decoding.anchor_recovery | Retained rows and deterministic readback. The batched ML probability bound remains on paper. |
| Corollary 6 | Scales.retention_bounds, Scales.stretched_saving, BlockWidth.triple_log_choice | Retention, the stretched exponent limit, and the explicit real block-width inequality with constant ε/2. Integer rounding and the full algorithmic corollary remain on paper. |
| Theorem 7 | Scales.logarithmic_constant, PairShell.pair_character_mean, ReservedBatches.simultaneous_miss | Leading-scale conversion, the exact shell character, and simultaneous amplification for a fixed host. The overlap estimates and random-host hypotheses remain on paper. |
| Theorems 8 and 14 | Tree.expose_prefix, Tree.convolution_smoothing, Tree.stable_error | Prefix and convolution estimates. Adaptive matching, resource analysis and the full decoding guarantee remain on paper. |
| Proposition 9 | PairChecks.double_fiber, PairChecks.critical_moments, PairChecks.critical_hit_probability | Exact finite moments and hit probability. The full algorithms and search-to-decision reduction remain on paper. |
| Theorem 11 | Reservoir.tilted_overlap, PairShell.pair_character_mean | Tilted overlap identity and exact character average. Concentration on the raw sample remains on paper. |
| Corollary 12 | Isolation.include_count, Isolation.weighted_error | Finite thinning and collision-mass bounds. Final voting probability remains on paper. |
| Lemma 13 | Spectrum.inversion, Spectrum.table_transform, Spectrum.conditional_sign_error | Fourier identities and division of signed by unsigned mass. Uniform random-host estimates remain on paper. |

All names above have the additional namespace prefix `SparseLPN.`. The reserved-batch bound counts tuples of independent uniform batch choices. The finite batch space may encode the underlying row sequences, allowing multiple batches to have the same XOR sum.
