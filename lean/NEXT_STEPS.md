# Review priorities after integration

The direct metric result and Bing's characterization each have a theorem with the intended full hypotheses. The earlier conditional wrappers remain available. The following checks are useful for a human referee.

1. Read the two Mathlib-only specifications before the implementation. Compare `scripts/review/Spec.lean` and `scripts/ExternalTarget.lean` with Theorem A and Input P6. The metric statement has no connectedness hypothesis. The Kline statement includes connectedness and local connectedness.
2. Inspect the distinction between the two parts of Theorem 11.2. In `CircleMidsets/Bing/Exposure.lean` the bad transition is fixed even at the limit. In `Characterization.lean` the contradiction uses separation once. Follow the proof through `union_of_kline` and `cuts_of_kline` before consulting `sides_of_kline`.
3. Compare `Bing.criteria Bing.round` with the unknown-space input to `recognize` in `Bing/Round.lean`. The graph records names, while the printed proof in `../verification/Referee.log` records the specialization.
4. Check the carrier converse and Appendix B's ordered-to-oriented cochain comparison. The concrete model suffices for all Lean applications without that comparison.
5. For reproducibility follow `VERIFICATION.md`. Use a new empty log directory for each build. The negative tests should fail on the altered inputs and accept the baseline.

The statements concern the circle-midset problem. No claim about sphere midsets in dimension three or higher follows from the checks.

