# AI disclosure

*The first section reproduces the AI disclosure of the paper (version of 23 December 2026). Section and theorem numbers refer to the paper.*

## Disclosure in the paper

The research leading to this paper, the writing of the paper and its formalization used AI systems extensively.

- OpenAI's ChatGPT and Codex were used for proposing and revising arguments. The arguments of Sections 5–7 were proposed by AI systems and rewritten with AI assistance.
- Anthropic's Claude was used for rewriting the argument in its present form and for adversarial refereeing of the proofs.
- The original Lean formalization described in Section 1.6 and Appendix C was written by Anthropic's Claude (Opus 5.5) at the author's request, reusing Lean files from the author's earlier project *Sphere recognition from spherical midsets*. Claude also revised the proofs of this paper so that they follow the formalized proofs.
- OpenAI Codex contributed the exact-sequence proof in Appendix A, the direct proofs of C7–C9, their integration into the Lean project, the formal proof of P4, the ball-cover construction of Appendix B and its implementation in Lean, the direct recognition argument of Section 9, the carrier criterion in Section 10, the proof of Bing's theorem in Section 11 including the disjoint-arc argument, their Lean proofs, verification scripts and revisions to the exposition. The present revision incorporates a further Codex audit, the proof of Theorem 11.2(a) without circle separation, and additional Lean tests of the hypotheses and dependencies.

The author understands some parts of the argument and is working to understand all of it. No human expert has yet checked the proofs, and AI-based refereeing is not a substitute for such a check. The author has not yet reviewed all of the Lean code.

The formal proof of Theorem A and the construction of the ordered nerve model are described in Appendix C. The correspondence between the formal definitions and the mathematical text still requires human review. The Warsaw circle illustration and the comparison with oriented nerve cochains are mathematical arguments outside the Lean development.

## This repository

- OpenAI Codex converted the test files to the Lean module system and wrote `Challenge.lean`, `Solution.lean`, the comparison configuration, the metadata and the packaging checks.
- Claude Opus 5.6 audited the project on 25–26 December 2026 ([report](reports/2026-12-26-ai-referee-report.md)), then prepared this repository: its documents, the continuous-integration workflow and small path changes in the scripts. It changed no Lean file. The audit is an AI review. Another Claude model wrote part of the code it reviews.
