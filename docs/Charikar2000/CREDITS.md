# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper.
- Formalization: Claude Code 2.1.358, in the VS Code extension, in one session. The model of the main session and of the
  sub-agents was Claude Opus 5.6 (`claude-opus-5-6`), except for one sub-agent, which ran on Claude Opus 5.5
  (`claude-opus-5-5`).
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, version 4.8.3, with the
  conventions of the collection. The choices that they leave open were made without questions to the maintainer: every
  claim that the paper makes itself is stated and proved, the running times are theorems about programs of a machine
  defined here, and the misprinted duals are stated in corrected form.
- Review: no person has reviewed the proofs. Sub-agents other than the writers, with Claude Opus 5.6, checked the
  statements against the pages of the paper, compared the proofs and the programs with the paper's arguments, and checked
  the report, with its findings and its account of the literature, against the pages, the Lean code and the sources.

## First formalization (2026-12-26)

How it was made:

- The main session read the pages of the paper, which has no TeX source, wrote the inventory of its claims, the
  definitions, the machine, and the statements, with the Challenge. A sub-agent compared the statements with the pages,
  and its corrections were applied before the proofs.
- The main session proved Sections 1 to 6, the theory of the machine, the greedy programs with their running times, and
  the program for disjoint sets.
- A sub-agent found and proved the polynomial-time program for `d(G)`.
- A sub-agent compared the proofs and the programs with the paper's arguments, and the recorded routes with the pages.
  Its findings led to the present form of the second part of Theorem 3, for every `c` that maximizes the optimal value,
  and to corrections of docstrings and routes.
- The main session ran the audit of the axioms, the route check and Comparator, and wrote the report, the README and the
  metadata of the submission.
- A sub-agent searched the literature. Two others checked the report and the README: one the findings, the readings and
  the departures against the pages and the Lean code, the other the account of the literature against the sources. Their
  corrections were applied.
- The sub-agent on Claude Opus 5.5 looked into questions around the paper. It checked the claims of the report's
  Section 11 on the number of values of `c` and on disjoint sets.

Figures, from the start (2026-12-26 07:14 PST) to the commit that completes [`REPORT.md`](REPORT.md) (2026-12-26 09:20
PST):

- Elapsed time: 2.1 h, of which the last 45 minutes were mostly spent waiting for one sub-agent.
- Sub-agents: 7, at most 3 at once, with 1.9 h of work in all; none was resumed.

| | Tool calls | Output tokens | Input tokens | Cache reads |
| --- | --- | --- | --- | --- |
| Main session | 277 | 0.56 M | 1.63 M | 44 M |
| Sub-agents | 415 | 0.65 M | 2.72 M | 41 M |

- Model calls: Claude Opus 5.6, 205 by the main session and 118 by sub-agents; Claude Opus 5.5, 101 by a sub-agent.

The figures come from the transcript of the session (`session_stats.py` of the skill). They leave out what came after
that commit: these credits, the metadata of the submission and the last checks.
