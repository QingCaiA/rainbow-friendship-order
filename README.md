# Rainbow quota thresholds for friendship graphs

[中文说明](README.zh-CN.md) · [Research note](PROOF.md) · [Declaration map](CLAIMS.md) · [Prior work](PRIORITY.md) · [Kernel transcript](verification/check.txt)

A friendship graph $F_t$ consists of $t$ triangles sharing a centre and no other vertex. Its rainbow quota threshold has the same order as for one triangle, for every fixed $t\ge1$. A rainbow copy requires pairwise distinct colours on all its edges across all triangles. Extra edges are allowed.

The threshold satisfies

$$
g(F_t,k)=\Theta_t\left(\sqrt{\frac{k^3}{\ln k}}\right).
$$

Here $g(H,k)$ is the least $N$ such that for every $n\ge N$ and every ordered vector of $k$ nonnegative counts summing to $\binom n2$, there is an edge colouring of $K_n$ with exactly those counts and no rainbow $H$. A zero count leaves the corresponding colour unused. The value is infinite if there is no such threshold.

## The matching lower bound

[Wu and Yan, Definition 1.3, Question 1.5 and Theorem 1.9](https://arxiv.org/pdf/2309.05606v1#page=2) give the general problem and the known upper order. The triangle case and the [two-blade case](https://github.com/QingCaiA/rainbow-windmill-budgets/tree/45f0090aa2c9331c2f289942dd245c82855d8043) already have matching bounds. **The new lower bound here concerns every fixed $t\ge3$**, improving the previous $k^{4/3}$ order lower estimate for these graphs.

Write $f(k)=\sqrt{k^3/\ln k}$. There is a positive integer $L_t$, independent of $k$, such that for all sufficiently large $k$,

$$
f(k)/L_t<g(F_t,k)\le 801f(k).
$$

| Lean declaration | Meaning |
|---|---|
| [Graph.three_blades](Rainbow/Order.lean#L68) | Seven vertices and nine pairwise different edge colours |
| [Graph.friendship_order](Rainbow/Order.lean#L48) | Two bounds on the least eventual threshold for each fixed positive number of blades |
| [Graph.wind_forcing](Rainbow/Order.lean#L24) | A realizable vector at one order forces a rainbow copy in every realization |
| [Layer.windmill_mass](Rainbow/MassBound.lean#L117) | A finite estimate on the total size of the small colour classes |

The proof permits arbitrary local colour degrees. It groups centres by the size of a monochromatic star whose leaves omit the star colour from their local lists. A weighted count of pairs seen from a common vertex controls the cost of small edges between groups. [Sections 4–6](PROOF.md#4-compare-a-band-with-one-vertex) explain where the single logarithmic factor comes from.

These are order bounds. The best constants, growing $t$ and a classification of all degeneracy-two graphs are outside the claims. We know of no earlier matching lower bound for $t\ge3$ in this model. The [search record](PRIORITY.md) discusses limitations, including gaps in citation indexing. Worldwide priority and first formalization are unconfirmed. This AI-assisted research note has not undergone peer review.

## Reproduce

Use Git, Python 3.10+ and [elan](https://github.com/leanprover/elan). The [toolchain](lean-toolchain) selects Lean 4.19.0, commit `6caaee842e94`. The [manifest](lake-manifest.json) fixes mathlib at [c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) and pins eight additional packages. With a new checkout, obtain the dependencies and the relevant mathlib build products, then run the verifier.

~~~sh
git clone https://github.com/QingCaiA/rainbow-friendship-order.git
cd rainbow-friendship-order
lake exe cache get Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Data.Finset.Card Mathlib.Data.Finset.Max Mathlib.Data.Finset.Prod Mathlib.Data.Finset.Range Mathlib.Data.Finset.Union Mathlib.Data.Fintype.Basic Mathlib.Data.Fintype.Card Mathlib.Data.Fintype.Option Mathlib.Data.Fintype.Prod Mathlib.Data.Nat.Choose.Basic Mathlib.Data.Nat.Find Mathlib.Data.Nat.Log Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
python verify.py
~~~

With existing clean pinned package checkouts and their build products, use the command below from the repository root. This is the mode used for the archived run. For a new transcript add `--record`.

~~~sh
python verify.py --packages PATH_TO_PACKAGES
~~~

[verify.py](verify.py) checks the input hashes, toolchain, package revisions and tracked package changes. It compiles the entire local library serially into an empty temporary directory, with warnings treated as errors. [Audit.lean](Audit.lean) prints the main definitions, named theorem signatures, their axioms and selected proof terms, and checks all project declarations transitively. [Replay.lean](Replay.lean) submits the project declarations to Lean's kernel in a fresh environment containing only external imports. Prebuilt upstream dependencies are reused. The verifier rejects missing declarations, project axioms, unsafe or partial declarations and conflicting duplicates.

The [recorded check](verification/check.txt#L1786) found only `propext`, `Quot.sound` and `Classical.choice` in the transitive axiom union. The [kernel replay](verification/check.txt#L1840) accepted 49 modules with 818 distinct declarations, including 625 theorem declarations. The audit covers 213 explicitly named public theorems and lemmas. [Both threshold signatures](verification/check.txt#L836) appear together in the log.

The expected last line is `PASS all checks`. See the [complete output and SHA-256 list](verification/check.txt). [NOTICE.md](NOTICE.md) records reuse, authorship and licensing. Code is MIT. The research note and explanations are CC BY 4.0.

Published by QingCaiA with research, Lean implementation, verification and writing contributions from OpenAI Codex.
