# Tracking a bit that rarely switches

[Lean proofs](lean/) · [Scope and assumptions](lean/SCOPE.md) · [Axiom checks for 66 declarations](lean/VERIFICATION.md) · [Replay instructions](lean/REPLAY.md)

How many memory states does a device need to approach the accuracy of a Bayesian filter? A hidden bit switches with probability $r$ at each update. The device sees a noisy observation, updates its finite state and then predicts the bit. It may use fresh random coins. The state must hold everything the device remembers.

For channel error $\eta$, the paper gives the sharp nearly-Bayes coefficient $2/\log((1-\eta)/\eta)$ multiplying $\log(1/r)$ in the state budget. The order of limits matters. First let $r$ decrease to zero at a fixed relative error tolerance, then send the tolerance to zero.

At fixed tolerance, the paper gives a sharp curve for symmetric sign-decoded counters. It also identifies the general optimum above a channel-dependent threshold. Below that threshold, the general optimum remains open.

<!-- mathematical-illustration -->
## Is that first 1 a glitch or a real switch?

A sensor has reported zeros for a long time. A lone 1 arrives, then more zeros. Later the 1s keep coming. Try adding one for a 1 and subtracting one for a 0, stopping at either end of a short scale. Guess 1 whenever the count is zero or higher. A longer scale can absorb the glitch, but now it takes more evidence to change your mind.

The paper asks how many states a tracker needs to approach the accuracy of a Bayesian filter that uses the entire observation history. When switches become rare and the allowed relative error above that benchmark then shrinks to zero, the paper gives the sharp leading state count, even for randomized trackers. At a fixed tolerance it solves the tradeoff for a class of symmetric counters. The general optimum remains open below a threshold set by the noise level.

![One spurious 1 fools the three-state counter, while the seven-state counter ignores it and then responds later to a real switch.](docs/intuition/motion.gif)

The highlighted mistakes come from one illustrative sequence with both counters starting at their lower limits.

[Reproduce the animation](docs/intuition/make_motion.py)
<!-- /mathematical-illustration -->

## Preprint

[Samuil Petkov](https://orcid.org/0009-0009-9889-253X), École normale supérieure, Université PSL, Paris, France. [*State complexity of rare-switching tracking: universal bounds and sharp counter tradeoffs*](https://hexagonmath.org/abs/2611.00656v1). Hexagon 2611.00656v1, 19 November 2026. [PDF](https://hexagonmath.org/pdf/2611.00656v1) · [LaTeX](paper/main.tex)

## Reproduce the comparison

The full suite was tested with Python 3.14. In a virtual environment, run these commands from the repository root. Leave assertions enabled.

~~~sh
python -m pip install -r requirements.txt
python -B run_checks.py
~~~

To see the numerical coefficients, run the threshold program separately.

~~~sh
python -B checks/check_thresholds.py
~~~

For $\eta=0.3$ the threshold is approximately 0.533556. The calculation illustrates why the two tolerance regimes differ.

| Relative excess error | Counter coefficient | General devices |
| --- | ---: | --- |
| 0.25 | 1.832737 | Lower bound 1.769203, with a gap to the counter construction |
| 1 | 1.488469 | The optimum equals the counter coefficient |

[The threshold calculation](checks/check_thresholds.py) uses floating-point bisection and checks the preprint's rounded values. The remaining programs use rational arithmetic.

| Program | What it checks |
| --- | --- |
| [Binary channel gain](checks/check_bsc_gain.py) | 243 gain identities and a three-state device with stationary error 23/94 |
| [Counter dynamics](checks/check_counter.py) | 12 stationary examples, including the Poisson equation for the frozen signal |
| [Passage time](checks/check_memory_passage.py) | 56 comparisons using recurrences, interval products and a homogeneous formula |
| [Geometric interruption](checks/check_memory_discount.py) | 12 discounted passage and stationary occupation examples, with separate sign and MAP decoders |
| [Cut balance](checks/check_memory_barrier.py) | 24 thresholds across 12 examples, including an inward acceptance probability of one in a million |

The finite checks do not prove the asymptotic bounds or repeat the search over automata in the numerical remark.

## Source and reuse

The [paper sources](paper/) reproduce the [Hexagon deposit](https://hexagonmath.org/src/2611.00656v1) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) with the contact email omitted. To build the article, run `latexmk -pdf main.tex` in `paper/` with a TeX Live installation. The manuscript retains its AI-use disclosure.

The Python files are separate research supplements. This repository makes no additional license grant for them.
