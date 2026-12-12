# What a corner sensor can recover

[Image lab](readout.html) · [Technical notes](method.md) · [Left to Solve](https://lefttosolve.com/p/mo-462058) · [Receipt 89884](https://lefttosolve.com/api/submissions/0c82d0f80fe953ab3bb30948)

A sensor designer could use this model to test whether two proposed binary patterns give an indistinguishable signal. It can also indicate how long a measurement must be and how many altered readings it can tolerate. The experiment assumes a very specific sensor and complete data. It has no calibration against a physical scanner or clinical images.

The [MathOverflow question](https://mathoverflow.net/questions/462058) by GSofer asks whether closed walks at one corner identify an arbitrary binary image on the quarter-plane. Start at (0, 0). Take unit steps in the grid, never crossing an axis, then return to the start. Count marked visits, including repeats and both endpoints. At each even length the sensor reports the histogram for **every ordered return walk**. Interchanging the two axes always preserves the data.

**The general question is open in this work.** The proposed [reduction](reductions/mo-462058.R1.H2.R1.lean) and the [H1](proofs/mo-462058.R1.H2.R1.H1.lean) and [H2](proofs/mo-462058.R1.H2.R1.H2.lean) proofs passed the project's local checker. The remote receipt covers the reduction alone. Its live status is available at the link above. The [reduction](reduction-verdict.json), [H1](H1-verdict.json) and [H2](H2-verdict.json) verdict files document local checks. H3 concerns incomparable folded counts. H4 concerns mixed orientations. The additional results below constrain those cases.

## Try the model

Save [readout.html](readout.html) locally and open it in a modern browser. The comparison runs offline and the pattern data stay on the device. Edit the cells or try a preset.

- **Two marks.** The masks agree at every length below 20. At 20 steps there are 987,369,656 returns. A minimum of 2,800 replacements turns one histogram into the other. With 1,399 or fewer altered readings per candidate they cannot be confused. With 1,400 a single observation fits both. Click the button to see a witness.
- **One mark versus three.** The two complete histograms agree through length 28. They differ at 30. The folded profile counts disagree already at radius 14.
- **Mixed orientations.** Contributions from different pairs cancel at length 10. The two patterns become distinguishable at 12.
- **Radius five.** All histograms agree through length 14 while the inner masks disagree in both orientations. With 16 steps, 470 substitutions turn one histogram into the other. Try a budget of 234 then 235.
- **Mirror images.** Every possible length gives the same histogram.

These counts reflect exact complete data. A sample of walks is a different statistical problem. Even a small grid can generate billions of walks. The software uses dynamic programming and exact integer arithmetic.

### Decode a measurement

[decode.py](decode.py) takes full exact histograms, one object per even length beginning at zero. Each object maps the number of marked visits to the number of walks with that reading. Omit zero-frequency bins. [The example](sensor-example.json) contains the first nine histograms for the radius-five preset. The program first matches the two raw moments, then regenerates every histogram for each candidate before projecting to the requested radius. The result identifies all 21 sites through radius five up to global reflection. Arbitrary values farther out can be present in the simulated data.

Run these examples in this directory using Python 3.10 or later. Only the optional browser test needs additional packages.

~~~sh
python readout.py --radius 7 --length 20 --errors 1400
python decode.py --input sensor-example.json --radius 5
python orientations.py --input corner-example.json --radius 7
python orientations.py --image "[[7,0],[4,3]]" --through 18 > shorter.json
python orientations.py --input shorter.json --radius 7
~~~

[corner-example.json](corner-example.json) lists two integer arrays. Entry k in each array gives the sum of readings or the sum of squared readings at length 2k. The first entry is the length-zero observation. The first 11 entries determine a single image through radius seven up to reflection. The first 10 entries leave two possibilities. The program verifies every returned candidate by regenerating both arrays.

Use [orientations.py](orientations.py) for short exact prefixes through at most 32 steps. The input bounds and a search limit keep the computation manageable. If a limit is reached the program stops without a uniqueness verdict. The list includes all candidates compatible with the supplied two moments at the requested radius, modulo reflection. More histogram information could remove some of them. If only the histogram totals are available, use [recover.py](recover.py) to recover the counts in each reflected pair.

~~~sh
python recover.py --image "[[6,8]]" --radius 15 > totals.json
python recover.py --totals totals.json
~~~

The result lists feasible profiles. On diagonal shell n, entry i counts marks among (i, n−i) and (n−i, i), counting a diagonal pixel just once. The profiles include zero counts for unmarked sites. The search limits on the first-moment solver are explicit. An error on a large instance gives no answer.

## Results and scope

| Observation | What follows | Evidence |
|---|---|---|
| First moments, ordered reflected-pair counts | Equal observations force equal counts on every pair. | [Lean H1](FoldOrder.lean) |
| Common folded profile, all unpaired marks of the first image on the same side | Second moments through length 2(r + floor((r−1)/2)) determine orientation through radius r. Two marks attain the bound for every r ≥ 3. | [Lean H2](Orientation.lean) and [sharpness](Sharp.lean) |
| First and second moments through length 68 | If all unpaired marks in one image lie on one chosen side within radius 34, the 300 sites through radius 23 are determined up to reflection. Shorter full histograms can fail. No agreement outside the observed region is required. | [Lean, exact23](PolarizedBall.lean) |
| First moments through length 68 | Recover all folded counts on the 630 sites through radius 34, regardless of exterior values. | [Lean](Horizon.lean) |
| First moments through length 30 | Recover all folded counts through radius 14. Length 28 can fail. | [Lean](TwoRead.lean) and [witness](Fourteen.lean) |
| First moments, differences confined to x ≥ 2y or y ≥ 2x | Recover all folded counts, with no radius bound. | [Lean](Wedge.lean) |
| First moments through length 438 | Recover all folded counts through radius 219 in this exact finite enumeration. | [Integer search](shell_search.py) and [report](shell-219.json) |
| Common folded profile with mixed orientations | If the first possible joint visit has only one sign of interaction, its second moment separates the pair. | [Lean](Collide.lean) |
| Complete histograms, arbitrary binary images | Smallest sufficient last lengths for radii 1, 2, 3, 4, 5 are 2, 4, 10, 12, 16 respectively. | [Small cases](finite.json), [radius five](radius-five.json), [independent cross-check](radius-five-cross.json) |
| Two specified images with k substitutions per histogram | Distinguishable exactly when the one-sided excess D exceeds 2k. | [Lean](Readout.lean) |

The Lean results concern the exact mathematical recurrences and use standard axioms. The Python and browser implementations are tested separately. The finite computer searches outside Lean rely on the indicated sources and their execution. The proofs and searches make no claim to establish H3 or H4 for all images.

## Replay

~~~sh
python replay.py
python replay.py --browser
python replay.py --five
~~~

The second command also uses Playwright and a local Chrome installation. The third repeats both complete radius-five searches and may take several minutes. The default run compares the four assembled Lean files byte for byte, reruns the arithmetic tests and regenerates the smaller finite reports in memory. Test data are synthetic. The tests include all 1,024 masks through radius three, 52 profile inversions, 3,060 histogram packing comparisons and 456 browser comparisons when Chrome is enabled.

For standalone Lean replay set MATHLIB_PROJECT to a prepared Lean 4.33.1 project with the Left to Solve Mathlib pin. Run the following from this directory with Lean, Lake, Bash and Python on PATH. The optional NETWORK_LEAN_CACHE directory may be left unset for a clean build.

~~~sh
bash check_module.sh Combined Horizon Sharp Wedge Collide Readout PolarizedBall
~~~

The formalization of the original statement is credited to @Brean0. [Lattice.lean](Lattice.lean) supplies its definitions. [Parent.lean](Parent.lean) supplies the upstream H2 statement for local development. Building the official files separately requires the [upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-462058.lean), [upstream reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-462058.R1.lean), their corresponding directories in this checkout and a prepared project checker. Set OMA_CHECKER to a checkout containing tools/check.sh and its data. The optional script writes fresh local verdicts.

~~~sh
python assemble.py --check
bash check.sh R1 H1 H2
~~~

Contributions by @thomasharvey94 with Codex. The examples use zero-based coordinates.
