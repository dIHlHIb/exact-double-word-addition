# A closed form and unique maximizer for the error of sloppy double-word addition

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Binary64 inputs](vectors.csv) · [Lean guide](STATUS.md)

The bound 3u²(|X|+|Y|) for this algorithm is not new. It was published and machine-proved before this note, and for inputs of like signs the constant 3 was already known to be asymptotically optimal. This note adds three things only: a closed formula for the exact maximum at every precision p ≥ 3, a proof, and the fact that one input pair attains it, up to symmetry. The formula lies below 3 by about 22u, which has no practical effect at binary64 precision.

## Prior work

[Kairn, AddFast22.v](https://github.com/danielepanozzo/kairn/blob/d7e08089/proofs/theories/AddFast22.v) ([commit d7e08089](https://github.com/danielepanozzo/kairn/commit/d7e08089), 19 November 2026) proves in Rocq that the absolute error of this same algorithm is at most 3u²(|X|+|Y|) at every p ≥ 2, including gradual underflow. Its derivation gives the smaller coefficient (3+4u)/(1+u)². Kairn also reports the following observed coefficients. The p = 7 run was restricted.

| Precision | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|
| Kairn observations | 1.03 | 1.46 | 2.02 | 2.43 | 2.69 | 2.84 |
| Formula below, rounded | outside scope | 1.46 | 2.02 | 2.43 | 2.69 | 2.84 |

The contribution here is the closed form for p ≥ 3, its proof and uniqueness up to the specified symmetries. The agreement with Kairn is to the precision printed.

For nonnegative inputs [Graillat et al., Theorem 4.1](https://doi.org/10.1145/2699469) give the relative bound 3u² within their range assumptions. [Lefèvre et al., Algorithm 5](https://doi.org/10.1145/3568672) already prove asymptotic optimality for positive inputs. Their example gives 3u² − 38u³ + O(u⁴). [Yang et al., 2026, Proposition 4.1](https://doi.org/10.21203/rs.3.rs-10838188/v1) bound the same quotient as here, and for normalized inputs their bound is u²(3+u)/(1−u). For opposite signs and high-word magnitude ratios at most one half, smaller over larger, their Theorem 3.4 gives a relative bound of 4u² + O(u³), with an example close to 3u². The [2024 version](https://arxiv.org/abs/2404.05948) stated 3u² + O(u³) there. [Stloukal and Jézéquel, Proposition 3.1](https://arxiv.org/abs/2611.08371) give (3u² + O(u³))(|X|+|Y|) and also study overlap.

## Finite maximum

Use precision p ≥ 3, u = 2⁻ᵖ, binary nearest-even and unbounded exponents. Each input consists of two format numbers. Its exact sum must round to its high word. Let X and Y be the two real input values with |X|+|Y| positive. Let Z be the real sum of the output words from equation (1) of the paper. The exact maximum of the absolute error divided by |X|+|Y| is

    u² (3 − 4u) / (1 + 6u − 3u² + 4u³).

The coefficient of u³ in the expansion is −22. Every maximizer is obtained by swapping inputs, reversing both signs or scaling by a common power of two, starting from

    (x,a) = (1 + 2u, −u + u²)
    (y,b) = (5u, −4u² + 4u³).

Both values are positive. The same maximum holds for relative error with like signs. The three-bit endpoint has an analytic proof in Section 5.

## Lean proof of Theorem 1

[Addition.maximum](lean/Main.lean) proves the bound for **every** p ≥ 3 and characterizes equality in both directions. [Addition.witness](lean/Addition.lean) proves that the displayed operands are normalized and produce the claimed error and output. [Checks.lean](lean/Checks.lean) verifies positivity of the denominators, attainment by positive operands in the specified range and the like-sign specialization.

The proof counts integer multiples of a power of two. The largest high-word magnitude fixes the scale, and the tick can be arbitrarily fine. [The statement guide](STATUS.md) explains how this covers unbounded exponents, how ties are broken and how to recover the two fractions used here and in the paper.

With Lean 4.19.0 and its bundled Std installed, run the following in the package directory. This check is separate from the C and Python experiments.

```sh
sh check.sh
```

The script uses `lean` on PATH. To choose an installed executable, set `LEAN` to its absolute path. A POSIX shell, the usual shell utilities including `mktemp`, and a writable package directory are required. It rebuilds in a fresh directory, prints the axiom reports and three numerical examples, then removes the build files. A successful run ends with `Lean checks passed.` No mathlib or external solver is needed.

The proof relies on the Lean kernel and standard library, with `propext`, `Classical.choice` and `Quot.sound` for the main theorem. The reader still has to check the interpretation of the integer units and the match to equation (1). The numerical tests do not enter the proof. The formalization does not verify a hardware implementation, finite exponent limits, other tie rules, the asymptotic expansion or comparisons with prior work.

## Reproduction

Run this command in the package directory. It requires a POSIX shell, a C11 compiler named cc supporting binary64, and Python 3.9 or later with assertions enabled. No external packages, services or network are needed. The tests should take well under five minutes on a laptop.

```sh
sh reproduce.sh
```

- [check.py](check.py) checks the construction at p = 3 through 200 in exact fractions, including sign, order and scaling tests. It also checks the Kairn comparison, a two-bit exception and an alternative tie rule. An independent three-bit integer enumeration checks 116,440 reduced cases. The peak absolute error divided by (|X|+|Y|)u² is 320/219. Running Python alone skips the C comparison.
- [native.c](native.c) checks the necessary region for p = 4 through 8 using an integer grid in units of u³. This includes 36,972 and 9,454,368 cases at the two endpoints. It uses 1 ≤ x < 1+10u, 2u ≤ |y| < 10u, |a| = u − k u² for k = 0 through 8 and u² ≤ |b| ≤ 8u², with like-signed lows and both signs for y. It keeps normalized pairs only. All magnitudes of a and b in these loops are representable. After removing the symmetries there is one maximizer at each precision.
- The two rows of the input file give x,a,y,b in hexadecimal, first the earlier example from Lefèvre et al., then equation (2). Native binary64 results agree word by word with the exact calculation. The two coefficients in units of u² are approximately 2.999999999999996 and 2.999999999999998.
- To rebuild the paper run `pdflatex paper.tex` twice in a standard TeX Live installation.

## Limits

At p = 2, the tuple (1,1/8,3/16,3/128) gives 176/171, above the extrapolated 16/19. With ties away from zero, the normalized tuple (1+2u,−u,3u,−u²) gives 3/(1+4u−u²), above this formula. Under cancellation, dividing by |X+Y| gives a different question. This result is specific to the displayed order, normalization, nearest-even and the real value of the output pair. It assumes that the exponent range does not affect the operations. No claim is made about typical inputs or execution speed.

## Authorship, review and license

Author dIHlHIb. AI systems were used extensively to produce the proofs, programs and text. An independent AI reviewer re-derived the proof, and a second AI check repeated the search at p = 3 to 6 with its own program. A further independent AI review compared the Lean statement with the paper and repeated the three- and four-bit searches. No human expert or journal has reviewed this work.

[License](LICENSE) covers the code under MIT and the paper and prose under CC BY 4.0. [Citation metadata](CITATION.cff).
