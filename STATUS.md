# From Theorem 1 to the Lean proof

Read [§2 of the paper](paper.pdf) alongside [Main.lean](lean/Main.lean). Start with `Addition.maximum`, then open `Sharp` and `Orbit` just above it. The first conjunct gives a bound and an equality characterization for every admissible input. The remaining conjuncts give the valid attaining operands, their exact error and their mass. The proof works for every p ≥ 3 and every grid refinement k ≥ 0.

## Units and domain

Let e be the integer for which the larger absolute high word lies in [2^e, 2^(e+1)). For a nonzero input mass there is such an e. If both highs were zero, normalization would force both lows to be zero as well, since rounding fixes each low.

Use 2^e as the unit for the binade. One tick is δ = 2^(e−3p−k). Choose a natural k large enough that each nonzero word's least significant bit is a multiple of δ. This is possible for any four words with finite integer exponents, however far apart. The theorem quantifies over **all** such k, including zero. Increasing k refines the grid. The choice of e is external to Lean and cancels from the ratio.

| Integer in Lean | Definition | Meaning |
|---|---|---|
| `N` | `Binary.radix p` = 2^p | precision parameter 1/u |
| `T` | `Binary.radix k` = 2^k | u³ in binade units |
| `G` | N T | u² in binade units |
| `U` | N G | u in binade units |
| `O` | N U | 1 in binade units |

The range hypotheses of `maximum` say that the larger high magnitude is in [O,2O). Neither high has to be the larger one. Both signs, cancellation and a zero operand are allowed. [Binary.scales](lean/Scale.lean) proves the arithmetic facts in `Scale` from p ≥ 3 and k alone.

## Equation (1)

| Paper | Lean | Interpretation |
|---|---|---|
| Binary word | [Binary.Word](lean/Binary.lean), `Pow`, `mag` | An integer multiple of d = 2^j with absolute quotient at most N. Zero is included. A short quotient can be left-shifted with exponent compensation. The endpoint N renormalizes to N/2. |
| RN | [Binary.rn](lean/Binary.lean), `step`, `quant`, `Cell` | For a magnitude t ≥ N, choose spacing d so Nd/2 ≤ t < Nd. Divide the signed argument by d with nonnegative remainder. At half a step choose the even grid index. |
| Normalized (x,a) | [Addition.Valid](lean/Addition.lean), `Valid.high` | The low word is in format and RN(x+a) = x. High membership follows since RN returns a word. Likewise for (y,b). |
| TwoSum, v, w | [Addition.add](lean/Addition.lean) | s = RN(x+y), r = x+y−s exactly, v = RN(a+b), w = RN(r+v). [Binary.residual](lean/Fast.lean) proves the residual is a word. |
| FastTwoSum, Z | [Binary.fast](lean/Fast.lean), [Addition.final_step](lean/Budget.lean) | z = RN(s+w), f = RN(w−RN(z−s)). The proof derives z+f = s+w even in the exceptional cancellation case. |
| Absolute error E and mass M | [Addition.err and Addition.mass](lean/Addition.lean) | E is the absolute value of (z+f)−(x+a)−(y+b). For M add the magnitudes of the two exact input sums. |

For magnitudes below N ticks every integral argument is already representable. For the other magnitudes, the two bracketing grid points in the selected binade are the adjacent format values, including a possible carry. The carry index N and its normalized significand N/2 are both even. The smaller spacing immediately below a power of two follows from the binade of the argument. See `Binary.cell`, `spec`, `in_binade`, `rounded`, `Word.fix` and [nearest](lean/Fast.lean). Since sums and differences of integral ticks remain integral, the same interpretation applies at every step. There is no underflow cutoff.

## Maximum and equality

Write P for `Addition.peak G T` = 3G−4T and D for `Addition.denom O U G T` = O+6U−3G+4T. The conclusion of `Addition.maximum` unfolds via [Addition.Sharp](lean/Main.lean) to

    E D ≤ M P      and      (E D = M P ↔ Orbit).

[Addition.positive](lean/Checks.lean) gives M, D and P positive. Thus the README maximum is P/D. The paper divides by u² as well, giving C = N²P/D.

[Addition.Winner](lean/Addition.lean) is equation (2) in ticks, (O+2U, −U+G, 5U, −4G+4T). `Orbit` lists the four possibilities from swapping the two whole operands and simultaneously negating all four words. Common power-of-two scaling changes e alone. [Addition.witness](lean/Addition.lean) proves that the output is (O+6U,0) with E = P and M = D. [Addition.attained](lean/Checks.lean) exhibits this tuple in the domain with both values positive. `Addition.likeSigns` substitutes the magnitude of the exact sum for M under the like-sign condition.

## Proof route

* [Budget](lean/Budget.lean) derives `Addition.Data` from the normalized inputs in the ordered coordinates of §3.
* For p ≥ 4, [Cuts](lean/Cuts.lean), [Restrict](lean/Restrict.lean) and [LowSum](lean/LowSum.lean) force a high-sum tie and bound the low-sum error. [Finish](lean/Finish.lean) proves `Addition.aboveThree`.
* For p = 3, [SmallP](lean/SmallP.lean), [Ten](lean/Ten.lean) and [Three](lean/Three.lean) prove `Addition.three` analytically. Both branches use `Data.finish`.
* [exactOfClassification](lean/Examples.lean) turns classification at or above the proposed bound into a sharp inequality using the witness. [Main](lean/Main.lean) combines the two branches in `reduced`, then uses sign reversal and exchange to remove the ordering assumptions.

## Checking and limits

Run `sh check.sh` with the installed Lean 4.19.0 as described in the [README](README.md). The script builds from source and prints the dependencies of the main theorems. The kernel checks the proof terms. The main theorem uses only `propext`, `Classical.choice` and `Quot.sound` as axioms. There is no use of native_decide.

The pair of booleans in [Examples](lean/Examples.lean) should be (true, true). The three rows from [Checks](lean/Checks.lean) are (x,a,y,b,z,f,E,M) in units of u³ at p = 3, 4 and 53. The last row corresponds to the second binary64 input in [vectors.csv](vectors.csv). These evaluations are diagnostics.

The results are formalized in integer coordinates. Interpreting the common tick as a real power of two is the mathematical argument above. There is no separate conversion theorem for a real-number library, a bit encoding or a bounded-exponent implementation. The code uses the specified exact TwoSum residual. The C and Python programs, test counts, series expansion, two-bit and alternative-rounding examples, and historical comparisons are outside the formal proof.
