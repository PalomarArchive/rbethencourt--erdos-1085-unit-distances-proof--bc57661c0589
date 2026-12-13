# Erdős Problem #1085: Spencer–Szemerédi–Trotter Planar Unit-Distance Upper Bound ($f_2(n) = O(n^{4/3})$)

A self-contained, elementary, zero-`sorry`, zero-`native_decide`, standard-axioms-only Lean `v4.35.0-rc2` formalization of **Erdős Problem #1085** (`Erdos1085.erdos_1085.variants.upper_d2` in `FormalConjectures/ErdosProblems/1085.lean`):

$$f_2(n) \le 5 n^{4/3} \qquad (\forall n \in \mathbb{N}),$$

and hence $f_2(n) = O(n^{4/3})$ as $n \to \infty$ (Spencer–Szemerédi–Trotter 1984 / Székely 1997).

## Proof Architecture (Zero Topology, Zero Jordan Curve Theorem)

Instead of appealing to planar topology or multigraph uncrossing for full circles, we exploit an elementary **Rhombus Pseudoline Lemma** for **upper unit semicircles** $U(c) = \{(x, y) \in \mathbb{R}^2 : (x - c_1)^2 + (y - c_2)^2 = 1 \land c_2 \le y\}$:

1. **Continuous `x`-Monotone Planar Euler Inequality** ([Erdos1085/XMonotonePlanar.lean](Erdos1085/XMonotonePlanar.lean)):
   - `Erdos1085.validCurveSweep_edge_le`: $|E| + 6 \le 3n$ (for $n \ge 3$) and $|E| \le 3n$ (for all $n$) for any simple, proper, non-crossing drawing of continuous $x$-monotone curves on $x$-sorted vertices, proved via a left-to-right sweep-line dual slab graph and the 1D Intermediate Value Theorem.
2. **Continuous `x`-Monotone Curve Crossing Number Inequality** ([Erdos1085/CurveCrossingNumber.lean](Erdos1085/CurveCrossingNumber.lean)):
   - `Erdos1085.curveCrossing_number_ineq_mul`: for any proper continuous $x$-monotone curve drawing whose crossing pairs are vertex-disjoint with $|E| \ge 4n$, $|E|^3 \le 64 n^2 \mathrm{cr}(E)$, proved via exact finite binomial averaging over `Finset.powerset` (zero `MeasureTheory`).
3. **Upper Unit-Semicircle Pseudoline Construction** ([Erdos1085/UnitCircles.lean](Erdos1085/UnitCircles.lean)):
   - `Erdos1085.exists_rot_distinct_x`: rational orthogonal rotation making all $x$-coordinates of a finite set $P \subset \mathbb{R}^2$ pairwise distinct.
   - `Erdos1085.upperUnitCircle_inter_at_most_one` (**Rhombus Pseudoline Lemma**): any two distinct upper unit semicircles intersect in **at most one point**!
   - Consequently, connecting consecutive points of $P \cap U(p)$ along $U(p)$ for every $p \in P$ yields a **simple** proper $x$-monotone curve drawing where:
     - every unit-distance pair $\{p, q\}$ contributes at least one incidence $q \in U(p)$ or $p \in U(q)$, giving $u(P) \le \sum_{p \in P} |P \cap U(p)| \le |E| + |P|$;
     - every crossing pair of arcs is automatically **vertex-disjoint** (avoiding 3-vertex adjacent crossings completely);
     - every unordered pair of distinct centers produces at most one crossing, giving $2\,\mathrm{cr}(E) \le |P|^2$.
   - Combining with `curveCrossing_number_ineq_mul` yields $|E| \le 4 |P|^{4/3}$ and `Erdos1085.unitDistNumPt_le_five_mul_rpow`: $u(P) \le 5 |P|^{4/3}$.
4. **Bridge to `EuclideanSpace ℝ (Fin 2)` and `FormalConjectures` Statement** ([Erdos1085/Main.lean](Erdos1085/Main.lean)):
   - `Erdos1085.unitDistNum_le_five_mul_rpow`: `(unitDistNum s : ℝ) ≤ 5 * (s.card : ℝ) ^ (4 / 3 : ℝ)`
   - `Erdos1085.f_two_le`: `(f 2 n : ℝ) ≤ 5 * (n : ℝ) ^ (4 / 3 : ℝ)`
   - `Erdos1085.erdos_1085.variants.upper_d2`: `(fun n ↦ (f 2 n : ℝ)) =O[atTop] (fun n ↦ (n : ℝ) ^ (4 / 3 : ℝ))`

## Build & Verification

```bash
lake build
```
