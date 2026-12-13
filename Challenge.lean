module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sym
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Defs

/-!
# Challenge: Erdős Problem #1085 (`f_2(n) = O(n^{4/3})`)

Matches `Erdos1085.erdos_1085.variants.upper_d2` in
`FormalConjectures/ErdosProblems/1085.lean` word-for-word, together with the explicit
pointwise Spencer–Szemerédi–Trotter bound `unitDistNum s ≤ 5 * |s|^(4/3)`.
-/

@[expose] public section

open scoped Finset

scoped[EuclideanGeometry] notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

/-- The number of pairs of points of a finite set `s` in a metric space that are distance 1 apart.
Matches `unitDistNum` in `FormalConjecturesForMathlib/Geometry/Metric.lean`. -/
noncomputable def unitDistNum {X : Type*} [MetricSpace X] (s : Finset X) : ℕ :=
  #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}

open Filter Real
open scoped EuclideanGeometry Topology

namespace Erdos1085

/-- The maximal number of pairs of points which are distance 1 apart that a set of `n` points in
`ℝ^d` make. Matches `Erdos1085.f` in `FormalConjectures/ErdosProblems/1085.lean`. -/
noncomputable def f (d n : ℕ) : ℕ := ⨆ (s : Finset (ℝ^ d)) (_ : s.card = n), unitDistNum s

/-- Explicit Spencer–Szemerédi–Trotter / Székely bound for every finite point set in `ℝ^2`. -/
theorem unitDistNum_le_five_mul_rpow (s : Finset (ℝ^ 2)) :
    (unitDistNum s : ℝ) ≤ 5 * (s.card : ℝ) ^ (4 / 3 : ℝ) := by
  sorry

/-- Explicit bound on `f 2 n` for every `n : ℕ`. -/
theorem f_two_le (n : ℕ) :
    (f 2 n : ℝ) ≤ 5 * (n : ℝ) ^ (4 / 3 : ℝ) := by
  sorry

/-- Spencer, Szemerédi, and Trotter showed $f_2(n) = O(n^{4/3})$. -/
theorem erdos_1085.variants.upper_d2 :
    (fun n ↦ (f 2 n : ℝ)) =O[atTop] (fun n ↦ (n : ℝ) ^ (4 / 3 : ℝ)) := by
  sorry

end Erdos1085
