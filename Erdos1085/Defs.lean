module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sym
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Defs

/-!
# Shared Definitions for Erdős Problem #1085

Matches `unitDistNum` (`FormalConjecturesForMathlib/Geometry/Metric.lean`) and
`Erdos1085.f` (`FormalConjectures/ErdosProblems/1085.lean`) word-for-word.
-/

@[expose] public section

open scoped Finset

scoped[EuclideanGeometry] notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

/-- The number of pairs of points of a finite set `s` in a metric space that are distance 1 apart. -/
noncomputable def unitDistNum {X : Type*} [MetricSpace X] (s : Finset X) : ℕ :=
  #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}

namespace Erdos1085

open scoped EuclideanGeometry

/-- A point in the Euclidean plane `ℝ²` represented as `ℝ × ℝ`. -/
abbrev Pt : Type := ℝ × ℝ

/-- The maximal number of pairs of points which are distance 1 apart that a set of `n` points in
`ℝ^d` make. -/
noncomputable def f (d n : ℕ) : ℕ := ⨆ (s : Finset (ℝ^ d)) (_ : s.card = n), unitDistNum s

end Erdos1085
