module

public import Erdos1085.UnitCircles
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Erdős Problem #1085: Spencer–Szemerédi–Trotter Planar Unit-Distance Upper Bound

Bridges `Erdos1085.unitDistNumPt_le_five_mul_rpow` on `ℝ × ℝ` to `EuclideanSpace ℝ (Fin 2)`
(`ℝ^ 2`), proving:
1. `Erdos1085.unitDistNum_le_five_mul_rpow`: `unitDistNum s ≤ 5 * |s|^(4/3)` for all `s : Finset (ℝ^ 2)`.
2. `Erdos1085.f_two_le`: `f 2 n ≤ 5 * n^(4/3)` for all `n : ℕ`.
3. `Erdos1085.erdos_1085.variants.upper_d2`:
   `(fun n ↦ (f 2 n : ℝ)) =O[atTop] (fun n ↦ (n : ℝ) ^ (4/3 : ℝ))`.
-/

@[expose] public section

open Filter Real
open scoped EuclideanGeometry Topology

namespace Erdos1085

open scoped Classical

/-- Coordinate projection from `ℝ^ 2 = EuclideanSpace ℝ (Fin 2)` to `Pt = ℝ × ℝ`. -/
def toPt (x : ℝ^ 2) : Pt := (x 0, x 1)

lemma toPt_injective : Function.Injective toPt := by
  intro x y h
  simp only [toPt, Prod.mk.injEq] at h
  ext i
  fin_cases i
  · exact h.1
  · exact h.2

lemma dist_eq_one_iff_toPt (x y : ℝ^ 2) :
    dist x y = 1 ↔ ((toPt x).1 - (toPt y).1) ^ 2 + ((toPt x).2 - (toPt y).2) ^ 2 = 1 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs, toPt]
  constructor
  · intro h
    have hsq := congrArg (fun r : ℝ => r ^ 2) h
    have hnonneg : 0 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by positivity
    rw [Real.sq_sqrt hnonneg] at hsq
    simpa using hsq
  · intro h
    rw [h, Real.sqrt_one]

/-- Explicit Spencer–Szemerédi–Trotter / Székely bound for every finite point set in `ℝ^2`. -/
theorem unitDistNum_le_five_mul_rpow (s : Finset (ℝ^ 2)) :
    (unitDistNum s : ℝ) ≤ 5 * (s.card : ℝ) ^ (4 / 3 : ℝ) := by
  let P : Finset Pt := s.image toPt
  have hP_card : P.card = s.card := Finset.card_image_of_injective s toPt_injective
  have hcard_eq : unitDistNum s = unitDistNumPt P := by
    unfold unitDistNum unitDistNumPt
    let fS : Sym2 (ℝ^ 2) → Sym2 Pt := Sym2.map toPt
    have hfS_inj : Function.Injective fS := Sym2.map.injective toPt_injective
    have himg : (s.sym2.filter fun p => dist p.out.1 p.out.2 = 1).image fS =
        P.sym2.filter fun q => (q.out.1.1 - q.out.2.1) ^ 2 + (q.out.1.2 - q.out.2.2) ^ 2 = 1 := by
      ext q
      simp only [Finset.mem_image, Finset.mem_filter, fS]
      constructor
      · rintro ⟨p, ⟨hp_sym, hp_dist⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [Finset.mem_sym2_iff]
          intro z hz
          rcases Sym2.mem_map.mp hz with ⟨x, hx, rfl⟩
          exact Finset.mem_image_of_mem toPt (Finset.mem_sym2_iff.mp hp_sym x hx)
        · generalize hab_eq : p.out = ab at hp_dist
          have hp : s(ab.1, ab.2) = p := by rw [← hab_eq]; exact Quot.out_eq p
          have hpair : s((Sym2.map toPt p).out.1, (Sym2.map toPt p).out.2) =
              s(toPt ab.1, toPt ab.2) :=
            (Quot.out_eq (Sym2.map toPt p)).trans (by rw [← hp]; rfl)
          have hdist' := (dist_eq_one_iff_toPt ab.1 ab.2).mp hp_dist
          rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact hdist'
          · rw [h1, h2]; linarith
      · rintro ⟨hq_sym, hq_dist⟩
        generalize hcd_eq : q.out = cd at hq_dist
        have hq_out : s(cd.1, cd.2) = q := by rw [← hcd_eq]; exact Quot.out_eq q
        have h1P : cd.1 ∈ P := (Finset.mem_sym2_iff.mp hq_sym) cd.1 (by rw [← hq_out]; simp)
        have h2P : cd.2 ∈ P := (Finset.mem_sym2_iff.mp hq_sym) cd.2 (by rw [← hq_out]; simp)
        rcases Finset.mem_image.mp h1P with ⟨x, hxs, hx⟩
        rcases Finset.mem_image.mp h2P with ⟨y, hys, hy⟩
        refine ⟨s(x, y), ⟨?_, ?_⟩, ?_⟩
        · rw [Finset.mem_sym2_iff]
          intro z hz
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
        · rw [dist_eq_one_iff_toPt]
          have hpair : s(s(x, y).out.1, s(x, y).out.2) = s(x, y) := Quot.out_eq s(x, y)
          rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2, hx, hy]; exact hq_dist
          · rw [h1, h2, hx, hy]; linarith
        · change s(toPt x, toPt y) = q
          rw [hx, hy, hq_out]
    rw [← himg, Finset.card_image_of_injective _ hfS_inj]
  rw [hcard_eq, ← hP_card]
  exact unitDistNumPt_le_five_mul_rpow P

/-- Explicit bound on `f 2 n` for every `n : ℕ`. -/
theorem f_two_le (n : ℕ) :
    (f 2 n : ℝ) ≤ 5 * (n : ℝ) ^ (4 / 3 : ℝ) := by
  have hbound_nonneg : (0 : ℝ) ≤ 5 * (n : ℝ) ^ (4 / 3 : ℝ) := by positivity
  let M : ℕ := Nat.floor (5 * (n : ℝ) ^ (4 / 3 : ℝ))
  have hf_le_M : f 2 n ≤ M := by
    unfold f
    refine ciSup_le' fun s => ?_
    by_cases hs : s.card = n
    · refine ciSup_le' fun _ => ?_
      refine Nat.le_floor ?_
      have h := unitDistNum_le_five_mul_rpow s
      rwa [hs] at h
    · have : IsEmpty (s.card = n) := ⟨hs⟩
      simp
  have hcast : (f 2 n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hf_le_M
  exact hcast.trans (Nat.floor_le hbound_nonneg)

/-- Spencer, Szemerédi, and Trotter showed $f_2(n) = O(n^{4/3})$. -/
theorem erdos_1085.variants.upper_d2 :
    (fun n ↦ (f 2 n : ℝ)) =O[atTop] (fun n ↦ (n : ℝ) ^ (4 / 3 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 5 ?_
  filter_upwards with n
  have h1 : (0 : ℝ) ≤ (f 2 n : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := by positivity
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
  exact f_two_le n

end Erdos1085
