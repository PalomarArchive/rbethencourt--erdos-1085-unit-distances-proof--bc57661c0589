module

public import Erdos1085.CurveCrossingNumber
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Upper Unit-Semicircle Pseudoline Proof of Spencer–Szemerédi–Trotter (`u(n) ≤ 5 n^{4/3}`)

Key geometric observation (Rhombus Lemma): any two distinct upper unit semicircles
`U(c) = {(x, y) : (x - c.1)² + (y - c.2)² = 1 ∧ c.2 ≤ y}` intersect in **at most one point**.
Consequently, after a rational Euclidean rotation making all `x`-coordinates of `P` pairwise
distinct, connecting consecutive points of `P ∩ U(p)` along `U(p)` for each `p ∈ P` produces a
**simple**, proper, continuous `x`-monotone curve drawing `(P, E)` such that:
1. Every unit-distance pair `{p, q}` contributes at least one incidence `q ∈ U(p)` or `p ∈ U(q)`,
   so `u(P) ≤ ∑_p |P ∩ U(p)| ≤ |E| + |P|`.
2. Any two crossing curves are automatically vertex-disjoint (by the Rhombus Lemma).
3. Every pair of distinct upper unit semicircles contributes at most one crossing, so
   `cr(E) ≤ |P|(|P| - 1) / 2 ≤ |P|² / 2`.
4. Applying `curveCrossing_number_ineq_mul` immediately yields `|E| ≤ 4 |P|^(4/3)` and hence
   `u(P) ≤ 5 |P|^(4/3)` for every finite point set `P ⊆ ℝ × ℝ`.
-/

@[expose] public section

namespace Erdos1085

open scoped Classical

/-! ### Part 1: Rational Euclidean Rotation to Distinct `x`-Coordinates -/

/-- Rational orthogonal rotation in `ℝ²` parametrized by `t ∈ ℝ`. -/
noncomputable def rotPt (t : ℝ) (p : Pt) : Pt :=
  (((1 - t ^ 2) * p.1 - 2 * t * p.2) / (1 + t ^ 2),
   (2 * t * p.1 + (1 - t ^ 2) * p.2) / (1 + t ^ 2))

lemma rotPt_distSq (t : ℝ) (p q : Pt) :
    ((rotPt t p).1 - (rotPt t q).1) ^ 2 + ((rotPt t p).2 - (rotPt t q).2) ^ 2 =
      (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
  have hden : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  simp only [rotPt]
  field_simp [hden]
  ring

lemma rotPt_injective (t : ℝ) : Function.Injective (rotPt t) := by
  intro p q h
  have hsq := rotPt_distSq t p q
  rw [h] at hsq
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
  have hx : (p.1 - q.1) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  have hy : (p.2 - q.2) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  ext
  · linarith [sq_eq_zero_iff.mp hx]
  · linarith [sq_eq_zero_iff.mp hy]

/-- For any finite point set `P ⊆ ℝ × ℝ`, there exists `t : ℝ` such that the rotated points
`rotPt t p` (`p ∈ P`) have pairwise distinct `x`-coordinates. -/
lemma exists_rot_distinct_x (P : Finset Pt) :
    ∃ t : ℝ, ∀ p ∈ P, ∀ q ∈ P, p ≠ q → (rotPt t p).1 ≠ (rotPt t q).1 := by
  let r1 : Pt × Pt → ℝ := fun pq =>
    (-(2 * (pq.1.2 - pq.2.2)) +
      Real.sqrt ((2 * (pq.1.2 - pq.2.2)) ^ 2 + 4 * (pq.1.1 - pq.2.1) ^ 2)) /
      (2 * (pq.1.1 - pq.2.1))
  let r2 : Pt × Pt → ℝ := fun pq =>
    (-(2 * (pq.1.2 - pq.2.2)) -
      Real.sqrt ((2 * (pq.1.2 - pq.2.2)) ^ 2 + 4 * (pq.1.1 - pq.2.1) ^ 2)) /
      (2 * (pq.1.1 - pq.2.1))
  let bad : Finset ℝ :=
    insert (0 : ℝ) (((P ×ˢ P).image r1) ∪ ((P ×ˢ P).image r2))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, fun p hp q hq hne heq => ?_⟩
  have hden : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  simp only [rotPt] at heq
  have hnum : (1 - t ^ 2) * p.1 - 2 * t * p.2 = (1 - t ^ 2) * q.1 - 2 * t * q.2 := by
    exact (div_left_inj' hden).mp heq
  set a : ℝ := p.1 - q.1
  set b : ℝ := 2 * (p.2 - q.2)
  have hquad : a * t ^ 2 + b * t - a = 0 := by
    dsimp only [a, b]
    linarith
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb0
      apply hne
      ext
      · dsimp only [a] at ha; linarith
      · dsimp only [b] at hb0; linarith
    have ht0 : t = 0 := by
      rw [ha] at hquad
      have : b * t = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hb
    exact ht (by rw [ht0]; exact Finset.mem_insert_self 0 _)
  · have hdisc_nonneg : 0 ≤ b ^ 2 + 4 * a ^ 2 := by positivity
    have hsq : (2 * a * t + b) ^ 2 = (Real.sqrt (b ^ 2 + 4 * a ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt hdisc_nonneg]
      linear_combination 4 * a * hquad
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · have ht_eq : t = r1 (p, q) := by
        dsimp only [r1]
        change t = (-b + Real.sqrt (b ^ 2 + 4 * a ^ 2)) / (2 * a)
        have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
        field_simp [h2a]
        linarith
      apply ht
      rw [ht_eq]
      exact Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩))
    · have ht_eq : t = r2 (p, q) := by
        dsimp only [r2]
        change t = (-b - Real.sqrt (b ^ 2 + 4 * a ^ 2)) / (2 * a)
        have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
        field_simp [h2a]
        linarith
      apply ht
      rw [ht_eq]
      exact Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩))

/-! ### Part 2: Upper Unit Semicircles and the Rhombus Pseudoline Lemma -/

/-- `p` lies on the closed upper unit semicircle centered at `c`. -/
def OnUpperUnitCircle (c p : Pt) : Prop :=
  (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 = 1 ∧ c.2 ≤ p.2

lemma upperUnitCircle_x_bounds {c p : Pt} (h : OnUpperUnitCircle c p) :
    c.1 - 1 ≤ p.1 ∧ p.1 ≤ c.1 + 1 := by
  have hsq : (p.1 - c.1) ^ 2 ≤ 1 := by nlinarith [h.1, sq_nonneg (p.2 - c.2)]
  constructor <;> nlinarith

lemma upperUnitCircle_eq_sqrt {c p : Pt} (h : OnUpperUnitCircle c p) :
    p.2 = c.2 + Real.sqrt (1 - (p.1 - c.1) ^ 2) := by
  have hsq : (p.2 - c.2) ^ 2 = 1 - (p.1 - c.1) ^ 2 := by linarith [h.1]
  have hnonneg : 0 ≤ p.2 - c.2 := sub_nonneg.mpr h.2
  have hsqrt : Real.sqrt (1 - (p.1 - c.1) ^ 2) = p.2 - c.2 := by
    rw [← hsq, Real.sqrt_sq hnonneg]
  linarith

lemma onUpperUnitCircle_of_sqrt {c : Pt} {x : ℝ}
    (hx1 : c.1 - 1 ≤ x) (hx2 : x ≤ c.1 + 1) :
    OnUpperUnitCircle c (x, c.2 + Real.sqrt (1 - (x - c.1) ^ 2)) := by
  have hrad : 0 ≤ 1 - (x - c.1) ^ 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · dsimp only
    rw [show c.2 + Real.sqrt (1 - (x - c.1) ^ 2) - c.2 = Real.sqrt (1 - (x - c.1) ^ 2) by ring,
      Real.sq_sqrt hrad]
    ring
  · dsimp only
    linarith [Real.sqrt_nonneg (1 - (x - c.1) ^ 2)]

/-- **Rhombus Pseudoline Lemma**: Any two distinct upper unit semicircles intersect in at most
one point. -/
lemma upperUnitCircle_inter_at_most_one {c₁ c₂ u w : Pt}
    (hc : c₁ ≠ c₂)
    (h1u : OnUpperUnitCircle c₁ u) (h1w : OnUpperUnitCircle c₁ w)
    (h2u : OnUpperUnitCircle c₂ u) (h2w : OnUpperUnitCircle c₂ w) :
    u = w := by
  by_contra huw
  set mx : ℝ := (u.1 + w.1) / 2
  set my : ℝ := (u.2 + w.2) / 2
  set dx : ℝ := (w.1 - u.1) / 2
  set dy : ℝ := (w.2 - u.2) / 2
  set a₁ : ℝ := c₁.1 - mx
  set b₁ : ℝ := c₁.2 - my
  set a₂ : ℝ := c₂.1 - mx
  set b₂ : ℝ := c₂.2 - my
  have hperp1 : a₁ * dx + b₁ * dy = 0 := by
    have h1 := h1u.1
    have h2 := h1w.1
    dsimp only [a₁, b₁, mx, my, dx, dy]
    nlinarith
  have hperp2 : a₂ * dx + b₂ * dy = 0 := by
    have h1 := h2u.1
    have h2 := h2w.1
    dsimp only [a₂, b₂, mx, my, dx, dy]
    nlinarith
  have hnorm1 : a₁ ^ 2 + b₁ ^ 2 + dx ^ 2 + dy ^ 2 = 1 := by
    have h1 := h1u.1
    have h2 := h1w.1
    dsimp only [a₁, b₁, mx, my, dx, dy]
    nlinarith
  have hnorm2 : a₂ ^ 2 + b₂ ^ 2 + dx ^ 2 + dy ^ 2 = 1 := by
    have h1 := h2u.1
    have h2 := h2w.1
    dsimp only [a₂, b₂, mx, my, dx, dy]
    nlinarith
  have hdet_dx : (a₁ * b₂ - a₂ * b₁) * dx = 0 := by
    linear_combination b₂ * hperp1 - b₁ * hperp2
  have hdet_dy : (a₁ * b₂ - a₂ * b₁) * dy = 0 := by
    linear_combination a₁ * hperp2 - a₂ * hperp1
  have hdet : a₁ * b₂ - a₂ * b₁ = 0 := by
    by_cases hdx : dx = 0
    · have hdy : dy ≠ 0 := by
        intro hdy
        apply huw
        ext
        · dsimp only [dx] at hdx; linarith
        · dsimp only [dy] at hdy; linarith
      exact (mul_eq_zero.mp hdet_dy).resolve_right hdy
    · exact (mul_eq_zero.mp hdet_dx).resolve_right hdx
  have hnorm_eq : a₁ ^ 2 + b₁ ^ 2 = a₂ ^ 2 + b₂ ^ 2 := by linarith
  have hdot_sq : (a₁ * a₂ + b₁ * b₂) ^ 2 = (a₁ ^ 2 + b₁ ^ 2) ^ 2 := by
    have hlag : (a₁ * a₂ + b₁ * b₂) ^ 2 + (a₁ * b₂ - a₂ * b₁) ^ 2 =
        (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := by ring
    rw [hdet, hnorm_eq] at hlag
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdot_sq with hpos | hneg
  · -- `c₁ = c₂`, contradicting `hc`.
    have hdiff : (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 = 0 := by
      have hid : (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 =
          (a₁ ^ 2 + b₁ ^ 2) + (a₂ ^ 2 + b₂ ^ 2) - 2 * (a₁ * a₂ + b₁ * b₂) := by ring
      linarith [hid, hnorm_eq, hpos]
    have ha : a₁ = a₂ := by
      have : (a₁ - a₂) ^ 2 = 0 := by linarith [sq_nonneg (a₁ - a₂), sq_nonneg (b₁ - b₂)]
      linarith [sq_eq_zero_iff.mp this]
    have hb : b₁ = b₂ := by
      have : (b₁ - b₂) ^ 2 = 0 := by linarith [sq_nonneg (a₁ - a₂), sq_nonneg (b₁ - b₂)]
      linarith [sq_eq_zero_iff.mp this]
    apply hc
    ext
    · dsimp only [a₁, a₂] at ha; linarith
    · dsimp only [b₁, b₂] at hb; linarith
  · -- `c₁ + c₂ = u + w`, forcing `c₁.2 = c₂.2 = u.2 = w.2` and hence `c₁ = c₂`!
    have hsum : (a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2 = 0 := by
      have hid : (a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2 =
          (a₁ ^ 2 + b₁ ^ 2) + (a₂ ^ 2 + b₂ ^ 2) + 2 * (a₁ * a₂ + b₁ * b₂) := by ring
      linarith [hid, hnorm_eq, hneg]
    have ha_sum : a₁ + a₂ = 0 := by
      have : (a₁ + a₂) ^ 2 = 0 := by linarith [sq_nonneg (a₁ + a₂), sq_nonneg (b₁ + b₂)]
      exact sq_eq_zero_iff.mp this
    have hb_sum : b₁ + b₂ = 0 := by
      have : (b₁ + b₂) ^ 2 = 0 := by linarith [sq_nonneg (a₁ + a₂), sq_nonneg (b₁ + b₂)]
      exact sq_eq_zero_iff.mp this
    have hy_sum : c₁.2 + c₂.2 = u.2 + w.2 := by
      dsimp only [b₁, b₂, my] at hb_sum
      linarith
    have hy_eq : u.2 = w.2 ∧ c₁.2 = u.2 ∧ c₂.2 = u.2 := by
      have := h1u.2; have := h1w.2; have := h2u.2; have := h2w.2
      refine ⟨by linarith, by linarith, by linarith⟩
    have hdy0 : dy = 0 := by dsimp only [dy]; linarith [hy_eq.1]
    have hdx0 : dx ≠ 0 := by
      intro hdx
      apply huw
      ext
      · dsimp only [dx] at hdx; linarith
      · exact hy_eq.1
    have ha1_0 : a₁ = 0 := by
      rw [hdy0, mul_zero, add_zero] at hperp1
      exact (mul_eq_zero.mp hperp1).resolve_right hdx0
    have ha2_0 : a₂ = 0 := by linarith
    apply hc
    ext
    · dsimp only [a₁, a₂] at ha1_0 ha2_0; linarith
    · linarith [hy_eq.2.1, hy_eq.2.2]

/-! ### Part 3: Upper-Semicircle Consecutive-Arc Graph on `x`-Sorted Vertices -/

section SortedUpperArcs

variable {n : ℕ} (v : Fin n → Pt)

/-- Indices of points lying on the upper unit semicircle centered at `v c`. -/
noncomputable def upperSet (v : Fin n → Pt) (c : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => OnUpperUnitCircle (v c) (v i)

/-- `(i, j)` is a consecutive arc along the upper unit semicircle centered at `v c`. -/
def IsConsecArc (v : Fin n → Pt) (c i j : Fin n) : Prop :=
  i ∈ upperSet v c ∧ j ∈ upperSet v c ∧ i < j ∧
    ∀ k : Fin n, i < k → k < j → k ∉ upperSet v c

/-- All consecutive arcs on the upper unit semicircle centered at `v c`. -/
noncomputable def consecArcsOf (v : Fin n → Pt) (c : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => IsConsecArc v c e.1 e.2

/-- All upper-semicircle consecutive arcs across all centers `c : Fin n`. -/
noncomputable def allUpperArcs (v : Fin n → Pt) : Finset (Fin n × Fin n) :=
  Finset.univ.biUnion (consecArcsOf v)

lemma card_upperSet_le_consecArcsOf_add_one (c : Fin n) :
    (upperSet v c).card ≤ (consecArcsOf v c).card + 1 := by
  let S := upperSet v c
  let m := S.card
  let emb : Fin m ↪o Fin n := S.orderEmbOfFin rfl
  let step : Fin (m - 1) → Fin n × Fin n := fun r =>
    (emb ⟨r.1, by omega⟩, emb ⟨r.1 + 1, by omega⟩)
  have hstep_inj : Function.Injective step := by
    intro r₁ r₂ h
    simp only [step, Prod.mk.injEq] at h
    have := congrArg Fin.val (emb.injective h.1)
    exact Fin.ext (by simpa using this)
  have hstep_mem : ∀ r : Fin (m - 1), step r ∈ consecArcsOf v c := by
    intro r
    rw [consecArcsOf, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Finset.orderEmbOfFin_mem S rfl _, Finset.orderEmbOfFin_mem S rfl _, ?_, ?_⟩
    · exact emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.1))
    · intro k hk1 hk2 hkS
      have hk_range : k ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin S rfl]; exact hkS
      obtain ⟨t, ht⟩ := hk_range
      rw [← ht] at hk1 hk2
      have h1 : r.1 < t.1 := emb.lt_iff_lt.mp hk1
      have h2 : t.1 < r.1 + 1 := emb.lt_iff_lt.mp hk2
      omega
  have hsub : (Finset.univ : Finset (Fin (m - 1))).image step ⊆ consecArcsOf v c := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
    exact hstep_mem r
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hstep_inj, Finset.card_fin] at hle
  change m ≤ (consecArcsOf v c).card + 1
  omega

lemma consecArc_center_unique (hv : StrictMono fun i => (v i).1)
    {c₁ c₂ i j : Fin n} (h1 : IsConsecArc v c₁ i j) (h2 : IsConsecArc v c₂ i j) :
    c₁ = c₂ := by
  by_contra hcne
  have hvc : v c₁ ≠ v c₂ := fun h => hcne (hv.injective (congrArg Prod.fst h))
  have h1i : OnUpperUnitCircle (v c₁) (v i) := (Finset.mem_filter.mp h1.1).2
  have h1j : OnUpperUnitCircle (v c₁) (v j) := (Finset.mem_filter.mp h1.2.1).2
  have h2i : OnUpperUnitCircle (v c₂) (v i) := (Finset.mem_filter.mp h2.1).2
  have h2j : OnUpperUnitCircle (v c₂) (v j) := (Finset.mem_filter.mp h2.2.1).2
  have heq := upperUnitCircle_inter_at_most_one hvc h1i h1j h2i h2j
  exact ne_of_lt (hv h1.2.2.1) (congrArg Prod.fst heq)

lemma consecArcsOf_pairwiseDisjoint (hv : StrictMono fun i => (v i).1) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) (consecArcsOf v) := by
  intro c₁ _ c₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro e h1 h2
  exact hne (consecArc_center_unique v hv
    (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)

lemma sum_card_upperSet_le (hv : StrictMono fun i => (v i).1) :
    ∑ c : Fin n, (upperSet v c).card ≤ (allUpperArcs v).card + n := by
  have hall : (allUpperArcs v).card = ∑ c : Fin n, (consecArcsOf v c).card :=
    Finset.card_biUnion (consecArcsOf_pairwiseDisjoint v hv)
  calc ∑ c : Fin n, (upperSet v c).card
      ≤ ∑ c : Fin n, ((consecArcsOf v c).card + 1) :=
        Finset.sum_le_sum fun c _ => card_upperSet_le_consecArcsOf_add_one v c
    _ = (∑ c : Fin n, (consecArcsOf v c).card) + ∑ _c : Fin n, 1 := Finset.sum_add_distrib
    _ = (allUpperArcs v).card + n := by rw [hall]; simp

/-- The unique center index of a consecutive arc `e ∈ allUpperArcs v` (defaulting to `e.1`). -/
noncomputable def arcCenterIdx (v : Fin n → Pt) (e : Fin n × Fin n) : Fin n :=
  if h : ∃ c : Fin n, IsConsecArc v c e.1 e.2 then Classical.choose h else e.1

lemma arcCenterIdx_spec {e : Fin n × Fin n} (he : e ∈ allUpperArcs v) :
    IsConsecArc v (arcCenterIdx v e) e.1 e.2 := by
  have hex : ∃ c : Fin n, IsConsecArc v c e.1 e.2 := by
    rcases Finset.mem_biUnion.mp he with ⟨c, _, hc⟩
    exact ⟨c, (Finset.mem_filter.mp hc).2⟩
  simp only [arcCenterIdx, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

lemma arcCenterIdx_eq_of_isConsecArc (hv : StrictMono fun i => (v i).1)
    {c : Fin n} {e : Fin n × Fin n} (h : IsConsecArc v c e.1 e.2) :
    arcCenterIdx v e = c := by
  have he : e ∈ allUpperArcs v :=
    Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩⟩
  exact consecArc_center_unique v hv (arcCenterIdx_spec v he) h

/-- The `y`-coordinate function along the upper semicircular arc `e`. -/
noncomputable def arcEdgeY (v : Fin n → Pt) (e : Fin n × Fin n) (x : ℝ) : ℝ :=
  (v (arcCenterIdx v e)).2 + Real.sqrt (1 - (x - (v (arcCenterIdx v e)).1) ^ 2)

/-- Two consecutive arcs on the same upper semicircle whose open `x`-intervals overlap must be
identical. -/
lemma consecArc_eq_of_overlap (hv : StrictMono fun i => (v i).1)
    {c : Fin n} {e₁ e₂ : Fin n × Fin n}
    (h1 : IsConsecArc v c e₁.1 e₁.2) (h2 : IsConsecArc v c e₂.1 e₂.2)
    {x : ℝ} (h1l : (v e₁.1).1 < x) (h1r : x < (v e₁.2).1)
    (h2l : (v e₂.1).1 < x) (h2r : x < (v e₂.2).1) :
    e₁ = e₂ := by
  have h12 : e₁.1 < e₂.2 := hv.lt_iff_lt.mp (lt_trans h1l h2r)
  have h21 : e₂.1 < e₁.2 := hv.lt_iff_lt.mp (lt_trans h2l h1r)
  have hleft : e₁.1 = e₂.1 := by
    rcases lt_trichotomy e₁.1 e₂.1 with hlt | heq | hgt
    · exact absurd h2.1 (h1.2.2.2 e₂.1 hlt h21)
    · exact heq
    · exact absurd h1.1 (h2.2.2.2 e₁.1 hgt h12)
  have hright : e₁.2 = e₂.2 := by
    rcases lt_trichotomy e₁.2 e₂.2 with hlt | heq | hgt
    · exact absurd h1.2.1 (h2.2.2.2 e₁.2 (hleft ▸ h1.2.2.1) hlt)
    · exact heq
    · exact absurd h2.2.1 (h1.2.2.2 e₂.2 (hleft.symm ▸ h2.2.2.1) hgt)
  exact Prod.ext hleft hright

lemma onUpperUnitCircle_arcEdgeY
    {e : Fin n × Fin n} (he : e ∈ allUpperArcs v)
    {x : ℝ} (hx1 : (v e.1).1 < x) (hx2 : x < (v e.2).1) :
    OnUpperUnitCircle (v (arcCenterIdx v e)) (x, arcEdgeY v e x) := by
  have hspec := arcCenterIdx_spec v he
  have h1 := upperUnitCircle_x_bounds (Finset.mem_filter.mp hspec.1).2
  have h2 := upperUnitCircle_x_bounds (Finset.mem_filter.mp hspec.2.1).2
  exact onUpperUnitCircle_of_sqrt (by linarith) (by linarith)

/-- The upper-semicircle consecutive arcs form a `ProperCurveDrawing` (every crossing pair is
automatically vertex-disjoint by the Rhombus Lemma). -/
lemma properCurveDrawing_allUpperArcs (hv : StrictMono fun i => (v i).1) :
    ProperCurveDrawing v (allUpperArcs v) (arcEdgeY v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    exact (arcCenterIdx_spec v he).2.2.1
  · intro e _
    have hcont : Continuous (arcEdgeY v e) :=
      continuous_const.add
        (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_id.sub continuous_const).pow 2)))
    exact hcont.continuousOn
  · intro e he
    have hspec := arcCenterIdx_spec v he
    exact (upperUnitCircle_eq_sqrt (Finset.mem_filter.mp hspec.1).2).symm
  · intro e he
    have hspec := arcCenterIdx_spec v he
    exact (upperUnitCircle_eq_sqrt (Finset.mem_filter.mp hspec.2.1).2).symm
  · intro e he k hk1 hk2 heq
    have hspec := arcCenterIdx_spec v he
    have hon := onUpperUnitCircle_arcEdgeY v he (hv hk1) (hv hk2)
    have hpt : ((v k).1, arcEdgeY v e (v k).1) = v k := Prod.ext rfl heq
    rw [hpt] at hon
    exact hspec.2.2.2 k hk1 hk2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hon⟩)
  · intro e₁ he₁ e₂ he₂ hcr
    rcases hcr with ⟨hne, x, h1l, h1r, h2l, h2r, hy⟩
    have hspec1 := arcCenterIdx_spec v he₁
    have hspec2 := arcCenterIdx_spec v he₂
    have hc_ne : arcCenterIdx v e₁ ≠ arcCenterIdx v e₂ := by
      intro hc_eq
      rw [hc_eq] at hspec1
      exact hne (consecArc_eq_of_overlap v hv hspec1 hspec2 h1l h1r h2l h2r)
    have hvc_ne : v (arcCenterIdx v e₁) ≠ v (arcCenterIdx v e₂) :=
      fun h => hc_ne (hv.injective (congrArg Prod.fst h))
    have hz1 : OnUpperUnitCircle (v (arcCenterIdx v e₁)) (x, arcEdgeY v e₁ x) :=
      onUpperUnitCircle_arcEdgeY v he₁ h1l h1r
    have hz2 : OnUpperUnitCircle (v (arcCenterIdx v e₂)) (x, arcEdgeY v e₁ x) := by
      rw [hy]; exact onUpperUnitCircle_arcEdgeY v he₂ h2l h2r
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have hu1' : OnUpperUnitCircle (v (arcCenterIdx v e₁)) (v u) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
      rcases hu1 with rfl | rfl
      · exact (Finset.mem_filter.mp hspec1.1).2
      · exact (Finset.mem_filter.mp hspec1.2.1).2
    have hu2' : OnUpperUnitCircle (v (arcCenterIdx v e₂)) (v u) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu2
      rcases hu2 with rfl | rfl
      · exact (Finset.mem_filter.mp hspec2.1).2
      · exact (Finset.mem_filter.mp hspec2.2.1).2
    have hzu := upperUnitCircle_inter_at_most_one hvc_ne hz1 hu1' hz2 hu2'
    have hzx : x = (v u).1 := congrArg Prod.fst hzu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
    rcases hu1 with rfl | rfl <;> linarith

/-- Every pair of distinct upper unit semicircles produces at most one crossing, so
`2 * cr(E) ≤ n²`. -/
lemma two_mul_curveCrossingNumber_allUpperArcs_le (hv : StrictMono fun i => (v i).1) :
    2 * curveCrossingNumber v (arcEdgeY v) (allUpperArcs v) ≤ n * n := by
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  have h2pairs : 2 * pairs.card ≤ n * n := by
    let pairsRev : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.2 < p.1
    have hdisj : Disjoint pairs pairsRev := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [pairs, pairsRev, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1 h2
    have hcard_eq : pairsRev.card = pairs.card := by
      have himg : pairs.image Prod.swap = pairsRev := by
        ext ⟨a, b⟩
        simp only [Finset.mem_image, pairs, pairsRev, Finset.mem_filter, Finset.mem_univ, true_and,
          Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
        exact ⟨fun ⟨x, y, hlt, h1, h2⟩ => by subst h1; subst h2; exact hlt,
          fun hlt => ⟨b, a, hlt, rfl, rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ Prod.swap_injective]
    have hsub : pairs ∪ pairsRev ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hcard_eq, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] at hle
    omega
  -- Map each crossing pair `s(e₁, e₂)` to `(min c₁ c₂, max c₁ c₂) ∈ pairs`.
  let mapPair : Sym2 (Fin n × Fin n) → Fin n × Fin n :=
    Sym2.lift ⟨fun e₁ e₂ => (min (arcCenterIdx v e₁) (arcCenterIdx v e₂),
                             max (arcCenterIdx v e₁) (arcCenterIdx v e₂)),
      fun e₁ e₂ => Prod.ext (min_comm _ _) (max_comm _ _)⟩
  have hmap_mem : ∀ c ∈ curveCrossingPairs v (arcEdgeY v) (allUpperArcs v), mapPair c ∈ pairs := by
    intro c hc
    rcases mem_curveCrossingPairs_iff.mp hc with ⟨e₁, he₁, e₂, he₂, hcr, rfl⟩
    rcases hcr with ⟨hne, x, h1l, h1r, h2l, h2r, _⟩
    have hc_ne : arcCenterIdx v e₁ ≠ arcCenterIdx v e₂ := by
      intro heq
      have hspec1 := arcCenterIdx_spec v he₁
      have hspec2 := arcCenterIdx_spec v he₂
      rw [heq] at hspec1
      exact hne (consecArc_eq_of_overlap v hv hspec1 hspec2 h1l h1r h2l h2r)
    simp only [pairs, mapPair, Sym2.lift_mk, Finset.mem_filter, Finset.mem_univ, true_and]
    exact min_lt_max.mpr hc_ne
  have hmap_inj : Set.InjOn mapPair (curveCrossingPairs v (arcEdgeY v) (allUpperArcs v) : Set _) := by
    intro p₁ hp₁ p₂ hp₂ hpeq
    rcases mem_curveCrossingPairs_iff.mp hp₁ with ⟨e₁, he₁, e₂, he₂, hcr1, rfl⟩
    rcases mem_curveCrossingPairs_iff.mp hp₂ with ⟨f₁, hf₁, f₂, hf₂, hcr2, rfl⟩
    rcases hcr1 with ⟨hne1, x₁, h1l, h1r, h2l, h2r, hy1⟩
    rcases hcr2 with ⟨hne2, x₂, g1l, g1r, g2l, g2r, hy2⟩
    have hspec_e1 := arcCenterIdx_spec v he₁
    have hspec_e2 := arcCenterIdx_spec v he₂
    have hspec_f1 := arcCenterIdx_spec v hf₁
    have hspec_f2 := arcCenterIdx_spec v hf₂
    set c₁ := arcCenterIdx v e₁
    set c₂ := arcCenterIdx v e₂
    set d₁ := arcCenterIdx v f₁
    set d₂ := arcCenterIdx v f₂
    have hc_ne : c₁ ≠ c₂ := by
      intro heq
      have h1' := hspec_e1
      rw [heq] at h1'
      exact hne1 (consecArc_eq_of_overlap v hv h1' hspec_e2 h1l h1r h2l h2r)
    have hvc_ne : v c₁ ≠ v c₂ := fun h => hc_ne (hv.injective (congrArg Prod.fst h))
    simp only [mapPair, Sym2.lift_mk, Prod.mk.injEq] at hpeq
    -- From `(min c₁ c₂, max c₁ c₂) = (min d₁ d₂, max d₁ d₂)`, either `(c₁, c₂) = (d₁, d₂)` or `(d₂, d₁)`.
    have hcases : (c₁ = d₁ ∧ c₂ = d₂) ∨ (c₁ = d₂ ∧ c₂ = d₁) := by
      rcases le_total c₁ c₂ with hle_c | hle_c <;> rcases le_total d₁ d₂ with hle_d | hle_d
      · rw [min_eq_left hle_c, max_eq_right hle_c, min_eq_left hle_d, max_eq_right hle_d] at hpeq
        exact Or.inl hpeq
      · rw [min_eq_left hle_c, max_eq_right hle_c, min_eq_right hle_d, max_eq_left hle_d] at hpeq
        exact Or.inr ⟨hpeq.1, hpeq.2⟩
      · rw [min_eq_right hle_c, max_eq_left hle_c, min_eq_left hle_d, max_eq_right hle_d] at hpeq
        exact Or.inr ⟨hpeq.2, hpeq.1⟩
      · rw [min_eq_right hle_c, max_eq_left hle_c, min_eq_right hle_d, max_eq_left hle_d] at hpeq
        exact Or.inl ⟨hpeq.2, hpeq.1⟩
    have hz1_c1 : OnUpperUnitCircle (v c₁) (x₁, arcEdgeY v e₁ x₁) :=
      onUpperUnitCircle_arcEdgeY v he₁ h1l h1r
    have hz1_c2 : OnUpperUnitCircle (v c₂) (x₁, arcEdgeY v e₁ x₁) := by
      rw [hy1]; exact onUpperUnitCircle_arcEdgeY v he₂ h2l h2r
    have hz2_d1 : OnUpperUnitCircle (v d₁) (x₂, arcEdgeY v f₁ x₂) :=
      onUpperUnitCircle_arcEdgeY v hf₁ g1l g1r
    have hz2_d2 : OnUpperUnitCircle (v d₂) (x₂, arcEdgeY v f₁ x₂) := by
      rw [hy2]; exact onUpperUnitCircle_arcEdgeY v hf₂ g2l g2r
    rcases hcases with ⟨hcd1, hcd2⟩ | ⟨hcd1, hcd2⟩
    · have hz2_c1 : OnUpperUnitCircle (v c₁) (x₂, arcEdgeY v f₁ x₂) := hcd1 ▸ hz2_d1
      have hz2_c2 : OnUpperUnitCircle (v c₂) (x₂, arcEdgeY v f₁ x₂) := hcd2 ▸ hz2_d2
      have hxeq : x₁ = x₂ :=
        congrArg Prod.fst (upperUnitCircle_inter_at_most_one hvc_ne hz1_c1 hz2_c1 hz1_c2 hz2_c2)
      subst hxeq
      have he1_f1 : e₁ = f₁ :=
        consecArc_eq_of_overlap v hv hspec_e1 (hcd1 ▸ hspec_f1) h1l h1r g1l g1r
      have he2_f2 : e₂ = f₂ :=
        consecArc_eq_of_overlap v hv hspec_e2 (hcd2 ▸ hspec_f2) h2l h2r g2l g2r
      rw [he1_f1, he2_f2]
    · have hz2_c1 : OnUpperUnitCircle (v c₁) (x₂, arcEdgeY v f₁ x₂) := hcd1 ▸ hz2_d2
      have hz2_c2 : OnUpperUnitCircle (v c₂) (x₂, arcEdgeY v f₁ x₂) := hcd2 ▸ hz2_d1
      have hxeq : x₁ = x₂ :=
        congrArg Prod.fst (upperUnitCircle_inter_at_most_one hvc_ne hz1_c1 hz2_c1 hz1_c2 hz2_c2)
      subst hxeq
      have he1_f2 : e₁ = f₂ :=
        consecArc_eq_of_overlap v hv hspec_e1 (hcd1 ▸ hspec_f2) h1l h1r g2l g2r
      have he2_f1 : e₂ = f₁ :=
        consecArc_eq_of_overlap v hv hspec_e2 (hcd2 ▸ hspec_f1) h2l h2r g1l g1r
      rw [he1_f2, he2_f1, Sym2.eq_swap]
  have hle : curveCrossingNumber v (arcEdgeY v) (allUpperArcs v) ≤ pairs.card := by
    unfold curveCrossingNumber
    rw [← Finset.card_image_of_injOn hmap_inj]
    refine Finset.card_le_card fun p hp => ?_
    rcases Finset.mem_image.mp hp with ⟨c, hc, rfl⟩
    exact hmap_mem c hc
  omega

/-- Main sorted upper-semicircle incidence bound:
`∑ c : Fin n, |upperSet v c| ≤ 5 * n^(4/3)`. -/
theorem sum_card_upperSet_le_five_mul_rpow (hv : StrictMono fun i => (v i).1) :
    ((∑ c : Fin n, (upperSet v c).card : ℕ) : ℝ) ≤ 5 * (n : ℝ) ^ (4 / 3 : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    simp
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hn_le_rpow : (n : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hE_bound : ((allUpperArcs v).card : ℝ) ≤ 4 * (n : ℝ) ^ (4 / 3 : ℝ) := by
    by_cases hdense : 4 * n ≤ (allUpperArcs v).card
    · have hprop := properCurveDrawing_allUpperArcs v hv
      have hcr_ineq := curveCrossing_number_ineq_mul hv hprop hdense
      have hcr_le : (2 : ℝ) * (curveCrossingNumber v (arcEdgeY v) (allUpperArcs v) : ℝ) ≤
          (n : ℝ) * (n : ℝ) := by
        exact_mod_cast two_mul_curveCrossingNumber_allUpperArcs_le v hv
      have hcube : ((allUpperArcs v).card : ℝ) ^ 3 ≤ (4 * (n : ℝ) ^ (4 / 3 : ℝ)) ^ 3 := by
        have hrpow_cube : ((n : ℝ) ^ (4 / 3 : ℝ)) ^ 3 = (n : ℝ) ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_nonneg]
          norm_num
        have h32 : ((allUpperArcs v).card : ℝ) ^ 3 ≤ 32 * (n : ℝ) ^ 4 := by
          have : 64 * (n : ℝ) ^ 2 * (curveCrossingNumber v (arcEdgeY v) (allUpperArcs v) : ℝ) =
              32 * (n : ℝ) ^ 2 * (2 * (curveCrossingNumber v (arcEdgeY v) (allUpperArcs v) : ℝ)) := by
            ring
          nlinarith [sq_nonneg (n : ℝ)]
        have h64 : (4 * (n : ℝ) ^ (4 / 3 : ℝ)) ^ 3 = 64 * (n : ℝ) ^ 4 := by
          rw [mul_pow, hrpow_cube]; norm_num
        rw [h64]
        have hn4 : (0 : ℝ) ≤ (n : ℝ) ^ 4 := by positivity
        linarith
      by_contra hlt
      push Not at hlt
      have hpos : (0 : ℝ) ≤ 4 * (n : ℝ) ^ (4 / 3 : ℝ) := by positivity
      have : (4 * (n : ℝ) ^ (4 / 3 : ℝ)) ^ 3 < ((allUpperArcs v).card : ℝ) ^ 3 :=
        pow_lt_pow_left₀ hlt hpos (by norm_num)
      linarith
    · push Not at hdense
      have hE_le : ((allUpperArcs v).card : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast (le_of_lt hdense)
      linarith
  have hsum_le : ((∑ c : Fin n, (upperSet v c).card : ℕ) : ℝ) ≤
      ((allUpperArcs v).card : ℝ) + (n : ℝ) := by
    exact_mod_cast sum_card_upperSet_le v hv
  linarith

end SortedUpperArcs

/-! ### Part 4: Unsorted Finite Point Sets in `ℝ × ℝ` -/

/-- Number of unordered pairs of points in `P ⊆ ℝ × ℝ` at Euclidean distance `1`. -/
noncomputable def unitDistNumPt (P : Finset Pt) : ℕ :=
  (P.sym2.filter fun p => (p.out.1.1 - p.out.2.1) ^ 2 + (p.out.1.2 - p.out.2.2) ^ 2 = 1).card

/-- **Spencer–Szemerédi–Trotter / Székely Planar Unit-Distance Theorem in `ℝ × ℝ`**:
Every finite set `P ⊆ ℝ × ℝ` determines at most `5 * |P|^(4/3)` unit-distance pairs. -/
theorem unitDistNumPt_le_five_mul_rpow (P : Finset Pt) :
    (unitDistNumPt P : ℝ) ≤ 5 * (P.card : ℝ) ^ (4 / 3 : ℝ) := by
  -- Step 1: Rotate `P` so all `x`-coordinates are pairwise distinct.
  obtain ⟨t, ht⟩ := exists_rot_distinct_x P
  let Q : Finset Pt := P.image (rotPt t)
  have hQ_card : Q.card = P.card := Finset.card_image_of_injective P (rotPt_injective t)
  have hQ_injx : Set.InjOn Prod.fst (Q : Set Pt) := by
    intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
    by_contra hne
    exact ht p hp q hq (fun h => hne (by rw [h])) hab
  -- Step 2: Order `Q` by strictly increasing `x`-coordinate.
  let xs : Finset ℝ := Q.image Prod.fst
  have hxs_card : xs.card = Q.card := Finset.card_image_of_injOn hQ_injx
  let n := Q.card
  let xEmb : Fin n ↪o ℝ := xs.orderEmbOfFin hxs_card
  have hex_pt : ∀ i : Fin n, ∃ p ∈ Q, p.1 = xEmb i := fun i =>
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem xs hxs_card i)
  let v : Fin n → Pt := fun i => Classical.choose (hex_pt i)
  have hv_mem : ∀ i : Fin n, v i ∈ Q := fun i => (Classical.choose_spec (hex_pt i)).1
  have hv_x : ∀ i : Fin n, (v i).1 = xEmb i := fun i => (Classical.choose_spec (hex_pt i)).2
  have hv_strict : StrictMono fun i => (v i).1 := by
    intro i j hij; dsimp only; rw [hv_x i, hv_x j]; exact xEmb.strictMono hij
  have hv_inj : Function.Injective v := fun i j hij =>
    hv_strict.injective (congrArg Prod.fst hij)
  have hv_surj : ∀ p ∈ Q, ∃ i : Fin n, v i = p := by
    intro p hp
    have hpx : p.1 ∈ Set.range xEmb := by
      rw [Finset.range_orderEmbOfFin xs hxs_card]
      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    obtain ⟨i, hi⟩ := hpx
    exact ⟨i, hQ_injx (hv_mem i) hp ((hv_x i).trans hi)⟩
  -- Step 3: Inject unit-distance pairs of `P` into `Σ c : Fin n, upperSet v c`.
  let U : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun ci => ci.2 ∈ upperSet v ci.1
  have hU_card : U.card = ∑ c : Fin n, (upperSet v c).card := by
    have hpart : U = Finset.univ.biUnion (fun c : Fin n => (upperSet v c).map
        ⟨fun i => (c, i), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨c, i⟩
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      constructor
      · intro hi; exact ⟨c, i, hi, rfl⟩
      · rintro ⟨_, _, hi, h⟩
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact hi
    rw [hpart, Finset.card_biUnion]
    · simp
    · intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x h1 h2
      simp only [Finset.mem_map] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  let unitPairsP :=
    P.sym2.filter fun p => (p.out.1.1 - p.out.2.1) ^ 2 + (p.out.1.2 - p.out.2.2) ^ 2 = 1
  have hpair_to_U : unitPairsP.card ≤ U.card := by
    -- Every `e ∈ unitPairsP` maps to an ordered pair `(c, i) ∈ U` with `s(v c, v i) = Sym2.map (rotPt t) e`.
    have hex_ci : ∀ e ∈ unitPairsP, ∃ ci ∈ U, s(v ci.1, v ci.2) = Sym2.map (rotPt t) e := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨he_sym, hdist⟩
      generalize hp_eq : e.out = ab at hdist
      have hout_eq : s(ab.1, ab.2) = e := by rw [← hp_eq]; exact Quot.out_eq e
      have h1P : ab.1 ∈ P := (Finset.mem_sym2_iff.mp he_sym) ab.1 (by rw [← hout_eq]; simp)
      have h2P : ab.2 ∈ P := (Finset.mem_sym2_iff.mp he_sym) ab.2 (by rw [← hout_eq]; simp)
      obtain ⟨i₁, hi₁⟩ := hv_surj (rotPt t ab.1) (Finset.mem_image_of_mem _ h1P)
      obtain ⟨i₂, hi₂⟩ := hv_surj (rotPt t ab.2) (Finset.mem_image_of_mem _ h2P)
      have hdist_v : ((v i₁).1 - (v i₂).1) ^ 2 + ((v i₁).2 - (v i₂).2) ^ 2 = 1 := by
        rw [hi₁, hi₂, rotPt_distSq, hdist]
      have hmap_eq : s(v i₁, v i₂) = Sym2.map (rotPt t) e := by
        rw [hi₁, hi₂, ← hout_eq]; rfl
      rcases le_total (v i₁).2 (v i₂).2 with hle | hle
      · refine ⟨(i₁, i₂), ?_, hmap_eq⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by linarith, hle⟩⟩⟩
      · refine ⟨(i₂, i₁), ?_, by rw [Sym2.eq_swap]; exact hmap_eq⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by linarith, hle⟩⟩⟩
    -- Clean direct proof via `Sym2.map (rotPt t)`:
    let unitPairsQ := unitPairsP.image (Sym2.map (rotPt t))
    have hcard_PQ : unitPairsQ.card = unitPairsP.card :=
      Finset.card_image_of_injective _ (Sym2.map.injective (rotPt_injective t))
    have hsub : unitPairsQ ⊆ U.image (fun ci => s(v ci.1, v ci.2)) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨e, he, rfl⟩
      obtain ⟨ci, hciU, hcieq⟩ := hex_ci e he
      exact Finset.mem_image.mpr ⟨ci, hciU, hcieq⟩
    calc unitPairsP.card
        = unitPairsQ.card := hcard_PQ.symm
      _ ≤ (U.image (fun ci => s(v ci.1, v ci.2))).card := Finset.card_le_card hsub
      _ ≤ U.card := Finset.card_image_le
  -- Step 4: Conclude from `sum_card_upperSet_le_five_mul_rpow`.
  have hbound := sum_card_upperSet_le_five_mul_rpow v hv_strict
  have hcast : (unitDistNumPt P : ℝ) ≤ ((∑ c : Fin n, (upperSet v c).card : ℕ) : ℝ) := by
    exact_mod_cast (hpair_to_U.trans (le_of_eq hU_card))
  have hn_eq : n = P.card := hQ_card
  rw [← hn_eq]
  exact hcast.trans hbound

end Erdos1085
