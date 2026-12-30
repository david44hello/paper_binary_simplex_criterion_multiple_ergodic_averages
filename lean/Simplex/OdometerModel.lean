-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.SparsePrediction
public import Simplex.BirkhoffApprox
public import Simplex.PoissonTorus
public import Simplex.Theorem31
public import Simplex.SupportRestrict
public import Simplex.OdometerBase
public import Simplex.CircleExtension
public import Simplex.StrictErgodicPush

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory Finset BigOperators
namespace SimplexParity

/-- Standard textbook Birkhoff `L¹` upper bound on the `limsup` of Cesàro averages of a
nonnegative bounded measurable function (G. D. Birkhoff 1931):
`∫ limsup_N (1/N) ∑_{n=1}^N g(T^n x) ∂μ ≤ ∫ g ∂μ`. -/
def BirkhoffL1Bound : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X), MeasurePreserving T μ μ →
    ∀ (g : X → ℝ), BoundedMeasurable g → (∀ x, 0 ≤ g x) →
      ∫ x, Filter.limsup (fun N : ℕ => (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, g (T^[n] x)) atTop ∂μ ≤
        ∫ x, g x ∂μ

/-- Combined Weiss [Corollary 1] + Frej–Huczek [Theorem 1.2] uniquely ergodic zero-dimensional
model theorem for free ergodic Cantor `ℤ^k`-actions (Section 5):
given a compact metrizable zero-dimensional space `Y` with a free continuous commuting
`ℤ^k`-action `S_Y` and an ergodic invariant Borel probability measure `μ_Y`, there exists a
compact metrizable zero-dimensional space `X` with commuting homeomorphisms `S_X`, a unique
`S_X`-invariant Borel probability measure `μ_X`, and a measure-theoretic isomorphism `(Φ, Ψ)`
intertwining `S_X` and `S_Y`. (Full support / strict ergodicity is then derived in Lean by
restricting to the topological support via `restrict_to_support_strictly_ergodic`.) -/
def FrejHuczekWeissModel (k : ℕ) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [TotallyDisconnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (S_Y : Fin k → Y ≃ₜ Y),
    (∀ i j y, S_Y i (S_Y j y) = S_Y j (S_Y i y)) →
    (∀ y : Y, ∀ g : Lat k,
      actZ (fun j => (S_Y j).toMeasurableEquiv) g y = y → g = 0) →
    ∀ (μ_Y : Measure Y) [IsProbabilityMeasure μ_Y],
    (∀ j, MeasurePreserving (S_Y j) μ_Y μ_Y) →
    (∀ E : Set Y, MeasurableSet E →
      (∀ g : Lat k, actZ (fun j => (S_Y j).toMeasurableEquiv) g ⁻¹' E = E) →
      μ_Y E = 0 ∨ μ_Y E = 1) →
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : SecondCountableTopology X) (_ : TotallyDisconnectedSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X)
      (S_X : Fin k → X ≃ₜ X) (μ_X : Measure X) (_ : IsProbabilityMeasure μ_X)
      (Φ : X → Y) (Ψ : Y → X),
      (∀ i j x, S_X i (S_X j x) = S_X j (S_X i x)) ∧
      (∀ j, MeasurePreserving (S_X j) μ_X μ_X) ∧
      (∀ ν : Measure X, IsProbabilityMeasure ν →
        (∀ j, MeasurePreserving (S_X j) ν ν) → ν = μ_X) ∧
      MeasurePreserving Φ μ_X μ_Y ∧
      MeasurePreserving Ψ μ_Y μ_X ∧
      (∀ᵐ x ∂μ_X, Ψ (Φ x) = x) ∧
      (∀ᵐ y ∂μ_Y, Φ (Ψ y) = y) ∧
      (∀ j : Fin k, ∀ᵐ x ∂μ_X, Φ (S_X j x) = S_Y j (Φ x))

private lemma om_compact_inside {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (A : Set X) (hA : MeasurableSet A) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : Set X, K ⊆ A ∧ IsCompact K ∧ (μ (A \ K)).toReal < δ := by
  have he : 0 < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
  obtain ⟨K, hKA, hK, hsmall⟩ :=
    hA.exists_isCompact_sdiff_lt (measure_ne_top μ A) he.ne'
  refine ⟨K, hKA, hK, ?_⟩
  have h := (ENNReal.toReal_lt_toReal (measure_ne_top μ (A \ K))
    ENNReal.ofReal_ne_top).mpr hsmall
  rwa [ENNReal.toReal_ofReal hδ.le] at h

private lemma om_clopen_between {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X]
    (K U : Set X) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ C : Set X, IsClopen C ∧ K ⊆ C ∧ C ⊆ U := by
  classical
  have hb : TopologicalSpace.IsTopologicalBasis {s : Set X | IsClopen s} := by
    first
    | exact isTopologicalBasis_isClopen
    | exact isTopologicalBasis_isClopen X
  have hex : ∀ x : K, ∃ V : Set X, IsClopen V ∧ x.val ∈ V ∧ V ⊆ U := by
    intro x
    exact hb.mem_nhds_iff.mp (hU.mem_nhds (hKU x.property))
  choose V hV hxV hVU using hex
  have hcover : K ⊆ ⋃ x : K, V x := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ :=
    hK.elim_finite_subcover V (fun x => (hV x).isOpen) hcover
  refine ⟨⋃ x ∈ t, V x, ?_, ht, ?_⟩
  · clear ht
    induction t using Finset.induction_on with
    | empty => simp [isClopen_empty]
    | @insert i s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (hV i).union ih
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨_, hxi⟩ := Set.mem_iUnion.mp hi
    exact hVU i hxi

private lemma om_clopen_bit {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [TotallyDisconnectedSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (a : X → Bit) (ha : Measurable a) (δ : ℝ) (hδ : 0 < δ) :
    ∃ g : X → Bit, Continuous g ∧ (μ {x | a x ≠ g x}).toReal < δ := by
  classical
  let A : Set X := a ⁻¹' {1}
  have hA : MeasurableSet A := ha (measurableSet_singleton _)
  obtain ⟨K, hKA, hK, hKδ⟩ :=
    om_compact_inside μ A hA (δ / 2) (by positivity)
  obtain ⟨L, hLA, hL, hLδ⟩ :=
    om_compact_inside μ Aᶜ hA.compl (δ / 2) (by positivity)
  have hKL : K ⊆ Lᶜ := by
    intro x hx hxl
    exact hLA hxl (hKA hx)
  obtain ⟨C, hC, hKC, hCL⟩ :=
    om_clopen_between K Lᶜ hK hL.isClosed.isOpen_compl hKL
  let g : X → Bit := fun x => if x ∈ C then 1 else 0
  have hg : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ C
    · apply (show ContinuousAt (fun _ : X => (1 : Bit)) x from continuousAt_const).congr
      filter_upwards [hC.isOpen.mem_nhds hx] with y hy
      simp [g, hy]
    · apply (show ContinuousAt (fun _ : X => (0 : Bit)) x from continuousAt_const).congr
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [g, show y ∉ C from hy]
  refine ⟨g, hg, ?_⟩
  have hbit : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
  have hsub : {x | a x ≠ g x} ⊆ (A \ K) ∪ (Aᶜ \ L) := by
    intro x hx
    change a x ≠ g x at hx
    by_cases h : a x = 1
    · left
      refine ⟨h, ?_⟩
      intro hmem
      exact hx (by simp [g, hKC hmem, h])
    · right
      have hz : a x = 0 := (hbit (a x)).resolve_right h
      refine ⟨h, ?_⟩
      intro hmem
      have hn : x ∉ C := fun hc => hCL hc hmem
      exact hx (by simp [g, hn, hz])
  have hu : μ {x | a x ≠ g x} ≤ μ (A \ K) + μ (Aᶜ \ L) :=
    (measure_mono (μ := μ) hsub).trans (measure_union_le (A \ K) (Aᶜ \ L))
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) hu
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hreal
  linarith

private lemma om_sum_meas {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

private lemma om_prod_meas {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i).mul ih

private lemma om_sign_bound (b : Bit) : |bitSign b| ≤ 1 := by
  have h : ∀ c : Bit, c = 0 ∨ c = 1 := by decide
  unfold bitSign
  split <;> norm_num

private lemma om_multi_meas {X : Type} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (a : Fin k → X → Bit)
    (ha : ∀ j, Measurable (a j)) (N : ℕ) :
    Measurable (multiAvg S (fun j x => bitSign (a j x)) N) := by
  have hs : Measurable bitSign := measurable_of_countable _
  unfold multiAvg
  apply Measurable.mul measurable_const
  apply om_sum_meas
  intro n
  apply om_prod_meas
  intro j
  exact hs.comp ((ha j).comp ((S j).measurable.iterate n))

private lemma om_avg_bounds (u : ℕ → ℝ) (N : ℕ)
    (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 2) :
    0 ≤ (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, u n ∧
    (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, u n ≤ 2 := by
  constructor
  · exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun n _ => (hu n).1)
  · by_cases hN : N = 0
    · simp [hN]
    have hn : 0 < (N : ℝ) := by positivity
    have hsum : (∑ n ∈ Finset.Icc 1 N, u n) ≤ (N : ℝ) * 2 := by
      calc
        _ ≤ ∑ _n ∈ Finset.Icc 1 N, (2 : ℝ) :=
          Finset.sum_le_sum fun n _ => (hu n).2
        _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hn]
    simpa [mul_comm] using hsum

private def omUpper (u : ℕ → ℝ) : Set ℝ :=
  {t | ∀ᶠ n in atTop, u n ≤ t}

private lemma om_limsup_bounds (u : ℕ → ℝ)
    (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 2) :
    0 ≤ Filter.limsup u atTop ∧ Filter.limsup u atTop ≤ 2 ∧
    (∀ t : ℝ, (∀ᶠ n in atTop, u n ≤ t) → Filter.limsup u atTop ≤ t) ∧
    (∀ t : ℝ, Filter.limsup u atTop < t → ∀ᶠ n in atTop, u n < t) := by
  have htwo : (2 : ℝ) ∈ omUpper u :=
    Eventually.of_forall fun n => (hu n).2
  have hne : (omUpper u).Nonempty := ⟨2, htwo⟩
  have hlow : ∀ t ∈ omUpper u, 0 ≤ t := by
    intro t ht
    obtain ⟨n, hn⟩ := (show ∀ᶠ n in atTop, u n ≤ t from ht).exists
    exact (hu n).1.trans hn
  have hbd : BddBelow (omUpper u) := ⟨0, hlow⟩
  change 0 ≤ sInf (omUpper u) ∧ sInf (omUpper u) ≤ 2 ∧
    (∀ t : ℝ, (∀ᶠ n in atTop, u n ≤ t) → sInf (omUpper u) ≤ t) ∧
    (∀ t : ℝ, sInf (omUpper u) < t → ∀ᶠ n in atTop, u n < t)
  refine ⟨le_csInf hne hlow, csInf_le hbd htwo,
    fun _ ht => csInf_le hbd ht, ?_⟩
  intro t ht
  have hex : ∃ r ∈ omUpper u, r < t := by
    by_contra! h
    exact (not_le_of_gt ht) (le_csInf hne h)
  obtain ⟨r, hr, hrt⟩ := hex
  exact (show ∀ᶠ n in atTop, u n ≤ r from hr).mono
    fun _ hn => hn.trans_lt hrt

private lemma om_limsup_meas {X : Type} [MeasurableSpace X]
    (u : ℕ → X → ℝ) (hm : ∀ n, Measurable (u n))
    (hb : ∀ n x, 0 ≤ u n x ∧ u n x ≤ 2) :
    Measurable (fun x => Filter.limsup (fun n => u n x) atTop) := by
  apply measurable_of_Iio
  intro c
  have he :
      (fun x => Filter.limsup (fun n => u n x) atTop) ⁻¹' Set.Iio c =
      ⋃ r : ℚ, ⋃ (_ : (r : ℝ) < c), ⋃ N : ℕ,
        ⋂ n : ℕ, ⋂ (_ : N ≤ n), {x | u n x ≤ (r : ℝ)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion,
      Set.mem_iInter, Set.mem_setOf_eq]
    have h := om_limsup_bounds (fun n => u n x) (fun n => hb n x)
    constructor
    · intro hx
      obtain ⟨r, hr, hrc⟩ := exists_rat_btwn hx
      obtain ⟨N, hN⟩ := eventually_atTop.1 (h.2.2.2 _ hr)
      exact ⟨r, hrc, N, fun n hn => (hN n hn).le⟩
    · rintro ⟨r, hrc, N, hN⟩
      exact (h.2.2.1 _ (eventually_atTop.2 ⟨N, hN⟩)).trans_lt hrc
  rw [he]
  exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => measurableSet_le (hm n) measurable_const

private def omError {X : Type} [MeasurableSpace X]
    (T : X ≃ᵐ X) (d : X → ℝ) (x : X) : ℝ :=
  Filter.limsup
    (fun N : ℕ => (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, d (T^[n] x))
    atTop

private lemma om_error_control {X : Type} [MeasurableSpace X]
    (hbirk : BirkhoffL1Bound) (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (a b : X → Bit) (ha : Measurable a) (hb : Measurable b) :
    ∃ E : X → ℝ, Measurable E ∧ Integrable E μ ∧
      (∀ x, 0 ≤ E x) ∧
      (∫ x, E x ∂μ) ≤ 2 * (μ {x | a x ≠ b x}).toReal ∧
      ∀ x, ∀ t : ℝ, E x < t →
        ∀ᶠ N : ℕ in atTop,
          (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
            |bitSign (a (T^[n] x)) - bitSign (b (T^[n] x))| < t := by
  classical
  let A : Set X := {x | a x ≠ b x}
  have hA : MeasurableSet A := (measurableSet_eq_fun ha hb).compl
  let d : X → ℝ := A.indicator (fun _ => (2 : ℝ))
  have hd : Measurable d := measurable_const.indicator hA
  have hdb : ∀ x, 0 ≤ d x ∧ d x ≤ 2 := by
    intro x
    by_cases hx : x ∈ A <;> simp [d, hx]
  have hdiff : ∀ x, |bitSign (a x) - bitSign (b x)| ≤ d x := by
    intro x
    by_cases hx : x ∈ A
    · rw [show d x = 2 by simp [d, hx]]
      exact (abs_sub _ _).trans (by
        linarith [om_sign_bound (a x), om_sign_bound (b x)])
    · have he : a x = b x := by
        by_contra h
        exact hx h
      simp [d, hx, he]
  let u : ℕ → X → ℝ := fun N x =>
    (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, d (T^[n] x)
  have hum : ∀ N, Measurable (u N) := by
    intro N
    exact measurable_const.mul
      (om_sum_meas (Finset.Icc 1 N) (fun n x => d (T^[n] x))
        (fun n => hd.comp (T.measurable.iterate n)))
  have hub : ∀ N x, 0 ≤ u N x ∧ u N x ≤ 2 := by
    intro N x
    exact om_avg_bounds (fun n => d (T^[n] x)) N (fun n => hdb _)
  let E := omError T d
  have hEm : Measurable E := om_limsup_meas u hum hub
  have hEb : ∀ x, 0 ≤ E x ∧ E x ≤ 2 := by
    intro x
    have h := om_limsup_bounds (fun n => u n x) (fun n => hub n x)
    exact ⟨h.1, h.2.1⟩
  have hEi : Integrable E μ := by
    apply (integrable_const (2 : ℝ)).mono' hEm.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hEb x).1]
      exact (hEb x).2
  refine ⟨E, hEm, hEi, fun x => (hEb x).1, ?_, ?_⟩
  · have hbm : BoundedMeasurable d := by
      refine ⟨hd, 2, ?_⟩
      first
      | intro x
        rw [abs_of_nonneg (hdb x).1]
        exact (hdb x).2
      | constructor
        · norm_num
        · intro x
          rw [abs_of_nonneg (hdb x).1]
          exact (hdb x).2
    have hi : (∫ x, E x ∂μ) ≤ ∫ x, d x ∂μ :=
      hbirk μ T hT d hbm (fun x => (hdb x).1)
    refine hi.trans_eq ?_
    change (∫ x, A.indicator (fun _ => (2 : ℝ)) x ∂μ) =
      2 * (μ A).toReal
    rw [integral_indicator hA, setIntegral_const]
    simp [Measure.real, mul_comm]
  · intro x t ht
    have h := om_limsup_bounds (fun n => u n x) (fun n => hub n x)
    filter_upwards [h.2.2.2 t ht] with N hN
    apply lt_of_le_of_lt _ hN
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun n _ => hdiff (T^[n] x)) (by positivity)

private lemma om_close_control {X : Type} [MeasurableSpace X] {k : ℕ}
    (hbirk : BirkhoffL1Bound) (μ : Measure X) [IsProbabilityMeasure μ]
    (S : Fin k → X ≃ᵐ X) (hmp : ∀ j, MeasurePreserving (S j) μ μ)
    (a b : Fin k → X → Bit) (ha : ∀ j, Measurable (a j))
    (hb : ∀ j, Measurable (b j))
    (δ : ℝ) (hδ : ∀ j, (μ {x | a j x ≠ b j x}).toReal < δ) :
    ∃ F : X → ℝ, Measurable F ∧ Integrable F μ ∧ (∀ x, 0 ≤ F x) ∧
      (∫ x, F x ∂μ) ≤ (k : ℝ) * (2 * δ) ∧
      ∀ x, ∀ t : ℝ, F x < t →
        ∀ᶠ N : ℕ in atTop,
          |multiAvg S (fun j y => bitSign (a j y)) N x -
            multiAvg S (fun j y => bitSign (b j y)) N x| < t := by
  classical
  choose E hEm hEi hEn hEl hEt using
    fun j => om_error_control hbirk μ (S j) (hmp j) (a j) (b j) (ha j) (hb j)
  let F : X → ℝ := fun x => ∑ j, E j x
  have hFm : Measurable F := om_sum_meas Finset.univ E hEm
  have hFi : Integrable F μ := by
    exact integrable_finsetSum _ (fun j _ => hEi j)
  refine ⟨F, hFm, hFi, fun x => Finset.sum_nonneg (fun j _ => hEn j x), ?_, ?_⟩
  · unfold F
    rw [integral_finsetSum _ (fun j _ => hEi j)]
    calc
      _ ≤ ∑ _j : Fin k, 2 * δ := by
        apply Finset.sum_le_sum
        intro j _
        exact (hEl j).trans (by linarith [hδ j])
      _ = _ := by simp [nsmul_eq_mul]
  · intro x t ht
    let ε : ℝ := (t - F x) / ((k : ℝ) + 1)
    have hε : 0 < ε := div_pos (sub_pos.mpr ht) (by positivity)
    have heq : ε * ((k : ℝ) + 1) = t - F x :=
      div_mul_cancel₀ _ (by positivity)
    have hs : (∑ j : Fin k, (E j x + ε)) < t := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      change F x + (k : ℝ) * ε < t
      linarith
    have hall : ∀ᶠ N : ℕ in atTop, ∀ j : Fin k,
        (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
          |bitSign (a j ((S j)^[n] x)) - bitSign (b j ((S j)^[n] x))| <
            E j x + ε := by
      exact eventually_all.mpr fun j => hEt j x _ (lt_add_of_pos_right _ hε)
    filter_upwards [hall] with N hN
    apply lt_of_le_of_lt
      (abs_multiAvg_sub_le S (fun j y => bitSign (a j y))
        (fun j y => bitSign (b j y))
        (fun _ _ => om_sign_bound _) (fun _ _ => om_sign_bound _) N x)
    exact lt_of_le_of_lt (Finset.sum_le_sum fun j _ => (hN j).le) hs

private lemma om_ae_inf_zero {X : Type} [MeasurableSpace X]
    (μ : Measure X) (F : ℕ → X → ℝ)
    (hm : ∀ n, Measurable (F n)) (hi : ∀ n, Integrable (F n) μ)
    (hn : ∀ n x, 0 ≤ F n x)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ n, (∫ x, F n x ∂μ) < ε) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ n, F n x < ε := by
  let G : X → ℝ := fun x => ⨅ n, F n x
  have hGn : ∀ x, 0 ≤ G x := fun x => le_ciInf fun n => hn n x
  have hle : ∀ n x, G x ≤ F n x := by
    intro n x
    have hb : BddBelow (Set.range fun i => F i x) :=
      ⟨0, by rintro _ ⟨i, rfl⟩; exact hn i x⟩
    exact ciInf_le hb n
  have hGm : Measurable G := by
    apply measurable_of_Iio
    intro c
    have he : G ⁻¹' Set.Iio c = ⋃ n, (F n) ⁻¹' Set.Iio c := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion]
      constructor
      · intro hx
        by_contra! h
        exact (not_le_of_gt hx) (le_ciInf h)
      · rintro ⟨n, hn'⟩
        exact (hle n x).trans_lt hn'
    rw [he]
    exact MeasurableSet.iUnion fun n => hm n measurableSet_Iio
  have hGi : Integrable G μ := by
    apply (hi 0).mono' hGm.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hGn x)]
      exact hle 0 x
  have hzero : (∫ x, G x ∂μ) = 0 := by
    apply le_antisymm _ (integral_nonneg hGn)
    by_contra! h
    obtain ⟨n, hsmall⟩ := hs _ h
    exact (not_le_of_gt hsmall) (integral_mono hGi (hi n) (hle n))
  have hae : G =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg hGn hGi).mp hzero
  filter_upwards [hae] with x hx
  intro ε hε
  by_contra! h
  have hεG : ε ≤ G x := le_ciInf h
  change G x = 0 at hx
  linarith

private lemma om_converges_of_approx
    (u : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (F : ℕ → ℝ)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ i, F i < ε)
    (hclose : ∀ i, ∀ t : ℝ, F i < t →
      ∀ᶠ n in atTop, |u n - v i n| < t)
    (hconv : ∀ i, ∃ L : ℝ, Tendsto (v i) atTop (𝓝 L)) :
    ∃ L : ℝ, Tendsto u atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨i, hi⟩ := hsmall (ε / 4) (by positivity)
  obtain ⟨L, hL⟩ := hconv i
  have hv := Metric.tendsto_nhds.mp hL (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hclose i _ hi).and hv)
  refine ⟨N, ?_⟩
  intro m hm n hn
  have hm' := hN m hm
  have hn' := hN n hn
  rw [Real.dist_eq] at hm' hn' ⊢
  have h₁ := abs_lt.mp hm'.1
  have h₂ := abs_lt.mp hm'.2
  have h₃ := abs_lt.mp hn'.1
  have h₄ := abs_lt.mp hn'.2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Clopen sign approximation preserves failure of a.e. convergence (Section 5, Theorem 5.1):
on a compact metrizable zero-dimensional probability space `(X, μ)` with commuting automorphisms
`S`, if binary observations `a_1, ..., a_k : X → Bit` fail `ConvergesAE`, then assuming
`BirkhoffL1Bound`, there exist continuous (locally constant) binary observations
`g_1, ..., g_k : X → Bit` whose `multiAvg` still fails `ConvergesAE`. -/
theorem clopen_approx_preserves_failure {k : ℕ} (hbirk : BirkhoffL1Bound)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [TotallyDisconnectedSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (S : Fin k → X ≃ᵐ X) (hmp : ∀ j, MeasurePreserving (S j) μ μ)
    (a : Fin k → X → Bit) (ha : ∀ j, Measurable (a j))
    (hfail : ¬ ConvergesAE μ (multiAvg S (fun j x => bitSign (a j x)))) :
    ∃ g : Fin k → X → Bit,
      (∀ j, Continuous (g j)) ∧
      ¬ ConvergesAE μ (multiAvg S (fun j x => bitSign (g j x))) := by
  classical
  by_contra h
  have hconv : ∀ g : Fin k → X → Bit, (∀ j, Continuous (g j)) →
      ConvergesAE μ (multiAvg S (fun j x => bitSign (g j x))) := by
    intro g hg
    by_contra hg'
    exact h ⟨g, hg, hg'⟩
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ : ∀ n, 0 < δ n := fun n => by unfold δ; positivity
  choose g hg hsmall using
    fun n j => om_clopen_bit μ (a j) (ha j) (δ n) (hδ n)
  choose F hFm hFi hFn hFl hFt using
    fun n => om_close_control hbirk μ S hmp a (g n) ha
      (fun j => (hg n j).measurable) (δ n) (hsmall n)
  have hlim : Tendsto δ atTop (𝓝 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim' : Tendsto (fun n => (k : ℝ) * (2 * δ n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (k : ℝ))).mul
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hlim)
  have hFs : ∀ ε : ℝ, 0 < ε → ∃ n, (∫ x, F n x ∂μ) < ε := by
    intro ε hε
    obtain ⟨n, hn⟩ := (hlim'.eventually (gt_mem_nhds hε)).exists
    exact ⟨n, (hFl n).trans_lt hn⟩
  have hae := om_ae_inf_zero μ F hFm hFi hFn hFs
  have hall : ∀ᵐ x ∂μ, ∀ i : ℕ, ∃ L : ℝ,
      Tendsto (fun N => multiAvg S (fun j y => bitSign (g i j y)) N x)
        atTop (𝓝 L) :=
    ae_all_iff.mpr fun i => hconv (g i) (hg i)
  apply hfail
  filter_upwards [hae, hall] with x hx hx'
  exact om_converges_of_approx
    (fun N => multiAvg S (fun j y => bitSign (a j y)) N x)
    (fun i N => multiAvg S (fun j y => bitSign (g i j y)) N x)
    (fun i => F i x) hx (fun i => hFt i x) hx'

private lemma om_convergence_meas {X : Type} [MeasurableSpace X]
    (u : ℕ → X → ℝ) (hu : ∀ n, Measurable (u n)) :
    MeasurableSet {x | ∃ L : ℝ, Tendsto (fun n => u n x) atTop (𝓝 L)} := by
  have he :
      {x | ∃ L : ℝ, Tendsto (fun n => u n x) atTop (𝓝 L)} =
        ⋂ r : ℚ, ⋂ (_ : 0 < (r : ℝ)), ⋃ N : ℕ,
          ⋂ m : ℕ, ⋂ (_ : N ≤ m), ⋂ n : ℕ, ⋂ (_ : N ≤ n),
            {x | dist (u m x) (u n x) < (r : ℝ)} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · rintro ⟨L, hL⟩ r hr
      exact Metric.cauchySeq_iff.mp hL.cauchySeq _ hr
    · intro hx
      apply cauchySeq_tendsto_of_complete
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨r, hr, hrε⟩ := exists_rat_btwn hε
      obtain ⟨N, hN⟩ := hx r hr
      exact ⟨N, fun m hm n hn => (hN m hm n hn).trans hrε⟩
  rw [he]
  exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun N => MeasurableSet.iInter fun m =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun n =>
        MeasurableSet.iInter fun _ =>
          measurableSet_lt ((hu m).dist (hu n)) measurable_const

private lemma om_factor_failure {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {k : ℕ} (μ : Measure X) (ν : Measure Y)
    (S : Fin k → X ≃ᵐ X) (T : Fin k → Y ≃ᵐ Y)
    (hmp : ∀ j, MeasurePreserving (S j) μ μ)
    (P : X → Y) (hp : MeasurePreserving P μ ν)
    (he : ∀ j, ∀ᵐ x ∂μ, P (S j x) = T j (P x))
    (a : Fin k → Y → Bit) (ha : ∀ j, Measurable (a j))
    (hf : ¬ ConvergesAE ν (multiAvg T (fun j y => bitSign (a j y)))) :
    ¬ ConvergesAE μ (multiAvg S (fun j x => bitSign (a j (P x)))) := by
  have hit : ∀ j : Fin k, ∀ n : ℕ,
      ∀ᵐ x ∂μ, P ((S j)^[n] x) = (T j)^[n] (P x) := by
    intro j n
    induction n with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ n ih =>
      filter_upwards [he j, (hmp j).quasiMeasurePreserving.ae ih] with x hx hx'
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hx', hx]
  have hall : ∀ᵐ x ∂μ, ∀ j : Fin k, ∀ n : ℕ,
      P ((S j)^[n] x) = (T j)^[n] (P x) :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr (hit j)
  intro hc
  apply hf
  let u := multiAvg T (fun j y => bitSign (a j y))
  have hm := om_convergence_meas u (om_multi_meas T a ha)
  change ∀ᵐ y ∂ν, ∃ L : ℝ, Tendsto (fun n => u n y) atTop (𝓝 L)
  rw [← hp.map_eq, ae_map_iff hp.measurable.aemeasurable hm]
  filter_upwards [hall, hc] with x hx hx'
  have heq : (fun n => u n (P x)) =
      (fun n => multiAvg S (fun j z => bitSign (a j (P z))) n x) := by
    funext n
    simp only [u, multiAvg, hx]
  rw [heq]
  exact hx'

private lemma om_perm_factor {X Y : Type}
    (p : Equiv.Perm X) (q : Equiv.Perm Y) (f : X → Y)
    (h : ∀ x, f (p x) = q (f x)) (n : ℤ) (x : X) :
    f ((p ^ n) x) = (q ^ n) (f x) := by
  have hnat : ∀ (a : Equiv.Perm X) (b : Equiv.Perm Y),
      (∀ y, f (a y) = b (f y)) →
      ∀ m : ℕ, ∀ y, f ((a ^ m) y) = (b ^ m) (f y) := by
    intro a b hab m
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      rw [pow_succ', pow_succ']
      change f (a ((a ^ m) y)) = b ((b ^ m) (f y))
      rw [hab, ih]
  have hinv : ∀ y, f (p⁻¹ y) = q⁻¹ (f y) := by
    intro y
    apply q.injective
    rw [← h]
    simp
  cases n with
  | ofNat n =>
    simpa only [Int.ofNat_eq_coe, zpow_natCast] using hnat p q h n x
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
    exact hnat p⁻¹ q⁻¹ hinv (n + 1) x

private lemma om_act_factor {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {k : ℕ} (S : Fin k → X ≃ᵐ X) (T : Fin k → Y ≃ᵐ Y)
    (P : X → Y) (he : ∀ j x, P (S j x) = T j (P x))
    (v : Lat k) (x : X) :
    P (actZ S v x) = actZ T v (P x) := by
  have hfold : ∀ l : List (Fin k), ∀ y : X,
      P (l.foldl (fun z j => ((S j : Equiv.Perm X) ^ (v j)) z) y) =
        l.foldl (fun z j => ((T j : Equiv.Perm Y) ^ (v j)) z) (P y) := by
    intro l
    induction l with
    | nil => intro y; rfl
    | cons j l ih =>
      intro y
      simp only [List.foldl_cons]
      rw [ih, om_perm_factor (S j : Equiv.Perm X) (T j : Equiv.Perm Y)
        P (he j) (v j) y]
  exact hfold (List.finRange k) x

private def omFold {X : Type} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (v : Lat k) (l : List (Fin k)) (x : X) : X :=
  l.foldl (fun y j => ((S j : Equiv.Perm X) ^ (v j)) y) x

private lemma om_act_zero {X : Type} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (x : X) :
    actZ S 0 x = x := by
  have h : ∀ l : List (Fin k), ∀ y : X, omFold S 0 l y = y := by
    intro l
    induction l with
    | nil => intro y; rfl
    | cons i l ih =>
      intro y
      change omFold S 0 l (((S i : Equiv.Perm X) ^ ((0 : Lat k) i)) y) = y
      rw [ih]
      simp
  exact h (List.finRange k) x

private lemma om_fold_comm {X : Type} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X)
    (hc : ∀ i j x, S i (S j x) = S j (S i x))
    (v : Lat k) (l : List (Fin k)) (j : Fin k) (x : X) :
    omFold S v l (S j x) = S j (omFold S v l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    change omFold S v l (((S i : Equiv.Perm X) ^ (v i)) (S j x)) =
      S j (omFold S v l (((S i : Equiv.Perm X) ^ (v i)) x))
    rw [← ih]
    exact congrArg (omFold S v l)
      (om_perm_factor (S i : Equiv.Perm X) (S i : Equiv.Perm X)
        (S j) (hc j i) (v i) x).symm

private lemma om_act_add {X : Type} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X)
    (hc : ∀ i j x, S i (S j x) = S j (S i x))
    (v w : Lat k) (x : X) :
    actZ S (v + w) x = actZ S v (actZ S w x) := by
  have h : ∀ l : List (Fin k), ∀ y : X,
      omFold S (v + w) l y = omFold S v l (omFold S w l y) := by
    intro l
    induction l with
    | nil => intro y; rfl
    | cons i l ih =>
      intro y
      change omFold S (v + w) l (((S i : Equiv.Perm X) ^ ((v + w) i)) y) =
        omFold S v l (((S i : Equiv.Perm X) ^ (v i))
          (omFold S w l (((S i : Equiv.Perm X) ^ (w i)) y)))
      rw [Pi.add_apply, zpow_add, ih]
      change omFold S v l (omFold S w l
          (((S i : Equiv.Perm X) ^ (v i)) (((S i : Equiv.Perm X) ^ (w i)) y))) = _
      rw [om_perm_factor (S i : Equiv.Perm X) (S i : Equiv.Perm X)
        (omFold S w l) (om_fold_comm S hc w l i) (v i)]
  exact h (List.finRange k) x

private lemma om_act_basis {X : Type} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (j : Fin k) (x : X) :
    actZ S (Pi.single j (1 : ℤ)) x = S j x := by
  classical
  let v : Lat k := Pi.single j (1 : ℤ)
  have h : ∀ l : List (Fin k), l.Nodup → ∀ y : X,
      omFold S v l y = if j ∈ l then S j y else y := by
    intro l
    induction l with
    | nil => intro _ y; simp [omFold]
    | cons i l ih =>
      intro hl y
      obtain ⟨hi, hl'⟩ := List.nodup_cons.mp hl
      change omFold S v l (((S i : Equiv.Perm X) ^ (v i)) y) = _
      rw [ih hl']
      by_cases hij : i = j
      · subst i
        simp [v, hi]
      · have hz : v i = 0 := Pi.single_eq_of_ne hij _
        simp [hz, Ne.symm hij]
  have hn : (List.finRange k).Nodup := by
    first
    | exact List.nodup_finRange k
    | exact List.nodup_finRange _
    | simpa using (List.nodup_range k).of_map
  change omFold S v (List.finRange k) x = _
  rw [h _ hn, if_pos (by simp)]

private lemma om_inverse_mp {X : Type} [MeasurableSpace X]
    (μ : Measure X) (T U : X → X) (ht : MeasurePreserving T μ μ)
    (hu : Measurable U) (hi : ∀ x, U (T x) = x) :
    MeasurePreserving U μ μ := by
  refine ⟨hu, ?_⟩
  calc
    μ.map U = (μ.map T).map U :=
      congrArg (fun ν : Measure X => ν.map U) ht.map_eq.symm
    _ = μ.map (U ∘ T) := Measure.map_map hu ht.measurable
    _ = μ := by
      rw [show U ∘ T = id from funext hi, Measure.map_id]

private lemma om_zpow_mp {X : Type} [MeasurableSpace X]
    (μ : Measure X) (T : X ≃ᵐ X) (ht : MeasurePreserving T μ μ)
    (n : ℤ) :
    MeasurePreserving (fun x => ((T : Equiv.Perm X) ^ n) x) μ μ := by
  have hnat : ∀ (a : Equiv.Perm X), MeasurePreserving a μ μ →
      ∀ m : ℕ, MeasurePreserving (fun x => (a ^ m) x) μ μ := by
    intro a ha m
    induction m with
    | zero =>
      rw [pow_zero]
      exact MeasurePreserving.id μ
    | succ m ih =>
      rw [pow_succ']
      exact ha.comp ih
  have hi : MeasurePreserving T.symm μ μ :=
    om_inverse_mp μ T T.symm ht T.symm.measurable T.symm_apply_apply
  cases n with
  | ofNat n =>
    simpa only [Int.ofNat_eq_coe, zpow_natCast] using
      hnat (T : Equiv.Perm X) ht n
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast, ← inv_pow]
    exact hnat (T : Equiv.Perm X)⁻¹ hi (n + 1)

private lemma om_act_mp {X : Type} [MeasurableSpace X] {k : ℕ}
    (μ : Measure X) (S : Fin k → X ≃ᵐ X)
    (hp : ∀ j, MeasurePreserving (S j) μ μ) (v : Lat k) :
    MeasurePreserving (actZ S v) μ μ := by
  have h : ∀ l : List (Fin k), MeasurePreserving (omFold S v l) μ μ := by
    intro l
    induction l with
    | nil => exact MeasurePreserving.id μ
    | cons i l ih =>
      exact ih.comp (om_zpow_mp μ (S i) (hp i) (v i))
  exact h (List.finRange k)

private lemma om_lattice_induction {k : ℕ} (P : Lat k → Prop)
    (hz : P 0) (hg : ∀ j, P (Pi.single j (1 : ℤ)))
    (ha : ∀ v w, P v → P w → P (v + w))
    (hn : ∀ v, P v → P (-v)) (v : Lat k) : P v := by
  classical
  have hnat : ∀ j : Fin k, ∀ n : ℕ, P (Pi.single j (n : ℤ)) := by
    intro j n
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      have he : (Pi.single j ((n + 1 : ℕ) : ℤ) : Lat k) =
          Pi.single j (n : ℤ) + Pi.single j (1 : ℤ) := by
        funext i
        by_cases h : i = j
        · subst i; simp
        · simp [Pi.single_eq_of_ne h]
      rw [he]
      exact ha _ _ ih (hg j)
  have hint : ∀ j : Fin k, ∀ n : ℤ, P (Pi.single j n) := by
    intro j n
    cases n with
    | ofNat n => exact hnat j n
    | negSucc n =>
      have he : (Pi.single j (Int.negSucc n) : Lat k) =
          -(Pi.single j ((n + 1 : ℕ) : ℤ) : Lat k) := by
        funext i
        by_cases h : i = j
        · subst i
          simp only [Pi.single_eq_same, Pi.neg_apply]
          omega
        · simp [Pi.single_eq_of_ne h]
      rw [he]
      exact hn _ (hnat j (n + 1))
  have hsum : ∀ s : Finset (Fin k), P (∑ j ∈ s, Pi.single j (v j)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact ha _ _ (hint j _) ih
  have he : (∑ j : Fin k, Pi.single j (v j) : Lat k) = v := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      exact Pi.single_eq_of_ne (Ne.symm hji) _
    · simp
  rw [← he]
  exact hsum Finset.univ

private lemma om_entropy_pull {X Y A : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure X) (ν : Measure Y)
    (P : X → Y) (hp : MeasurePreserving P μ ν)
    (f : X → A) (g : Y → A) (hg : Measurable g)
    (he : ∀ᵐ x ∂μ, f x = g (P x)) :
    shannonEntropy μ f = shannonEntropy ν g := by
  have hm : ∀ a : A, μ (f ⁻¹' {a}) = ν (g ⁻¹' {a}) := by
    intro a
    rw [← hp.map_eq, Measure.map_apply hp.measurable
      (hg (measurableSet_singleton a))]
    apply measure_congr
    filter_upwards [he] with x hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hx]
  have hm' : ∀ a : A, μ {x | f x = a} = ν {y | g y = a} := hm
  simp only [shannonEntropy, Measure.real, hm, hm']

private abbrev OmShiftSpace (k : ℕ) := Lat k → Fin k → Bit

private def omShift (k : ℕ) (j : Fin k) :
    OmShiftSpace k ≃ₜ OmShiftSpace k where
  toFun w v := w (v + Pi.single j (1 : ℤ))
  invFun w v := w (v - Pi.single j (1 : ℤ))
  left_inv w := by
    funext v
    simp
  right_inv w := by
    funext v
    simp
  continuous_toFun := continuous_pi fun _ => continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_apply _

private lemma om_shift_comm (k : ℕ) (i j : Fin k) (w : OmShiftSpace k) :
    omShift k i (omShift k j w) = omShift k j (omShift k i w) := by
  funext v
  change w (v + Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ)) =
    w (v + Pi.single j (1 : ℤ) + Pi.single i (1 : ℤ))
  rw [add_right_comm]

private def omFloorSmall {X : Type} [MeasurableSpace X] {k : ℕ}
    (μ : Measure X) (S : Fin k → X ≃ᵐ X) (a : Fin k → X → Bit) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ (r : Lat k) (D : ℕ → Finset (Lat k)),
    AdmissibleDigits k D →
      Tendsto (fun p : ℕ =>
        shannonEntropy μ (joinObs S (floorDigitSet q r D p) (fun x j => a j x)) /
          ((digitSumSet D p).card : ℝ)) atTop (𝓝 0)

private def omReadZero {k : ℕ} (j : Fin k) (w : OmShiftSpace k) : Bit :=
  w 0 j

private lemma om_read_zero_meas {k : ℕ} (j : Fin k) :
    Measurable (omReadZero j) := by
  have h₀ : Continuous (fun w : OmShiftSpace k => w 0) :=
    continuous_apply (0 : Lat k)
  have hj : Continuous (fun a : Fin k → Bit => a j) :=
    continuous_apply j
  exact (hj.comp h₀).measurable

private lemma om_symbolic_law {k : ℕ} (sys : CommSystem k)
    (a : Fin k → sys.X → Bit) (ha : ∀ j, Measurable (a j))
    (herg : ∀ E : Set sys.X, MeasurableSet E →
      (∀ v : Lat k, actZ sys.S v ⁻¹' E = E) → sys.μ E = 0 ∨ sys.μ E = 1)
    (hf : ¬ ConvergesAE sys.μ (multiAvg sys.S (fun j x => bitSign (a j x))))
    (hs : omFloorSmall sys.μ sys.S a) :
    ∃ (μ : Measure (OmShiftSpace k)) (_ : IsProbabilityMeasure μ),
      (∀ j, MeasurePreserving (omShift k j) μ μ) ∧
      (∀ E : Set (OmShiftSpace k), MeasurableSet E →
        (∀ v : Lat k, actZ (fun j => (omShift k j).toMeasurableEquiv) v ⁻¹' E = E) →
        μ E = 0 ∨ μ E = 1) ∧
      ¬ ConvergesAE μ (multiAvg (fun j => (omShift k j).toMeasurableEquiv)
        (fun j w => bitSign (omReadZero j w))) ∧
      omFloorSmall μ (fun j => (omShift k j).toMeasurableEquiv) omReadZero := by
  classical
  have hc : ∀ i j x, sys.S i (sys.S j x) = sys.S j (sys.S i x) := by
    cases sys
    assumption
  have hp : ∀ j, MeasurePreserving (sys.S j) sys.μ sys.μ := by
    cases sys
    assumption
  let T : Fin k → OmShiftSpace k ≃ᵐ OmShiftSpace k :=
    fun j => (omShift k j).toMeasurableEquiv
  let P : sys.X → OmShiftSpace k :=
    fun x v j => a j (actZ sys.S v x)
  have hPm : Measurable P := by
    apply measurable_pi_lambda
    intro v
    apply measurable_pi_lambda
    intro j
    exact (ha j).comp (om_act_mp sys.μ sys.S hp v).measurable
  have he : ∀ j x, P (sys.S j x) = T j (P x) := by
    intro j x
    funext v i
    change a i (actZ sys.S v (sys.S j x)) =
      a i (actZ sys.S (v + Pi.single j (1 : ℤ)) x)
    rw [om_act_add sys.S hc, om_act_basis]
  have hzero : ∀ x j, omReadZero j (P x) = a j x := by
    intro x j
    change a j (actZ sys.S 0 x) = a j x
    rw [om_act_zero]
  let μ := sys.μ.map P
  have hP : MeasurePreserving P sys.μ μ := ⟨hPm, rfl⟩
  haveI : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    unfold μ
    rw [Measure.map_apply hPm MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hT : ∀ j, MeasurePreserving (T j) μ μ := by
    intro j
    refine ⟨(T j).measurable, ?_⟩
    unfold μ
    rw [Measure.map_map (T j).measurable hPm]
    have he' : T j ∘ P = P ∘ sys.S j := funext fun x => (he j x).symm
    rw [he', ← Measure.map_map hPm (sys.S j).measurable, (hp j).map_eq]
  refine ⟨μ, inferInstance, hT, ?_, ?_, ?_⟩
  · intro E hE hi
    have hinv : ∀ v : Lat k, actZ sys.S v ⁻¹' (P ⁻¹' E) = P ⁻¹' E := by
      intro v
      ext x
      change P (actZ sys.S v x) ∈ E ↔ P x ∈ E
      rw [om_act_factor sys.S T P he]
      change P x ∈ actZ T v ⁻¹' E ↔ P x ∈ E
      rw [show actZ T v ⁻¹' E = E from hi v]
    have h := herg (P ⁻¹' E) (hPm hE) hinv
    unfold μ
    rw [Measure.map_apply hPm hE]
    exact h
  · intro hconv
    apply hf
    have hit : ∀ j : Fin k, ∀ n : ℕ, ∀ x,
        P ((sys.S j)^[n] x) = (T j)^[n] (P x) := by
      intro j n
      induction n with
      | zero => intro x; rfl
      | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, he]
    have havg : ∀ x, ∀ N : ℕ,
        multiAvg T (fun j w => bitSign (omReadZero j w)) N (P x) =
          multiAvg sys.S (fun j y => bitSign (a j y)) N x := by
      intro x N
      simp only [multiAvg, ← hit, hzero]
    change ∀ᵐ w ∂μ, ∃ L : ℝ,
      Tendsto (fun n => multiAvg T (fun j z => bitSign (omReadZero j z)) n w)
        atTop (𝓝 L) at hconv
    filter_upwards [hP.quasiMeasurePreserving.ae hconv] with x hx
    simpa only [havg] using hx
  · intro q hq r D hD
    refine (hs q hq r D hD).congr' ?_
    filter_upwards with p
    let B := floorDigitSet q r D p
    let f := joinObs sys.S B (fun x j => a j x)
    let g := joinObs T B (fun w j => omReadZero j w)
    have hgm : Measurable g := by
      apply measurable_pi_lambda
      intro v
      apply measurable_pi_lambda
      intro j
      exact (om_read_zero_meas j).comp
        (om_act_mp μ T hT v.val).measurable
    have hfg : ∀ x, f x = g (P x) := by
      intro x
      funext v j
      change a j (actZ sys.S v.val x) =
        omReadZero j (actZ T v.val (P x))
      rw [← om_act_factor sys.S T P he, hzero]
    exact congrArg (fun z : ℝ => z / ((digitSumSet D p).card : ℝ))
      (om_entropy_pull sys.μ μ P hP f g hgm (Eventually.of_forall hfg))

private abbrev OmJoining (k : ℕ) := OmShiftSpace k × (Fin k → Odom1)

private def omJoinedShift (k : ℕ) (j : Fin k) :
    OmJoining k ≃ₜ OmJoining k :=
  (omShift k j).prodCongr (odomShift k j)

private lemma om_joined_comm (k : ℕ) (i j : Fin k) (y : OmJoining k) :
    omJoinedShift k i (omJoinedShift k j y) =
      omJoinedShift k j (omJoinedShift k i y) := by
  exact Prod.ext (om_shift_comm k i j y.1) (odomShift_comm k i j y.2)

private lemma om_joined_free (k : ℕ) (y : OmJoining k) (v : Lat k)
    (hv : actZ (fun j => (omJoinedShift k j).toMeasurableEquiv) v y = y) :
    v = 0 := by
  apply odomShift_free k y.2 v
  have he := om_act_factor
    (fun j => (omJoinedShift k j).toMeasurableEquiv)
    (fun j => (odomShift k j).toMeasurableEquiv)
    Prod.snd (fun _ _ => rfl) v y
  rw [hv] at he
  exact he.symm

private lemma om_ae_act_factor {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y] {k : ℕ}
    (μ : Measure X) (S : Fin k → X ≃ᵐ X) (T : Fin k → Y ≃ᵐ Y)
    (hc : ∀ i j x, S i (S j x) = S j (S i x))
    (hc' : ∀ i j y, T i (T j y) = T j (T i y))
    (hp : ∀ j, MeasurePreserving (S j) μ μ)
    (P : X → Y) (he : ∀ j, ∀ᵐ x ∂μ, P (S j x) = T j (P x))
    (v : Lat k) :
    ∀ᵐ x ∂μ, P (actZ S v x) = actZ T v (P x) := by
  let Q : Lat k → Prop := fun w =>
    ∀ᵐ x ∂μ, P (actZ S w x) = actZ T w (P x)
  change Q v
  apply om_lattice_induction Q _ _ _ _ v
  · exact Eventually.of_forall fun x => by rw [om_act_zero, om_act_zero]
  · intro j
    unfold Q
    filter_upwards [he j] with x hx
    rw [om_act_basis, om_act_basis, hx]
  · intro a b ha hb
    unfold Q at ha hb ⊢
    filter_upwards [hb, (om_act_mp μ S hp b).quasiMeasurePreserving.ae ha]
      with x hx hy
    rw [om_act_add S hc, om_act_add T hc', hy, hx]
  · intro a ha
    unfold Q at ha ⊢
    filter_upwards [(om_act_mp μ S hp (-a)).quasiMeasurePreserving.ae ha]
      with x hx
    rw [← om_act_add S hc, add_neg_cancel, om_act_zero] at hx
    have h := congrArg (actZ T (-a)) hx
    rw [← om_act_add T hc', neg_add_cancel, om_act_zero] at h
    exact h.symm

private def omMass {X A : Type} [MeasurableSpace X]
    (μ : Measure X) (f : X → A) (a : A) : ℝ :=
  (μ (f ⁻¹' {a})).toReal

private lemma om_mass_partition {X A : Type} [MeasurableSpace X]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → A) (hf : Measurable f)
    (E : Set X) (hE : MeasurableSet E) :
    (∑ a : A, (μ (E ∩ f ⁻¹' {a})).toReal) = (μ E).toReal := by
  classical
  let B : A → Set X := fun a => E ∩ f ⁻¹' {a}
  have hm : ∀ a, MeasurableSet (B a) :=
    fun a => hE.inter (hf (measurableSet_singleton a))
  have hd : Pairwise (fun a b => Disjoint (B a) (B b)) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' : f x = a := hx.2
    have hy' : f x = b := hy.2
    exact hab (hx'.symm.trans hy')
  have he : (⋃ a, B a) = E := by
    ext x
    simp [B]
  have hsum : (∑ a, μ (B a)) = μ E := by
    calc
      (∑ a, μ (B a)) = ∑' a, μ (B a) := (tsum_fintype _).symm
      _ = μ (⋃ a, B a) := (measure_iUnion hd hm).symm
      _ = μ E := congrArg μ he
  change (∑ a, (μ (B a)).toReal) = _
  rw [← ENNReal.toReal_sum (fun a _ => measure_ne_top μ (B a)), hsum]

private lemma om_mass_total {X A : Type} [MeasurableSpace X]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → A) (hf : Measurable f) :
    (∑ a, omMass μ f a) = 1 := by
  simpa [omMass] using om_mass_partition μ f hf Set.univ MeasurableSet.univ

private lemma om_mass_rows {X A B : Type} [MeasurableSpace X]
    [Fintype B] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → A) (g : X → B) (hf : Measurable f) (hg : Measurable g)
    (a : A) :
    (∑ b, omMass μ (fun x => (f x, g x)) (a, b)) = omMass μ f a := by
  have he : ∀ b : B, (fun x => (f x, g x)) ⁻¹' {(a, b)} =
      (f ⁻¹' {a}) ∩ (g ⁻¹' {b}) := by
    intro b
    ext x
    simp
  simpa only [omMass, he] using
    om_mass_partition μ g hg (f ⁻¹' {a}) (hf (measurableSet_singleton a))

private lemma om_mass_cols {X A B : Type} [MeasurableSpace X]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → A) (g : X → B) (hf : Measurable f) (hg : Measurable g)
    (b : B) :
    (∑ a, omMass μ (fun x => (f x, g x)) (a, b)) = omMass μ g b := by
  have he : ∀ a : A, (fun x => (f x, g x)) ⁻¹' {(a, b)} =
      (g ⁻¹' {b}) ∩ (f ⁻¹' {a}) := by
    intro a
    ext x
    simp [and_comm]
  simpa only [omMass, he] using
    om_mass_partition μ f hf (g ⁻¹' {b}) (hg (measurableSet_singleton b))

private lemma om_entropy_formula {X A : Type} [MeasurableSpace X] [Fintype A]
    (μ : Measure X) (f : X → A) :
    shannonEntropy μ f = ∑ a, omMass μ f a * (-Real.log (omMass μ f a)) := by
  unfold shannonEntropy
  apply Finset.sum_congr rfl
  intro a _
  unfold omMass Real.negMulLog
  ring

private lemma om_weight_rows {A B : Type} [Fintype A] [Fintype B]
    (p : A → B → ℝ) (u : A → ℝ)
    (hr : ∀ a, (∑ b, p a b) = u a) (w : A → ℝ) :
    (∑ a, ∑ b, p a b * w a) = ∑ a, u a * w a := by
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_mul, hr]

private lemma om_weight_cols {A B : Type} [Fintype A] [Fintype B]
    (p : A → B → ℝ) (v : B → ℝ)
    (hc : ∀ b, (∑ a, p a b) = v b) (w : B → ℝ) :
    (∑ a, ∑ b, p a b * w b) = ∑ b, v b * w b := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_mul, hc]

private lemma om_entropy_mono {X A B : Type} [MeasurableSpace X]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → A) (g : X → B) (hf : Measurable f) (hg : Measurable g)
    (hdet : ∀ x y, g x = g y → f x = f y) :
    shannonEntropy μ f ≤ shannonEntropy μ g := by
  let p : A → B → ℝ := fun a b => omMass μ (fun x => (f x, g x)) (a, b)
  let u := omMass μ f
  let v := omMass μ g
  have hr : ∀ a, (∑ b, p a b) = u a := om_mass_rows μ f g hf hg
  have hc : ∀ b, (∑ a, p a b) = v b := om_mass_cols μ f g hf hg
  have hn : ∀ a b, 0 ≤ p a b := fun _ _ => ENNReal.toReal_nonneg
  rw [om_entropy_formula, om_entropy_formula]
  change (∑ a, u a * (-Real.log (u a))) ≤ ∑ b, v b * (-Real.log (v b))
  rw [← om_weight_rows p u hr (fun a => -Real.log (u a)),
    ← om_weight_cols p v hc (fun b => -Real.log (v b))]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  by_cases h : p a b = 0
  · simp [h]
  have hp := lt_of_le_of_ne (hn a b) (Ne.symm h)
  have hv : 0 < v b := by
    rw [← hc b]
    exact hp.trans_le (Finset.single_le_sum (fun i _ => hn i b)
      (Finset.mem_univ a))
  have hex : ∃ x, f x = a ∧ g x = b := by
    by_contra hnone
    have hempty : (fun x => (f x, g x)) ⁻¹' {(a, b)} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
        Set.notMem_empty, iff_false]
      exact fun hx => hnone ⟨x, hx⟩
    exact h (by simp [p, omMass, hempty])
  obtain ⟨x, hx, hx'⟩ := hex
  have hsub : g ⁻¹' {b} ⊆ f ⁻¹' {a} := by
    intro y hy
    have hy' : g y = b := hy
    exact (hdet y x (hy'.trans hx'.symm)).trans hx
  have hvu : v b ≤ u a :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
  exact mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log hv hvu)) hp.le

private lemma om_gibbs_bound {p u v : ℝ}
    (hp : 0 ≤ p) (hu : 0 ≤ u) (hv : 0 ≤ v) (hpu : p ≤ u) (hpv : p ≤ v) :
    p * (-Real.log p) ≤
      p * (-Real.log u) + p * (-Real.log v) + (u * v - p) := by
  rcases hp.eq_or_lt with h | h
  · subst p
    simpa using mul_nonneg hu hv
  have hu' := h.trans_le hpu
  have hv' := h.trans_le hpv
  have hlog := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (mul_pos hu' hv') h)) h.le
  rw [Real.log_div (mul_pos hu' hv').ne' h.ne',
    Real.log_mul hu'.ne' hv'.ne', mul_sub, mul_sub,
    show p * (u * v / p) = u * v by field_simp, mul_one] at hlog
  linarith

private lemma om_entropy_pair {X A B : Type} [MeasurableSpace X]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → A) (g : X → B) (hf : Measurable f) (hg : Measurable g) :
    shannonEntropy μ (fun x => (f x, g x)) ≤
      shannonEntropy μ f + shannonEntropy μ g := by
  let p : A → B → ℝ := fun a b => omMass μ (fun x => (f x, g x)) (a, b)
  let u := omMass μ f
  let v := omMass μ g
  have hr : ∀ a, (∑ b, p a b) = u a := om_mass_rows μ f g hf hg
  have hc : ∀ b, (∑ a, p a b) = v b := om_mass_cols μ f g hf hg
  have hn : ∀ a b, 0 ≤ p a b := fun _ _ => ENNReal.toReal_nonneg
  have hu : (∑ a, u a) = 1 := om_mass_total μ f hf
  have hv : (∑ b, v b) = 1 := om_mass_total μ g hg
  have hp : (∑ a, ∑ b, p a b) = 1 := by simp only [hr, hu]
  have huv : (∑ a, ∑ b, u a * v b) = 1 := by
    simp only [← Finset.mul_sum, hv, mul_one, hu]
  rw [om_entropy_formula, om_entropy_formula, om_entropy_formula,
    Fintype.sum_prod_type]
  change (∑ a, ∑ b, p a b * (-Real.log (p a b))) ≤
    (∑ a, u a * (-Real.log (u a))) + ∑ b, v b * (-Real.log (v b))
  calc
    _ ≤ ∑ a, ∑ b, (p a b * (-Real.log (u a)) +
        p a b * (-Real.log (v b)) + (u a * v b - p a b)) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      apply om_gibbs_bound (u := u a) (v := v b) (hn a b)
        ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      · rw [← hr a]
        exact Finset.single_le_sum (fun i _ => hn a i) (Finset.mem_univ b)
      · rw [← hc b]
        exact Finset.single_le_sum (fun i _ => hn i b) (Finset.mem_univ a)
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [om_weight_rows p u hr (fun a => -Real.log (u a)),
        om_weight_cols p v hc (fun b => -Real.log (v b)), huv, hp]
      ring

private def omBudget {X : Type} [MeasurableSpace X]
    (μ : Measure X) (R : X → X → Prop) (c : ℝ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : MeasurableSpace A)
    (_ : MeasurableSingletonClass A) (f : X → A),
    Measurable f ∧ (∀ x y, f x = f y → R x y) ∧ shannonEntropy μ f ≤ c

private lemma om_budget_obs {X A : Type} [MeasurableSpace X]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure X) (f : X → A) (hf : Measurable f) (c : ℝ)
    (hc : shannonEntropy μ f ≤ c) :
    omBudget μ (fun x y => f x = f y) c :=
  ⟨A, inferInstance, inferInstance, inferInstance, f, hf, fun _ _ h => h, hc⟩

private lemma om_budget_pair {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {R T U : X → X → Prop} {a b : ℝ}
    (hR : omBudget μ R a) (hT : omBudget μ T b)
    (h : ∀ x y, R x y → T x y → U x y) :
    omBudget μ U (a + b) := by
  obtain ⟨A, fA, mA, sA, f, hf, hfr, hfa⟩ := hR
  obtain ⟨B, fB, mB, sB, g, hg, hgt, hgb⟩ := hT
  refine ⟨A × B, inferInstance, inferInstance, inferInstance,
    fun x => (f x, g x), hf.prodMk hg, ?_, ?_⟩
  · intro x y he
    exact h x y (hfr x y (congrArg Prod.fst he))
      (hgt x y (congrArg Prod.snd he))
  · exact (om_entropy_pair μ f g hf hg).trans (add_le_add hfa hgb)

private lemma om_budget_finset {X I : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (s : Finset I)
    (R : I → X → X → Prop) (a : ℝ)
    (h : ∀ i, omBudget μ (R i) a) :
    omBudget μ (fun x y => ∀ i ∈ s, R i x y) ((s.card : ℝ) * a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Unit, inferInstance, inferInstance, inferInstance,
      fun _ => (), measurable_const, ?_, ?_⟩
    · simp
    · simp [shannonEntropy, Real.negMulLog]
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    refine om_budget_pair ih (h i) ?_
    intro x y hs hxy j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hxy
    · exact hs j hj

private lemma om_budget_bound {X A : Type} [MeasurableSpace X]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {R : X → X → Prop} {c : ℝ}
    (h : omBudget μ R c)
    (f : X → A) (hf : Measurable f)
    (hd : ∀ x y, R x y → f x = f y) :
    shannonEntropy μ f ≤ c := by
  obtain ⟨B, fB, mB, sB, g, hg, hgr, hgc⟩ := h
  exact (om_entropy_mono μ f g hf hg
    (fun x y he => hd x y (hgr x y he))).trans hgc

private lemma om_entropy_nonneg {X A : Type} [MeasurableSpace X]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → A) (hf : Measurable f) :
    0 ≤ shannonEntropy μ f := by
  have h := om_entropy_mono μ (fun _ : X => ()) f measurable_const hf
    (fun _ _ _ => rfl)
  simpa [shannonEntropy, Real.negMulLog] using h

private lemma om_small_bit_error {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b : X → Bit, Measurable a → Measurable b →
      (μ {x | a x ≠ b x}).toReal < δ →
      shannonEntropy μ (fun x => a x - b x) ≤ ε := by
  let H : ℝ → ℝ := fun p =>
    Real.negMulLog (1 - p) + Real.negMulLog p
  have hH : Continuous H :=
    (Real.continuous_negMulLog.comp
      (continuous_const.sub continuous_id)).add Real.continuous_negMulLog
  have hzero : H 0 = 0 := by simp [H, Real.negMulLog]
  obtain ⟨δ, hδ, hd⟩ :=
    Metric.continuousAt_iff.mp (hH.continuousAt (x := 0)) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro a b ha hb hab
  let d : X → Bit := fun x => a x - b x
  have hdm : Measurable d := by
    have hsub : Measurable (fun p : Bit × Bit => p.1 - p.2) :=
      measurable_of_countable _
    exact hsub.comp (ha.prodMk hb)
  have hbits : (Finset.univ : Finset Bit) = {0, 1} := by decide
  have hne : (0 : Bit) ≠ 1 := by decide
  have he : d ⁻¹' {1} = {x | a x ≠ b x} := by
    have h : ∀ u v : Bit, u - v = 1 ↔ u ≠ v := by decide
    ext x
    exact h (a x) (b x)
  let p := omMass μ d 1
  have hp : p < δ := by
    unfold p omMass
    rw [he]
    exact hab
  have hpn : 0 ≤ p := ENNReal.toReal_nonneg
  have ht := om_mass_total μ d hdm
  rw [hbits, Finset.sum_insert (by simp [hne]), Finset.sum_singleton] at ht
  have hm : omMass μ d 0 = 1 - p := by
    unfold p
    linarith
  have hc := hd (x := p) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hpn]
    exact hp)
  rw [Real.dist_eq, hzero, sub_zero] at hc
  change shannonEntropy μ d ≤ ε
  unfold shannonEntropy
  rw [hbits, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
  change Real.negMulLog (omMass μ d 0) + Real.negMulLog p ≤ ε
  rw [hm]
  exact (le_abs_self (H p)).trans hc.le

private abbrev OmLow (k N : ℕ) := Fin k → Fin N → Bit

private def omLow {k : ℕ} (N : ℕ) (z : Fin k → Odom1) : OmLow k N :=
  fun j n => z j n.val

private lemma om_low_meas {k : ℕ} (N : ℕ) :
    Measurable (omLow (k := k) N) := by
  apply measurable_pi_lambda
  intro j
  apply measurable_pi_lambda
  intro n
  exact (measurable_pi_apply n.val).comp (measurable_pi_apply j)

private lemma om_low_forward {k N : ℕ} (j : Fin k)
    (z w : Fin k → Odom1) (h : omLow N z = omLow N w) :
    omLow N (odomShift k j z) = omLow N (odomShift k j w) := by
  have hl : ∀ i : Fin k, ∀ n : ℕ, n < N → z i n = w i n :=
    fun i n hn => congrFun (congrFun h i) ⟨n, hn⟩
  funext i n
  change (if i = j then odomAddOne else Homeomorph.refl Odom1) (z i) n.val =
    (if i = j then odomAddOne else Homeomorph.refl Odom1) (w i) n.val
  split
  · change odomAddOneFun (z i) n.val = odomAddOneFun (w i) n.val
    have he : (∀ m < n.val, z i m = 1) ↔ (∀ m < n.val, w i m = 1) := by
      constructor
      · intro hz m hm
        rw [← hl i m (hm.trans n.isLt)]
        exact hz m hm
      · intro hw m hm
        rw [hl i m (hm.trans n.isLt)]
        exact hw m hm
    simp only [odomAddOneFun, he, hl i n.val n.isLt]
  · exact hl i n.val n.isLt

private lemma om_low_backward {k N : ℕ} (j : Fin k)
    (z w : Fin k → Odom1) (h : omLow N z = omLow N w) :
    omLow N ((odomShift k j).symm z) = omLow N ((odomShift k j).symm w) := by
  have hl : ∀ i : Fin k, ∀ n : ℕ, n < N → z i n = w i n :=
    fun i n hn => congrFun (congrFun h i) ⟨n, hn⟩
  funext i n
  change (if i = j then odomAddOne else Homeomorph.refl Odom1).symm (z i) n.val =
    (if i = j then odomAddOne else Homeomorph.refl Odom1).symm (w i) n.val
  split
  · change odomSubOneFun (z i) n.val = odomSubOneFun (w i) n.val
    have he : (∀ m < n.val, z i m = 0) ↔ (∀ m < n.val, w i m = 0) := by
      constructor
      · intro hz m hm
        rw [← hl i m (hm.trans n.isLt)]
        exact hz m hm
      · intro hw m hm
        rw [hl i m (hm.trans n.isLt)]
        exact hw m hm
    simp only [odomSubOneFun, he, hl i n.val n.isLt]
  · exact hl i n.val n.isLt

private lemma om_low_act {k N : ℕ} (v : Lat k)
    (z w : Fin k → Odom1) (h : omLow N z = omLow N w) :
    omLow N (actZ (fun j => (odomShift k j).toMeasurableEquiv) v z) =
      omLow N (actZ (fun j => (odomShift k j).toMeasurableEquiv) v w) := by
  let Z := Fin k → Odom1
  let T : Fin k → Z ≃ᵐ Z := fun j => (odomShift k j).toMeasurableEquiv
  have hnat : ∀ p : Equiv.Perm Z,
      (∀ x y, omLow N x = omLow N y → omLow N (p x) = omLow N (p y)) →
      ∀ n : ℕ, ∀ x y, omLow N x = omLow N y →
        omLow N ((p ^ n) x) = omLow N ((p ^ n) y) := by
    intro p hp n
    induction n with
    | zero =>
      intro x y hxy
      simpa using hxy
    | succ n ih =>
      intro x y hxy
      rw [pow_succ']
      exact hp _ _ (ih x y hxy)
  have hint : ∀ j : Fin k, ∀ n : ℤ, ∀ x y, omLow N x = omLow N y →
      omLow N (((T j : Equiv.Perm Z) ^ n) x) =
        omLow N (((T j : Equiv.Perm Z) ^ n) y) := by
    intro j n
    cases n with
    | ofNat n =>
      simpa only [Int.ofNat_eq_coe, zpow_natCast] using
        hnat (T j : Equiv.Perm Z) (om_low_forward j) n
    | negSucc n =>
      rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast, ← inv_pow]
      exact hnat (T j : Equiv.Perm Z)⁻¹ (om_low_backward j) (n + 1)
  have hfold : ∀ l : List (Fin k), ∀ x y, omLow N x = omLow N y →
      omLow N (omFold T v l x) = omLow N (omFold T v l y) := by
    intro l
    induction l with
    | nil => exact fun _ _ hxy => hxy
    | cons j l ih =>
      intro x y hxy
      exact ih _ _ (hint j (v j) x y hxy)
  exact hfold (List.finRange k) z w h

private lemma om_joined_low {k N : ℕ} (v : Lat k)
    (x y : OmJoining k) (h : omLow N x.2 = omLow N y.2) :
    omLow N (actZ (fun j => (omJoinedShift k j).toMeasurableEquiv) v x).2 =
      omLow N (actZ (fun j => (omJoinedShift k j).toMeasurableEquiv) v y).2 := by
  have he := om_act_factor
    (fun j => (omJoinedShift k j).toMeasurableEquiv)
    (fun j => (odomShift k j).toMeasurableEquiv)
    Prod.snd (fun _ _ => rfl) v
  rw [he x, he y]
  exact om_low_act v x.2 y.2 h

private lemma om_finite_memory {k : ℕ}
    (b : Fin k → OmJoining k → Bit) (hb : ∀ j, Continuous (b j)) :
    ∃ (C : Finset (Lat k)) (N : ℕ), ∀ x y : OmJoining k,
      (∀ v ∈ C, x.1 v = y.1 v) → omLow N x.2 = omLow N y.2 →
      ∀ j, b j x = b j y := by
  classical
  let Y := OmJoining k
  let I := Lat k × Fin k × ℕ
  let f : Y → Fin k → Bit := fun y j => b j y
  have hf : Continuous f := continuous_pi hb
  let A : Set (Y × Y) := {p | f p.1 ≠ f p.2}
  have hA : IsCompact A := by
    have ho : IsOpen {p : Y × Y | f p.1 = f p.2} := by
      let d : Y × Y → (Fin k → Bit) × (Fin k → Bit) :=
        fun p => (f p.1, f p.2)
      have hd : Continuous d :=
        (hf.comp continuous_fst).prodMk (hf.comp continuous_snd)
      exact (isOpen_discrete {p : (Fin k → Bit) × (Fin k → Bit) |
        p.1 = p.2}).preimage hd
    exact ho.isClosed_compl.isCompact
  let read : I → Y → Bit × Bit :=
    fun i y => (y.1 i.1 i.2.1, y.2 i.2.1 i.2.2)
  have hr : ∀ i, Continuous (read i) := by
    intro i
    exact ((continuous_apply i.2.1).comp
      ((continuous_apply i.1).comp continuous_fst)).prodMk
      ((continuous_apply i.2.2).comp
        ((continuous_apply i.2.1).comp continuous_snd))
  let U : I → Set (Y × Y) := fun i => {p | read i p.1 ≠ read i p.2}
  have hu : ∀ i, IsOpen (U i) := by
    intro i
    exact (isClosed_eq ((hr i).comp continuous_fst)
      ((hr i).comp continuous_snd)).isOpen_compl
  have hcover : A ⊆ ⋃ i, U i := by
    intro p hp
    by_contra hn
    have he : ∀ i, read i p.1 = read i p.2 := by
      intro i
      by_contra h
      exact hn (Set.mem_iUnion.mpr ⟨i, h⟩)
    have heq : p.1 = p.2 := by
      apply Prod.ext
      · funext v j
        exact congrArg Prod.fst (he (v, j, 0))
      · funext j n
        exact congrArg Prod.snd (he (0, j, n))
    exact hp (congrArg f heq)
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover U hu hcover
  let N := s.sup (fun i => i.2.2) + 1
  refine ⟨s.image Prod.fst, N, ?_⟩
  intro x y hx hy j
  have he : f x = f y := by
    by_contra hne
    have hmem : (x, y) ∈ A := hne
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs hmem)
    obtain ⟨his, hi'⟩ := Set.mem_iUnion.mp hi
    have hn : i.2.2 < N := Nat.lt_succ_of_le
      (Finset.le_sup (f := fun t : I => t.2.2) his)
    apply hi'
    apply Prod.ext
    · exact congrFun (hx i.1 (Finset.mem_image_of_mem _ his)) i.2.1
    · exact congrFun (congrFun hy i.2.1) ⟨i.2.2, hn⟩
  exact congrFun he j

private lemma om_shift_eval {k : ℕ} (v : Lat k) (w : OmShiftSpace k) (u : Lat k) :
    actZ (fun j => (omShift k j).toMeasurableEquiv) v w u = w (u + v) := by
  let T : Fin k → OmShiftSpace k ≃ᵐ OmShiftSpace k :=
    fun j => (omShift k j).toMeasurableEquiv
  let P : Lat k → Prop := fun a =>
    ∀ x : OmShiftSpace k, ∀ b : Lat k, actZ T a x b = x (b + a)
  have h : P v := by
    apply om_lattice_induction P _ _ _ _ v
    · intro x b
      rw [om_act_zero, add_zero]
    · intro j x b
      rw [om_act_basis]
      rfl
    · intro a b ha hb x c
      rw [om_act_add T (om_shift_comm k), ha, hb, add_assoc]
    · intro a ha x b
      have hh := ha (actZ T (-a) x) (b + (-a))
      rw [← om_act_add T (om_shift_comm k), add_neg_cancel, om_act_zero,
        add_assoc, neg_add_cancel, add_zero] at hh
      exact hh.symm
  exact h w u

private lemma om_shifted_block {k : ℕ} (B : Finset (Lat k))
    (v : Lat k) (y : OmJoining k) (i : B) :
    joinObs (fun j => (omShift k j).toMeasurableEquiv) B
        (fun w j => omReadZero j w)
        (actZ (fun j => (omShift k j).toMeasurableEquiv) v y.1) i =
      (actZ (fun j => (omJoinedShift k j).toMeasurableEquiv) i.val y).1 v := by
  let T : Fin k → OmShiftSpace k ≃ᵐ OmShiftSpace k :=
    fun j => (omShift k j).toMeasurableEquiv
  let U : Fin k → OmJoining k ≃ᵐ OmJoining k :=
    fun j => (omJoinedShift k j).toMeasurableEquiv
  have he := om_act_factor U T Prod.fst (fun _ _ => rfl) i.val y
  change actZ T i.val (actZ T v y.1) 0 = (actZ U i.val y).1 v
  rw [he]
  change actZ (fun j => (omShift k j).toMeasurableEquiv) i.val
      (actZ (fun j => (omShift k j).toMeasurableEquiv) v y.1) 0 =
    actZ (fun j => (omShift k j).toMeasurableEquiv) i.val y.1 v
  rw [om_shift_eval, om_shift_eval, om_shift_eval, zero_add, add_comm]

private lemma om_joining_entropy_bound {k : ℕ}
    (μ₀ : Measure (OmShiftSpace k)) [IsProbabilityMeasure μ₀]
    (ρ : Measure (OmJoining k)) [IsProbabilityMeasure ρ]
    (hρ : ∀ j, MeasurePreserving (omJoinedShift k j) ρ ρ)
    (hproj : ρ.map Prod.fst = μ₀)
    (a b : Fin k → OmJoining k → Bit)
    (ha : ∀ j, Measurable (a j)) (hb : ∀ j, Continuous (b j))
    (C : Finset (Lat k)) (N : ℕ)
    (hmem : ∀ x y : OmJoining k, (∀ v ∈ C, x.1 v = y.1 v) →
      omLow N x.2 = omLow N y.2 → ∀ j, b j x = b j y)
    (ε : ℝ) (herr : ∀ j, shannonEntropy ρ (fun y => a j y - b j y) ≤ ε)
    (B : Finset (Lat k)) :
    shannonEntropy ρ
        (joinObs (fun j => (omJoinedShift k j).toMeasurableEquiv) B
          (fun y j => a j y)) ≤
      ((C.card : ℝ) * shannonEntropy μ₀
        (joinObs (fun j => (omShift k j).toMeasurableEquiv) B
          (fun w j => omReadZero j w)) +
        shannonEntropy ρ (fun y => omLow N y.2)) +
      (B.card : ℝ) * ((k : ℝ) * ε) := by
  classical
  let T : Fin k → OmShiftSpace k ≃ᵐ OmShiftSpace k :=
    fun j => (omShift k j).toMeasurableEquiv
  let U : Fin k → OmJoining k ≃ᵐ OmJoining k :=
    fun j => (omJoinedShift k j).toMeasurableEquiv
  have hp : MeasurePreserving (Prod.fst : OmJoining k → OmShiftSpace k) ρ μ₀ :=
    ⟨measurable_fst, hproj⟩
  have ht : ∀ v : Lat k, MeasurePreserving (actZ T v) μ₀ μ₀ := by
    intro v
    have hcomp := hp.comp (om_act_mp ρ U hρ v)
    have he : Prod.fst ∘ actZ U v = actZ T v ∘ Prod.fst :=
      funext (om_act_factor U T Prod.fst (fun _ _ => rfl) v)
    have hm : Measurable (actZ T v) := by
      have heval : actZ T v = fun w : OmShiftSpace k => fun u => w (u + v) := by
        funext w u
        exact om_shift_eval v w u
      rw [heval]
      apply measurable_pi_lambda
      intro u
      exact measurable_pi_apply (u + v)
    refine ⟨hm, ?_⟩
    have hmap := hcomp.map_eq
    rw [he, ← Measure.map_map hm measurable_fst, hproj] at hmap
    exact hmap
  let f := joinObs T B (fun w j => omReadZero j w)
  have hf : Measurable f := by
    apply measurable_pi_lambda
    intro v
    apply measurable_pi_lambda
    intro j
    exact (om_read_zero_meas j).comp (ht v.val).measurable
  let R : Lat k → OmJoining k → OmJoining k → Prop :=
    fun v x y => ∀ i : B, (actZ U i.val x).1 v = (actZ U i.val y).1 v
  have hR : ∀ v, omBudget ρ (R v) (shannonEntropy μ₀ f) := by
    intro v
    let P : OmJoining k → OmShiftSpace k := fun y => actZ T v y.1
    have hP : MeasurePreserving P ρ μ₀ := (ht v).comp hp
    refine ⟨B → Fin k → Bit, inferInstance, inferInstance, inferInstance,
      f ∘ P, hf.comp hP.measurable, ?_, ?_⟩
    · intro x y he i
      have h := congrFun he i
      change f (P x) i = f (P y) i at h
      exact (om_shifted_block B v x i).symm.trans
        (h.trans (om_shifted_block B v y i))
    · exact (om_entropy_pull ρ μ₀ P hP (f ∘ P) f hf
        (Eventually.of_forall fun _ => rfl)).le
  have hsignal := om_budget_finset ρ C R (shannonEntropy μ₀ f) hR
  let low : OmJoining k → OmLow k N := fun y => omLow N y.2
  have hlm : Measurable low := (om_low_meas N).comp measurable_snd
  have hlow := om_budget_obs ρ low hlm (shannonEntropy ρ low) le_rfl
  let Q : OmJoining k → OmJoining k → Prop :=
    fun x y => ∀ i : B, ∀ j, b j (actZ U i.val x) = b j (actZ U i.val y)
  have hQ : omBudget ρ Q
      ((C.card : ℝ) * shannonEntropy μ₀ f + shannonEntropy ρ low) := by
    refine om_budget_pair hsignal hlow ?_
    intro x y hxy hl i
    apply hmem
    · exact fun v hv => hxy v hv i
    · exact om_joined_low i.val x y hl
  let d : Fin k → OmJoining k → Bit := fun j y => a j y - b j y
  have hdm : ∀ j, Measurable (d j) := by
    intro j
    have hsub : Measurable (fun p : Bit × Bit => p.1 - p.2) :=
      measurable_of_countable _
    exact hsub.comp ((ha j).prodMk (hb j).measurable)
  let D : B → OmJoining k → OmJoining k → Prop :=
    fun i x y => ∀ j ∈ (Finset.univ : Finset (Fin k)),
      d j (actZ U i.val x) = d j (actZ U i.val y)
  have hD : ∀ i, omBudget ρ (D i) ((k : ℝ) * ε) := by
    intro i
    have hmp := om_act_mp ρ U hρ i.val
    have hall : ∀ j : Fin k, omBudget ρ
        (fun x y => d j (actZ U i.val x) = d j (actZ U i.val y)) ε := by
      intro j
      apply om_budget_obs ρ (d j ∘ actZ U i.val)
        ((hdm j).comp hmp.measurable)
      exact (om_entropy_pull ρ ρ (actZ U i.val) hmp
        (d j ∘ actZ U i.val) (d j) (hdm j)
        (Eventually.of_forall fun _ => rfl)).le.trans (herr j)
    simpa only [Finset.card_univ, Fintype.card_fin] using
      om_budget_finset ρ Finset.univ
        (fun j x y => d j (actZ U i.val x) = d j (actZ U i.val y)) ε hall
  have hdall : omBudget ρ (fun x y => ∀ i ∈ (Finset.univ : Finset B), D i x y)
      ((B.card : ℝ) * ((k : ℝ) * ε)) := by
    simpa only [Finset.card_univ, Fintype.card_coe] using
      om_budget_finset ρ Finset.univ D ((k : ℝ) * ε) hD
  let F := joinObs U B (fun y j => a j y)
  have hFm : Measurable F := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    exact (ha j).comp (om_act_mp ρ U hρ i.val).measurable
  have hbudget : omBudget ρ (fun x y => F x = F y)
      (((C.card : ℝ) * shannonEntropy μ₀ f + shannonEntropy ρ low) +
        (B.card : ℝ) * ((k : ℝ) * ε)) := by
    refine om_budget_pair hQ hdall ?_
    intro x y hxy hd
    funext i j
    have he := hd i (Finset.mem_univ _) j (Finset.mem_univ _)
    change a j (actZ U i.val x) - b j (actZ U i.val x) =
      a j (actZ U i.val y) - b j (actZ U i.val y) at he
    rw [hxy i j] at he
    have he' := congrArg (fun z : Bit => z + b j (actZ U i.val y)) he
    simp only [sub_add_cancel] at he'
    exact he'
  exact om_budget_bound hbudget F hFm (fun _ _ h => h)

private lemma om_digit_card_growth {k : ℕ} (hk : 1 ≤ k)
    (D : ℕ → Finset (Lat k)) (hD : AdmissibleDigits k D) :
    Tendsto (fun p => ((digitSumSet D p).card : ℝ)) atTop atTop := by
  classical
  have htwo : ∀ j, 2 ≤ (D j).card := by
    intro j
    let i : Fin k := ⟨0, hk⟩
    obtain ⟨u, hu, v, hv, c, hc, he⟩ :=
      hD.2.1 j 0 i.succ (Fin.succ_pos i)
    have hvertex :
        (vertexVec i.succ - vertexVec (0 : Fin (k + 1))) i = 1 := by
      simp [vertexVec, basisVec, i, Pi.single_apply, Fin.ext_iff]
    have hne : u ≠ v := by
      intro huv
      rw [huv, sub_self] at he
      have h := congrFun he i
      rw [Pi.zero_apply, Pi.smul_apply, hvertex, smul_eq_mul, mul_one] at h
      exact hc h.symm
    exact Finset.one_lt_card.mpr ⟨u, hu, v, hv, hne⟩
  have hcard : ∀ p : ℕ, 2 ^ p ≤ (digitSumSet D p).card := by
    intro p
    unfold digitSumSet
    rw [Finset.card_image_iff.mpr (hD.2.2.1 p), Fintype.card_piFinset]
    calc
      2 ^ p = ∏ _j : Fin p, (2 : ℕ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun j _ => htwo j.val)
  apply tendsto_atTop_mono _ (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 2))
  intro p
  exact_mod_cast hcard p

private lemma om_joining_sparse {k : ℕ}
    (μ₀ : Measure (OmShiftSpace k)) [IsProbabilityMeasure μ₀]
    (hs : omFloorSmall μ₀ (fun j => (omShift k j).toMeasurableEquiv) omReadZero)
    (ρ : Measure (OmJoining k)) [IsProbabilityMeasure ρ]
    (hρ : ∀ j, MeasurePreserving (omJoinedShift k j) ρ ρ)
    (hproj : ρ.map Prod.fst = μ₀)
    (a : Fin k → OmJoining k → Bit) (ha : ∀ j, Measurable (a j)) :
    omFloorSmall ρ (fun j => (omJoinedShift k j).toMeasurableEquiv) a := by
  classical
  let U : Fin k → OmJoining k ≃ᵐ OmJoining k :=
    fun j => (omJoinedShift k j).toMeasurableEquiv
  let T : Fin k → OmShiftSpace k ≃ᵐ OmShiftSpace k :=
    fun j => (omShift k j).toMeasurableEquiv
  intro q hq r D hD
  let B := fun p => floorDigitSet q r D p
  let n := fun p => ((digitSumSet D p).card : ℝ)
  let A := fun p => joinObs U (B p) (fun y j => a j y)
  let H := fun p => shannonEntropy ρ (A p)
  let H₀ := fun p => shannonEntropy μ₀
    (joinObs T (B p) (fun w j => omReadZero j w))
  have hm : ∀ p, Measurable (A p) := by
    intro p
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    exact (ha j).comp (om_act_mp ρ U hρ i.val).measurable
  have hn : ∀ p, 0 ≤ n p := fun p => Nat.cast_nonneg _
  have hH : ∀ p, 0 ≤ H p := fun p => om_entropy_nonneg ρ (A p) (hm p)
  change Tendsto (fun p => H p / n p) atTop (𝓝 0)
  by_cases hk : 1 ≤ k
  · have hgrowth : Tendsto n atTop atTop := om_digit_card_growth hk D hD
    have hbase : Tendsto (fun p => H₀ p / n p) atTop (𝓝 0) :=
      hs q hq r D hD
    apply tendsto_order.mpr
    constructor
    · intro t ht
      exact Eventually.of_forall fun p =>
        ht.trans_le (div_nonneg (hH p) (hn p))
    · intro t ht
      let ε : ℝ := t / (2 * (k : ℝ))
      have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
      have hε : 0 < ε := div_pos ht (by positivity)
      have heq : (k : ℝ) * ε = t / 2 := by
        unfold ε
        field_simp
      obtain ⟨δ, hδ, hδ'⟩ := om_small_bit_error ρ ε hε
      choose b hb hclose using fun j =>
        om_clopen_bit ρ (a j) (ha j) δ hδ
      have herr : ∀ j, shannonEntropy ρ (fun y => a j y - b j y) ≤ ε :=
        fun j => hδ' _ _ (ha j) (hb j).measurable (hclose j)
      obtain ⟨C, N, hmem⟩ := om_finite_memory b hb
      let L := shannonEntropy ρ (fun y : OmJoining k => omLow N y.2)
      have hL : Tendsto (fun p => L / n p) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hgrowth
      have hlim : Tendsto
          (fun p => (C.card : ℝ) * (H₀ p / n p) + L / n p) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := (C.card : ℝ))).mul hbase).add hL
      filter_upwards [hlim.eventually (gt_mem_nhds (half_pos ht)),
        hgrowth.eventually (eventually_gt_atTop 0)] with p hsmall hpos
      have hbound : H p ≤ ((C.card : ℝ) * H₀ p + L) +
          ((B p).card : ℝ) * ((k : ℝ) * ε) :=
        om_joining_entropy_bound μ₀ ρ hρ hproj a b ha hb C N hmem ε herr (B p)
      have hcard : ((B p).card : ℝ) ≤ n p := by
        unfold B floorDigitSet n
        exact_mod_cast Finset.card_image_le
      have herror : ((B p).card : ℝ) * ((k : ℝ) * ε) ≤ n p * (t / 2) := by
        rw [heq]
        exact mul_le_mul_of_nonneg_right hcard (half_pos ht).le
      have hmain : ((C.card : ℝ) * H₀ p + L) / n p < t / 2 := by
        rw [add_div, mul_div_assoc]
        exact hsmall
      have hmain' := (div_lt_iff₀ hpos).mp hmain
      apply (div_lt_iff₀ hpos).mpr
      linarith
  · have hk0 : k = 0 := by omega
    subst k
    have hz : ∀ p, H p = 0 := by
      intro p
      apply le_antisymm _ (hH p)
      have h := om_entropy_mono ρ (A p) (fun _ => ()) (hm p)
        measurable_const (by
          intro x y _
          funext i j
          exact Fin.elim0 j)
      simpa [H, shannonEntropy, Real.negMulLog] using h
    simp only [hz, zero_div]
    exact tendsto_const_nhds

private lemma om_model_sparse {k : ℕ}
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [TotallyDisconnectedSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ₀ : Measure (OmShiftSpace k)) [IsProbabilityMeasure μ₀]
    (hs : omFloorSmall μ₀ (fun j => (omShift k j).toMeasurableEquiv) omReadZero)
    (ρ : Measure (OmJoining k)) [IsProbabilityMeasure ρ]
    (hρ : ∀ j, MeasurePreserving (omJoinedShift k j) ρ ρ)
    (hproj : ρ.map Prod.fst = μ₀)
    (S : Fin k → X ≃ₜ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hcomm : ∀ i j x, S i (S j x) = S j (S i x))
    (hmp : ∀ j, MeasurePreserving (S j) μ μ)
    (Φ : X → OmJoining k) (Ψ : OmJoining k → X)
    (hΦ : MeasurePreserving Φ μ ρ) (hΨ : MeasurePreserving Ψ ρ μ)
    (hΨΦ : ∀ᵐ x ∂μ, Ψ (Φ x) = x)
    (hΦΨ : ∀ᵐ y ∂ρ, Φ (Ψ y) = y)
    (he : ∀ j, ∀ᵐ x ∂μ, Φ (S j x) = omJoinedShift k j (Φ x))
    (g : Fin k → X → Bit) (hg : ∀ j, Continuous (g j)) :
    omFloorSmall μ (fun j => (S j).toMeasurableEquiv) g := by
  let U : Fin k → X ≃ᵐ X := fun j => (S j).toMeasurableEquiv
  let T : Fin k → OmJoining k ≃ᵐ OmJoining k :=
    fun j => (omJoinedShift k j).toMeasurableEquiv
  let a : Fin k → OmJoining k → Bit := fun j y => g j (Ψ y)
  have ha : ∀ j, Measurable (a j) :=
    fun j => (hg j).measurable.comp hΨ.measurable
  have hsmall := om_joining_sparse μ₀ hs ρ hρ hproj a ha
  have hact : ∀ v : Lat k, ∀ᵐ x ∂μ,
      Φ (actZ U v x) = actZ T v (Φ x) :=
    om_ae_act_factor μ U T hcomm (om_joined_comm k) hmp Φ he
  have hall : ∀ᵐ x ∂μ, ∀ v : Lat k, Ψ (actZ T v (Φ x)) = actZ U v x := by
    apply ae_all_iff.mpr
    intro v
    filter_upwards [hact v,
      (om_act_mp μ U hmp v).quasiMeasurePreserving.ae hΨΦ] with x hx hy
    rw [← hx]
    exact hy
  intro q hq r D hD
  refine (hsmall q hq r D hD).congr' ?_
  filter_upwards with p
  let B := floorDigitSet q r D p
  let f := joinObs U B (fun x j => g j x)
  let b := joinObs T B (fun y j => a j y)
  have hbm : Measurable b := by
    apply measurable_pi_lambda
    intro v
    apply measurable_pi_lambda
    intro j
    exact (ha j).comp (om_act_mp ρ T hρ v.val).measurable
  have hfb : ∀ᵐ x ∂μ, f x = b (Φ x) := by
    filter_upwards [hall] with x hx
    funext v j
    change g j (actZ U v.val x) = g j (Ψ (actZ T v.val (Φ x)))
    rw [hx]
  exact congrArg (fun z : ℝ => z / ((digitSumSet D p).card : ℝ))
    (om_entropy_pull μ ρ Φ hΦ f b hbm hfb).symm

private lemma om_strict_sign_model {k : ℕ}
    (hfhw : FrejHuczekWeissModel k) (hbirk : BirkhoffL1Bound)
    (μ₀ : Measure (OmShiftSpace k)) [IsProbabilityMeasure μ₀]
    (hmp₀ : ∀ j, MeasurePreserving (omShift k j) μ₀ μ₀)
    (herg₀ : ∀ E : Set (OmShiftSpace k), MeasurableSet E →
      (∀ v : Lat k, actZ (fun j => (omShift k j).toMeasurableEquiv) v ⁻¹' E = E) →
      μ₀ E = 0 ∨ μ₀ E = 1)
    (hf₀ : ¬ ConvergesAE μ₀ (multiAvg (fun j => (omShift k j).toMeasurableEquiv)
      (fun j w => bitSign (omReadZero j w))))
    (hs₀ : omFloorSmall μ₀ (fun j => (omShift k j).toMeasurableEquiv) omReadZero) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : SecondCountableTopology X) (_ : TotallyDisconnectedSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X)
      (S : Fin k → X ≃ₜ X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (g : Fin k → X → Bit),
      (∀ i j x, S i (S j x) = S j (S i x)) ∧
      (∀ j, MeasurePreserving (S j) μ μ) ∧
      (∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U) ∧
      (∀ ν : Measure X, IsProbabilityMeasure ν →
        (∀ j, MeasurePreserving (S j) ν ν) → ν = μ) ∧
      (∀ j, Continuous (g j)) ∧
      ¬ ConvergesAE μ (multiAvg (fun j => (S j).toMeasurableEquiv)
        (fun j x => bitSign (g j x))) ∧
      omFloorSmall μ (fun j => (S j).toMeasurableEquiv) g := by
  obtain ⟨ρ, hprobρ, hmpρ, hergρ, hproj⟩ :=
    exists_ergodic_odom_joining (omShift k) (om_shift_comm k) μ₀ hmp₀ herg₀
  have hp : MeasurePreserving (Prod.fst : OmJoining k → OmShiftSpace k) ρ μ₀ :=
    ⟨measurable_fst, hproj⟩
  have hfρ := om_factor_failure ρ μ₀
    (fun j => (omJoinedShift k j).toMeasurableEquiv)
    (fun j => (omShift k j).toMeasurableEquiv)
    hmpρ Prod.fst hp (fun _ => Eventually.of_forall fun _ => rfl)
    omReadZero om_read_zero_meas hf₀
  obtain ⟨X₀, t₀, c₀, s₀, b₀, d₀, m₀, B₀, S₀, ν₀, p₀, Φ₀, Ψ₀,
      hc₀, hS₀, hu₀, hΦ₀, hΨ₀, hi₀, hi₀', he₀⟩ :=
    hfhw (OmJoining k) (omJoinedShift k) (om_joined_comm k)
      (om_joined_free k) ρ hmpρ hergρ
  obtain ⟨X, tX, cX, sX, bX, dX, mX, BX, S, μ, pμ, Φ, Ψ,
      hc, hS, hsupp, hu, hΦ, hΨ, hi, hi', he⟩ :=
    restrict_to_support_strictly_ergodic S₀ ν₀
      (fun j => omJoinedShift k j) ρ Φ₀ Ψ₀
      hc₀ hS₀ hu₀ hΦ₀ hΨ₀ hi₀ hi₀' he₀
  let a : Fin k → OmJoining k → Bit := fun j y => omReadZero j y.1
  have ha : ∀ j, Measurable (a j) :=
    fun j => (om_read_zero_meas j).comp measurable_fst
  have hfa := om_factor_failure μ ρ
    (fun j => (S j).toMeasurableEquiv)
    (fun j => (omJoinedShift k j).toMeasurableEquiv)
    hS Φ hΦ he a ha hfρ
  obtain ⟨g, hg, hfg⟩ := clopen_approx_preserves_failure hbirk μ
    (fun j => (S j).toMeasurableEquiv) hS
    (fun j x => a j (Φ x)) (fun j => (ha j).comp hΦ.measurable) hfa
  have hsg := om_model_sparse μ₀ hs₀ ρ hmpρ hproj S μ hc hS
    Φ Ψ hΦ hΨ hi hi' he g hg
  exact ⟨X, tX, cX, sX, bX, dX, mX, BX, S, μ, pμ, g,
    hc, hS, hsupp, hu, hg, hfg, hsg⟩

private abbrev OmCircle := AddCircle (1 : ℝ)

private def omRotation {k : ℕ} {X : Type} [TopologicalSpace X]
    (S : Fin k → X ≃ₜ X) (α : Fin k → ℝ) (j : Fin k) :
    (X × OmCircle) ≃ₜ (X × OmCircle) :=
  (S j).prodCongr (Homeomorph.addRight (α j : OmCircle))

private abbrev OmPhase (k M : ℕ) := Fin k → Fin M

private def omTowerMeasure {X : Type} [MeasurableSpace X]
    (k M : ℕ) (μ : Measure X) : Measure (X × OmPhase k M) :=
  μ.prod (((Fintype.card (OmPhase k M) : ENNReal))⁻¹ •
    (Measure.count : Measure (OmPhase k M)))

private def omTowerCode {k M : ℕ} {X : Type} [MeasurableSpace X]
    (S : Fin k → X ≃ᵐ X) (b : X → (Fin k → ℕ) → Bit)
    (p : X × OmPhase k M) : BinField k :=
  fun v =>
    let u : Lat k := fun i => v i + ((p.2 i).val : ℤ)
    b (actZ S (fun i => u i / (M : ℤ)) p.1)
      (fun i => (u i % (M : ℤ)).toNat)

private def omExtraObs {k : ℕ} {X : Type} [MeasurableSpace X]
    (S : Fin k → X ≃ᵐ X) (f : Fin k → X → Bit)
    (e : X → Bit) (r₁ r₂ : Counter k) (p : X × Counter k) : Bit :=
  carryObs S f p + if p.2 = r₁ ∨ p.2 = r₂ then e p.1 else 0

private def omTile {k : ℕ} {X : Type}
    (m : ℕ) (b : X × Counter k → Bit) (x : X) (r : Fin k → ℕ) : Bit :=
  if ∀ i, m ∣ r i then
    b (x, fun i => Fin.ofNat (k + 1) (r i / m))
  else 0

private def omPackedCode {k : ℕ} {X : Type} [MeasurableSpace X]
    (m : ℕ) (S : Fin k → X ≃ᵐ X) (b : X × Counter k → Bit) :
    X × OmPhase k (m * (k + 1)) → BinField k :=
  omTowerCode S (omTile m b)

private lemma om_extra_cancel {k : ℕ} (hk : 2 ≤ k)
    (sys : CommSystem k) (f : Fin k → sys.X → Bit) (e : sys.X → Bit)
    (r₁ r₂ : Counter k) (hr : r₁ ≠ r₂)
    (hr₁ : r₁ ≠ resVec k 2) (hr₂ : r₂ ≠ resVec k 2)
    (hs₁ : (∑ j : Fin k, (r₁ j).1) = 2)
    (hs₂ : (∑ j : Fin k, (r₂ j).1) = 2)
    (x : sys.X) (l : ℕ) :
    simplexParity k l
        (orbitArray (carryEquiv sys.S) (omExtraObs sys.S f e r₁ r₂) (x, 0)) =
      simplexParity k l
        (orbitArray (carryEquiv sys.S) (carryObs sys.S f) (x, 0)) := by
  exact paired_extra_bits_cancel hk sys f e r₁ r₂ hr hr₁ hr₂ hs₁ hs₂ x l

private def omQuot {k : ℕ} (M : ℕ) (v : Lat k) : Lat k :=
  fun i => v i / (M : ℤ)

private def omRem {k M : ℕ} (hM : 1 ≤ M) (v : Lat k) : OmPhase k M :=
  fun i => ⟨(v i % (M : ℤ)).toNat, by
    have hp : (0 : ℤ) < M := by omega
    have h := Int.emod_lt_of_pos (v i) hp
    omega⟩

private lemma om_division {k M : ℕ} (hM : 1 ≤ M) (v : Lat k) (i : Fin k) :
    v i = ((omRem hM v i).val : ℤ) + (M : ℤ) * omQuot M v i := by
  have hn := Int.emod_nonneg (v i) (show (M : ℤ) ≠ 0 by omega)
  change v i = (((v i % (M : ℤ)).toNat : ℤ)) + (M : ℤ) * (v i / (M : ℤ))
  rw [Int.toNat_of_nonneg hn]
  exact (Int.emod_add_mul_ediv (v i) (M : ℤ)).symm

private lemma om_division_unique {k M : ℕ} (hM : 1 ≤ M)
    (v a : Lat k) (d : OmPhase k M)
    (he : ∀ i, v i = ((d i).val : ℤ) + (M : ℤ) * a i) :
    omQuot M v = a ∧ omRem hM v = d := by
  have hq : omQuot M v = a := by
    funext i
    have h₁ := om_division hM v i
    have h₂ := he i
    have h₃ : ((omRem hM v i).val : ℤ) < M := by
      exact_mod_cast (omRem hM v i).isLt
    have h₄ : ((d i).val : ℤ) < M := by exact_mod_cast (d i).isLt
    have h₅ : (0 : ℤ) ≤ (omRem hM v i).val := by positivity
    have h₆ : (0 : ℤ) ≤ (d i).val := by positivity
    have h₇ : (0 : ℤ) ≤ M := by positivity
    rcases lt_trichotomy (omQuot M v i) (a i) with h | h | h
    · have hh := mul_le_mul_of_nonneg_left
        (show omQuot M v i + 1 ≤ a i by omega) h₇
      linarith
    · exact h
    · have hh := mul_le_mul_of_nonneg_left
        (show a i + 1 ≤ omQuot M v i by omega) h₇
      linarith
  refine ⟨hq, ?_⟩
  funext i
  apply Fin.ext
  have h₁ := om_division hM v i
  rw [hq] at h₁
  have h₂ := he i
  omega

private def omMove {k M : ℕ} {X : Type} [MeasurableSpace X]
    (hM : 1 ≤ M) (S : Fin k → X ≃ᵐ X) (v : Lat k)
    (p : X × OmPhase k M) : X × OmPhase k M :=
  let u : Lat k := fun i => v i + ((p.2 i).val : ℤ)
  (actZ S (omQuot M u) p.1, omRem hM u)

private lemma om_move_on {k M : ℕ} {X : Type} [MeasurableSpace X]
    (hM : 1 ≤ M) (S : Fin k → X ≃ᵐ X)
    (v a : Lat k) (c d : OmPhase k M) (x : X)
    (he : ∀ i, v i + ((c i).val : ℤ) =
      ((d i).val : ℤ) + (M : ℤ) * a i) :
    omMove hM S v (x, c) = (actZ S a x, d) := by
  obtain ⟨hq, hr⟩ := om_division_unique hM
    (fun i => v i + ((c i).val : ℤ)) a d he
  change (actZ S (omQuot M (fun i => v i + ((c i).val : ℤ))) x,
    omRem hM (fun i => v i + ((c i).val : ℤ))) = _
  rw [hq, hr]

private lemma om_move_zero {k M : ℕ} {X : Type} [MeasurableSpace X]
    (hM : 1 ≤ M) (S : Fin k → X ≃ᵐ X)
    (p : X × OmPhase k M) : omMove hM S 0 p = p := by
  rcases p with ⟨x, c⟩
  rw [om_move_on hM S 0 0 c c x (by intro i; simp), om_act_zero]

private lemma om_move_add {k M : ℕ} {X : Type} [MeasurableSpace X]
    (hM : 1 ≤ M) (S : Fin k → X ≃ᵐ X)
    (hc : ∀ i j x, S i (S j x) = S j (S i x))
    (v w : Lat k) (p : X × OmPhase k M) :
    omMove hM S (v + w) p = omMove hM S v (omMove hM S w p) := by
  rcases p with ⟨x, c⟩
  let u : Lat k := fun i => w i + ((c i).val : ℤ)
  let a := omQuot M u
  let d := omRem hM u
  let z : Lat k := fun i => v i + ((d i).val : ℤ)
  let b := omQuot M z
  let e := omRem hM z
  have ha : ∀ i, w i + ((c i).val : ℤ) =
      ((d i).val : ℤ) + (M : ℤ) * a i := om_division hM u
  have hb : ∀ i, v i + ((d i).val : ℤ) =
      ((e i).val : ℤ) + (M : ℤ) * b i := om_division hM z
  rw [om_move_on hM S w a c d x ha,
    om_move_on hM S v b d e (actZ S a x) hb, ← om_act_add S hc]
  apply om_move_on
  intro i
  simp only [Pi.add_apply, mul_add]
  linarith [ha i, hb i]

private lemma om_act_continuous {k : ℕ} {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (S : Fin k → X ≃ₜ X) (v : Lat k) :
    Continuous (actZ (fun j => (S j).toMeasurableEquiv) v) := by
  have hnat : ∀ (a : Equiv.Perm X), Continuous a →
      ∀ n : ℕ, Continuous (fun x => (a ^ n) x) := by
    intro a ha n
    induction n with
    | zero =>
      rw [pow_zero]
      exact continuous_id
    | succ n ih =>
      rw [pow_succ']
      exact ha.comp ih
  have hz : ∀ j : Fin k, ∀ n : ℤ,
      Continuous (fun x => (((S j).toMeasurableEquiv : Equiv.Perm X) ^ n) x) := by
    intro j n
    let a : Equiv.Perm X := (S j).toMeasurableEquiv
    cases n with
    | ofNat n =>
      simpa only [Int.ofNat_eq_coe, zpow_natCast] using
        hnat a (S j).continuous n
    | negSucc n =>
      rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast, ← inv_pow]
      exact hnat a⁻¹ (S j).symm.continuous (n + 1)
  have h : ∀ l : List (Fin k),
      Continuous (omFold (fun j => (S j).toMeasurableEquiv) v l) := by
    intro l
    induction l with
    | nil => exact continuous_id
    | cons i l ih => exact ih.comp (hz i (v i))
  exact h (List.finRange k)

private lemma om_move_continuous {k M : ℕ} {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (hM : 1 ≤ M) (S : Fin k → X ≃ₜ X) (v : Lat k) :
    Continuous (omMove hM (fun j => (S j).toMeasurableEquiv) v) := by
  rw [continuous_iff_continuousAt]
  intro p
  let u : Lat k := fun i => v i + ((p.2 i).val : ℤ)
  let f : X × OmPhase k M → X × OmPhase k M :=
    fun q => (actZ (fun j => (S j).toMeasurableEquiv) (omQuot M u) q.1,
      omRem hM u)
  have hf : Continuous f :=
    ((om_act_continuous S (omQuot M u)).comp continuous_fst).prodMk continuous_const
  apply hf.continuousAt.congr
  have hmem : {q : X × OmPhase k M | q.2 = p.2} ∈ 𝓝 p :=
    (isOpen_discrete ({p.2} : Set (OmPhase k M))).preimage
      continuous_snd |>.mem_nhds (by simp)
  filter_upwards [hmem] with q hq
  change q.2 = p.2 at hq
  simp only [f, u, omMove, hq]

private def omMoveHomeo {k M : ℕ} {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (hM : 1 ≤ M) (S : Fin k → X ≃ₜ X)
    (hc : ∀ i j x, S i (S j x) = S j (S i x))
    (v : Lat k) : (X × OmPhase k M) ≃ₜ (X × OmPhase k M) where
  toFun := omMove hM (fun j => (S j).toMeasurableEquiv) v
  invFun := omMove hM (fun j => (S j).toMeasurableEquiv) (-v)
  left_inv p := by
    rw [← om_move_add hM _ hc, neg_add_cancel, om_move_zero]
  right_inv p := by
    rw [← om_move_add hM _ hc, add_neg_cancel, om_move_zero]
  continuous_toFun := om_move_continuous hM S v
  continuous_invFun := om_move_continuous hM S (-v)

private lemma om_move_preimage {k M : ℕ} {X : Type} [MeasurableSpace X]
    (hM : 1 ≤ M) (S : Fin k → X ≃ᵐ X)
    (hc : ∀ i j x, S i (S j x) = S j (S i x))
    (v a : Lat k) (c d : OmPhase k M)
    (he : ∀ i, v i + ((c i).val : ℤ) =
      ((d i).val : ℤ) + (M : ℤ) * a i) (A : Set X) :
    omMove hM S v ⁻¹' (A ×ˢ {d}) = (actZ S a ⁻¹' A) ×ˢ {c} := by
  ext p
  rcases p with ⟨x, b⟩
  constructor
  · intro hx
    have hd : (omMove hM S v (x, b)).2 = d := hx.2
    have hinv : omMove hM S (-v) (omMove hM S v (x, b)) = (x, b) := by
      rw [← om_move_add hM S hc, neg_add_cancel, om_move_zero]
    have he' : ∀ i, (-v) i + ((d i).val : ℤ) =
        ((c i).val : ℤ) + (M : ℤ) * (-a) i := by
      intro i
      simp only [Pi.neg_apply, mul_neg]
      linarith [he i]
    have hb : b = c := by
      let y := omMove hM S v (x, b)
      have hy : y = (y.1, d) := Prod.ext rfl hd
      change omMove hM S (-v) y = (x, b) at hinv
      rw [hy, om_move_on hM S (-v) (-a) d c _ he'] at hinv
      exact (congrArg Prod.snd hinv).symm
    subst b
    rw [Set.mem_preimage, om_move_on hM S v a c d x he] at hx
    exact ⟨hx.1, rfl⟩
  · rintro ⟨hx, hb⟩
    change b = c at hb
    subst b
    rw [Set.mem_preimage, om_move_on hM S v a c d x he]
    exact ⟨hx, rfl⟩

private lemma om_slice_sum {X C : Type} [MeasurableSpace X]
    [MeasurableSpace C] [MeasurableSingletonClass C] [Fintype C]
    (ν : Measure (X × C)) (E : Set (X × C)) (hE : MeasurableSet E) :
    ν E = ∑ c : C, ν (((fun x : X => (x, c)) ⁻¹' E) ×ˢ {c}) := by
  classical
  let A : C → Set (X × C) :=
    fun c => ((fun x : X => (x, c)) ⁻¹' E) ×ˢ {c}
  have hm : ∀ c, MeasurableSet (A c) := by
    intro c
    exact (hE.preimage (measurable_id.prodMk measurable_const)).prod
      (measurableSet_singleton c)
  have hd : Pairwise (fun c d => Disjoint (A c) (A d)) := by
    intro c d hcd
    apply Set.disjoint_left.mpr
    intro p hp hq
    have hc : p.2 = c := hp.2
    have hd' : p.2 = d := hq.2
    exact hcd (hc.symm.trans hd')
  have he : E = ⋃ c, A c := by
    ext p
    rcases p with ⟨x, c⟩
    simp [A]
  calc
    ν E = ν (⋃ c, A c) := congrArg ν he
    _ = ∑' c, ν (A c) := measure_iUnion hd hm
    _ = _ := tsum_fintype _

private lemma om_measure_ext_slices {X C : Type} [MeasurableSpace X]
    [MeasurableSpace C] [MeasurableSingletonClass C] [Fintype C]
    (ν ρ : Measure (X × C))
    (h : ∀ (A : Set X), MeasurableSet A → ∀ c : C,
      ν (A ×ˢ {c}) = ρ (A ×ˢ {c})) : ν = ρ := by
  ext E hE
  rw [om_slice_sum ν E hE, om_slice_sum ρ E hE]
  apply Finset.sum_congr rfl
  intro c _
  exact h _ (hE.preimage (measurable_id.prodMk measurable_const)) c

private def omPhaseMeasure (k M : ℕ) : Measure (OmPhase k M) :=
  (Fintype.card (OmPhase k M) : ENNReal)⁻¹ • Measure.count

private lemma om_phase_prob {k M : ℕ} (hM : 1 ≤ M) :
    IsProbabilityMeasure (omPhaseMeasure k M) := by
  haveI : NeZero M := ⟨by omega⟩
  have h0 : (Fintype.card (OmPhase k M) : ENNReal) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  refine ⟨?_⟩
  rw [omPhaseMeasure, Measure.smul_apply, smul_eq_mul]
  have hu : (Measure.count : Measure (OmPhase k M)) Set.univ =
      (Fintype.card (OmPhase k M) : ENNReal) := by
    simp
  rw [hu, ENNReal.inv_mul_cancel h0 (by simp)]

private lemma om_tower_rect {k M : ℕ} {X : Type} [MeasurableSpace X]
    (hM : 1 ≤ M) (μ : Measure X) (A : Set X) (c : OmPhase k M) :
    omTowerMeasure k M μ (A ×ˢ {c}) =
      (Fintype.card (OmPhase k M) : ENNReal)⁻¹ * μ A := by
  haveI : IsProbabilityMeasure (omPhaseMeasure k M) := om_phase_prob hM
  change (μ.prod (omPhaseMeasure k M)) (A ×ˢ {c}) = _
  rw [Measure.prod_prod, omPhaseMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.count_singleton, mul_one, mul_comm]

private lemma om_tower_projection {k M : ℕ} {X : Type} [MeasurableSpace X]
    (hM : 1 ≤ M) (μ : Measure X) :
    MeasurePreserving (Prod.fst : X × OmPhase k M → X)
      (omTowerMeasure k M μ) μ := by
  haveI : IsProbabilityMeasure (omPhaseMeasure k M) := om_phase_prob hM
  refine ⟨measurable_fst, ?_⟩
  ext A hA
  rw [Measure.map_apply measurable_fst hA]
  have he : (Prod.fst : X × OmPhase k M → X) ⁻¹' A =
      A ×ˢ (Set.univ : Set (OmPhase k M)) := by
    ext p
    simp
  rw [he]
  change (μ.prod (omPhaseMeasure k M)) (A ×ˢ Set.univ) = _
  rw [Measure.prod_prod, measure_univ, mul_one]

private lemma om_tower_invariant {k M : ℕ} {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (hM : 1 ≤ M) (S : Fin k → X ≃ₜ X)
    (μ : Measure X)
    (hc : ∀ i j x, S i (S j x) = S j (S i x))
    (hp : ∀ j, MeasurePreserving (S j) μ μ)
    (v : Lat k) :
    MeasurePreserving (omMove hM (fun j => (S j).toMeasurableEquiv) v)
      (omTowerMeasure k M μ) (omTowerMeasure k M μ) := by
  let T : Fin k → X ≃ᵐ X := fun j => (S j).toMeasurableEquiv
  have hm : Measurable (omMove hM T v) := (om_move_continuous hM S v).measurable
  refine ⟨hm, om_measure_ext_slices _ _ ?_⟩
  intro A hA d
  let u : Lat k := fun i => -v i + ((d i).val : ℤ)
  let c := omRem hM u
  let a := -(omQuot M u)
  have he : ∀ i, v i + ((c i).val : ℤ) =
      ((d i).val : ℤ) + (M : ℤ) * a i := by
    intro i
    have h := om_division hM u i
    change -v i + ((d i).val : ℤ) =
      ((c i).val : ℤ) + (M : ℤ) * omQuot M u i at h
    simp only [a, Pi.neg_apply, mul_neg]
    linarith
  have hmp := om_act_mp μ T hp a
  rw [Measure.map_apply hm (hA.prod (measurableSet_singleton d)),
    om_move_preimage hM T hc v a c d he, om_tower_rect hM, om_tower_rect hM,
    ← Measure.map_apply hmp.measurable hA, hmp.map_eq]

private lemma om_tower_unique {k M : ℕ} {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (hM : 1 ≤ M) (S : Fin k → X ≃ₜ X) (μ : Measure X)
    (hc : ∀ i j x, S i (S j x) = S j (S i x))
    (hu : ∀ ν : Measure X, IsProbabilityMeasure ν →
      (∀ j, MeasurePreserving (S j) ν ν) → ν = μ)
    (ν : Measure (X × OmPhase k M)) (hν : IsProbabilityMeasure ν)
    (hinv : ∀ j, MeasurePreserving
      (omMove hM (fun i => (S i).toMeasurableEquiv) (Pi.single j (1 : ℤ))) ν ν) :
    ν = omTowerMeasure k M μ := by
  haveI : NeZero M := ⟨by omega⟩
  let T : Fin k → X ≃ᵐ X := fun j => (S j).toMeasurableEquiv
  let R : Lat k → X × OmPhase k M → X × OmPhase k M := omMove hM T
  have hall : ∀ v, MeasurePreserving (R v) ν ν := by
    intro v
    apply om_lattice_induction (fun w => MeasurePreserving (R w) ν ν) _ hinv _ _ v
    · have he : R 0 = id := funext (om_move_zero hM T)
      rw [he]
      exact MeasurePreserving.id ν
    · intro a b ha hb
      have he : R (a + b) = R a ∘ R b :=
        funext (om_move_add hM T hc a b)
      rw [he]
      exact ha.comp hb
    · intro a ha
      apply om_inverse_mp ν (R a) (R (-a)) ha
        (om_move_continuous hM S (-a)).measurable
      intro p
      exact (om_move_add hM T hc (-a) a p).symm.trans
        (by rw [neg_add_cancel, om_move_zero])
  have hproj : ν.map (Prod.fst : X × OmPhase k M → X) = μ := by
    apply hu
    · refine ⟨?_⟩
      rw [Measure.map_apply measurable_fst MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
    · intro j
      let a : Lat k := Pi.single j (1 : ℤ)
      let v : Lat k := fun i => (M : ℤ) * a i
      have he : (S j) ∘ (Prod.fst : X × OmPhase k M → X) =
          Prod.fst ∘ R v := by
        funext p
        rcases p with ⟨x, c⟩
        change S j x = (omMove hM T v (x, c)).1
        rw [om_move_on hM T v a c c x (by intro i; simp [v, add_comm])]
        change S j x = actZ T (Pi.single j (1 : ℤ)) x
        rw [om_act_basis]
        rfl
      refine ⟨(S j).continuous.measurable, ?_⟩
      rw [Measure.map_map (S j).continuous.measurable measurable_fst, he,
        ← Measure.map_map measurable_fst (hall v).measurable, (hall v).map_eq]
  apply om_measure_ext_slices
  intro A hA c
  have hconst : ∀ d : OmPhase k M, ν (A ×ˢ {d}) = ν (A ×ˢ {c}) := by
    intro d
    let v : Lat k := fun i => ((d i).val : ℤ) - ((c i).val : ℤ)
    have he : ∀ i, v i + ((c i).val : ℤ) =
        ((d i).val : ℤ) + (M : ℤ) * (0 : Lat k) i := by
      intro i
      simp [v]
    have hpre := om_move_preimage hM T hc v 0 c d he A
    have hz : actZ T 0 = id := funext (om_act_zero T)
    rw [hz, Set.preimage_id] at hpre
    calc
      ν (A ×ˢ {d}) = (ν.map (R v)) (A ×ˢ {d}) := by rw [(hall v).map_eq]
      _ = ν (A ×ˢ {c}) := by
        rw [Measure.map_apply (hall v).measurable
          (hA.prod (measurableSet_singleton d))]
        exact congrArg ν hpre
  have hsum : μ A = (Fintype.card (OmPhase k M) : ENNReal) * ν (A ×ˢ {c}) := by
    have he : (Prod.fst : X × OmPhase k M → X) ⁻¹' A =
        A ×ˢ (Set.univ : Set (OmPhase k M)) := by
      ext p
      simp
    calc
      μ A = ν ((Prod.fst : X × OmPhase k M → X) ⁻¹' A) := by
        rw [← Measure.map_apply measurable_fst hA, hproj]
      _ = ∑ d : OmPhase k M, ν (A ×ˢ {d}) := by
        rw [om_slice_sum ν _ (hA.preimage measurable_fst)]
        apply Finset.sum_congr rfl
        intro d _
        rfl
      _ = ∑ _d : OmPhase k M, ν (A ×ˢ {c}) :=
        Finset.sum_congr rfl fun d _ => hconst d
      _ = _ := by simp [nsmul_eq_mul]
  have h0 : (Fintype.card (OmPhase k M) : ENNReal) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [om_tower_rect hM, hsum, ← mul_assoc,
    ENNReal.inv_mul_cancel h0 (by simp), one_mul]

private lemma om_tower_support {k M : ℕ} {X : Type}
    [TopologicalSpace X] [MeasurableSpace X]
    (hM : 1 ≤ M) (μ : Measure X)
    (hs : ∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U)
    (U : Set (X × OmPhase k M)) (hU : IsOpen U) (hne : U.Nonempty) :
    0 < omTowerMeasure k M μ U := by
  obtain ⟨⟨x, c⟩, hx⟩ := hne
  let A : Set X := (fun y : X => (y, c)) ⁻¹' U
  have hA : IsOpen A := hU.preimage (continuous_id.prodMk continuous_const)
  have hsub : A ×ˢ ({c} : Set (OmPhase k M)) ⊆ U := by
    rintro ⟨y, d⟩ ⟨hy, hd⟩
    change d = c at hd
    subst d
    exact hy
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [om_tower_rect hM]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (by simp))
    (hs A hA ⟨x, hx⟩).ne'

private lemma om_tower_system {k M : ℕ} (hM : 1 ≤ M)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (S : Fin k → X ≃ₜ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hc : ∀ i j x, S i (S j x) = S j (S i x))
    (hp : ∀ j, MeasurePreserving (S j) μ μ)
    (hs : ∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U)
    (hu : ∀ ν : Measure X, IsProbabilityMeasure ν →
      (∀ j, MeasurePreserving (S j) ν ν) → ν = μ) :
    let ρ := omTowerMeasure k M μ
    ∃ R : Fin k → (X × OmPhase k M) ≃ₜ (X × OmPhase k M),
      IsProbabilityMeasure ρ ∧
      (∀ i j p, R i (R j p) = R j (R i p)) ∧
      (∀ j, MeasurePreserving (R j) ρ ρ) ∧
      (∀ U : Set (X × OmPhase k M), IsOpen U → U.Nonempty → 0 < ρ U) ∧
      (∀ ν : Measure (X × OmPhase k M), IsProbabilityMeasure ν →
        (∀ j, MeasurePreserving (R j) ν ν) → ν = ρ) ∧
      ∀ b : X → (Fin k → ℕ) → Bit,
        (∀ r, Measurable (fun x => b x r)) →
        (∀ r, ∀ᵐ x ∂μ, ContinuousAt (fun y => b y r) x) →
        let π := omTowerCode (M := M) (fun j => (S j).toMeasurableEquiv) b
        Measurable π ∧
        (∀ j p, π (R j p) = shift (Pi.single j (1 : ℤ)) (π p)) ∧
        ρ {p | ¬ ContinuousAt (fun z => π z 0) p} = 0 := by
  classical
  let T : Fin k → X ≃ᵐ X := fun j => (S j).toMeasurableEquiv
  let R : Fin k → (X × OmPhase k M) ≃ₜ (X × OmPhase k M) :=
    fun j => omMoveHomeo hM S hc (Pi.single j (1 : ℤ))
  let ρ := omTowerMeasure k M μ
  haveI : IsProbabilityMeasure (omPhaseMeasure k M) := om_phase_prob hM
  have hprob : IsProbabilityMeasure ρ := by
    change IsProbabilityMeasure (μ.prod (omPhaseMeasure k M))
    infer_instance
  refine ⟨R, hprob, ?_, ?_, om_tower_support hM μ hs, ?_, ?_⟩
  · intro i j p
    change omMove hM T (Pi.single i (1 : ℤ))
        (omMove hM T (Pi.single j (1 : ℤ)) p) =
      omMove hM T (Pi.single j (1 : ℤ))
        (omMove hM T (Pi.single i (1 : ℤ)) p)
    rw [← om_move_add hM T hc, ← om_move_add hM T hc, add_comm]
  · intro j
    exact om_tower_invariant hM S μ hc hp (Pi.single j (1 : ℤ))
  · intro ν hν hinv
    exact om_tower_unique hM S μ hc hu ν hν hinv
  · intro b hbm hbc
    let out : X × OmPhase k M → Bit :=
      fun p => b p.1 (fun i => (p.2 i).val)
    let π := omTowerCode (M := M) T b
    have hread : ∀ p v, π p v = out (omMove hM T v p) := by
      intro p v
      rfl
    have hom : Measurable out := by
      intro A hA
      have he : out ⁻¹' A = ⋃ c : OmPhase k M,
          ((fun x => b x (fun i => (c i).val)) ⁻¹' A) ×ˢ {c} := by
        ext p
        rcases p with ⟨x, c⟩
        simp [out]
      rw [he]
      exact MeasurableSet.iUnion fun c =>
        (hbm (fun i => (c i).val) hA).prod (measurableSet_singleton c)
    have hπm : Measurable π := by
      apply measurable_pi_lambda
      intro v
      exact hom.comp (om_move_continuous hM S v).measurable
    refine ⟨hπm, ?_, ?_⟩
    · intro j p
      funext v
      change π (omMove hM T (Pi.single j (1 : ℤ)) p) v =
        π p (v + Pi.single j (1 : ℤ))
      rw [hread, hread, om_move_add hM T hc]
    · have hall : ∀ᵐ x ∂μ, ∀ c : OmPhase k M,
          ContinuousAt (fun y => b y (fun i => (c i).val)) x :=
        ae_all_iff.mpr fun c => hbc (fun i => (c i).val)
      have hfst : MeasurePreserving (Prod.fst : X × OmPhase k M → X) ρ μ :=
        om_tower_projection hM μ
      have hz : (fun p => π p 0) = out := by
        funext p
        rw [hread, om_move_zero]
      change ρ {p | ¬ ContinuousAt (fun z => π z 0) p} = 0
      rw [hz]
      apply ae_iff.mp
      filter_upwards [hfst.quasiMeasurePreserving.ae hall] with p hx
      have hcont : ContinuousAt
          (fun q : X × OmPhase k M => b q.1 (fun i => (p.2 i).val)) p :=
        (hx p.2).comp continuous_fst.continuousAt
      apply hcont.congr
      have hmem : {q : X × OmPhase k M | q.2 = p.2} ∈ 𝓝 p :=
        (isOpen_discrete ({p.2} : Set (OmPhase k M))).preimage
          continuous_snd |>.mem_nhds (by simp)
      filter_upwards [hmem] with q hq
      change q.2 = p.2 at hq
      simp only [out, hq]

private lemma om_sublattice_meas {k m : ℕ} :
    MeasurableSet {w : BinField k | ∃ r : Fin k → Fin m,
      ∀ g : Lat k, w g ≠ 0 → ∀ j : Fin k, g j % (m : ℤ) = (r j : ℤ)} := by
  classical
  let E : (Fin k → Fin m) → Lat k → Set (BinField k) :=
    fun r g => {w | w g = 0 ∨ ∀ j : Fin k, g j % (m : ℤ) = (r j : ℤ)}
  have hm : ∀ r g, MeasurableSet (E r g) := by
    intro r g
    by_cases h : ∀ j : Fin k, g j % (m : ℤ) = (r j : ℤ)
    · have he : E r g = Set.univ := by ext w; simp [E, h]
      rw [he]
      exact MeasurableSet.univ
    · have he : E r g = (fun w : BinField k => w g) ⁻¹' {0} := by
        ext w
        simp [E, h]
      rw [he]
      exact (measurable_pi_apply g) (measurableSet_singleton _)
  have he : {w : BinField k | ∃ r : Fin k → Fin m,
      ∀ g : Lat k, w g ≠ 0 → ∀ j : Fin k, g j % (m : ℤ) = (r j : ℤ)} =
      ⋃ r : Fin k → Fin m, ⋂ g : Lat k, E r g := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter, E]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r, fun g => ?_⟩
      by_cases hz : w g = 0
      · exact Or.inl hz
      · exact Or.inr (hr g hz)
    · rintro ⟨r, hr⟩
      exact ⟨r, fun g hg => (hr g).resolve_left hg⟩
  rw [he]
  exact MeasurableSet.iUnion fun r => MeasurableSet.iInter (hm r)

private lemma om_packed_residue {k m : ℕ} (hm : 1 ≤ m)
    {X : Type} [MeasurableSpace X] (S : Fin k → X ≃ᵐ X)
    (b : X × Counter k → Bit)
    (p : X × OmPhase k (m * (k + 1))) :
    ∃ r : Fin k → Fin m, ∀ g : Lat k, omPackedCode m S b p g ≠ 0 →
      ∀ j : Fin k, g j % (m : ℤ) = (r j : ℤ) := by
  let M := m * (k + 1)
  have hM : 1 ≤ M := Nat.mul_pos hm (Nat.succ_pos k)
  let c : Lat k := fun i => -((p.2 i).val : ℤ)
  refine ⟨omRem hm c, ?_⟩
  intro g hg j
  let u : Lat k := fun i => g i + ((p.2 i).val : ℤ)
  let d := omRem hM u
  have hd : ∀ i, m ∣ (d i).val := by
    by_contra hn
    apply hg
    change omTile m b (actZ S (omQuot M u) p.1) (fun i => (d i).val) = 0
    unfold omTile
    rw [if_neg hn]
  obtain ⟨a, ha⟩ := hd j
  have hu : g j + ((p.2 j).val : ℤ) =
      ((d j).val : ℤ) + (M : ℤ) * omQuot M u j :=
    om_division hM u j
  have he : g j = c j + (m : ℤ) *
      ((a : ℤ) + ((k + 1 : ℕ) : ℤ) * omQuot M u j) := by
    rw [ha, Nat.cast_mul] at hu
    have hcast : (M : ℤ) = (m : ℤ) * ((k + 1 : ℕ) : ℤ) := by
      simp [M]
    rw [hcast] at hu
    change g j = -((p.2 j).val : ℤ) + _
    linear_combination hu
  have hn := Int.emod_nonneg (c j) (show (m : ℤ) ≠ 0 by omega)
  rw [he, Int.add_mul_emod_self_left]
  change c j % (m : ℤ) = (((c j % (m : ℤ)).toNat : ℤ))
  exact (Int.toNat_of_nonneg hn).symm

private lemma om_packed_support {k m : ℕ} (hm : 1 ≤ m)
    {X : Type} [MeasurableSpace X]
    (μ : Measure X) (S : Fin k → X ≃ᵐ X)
    (b : X × Counter k → Bit)
    (hπ : Measurable (omPackedCode m S b)) :
    SupportedOnSublattice k m
      ((omTowerMeasure k (m * (k + 1)) μ).map (omPackedCode m S b)) := by
  unfold SupportedOnSublattice
  rw [ae_map_iff hπ.aemeasurable om_sublattice_meas]
  exact Eventually.of_forall (om_packed_residue hm S b)

private lemma om_zero_phase_ae {k M : ℕ} {X : Type} [MeasurableSpace X]
    (hM : 1 ≤ M) (μ : Measure X) (c : OmPhase k M)
    (P : X × OmPhase k M → Prop)
    (h : ∀ᵐ p ∂(omTowerMeasure k M μ), P p) :
    ∀ᵐ x ∂μ, P (x, c) := by
  have hsub : {x | ¬ P (x, c)} ×ˢ ({c} : Set (OmPhase k M)) ⊆
      {p | ¬ P p} := by
    rintro ⟨x, d⟩ ⟨hx, hd⟩
    change d = c at hd
    subst d
    exact hx
  have hz := measure_mono_null hsub (ae_iff.mp h)
  rw [om_tower_rect hM] at hz
  have hn : (Fintype.card (OmPhase k M) : ENNReal)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (by simp)
  exact ae_iff.mpr ((mul_eq_zero.mp hz).resolve_left hn)

private def omOrigin {k M : ℕ} (hM : 1 ≤ M) : OmPhase k M :=
  fun _ => ⟨0, hM⟩

private def omPackedSite {k : ℕ} (m : ℕ) (r : Counter k)
    (v : Lat k) : Lat k :=
  fun i => (m : ℤ) * ((r i).val : ℤ) +
    ((m * (k + 1) : ℕ) : ℤ) * v i

private lemma om_packed_read {k m : ℕ} (hm : 1 ≤ m)
    {X : Type} [MeasurableSpace X]
    (S : Fin k → X ≃ᵐ X) (b : X × Counter k → Bit)
    (x : X) (r : Counter k) (v : Lat k) :
    omPackedCode m S b (x, omOrigin (Nat.mul_pos hm (Nat.succ_pos k)))
        (omPackedSite m r v) =
      b (actZ S v x, r) := by
  let M := m * (k + 1)
  have hM : 1 ≤ M := Nat.mul_pos hm (Nat.succ_pos k)
  let d : OmPhase k M := fun i =>
    ⟨m * (r i).val, Nat.mul_lt_mul_of_pos_left (r i).isLt hm⟩
  let u : Lat k := fun i => omPackedSite m r v i +
    (((omOrigin (k := k) hM) i).val : ℤ)
  have he : ∀ i, u i = ((d i).val : ℤ) + (M : ℤ) * v i := by
    intro i
    simp [u, omOrigin, omPackedSite, d, M]
  obtain ⟨hq, hd⟩ := om_division_unique hM u v d he
  change omTile m b (actZ S (omQuot M u) x)
    (fun i => (omRem hM u i).val) = _
  rw [hq, hd]
  have hdiv : ∀ i, m ∣ (d i).val := fun i => dvd_mul_right _ _
  unfold omTile
  rw [if_pos hdiv]
  have hr : (fun i => Fin.ofNat (k + 1) ((d i).val / m)) = r := by
    funext i
    apply Fin.ext
    change (m * (r i).val / m) % (k + 1) = (r i).val
    rw [Nat.mul_div_cancel_left _ hm, Nat.mod_eq_of_lt (r i).isLt]
  rw [hr]

private lemma om_carry_step {k : ℕ} {X : Type} [MeasurableSpace X]
    (S : Fin k → X ≃ᵐ X) (j : Fin k) (x : X) (c : Counter k) :
    carryEquiv S j (x, c) =
      if h : (c j).val + 1 < k + 1 then
        (x, Function.update c j (⟨(c j).val + 1, h⟩ : Fin (k + 1)))
      else (S j x, Function.update c j 0) := by
  rfl

private lemma om_carry_action {k : ℕ} {X : Type} [MeasurableSpace X]
    (S : Fin k → X ≃ᵐ X)
    (hc : ∀ i j x, S i (S j x) = S j (S i x))
    (v : Lat k) (p : X × Counter k) :
    actZ (carryEquiv S) v p = omMove (Nat.succ_pos k) S v p := by
  classical
  have hK : 1 ≤ k + 1 := Nat.succ_pos k
  have hgen : ∀ j : Fin k, ∀ z : X × Counter k,
      carryEquiv S j z = omMove hK S (Pi.single j (1 : ℤ)) z := by
    intro j z
    rcases z with ⟨x, c⟩
    rw [om_carry_step]
    split
    · next h =>
      let d : Counter k :=
        Function.update c j (⟨(c j).val + 1, h⟩ : Fin (k + 1))
      have he : ∀ i, (Pi.single j (1 : ℤ) : Lat k) i + ((c i).val : ℤ) =
          ((d i).val : ℤ) + ((k + 1 : ℕ) : ℤ) * (0 : Lat k) i := by
        intro i
        by_cases hij : i = j
        · subst i
          simp [d, add_comm]
        · simp [d, hij, Pi.single_eq_of_ne hij]
      rw [om_move_on hK S _ 0 c d x he, om_act_zero]
    · next h =>
      let d : Counter k := Function.update c j 0
      let a : Lat k := Pi.single j (1 : ℤ)
      have he : ∀ i, a i + ((c i).val : ℤ) =
          ((d i).val : ℤ) + ((k + 1 : ℕ) : ℤ) * a i := by
        intro i
        by_cases hij : i = j
        · subst i
          have hlast : (c j).val = k := by
            have hlt := (c j).isLt
            omega
          simp [a, d, hlast, add_comm]
        · simp [a, d, hij, Pi.single_eq_of_ne hij]
      rw [om_move_on hK S a a c d x he]
      change (S j x, d) = (actZ S (Pi.single j (1 : ℤ)) x, d)
      rw [om_act_basis]
  have hcomm : ∀ i j z,
      carryEquiv S i (carryEquiv S j z) =
        carryEquiv S j (carryEquiv S i z) := by
    intro i j z
    simp only [hgen]
    rw [← om_move_add hK S hc, ← om_move_add hK S hc,
      add_comm (Pi.single i (1 : ℤ) : Lat k) (Pi.single j (1 : ℤ))]
  let P : Lat k → Prop := fun w =>
    ∀ z : X × Counter k, actZ (carryEquiv S) w z = omMove hK S w z
  have hall : P v := by
    apply om_lattice_induction P _ _ _ _ v
    · intro z
      rw [om_act_zero, om_move_zero]
    · intro j z
      rw [om_act_basis, hgen]
    · intro a b ha hb z
      rw [om_act_add _ hcomm, ha, hb, om_move_add hK S hc]
    · intro a ha z
      have he := ha (actZ (carryEquiv S) (-a) z)
      rw [← om_act_add _ hcomm, add_neg_cancel, om_act_zero] at he
      have he' := congrArg (omMove hK S (-a)) he
      rw [← om_move_add hK S hc, neg_add_cancel, om_move_zero] at he'
      exact he'.symm
  exact hall p

private lemma om_carry_origin {k : ℕ} {X : Type} [MeasurableSpace X]
    (S : Fin k → X ≃ᵐ X)
    (hc : ∀ i j x, S i (S j x) = S j (S i x))
    (b : X × Counter k → Bit) (x : X) (v : Lat k) :
    orbitArray (carryEquiv S) b (x, 0) v =
      b (actZ S (omQuot (k + 1) v) x, omRem (Nat.succ_pos k) v) := by
  have hK : 1 ≤ k + 1 := Nat.succ_pos k
  have he : ∀ i, v i + (((0 : Counter k) i).val : ℤ) =
      ((omRem hK v i).val : ℤ) + ((k + 1 : ℕ) : ℤ) * omQuot (k + 1) v i := by
    intro i
    simpa using om_division hK v i
  unfold orbitArray
  rw [om_carry_action S hc,
    om_move_on hK S v (omQuot (k + 1) v) 0 (omRem hK v) x he]

private lemma om_packed_origin {k m : ℕ} (hm : 1 ≤ m)
    {X : Type} [MeasurableSpace X]
    (S : Fin k → X ≃ᵐ X)
    (hc : ∀ i j x, S i (S j x) = S j (S i x))
    (b : X × Counter k → Bit) (x : X) :
    omPackedCode m S b (x, omOrigin (Nat.mul_pos hm (Nat.succ_pos k))) =
      packField hm (omOrigin hm) (orbitArray (carryEquiv S) b (x, 0)) := by
  classical
  let M := m * (k + 1)
  have hM : 1 ≤ M := Nat.mul_pos hm (Nat.succ_pos k)
  have hK : 1 ≤ k + 1 := Nat.succ_pos k
  let w := orbitArray (carryEquiv S) b (x, 0)
  funext v
  have hform : packField hm (omOrigin hm) w v =
      if ∀ i, v i % (m : ℤ) = 0 then w (omQuot m v) else 0 := by
    delta omQuot
    simp [packField, omOrigin]
  change omPackedCode m S b (x, omOrigin hM) v =
    packField hm (omOrigin hm) w v
  rw [hform]
  split
  · next hv =>
    let q := omQuot m v
    let d := omRem hK q
    let a := omQuot (k + 1) q
    have hsite : v = omPackedSite m d a := by
      funext i
      have hmul : v i = (m : ℤ) * q i := by
        have h := Int.emod_add_mul_ediv (v i) (m : ℤ)
        rw [hv i, zero_add] at h
        exact h.symm
      have hdiv : q i = ((d i).val : ℤ) + ((k + 1 : ℕ) : ℤ) * a i :=
        om_division hK q i
      change v i = (m : ℤ) * ((d i).val : ℤ) +
        ((m * (k + 1) : ℕ) : ℤ) * a i
      rw [hmul, hdiv, Nat.cast_mul]
      ring
    have hread := om_packed_read hm S b x d a
    rw [← hsite] at hread
    exact hread.trans (om_carry_origin S hc b x q).symm
  · next hv =>
    have hn : ¬ ∀ i, m ∣ (omRem hM v i).val := by
      intro hd
      apply hv
      intro i
      obtain ⟨t, ht⟩ := hd i
      have hu := om_division hM v i
      rw [ht, Nat.cast_mul] at hu
      have hcast : (M : ℤ) = (m : ℤ) * ((k + 1 : ℕ) : ℤ) :=
        Nat.cast_mul _ _
      rw [hcast] at hu
      have he : v i = (m : ℤ) *
          ((t : ℤ) + ((k + 1 : ℕ) : ℤ) * omQuot M v i) := by
        rw [hu]
        ring
      exact Int.emod_eq_zero_of_dvd ⟨_, he⟩
    simp only [omPackedCode, omTowerCode, omOrigin, Nat.cast_zero, add_zero]
    change omTile m b (actZ S (omQuot M v) x)
      (fun i => (omRem hM v i).val) = 0
    unfold omTile
    rw [if_neg hn]

private lemma om_carry_block {k : ℕ} (hk : 2 ≤ k)
    (sys : CommSystem k) (f : Fin k → sys.X → Bit) (x : sys.X) :
    let w := orbitArray (carryEquiv sys.S) (carryObs sys.S f) (x, 0)
    ∃ a : ℕ, ∀ n : ℕ,
      (∑ l ∈ Finset.Ioc ((k + 1) * n + a) ((k + 1) * (n + 1) + a),
        bitSign (simplexParity k l w)) =
      (k : ℝ) + ∏ j : Fin k, bitSign (f j ((sys.S j)^[n + 1] x)) := by
  classical
  have hadd : ∀ a b : Bit, bitSign (a + b) = bitSign a * bitSign b := by
    intro a b
    have h : (1 : Bit) ≠ 0 := by decide
    have h11 : (1 : Bit) + 1 = 0 := by decide
    have hbit : ∀ c : Bit, c = 0 ∨ c = 1 := by decide
    rcases hbit a with rfl | rfl <;>
      rcases hbit b with rfl | rfl <;>
        simp [bitSign, h11, h]
  have hsign : ∀ (s : Finset (Fin k)) (F : Fin k → Bit),
      bitSign (∑ j ∈ s, F j) = ∏ j ∈ s, bitSign (F j) := by
    intro s F
    induction s using Finset.induction_on with
    | empty => simp [bitSign]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, hadd, ih]
  let w := orbitArray (carryEquiv sys.S) (carryObs sys.S f) (x, 0)
  refine ⟨k, ?_⟩
  intro n
  let b := (k + 1) * (n + 1)
  have hstep : b = (k + 1) * n + (k + 1) :=
    Nat.mul_succ (k + 1) n
  have hd : ∀ l : ℕ, b ≤ l → l ≤ b + k →
      l / (k + 1) = n + 1 ∧ l % (k + 1) + b = l := by
    intro l hl hu
    have hdiv := Nat.mod_add_div l (k + 1)
    have hmod : l % (k + 1) < k + 1 := Nat.mod_lt l (Nat.succ_pos k)
    have hq : l / (k + 1) = n + 1 := by
      rcases lt_trichotomy (l / (k + 1)) (n + 1) with h | h | h
      · have hh := Nat.mul_le_mul_left (k + 1) (Nat.le_of_lt_succ h)
        omega
      · exact h
      · have hh := Nat.mul_le_mul_left (k + 1) (Nat.succ_le_of_lt h)
        rw [Nat.mul_succ (k + 1) (n + 1)] at hh
        omega
    rw [hq] at hdiv
    exact ⟨hq, hdiv⟩
  have hset : Finset.Ioc ((k + 1) * n + k) (b + k) =
      insert (b + k) (Finset.Ico b (b + k)) := by
    ext l
    simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hlast : bitSign (simplexParity k (b + k) w) =
      ∏ j : Fin k, bitSign (f j ((sys.S j)^[n + 1] x)) := by
    obtain ⟨hq, hr⟩ := hd (b + k) (by omega) le_rfl
    have hm : (b + k) % (k + 1) = k := by omega
    unfold w
    rw [carry_simplexParity (by omega) sys f x (b + k), if_pos hm, hq]
    exact hsign Finset.univ _
  have hrest : (∑ l ∈ Finset.Ico b (b + k),
      bitSign (simplexParity k l w)) = (k : ℝ) := by
    calc
      _ = ∑ _l ∈ Finset.Ico b (b + k), (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro l hl
        obtain ⟨hl₁, hl₂⟩ := Finset.mem_Ico.mp hl
        have hr := (hd l hl₁ hl₂.le).2
        have hm : l % (k + 1) ≠ k := by omega
        unfold w
        rw [carry_simplexParity (by omega) sys f x l, if_neg hm]
        simp [bitSign]
      _ = _ := by simp [Nat.card_Ico]
  change (∑ l ∈ Finset.Ioc ((k + 1) * n + k) (b + k),
    bitSign (simplexParity k l w)) = _
  rw [hset, Finset.sum_insert (by simp), hlast, hrest, add_comm]

private lemma om_carry_reflects_convergence {k : ℕ} (hk : 2 ≤ k)
    (sys : CommSystem k) (f : Fin k → sys.X → Bit) (x : sys.X)
    (h : ∃ L : ℝ, Tendsto (fun N => simplexAvg k N
      (orbitArray (carryEquiv sys.S) (carryObs sys.S f) (x, 0))) atTop (𝓝 L)) :
    ∃ L : ℝ, Tendsto
      (fun N => multiAvg sys.S (fun j y => bitSign (f j y)) N x)
      atTop (𝓝 L) := by
  obtain ⟨a, hblock⟩ := om_carry_block hk sys f x
  obtain ⟨L, hL⟩ := h
  let w := orbitArray (carryEquiv sys.S) (carryObs sys.S f) (x, 0)
  let u : ℕ → ℝ := fun l => bitSign (simplexParity k l w)
  let v : ℕ → ℝ := fun n =>
    ∏ j : Fin k, bitSign (f j ((sys.S j)^[n] x))
  let F : ℕ → ℝ := fun n => ∑ l ∈ Finset.Icc 1 n, u l
  let G : ℕ → ℝ := fun n => ∑ i ∈ Finset.Icc 1 n, v i
  let m : ℕ → ℕ := fun n => (k + 1) * n + a
  have hstep : ∀ l r : ℕ, l ≤ r →
      F r = F l + ∑ i ∈ Finset.Ioc l r, u i := by
    intro l r hlr
    have he : Finset.Icc 1 r = Finset.Icc 1 l ∪ Finset.Ioc l r := by
      ext i
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have hd : Disjoint (Finset.Icc 1 l) (Finset.Ioc l r) := by
      apply Finset.disjoint_left.mpr
      intro i hi hi'
      exact (not_lt.mpr (Finset.mem_Icc.mp hi).2) (Finset.mem_Ioc.mp hi').1
    unfold F
    rw [he, Finset.sum_union hd]
  have hsum : ∀ n : ℕ, F (m n) = F a + (k : ℝ) * (n : ℝ) + G n := by
    intro n
    induction n with
    | zero =>
      have hempty : Finset.Icc 1 (0 : ℕ) = ∅ :=
        Finset.Icc_eq_empty_of_lt (by omega)
      simp [m, G, hempty]
    | succ n ih =>
      have hle : m n ≤ m (n + 1) := by
        unfold m
        rw [Nat.mul_succ]
        omega
      have hb : (∑ i ∈ Finset.Ioc (m n) (m (n + 1)), u i) =
          (k : ℝ) + v (n + 1) := hblock n
      have hG : G (n + 1) = v (n + 1) + G n := by
        have he : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext i
          simp only [Finset.mem_insert, Finset.mem_Icc]
          omega
        unfold G
        rw [he, Finset.sum_insert (by simp)]
      rw [hstep _ _ hle, hb, ih, hG, Nat.cast_succ]
      ring
  have hm : Tendsto m atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro n
    change n ≤ (k + 1) * n + a
    rw [Nat.succ_mul]
    omega
  have ha : Tendsto (fun n : ℕ => (a : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hF : Tendsto (fun n : ℕ => F a / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := (((tendsto_const_nhds (x := ((k + 1 : ℕ) : ℝ))).add ha).mul
    (hL.comp hm)).sub (tendsto_const_nhds (x := (k : ℝ)))
  have ht' := ht.sub hF
  refine ⟨_, ht'.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    hm.eventually (eventually_gt_atTop 0)] with n hn hmn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hmn' : (m n : ℝ) ≠ 0 := by positivity
  change (((k + 1 : ℕ) : ℝ) + (a : ℝ) / (n : ℝ)) *
      (1 / (m n : ℝ) * F (m n)) - (k : ℝ) - F a / (n : ℝ) =
    1 / (n : ℝ) * G n
  have hscale : ((k + 1 : ℕ) : ℝ) + (a : ℝ) / (n : ℝ) =
      (m n : ℝ) / (n : ℝ) := by
    unfold m
    push_cast
    field_simp <;> ring
  rw [hscale, hsum]
  field_simp <;> ring

private lemma om_packed_failure {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (S : Fin k → X ≃ᵐ X)
    (hc : ∀ i j x, S i (S j x) = S j (S i x))
    (hp : ∀ j, MeasurePreserving (S j) μ μ)
    (f : Fin k → X → Bit) (e : X → Bit)
    (r₁ r₂ : Counter k) (hr : r₁ ≠ r₂)
    (hr₁ : r₁ ≠ resVec k 2) (hr₂ : r₂ ≠ resVec k 2)
    (hs₁ : (∑ j : Fin k, (r₁ j).1) = 2)
    (hs₂ : (∑ j : Fin k, (r₂ j).1) = 2)
    (hf : ¬ ConvergesAE μ (multiAvg S (fun j x => bitSign (f j x))))
    (hπ : Measurable (omPackedCode m S (omExtraObs S f e r₁ r₂))) :
    ¬ ConvergesAE
      ((omTowerMeasure k (m * (k + 1)) μ).map
        (omPackedCode m S (omExtraObs S f e r₁ r₂)))
      (simplexAvg k) := by
  let sys : CommSystem k :=
    ⟨X, inferInstance, μ, inferInstance, S, hp, hc⟩
  let b := omExtraObs S f e r₁ r₂
  let π := omPackedCode m S b
  let M := m * (k + 1)
  have hM : 1 ≤ M := Nat.mul_pos hm (Nat.succ_pos k)
  let σ := omTowerMeasure k M μ
  have hmap : MeasurePreserving π σ (σ.map π) := ⟨hπ, rfl⟩
  intro hconv
  change ∀ᵐ w ∂(σ.map π), ∃ L : ℝ,
    Tendsto (fun N => simplexAvg k N w) atTop (𝓝 L) at hconv
  have hzero : ∀ᵐ x ∂μ, ∃ L : ℝ,
      Tendsto (fun N => simplexAvg k N
        (omPackedCode m S b (x, omOrigin hM))) atTop (𝓝 L) :=
    om_zero_phase_ae hM μ (omOrigin hM)
      (fun p => ∃ L : ℝ, Tendsto (fun N => simplexAvg k N (π p)) atTop (𝓝 L))
      (hmap.quasiMeasurePreserving.ae hconv)
  apply hf
  filter_upwards [hzero] with x hx
  rw [om_packed_origin hm S hc b x] at hx
  have hcarry := (packField_simplexAvg_converges_iff hm (omOrigin hm)
    (orbitArray (carryEquiv S) b (x, 0))).mp hx
  have heq :
      (fun N => simplexAvg k N (orbitArray (carryEquiv S) b (x, 0))) =
      (fun N => simplexAvg k N
        (orbitArray (carryEquiv S) (carryObs S f) (x, 0))) := by
    funext N
    unfold simplexAvg
    apply congrArg (fun z : ℝ => (1 / (N : ℝ)) * z)
    apply Finset.sum_congr rfl
    intro n _
    exact congrArg bitSign
      (om_extra_cancel hk sys f e r₁ r₂ hr hr₁ hr₂ hs₁ hs₂ x n)
  rw [heq] at hcarry
  exact om_carry_reflects_convergence hk sys f x hcarry

private def omCircleMeasure {X : Type} [MeasurableSpace X]
    (μ : Measure X) : Measure (X × OmCircle) :=
  μ.prod (AddCircle.haarAddCircle (T := (1 : ℝ)))

private def omCircleObs {k : ℕ} {X : Type} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (S : Fin k → X ≃ₜ X) (α : Fin k → ℝ)
    (g : Fin k → X → Bit) (e : OmCircle → Bit)
    (r₁ r₂ : Counter k) : (X × OmCircle) × Counter k → Bit :=
  omExtraObs (fun j => (omRotation S α j).toMeasurableEquiv)
    (fun j p => g j p.1) (fun p => e p.2) r₁ r₂

private def omCircleCode {k : ℕ} {X : Type} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (m : ℕ) (S : Fin k → X ≃ₜ X) (α : Fin k → ℝ)
    (g : Fin k → X → Bit) (e : OmCircle → Bit)
    (r₁ r₂ : Counter k) :
    (X × OmCircle) × OmPhase k (m * (k + 1)) → BinField k :=
  omPackedCode m (fun j => (omRotation S α j).toMeasurableEquiv)
    (omCircleObs S α g e r₁ r₂)

private def omCircleLaw {k : ℕ} {X : Type} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (m : ℕ) (S : Fin k → X ≃ₜ X) (μ : Measure X) (α : Fin k → ℝ)
    (g : Fin k → X → Bit) (e : OmCircle → Bit)
    (r₁ r₂ : Counter k) : Measure (BinField k) :=
  (omTowerMeasure k (m * (k + 1)) (omCircleMeasure μ)).map
    (omCircleCode m S α g e r₁ r₂)

private lemma om_circle_rep (θ : OmCircle) :
    ∃ t : ℝ, (t : OmCircle) = θ := by
  refine Quotient.inductionOn θ ?_
  intro t
  exact ⟨t, rfl⟩

private lemma om_circle_int (n : ℤ) : ((n : ℝ) : OmCircle) = 0 := by
  change QuotientAddGroup.mk (n : ℝ) = (0 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ))
  rw [QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by simp⟩

private lemma om_circle_fract (t : ℝ) :
    ((Int.fract t : ℝ) : OmCircle) = (t : OmCircle) := by
  change (t : OmCircle) - ((⌊t⌋ : ℝ) : OmCircle) = _
  rw [om_circle_int, sub_zero]

private lemma om_circle_inj {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x < 1) (hy : 0 ≤ y) (hy' : y < 1)
    (he : (x : OmCircle) = (y : OmCircle)) : x = y := by
  have hz : ((x - y : ℝ) : OmCircle) = 0 :=
    sub_eq_zero.mpr he
  change QuotientAddGroup.mk (x - y) =
    (0 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)) at hz
  rw [QuotientAddGroup.eq_zero_iff] at hz
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
  have hn' : (n : ℝ) = x - y := by simpa using hn
  have hl : (-1 : ℤ) < n := by
    exact_mod_cast (show (-1 : ℝ) < (n : ℝ) by linarith)
  have hu : n < (1 : ℤ) := by
    exact_mod_cast (show (n : ℝ) < 1 by linarith)
  have hn0 : n = 0 := by omega
  rw [hn0, Int.cast_zero] at hn'
  linarith

private lemma om_circle_coe_continuous :
    Continuous (fun t : ℝ => (t : OmCircle)) := by
  first
  | exact continuous_quotient_mk'
  | exact QuotientAddGroup.continuous_mk
  | fun_prop

private lemma om_circle_closed_arc (a b : ℝ) :
    IsClosed ((fun t : ℝ => (t : OmCircle)) '' Set.Icc a b) :=
  (isCompact_Icc.image om_circle_coe_continuous).isClosed

private lemma om_circle_unit_rep (θ : OmCircle) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ (t : OmCircle) = θ := by
  obtain ⟨x, rfl⟩ := om_circle_rep θ
  exact ⟨Int.fract x, Int.fract_nonneg x, Int.fract_lt_one x,
    om_circle_fract x⟩

private lemma om_half_bit :
    ∃ e : OmCircle → Bit,
      (∀ t : ℝ, e (t : OmCircle) = if Int.fract t < (1 / 2 : ℝ) then 1 else 0) ∧
      Measurable e ∧
      ∀ᵐ θ ∂(AddCircle.haarAddCircle (T := (1 : ℝ))), ContinuousAt e θ := by
  classical
  let q : ℝ → OmCircle := fun t => (t : OmCircle)
  let A := q '' Set.Icc 0 (1 / 2 : ℝ)
  let B := q '' Set.Icc (1 / 2 : ℝ) 1
  let C := A \ {q (1 / 2)}
  have hA : IsClosed A := om_circle_closed_arc _ _
  have hB : IsClosed B := om_circle_closed_arc _ _
  have hC : MeasurableSet C :=
    hA.measurableSet.diff (measurableSet_singleton _)
  let e : OmCircle → Bit := fun θ => if θ ∈ C then 1 else 0
  have he : ∀ t : ℝ, 0 ≤ t → t < 1 →
      (q t ∈ C ↔ t < 1 / 2) := by
    intro t ht ht'
    constructor
    · rintro ⟨⟨s, hs, hs'⟩, hn⟩
      have hst : s = t :=
        om_circle_inj hs.1 (by linarith [hs.2]) ht ht' hs'
      subst s
      exact lt_of_le_of_ne hs.2 (fun h => hn (by rw [h]; rfl))
    · intro h
      refine ⟨⟨t, ⟨ht, h.le⟩, rfl⟩, ?_⟩
      intro hx
      exact h.ne (om_circle_inj ht ht' (by norm_num) (by norm_num) hx)
  have houtside : ∀ θ : OmCircle, θ ∉ B → θ ∈ C := by
    intro θ hθ
    obtain ⟨t, ht, ht', rfl⟩ := om_circle_unit_rep θ
    apply (he t ht ht').mpr
    by_contra! hn
    exact hθ ⟨t, ⟨hn, ht'.le⟩, rfl⟩
  have hinside : ∀ θ : OmCircle, θ ∈ C → θ ≠ 0 → θ ∉ B := by
    intro θ hθ hn
    obtain ⟨t, ht, ht', rfl⟩ := om_circle_unit_rep θ
    have ht2 := (he t ht ht').mp hθ
    rintro ⟨s, hs, hs'⟩
    rcases hs.2.eq_or_lt with hs1 | hs1
    · subst s
      have h1 : q 1 = 0 := by simpa [q] using om_circle_int 1
      exact hn (hs'.symm.trans h1)
    · have hst : s = t :=
        om_circle_inj (by linarith [hs.1]) hs1 ht ht' hs'
      linarith [hs.1]
  refine ⟨e, ?_, ?_, ?_⟩
  · intro t
    have hmem : (t : OmCircle) ∈ C ↔ Int.fract t < 1 / 2 := by
      rw [← om_circle_fract t]
      exact he _ (Int.fract_nonneg _) (Int.fract_lt_one _)
    simp only [e, hmem]
  · exact Measurable.ite hC measurable_const measurable_const
  · let ν := AddCircle.haarAddCircle (T := (1 : ℝ))
    have h0 : ∀ᵐ θ ∂ν, θ ≠ (0 : OmCircle) := by
      rw [ae_iff]
      simp
    have hh : ∀ᵐ θ ∂ν, θ ≠ q (1 / 2) := by
      rw [ae_iff]
      simp
    filter_upwards [h0, hh] with θ hθ hθ'
    by_cases hc : θ ∈ C
    · apply (show ContinuousAt (fun _ : OmCircle => (1 : Bit)) θ
        from continuousAt_const).congr
      filter_upwards [hB.isOpen_compl.mem_nhds (hinside θ hc hθ)] with z hz
      simp [e, houtside z hz]
    · have hn : θ ∉ A := fun ha => hc ⟨ha, hθ'⟩
      apply (show ContinuousAt (fun _ : OmCircle => (0 : Bit)) θ
        from continuousAt_const).congr
      filter_upwards [hA.isOpen_compl.mem_nhds hn] with z hz
      have hnz : z ∉ C := fun h => hz h.1
      simp [e, hnz]

private lemma om_half_meas (e : OmCircle → Bit)
    (he : ∀ t : ℝ, e (t : OmCircle) =
      if Int.fract t < (1 / 2 : ℝ) then 1 else 0) :
    Measurable e := by
  obtain ⟨b, hb, hbm, _⟩ := om_half_bit
  have heq : e = b := by
    funext θ
    obtain ⟨t, rfl⟩ := om_circle_rep θ
    rw [he, hb]
  rw [heq]
  exact hbm

private lemma om_carry_memory {k : ℕ}
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (S : Fin k → X ≃ₜ X) (α : Fin k → ℝ) (g : Fin k → X → Bit) :
    ∃ C : Finset (Lat k), ∀ x y : X × OmCircle,
      (∀ v ∈ C, ∀ j, g j (actZ (fun i => (S i).toMeasurableEquiv) v x.1) =
        g j (actZ (fun i => (S i).toMeasurableEquiv) v y.1)) →
      ∀ c : Counter k,
        carryObs (fun i => (omRotation S α i).toMeasurableEquiv)
          (fun j p => g j p.1) (x, c) =
        carryObs (fun i => (omRotation S α i).toMeasurableEquiv)
          (fun j p => g j p.1) (y, c) := by
  classical
  let u : Finset (Fin k) → Lat k :=
    fun I i => if i ∈ I then 1 else 0
  let T : Fin k → X ≃ᵐ X := fun i => (S i).toMeasurableEquiv
  let R : Fin k → (X × OmCircle) ≃ᵐ (X × OmCircle) :=
    fun i => (omRotation S α i).toMeasurableEquiv
  let f : Fin k → X × OmCircle → Bit := fun j p => g j p.1
  refine ⟨Finset.univ.image u, ?_⟩
  intro x y hxy c
  have hproj : ∀ v : Lat k, ∀ p : X × OmCircle,
      (actZ R v p).1 = actZ T v p.1 :=
    om_act_factor R T Prod.fst (fun _ _ => rfl)
  have hcoeff : ∀ s : ℕ, carryCoeff R f s x = carryCoeff R f s y := by
    intro s
    unfold carryCoeff
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro I _
    split
    · change g j (actZ R (u I) x).1 = g j (actZ R (u I) y).1
      rw [hproj, hproj]
      exact hxy (u I) (Finset.mem_image_of_mem u (Finset.mem_univ I)) j
    · rfl
  change carryObs R f (x, c) = carryObs R f (y, c)
  simp only [carryObs, hcoeff]

private lemma om_tile_memory {k m : ℕ}
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (S : Fin k → X ≃ₜ X) (α : Fin k → ℝ) (g : Fin k → X → Bit)
    (e : OmCircle → Bit) (r₁ r₂ : Counter k) :
    ∃ C : Finset (Lat k), ∀ x y : X × OmCircle,
      (∀ v ∈ C, ∀ j, g j (actZ (fun i => (S i).toMeasurableEquiv) v x.1) =
        g j (actZ (fun i => (S i).toMeasurableEquiv) v y.1)) →
      e x.2 = e y.2 →
      ∀ r, omTile m (omCircleObs S α g e r₁ r₂) x r =
        omTile m (omCircleObs S α g e r₁ r₂) y r := by
  obtain ⟨C, hC⟩ := om_carry_memory S α g
  refine ⟨C, ?_⟩
  intro x y hxy he r
  unfold omTile
  split
  · simp only [omCircleObs, omExtraObs, hC x y hxy, he]
  · rfl

private lemma om_finite_factor {X A : Type}
    [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (μ : Measure X) (f : X → A) (g : X → Bit)
    (hf : Measurable f) (hc : ∀ᵐ x ∂μ, ContinuousAt f x)
    (hd : ∀ x y, f x = f y → g x = g y) :
    Measurable g ∧ ∀ᵐ x ∂μ, ContinuousAt g x := by
  classical
  let b : A → Bit := fun a =>
    if h : ∃ x, f x = a then g (Classical.choose h) else 0
  have he : g = b ∘ f := by
    funext x
    have hx : ∃ y, f y = f x := ⟨x, rfl⟩
    simp only [Function.comp_apply, b, dif_pos hx]
    exact hd _ _ (Classical.choose_spec hx).symm
  have hbm : Measurable b := measurable_of_countable _
  have hbc : Continuous b := continuous_of_discreteTopology
  rw [he]
  refine ⟨hbm.comp hf, ?_⟩
  filter_upwards [hc] with x hx
  exact hbc.continuousAt.comp hx

private lemma om_half_circle_tile {k m : ℕ}
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (S : Fin k → X ≃ₜ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (α : Fin k → ℝ) (g : Fin k → X → Bit) (hg : ∀ j, Continuous (g j))
    (r₁ r₂ : Counter k) :
    ∃ e : OmCircle → Bit,
      (∀ t : ℝ, e (t : OmCircle) = if Int.fract t < (1 / 2 : ℝ) then 1 else 0) ∧
      (∀ r, Measurable (fun p => omTile m (omCircleObs S α g e r₁ r₂) p r)) ∧
      (∀ r, ∀ᵐ p ∂(omCircleMeasure μ),
        ContinuousAt (fun q => omTile m (omCircleObs S α g e r₁ r₂) q r) p) := by
  classical
  obtain ⟨e, he, hem, hec⟩ := om_half_bit
  obtain ⟨C, hC⟩ := om_tile_memory (m := m) S α g e r₁ r₂
  let T : Fin k → X ≃ᵐ X := fun i => (S i).toMeasurableEquiv
  let a : X × OmCircle → C → Fin k → Bit :=
    fun p v j => g j (actZ T v.val p.1)
  have ha : Continuous a := by
    apply continuous_pi
    intro v
    apply continuous_pi
    intro j
    exact (hg j).comp ((om_act_continuous S v.val).comp continuous_fst)
  let ν := AddCircle.haarAddCircle (T := (1 : ℝ))
  have hs : MeasurePreserving (Prod.snd : X × OmCircle → OmCircle)
      (omCircleMeasure μ) ν := by
    refine ⟨measurable_snd, ?_⟩
    ext A hA
    rw [Measure.map_apply measurable_snd hA]
    have hpre : (Prod.snd : X × OmCircle → OmCircle) ⁻¹' A =
        (Set.univ : Set X) ×ˢ A := by
      ext p
      simp
    rw [hpre, omCircleMeasure, Measure.prod_prod, measure_univ, one_mul]
  let f : X × OmCircle → (C → Fin k → Bit) × Bit :=
    fun p => (a p, e p.2)
  have hfm : Measurable f := ha.measurable.prodMk (hem.comp measurable_snd)
  have hfc : ∀ᵐ p ∂(omCircleMeasure μ), ContinuousAt f p := by
    filter_upwards [hs.quasiMeasurePreserving.ae hec] with p hp
    exact ha.continuousAt.prodMk (hp.comp continuous_snd.continuousAt)
  have hall : ∀ r,
      Measurable (fun p => omTile m (omCircleObs S α g e r₁ r₂) p r) ∧
      ∀ᵐ p ∂(omCircleMeasure μ),
        ContinuousAt (fun q => omTile m (omCircleObs S α g e r₁ r₂) q r) p := by
    intro r
    apply om_finite_factor (omCircleMeasure μ) f _ hfm hfc
    intro x y hxy
    apply hC x y _ (congrArg Prod.snd hxy) r
    intro v hv j
    exact congrFun (congrFun (congrArg Prod.fst hxy) ⟨v, hv⟩) j
  exact ⟨e, he, fun r => (hall r).1, fun r => (hall r).2⟩

private lemma om_half_circle_pattern_bound (s : Finset ℝ) :
    (Set.range (fun θ : ℝ => fun t : s =>
      decide (Int.fract (θ + t.1) < (1 / 2 : ℝ)))).ncard ≤
      2 * s.card + 1 := by
  exact card_halfCircle_patterns_le s

private lemma om_budget_sum {X I : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (s : Finset I)
    (R : I → X → X → Prop) (a : I → ℝ)
    (h : ∀ i, omBudget μ (R i) (a i)) :
    omBudget μ (fun x y => ∀ i ∈ s, R i x y) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Unit, inferInstance, inferInstance, inferInstance,
      fun _ => (), measurable_const, ?_, ?_⟩
    · simp
    · simp [shannonEntropy, Real.negMulLog]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine om_budget_pair (h i) ih ?_
    intro x y hi' hs j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi'
    · exact hs j hj

private def omAngle {k : ℕ} (α : Fin k → ℝ) (v : Lat k) : ℝ :=
  ∑ i, (v i : ℝ) * α i

private lemma om_angle_add {k : ℕ} (α : Fin k → ℝ) (v w : Lat k) :
    omAngle α (v + w) = omAngle α v + omAngle α w := by
  simp [omAngle, add_mul, Finset.sum_add_distrib]

private lemma om_angle_basis {k : ℕ} (α : Fin k → ℝ) (j : Fin k) :
    omAngle α (Pi.single j (1 : ℤ)) = α j := by
  unfold omAngle
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

private lemma om_rotation_comm {k : ℕ} {X : Type} [TopologicalSpace X]
    (S : Fin k → X ≃ₜ X) (α : Fin k → ℝ)
    (hc : ∀ i j x, S i (S j x) = S j (S i x)) :
    ∀ i j p, omRotation S α i (omRotation S α j p) =
      omRotation S α j (omRotation S α i p) := by
  intro i j p
  apply Prod.ext
  · exact hc i j p.1
  · change p.2 + (α j : OmCircle) + (α i : OmCircle) =
      p.2 + (α i : OmCircle) + (α j : OmCircle)
    rw [add_right_comm]

private lemma om_rotation_act {k : ℕ} {X : Type} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (S : Fin k → X ≃ₜ X) (α : Fin k → ℝ)
    (hc : ∀ i j x, S i (S j x) = S j (S i x))
    (v : Lat k) (p : X × OmCircle) :
    actZ (fun j => (omRotation S α j).toMeasurableEquiv) v p =
      (actZ (fun j => (S j).toMeasurableEquiv) v p.1,
        p.2 + (omAngle α v : OmCircle)) := by
  let T : Fin k → X ≃ᵐ X := fun j => (S j).toMeasurableEquiv
  let R : Fin k → (X × OmCircle) ≃ᵐ (X × OmCircle) :=
    fun j => (omRotation S α j).toMeasurableEquiv
  have hR : ∀ i j x, R i (R j x) = R j (R i x) :=
    om_rotation_comm S α hc
  apply Prod.ext
  · exact om_act_factor R T Prod.fst (fun _ _ => rfl) v p
  · let P : Lat k → Prop := fun w => ∀ x : X × OmCircle,
      (actZ R w x).2 = x.2 + (omAngle α w : OmCircle)
    have h : P v := by
      apply om_lattice_induction P _ _ _ _ v
      · intro x
        rw [om_act_zero, show omAngle α 0 = 0 by simp [omAngle]]
        change x.2 = x.2 + (0 : OmCircle)
        rw [add_zero]
      · intro j x
        rw [om_act_basis, om_angle_basis]
        rfl
      · intro a b ha hb x
        rw [om_act_add R hR, ha, hb, om_angle_add]
        change x.2 + (omAngle α b : OmCircle) + (omAngle α a : OmCircle) =
          x.2 + ((omAngle α a : OmCircle) + (omAngle α b : OmCircle))
        rw [add_assoc, add_comm (omAngle α b : OmCircle)]
      · intro a ha x
        have hh := ha (actZ R (-a) x)
        rw [← om_act_add R hR, add_neg_cancel, om_act_zero] at hh
        have hn : omAngle α (-a) = -omAngle α a := by
          simp [omAngle, neg_mul, Finset.sum_neg_distrib]
        rw [hn]
        change (actZ R (-a) x).2 = x.2 + -(omAngle α a : OmCircle)
        rw [hh, add_neg_cancel_right]
    exact h p

private lemma om_circle_pattern_budget {k : ℕ}
    {Y : Type} [MeasurableSpace Y] (σ : Measure Y) [IsProbabilityMeasure σ]
    (θ : Y → OmCircle) (hθ : Measurable θ)
    (α : Fin k → ℝ) (e : OmCircle → Bit)
    (he : ∀ t : ℝ, e (t : OmCircle) = if Int.fract t < (1 / 2 : ℝ) then 1 else 0)
    (B : Finset (Lat k)) (n : ℕ) (hn : B.card ≤ n) :
    omBudget σ (fun x y => ∀ v ∈ B,
      e (θ x + (omAngle α v : OmCircle)) =
        e (θ y + (omAngle α v : OmCircle)))
      (Real.log (2 * (n : ℝ) + 1)) := by
  classical
  let s := B.image (omAngle α)
  let pat : ℝ → s → Bool :=
    fun t u => decide (Int.fract (t + u.val) < (1 / 2 : ℝ))
  let f : Y → s → Bool :=
    fun x u => decide (e (θ x + (u.val : OmCircle)) = 1)
  have hem := om_half_meas e he
  have hfm : Measurable f := by
    apply measurable_pi_lambda
    intro u
    have hd : Measurable (fun b : Bit => decide (b = 1)) :=
      measurable_of_countable _
    exact hd.comp (hem.comp (hθ.add measurable_const))
  have hf : ∀ x, f x ∈ Set.range pat := by
    intro x
    obtain ⟨t, ht⟩ := om_circle_rep (θ x)
    refine ⟨t, ?_⟩
    funext u
    change decide (Int.fract (t + u.val) < (1 / 2 : ℝ)) =
      decide (e (θ x + (u.val : OmCircle)) = 1)
    rw [← ht]
    change decide (Int.fract (t + u.val) < (1 / 2 : ℝ)) =
      decide (e ((t + u.val : ℝ) : OmCircle) = 1)
    rw [he]
    by_cases h : Int.fract (t + u.val) < (1 / 2 : ℝ)
    · rw [if_pos h, decide_eq_true h] <;> decide
    · rw [if_neg h, decide_eq_false h] <;> decide
  let A := Set.range pat
  letI : Fintype A := Fintype.ofFinite A
  letI : Nonempty A := ⟨⟨pat 0, 0, rfl⟩⟩
  let F : Y → A := fun x => ⟨f x, hf x⟩
  have hFm : Measurable F := hfm.subtype_mk
  refine ⟨A, inferInstance, inferInstance, inferInstance, F, hFm, ?_, ?_⟩
  · intro x y hxy v hv
    let u : s := ⟨omAngle α v, Finset.mem_image_of_mem _ hv⟩
    have h := congrFun (congrArg Subtype.val hxy) u
    have hinj : ∀ a b : Bit, decide (a = 1) = decide (b = 1) → a = b := by
      decide
    exact hinj _ _ h
  · apply (shannonEntropy_le_log_card σ F
      (fun a => hFm (measurableSet_singleton a))).trans
    apply Real.log_le_log (by exact_mod_cast Fintype.card_pos)
    have hcard : Fintype.card A ≤ 2 * n + 1 := by
      have hs : s.card ≤ n := Finset.card_image_le.trans hn
      have hpat : (Set.range pat).ncard ≤ 2 * s.card + 1 :=
        om_half_circle_pattern_bound s
      have heq : Fintype.card A = (Set.range pat).ncard := by
        change Fintype.card A = (ENat.card A).toNat
        rw [ENat.card_eq_coe_fintype_card] <;> rfl
      rw [heq]
      omega
    exact_mod_cast hcard

private lemma om_circle_block_budget {k : ℕ}
    {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y]
    (S : Fin k → X ≃ₜ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hc : ∀ i j x, S i (S j x) = S j (S i x))
    (hp : ∀ j, MeasurePreserving (S j) μ μ)
    (σ : Measure Y) [IsProbabilityMeasure σ]
    (P : Y → X × OmCircle) (hP : Measurable P)
    (hfst : MeasurePreserving (fun y => (P y).1) σ μ)
    (α : Fin k → ℝ) (g : Fin k → X → Bit) (hg : ∀ j, Continuous (g j))
    (e : OmCircle → Bit)
    (he : ∀ t : ℝ, e (t : OmCircle) = if Int.fract t < (1 / 2 : ℝ) then 1 else 0)
    (C B : Finset (Lat k)) (n : ℕ) (hn : B.card ≤ n) :
    let T := fun j => (S j).toMeasurableEquiv
    omBudget σ (fun x y =>
      (∀ v ∈ B, ∀ u ∈ C, ∀ j,
        g j (actZ T u (actZ T v (P x).1)) =
        g j (actZ T u (actZ T v (P y).1))) ∧
      (∀ v ∈ B, e ((P x).2 + (omAngle α v : OmCircle)) =
        e ((P y).2 + (omAngle α v : OmCircle))))
      ((C.card : ℝ) * shannonEntropy μ (joinObs T B (fun x j => g j x)) +
        Real.log (2 * (n : ℝ) + 1)) := by
  classical
  let T : Fin k → X ≃ᵐ X := fun j => (S j).toMeasurableEquiv
  let f := joinObs T B (fun x j => g j x)
  have hf : Measurable f := by
    apply measurable_pi_lambda
    intro v
    apply measurable_pi_lambda
    intro j
    exact (hg j).measurable.comp (om_act_mp μ T hp v.val).measurable
  let R : Lat k → Y → Y → Prop := fun u x y =>
    ∀ v ∈ B, ∀ j, g j (actZ T u (actZ T v (P x).1)) =
      g j (actZ T u (actZ T v (P y).1))
  have hR : ∀ u, omBudget σ (R u) (shannonEntropy μ f) := by
    intro u
    let Q : Y → X := fun y => actZ T u (P y).1
    have hQ : MeasurePreserving Q σ μ := (om_act_mp μ T hp u).comp hfst
    refine ⟨B → Fin k → Bit, inferInstance, inferInstance, inferInstance,
      f ∘ Q, hf.comp hQ.measurable, ?_, ?_⟩
    · intro x y hxy v hv j
      have h := congrFun (congrFun hxy ⟨v, hv⟩) j
      change g j (actZ T v (actZ T u (P x).1)) =
        g j (actZ T v (actZ T u (P y).1)) at h
      rw [← om_act_add T hc, ← om_act_add T hc, add_comm v u] at h
      rw [← om_act_add T hc, ← om_act_add T hc]
      exact h
    · exact (om_entropy_pull σ μ Q hQ (f ∘ Q) f hf
        (Eventually.of_forall fun _ => rfl)).le
  have hbase := om_budget_finset σ C R (shannonEntropy μ f) hR
  have hangle := om_circle_pattern_budget σ (fun y => (P y).2)
    (measurable_snd.comp hP) α e he B n hn
  refine om_budget_pair hbase hangle ?_
  intro x y hxy hθ
  exact ⟨fun v hv u hu => hxy u hu v hv, hθ⟩

private lemma om_log_growth (n : ℕ → ℝ) (hn : Tendsto n atTop atTop) :
    Tendsto (fun p => Real.log (2 * n p + 1) / n p) atTop (𝓝 0) := by
  have hlarge : Tendsto (fun p => 2 * n p + 1) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hn
    filter_upwards [hn.eventually (eventually_ge_atTop 0)] with p hp
    linarith
  have hlog : Tendsto
      (fun p => Real.log (2 * n p + 1) / (2 * n p + 1)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun p => 1 / (2 * n p + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlarge
    have hz : Tendsto
        (fun p => Real.negMulLog (1 / (2 * n p + 1))) atTop
        (𝓝 (Real.negMulLog 0)) :=
      (Real.continuous_negMulLog.tendsto 0).comp hinv
    rw [show Real.negMulLog 0 = 0 by simp [Real.negMulLog]] at hz
    refine hz.congr' (Eventually.of_forall fun p => ?_)
    simp only [Real.negMulLog, one_div, Real.log_inv] <;> ring
  have hratio : Tendsto (fun p => (2 * n p + 1) / n p) atTop (𝓝 2) := by
    have hsmall : Tendsto (fun p => 1 / n p) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hn
    have h := (tendsto_const_nhds (x := (2 : ℝ))).add hsmall
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with p hp
    field_simp
  have h := hlog.mul hratio
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with p hp
  have hpos : 0 < 2 * n p + 1 := by positivity
  field_simp

set_option maxHeartbeats 1500000 in
private lemma om_circle_sparse {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (S : Fin k → X ≃ₜ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hc : ∀ i j x, S i (S j x) = S j (S i x))
    (hp : ∀ j, MeasurePreserving (S j) μ μ)
    (α : Fin k → ℝ) (g : Fin k → X → Bit) (hg : ∀ j, Continuous (g j))
    (hsmall : omFloorSmall μ (fun j => (S j).toMeasurableEquiv) g)
    (e : OmCircle → Bit)
    (he : ∀ t : ℝ, e (t : OmCircle) = if Int.fract t < (1 / 2 : ℝ) then 1 else 0)
    (r₁ r₂ : Counter k)
    (hπ : Measurable (omCircleCode m S α g e r₁ r₂)) :
    SparseDigitZeroEntropy k (omCircleLaw m S μ α g e r₁ r₂) := by
  classical
  let M := m * (k + 1)
  have hM : 1 ≤ M := Nat.mul_pos hm (Nat.succ_pos k)
  let T : Fin k → X ≃ᵐ X := fun j => (S j).toMeasurableEquiv
  let R : Fin k → (X × OmCircle) ≃ᵐ (X × OmCircle) :=
    fun j => (omRotation S α j).toMeasurableEquiv
  let Y := (X × OmCircle) × OmPhase k M
  let σ : Measure Y := omTowerMeasure k M (omCircleMeasure μ)
  haveI : IsProbabilityMeasure (omPhaseMeasure k M) := om_phase_prob hM
  haveI : IsProbabilityMeasure σ := by
    change IsProbabilityMeasure
      ((μ.prod (AddCircle.haarAddCircle (T := (1 : ℝ)))).prod (omPhaseMeasure k M))
    infer_instance
  let π : Y → BinField k := omCircleCode m S α g e r₁ r₂
  let ν := σ.map π
  have hmap : MeasurePreserving π σ ν := ⟨hπ, rfl⟩
  have hpr : MeasurePreserving (Prod.fst : X × OmCircle → X)
      (omCircleMeasure μ) μ := by
    refine ⟨measurable_fst, ?_⟩
    ext A hA
    rw [Measure.map_apply measurable_fst hA]
    have hpre : (Prod.fst : X × OmCircle → X) ⁻¹' A =
        A ×ˢ (Set.univ : Set OmCircle) := by
      ext p
      simp
    rw [hpre, omCircleMeasure, Measure.prod_prod]
    simp
  have hfst : MeasurePreserving (fun y : Y => y.1.1) σ μ :=
    hpr.comp (om_tower_projection hM (omCircleMeasure μ))
  obtain ⟨C, hC⟩ := om_tile_memory (m := m) S α g e r₁ r₂
  intro D hD
  let F := fun p => digitSumSet D p
  let n := fun p => ((F p).card : ℝ)
  have hn : Tendsto n atTop atTop := om_digit_card_growth (by omega) D hD
  let offset : OmPhase k M → Lat k := fun c i => ((c i).val : ℤ)
  let B := fun c p => floorDigitSet M (offset c) D p
  let H := fun c p => shannonEntropy μ
    (joinObs T (B c p) (fun x j => g j x))
  let cost := fun c p => (C.card : ℝ) * H c p + Real.log (2 * n p + 1)
  have hcost : ∀ c, Tendsto (fun p => cost c p / n p) atTop (𝓝 0) := by
    intro c
    have hs : Tendsto (fun p => H c p / n p) atTop (𝓝 0) :=
      hsmall M hM (offset c) D hD
    have h := ((tendsto_const_nhds (x := (C.card : ℝ))).mul hs).add
      (om_log_growth n hn)
    simpa only [cost, add_div, mul_div_assoc, mul_zero, zero_add] using h
  let phase : Y → OmPhase k M := Prod.snd
  let L := shannonEntropy σ phase
  let total := fun p => L + ∑ c : OmPhase k M, cost c p
  have htotal : Tendsto (fun p => total p / n p) atTop (𝓝 0) := by
    have hL : Tendsto (fun p => L / n p) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hn
    have hsum : Tendsto
        (fun p => ∑ c : OmPhase k M, cost c p / n p) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun c _ => hcost c)
    simpa only [total, add_div, Finset.sum_div, add_zero] using hL.add hsum
  let A := fun p => restrictField (F p)
  have hmA : ∀ p, Measurable (A p) := by
    intro p
    apply measurable_pi_lambda
    intro v
    exact measurable_pi_apply v.val
  have hb : ∀ p, shannonEntropy ν (A p) ≤ total p := by
    intro p
    let Q : OmPhase k M → Y → Y → Prop := fun c x y =>
      ∀ v ∈ B c p, ∀ r,
        omTile m (omCircleObs S α g e r₁ r₂) (actZ R v x.1) r =
        omTile m (omCircleObs S α g e r₁ r₂) (actZ R v y.1) r
    have hQ : ∀ c, omBudget σ (Q c) (cost c p) := by
      intro c
      have hcard : (B c p).card ≤ (F p).card := Finset.card_image_le
      have hbud := om_circle_block_budget S μ hc hp σ
        (Prod.fst : Y → X × OmCircle) measurable_fst hfst
        α g hg e he C (B c p) (F p).card hcard
      obtain ⟨Z, fZ, mZ, sZ, b, hbm, hbd, hbc⟩ := hbud
      refine ⟨Z, fZ, mZ, sZ, b, hbm, ?_, hbc⟩
      intro x y hxy v hv r
      obtain ⟨hbase, hθ⟩ := hbd x y hxy
      change omTile m (omCircleObs S α g e r₁ r₂)
          (actZ (fun j => (omRotation S α j).toMeasurableEquiv) v x.1) r =
        omTile m (omCircleObs S α g e r₁ r₂)
          (actZ (fun j => (omRotation S α j).toMeasurableEquiv) v y.1) r
      rw [om_rotation_act S α hc, om_rotation_act S α hc]
      exact hC _ _ (hbase v hv) (hθ v hv) r
    have hph := om_budget_obs σ phase measurable_snd L le_rfl
    have hall := om_budget_sum σ Finset.univ Q (fun c => cost c p) hQ
    have hfield : omBudget σ (fun x y => A p (π x) = A p (π y)) (total p) := by
      refine om_budget_pair hph hall ?_
      intro x y hxy hblocks
      change x.2 = y.2 at hxy
      funext v
      let u : Lat k := fun i => v.val i + ((x.2 i).val : ℤ)
      have hv : omQuot M u ∈ B x.2 p := by
        exact Finset.mem_image.mpr ⟨v.val, v.property, rfl⟩
      have heq := hblocks x.2 (Finset.mem_univ _) (omQuot M u) hv
        (fun i => (u i % (M : ℤ)).toNat)
      change π x v.val = π y v.val
      unfold π omCircleCode omPackedCode omTowerCode
      rw [← hxy]
      exact heq
    have hle := om_budget_bound hfield (A p ∘ π)
      ((hmA p).comp hπ) (fun _ _ h => h)
    have heq := om_entropy_pull σ ν π hmap (A p ∘ π)
      (A p) (hmA p) (Eventually.of_forall fun _ => rfl)
    exact heq ▸ hle
  haveI : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    unfold ν
    rw [Measure.map_apply hπ MeasurableSet.univ, Set.preimage_univ, measure_univ]
  change Tendsto (fun p => shannonEntropy ν (A p) / n p) atTop (𝓝 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := (0 : ℝ))) htotal
  · intro p
    exact div_nonneg (shannonEntropy_nonneg ν (A p)) (Nat.cast_nonneg _)
  · intro p
    exact div_le_div_of_nonneg_right (hb p) (Nat.cast_nonneg _)

private lemma om_period_propagates {k : ℕ}
    (K : Set (BinField k)) (ν : Measure (BinField k))
    (hstrict : IsStrictlyErgodicSubshift k K ν)
    (w : BinField k) (hw : w ∈ K) (v : Lat k) (hv : shift v w = w) :
    ∀ z ∈ K, shift v z = z := by
  let F : Set (BinField k) := K ∩ {z | shift v z = z}
  have hcont : Continuous (shift v) :=
    continuous_pi fun i => continuous_apply (i + v)
  have hclosed : IsClosed F :=
    hstrict.1.1.inter (isClosed_eq hcont continuous_id)
  have hcomm : ∀ a b : Lat k, ∀ z : BinField k,
      shift a (shift b z) = shift b (shift a z) := by
    intro a b z
    funext i
    change z (i + a + b) = z (i + b + a)
    rw [add_right_comm]
  have hinv : ∀ a : Lat k, shift a '' F = F := by
    intro a
    apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨?_, ?_⟩
      · have hmem : shift a z ∈ shift a '' K := ⟨z, hz.1, rfl⟩
        rwa [hstrict.1.2.2 a] at hmem
      · change shift v (shift a z) = shift a z
        rw [hcomm, show shift v z = z from hz.2]
    · intro z hz
      have hmem : z ∈ shift a '' K := by
        rw [hstrict.1.2.2 a]
        exact hz.1
      obtain ⟨y, hy, rfl⟩ := hmem
      refine ⟨y, ⟨hy, ?_⟩, rfl⟩
      have he : shift a (shift v y) = shift a y := by
        rw [hcomm]
        exact hz.2
      funext i
      have hi := congrFun he (i - a)
      change shift v y (i - a + a) = y (i - a + a) at hi
      simpa using hi
  have heq : F = K :=
    hstrict.2.1 F hclosed ⟨w, hw, hv⟩ Set.inter_subset_left hinv
  intro z hz
  have hz' : z ∈ F := by rwa [heq]
  exact hz'.2

private lemma om_period_multiple {k : ℕ} (w : BinField k) (v : Lat k)
    (hv : shift v w = w) (n : ℕ) (u : Lat k) :
    w (u + (fun i => (n : ℤ) * v i)) = w u := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    exact congrArg w (add_zero u)
  | succ n ih =>
    have he : (fun i => ((n + 1 : ℕ) : ℤ) * v i) =
        (fun i => (n : ℤ) * v i) + v := by
      funext i
      simp [add_mul]
    rw [he, ← add_assoc]
    exact (congrFun hv _).trans ih

private lemma om_angle_double_nonint {k : ℕ} (α : Fin k → ℝ)
    (hα : LinearIndependent ℚ (Fin.cons (1 : ℝ) α))
    (v : Lat k) (hv : v ≠ 0) (n : ℤ) :
    2 * omAngle α v ≠ (n : ℝ) := by
  intro he
  let c : Fin (k + 1) → ℚ :=
    Fin.cons (-(n : ℚ)) (fun i => 2 * (v i : ℚ))
  let β : Fin (k + 1) → ℝ := Fin.cons (1 : ℝ) α
  have hsum : (∑ i, c i • β i) = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [c, β, Fin.cons_zero, Fin.cons_succ, Rat.smul_def,
      Rat.cast_neg, Rat.cast_intCast, Rat.cast_mul, Rat.cast_ofNat, mul_one]
    have hmul : (∑ i, 2 * (v i : ℝ) * α i) = 2 * omAngle α v := by
      unfold omAngle
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hmul, he, neg_add_cancel]
  have hz : ∀ i, c i = 0 := Fintype.linearIndependent_iff.mp hα c hsum
  apply hv
  funext i
  have hi := hz i.succ
  simp only [c, Fin.cons_succ] at hi
  have hvi : (v i : ℚ) = 0 :=
    (mul_eq_zero.mp hi).resolve_left (by norm_num)
  exact_mod_cast hvi

private lemma om_circle_interval_hit
    (P : OmCircle → Prop)
    (hP : ∀ᵐ θ ∂(AddCircle.haarAddCircle (T := (1 : ℝ))), P θ)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ t : ℝ, a < t ∧ t < b ∧ P (t : OmCircle) := by
  let q : ℝ → OmCircle := fun t => (t : OmCircle)
  let A := q '' Set.Icc 0 a
  let B := q '' Set.Icc b 1
  let U := (A ∪ B)ᶜ
  have hA : IsClosed A := om_circle_closed_arc _ _
  have hB : IsClosed B := om_circle_closed_arc _ _
  have hU : IsOpen U := (hA.union hB).isOpen_compl
  let t := (a + b) / 2
  have ht : 0 < t := by unfold t; linarith
  have ht' : t < 1 := by unfold t; linarith
  have hat : a < t := by unfold t; linarith
  have htb : t < b := by unfold t; linarith
  have hmem : q t ∈ U := by
    rintro (⟨x, hx, hxt⟩ | ⟨x, hx, hxt⟩)
    · have he : x = t :=
        om_circle_inj hx.1 (by linarith [hx.2]) ht.le ht' hxt
      linarith [hx.2]
    · rcases hx.2.eq_or_lt with h | h
      · subst x
        have h1 : q 1 = q 0 := by
          change ((1 : ℝ) : OmCircle) = (0 : OmCircle)
          simpa using om_circle_int 1
        have he : (0 : ℝ) = t :=
          om_circle_inj le_rfl (by norm_num) ht.le ht' (h1.symm.trans hxt)
        linarith
      · have he : x = t :=
          om_circle_inj (by linarith [hx.1]) h ht.le ht' hxt
        linarith [hx.1]
  let ν := AddCircle.haarAddCircle (T := (1 : ℝ))
  have hpos : 0 < ν U := hU.measure_pos ν ⟨q t, hmem⟩
  have hex : ∃ θ ∈ U, P θ := by
    by_contra! h
    have hsub : U ⊆ {θ | ¬ P θ} := fun θ hθ => h θ hθ
    exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hP))
  obtain ⟨θ, hθ, hθ'⟩ := hex
  obtain ⟨x, hx, hx', rfl⟩ := om_circle_unit_rep θ
  refine ⟨x, ?_, ?_, hθ'⟩
  · by_contra! h
    exact hθ (Or.inl ⟨x, ⟨hx, h⟩, rfl⟩)
  · by_contra! h
    exact hθ (Or.inr ⟨x, ⟨h, hx'.le⟩, rfl⟩)

private lemma om_half_translation_nonconstant
    (e : OmCircle → Bit)
    (he : ∀ t : ℝ, e (t : OmCircle) = if Int.fract t < (1 / 2 : ℝ) then 1 else 0)
    (s : ℝ) (hs : ∀ n : ℤ, 2 * s ≠ (n : ℝ))
    (a b : Bit) :
    ¬ ∀ᵐ θ ∂(AddCircle.haarAddCircle (T := (1 : ℝ))),
      a + e θ = b + e (θ + (s : OmCircle)) := by
  intro h
  let d := Int.fract s
  have hd0 : 0 ≤ d := Int.fract_nonneg _
  have hd1 : d < 1 := Int.fract_lt_one _
  have hsd : s = d + (⌊s⌋ : ℝ) := by
    unfold d Int.fract
    ring
  have hdp : 0 < d := by
    apply lt_of_le_of_ne hd0
    intro hz
    apply hs (2 * ⌊s⌋)
    push_cast
    linarith
  have hdh : d ≠ 1 / 2 := by
    intro hz
    apply hs (2 * ⌊s⌋ + 1)
    push_cast
    linarith
  let P : OmCircle → Prop := fun θ =>
    a + e θ = b + e (θ + (s : OmCircle))
  have hread : ∀ t : ℝ, 0 ≤ t → t < 1 / 2 → P (t : OmCircle) →
      a + 1 = b + e ((t + d : ℝ) : OmCircle) := by
    intro t ht ht' hP
    have hfirst : e (t : OmCircle) = 1 := by
      rw [he, Int.fract_eq_self.mpr ⟨ht, by linarith⟩, if_pos ht']
    have hshift : ((t + d : ℝ) : OmCircle) =
        (t : OmCircle) + (s : OmCircle) := by
      change (t : OmCircle) + ((Int.fract s : ℝ) : OmCircle) = _
      rw [om_circle_fract]
    rw [hshift, ← hfirst]
    exact hP
  have hlow : ∀ t : ℝ, 0 ≤ t → t < 1 / 2 → e (t : OmCircle) = 1 := by
    intro t ht ht'
    rw [he, Int.fract_eq_self.mpr ⟨ht, by linarith⟩, if_pos ht']
  have hhigh : ∀ t : ℝ, 1 / 2 ≤ t → t < 1 → e (t : OmCircle) = 0 := by
    intro t ht ht'
    rw [he, Int.fract_eq_self.mpr ⟨by linarith, ht'⟩, if_neg (not_lt.mpr ht)]
  have hcontra : a + 1 = b + 1 → a + 1 = b + 0 → False := by
    intro h1 h0
    have hne : (1 : Bit) ≠ 0 := by decide
    exact hne (add_left_cancel (h1.symm.trans h0))
  rcases lt_or_gt_of_ne hdh with hd | hd
  · obtain ⟨x, hx, hx', hxP⟩ :=
      om_circle_interval_hit P h 0 (1 / 2 - d) le_rfl (by linarith) (by linarith)
    obtain ⟨y, hy, hy', hyP⟩ :=
      om_circle_interval_hit P h (1 / 2 - d) (1 / 2)
        (by linarith) (by linarith) (by norm_num)
    have h₁ := hread x hx.le (by linarith) hxP
    have h₂ := hread y (by linarith) hy' hyP
    rw [hlow (x + d) (by linarith) (by linarith)] at h₁
    rw [hhigh (y + d) (by linarith) (by linarith)] at h₂
    exact hcontra h₁ h₂
  · obtain ⟨x, hx, hx', hxP⟩ :=
      om_circle_interval_hit P h 0 (1 - d) le_rfl (by linarith) (by linarith)
    obtain ⟨y, hy, hy', hyP⟩ :=
      om_circle_interval_hit P h (1 - d) (1 / 2)
        (by linarith) (by linarith) (by norm_num)
    have h₁ := hread x hx.le (by linarith) hxP
    have h₂ := hread y (by linarith) hy' hyP
    rw [hhigh (x + d) (by linarith) (by linarith)] at h₁
    have hwrap : ((y + d : ℝ) : OmCircle) =
        ((y + d - 1 : ℝ) : OmCircle) := by
      have hz : ((1 : ℝ) : OmCircle) = 0 := by simpa using om_circle_int 1
      change ((y + d : ℝ) : OmCircle) =
        ((y + d : ℝ) : OmCircle) - ((1 : ℝ) : OmCircle)
      rw [hz, sub_zero]
    rw [hwrap, hlow (y + d - 1) (by linarith) (by linarith)] at h₂
    exact hcontra h₂ h₁

set_option maxHeartbeats 1000000 in
private lemma om_circle_free {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (S : Fin k → X ≃ₜ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hc : ∀ i j x, S i (S j x) = S j (S i x))
    (hp : ∀ j, MeasurePreserving (S j) μ μ)
    (α : Fin k → ℝ) (hα : LinearIndependent ℚ (Fin.cons (1 : ℝ) α))
    (g : Fin k → X → Bit) (hg : ∀ j, Continuous (g j))
    (e : OmCircle → Bit)
    (he : ∀ t : ℝ, e (t : OmCircle) = if Int.fract t < (1 / 2 : ℝ) then 1 else 0)
    (r₁ r₂ : Counter k) (hr : r₁ ≠ r₂)
    (hr₁ : r₁ ≠ resVec k 2) (hr₂ : r₂ ≠ resVec k 2)
    (hs₁ : (∑ j : Fin k, (r₁ j).1) = 2)
    (hs₂ : (∑ j : Fin k, (r₂ j).1) = 2)
    (hπ : Measurable (omCircleCode m S α g e r₁ r₂))
    (K : Set (BinField k))
    (hstrict : IsStrictlyErgodicSubshift k K (omCircleLaw m S μ α g e r₁ r₂)) :
    IsFreeSubshift k K := by
  classical
  intro w hw v hv
  by_contra hne
  let M := m * (k + 1)
  have hM : 1 ≤ M := Nat.mul_pos hm (Nat.succ_pos k)
  let T : Fin k → X ≃ᵐ X := fun j => (S j).toMeasurableEquiv
  let R : Fin k → (X × OmCircle) ≃ᵐ (X × OmCircle) :=
    fun j => (omRotation S α j).toMeasurableEquiv
  let b := omCircleObs S α g e r₁ r₂
  let π := omCircleCode m S α g e r₁ r₂
  let σ := omTowerMeasure k M (omCircleMeasure μ)
  let ν := omCircleLaw m S μ α g e r₁ r₂
  have hper : ∀ z ∈ K, shift v z = z :=
    om_period_propagates K ν hstrict w hw v hv
  have hK : ∀ᵐ z ∂ν, z ∈ K := by
    exact ae_iff.mpr hstrict.2.2.2.1
  have hmap : MeasurePreserving π σ ν := ⟨hπ, rfl⟩
  have hab : ∀ᵐ p ∂σ, shift v (π p) = π p := by
    filter_upwards [hmap.quasiMeasurePreserving.ae hK] with p hp'
    exact hper _ hp'
  let c : OmPhase k M := omOrigin hM
  have hzero : ∀ᵐ p ∂(omCircleMeasure μ), shift v (π (p, c)) = π (p, c) :=
    om_zero_phase_ae hM (omCircleMeasure μ) c
      (fun z => shift v (π z) = π z) hab
  have hread : ∀ᵐ p ∂(omCircleMeasure μ),
      b (p, r₁) = b (actZ R v p, r₁) := by
    filter_upwards [hzero] with p hp'
    have hmult := om_period_multiple (π (p, c)) v hp' M
      (omPackedSite m r₁ 0)
    have hsite : omPackedSite m r₁ 0 + (fun i => (M : ℤ) * v i) =
        omPackedSite m r₁ v := by
      funext i
      simp [omPackedSite, M]
    rw [hsite] at hmult
    have h₁ : π (p, c) (omPackedSite m r₁ 0) = b (p, r₁) := by
      have h := om_packed_read hm R b p r₁ 0
      rw [om_act_zero] at h
      exact h
    have h₂ : π (p, c) (omPackedSite m r₁ v) =
        b (actZ R v p, r₁) :=
      om_packed_read hm R b p r₁ v
    exact h₁.symm.trans (hmult.symm.trans h₂)
  obtain ⟨C, hC⟩ := om_carry_memory S α g
  let f : Fin k → X × OmCircle → Bit := fun j p => g j p.1
  let a : X → Bit := fun x => carryObs R f ((x, 0), r₁)
  have ha : ∀ p : X × OmCircle, b (p, r₁) = a p.1 + e p.2 := by
    intro p
    have hc' : carryObs R f (p, r₁) = a p.1 :=
      hC p (p.1, 0) (fun _ _ _ => rfl) r₁
    change carryObs R f (p, r₁) +
      (if r₁ = r₁ ∨ r₁ = r₂ then e p.2 else 0) = _
    rw [hc', if_pos (Or.inl rfl)]
  have heq : ∀ᵐ p ∂(omCircleMeasure μ),
      a p.1 + e p.2 = a (actZ T v p.1) +
        e (p.2 + (omAngle α v : OmCircle)) := by
    filter_upwards [hread] with p h
    rw [ha, ha] at h
    have hrot : actZ R v p =
        (actZ T v p.1, p.2 + (omAngle α v : OmCircle)) :=
      om_rotation_act S α hc v p
    rw [hrot] at h
    exact h
  unfold omCircleMeasure at heq
  have hslices := Measure.ae_ae_of_ae_prod heq
  obtain ⟨x, hx⟩ := hslices.exists
  exact om_half_translation_nonconstant e he (omAngle α v)
    (om_angle_double_nonint α hα v hne) (a x) (a (actZ T v x)) hx

private lemma om_circle_projection {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (Prod.fst : X × OmCircle → X) (omCircleMeasure μ) μ := by
  refine ⟨measurable_fst, ?_⟩
  ext A hA
  rw [Measure.map_apply measurable_fst hA]
  have he : (Prod.fst : X × OmCircle → X) ⁻¹' A =
      A ×ˢ (Set.univ : Set OmCircle) := by
    ext p
    simp
  rw [he, omCircleMeasure, Measure.prod_prod]
  simp

private lemma om_strict_stationary {k : ℕ} {K : Set (BinField k)}
    {ν : Measure (BinField k)} (h : IsStrictlyErgodicSubshift k K ν) :
    IsStationary k ν := by
  unfold IsStrictlyErgodicSubshift at h
  grind [IsErgodicShift]

set_option maxHeartbeats 1000000 in
private lemma om_finish_model {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (S : Fin k → X ≃ₜ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hc : ∀ i j x, S i (S j x) = S j (S i x))
    (hp : ∀ j, MeasurePreserving (S j) μ μ)
    (hs : ∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U)
    (hu : ∀ ν : Measure X, IsProbabilityMeasure ν →
      (∀ j, MeasurePreserving (S j) ν ν) → ν = μ)
    (g : Fin k → X → Bit) (hg : ∀ j, Continuous (g j))
    (hf : ¬ ConvergesAE μ (multiAvg (fun j => (S j).toMeasurableEquiv)
      (fun j x => bitSign (g j x))))
    (hsmall : omFloorSmall μ (fun j => (S j).toMeasurableEquiv) g) :
    ∃ (K : Set (BinField k)) (ν : Measure (BinField k)),
      IsStrictlyErgodicSubshift k K ν ∧
      IsFreeSubshift k K ∧
      ZeroTopoEntropy k K ∧
      ZeroLatticeEntropy k ν ∧
      SparseDigitZeroEntropy k ν ∧
      SupportedOnSublattice k m ν ∧
      ¬ ConvergesAE ν (simplexAvg k) := by
  have hk' : 1 ≤ k := by omega
  have hM : 1 ≤ m * (k + 1) := Nat.mul_pos hm (Nat.succ_pos k)
  obtain ⟨α, hα, hcR, hpR, hsR, huR⟩ :=
    exists_strictly_ergodic_circle_extension hk' S μ hc hp hs hu
  let T := omRotation S α
  let ρ := omCircleMeasure μ
  haveI : IsProbabilityMeasure ρ := by
    unfold ρ omCircleMeasure
    infer_instance
  have hfailR := om_factor_failure ρ μ
    (fun j => (T j).toMeasurableEquiv)
    (fun j => (S j).toMeasurableEquiv)
    hpR Prod.fst (om_circle_projection μ)
    (fun _ => Eventually.of_forall fun _ => rfl)
    g (fun j => (hg j).measurable) hf
  obtain ⟨r₁, r₂, hr, hr₁, hr₂, hsum₁, hsum₂⟩ :=
    exists_two_unused_sum_two_residues hk
  obtain ⟨e, he, hbm, hbc⟩ :=
    om_half_circle_tile (m := m) S μ α g hg r₁ r₂
  obtain ⟨R, hprob, hcomm, hmp, hsupp, huniq, hcode⟩ :=
    om_tower_system hM T ρ hcR hpR hsR huR
  let σ := omTowerMeasure k (m * (k + 1)) ρ
  haveI : IsProbabilityMeasure σ := hprob
  let b := omCircleObs S α g e r₁ r₂
  let π := omCircleCode m S α g e r₁ r₂
  obtain ⟨hπm, hπe, hπc⟩ := hcode (omTile m b) hbm hbc
  let ν := omCircleLaw m S μ α g e r₁ r₂
  let K : Set (BinField k) :=
    {w | ∀ U : Set (BinField k), IsOpen U → w ∈ U → 0 < ν U}
  have hpush : IsStrictlyErgodicSubshift k K ν ∧
      (ZeroLatticeEntropy k ν → ZeroTopoEntropy k K) :=
    strictlyErgodic_push_of_ae_continuous hk' R σ hcomm hmp hsupp huniq
      π hπm hπe hπc
  have hsp : SparseDigitZeroEntropy k ν :=
    om_circle_sparse hk hm S μ hc hp α g hg hsmall e he r₁ r₂ hπm
  have hz : ZeroLatticeEntropy k ν :=
    zeroLatticeEntropy_of_sparseDigitZeroEntropy hk'
      (om_strict_stationary hpush.1) hsp
  have hfree : IsFreeSubshift k K :=
    om_circle_free hk hm S μ hc hp α hα g hg e he r₁ r₂
      hr hr₁ hr₂ hsum₁ hsum₂ hπm K hpush.1
  have hsub : SupportedOnSublattice k m ν :=
    om_packed_support hm ρ (fun j => (T j).toMeasurableEquiv) b hπm
  have hbad : ¬ ConvergesAE ν (simplexAvg k) :=
    om_packed_failure hk hm ρ (fun j => (T j).toMeasurableEquiv)
      hcR hpR (fun j p => g j p.1) (fun p => e p.2)
      r₁ r₂ hr hr₁ hr₂ hsum₁ hsum₂ hfailR hπm
  exact ⟨K, ν, hpush.1, hfree, hpush.2 hz, hz, hsp, hsub, hbad⟩

/-- Main witness construction for Theorem 5.1 (Section 5):
for `k ≥ 2` and `m ≥ 1`, assuming `¬ Pk k` together with `MaximalInequalityL2`,
`ErgodicDecomposition k`, `FrejHuczekWeissModel k`, and `BirkhoffL1Bound`,
there exists a free strictly ergodic binary subshift `(K, ν)` of zero topological entropy
satisfying `ZeroLatticeEntropy k ν`, `SparseDigitZeroEntropy k ν`, `SupportedOnSublattice k m ν`,
and `¬ ConvergesAE ν (simplexAvg k)`. -/
theorem exists_strictly_ergodic_binary_witness {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hmax : MaximalInequalityL2) (hdec : ErgodicDecomposition k)
    (hfhw : FrejHuczekWeissModel k) (hbirk : BirkhoffL1Bound)
    (hfail : ¬ Pk k) :
    ∃ (K : Set (BinField k)) (ν : Measure (BinField k)),
      IsStrictlyErgodicSubshift k K ν ∧
      IsFreeSubshift k K ∧
      ZeroTopoEntropy k K ∧
      ZeroLatticeEntropy k ν ∧
      SparseDigitZeroEntropy k ν ∧
      SupportedOnSublattice k m ν ∧
      ¬ ConvergesAE ν (simplexAvg k) := by
  obtain ⟨sys, a, ha, herg, hf, hs⟩ :=
    exists_sparse_sign_witness (k := k) (by omega) hmax hdec hfail
  obtain ⟨μ₀, hprob₀, hmp₀, herg₀, hf₀, hs₀⟩ :=
    om_symbolic_law sys a ha herg hf hs
  obtain ⟨X, tX, cX, sX, bX, dX, mX, BX, S, μ, hprob, g,
      hc, hp, hsupp, hu, hg, hfg, hsg⟩ :=
    om_strict_sign_model hfhw hbirk μ₀ hmp₀ herg₀ hf₀ hs₀
  exact om_finish_model hk hm S μ hc hp hsupp hu g hg hfg hsg

end SimplexParity
end
