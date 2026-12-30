-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.MartingaleCancel
public import Simplex.EntropyCore
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory Finset BigOperators
namespace SimplexParity

/-- Standard textbook one-map `L²` ergodic maximal inequality (Hopf / Wiener / Birkhoff):
for any probability-preserving automorphism `T`, measurable stopping length `N ≥ 1`, and
bounded measurable `g : X → ℝ`, the `L²` norm of the stopped Cesàro average is at most `2 ‖g‖_{L²}`. -/
def MaximalInequalityL2 : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X), MeasurePreserving T μ μ →
    ∀ (N : X → ℕ), Measurable N → (∀ x, 1 ≤ N x) →
    ∀ (g : X → ℝ), BoundedMeasurable g →
      ∫ x, ((1 / (N x : ℝ)) * ∑ n ∈ Finset.Icc 1 (N x), g (T^[n] x)) ^ 2 ∂μ ≤
        4 * ∫ x, (g x) ^ 2 ∂μ

/-- Product of two commuting measurable equivalences on `X × Ω`. -/
def prodEquiv {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (R : Fin k → Ω ≃ᵐ Ω) (j : Fin k) : (X × Ω) ≃ᵐ (X × Ω) :=
  (S j).prodCongr (R j)

private lemma ns_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {u : X → ℝ} {M : ℝ}
    (hu : Measurable u) (hb : ∀ x, |u x| ≤ M) :
    Integrable u μ := by
  refine (integrable_const M).mono' hu.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x

private lemma ns_bm_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {u : X → ℝ}
    (hu : BoundedMeasurable u) : Integrable u μ := by
  obtain ⟨hm, M, hb⟩ := hu
  exact ns_integrable hm hb

private lemma ns_meas_sum {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i)) :
    Measurable (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu i).add ih

private lemma ns_meas_prod {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i)) :
    Measurable (fun x => ∏ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hu i).mul ih

private lemma ns_abs_prod {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ s, |u i| ≤ 1) : |∏ i ∈ s, u i| ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, abs_mul]
    exact mul_le_one₀ (hu i (Finset.mem_insert_self _ _)) (abs_nonneg _)
      (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

private lemma ns_abs_avg (u : ℕ → ℝ) (N : ℕ) {M : ℝ}
    (hM : 0 ≤ M) (hu : ∀ n, |u n| ≤ M) :
    |(1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, u n| ≤ M := by
  by_cases hN : N = 0
  · simpa [hN] using hM
  have hp : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (N : ℝ))]
  calc
    _ ≤ (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, M := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun n _ => hu n)
    _ = M := by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
        Nat.add_sub_cancel]
      field_simp

private lemma ns_multi_meas {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (f : Fin k → X → ℝ)
    (hf : ∀ j, Measurable (f j)) (N : ℕ) :
    Measurable (multiAvg S f N) := by
  unfold multiAvg
  apply Measurable.mul measurable_const
  apply ns_meas_sum
  intro n
  apply ns_meas_prod
  intro j
  exact (hf j).comp ((S j).measurable.iterate n)

private lemma ns_multi_bound {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (f : Fin k → X → ℝ)
    (hf : ∀ j x, |f j x| ≤ 1) (N : ℕ) (x : X) :
    |multiAvg S f N x| ≤ 1 := by
  apply ns_abs_avg _ _ zero_le_one
  intro n
  exact ns_abs_prod _ _ fun j _ => hf j _

private lemma ns_diagonal_set {X : Type*} [MeasurableSpace X]
    {N : X → ℕ} (hN : Measurable N) (P : ℕ → X → Prop)
    (hP : ∀ n, MeasurableSet {x | P n x}) :
    MeasurableSet {x | P (N x) x} := by
  have he : {x | P (N x) x} =
      ⋃ n : ℕ, (N ⁻¹' {n}) ∩ {x | P n x} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨N x, rfl, hx⟩
    · rintro ⟨n, hn, hx⟩
      rwa [hn]
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    (hN (measurableSet_singleton n)).inter (hP n)

private lemma ns_diagonal {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {N : X → ℕ} (hN : Measurable N) {u : ℕ → X → Y}
    (hu : ∀ n, Measurable (u n)) :
    Measurable (fun x => u (N x) x) := by
  intro s hs
  exact ns_diagonal_set hN (fun n x => u n x ∈ s) fun n => hu n hs

private lemma ns_nat_pick {X : Type*} [MeasurableSpace X]
    (P : ℕ → X → Prop) (hP : ∀ n, MeasurableSet {x | P n x})
    (hex : ∀ x, ∃ n, P n x) :
    ∃ N : X → ℕ, Measurable N ∧ ∀ x, P (N x) x := by
  classical
  let N : X → ℕ := fun x => Nat.find (hex x)
  have hspec : ∀ x, P (N x) x := fun x => Nat.find_spec (hex x)
  refine ⟨N, ?_, hspec⟩
  have hfib : ∀ n : ℕ, MeasurableSet {x | N x = n} := by
    intro n
    have he : {x | N x = n} =
        {x | P n x} ∩ (⋂ m : ℕ, {x | ¬ (m < n ∧ P m x)}) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · intro hx
        subst n
        refine ⟨hspec x, ?_⟩
        rintro m ⟨hm, hp⟩
        exact Nat.find_min (hex x) hm hp
      · rintro ⟨hp, hmin⟩
        apply le_antisymm
        · exact Nat.find_min' (hex x) hp
        · exact le_of_not_gt fun h => hmin (N x) ⟨h, hspec x⟩
    rw [he]
    apply (hP n).inter
    apply MeasurableSet.iInter
    intro m
    by_cases h : m < n
    · simp only [h, true_and]
      exact (hP m).compl
    · simp [h]
  intro s _
  have he : N ⁻¹' s = ⋃ n : ℕ, {x | N x = n ∧ n ∈ s} := by
    ext x
    simp
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  by_cases hn : n ∈ s
  · simpa only [hn, and_true] using hfib n
  · simp [hn]

private def ns_osc {X : Type*} (u : ℕ → X → ℝ) (m : ℕ) : Set X :=
  {x | ∀ l : ℕ, ∃ a b : ℕ, max 1 l ≤ a ∧ max 1 l ≤ b ∧
    1 / ((m : ℝ) + 1) < u b x - u a x}

private lemma ns_osc_meas {X : Type*} [MeasurableSpace X]
    {u : ℕ → X → ℝ} (hu : ∀ n, Measurable (u n)) (m : ℕ) :
    MeasurableSet (ns_osc u m) := by
  unfold ns_osc
  simp only [Set.setOf_forall, Set.setOf_exists]
  apply MeasurableSet.iInter
  intro l
  apply MeasurableSet.iUnion
  intro a
  apply MeasurableSet.iUnion
  intro b
  by_cases ha : max 1 l ≤ a
  · by_cases hb : max 1 l ≤ b
    · simp only [ha, hb, true_and]
      exact measurableSet_lt measurable_const ((hu b).sub (hu a))
    · simp [hb]
  · simp [ha]

private lemma ns_converges_of_no_osc {X : Type*} (u : ℕ → X → ℝ)
    (x : X) (hx : ∀ m, x ∉ ns_osc u m) :
    ∃ L : ℝ, Tendsto (fun n => u n x) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  have h : ¬ ∀ l : ℕ, ∃ a b : ℕ, max 1 l ≤ a ∧ max 1 l ≤ b ∧
      1 / ((m : ℝ) + 1) < u b x - u a x := hx m
  obtain ⟨l, hl⟩ := not_forall.mp h
  refine ⟨max 1 l, ?_⟩
  intro a ha b hb
  rw [Real.dist_eq, abs_lt]
  have hab : u a x - u b x ≤ 1 / ((m : ℝ) + 1) :=
    le_of_not_gt fun h' => hl ⟨b, a, hb, ha, h'⟩
  have hba : u b x - u a x ≤ 1 / ((m : ℝ) + 1) :=
    le_of_not_gt fun h' => hl ⟨a, b, ha, hb, h'⟩
  exact ⟨by linarith, hab.trans_lt hm⟩

private lemma ns_positive_osc {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (u : ℕ → X → ℝ) (hfail : ¬ ConvergesAE μ u) :
    ∃ m : ℕ, μ (ns_osc u m) ≠ 0 := by
  by_contra h
  have hz : ∀ m, μ (ns_osc u m) = 0 := by
    intro m
    exact not_ne_iff.mp fun hm => h ⟨m, hm⟩
  have he : ∀ᵐ x ∂μ, ∀ m, x ∉ ns_osc u m := by
    rw [ae_all_iff]
    intro m
    rw [ae_iff]
    simpa using hz m
  apply hfail
  exact he.mono fun x hx => ns_converges_of_no_osc u x hx

private lemma ns_pick_pair {X : Type*} [MeasurableSpace X]
    {u : ℕ → X → ℝ} (hu : ∀ n, Measurable (u n)) (m l : ℕ) :
    ∃ a b : X → ℕ, Measurable a ∧ Measurable b ∧
      (∀ x, max 1 l ≤ a x) ∧ (∀ x, max 1 l ≤ b x) ∧
      ∀ x ∈ ns_osc u m, 1 / ((m : ℝ) + 1) < u (b x) x - u (a x) x := by
  classical
  let E := ns_osc u m
  have hE : MeasurableSet E := ns_osc_meas hu m
  let P : ℕ → ℕ → X → Prop := fun a b x =>
    max 1 l ≤ a ∧ max 1 l ≤ b ∧
      (x ∈ E → 1 / ((m : ℝ) + 1) < u b x - u a x)
  have hP : ∀ a b, MeasurableSet {x | P a b x} := by
    intro a b
    by_cases ha : max 1 l ≤ a
    · by_cases hb : max 1 l ≤ b
      · have he : {x | P a b x} =
            Eᶜ ∪ {x | 1 / ((m : ℝ) + 1) < u b x - u a x} := by
          ext x
          simp only [P, ha, hb, true_and, Set.mem_setOf_eq, Set.mem_union,
            Set.mem_compl_iff, imp_iff_not_or]
        rw [he]
        exact hE.compl.union (measurableSet_lt measurable_const ((hu b).sub (hu a)))
      · have he : {x | P a b x} = ∅ := by
          ext x
          simp only [P, Set.mem_setOf_eq, hb, false_and, and_false,
            Set.notMem_empty]
        rw [he]
        exact MeasurableSet.empty
    · have he : {x | P a b x} = ∅ := by
        ext x
        simp only [P, Set.mem_setOf_eq, ha, false_and, Set.notMem_empty]
      rw [he]
      exact MeasurableSet.empty
  have hex : ∀ x, ∃ a b, P a b x := by
    intro x
    by_cases hx : x ∈ E
    · obtain ⟨a, b, ha, hb, hd⟩ := hx l
      exact ⟨a, b, ha, hb, fun _ => hd⟩
    · exact ⟨max 1 l, max 1 l, le_rfl, le_rfl, fun h => (hx h).elim⟩
  obtain ⟨a, ha, hax⟩ := ns_nat_pick (fun a x => ∃ b, P a b x)
    (fun a => by
      rw [Set.setOf_exists]
      exact MeasurableSet.iUnion (hP a)) hex
  obtain ⟨b, hb, hbx⟩ := ns_nat_pick (fun b x => P (a x) b x)
    (fun b => ns_diagonal_set ha (fun n x => P n b x) (fun n => hP n b)) hax
  exact ⟨a, b, ha, hb, fun x => (hbx x).1, fun x => (hbx x).2.1,
    fun x hx => (hbx x).2.2 hx⟩

/-- Measurable witness lengths and signs for failure of a.e. convergence (Section 3.1):
if `multiAvg sys.S f` (`|f_j| ≤ 1`) fails `ConvergesAE`, then there exist `η > 0`,
measurable `a b : ℕ → sys.X → ℕ` with `max 1 l ≤ a l x`, `max 1 l ≤ b l x`, and
measurable `σ : ℕ → sys.X → ℝ` with `|σ l x| ≤ 1` such that for all `l`,
`η ≤ ∫ x, σ l x * (multiAvg sys.S f (b l x) x - multiAvg sys.S f (a l x) x) ∂sys.μ`. -/
theorem exists_witness_lengths_signs {k : ℕ} (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (hfm : ∀ j, Measurable (f j)) (hfbd : ∀ j x, |f j x| ≤ 1)
    (hfail : ¬ ConvergesAE sys.μ (multiAvg sys.S f)) :
    ∃ (η : ℝ) (a b : ℕ → sys.X → ℕ) (σ : ℕ → sys.X → ℝ),
      0 < η ∧
      (∀ l, Measurable (a l)) ∧ (∀ l, Measurable (b l)) ∧ (∀ l, Measurable (σ l)) ∧
      (∀ l x, 1 ≤ a l x ∧ l ≤ a l x) ∧ (∀ l x, 1 ≤ b l x ∧ l ≤ b l x) ∧
      (∀ l x, |σ l x| ≤ 1) ∧
      ∀ l : ℕ, η ≤ ∫ x, σ l x *
        (multiAvg sys.S f (b l x) x - multiAvg sys.S f (a l x) x) ∂sys.μ := by
  classical
  let u := multiAvg sys.S f
  have hu : ∀ n, Measurable (u n) := ns_multi_meas sys.S f hfm
  have hub : ∀ n x, |u n x| ≤ 1 := ns_multi_bound sys.S f hfbd
  obtain ⟨m, hm⟩ := ns_positive_osc sys.μ u hfail
  let E := ns_osc u m
  let δ : ℝ := 1 / ((m : ℝ) + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hE : MeasurableSet E := ns_osc_meas hu m
  have hpos : 0 < (sys.μ E).toReal :=
    ENNReal.toReal_pos hm (measure_ne_top _ _)
  choose a b ha hb hage hbge hd using ns_pick_pair hu m
  let σ : ℕ → sys.X → ℝ := fun _ => E.indicator (fun _ => (1 : ℝ))
  have hσ : ∀ l, Measurable (σ l) := fun _ => measurable_const.indicator hE
  have hσb : ∀ l x, |σ l x| ≤ 1 := by
    intro l x
    by_cases hx : x ∈ E <;> simp [σ, hx]
  refine ⟨(sys.μ E).toReal * δ, a, b, σ, mul_pos hpos hδ, ha, hb, hσ,
    fun l x => max_le_iff.mp (hage l x), fun l x => max_le_iff.mp (hbge l x),
    hσb, ?_⟩
  intro l
  let d : sys.X → ℝ := fun x => u (b l x) x - u (a l x) x
  have hdm : Measurable d := (ns_diagonal (hb l) hu).sub (ns_diagonal (ha l) hu)
  have hdb : ∀ x, |d x| ≤ 2 := by
    intro x
    exact (abs_sub _ _).trans (by linarith [hub (b l x) x, hub (a l x) x])
  have hi : Integrable (fun x => σ l x * d x) sys.μ := by
    apply ns_integrable ((hσ l).mul hdm) (M := 2)
    intro x
    change |σ l x * d x| ≤ 2
    rw [abs_mul]
    calc
      _ ≤ 1 * 2 := mul_le_mul (hσb l x) (hdb x) (abs_nonneg _) zero_le_one
      _ = 2 := one_mul _
  have hic : Integrable (E.indicator (fun _ => δ)) sys.μ :=
    (integrable_const δ).indicator hE
  change (sys.μ E).toReal * δ ≤ ∫ x, σ l x * d x ∂sys.μ
  calc
    _ = ∫ x, E.indicator (fun _ => δ) x ∂sys.μ := by
      rw [integral_indicator hE, setIntegral_const]
      simp [Measure.real, smul_eq_mul]
    _ ≤ _ := by
      apply integral_mono hic hi
      intro x
      by_cases hx : x ∈ E
      · simp only [σ, Set.indicator_of_mem hx, one_mul]
        exact (hd l x hx).le
      · simp [σ, hx]

/-- Orthogonality of a weak limit `h ∈ L²` to every bounded observable whose lifted
multiple average at position `i` vanishes almost surely (Section 3.1). -/
def OrthoToZeroAvg {k : ℕ} (sys : CommSystem k) (f : Fin k → sys.X → ℝ)
    (i : Fin k) (h : sys.X → ℝ) : Prop :=
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (_ : IsProbabilityMeasure ρ)
    (R : Fin k → Ω ≃ᵐ Ω),
    (∀ j, MeasurePreserving (R j) ρ ρ) →
    (∀ j₁ j₂ ω, R j₁ (R j₂ ω) = R j₂ (R j₁ ω)) →
    ∀ (Z : sys.X × Ω → ℝ), BoundedMeasurable Z →
      (∀ᵐ p ∂(sys.μ.prod ρ),
        Tendsto (fun N => multiAvg (prodEquiv sys.S R)
          (Function.update (fun j (q : sys.X × Ω) => f j q.1) i Z) N p) atTop (𝓝 0)) →
      ∫ p, h p.1 * Z p ∂(sys.μ.prod ρ) = 0

private lemma ns_bm_sq {X : Type*} [MeasurableSpace X] {u : X → ℝ}
    (hu : BoundedMeasurable u) : BoundedMeasurable (fun x => u x ^ 2) := by
  obtain ⟨hm, M, hb⟩ := hu
  refine ⟨hm.pow_const 2, M ^ 2, ?_⟩
  intro x
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb x) _

private lemma ns_bm_linear {X : Type*} [MeasurableSpace X] {u v : X → ℝ}
    (hu : BoundedMeasurable u) (hv : BoundedMeasurable v) (c d : ℝ) :
    BoundedMeasurable (fun x => c * u x + d * v x) := by
  obtain ⟨hmu, M, hbu⟩ := hu
  obtain ⟨hmv, N, hbv⟩ := hv
  refine ⟨(measurable_const.mul hmu).add (measurable_const.mul hmv),
    |c| * M + |d| * N, ?_⟩
  intro x
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hbu x) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hbv x) (abs_nonneg _))

private lemma ns_bm_mul {X : Type*} [MeasurableSpace X] {u v : X → ℝ}
    (hu : BoundedMeasurable u) (hv : BoundedMeasurable v) :
    BoundedMeasurable (fun x => u x * v x) := by
  obtain ⟨hmu, M, hbu⟩ := hu
  obtain ⟨hmv, N, hbv⟩ := hv
  refine ⟨hmu.mul hmv, M * N, ?_⟩
  intro x
  rw [abs_mul]
  exact mul_le_mul (hbu x) (hbv x) (abs_nonneg _) ((abs_nonneg _).trans (hbu x))

private lemma ns_sq_mean {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {u : X → ℝ}
    (hu : BoundedMeasurable u) :
    (∫ x, u x ∂μ) ^ 2 ≤ ∫ x, u x ^ 2 ∂μ := by
  let r := ∫ x, u x ∂μ
  have hi : Integrable u μ := ns_bm_integrable hu
  have hi2 : Integrable (fun x => u x ^ 2) μ := ns_bm_integrable (ns_bm_sq hu)
  have h : (∫ x, 2 * r * u x - r ^ 2 ∂μ) ≤ ∫ x, u x ^ 2 ∂μ := by
    apply integral_mono ((hi.const_mul _).sub (integrable_const _)) hi2
    intro x
    change 2 * r * u x - r ^ 2 ≤ u x ^ 2
    nlinarith [sq_nonneg (u x - r)]
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul,
    integral_const] at h
  simp only [probReal_univ, one_smul] at h
  change r ^ 2 ≤ _
  change 2 * r * r - r ^ 2 ≤ _ at h
  linarith

private def ns_factor {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (f : Fin k → X → ℝ)
    (i : Fin k) (n : ℕ) (x : X) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, f j ((S j)^[n] x)

private lemma ns_update_term {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (f : Fin k → X → ℝ)
    (i : Fin k) (g : X → ℝ) (n : ℕ) (x : X) :
    (∏ j : Fin k, Function.update f i g j ((S j)^[n] x)) =
      ns_factor S f i n x * g ((S i)^[n] x) := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private lemma ns_update_meas {X : Type*} [MeasurableSpace X] {k : ℕ}
    {f : Fin k → X → ℝ} (hf : ∀ j, Measurable (f j))
    (i : Fin k) {g : X → ℝ} (hg : Measurable g) :
    ∀ j, Measurable (Function.update f i g j) := by
  intro j
  by_cases h : j = i
  · subst j
    simpa using hg
  · rw [Function.update_of_ne h]
    exact hf j

private lemma ns_update_bound {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (f : Fin k → X → ℝ)
    (hf : ∀ j x, |f j x| ≤ 1) (i : Fin k)
    {g : X → ℝ} {M : ℝ} (hM : 0 ≤ M) (hg : ∀ x, |g x| ≤ M)
    (N : ℕ) (x : X) :
    |multiAvg S (Function.update f i g) N x| ≤ M := by
  apply ns_abs_avg _ _ hM
  intro n
  rw [ns_update_term, abs_mul]
  have hfac : |ns_factor S f i n x| ≤ 1 :=
    ns_abs_prod _ _ fun j _ => hf j _
  exact (mul_le_mul_of_nonneg_right hfac (abs_nonneg _)).trans
    (by simpa using hg ((S i)^[n] x))

private lemma ns_update_linear {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (f : Fin k → X → ℝ) (i : Fin k)
    (g z : X → ℝ) (c d : ℝ) (N : ℕ) (x : X) :
    multiAvg S (Function.update f i (fun y => c * g y + d * z y)) N x =
      c * multiAvg S (Function.update f i g) N x +
      d * multiAvg S (Function.update f i z) N x := by
  unfold multiAvg
  simp only [ns_update_term]
  rw [← mul_assoc c, ← mul_assoc d, mul_comm c (1 / (N : ℝ)),
    mul_comm d (1 / (N : ℝ)), mul_assoc, mul_assoc, ← mul_add]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  ring

private def ns_stop {X : Type*} [MeasurableSpace X]
    (T : X ≃ᵐ X) (N : X → ℕ) (g : X → ℝ) (x : X) : ℝ :=
  (1 / (N x : ℝ)) * ∑ n ∈ Finset.Icc 1 (N x), |g (T^[n] x)|

private lemma ns_stop_bm {X : Type*} [MeasurableSpace X]
    (T : X ≃ᵐ X) {N : X → ℕ} (hN : Measurable N)
    {g : X → ℝ} (hg : BoundedMeasurable g) :
    BoundedMeasurable (ns_stop T N g) := by
  obtain ⟨hm, M, hb⟩ := hg
  constructor
  · apply ns_diagonal hN (u := fun n x =>
      (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n, |g (T^[j] x)|)
    intro n
    apply Measurable.mul measurable_const
    apply ns_meas_sum
    intro j
    simpa only [Real.norm_eq_abs, Function.comp_def] using
      (hm.comp (T.measurable.iterate j)).norm
  · refine ⟨|M|, ?_⟩
    intro x
    apply ns_abs_avg _ _ (abs_nonneg M)
    intro n
    rw [abs_abs]
    exact (hb _).trans (le_abs_self M)

private lemma ns_update_stop {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (f : Fin k → X → ℝ)
    (hf : ∀ j x, |f j x| ≤ 1) (i : Fin k)
    (g : X → ℝ) (N : X → ℕ) (x : X) :
    |multiAvg S (Function.update f i g) (N x) x| ≤ ns_stop (S i) N g x := by
  unfold multiAvg ns_stop
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (N x : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro n _
  rw [ns_update_term, abs_mul]
  have hfac : |ns_factor S f i n x| ≤ 1 :=
    ns_abs_prod _ _ fun j _ => hf j _
  simpa using mul_le_mul_of_nonneg_right hfac (abs_nonneg (g ((S i)^[n] x)))

private def ns_test {k : ℕ} (sys : CommSystem k) (f : Fin k → sys.X → ℝ)
    (i : Fin k) (a b : sys.X → ℕ) (σ g : sys.X → ℝ) (x : sys.X) : ℝ :=
  σ x * (multiAvg sys.S (Function.update f i g) (b x) x -
    multiAvg sys.S (Function.update f i g) (a x) x)

private lemma ns_test_bm {k : ℕ} (sys : CommSystem k) (f : Fin k → sys.X → ℝ)
    (hfm : ∀ j, Measurable (f j)) (hfbd : ∀ j x, |f j x| ≤ 1)
    (i : Fin k) {a b : sys.X → ℕ} {σ g : sys.X → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hσ : Measurable σ)
    (hσb : ∀ x, |σ x| ≤ 1) (hg : BoundedMeasurable g) :
    BoundedMeasurable (ns_test sys f i a b σ g) := by
  obtain ⟨hm, M, hM⟩ := hg
  have hmeas := ns_multi_meas sys.S _ (ns_update_meas hfm i hm)
  have hbound := ns_update_bound sys.S f hfbd i (g := g) (abs_nonneg M)
    (fun x => (hM x).trans (le_abs_self M))
  refine ⟨hσ.mul ((ns_diagonal hb hmeas).sub (ns_diagonal ha hmeas)),
    |M| + |M|, ?_⟩
  intro x
  unfold ns_test
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_right (hσb x) (abs_nonneg _)).trans
  rw [one_mul]
  exact (abs_sub _ _).trans (add_le_add (hbound _ _) (hbound _ _))

private lemma ns_test_linear {k : ℕ} (sys : CommSystem k) (f : Fin k → sys.X → ℝ)
    (hfm : ∀ j, Measurable (f j)) (hfbd : ∀ j x, |f j x| ≤ 1)
    (i : Fin k) {a b : sys.X → ℕ} {σ : sys.X → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hσ : Measurable σ)
    (hσb : ∀ x, |σ x| ≤ 1) {g z : sys.X → ℝ}
    (hg : BoundedMeasurable g) (hz : BoundedMeasurable z) (c d : ℝ) :
    (∫ x, ns_test sys f i a b σ (fun y => c * g y + d * z y) x ∂sys.μ) =
      c * (∫ x, ns_test sys f i a b σ g x ∂sys.μ) +
      d * (∫ x, ns_test sys f i a b σ z x ∂sys.μ) := by
  have hi : Integrable (ns_test sys f i a b σ g) sys.μ :=
    ns_bm_integrable (ns_test_bm sys f hfm hfbd i ha hb hσ hσb hg)
  have hj : Integrable (ns_test sys f i a b σ z) sys.μ :=
    ns_bm_integrable (ns_test_bm sys f hfm hfbd i ha hb hσ hσb hz)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.const_mul c) (hj.const_mul d)]
  apply integral_congr_ae
  filter_upwards with x
  unfold ns_test
  rw [ns_update_linear, ns_update_linear]
  ring

private lemma ns_test_L2 {k : ℕ} (hmax : MaximalInequalityL2)
    (sys : CommSystem k) (f : Fin k → sys.X → ℝ)
    (hfm : ∀ j, Measurable (f j)) (hfbd : ∀ j x, |f j x| ≤ 1)
    (i : Fin k) {a b : sys.X → ℕ} {σ : sys.X → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hσ : Measurable σ)
    (hapos : ∀ x, 1 ≤ a x) (hbpos : ∀ x, 1 ≤ b x)
    (hσb : ∀ x, |σ x| ≤ 1) {g : sys.X → ℝ} (hg : BoundedMeasurable g) :
    (∫ x, ns_test sys f i a b σ g x ∂sys.μ) ^ 2 ≤
      16 * ∫ x, g x ^ 2 ∂sys.μ := by
  let A := ns_stop (sys.S i) a g
  let B := ns_stop (sys.S i) b g
  let U := ns_test sys f i a b σ g
  have hA : BoundedMeasurable A := ns_stop_bm _ ha hg
  have hB : BoundedMeasurable B := ns_stop_bm _ hb hg
  have hU : BoundedMeasurable U := ns_test_bm sys f hfm hfbd i ha hb hσ hσb hg
  have hga : BoundedMeasurable (fun x => |g x|) := by
    obtain ⟨hm, M, hM⟩ := hg
    refine ⟨?_, M, fun x => by simpa using hM x⟩
    simpa only [Real.norm_eq_abs] using hm.norm
  have hA2 : (∫ x, A x ^ 2 ∂sys.μ) ≤ 4 * ∫ x, g x ^ 2 ∂sys.μ := by
    simpa only [A, ns_stop, sq_abs] using
      hmax sys.μ (sys.S i) (sys.hmp i) a ha hapos _ hga
  have hB2 : (∫ x, B x ^ 2 ∂sys.μ) ≤ 4 * ∫ x, g x ^ 2 ∂sys.μ := by
    simpa only [B, ns_stop, sq_abs] using
      hmax sys.μ (sys.S i) (sys.hmp i) b hb hbpos _ hga
  have hpt : ∀ x, U x ^ 2 ≤ 2 * (B x ^ 2 + A x ^ 2) := by
    intro x
    have h : |U x| ≤ B x + A x := by
      unfold U ns_test
      rw [abs_mul]
      apply (mul_le_mul_of_nonneg_right (hσb x) (abs_nonneg _)).trans
      rw [one_mul]
      exact (abs_sub _ _).trans
        (add_le_add (ns_update_stop sys.S f hfbd i g b x)
          (ns_update_stop sys.S f hfbd i g a x))
    have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hs
    nlinarith [sq_nonneg (B x - A x)]
  have hiA : Integrable (fun x => A x ^ 2) sys.μ := ns_bm_integrable (ns_bm_sq hA)
  have hiB : Integrable (fun x => B x ^ 2) sys.μ := ns_bm_integrable (ns_bm_sq hB)
  have hiU : Integrable (fun x => U x ^ 2) sys.μ := ns_bm_integrable (ns_bm_sq hU)
  apply (ns_sq_mean sys.μ hU).trans
  calc
    _ ≤ ∫ x, 2 * (B x ^ 2 + A x ^ 2) ∂sys.μ :=
      integral_mono hiU ((hiB.add hiA).const_mul _) hpt
    _ ≤ _ := by
      rw [integral_const_mul, integral_add hiB hiA]
      linarith

open scoped ENNReal

private lemma ns_nn_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℝ} (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) :
    Integrable f μ ↔ (∫⁻ x, ENNReal.ofReal (f x) ∂μ) < ⊤ := by
  have hfin : ∀ᵐ x ∂μ, ENNReal.ofReal (f x) ≠ ⊤ := by
    filter_upwards with x
    simp
  have he : ∀ x, (ENNReal.ofReal (f x)).toReal = f x :=
    fun x => ENNReal.toReal_ofReal (hn x)
  simpa only [Function.comp_def, he, lt_top_iff_ne_top] using
    (integrable_toReal_iff hm.ennreal_ofReal.aemeasurable hfin)

private lemma ns_series_majorant {X : Type} [MeasurableSpace X]
    (μ : Measure X) (v : ℕ → X → ℝ)
    (hm : ∀ n, Measurable (v n)) (hn : ∀ n x, 0 ≤ v n x)
    (hi : ∀ n, Integrable (v n) μ)
    (hb : ∀ n, (∫ x, v n x ∂μ) ≤ (1 / 2 : ℝ) ^ n) :
    ∃ V : X → ℝ, Measurable V ∧ Integrable V μ ∧
      (∀ x, 0 ≤ V x) ∧ ∀ᵐ x ∂μ, ∀ n, v n x ≤ V x := by
  let w : ℕ → X → ℝ := fun n x => ∑ j ∈ Finset.range n, v j x
  have hwm : ∀ n, Measurable (w n) := fun n => ns_meas_sum _ v hm
  have hwn : ∀ n x, 0 ≤ w n x := fun n x =>
    Finset.sum_nonneg fun j _ => hn j x
  have hsucc : ∀ n x, w (n + 1) x = w n x + v n x :=
    fun n x => Finset.sum_range_succ _ _
  have hwi : ∀ n, Integrable (w n) μ ∧
      (∫ x, w n x ∂μ) ≤ 2 - 2 * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [w]
    | succ n ih =>
      have he : w (n + 1) = fun x => w n x + v n x := funext (hsucc n)
      rw [he]
      refine ⟨ih.1.add (hi n), ?_⟩
      rw [integral_add ih.1 (hi n), pow_succ]
      linarith [ih.2, hb n]
  let F : ℕ → X → ENNReal := fun n x => ENNReal.ofReal (w n x)
  let W : X → ENNReal := fun x => ⨆ n, F n x
  have hFm : ∀ n, Measurable (F n) := fun n => (hwm n).ennreal_ofReal
  have hmono : Monotone F := by
    apply monotone_nat_of_le_succ
    intro n x
    apply ENNReal.ofReal_le_ofReal
    rw [hsucc]
    exact le_add_of_nonneg_right (hn n x)
  have hWm : Measurable W := Measurable.iSup hFm
  have hWf : (∫⁻ x, W x ∂μ) < ⊤ := by
    refine lt_of_le_of_lt ?_ (show ENNReal.ofReal 2 < ⊤ by simp)
    unfold W
    rw [lintegral_iSup hFm hmono]
    apply iSup_le
    intro n
    have hfin := (ns_nn_integrable μ (hwm n) (hwn n)).mp (hwi n).1
    have he : ENNReal.ofReal (∫ x, w n x ∂μ) = ∫⁻ x, F n x ∂μ := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall (hwn n)) (hwm n).aestronglyMeasurable]
      exact ENNReal.ofReal_toReal hfin.ne
    rw [← he]
    apply ENNReal.ofReal_le_ofReal
    exact (hwi n).2.trans (sub_le_self _ (by positivity))
  have hae : ∀ᵐ x ∂μ, W x < ⊤ := ae_lt_top hWm hWf.ne
  refine ⟨fun x => (W x).toReal, hWm.ennreal_toReal, ?_,
    fun _ => ENNReal.toReal_nonneg, ?_⟩
  · apply (ns_nn_integrable μ hWm.ennreal_toReal
      (fun _ => ENNReal.toReal_nonneg)).mpr
    exact lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_toReal_le) hWf
  · filter_upwards [hae] with x hx
    intro n
    have hle : ENNReal.ofReal (v n x) ≤ W x := by
      apply le_trans _ (le_iSup (fun j => F j x) (n + 1))
      apply ENNReal.ofReal_le_ofReal
      rw [hsucc]
      exact le_add_of_nonneg_left (hwn n x)
    simpa only [ENNReal.toReal_ofReal (hn n x)] using
      ENNReal.toReal_mono hx.ne hle

private lemma ns_pairing_cauchy {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (u : ℕ → X → ℝ)
    (hu : ∀ n, BoundedMeasurable (u n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      (∫ x, (u n x - u m x) ^ 2 ∂μ) ≤ ε)
    (z : X → ℝ) (hz : BoundedMeasurable z) :
    CauchySeq (fun n => ∫ x, u n x * z x ∂μ) := by
  obtain ⟨hzm, M, hzb⟩ := hz
  have hz : BoundedMeasurable z := ⟨hzm, M, hzb⟩
  let K := M ^ 2 + 1
  have hK : 0 < K := by unfold K; positivity
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := hc (ε ^ 2 / 2 / K) (by positivity)
  refine ⟨N, ?_⟩
  intro n hn m hm
  let d : X → ℝ := fun x => u n x - u m x
  have hd : BoundedMeasurable d := by
    simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg, d] using
      ns_bm_linear (hu n) (hu m) 1 (-1)
  have hdz := ns_bm_mul hd hz
  have hi : Integrable (fun x => d x ^ 2) μ := ns_bm_integrable (ns_bm_sq hd)
  have hj : Integrable (fun x => (d x * z x) ^ 2) μ :=
    ns_bm_integrable (ns_bm_sq hdz)
  have he : (∫ x, u n x * z x ∂μ) - (∫ x, u m x * z x ∂μ) =
      ∫ x, d x * z x ∂μ := by
    have hi₁ : Integrable (fun x => u n x * z x) μ :=
      ns_bm_integrable (ns_bm_mul (hu n) hz)
    have hi₂ : Integrable (fun x => u m x * z x) μ :=
      ns_bm_integrable (ns_bm_mul (hu m) hz)
    rw [← integral_sub hi₁ hi₂]
    simp only [d, sub_mul]
  have hsq : (∫ x, d x * z x ∂μ) ^ 2 ≤ ε ^ 2 / 2 := by
    apply (ns_sq_mean μ hdz).trans
    calc
      _ ≤ ∫ x, K * d x ^ 2 ∂μ := by
        apply integral_mono hj (hi.const_mul K)
        intro x
        change (d x * z x) ^ 2 ≤ K * d x ^ 2
        rw [mul_pow, mul_comm K]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        have hh := pow_le_pow_left₀ (abs_nonneg _) (hzb x) 2
        rw [sq_abs] at hh
        unfold K
        linarith
      _ ≤ ε ^ 2 / 2 := by
        rw [integral_const_mul]
        have hle : (∫ x, d x ^ 2 ∂μ) ≤ ε ^ 2 / 2 / K := hN n hn m hm
        rw [mul_comm]
        exact (le_div_iff₀ hK).mp hle
  rw [Real.dist_eq, he]
  nlinarith [sq_abs (∫ x, d x * z x ∂μ), sq_pos_of_pos hε]

private lemma ns_L2_completion {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (u : ℕ → X → ℝ)
    (hu : ∀ n, BoundedMeasurable (u n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      (∫ x, (u n x - u m x) ^ 2 ∂μ) ≤ ε) :
    ∃ h : X → ℝ, Measurable h ∧ Integrable (fun x => h x ^ 2) μ ∧
      ∀ z : X → ℝ, BoundedMeasurable z →
        Tendsto (fun n => ∫ x, u n x * z x ∂μ) atTop
          (𝓝 (∫ x, h x * z x ∂μ)) := by
  classical
  let r : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  have hr : ∀ n, 0 < r n := fun n => by unfold r; positivity
  choose N hN using fun n => hc (r n ^ 2 * r n) (by have := hr n; positivity)
  let φ : ℕ → ℕ := fun n => max n ((Finset.range (n + 1)).sup N)
  have hφ : Tendsto φ atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_left n _) tendsto_id
  have hge : ∀ n m, n ≤ m → N n ≤ φ m := by
    intro n m hnm
    exact le_trans (Finset.le_sup (f := N) (Finset.mem_range.mpr
      (Nat.lt_succ_of_le hnm))) (le_max_right _ _)
  let w : ℕ → X → ℝ := fun n => u (φ n)
  let d : ℕ → X → ℝ := fun n x => w (n + 1) x - w n x
  have hd : ∀ n, BoundedMeasurable (d n) := by
    intro n
    simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg, d, w] using
      ns_bm_linear (hu (φ (n + 1))) (hu (φ n)) 1 (-1)
  let v : ℕ → X → ℝ := fun n x => (r n ^ 2)⁻¹ * d n x ^ 2
  have hv : ∀ n, BoundedMeasurable (v n) := by
    intro n
    simpa only [zero_mul, add_zero, v] using
      ns_bm_linear (ns_bm_sq (hd n)) (ns_bm_sq (hd n)) (r n ^ 2)⁻¹ 0
  have hvn : ∀ n x, 0 ≤ v n x := by
    intro n x
    unfold v
    positivity
  have hvb : ∀ n, (∫ x, v n x ∂μ) ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    have hp : 0 < r n ^ 2 := pow_pos (hr n) _
    have hle : (∫ x, d n x ^ 2 ∂μ) ≤ r n ^ 2 * r n :=
      hN n _ (hge n (n + 1) (Nat.le_succ n)) _ (hge n n le_rfl)
    unfold v
    rw [integral_const_mul]
    change (r n ^ 2)⁻¹ * (∫ x, d n x ^ 2 ∂μ) ≤ r n
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hp).mpr (by rwa [mul_comm (r n)])
  obtain ⟨V, hVm, hVi, hVn, hV⟩ :=
    ns_series_majorant μ v (fun n => (hv n).1) hvn
      (fun n => ns_bm_integrable (hv n)) hvb
  have hstep : ∀ᵐ x ∂μ, ∀ n, |d n x| ≤ r n * Real.sqrt (V x) := by
    filter_upwards [hV] with x hx
    intro n
    have hle := hx n
    unfold v at hle
    rw [← div_eq_inv_mul] at hle
    have hp := hr n
    have hs := (div_le_iff₀ (pow_pos hp 2)).mp hle
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, mul_pow, Real.sq_sqrt (hVn x), mul_comm]
    exact hs
  let f : X → ℝ := fun x => (∑' n, d n x) + w 0 x
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => w n x) atTop (𝓝 (f x)) := by
    filter_upwards [hstep] with x hx
    have hs : Summable (fun n => d n x) := by
      have hs' : Summable (fun n => r n * Real.sqrt (V x)) :=
        (summable_geometric_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_right
            (Real.sqrt (V x))
      apply Summable.of_norm_bounded hs'
      intro n
      simpa only [Real.norm_eq_abs] using hx n
    have ht := hs.hasSum.tendsto_sum_nat.add (tendsto_const_nhds (x := w 0 x))
    apply ht.congr'
    filter_upwards with n
    have he : (∑ j ∈ Finset.range n, d j x) = w n x - w 0 x :=
      Finset.sum_range_sub (fun j => w j x) n
    change (∑ j ∈ Finset.range n, d j x) + w 0 x = w n x
    rw [he, sub_add_cancel]
  have hfa : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
      (fun n => (hu (φ n)).1.aestronglyMeasurable) hlim
  let h := hfa.mk f
  have hm : Measurable h := hfa.stronglyMeasurable_mk.measurable
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => w n x) atTop (𝓝 (h x)) := by
    filter_upwards [hlim, hfa.ae_eq_mk] with x hx he
    change f x = h x at he
    rw [he] at hx
    exact hx
  let G : X → ℝ := fun x => 2 * w 0 x ^ 2 + 8 * V x
  have hi₀ : Integrable (fun x => w 0 x ^ 2) μ :=
    ns_bm_integrable (ns_bm_sq (hu (φ 0)))
  have hGi : Integrable G μ := (hi₀.const_mul 2).add (hVi.const_mul 8)
  have hbound : ∀ᵐ x ∂μ, ∀ n, w n x ^ 2 ≤ G x := by
    filter_upwards [hstep] with x hx
    have hh : ∀ n, |w n x| ≤
        |w 0 x| + (2 - 2 * r n) * Real.sqrt (V x) := by
      intro n
      induction n with
      | zero => simp [r]
      | succ n ih =>
        have he : w (n + 1) x = w n x + d n x := by unfold d; ring
        rw [he]
        apply (abs_add_le _ _).trans
        have hr' : r (n + 1) = r n * (1 / 2) := pow_succ _ _
        rw [hr']
        linarith [hx n]
    intro n
    have hle : |w n x| ≤ |w 0 x| + 2 * Real.sqrt (V x) := by
      apply (hh n).trans
      have hp := mul_nonneg (hr n).le (Real.sqrt_nonneg (V x))
      linarith
    have hs := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rw [sq_abs] at hs
    unfold G
    nlinarith [sq_nonneg (|w 0 x| - 2 * Real.sqrt (V x)),
      sq_abs (w 0 x), Real.sq_sqrt (hVn x)]
  have hi : Integrable (fun x => h x ^ 2) μ := by
    apply hGi.mono' (hm.pow_const 2).aestronglyMeasurable
    filter_upwards [ht, hbound] with x hx hb
    change ‖h x ^ 2‖ ≤ G x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact le_of_tendsto (hx.pow 2) (Eventually.of_forall hb)
  refine ⟨h, hm, hi, ?_⟩
  intro z hz
  have hzi : Integrable (fun x => z x ^ 2) μ := ns_bm_integrable (ns_bm_sq hz)
  have hsub : Tendsto (fun n => ∫ x, w n x * z x ∂μ) atTop
      (𝓝 (∫ x, h x * z x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => G x + z x ^ 2)
    · intro n
      exact ((hu (φ n)).1.mul hz.1).aestronglyMeasurable
    · exact hGi.add hzi
    · intro n
      filter_upwards [hbound] with x hx
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [hx n, sq_nonneg (w n x - z x),
        sq_nonneg (w n x + z x), sq_nonneg (w n x), sq_nonneg (z x)]
    · filter_upwards [ht] with x hx
      exact hx.mul tendsto_const_nhds
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (ns_pairing_cauchy μ u hu hc z hz)
  have he : L = ∫ x, h x * z x ∂μ := tendsto_nhds_unique (hL.comp hφ) hsub
  rwa [← he]

private lemma ns_sq_linear_integral {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {u v : X → ℝ}
    (hu : BoundedMeasurable u) (hv : BoundedMeasurable v) (c d : ℝ) :
    (∫ x, (c * u x + d * v x) ^ 2 ∂μ) =
      c ^ 2 * (∫ x, u x ^ 2 ∂μ) + d ^ 2 * (∫ x, v x ^ 2 ∂μ) +
      (2 * c * d) * (∫ x, u x * v x ∂μ) := by
  have hi : Integrable (fun x => u x ^ 2) μ := ns_bm_integrable (ns_bm_sq hu)
  have hj : Integrable (fun x => v x ^ 2) μ := ns_bm_integrable (ns_bm_sq hv)
  have hij : Integrable (fun x => u x * v x) μ := ns_bm_integrable (ns_bm_mul hu hv)
  have hsum : Integrable (fun x => c ^ 2 * u x ^ 2 + d ^ 2 * v x ^ 2) μ :=
    (hi.const_mul _).add (hj.const_mul _)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.const_mul _) (hj.const_mul _),
    ← integral_add hsum (hij.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  ring

private lemma ns_quadratic_zero {a b : ℝ}
    (h : ∀ t : ℝ, 2 * t * a - t ^ 2 * b ≤ 0) : a = 0 := by
  by_cases hb : b = 0
  · have hp := h 1
    have hn := h (-1)
    rw [hb] at hp hn
    linarith
  by_cases hp : 0 < b
  · have ht := h (a / b)
    have he : 2 * (a / b) * a - (a / b) ^ 2 * b = a ^ 2 / b := by
      field_simp
      <;> ring
    rw [he] at ht
    have hs := (div_le_iff₀ hp).mp ht
    nlinarith [sq_nonneg a]
  · have h₁ := h 1
    have h₂ := h (-1)
    have hn : b < 0 := lt_of_le_of_ne (le_of_not_gt hp) hb
    linarith

private lemma ns_represent {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (L : (X → ℝ) → ℝ)
    (hlin : ∀ g z, BoundedMeasurable g → BoundedMeasurable z → ∀ c d : ℝ,
      L (fun x => c * g x + d * z x) = c * L g + d * L z)
    (hb : ∀ g, BoundedMeasurable g → (L g) ^ 2 ≤ 16 * ∫ x, g x ^ 2 ∂μ) :
    ∃ h : X → ℝ, Measurable h ∧ Integrable (fun x => h x ^ 2) μ ∧
      ∀ z, BoundedMeasurable z → L z = ∫ x, h x * z x ∂μ := by
  classical
  let J : (X → ℝ) → ℝ := fun g => 2 * L g - ∫ x, g x ^ 2 ∂μ
  let D : Set ℝ := {r | ∃ g, BoundedMeasurable g ∧ J g = r}
  have hzero : BoundedMeasurable (fun _ : X => (0 : ℝ)) :=
    ⟨measurable_const, 0, fun _ => by simp⟩
  have hne : D.Nonempty := ⟨_, _, hzero, rfl⟩
  have hbd : BddAbove D := by
    refine ⟨16, ?_⟩
    rintro r ⟨g, hg, rfl⟩
    unfold J
    nlinarith [hb g hg, sq_nonneg (L g - 16)]
  let S := sSup D
  have hupper : ∀ g, BoundedMeasurable g → J g ≤ S := by
    intro g hg
    exact le_csSup hbd (show J g ∈ D from ⟨g, hg, rfl⟩)
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex : ∀ n : ℕ, ∃ g, BoundedMeasurable g ∧ S - e n < J g := by
    intro n
    have hlt : S - e n < S := sub_lt_self _ (by unfold e; positivity)
    obtain ⟨r, ⟨g, hg, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne hlt
    exact ⟨g, hg, hr⟩
  choose u hu hnear using hex
  have ht : Tendsto (fun n => J (u n)) atTop (𝓝 S) := by
    have hl : Tendsto (fun n => S - e n) atTop (𝓝 S) := by
      simpa using (tendsto_const_nhds (x := S)).sub he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun n => (hnear n).le) (fun n => hupper _ (hu n))
  have hdist : ∀ n m,
      (∫ x, (u n x - u m x) ^ 2 ∂μ) ≤ 4 * S - 2 * J (u n) - 2 * J (u m) := by
    intro n m
    have hmid := hupper _ (ns_bm_linear (hu n) (hu m) (1 / 2) (1 / 2))
    unfold J at hmid ⊢
    rw [hlin _ _ (hu n) (hu m), ns_sq_linear_integral μ (hu n) (hu m)] at hmid
    have hsub := ns_sq_linear_integral μ (hu n) (hu m) 1 (-1)
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hsub
    rw [hsub]
    linarith
  have hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      (∫ x, (u n x - u m x) ^ 2 ∂μ) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds
      (show (0 : ℝ) < ε / 4 by positivity)))
    refine ⟨N, ?_⟩
    intro n hn m hm
    apply (hdist n m).trans
    linarith [hnear n, hnear m, hN n hn, hN m hm]
  obtain ⟨h, hm, hi, hlim⟩ := ns_L2_completion μ u hu hc
  refine ⟨h, hm, hi, ?_⟩
  intro z hz
  apply sub_eq_zero.mp
  apply ns_quadratic_zero (b := ∫ x, z x ^ 2 ∂μ)
  intro t
  have hineq : ∀ n,
      J (u n) + 2 * t * (L z - ∫ x, u n x * z x ∂μ) -
        t ^ 2 * (∫ x, z x ^ 2 ∂μ) ≤ S := by
    intro n
    have h' := hupper _ (ns_bm_linear (hu n) hz 1 t)
    unfold J at h' ⊢
    rw [hlin _ _ (hu n) hz, ns_sq_linear_integral μ (hu n) hz] at h'
    linarith
  have ht' : Tendsto
      (fun n => J (u n) + 2 * t * (L z - ∫ x, u n x * z x ∂μ) -
        t ^ 2 * (∫ x, z x ^ 2 ∂μ)) atTop
      (𝓝 (S + 2 * t * (L z - ∫ x, h x * z x ∂μ) -
        t ^ 2 * (∫ x, z x ^ 2 ∂μ))) :=
    (ht.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub (hlim z hz)))).sub
      tendsto_const_nhds
  have hle := le_of_tendsto ht' (Eventually.of_forall hineq)
  linarith

private lemma ns_scalar_limit (F : Ultrafilter ℕ) (v : ℕ → ℝ) (C : ℝ)
    (hv : ∀ n, v n ^ 2 ≤ C) :
    ∃ r : ℝ, Tendsto v (F : Filter ℕ) (𝓝 r) := by
  have hmem : ∀ n, v n ∈ Set.Icc (-(|C| + 1)) (|C| + 1) := by
    intro n
    constructor
    · nlinarith [hv n, le_abs_self C, sq_nonneg (v n + 1)]
    · nlinarith [hv n, le_abs_self C, sq_nonneg (v n - 1)]
  have hm : Set.Icc (-(|C| + 1)) (|C| + 1) ∈ F.map v := by
    change ∀ᶠ n in (F : Filter ℕ), v n ∈ Set.Icc (-(|C| + 1)) (|C| + 1)
    exact Eventually.of_forall hmem
  obtain ⟨r, _, hr⟩ := isCompact_iff_ultrafilter_le_nhds.mp
    (isCompact_Icc : IsCompact (Set.Icc (-(|C| + 1)) (|C| + 1))) (F.map v)
      (Filter.le_principal_iff.mpr hm)
  exact ⟨r, hr⟩

private lemma ns_weak_filter {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : ℕ → (X → ℝ) → ℝ)
    (hlin : ∀ n g z, BoundedMeasurable g → BoundedMeasurable z → ∀ c d : ℝ,
      T n (fun x => c * g x + d * z x) = c * T n g + d * T n z)
    (hb : ∀ n g, BoundedMeasurable g → (T n g) ^ 2 ≤ 16 * ∫ x, g x ^ 2 ∂μ) :
    ∃ (F : Filter ℕ) (h : X → ℝ), F.NeBot ∧ F ≤ atTop ∧
      Measurable h ∧ Integrable (fun x => h x ^ 2) μ ∧
      ∀ g, BoundedMeasurable g →
        Tendsto (fun n => T n g) F (𝓝 (∫ x, h x * g x ∂μ)) := by
  classical
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  let F : Filter ℕ := U
  haveI : F.NeBot := by unfold F; infer_instance
  have hF : F ≤ atTop := Ultrafilter.of_le _
  have hex : ∀ g : X → ℝ, ∃ r : ℝ, BoundedMeasurable g →
      Tendsto (fun n => T n g) F (𝓝 r) := by
    intro g
    by_cases hg : BoundedMeasurable g
    · obtain ⟨r, hr⟩ := ns_scalar_limit U (fun n => T n g)
        (16 * ∫ x, g x ^ 2 ∂μ) (fun n => hb n g hg)
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => (hg h).elim⟩
  choose L hL using hex
  have hLlin : ∀ g z, BoundedMeasurable g → BoundedMeasurable z → ∀ c d : ℝ,
      L (fun x => c * g x + d * z x) = c * L g + d * L z := by
    intro g z hg hz c d
    apply tendsto_nhds_unique (hL _ (ns_bm_linear hg hz c d))
    exact ((tendsto_const_nhds.mul (hL g hg)).add
      (tendsto_const_nhds.mul (hL z hz))).congr'
        (Eventually.of_forall fun n => (hlin n g z hg hz c d).symm)
  have hLb : ∀ g, BoundedMeasurable g → (L g) ^ 2 ≤ 16 * ∫ x, g x ^ 2 ∂μ := by
    intro g hg
    exact le_of_tendsto ((hL g hg).pow 2) (Eventually.of_forall fun n => hb n g hg)
  obtain ⟨h, hm, hi, hr⟩ := ns_represent μ L hLlin hLb
  refine ⟨F, h, inferInstance, hF, hm, hi, ?_⟩
  intro g hg
  rw [← hr g hg]
  exact hL g hg

private lemma ns_prod_iterate {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {k : ℕ} (S : Fin k → X ≃ᵐ X) (R : Fin k → Ω ≃ᵐ Ω)
    (j : Fin k) (n : ℕ) (x : X) (ω : Ω) :
    (prodEquiv S R j)^[n] (x, ω) = ((S j)^[n] x, (R j)^[n] ω) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    rfl

private lemma ns_integral_sum {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (s : Finset ι) (u : ι → X → ℝ)
    (hu : ∀ i, Integrable (u i) μ) :
    Integrable (fun x => ∑ i ∈ s, u i x) μ ∧
      (∫ x, ∑ i ∈ s, u i x ∂μ) = ∑ i ∈ s, ∫ x, u i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨(hu i).add ih.1, by rw [integral_add (hu i) ih.1, ih.2]⟩

private lemma ns_iter_integral {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) (R : Ω ≃ᵐ Ω) (hR : MeasurePreserving R ρ ρ)
    (g : Ω → ℝ) (n : ℕ) :
    (∫ ω, g (R^[n] ω) ∂ρ) = ∫ ω, g ω ∂ρ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    exact (hR.integral_comp R.measurableEmbedding (fun ω => g (R^[n] ω))).trans ih

private lemma ns_slice_avg {k : ℕ} (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (i : Fin k)
    {Ω : Type} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (R : Fin k → Ω ≃ᵐ Ω) (hR : ∀ j, MeasurePreserving (R j) ρ ρ)
    (Z : sys.X × Ω → ℝ) (hZ : BoundedMeasurable Z)
    (N : ℕ) (x : sys.X) :
    (∫ ω, multiAvg (prodEquiv sys.S R)
      (Function.update (fun j (q : sys.X × Ω) => f j q.1) i Z) N (x, ω) ∂ρ) =
      multiAvg sys.S (Function.update f i (fun y => ∫ ω, Z (y, ω) ∂ρ)) N x := by
  let F : Fin k → sys.X × Ω → ℝ := fun j q => f j q.1
  let v : ℕ → Ω → ℝ := fun n ω =>
    ns_factor sys.S f i n x * Z ((sys.S i)^[n] x, (R i)^[n] ω)
  have hterm : ∀ n ω,
      (∏ j : Fin k, Function.update F i Z j ((prodEquiv sys.S R j)^[n] (x, ω))) =
        v n ω := by
    intro n ω
    rw [ns_update_term, ns_prod_iterate]
    unfold v ns_factor F
    simp only [ns_prod_iterate]
  have hv : ∀ n, Integrable (v n) ρ := by
    intro n
    obtain ⟨hm, M, hb⟩ := hZ
    apply Integrable.const_mul
    apply ns_integrable (M := M)
    · exact hm.comp (measurable_const.prodMk ((R i).measurable.iterate n))
    · exact fun ω => hb _
  have hvint : ∀ n, (∫ ω, v n ω ∂ρ) =
      ns_factor sys.S f i n x * ∫ ω, Z ((sys.S i)^[n] x, ω) ∂ρ := by
    intro n
    unfold v
    rw [integral_const_mul]
    exact congrArg (fun r => ns_factor sys.S f i n x * r)
      (ns_iter_integral ρ (R i) (hR i) (fun ω => Z ((sys.S i)^[n] x, ω)) n)
  change (∫ ω, multiAvg (prodEquiv sys.S R) (Function.update F i Z) N (x, ω) ∂ρ) = _
  unfold multiAvg
  simp only [hterm]
  rw [integral_const_mul, (ns_integral_sum ρ _ v hv).2]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [hvint, ns_update_term]

private lemma ns_integrable_of_sq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {h : X → ℝ}
    (hm : Measurable h) (hi : Integrable (fun x => h x ^ 2) μ) :
    Integrable h μ := by
  apply (hi.add (integrable_const (1 : ℝ))).mono' hm.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs]
  change |h x| ≤ h x ^ 2 + 1
  nlinarith [sq_abs (h x), sq_nonneg (|h x| - 1)]

private lemma ns_fubini_nonneg {X Ω : Type*}
    [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure X) [IsFiniteMeasure μ] (ρ : Measure Ω) [IsFiniteMeasure ρ]
    {f : X × Ω → ℝ} (hm : Measurable f) (hn : ∀ p, 0 ≤ f p)
    (hi : Integrable f (μ.prod ρ))
    (hs : ∀ x, Integrable (fun y => f (x, y)) ρ) :
    Measurable (fun x => ∫ y, f (x, y) ∂ρ) ∧
    Integrable (fun x => ∫ y, f (x, y) ∂ρ) μ ∧
    (∫ p, f p ∂(μ.prod ρ)) = ∫ x, ∫ y, f (x, y) ∂ρ ∂μ := by
  let L : X → ENNReal := fun x => ∫⁻ y, ENNReal.ofReal (f (x, y)) ∂ρ
  have hL : Measurable L := by
    first
    | exact hm.ennreal_ofReal.lintegral_prod_right'
    | exact hm.ennreal_ofReal.lintegral_prod_right
    | exact Measurable.lintegral_prod_right
        (f := fun x y => ENNReal.ofReal (f (x, y))) hm.ennreal_ofReal
  have hLp : (∫⁻ p, ENNReal.ofReal (f p) ∂(μ.prod ρ)) =
      ∫⁻ x, L x ∂μ := lintegral_prod _ hm.ennreal_ofReal.aemeasurable
  have hfin : (∫⁻ x, L x ∂μ) < ⊤ := by
    rw [← hLp]
    exact (ns_nn_integrable _ hm hn).mp hi
  have hsf : ∀ x, L x < ⊤ := by
    intro x
    have hmx : Measurable (fun y => f (x, y)) :=
      hm.comp (measurable_const.prodMk measurable_id)
    exact (ns_nn_integrable ρ hmx (fun y => hn (x, y))).mp (hs x)
  have he : (fun x => ∫ y, f (x, y) ∂ρ) = fun x => (L x).toReal := by
    funext x
    exact integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun y => hn (x, y)) (hs x).1
  have hmeas : Measurable (fun x => ∫ y, f (x, y) ∂ρ) := by
    rw [he]
    exact hL.ennreal_toReal
  have hpos : ∀ x, 0 ≤ ∫ y, f (x, y) ∂ρ :=
    fun x => integral_nonneg fun y => hn (x, y)
  have he' : (fun x => ENNReal.ofReal (∫ y, f (x, y) ∂ρ)) = L := by
    funext x
    exact (congrArg ENNReal.ofReal (congrFun he x)).trans
      (ENNReal.ofReal_toReal (hsf x).ne)
  refine ⟨hmeas, ?_, ?_⟩
  · apply (ns_nn_integrable μ hmeas hpos).mpr
    rw [he']
    exact hfin
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hi.1,
      hLp, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hpos)
        hmeas.aestronglyMeasurable, he']

private lemma ns_fubini {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure X) [IsFiniteMeasure μ] (ρ : Measure Ω) [IsFiniteMeasure ρ]
    {f : X × Ω → ℝ} (hm : Measurable f) (hi : Integrable f (μ.prod ρ))
    (hs : ∀ x, Integrable (fun y => f (x, y)) ρ) :
    Measurable (fun x => ∫ y, f (x, y) ∂ρ) ∧
    Integrable (fun x => ∫ y, f (x, y) ∂ρ) μ ∧
    (∫ p, f p ∂(μ.prod ρ)) = ∫ x, ∫ y, f (x, y) ∂ρ ∂μ := by
  let g : X × Ω → ℝ := fun p => |f p|
  have hgm : Measurable g := by
    simpa only [g, Real.norm_eq_abs] using hm.norm
  have hgi : Integrable g (μ.prod ρ) := hi.abs
  have hgs : ∀ x, Integrable (fun y => g (x, y)) ρ := fun x => (hs x).abs
  have h₁ := ns_fubini_nonneg μ ρ (f := fun p => f p + g p)
    (hm.add hgm) (fun p => by
      change 0 ≤ f p + |f p|
      linarith [neg_le_abs (f p)]) (hi.add hgi) (fun x => (hs x).add (hgs x))
  have h₂ := ns_fubini_nonneg μ ρ hgm (fun p => abs_nonneg (f p)) hgi hgs
  have he : (fun x => ∫ y, f (x, y) ∂ρ) =
      (fun x => (∫ y, f (x, y) + g (x, y) ∂ρ) - ∫ y, g (x, y) ∂ρ) := by
    funext x
    rw [integral_add (hs x) (hgs x), add_sub_cancel_right]
  constructor
  · rw [he]
    exact h₁.1.sub h₂.1
  constructor
  · rw [he]
    exact h₁.2.1.sub h₂.2.1
  · rw [he, integral_sub h₁.2.1 h₂.2.1, ← h₁.2.2, ← h₂.2.2,
      integral_add hi hgi, add_sub_cancel_right]

private lemma ns_fubini_bm {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure X) [IsFiniteMeasure μ] (ρ : Measure Ω) [IsFiniteMeasure ρ]
    {f : X × Ω → ℝ} (hf : BoundedMeasurable f) :
    Measurable (fun x => ∫ y, f (x, y) ∂ρ) ∧
    Integrable (fun x => ∫ y, f (x, y) ∂ρ) μ ∧
    (∫ p, f p ∂(μ.prod ρ)) = ∫ x, ∫ y, f (x, y) ∂ρ ∂μ := by
  apply ns_fubini μ ρ hf.1 (ns_bm_integrable hf)
  obtain ⟨hm, M, hb⟩ := hf
  intro x
  exact ns_integrable (hm.comp (measurable_const.prodMk measurable_id))
    (fun y => hb (x, y))

private lemma ns_ortho {k : ℕ} (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ)
    (hfm : ∀ j, Measurable (f j)) (hfbd : ∀ j x, |f j x| ≤ 1)
    (i : Fin k) (a b : ℕ → sys.X → ℕ) (σ : ℕ → sys.X → ℝ)
    (ha : ∀ l, Measurable (a l)) (hb : ∀ l, Measurable (b l))
    (hσ : ∀ l, Measurable (σ l))
    (hage : ∀ l x, 1 ≤ a l x ∧ l ≤ a l x)
    (hbge : ∀ l x, 1 ≤ b l x ∧ l ≤ b l x)
    (hσbd : ∀ l x, |σ l x| ≤ 1)
    (F : Filter ℕ) [F.NeBot] (hF : F ≤ atTop)
    (h : sys.X → ℝ) (hm : Measurable h) (hi : Integrable (fun x => h x ^ 2) sys.μ)
    (hw : ∀ g, BoundedMeasurable g →
      Tendsto (fun l => ∫ x, ns_test sys f i (a l) (b l) (σ l) g x ∂sys.μ)
        F (𝓝 (∫ x, h x * g x ∂sys.μ))) :
    OrthoToZeroAvg sys f i h := by
  intro Ω mΩ ρ hρ R hR _ Z hZ hzero
  let G : Fin k → sys.X × Ω → ℝ := fun j p => f j p.1
  let U := multiAvg (prodEquiv sys.S R) (Function.update G i Z)
  let V : ℕ → sys.X × Ω → ℝ := fun l p =>
    σ l p.1 * (U (b l p.1) p - U (a l p.1) p)
  let z : sys.X → ℝ := fun x => ∫ ω, Z (x, ω) ∂ρ
  obtain ⟨hZm, M, hZb⟩ := hZ
  have hZ' : BoundedMeasurable Z := ⟨hZm, M, hZb⟩
  have hM : ∀ p, |Z p| ≤ |M| := fun p => (hZb p).trans (le_abs_self M)
  have hz : BoundedMeasurable z := by
    refine ⟨(ns_fubini_bm sys.μ ρ hZ').1, |M|, ?_⟩
    intro x
    have hx : Integrable (fun ω => Z (x, ω)) ρ :=
      ns_integrable (hZm.comp (measurable_const.prodMk measurable_id)) (fun ω => hM _)
    apply (abs_integral_le_integral_abs).trans
    calc
      _ ≤ ∫ _ : Ω, |M| ∂ρ :=
        integral_mono hx.abs (integrable_const _) (fun ω => hM _)
      _ = |M| := by simp
  have hUm : ∀ n, Measurable (U n) :=
    ns_multi_meas _ _ (ns_update_meas (f := G)
      (fun j => (hfm j).comp measurable_fst) i hZm)
  have hUb : ∀ n p, |U n p| ≤ |M| :=
    ns_update_bound _ G (fun j p => hfbd j p.1) i (abs_nonneg M) hM
  have hVm : ∀ l, Measurable (V l) := by
    intro l
    exact ((hσ l).comp measurable_fst).mul
      ((ns_diagonal ((hb l).comp measurable_fst) hUm).sub
        (ns_diagonal ((ha l).comp measurable_fst) hUm))
  have hVb : ∀ l p, |V l p| ≤ |M| + |M| := by
    intro l p
    unfold V
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_right (hσbd l p.1) (abs_nonneg _)).trans
    rw [one_mul]
    exact (abs_sub _ _).trans (add_le_add (hUb _ _) (hUb _ _))
  have hVi : ∀ l, Integrable (V l) (sys.μ.prod ρ) :=
    fun l => ns_integrable (hVm l) (hVb l)
  have hslice : ∀ l,
      (∫ p, V l p ∂(sys.μ.prod ρ)) =
      ∫ x, ns_test sys f i (a l) (b l) (σ l) z x ∂sys.μ := by
    intro l
    have hfub := ns_fubini_bm sys.μ ρ (f := V l)
      ⟨hVm l, |M| + |M|, hVb l⟩
    rw [hfub.2.2]
    apply integral_congr_ae
    filter_upwards with x
    have hiU : ∀ n, Integrable (fun ω => U n (x, ω)) ρ := by
      intro n
      exact ns_integrable ((hUm n).comp (measurable_const.prodMk measurable_id))
        (fun ω => hUb _ _)
    change (∫ ω, σ l x * (U (b l x) (x, ω) - U (a l x) (x, ω)) ∂ρ) = _
    rw [integral_const_mul, integral_sub (hiU _) (hiU _)]
    have hs : ∀ n, (∫ ω, U n (x, ω) ∂ρ) =
        multiAvg sys.S (Function.update f i z) n x :=
      fun n => ns_slice_avg sys f i ρ R hR Z hZ' n x
    rw [hs, hs]
    rfl
  have hVzero : ∀ᵐ p ∂(sys.μ.prod ρ),
      Tendsto (fun l => V l p) atTop (𝓝 0) := by
    filter_upwards [hzero] with p hp
    have hta : Tendsto (fun l => a l p.1) atTop atTop :=
      tendsto_atTop_mono (fun l => (hage l p.1).2) tendsto_id
    have htb : Tendsto (fun l => b l p.1) atTop atTop :=
      tendsto_atTop_mono (fun l => (hbge l p.1).2) tendsto_id
    have hd : Tendsto (fun l => U (b l p.1) p - U (a l p.1) p) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_zero] using (hp.comp htb).sub (hp.comp hta)
    rw [Metric.tendsto_nhds] at hd ⊢
    intro ε hε
    filter_upwards [hd ε hε] with l hl
    rw [Real.dist_eq, sub_zero] at hl ⊢
    unfold V
    rw [abs_mul]
    exact lt_of_le_of_lt
      ((mul_le_mul_of_nonneg_right (hσbd l p.1) (abs_nonneg _)).trans_eq (one_mul _)) hl
  have hlim : Tendsto (fun l => ∫ p, V l p ∂(sys.μ.prod ρ)) atTop (𝓝 0) := by
    have ht := tendsto_integral_of_dominated_convergence
      (μ := sys.μ.prod ρ) (F := V) (f := fun _ => (0 : ℝ))
      (fun _ => |M| + |M|) (fun n => (hVm n).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun p => by
        simpa only [Real.norm_eq_abs] using hVb n p) hVzero
    simpa using ht
  have hpair : (∫ x, h x * z x ∂sys.μ) = 0 := by
    apply tendsto_nhds_unique (hw z hz)
    exact (hlim.mono_left hF).congr' (Eventually.of_forall hslice)
  have hh : Integrable h sys.μ := ns_integrable_of_sq sys.μ hm hi
  have hpull : Integrable (fun p : sys.X × Ω => h p.1) (sys.μ.prod ρ) := by
    have hpm : Measurable (fun p : sys.X × Ω => h p.1) := hm.comp measurable_fst
    refine ⟨hpm.aestronglyMeasurable, ?_⟩
    change (∫⁻ p : sys.X × Ω, ‖h p.1‖ₑ ∂(sys.μ.prod ρ)) < ⊤
    rw [lintegral_prod _ hpm.enorm.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    exact hh.2
  have hprod : Integrable (fun p : sys.X × Ω => h p.1 * Z p) (sys.μ.prod ρ) := by
    apply (hpull.abs.mul_const |M|).mono'
      ((hm.comp measurable_fst).mul hZm).aestronglyMeasurable
    filter_upwards with p
    change ‖h p.1 * Z p‖ ≤ |h p.1| * |M|
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM p) (abs_nonneg _)
  have hps : ∀ x, Integrable (fun ω => h x * Z (x, ω)) ρ := by
    intro x
    have hx : Integrable (fun ω => Z (x, ω)) ρ :=
      ns_integrable (hZm.comp (measurable_const.prodMk measurable_id))
        (fun ω => hM (x, ω))
    exact hx.const_mul _
  have hfub := ns_fubini sys.μ ρ (f := fun p => h p.1 * Z p)
    ((hm.comp measurable_fst).mul hZm) hprod hps
  rw [hfub.2.2]
  simp only [integral_const_mul]
  exact hpair

private lemma ns_subseq_of_eventually {F : Filter ℕ} [F.NeBot]
    (hF : F ≤ atTop) {P : ℕ → Prop} (hP : ∀ᶠ n in F, P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, P (φ n) := by
  have hex : ∀ n : ℕ, ∃ m, n ≤ m ∧ P m := by
    intro n
    exact (((eventually_ge_atTop n).filter_mono hF).and hP).exists
  choose t ht htp using hex
  let φ : ℕ → ℕ := Nat.rec (t 0) (fun _ m => t (m + 1))
  refine ⟨φ, strictMono_nat_of_lt_succ (fun n => ?_), ?_⟩
  · exact ht (φ n + 1)
  · intro n
    cases n with
    | zero => exact htp 0
    | succ n => exact htp (φ n + 1)

private lemma ns_bit_one_ne_zero : (1 : Bit) ≠ 0 := by
  intro h
  have he : (1 : ZMod 2) = 0 := congrArg Bit.val h
  exact one_ne_zero he

private lemma ns_sign {X : Type*} [MeasurableSpace X] {h : X → ℝ}
    (hm : Measurable h) :
    BoundedMeasurable (fun x => bitSign (if 0 ≤ h x then 0 else 1)) ∧
    ∀ x, h x * bitSign (if 0 ≤ h x then 0 else 1) = |h x| := by
  classical
  have he : (fun x => bitSign (if 0 ≤ h x then 0 else 1)) =
      (fun x => if 0 ≤ h x then (1 : ℝ) else -1) := by
    funext x
    by_cases hx : 0 ≤ h x <;> simp [hx, bitSign, ns_bit_one_ne_zero]
  constructor
  · rw [he]
    refine ⟨Measurable.ite (measurableSet_le measurable_const hm)
      measurable_const measurable_const, 1, ?_⟩
    intro x
    by_cases hx : 0 ≤ h x <;> simp [hx]
  · intro x
    by_cases hx : 0 ≤ h x
    · simp [hx, bitSign, abs_of_nonneg hx]
    · simp [hx, bitSign, ns_bit_one_ne_zero, abs_of_neg (lt_of_not_ge hx)]

/-- Weak-limit sign replacement at one slot `i` (Section 3.1):
given `MaximalInequalityL2` and witness lengths/signs with lower bound `η > 0`,
there exists a subsequence `φ` and a measurable `h ∈ L²(μ)` with `0 < ∫ |h|` such that
replacing `f i` by `bitSign (if 0 ≤ h x then 0 else 1)` keeps a positive lower bound along `φ`
AND `h` satisfies `OrthoToZeroAvg sys f i h`. -/
theorem exists_weak_limit_sign_replacement {k : ℕ} (hmax : MaximalInequalityL2)
    (sys : CommSystem k) (f : Fin k → sys.X → ℝ)
    (hfm : ∀ j, Measurable (f j)) (hfbd : ∀ j x, |f j x| ≤ 1)
    (i : Fin k)
    (η : ℝ) (hη : 0 < η)
    (a b : ℕ → sys.X → ℕ) (σ : ℕ → sys.X → ℝ)
    (ha : ∀ l, Measurable (a l)) (hb : ∀ l, Measurable (b l)) (hσ : ∀ l, Measurable (σ l))
    (hage : ∀ l x, 1 ≤ a l x ∧ l ≤ a l x) (hbge : ∀ l x, 1 ≤ b l x ∧ l ≤ b l x)
    (hσbd : ∀ l x, |σ l x| ≤ 1)
    (hlow : ∀ l, η ≤ ∫ x, σ l x *
      (multiAvg sys.S f (b l x) x - multiAvg sys.S f (a l x) x) ∂sys.μ) :
    ∃ (φ : ℕ → ℕ) (h : sys.X → ℝ) (η' : ℝ),
      StrictMono φ ∧ Measurable h ∧ Integrable (fun x => (h x) ^ 2) sys.μ ∧
      0 < η' ∧
      let sgn : sys.X → ℝ := fun x => bitSign (if 0 ≤ h x then 0 else 1)
      (∀ l, η' ≤ ∫ x, σ (φ l) x *
        (multiAvg sys.S (Function.update f i sgn) (b (φ l) x) x -
         multiAvg sys.S (Function.update f i sgn) (a (φ l) x) x) ∂sys.μ) ∧
      OrthoToZeroAvg sys f i h := by
  let T : ℕ → (sys.X → ℝ) → ℝ := fun l g =>
    ∫ x, ns_test sys f i (a l) (b l) (σ l) g x ∂sys.μ
  have hlin : ∀ l g z, BoundedMeasurable g → BoundedMeasurable z → ∀ c d : ℝ,
      T l (fun x => c * g x + d * z x) = c * T l g + d * T l z := by
    intro l g z hg hz c d
    exact ns_test_linear sys f hfm hfbd i (ha l) (hb l) (hσ l) (hσbd l) hg hz c d
  have hbound : ∀ l g, BoundedMeasurable g →
      (T l g) ^ 2 ≤ 16 * ∫ x, g x ^ 2 ∂sys.μ := by
    intro l g hg
    exact ns_test_L2 hmax sys f hfm hfbd i (ha l) (hb l) (hσ l)
      (fun x => (hage l x).1) (fun x => (hbge l x).1) (hσbd l) hg
  obtain ⟨F, h, hne, hF, hm, hi, hw⟩ := ns_weak_filter sys.μ T hlin hbound
  letI : F.NeBot := hne
  have hfi : BoundedMeasurable (f i) := ⟨hfm i, 1, hfbd i⟩
  have hlow' : ∀ l, η ≤ T l (f i) := by
    intro l
    simpa only [T, ns_test, Function.update_eq_self] using hlow l
  have hc : η ≤ ∫ x, h x * f i x ∂sys.μ :=
    ge_of_tendsto (hw _ hfi) (Eventually.of_forall hlow')
  have hh := ns_integrable_of_sq sys.μ hm hi
  have hmul : Integrable (fun x => h x * f i x) sys.μ := by
    apply hh.abs.mono' (hm.mul (hfm i)).aestronglyMeasurable
    filter_upwards with x
    change ‖h x * f i x‖ ≤ |h x|
    rw [Real.norm_eq_abs, abs_mul]
    simpa using mul_le_mul_of_nonneg_left (hfbd i x) (abs_nonneg (h x))
  have habs : η ≤ ∫ x, |h x| ∂sys.μ := by
    apply hc.trans
    apply integral_mono hmul hh.abs
    intro x
    apply (le_abs_self _).trans
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (hfbd i x) (abs_nonneg (h x))
  let sgn : sys.X → ℝ := fun x => bitSign (if 0 ≤ h x then 0 else 1)
  have hs : BoundedMeasurable sgn := (ns_sign hm).1
  have hsgn : (∫ x, h x * sgn x ∂sys.μ) = ∫ x, |h x| ∂sys.μ := by
    apply integral_congr_ae
    exact Eventually.of_forall (ns_sign hm).2
  have hlt : η / 2 < ∫ x, h x * sgn x ∂sys.μ := by
    rw [hsgn]
    linarith
  have he : ∀ᶠ l in F, η / 2 ≤ T l sgn :=
    ((hw sgn hs).eventually (lt_mem_nhds hlt)).mono fun _ hl => hl.le
  obtain ⟨φ, hφ, hp⟩ := ns_subseq_of_eventually hF he
  refine ⟨φ, h, η / 2, hφ, hm, hi, by positivity, ?_⟩
  exact ⟨hp, ns_ortho sys f hfm hfbd i a b σ ha hb hσ hage hbge hσbd F hF h hm hi hw⟩

/-- Product uniform noise space `Lat k → Set.Icc (0 : ℝ) 1` equipped with i.i.d. Lebesgue measure. -/
abbrev NoiseSpace (k : ℕ) := Lat k → Set.Icc (0 : ℝ) 1

/-- Unit interval uniform probability measure on `Set.Icc (0 : ℝ) 1`. -/
def unitProb : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.comap Subtype.val (volume.restrict (Set.Icc (0 : ℝ) 1))

/-- Product i.i.d. uniform measure on `NoiseSpace k`. -/
def noiseMeasure (k : ℕ) : Measure (NoiseSpace k) :=
  Measure.infinitePi (fun _ : Lat k => unitProb)

/-- Conditionally independent noisy binary observation `Y_g(x, u) ∈ Bit` with
`E[bitSign (Y_g) | x] = c * realTanh (h (actZ S g x))` (Sections 3.1 & 4). -/
def noisyBit {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (c : ℝ) (h : X → ℝ) (g : Lat k) (p : X × NoiseSpace k) : Bit :=
  if (p.2 g).1 ≤ (1 + c * realTanh (h (actZ S g p.1))) / 2 then 0 else 1

private lemma ns_unit_prob : IsProbabilityMeasure unitProb := by
  constructor
  unfold unitProb
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
    Set.image_univ, Subtype.range_coe, Measure.restrict_apply measurableSet_Icc,
    Set.inter_self, Real.volume_Icc]
  norm_num

private lemma ns_noise_prob (k : ℕ) : IsProbabilityMeasure (noiseMeasure k) := by
  letI := ns_unit_prob
  unfold noiseMeasure
  infer_instance

private lemma ns_bit_card : Fintype.card Bit = 2 := by
  let e : Bit ≃ ZMod 2 :=
    { toFun := Bit.val
      invFun := fun x => ⟨x⟩
      left_inv := fun b => by cases b; rfl
      right_inv := fun x => rfl }
  rw [Fintype.card_congr e, ZMod.card]

private lemma ns_bit_sum (u : Bit → ℝ) : ∑ b : Bit, u b = u 0 + u 1 := by
  have he : (Finset.univ : Finset Bit) = {0, 1} := by
    ext b
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact Bit.eq_zero_or_one b
  rw [he, Finset.sum_insert (by simpa using Ne.symm ns_bit_one_ne_zero),
    Finset.sum_singleton]

private lemma ns_perm_pow_meas {X : Type*} [MeasurableSpace X]
    (T : Equiv.Perm X) (hT : Measurable T) (n : ℕ) :
    Measurable (fun x => (T ^ n) x) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact measurable_id
  | succ n ih =>
    rw [pow_succ]
    exact ih.comp hT

private lemma ns_zpow_meas {X : Type*} [MeasurableSpace X]
    (T : X ≃ᵐ X) (n : ℤ) :
    Measurable (fun x => ((T : Equiv.Perm X) ^ n) x) := by
  cases n with
  | ofNat n =>
    simp only [Int.ofNat_eq_coe, zpow_natCast]
    exact ns_perm_pow_meas _ T.measurable n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact ns_perm_pow_meas _ T.symm.measurable (n + 1)

private lemma ns_act_meas {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (g : Lat k) :
    Measurable (actZ S g) := by
  have h : ∀ l : List (Fin k), Measurable (fun x =>
      l.foldl (fun y j => (S j : Equiv.Perm X) ^ (g j) <| y) x) := by
    intro l
    induction l with
    | nil => exact measurable_id
    | cons j l ih => exact ih.comp (ns_zpow_meas (S j) (g j))
  exact h (List.finRange k)

private def ns_q {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (c : ℝ) (h : X → ℝ) (g : Lat k) (x : X) : ℝ :=
  (1 + c * realTanh (h (actZ S g x))) / 2

private lemma ns_q_meas {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (c : ℝ) {h : X → ℝ} (hh : Measurable h)
    (g : Lat k) : Measurable (ns_q S c h g) := by
  have hu := hh.comp (ns_act_meas S g)
  have ht : Measurable (fun x => realTanh (h (actZ S g x))) :=
    (hu.exp.sub hu.neg.exp).div (hu.exp.add hu.neg.exp)
  exact (measurable_const.add (measurable_const.mul ht)).div measurable_const

private lemma ns_q_bounds {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (h : X → ℝ) (g : Lat k) (x : X) :
    0 < ns_q S c h g x ∧ ns_q S c h g x < 1 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp (abs_realTanh_lt_one (h (actZ S g x)))
  unfold ns_q
  constructor <;> nlinarith

private lemma ns_noisy_meas {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (c : ℝ) {h : X → ℝ} (hh : Measurable h)
    (g : Lat k) : Measurable (noisyBit S c h g) := by
  have hleft : Measurable (fun p : X × NoiseSpace k => (p.2 g).1) :=
    measurable_subtype_coe.comp ((measurable_pi_apply g).comp measurable_snd)
  have hright : Measurable (fun p : X × NoiseSpace k => ns_q S c h g p.1) :=
    (ns_q_meas S c hh g).comp measurable_fst
  exact Measurable.ite (measurableSet_le hleft hright) measurable_const measurable_const

private lemma ns_bin_lower {c t : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (ht : |t| < 1) :
    binEntropy ((1 + c) / 2) ≤ binEntropy ((1 + c * t) / 2) := by
  let a := (1 + t) / 2
  let b := (1 - t) / 2
  let p := (1 + c) / 2
  let q := (1 + c * t) / 2
  obtain ⟨ht₁, ht₂⟩ := abs_lt.mp ht
  have ha : 0 ≤ a := by unfold a; linarith
  have hb : 0 ≤ b := by unfold b; linarith
  have hab : a + b = 1 := by unfold a b; ring
  have hp : p ∈ Set.Ici (0 : ℝ) := by
    change 0 ≤ p
    unfold p
    linarith
  have hp' : 1 - p ∈ Set.Ici (0 : ℝ) := by
    change 0 ≤ 1 - p
    unfold p
    linarith
  have h₁ := Real.concaveOn_negMulLog.2 hp hp' ha hb hab
  have h₂ := Real.concaveOn_negMulLog.2 hp' hp ha hb hab
  simp only [smul_eq_mul] at h₁ h₂
  have he₁ : a * p + b * (1 - p) = q := by unfold a b p q; ring
  have he₂ : a * (1 - p) + b * p = 1 - q := by unfold a b p q; ring
  rw [he₁] at h₁
  rw [he₂] at h₂
  change Real.negMulLog p + Real.negMulLog (1 - p) ≤
    Real.negMulLog q + Real.negMulLog (1 - q)
  calc
    _ = (a * Real.negMulLog p + b * Real.negMulLog (1 - p)) +
        (a * Real.negMulLog (1 - p) + b * Real.negMulLog p) := by
      rw [show b = 1 - a by linarith]
      ring
    _ ≤ _ := add_le_add h₁ h₂

private def ns_bern (p : ℝ) (b : Bit) : ℝ :=
  if b = 0 then p else 1 - p

private lemma ns_bern_sum (p : ℝ) : ∑ b : Bit, ns_bern p b = 1 := by
  rw [ns_bit_sum]
  simp only [ns_bern, if_true, ns_bit_one_ne_zero, if_false]
  ring

private lemma ns_bern_entropy (p : ℝ) :
    weightEntropy (ns_bern p) = binEntropy p := by
  unfold weightEntropy binEntropy
  rw [ns_bit_sum]
  simp [ns_bern, ns_bit_one_ne_zero]

private lemma ns_bern_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1) (b : Bit) :
    0 < ns_bern p b := by
  unfold ns_bern
  split
  · exact hp
  · exact sub_pos.mpr hp'

private lemma ns_neglog (x : ℝ) : Real.negMulLog x = x * (-Real.log x) := by
  unfold Real.negMulLog
  ring

open scoped Classical in
private lemma ns_prod_mass {ι : Type*} [Fintype ι] (p : ι → Bit → ℝ)
    (hp : ∀ i, ∑ b, p i b = 1) :
    (∑ y : ι → Bit, ∏ i, p i (y i)) = 1 := by
  classical
  rw [← Fintype.prod_sum]
  simp [hp]

open scoped Classical in
private lemma ns_prod_entropy {ι : Type*} [Fintype ι] (p : ι → Bit → ℝ)
    (hp : ∀ i b, 0 < p i b) (hs : ∀ i, ∑ b, p i b = 1) :
    weightEntropy (fun y : ι → Bit => ∏ i, p i (y i)) =
      ∑ i, weightEntropy (p i) := by
  classical
  let q : ι → ι → Bit → ℝ := fun i j b =>
    if j = i then Real.negMulLog (p j b) else p j b
  have hterm : ∀ y : ι → Bit,
      Real.negMulLog (∏ i, p i (y i)) = ∑ i, ∏ j, q i j (y j) := by
    intro y
    rw [ns_neglog, Real.log_prod (fun i _ => (hp i (y i)).ne'),
      ← Finset.sum_neg_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul _ (fun j => q i j (y j)) (Finset.mem_univ i)]
    have he : (∏ j ∈ Finset.univ.erase i, q i j (y j)) =
        ∏ j ∈ Finset.univ.erase i, p j (y j) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [q, (Finset.mem_erase.mp hj).1]
    rw [he]
    simp only [q, if_true, ns_neglog]
    ring
  unfold weightEntropy
  simp only [hterm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Fintype.prod_sum]
  rw [Finset.prod_eq_single i]
  · simp [q]
  · intro j _ hji
    simp [q, hji, hs]
  · simp

private lemma ns_uniform_cut {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (unitProb {u : Set.Icc (0 : ℝ) 1 | u.1 ≤ t}).toReal = t := by
  have he : Subtype.val '' {u : Set.Icc (0 : ℝ) 1 | u.1 ≤ t} = Set.Icc 0 t := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.property.1, hu⟩
    · intro hx
      exact ⟨⟨x, hx.1, hx.2.trans ht'⟩, hx.2, rfl⟩
  unfold unitProb
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, he,
    Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc le_rfl ht'), Real.volume_Icc,
    sub_zero, ENNReal.toReal_ofReal ht]

private def ns_cut (t : ℝ) (b : Bit) : Set (Set.Icc (0 : ℝ) 1) :=
  {u | (if u.1 ≤ t then (0 : Bit) else 1) = b}

private lemma ns_cut_meas (t : ℝ) (b : Bit) : MeasurableSet (ns_cut t b) := by
  have hm : Measurable (fun u : Set.Icc (0 : ℝ) 1 =>
      if u.1 ≤ t then (0 : Bit) else 1) :=
    Measurable.ite (measurableSet_le measurable_subtype_coe measurable_const)
      measurable_const measurable_const
  exact hm (measurableSet_singleton b)

private lemma ns_cut_mass {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (b : Bit) :
    (unitProb (ns_cut t b)).toReal = ns_bern t b := by
  letI := ns_unit_prob
  have hm : MeasurableSet {u : Set.Icc (0 : ℝ) 1 | u.1 ≤ t} :=
    measurableSet_le measurable_subtype_coe measurable_const
  rcases Bit.eq_zero_or_one b with rfl | rfl
  · have he : ns_cut t 0 = {u : Set.Icc (0 : ℝ) 1 | u.1 ≤ t} := by
      ext u
      by_cases hu : u.1 ≤ t <;> simp [ns_cut, hu, ns_bit_one_ne_zero]
    rw [he, ns_uniform_cut ht ht']
    simp [ns_bern]
  · have he : ns_cut t 1 = {u : Set.Icc (0 : ℝ) 1 | u.1 ≤ t}ᶜ := by
      ext u
      change (if u.1 ≤ t then (0 : Bit) else 1) = 1 ↔ ¬u.1 ≤ t
      by_cases hu : u.1 ≤ t
      · rw [if_pos hu]
        exact iff_of_false (Ne.symm ns_bit_one_ne_zero) (not_not.mpr hu)
      · rw [if_neg hu]
        exact iff_of_true rfl hu
    rw [he, measure_compl hm (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ _)) (measure_ne_top _ _),
      measure_univ, ENNReal.toReal_one, ns_uniform_cut ht ht']
    simp [ns_bern, ns_bit_one_ne_zero]

private lemma ns_noise_cylinder {k : ℕ} (B : Finset (Lat k))
    (s : B → Set (Set.Icc (0 : ℝ) 1)) (hs : ∀ g, MeasurableSet (s g)) :
    (noiseMeasure k {u | ∀ g : B, u g.1 ∈ s g}).toReal =
      ∏ g : B, (unitProb (s g)).toReal := by
  classical
  letI := ns_unit_prob
  let r : NoiseSpace k → (B → Set.Icc (0 : ℝ) 1) := fun u g => u g.1
  have hr : Measurable r := by
    apply measurable_pi_lambda
    intro g
    exact measurable_pi_apply g.1
  have hmap : (noiseMeasure k).map r = Measure.pi (fun _ : B => unitProb) := by
    unfold noiseMeasure
    exact Measure.infinitePi_map_restrict (μ := fun _ : Lat k => unitProb) (I := B)
  have hE : MeasurableSet (Set.pi Set.univ s) := by
    have he : Set.pi Set.univ s = ⋂ g : B, {y : B → Set.Icc (0 : ℝ) 1 | y g ∈ s g} := by
      ext y
      simp [Set.mem_pi]
    rw [he]
    exact MeasurableSet.iInter fun g => (measurable_pi_apply g) (hs g)
  have he : {u : NoiseSpace k | ∀ g : B, u g.1 ∈ s g} =
      r ⁻¹' (Set.pi Set.univ s) := by
    ext u
    simp [r, Set.mem_pi]
  rw [he, ← Measure.map_apply hr hE, hmap, Measure.pi_pi, ENNReal.toReal_prod]

private lemma ns_noise_law {k : ℕ} (sys : CommSystem k)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (h : sys.X → ℝ)
    (B : Finset (Lat k)) (x : sys.X) (y : B → Bit) :
    (noiseMeasure k {u | (fun g : B => noisyBit sys.S c h g.1 (x, u)) = y}).toReal =
      ∏ g : B, ns_bern (ns_q sys.S c h g.1 x) (y g) := by
  let s : B → Set (Set.Icc (0 : ℝ) 1) :=
    fun g => ns_cut (ns_q sys.S c h g.1 x) (y g)
  have he : {u | (fun g : B => noisyBit sys.S c h g.1 (x, u)) = y} =
      {u | ∀ g : B, u g.1 ∈ s g} := by
    ext u
    simp only [Set.mem_setOf_eq, funext_iff]
    rfl
  rw [he, ns_noise_cylinder B s (fun g => ns_cut_meas _ _)]
  apply Finset.prod_congr rfl
  intro g _
  have hp := ns_q_bounds sys.S hc0 hc1 h g.1 x
  exact ns_cut_mass hp.1.le hp.2.le (y g)

private lemma ns_noise_entropy {k : ℕ} (sys : CommSystem k)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (h : sys.X → ℝ)
    (B : Finset (Lat k)) (x : sys.X) :
    (B.card : ℝ) * binEntropy ((1 + c) / 2) ≤
      weightEntropy (fun y : B → Bit =>
        (noiseMeasure k {u | (fun g : B => noisyBit sys.S c h g.1 (x, u)) = y}).toReal) := by
  let p : B → Bit → ℝ := fun g => ns_bern (ns_q sys.S c h g.1 x)
  have hp : ∀ g b, 0 < p g b := by
    intro g b
    have hq := ns_q_bounds sys.S hc0 hc1 h g.1 x
    exact ns_bern_pos hq.1 hq.2 b
  have hs : ∀ g, ∑ b, p g b = 1 := fun g => ns_bern_sum _
  have he : (fun y : B → Bit =>
      (noiseMeasure k {u | (fun g : B => noisyBit sys.S c h g.1 (x, u)) = y}).toReal) =
      (fun y : B → Bit => ∏ g, p g (y g)) :=
    funext (ns_noise_law sys hc0 hc1 h B x)
  have hent : weightEntropy (fun y : B → Bit => ∏ g, p g (y g)) =
      ∑ g, weightEntropy (p g) := by
    convert ns_prod_entropy p hp hs using 2 <;> exact Subsingleton.elim _ _
  rw [he, hent]
  calc
    _ = ∑ _g : B, binEntropy ((1 + c) / 2) := by
      simp [nsmul_eq_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro g _
      unfold p
      rw [ns_bern_entropy]
      exact ns_bin_lower hc0 hc1 (abs_realTanh_lt_one _)

private lemma ns_mass_sum {X α : Type*} [MeasurableSpace X] [Fintype α]
    (μ : Measure X) [IsProbabilityMeasure μ] (A : X → α)
    (hA : ∀ a, MeasurableSet (A ⁻¹' {a})) :
    (∑ a : α, (μ (A ⁻¹' {a})).toReal) = 1 := by
  classical
  let u : α → X → ℝ := fun a => (A ⁻¹' {a}).indicator (fun _ => (1 : ℝ))
  have hi : ∀ a, Integrable (u a) μ := fun a => (integrable_const _).indicator (hA a)
  have he : ∀ a, (∫ x, u a x ∂μ) = (μ (A ⁻¹' {a})).toReal := by
    intro a
    unfold u
    rw [integral_indicator (hA a), setIntegral_const]
    simp [Measure.real, smul_eq_mul]
  have hsum : ∀ x, ∑ a, u a x = 1 := by
    intro x
    simp [u, Set.indicator]
  calc
    _ = ∑ a, ∫ x, u a x ∂μ := Finset.sum_congr rfl fun a _ => (he a).symm
    _ = ∫ x, ∑ a, u a x ∂μ := (ns_integral_sum μ _ u hi).2.symm
    _ = 1 := by simp [hsum]

private lemma ns_gibbs_scalar {p r w : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hw : 0 < w) :
    Real.negMulLog p + p * (-Real.log w) ≤
      p * (-Real.log r) + (r / w - p) := by
  have ht : 0 < r / w / p := by positivity
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht) hp.le
  rw [Real.log_div (by positivity) hp.ne', Real.log_div hr.ne' hw.ne'] at h
  have he : p * (r / w / p - 1) = r / w - p := by
    field_simp
    <;> ring
  rw [he] at h
  rw [ns_neglog]
  linarith

private lemma ns_entropy_row {X β : Type*} [MeasurableSpace X] [Fintype β]
    (ν : Measure X) [IsFiniteMeasure ν] (p : X → β → ℝ) (C : ℝ)
    (hi : ∀ y, Integrable (fun x => p x y) ν)
    (hp : ∀ x y, 0 < p x y) (hs : ∀ x, ∑ y, p x y = 1)
    (hC : ∀ x, C ≤ weightEntropy (p x)) :
    Real.negMulLog (ν Set.univ).toReal + (ν Set.univ).toReal * C ≤
      ∑ y, Real.negMulLog (∫ x, p x y ∂ν) := by
  classical
  let w := (ν Set.univ).toReal
  let r : β → ℝ := fun y => ∫ x, p x y ∂ν
  by_cases hz : ν Set.univ = 0
  · have hν : ν = 0 := Measure.measure_univ_eq_zero.mp hz
    subst ν
    simp [ns_neglog]
  have hw : 0 < w := ENNReal.toReal_pos hz (measure_ne_top _ _)
  have hr : ∀ y, 0 < r y := by
    intro y
    have hn : 0 ≤ r y := integral_nonneg (fun x => (hp x y).le)
    apply lt_of_le_of_ne hn
    intro he
    have hae : (fun x => p x y) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => (hp x y).le) (hi y)).mp he.symm
    have hfalse : ∀ᵐ _x ∂ν, False := by
      filter_upwards [hae] with x hx
      exact (hp x y).ne' hx
    rw [ae_iff] at hfalse
    exact hz (by simpa using hfalse)
  let v : β → X → ℝ := fun y x =>
    p x y * (-Real.log (r y)) + (r y / w - p x y)
  have hiv : ∀ y, Integrable (v y) ν := fun y =>
    ((hi y).mul_const _).add ((integrable_const _).sub (hi y))
  have hpoint : ∀ x, C + (-Real.log w) ≤ ∑ y, v y x := by
    intro x
    calc
      _ ≤ weightEntropy (p x) + (∑ y, p x y) * (-Real.log w) := by
        rw [hs, one_mul]
        exact add_le_add_left (hC x) _
      _ = ∑ y, (Real.negMulLog (p x y) + p x y * (-Real.log w)) := by
        unfold weightEntropy
        rw [Finset.sum_mul, Finset.sum_add_distrib]
      _ ≤ _ := Finset.sum_le_sum fun y _ => ns_gibbs_scalar (hp x y) (hr y) hw
  have hint : ∀ y, (∫ x, v y x ∂ν) = Real.negMulLog (r y) := by
    intro y
    have hsub : Integrable (fun x => r y / w - p x y) ν :=
      (integrable_const _).sub (hi y)
    unfold v
    rw [integral_add ((hi y).mul_const _) hsub,
      integral_mul_const, integral_sub (integrable_const _) (hi y), integral_const,
      smul_eq_mul, ns_neglog]
    change r y * (-Real.log (r y)) + (w * (r y / w) - r y) =
      r y * (-Real.log (r y))
    have he : w * (r y / w) = r y := by field_simp
    rw [he, sub_self, add_zero]
  have hsum := ns_integral_sum ν Finset.univ v hiv
  calc
    _ = ∫ _ : X, C + (-Real.log w) ∂ν := by
      rw [integral_const, smul_eq_mul, ns_neglog]
      change w * (-Real.log w) + w * C = w * (C + -Real.log w)
      ring
    _ ≤ ∫ x, ∑ y, v y x ∂ν := integral_mono (integrable_const _) hsum.1 hpoint
    _ = ∑ y, Real.negMulLog (r y) := by
      rw [hsum.2]
      exact Finset.sum_congr rfl fun y _ => hint y
    _ = _ := rfl

private lemma ns_joint_mass {X Ω α β : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure X) [IsProbabilityMeasure μ] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (A : X → α) (Y : X × Ω → β)
    (a : α) (y : β) (ha : MeasurableSet (A ⁻¹' {a}))
    (hy : MeasurableSet (Y ⁻¹' {y})) :
    ((μ.prod ρ) ((fun p => (A p.1, Y p)) ⁻¹' {(a, y)})).toReal =
      ∫ x in A ⁻¹' {a}, (ρ {u | Y (x, u) = y}).toReal ∂μ := by
  classical
  let E := (fun p : X × Ω => (A p.1, Y p)) ⁻¹' {(a, y)}
  have he : E = (Prod.fst ⁻¹' (A ⁻¹' {a})) ∩ (Y ⁻¹' {y}) := by
    ext p
    simp [E]
  have hE : MeasurableSet E := by
    rw [he]
    exact (measurable_fst ha).inter hy
  let v := E.indicator (fun _ => (1 : ℝ))
  have hi : Integrable v (μ.prod ρ) := (integrable_const _).indicator hE
  have hslice : ∀ x, (∫ u, v (x, u) ∂ρ) =
      (A ⁻¹' {a}).indicator (fun x => (ρ {u | Y (x, u) = y}).toReal) x := by
    intro x
    by_cases hx : A x = a
    · have hyx : MeasurableSet {u | Y (x, u) = y} :=
        (measurable_const.prodMk measurable_id) hy
      have hv : (fun u => v (x, u)) =
          {u | Y (x, u) = y}.indicator (fun _ => (1 : ℝ)) := by
        funext u
        simp [v, E, Set.indicator, hx]
      rw [hv, integral_indicator hyx, setIntegral_const]
      simp [hx, Measure.real, smul_eq_mul]
    · have hv : (fun u => v (x, u)) = fun _ => (0 : ℝ) := by
        funext u
        simp [v, E, Set.indicator, hx]
      rw [hv]
      simp [hx]
  calc
    _ = ∫ p, v p ∂(μ.prod ρ) := by
      unfold v
      rw [integral_indicator hE, setIntegral_const]
      simp [E, Measure.real, smul_eq_mul]
    _ = ∫ x, ∫ u, v (x, u) ∂ρ ∂μ := by
      have hv : BoundedMeasurable v := by
        refine ⟨measurable_const.indicator hE, 1, ?_⟩
        intro p
        by_cases hp : p ∈ E <;> simp [v, hp]
      exact (ns_fubini_bm μ ρ hv).2.2
    _ = _ := by
      simp only [hslice]
      rw [integral_indicator ha]

private lemma ns_entropy_joint_lower {X Ω α β : Type*}
    [MeasurableSpace X] [MeasurableSpace Ω] [Fintype α] [Fintype β]
    (μ : Measure X) [IsProbabilityMeasure μ] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (A : X → α) (Y : X × Ω → β) (C : ℝ)
    (hA : ∀ a, MeasurableSet (A ⁻¹' {a}))
    (hY : ∀ y, MeasurableSet (Y ⁻¹' {y}))
    (hp : ∀ x y, 0 < (ρ {u | Y (x, u) = y}).toReal)
    (hC : ∀ x, C ≤ weightEntropy (fun y => (ρ {u | Y (x, u) = y}).toReal)) :
    shannonEntropy μ A + C ≤
      shannonEntropy (μ.prod ρ) (fun p => (A p.1, Y p)) := by
  classical
  let p : X → β → ℝ := fun x y => (ρ {u | Y (x, u) = y}).toReal
  have hs : ∀ x, ∑ y, p x y = 1 := by
    intro x
    exact ns_mass_sum ρ (fun u => Y (x, u))
      (fun y => (measurable_const.prodMk measurable_id) (hY y))
  have hi : ∀ y, Integrable (fun x => p x y) μ := by
    intro y
    let v := (Y ⁻¹' {y}).indicator (fun _ => (1 : ℝ))
    have hv : Integrable v (μ.prod ρ) := (integrable_const _).indicator (hY y)
    have he : (fun x => p x y) = fun x => ∫ u, v (x, u) ∂ρ := by
      funext x
      have hm : MeasurableSet {u | Y (x, u) = y} :=
        (measurable_const.prodMk measurable_id) (hY y)
      have he' : (fun u => v (x, u)) =
          {u | Y (x, u) = y}.indicator (fun _ => (1 : ℝ)) := by
        funext u
        simp [v, Set.indicator]
      rw [he', integral_indicator hm, setIntegral_const]
      simp [p, Measure.real, smul_eq_mul]
    rw [he]
    have hvb : BoundedMeasurable v := by
      refine ⟨measurable_const.indicator (hY y), 1, ?_⟩
      intro q
      by_cases hq : q ∈ Y ⁻¹' {y} <;> simp only [v, Set.indicator, hq] <;> simp
    exact (ns_fubini_bm μ ρ hvb).2.1
  have hrow : ∀ a : α,
      Real.negMulLog (μ (A ⁻¹' {a})).toReal + (μ (A ⁻¹' {a})).toReal * C ≤
      ∑ y : β, Real.negMulLog
        ((μ.prod ρ) ((fun q => (A q.1, Y q)) ⁻¹' {(a, y)})).toReal := by
    intro a
    have hr := ns_entropy_row (μ.restrict (A ⁻¹' {a})) p C
      (fun y => (hi y).restrict) hp hs hC
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hr
    apply hr.trans
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro y _
    rw [ns_joint_mass μ ρ A Y a y (hA a) (hY y)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hrow a)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ns_mass_sum μ A hA, one_mul] at hsum
  unfold shannonEntropy
  rw [Fintype.sum_prod_type]
  exact hsum

/-- Mutual information upper bound for conditionally independent noisy signs (Sections 3.1 & 4):
for `0 < c < 1`, any finite `B : Finset (Lat k)`, and any finite-valued measurable observation
`A : sys.X → α`,
`H(A) - H(A | Y|_B) ≤ |B| * (log 2 - H₂((1 + c) / 2))`. -/
theorem noisyBit_mutual_info_bound {k : ℕ} (sys : CommSystem k)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (h : sys.X → ℝ) (hh : Measurable h)
    (B : Finset (Lat k)) {α : Type*} [Fintype α]
    (A : sys.X → α) (hA : ∀ a : α, MeasurableSet (A ⁻¹' {a})) :
    shannonEntropy sys.μ A -
      condShannonEntropy (sys.μ.prod (noiseMeasure k)) (A ∘ Prod.fst)
        (fun p (g : B) => noisyBit sys.S c h g.1 p) ≤
      (B.card : ℝ) * (Real.log 2 - binEntropy ((1 + c) / 2)) := by
  classical
  letI := ns_noise_prob k
  letI : Nonempty (B → Bit) := ⟨fun _ => 0⟩
  let Y : sys.X × NoiseSpace k → B → Bit :=
    fun p g => noisyBit sys.S c h g.1 p
  have hY : ∀ y, MeasurableSet (Y ⁻¹' {y}) := by
    intro y
    have he : Y ⁻¹' {y} = ⋂ g : B, {p | noisyBit sys.S c h g.1 p = y g} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter,
        Set.mem_setOf_eq, funext_iff]
      rfl
    rw [he]
    exact MeasurableSet.iInter fun g =>
      (ns_noisy_meas sys.S c hh g.1) (measurableSet_singleton (y g))
  have hp : ∀ x y, 0 < (noiseMeasure k {u | Y (x, u) = y}).toReal := by
    intro x y
    unfold Y
    rw [ns_noise_law sys hc0 hc1 h B x y]
    apply Finset.prod_pos
    intro g _
    have hq := ns_q_bounds sys.S hc0 hc1 h g.1 x
    exact ns_bern_pos hq.1 hq.2 _
  have hlow := ns_entropy_joint_lower sys.μ (noiseMeasure k) A Y
    ((B.card : ℝ) * binEntropy ((1 + c) / 2)) hA hY hp
    (ns_noise_entropy sys hc0 hc1 h B)
  have hu := shannonEntropy_le_log_card (sys.μ.prod (noiseMeasure k)) Y hY
  have hcard : Real.log (Fintype.card (B → Bit) : ℝ) =
      (B.card : ℝ) * Real.log 2 := by
    rw [Fintype.card_fun, ns_bit_card, Fintype.card_coe]
    push_cast
    rw [Real.log_pow]
  rw [hcard] at hu
  change shannonEntropy sys.μ A -
    (shannonEntropy (sys.μ.prod (noiseMeasure k)) (fun p => (A p.1, Y p)) -
      shannonEntropy (sys.μ.prod (noiseMeasure k)) Y) ≤ _
  linarith

end SimplexParity
end
