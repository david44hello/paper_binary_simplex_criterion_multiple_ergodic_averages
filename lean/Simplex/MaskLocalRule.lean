-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.InvertD
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory Finset BigOperators
namespace SimplexParity

private lemma mask_one_ne_zero : (1 : Bit) ≠ 0 := by
  decide

private lemma mask_sign_zero : bitSign 0 = 1 := by
  simp [bitSign]

private lemma mask_sign_one : bitSign 1 = -1 := by
  simp [bitSign, mask_one_ne_zero]

private lemma mask_sign_abs (a : Bit) : |bitSign a| = 1 := by
  unfold bitSign
  split <;> simp

private lemma mask_sign_add (a b : Bit) :
    bitSign (a + b) = bitSign a * bitSign b := by
  rcases Bit.eq_zero_or_one a with rfl | rfl <;>
    rcases Bit.eq_zero_or_one b with rfl | rfl <;>
    simp only [zero_add, add_zero, Bit.add_self, mask_sign_zero, mask_sign_one,
      one_mul, mul_one, neg_mul, mul_neg, neg_neg]

private lemma mask_sign_sum {ι : Type*} (s : Finset ι) (f : ι → Bit) :
    bitSign (∑ i ∈ s, f i) = ∏ i ∈ s, bitSign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mask_sign_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, mask_sign_add, ih]

private lemma mask_meas_sum {X ι M : Type*} [MeasurableSpace X]
    [AddCommMonoid M] [MeasurableSpace M] [MeasurableAdd₂ M]
    (s : Finset ι) (f : ι → X → M) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact measurable_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

private lemma mask_meas_sign : Measurable bitSign :=
  measurable_of_countable bitSign

private lemma mask_integrable_sign {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → Bit} (hf : Measurable f) :
    Integrable (fun x => bitSign (f x)) μ := by
  refine (integrable_const (μ := μ) (1 : ℝ)).mono'
    (mask_meas_sign.comp hf).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    simp [Function.comp_def, Real.norm_eq_abs, mask_sign_abs]

private lemma mask_integral_sum {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ i, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have aux : ∀ t : Finset ι,
      Integrable (fun x => ∑ i ∈ t, f i x) μ ∧
      (∫ x, ∑ i ∈ t, f i x ∂μ) = ∑ i ∈ t, ∫ x, f i x ∂μ := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      refine ⟨(hf i).add ih.1, ?_⟩
      rw [integral_add (hf i) ih.1, ih.2]
  exact (aux s).2

private lemma mask_meas_cylinder {k : ℕ} (F : Finset (Lat k)) (pat : F → Bit) :
    MeasurableSet {w : BinField k | restrictField F w = pat} := by
  have hm : Measurable (restrictField F) := by
    apply measurable_pi_iff.mpr
    intro g
    exact measurable_pi_apply g.val
  exact hm (measurableSet_singleton pat)

private lemma mask_meas_add {k : ℕ} :
    Measurable (fun p : BinField k × BinField k => p.1 + p.2) := by
  apply measurable_pi_iff.mpr
  intro i
  have hi : Measurable (fun w : BinField k => w i) := measurable_pi_apply i
  exact (hi.comp measurable_fst).add (hi.comp measurable_snd)

private lemma mask_walsh_indicator {k : ℕ} (F : Finset (Lat k))
    (pat : F → Bit) (p : BinField k) (hp : ∀ g : F, p g.val = pat g)
    (w : BinField k) :
    Set.indicator {u : BinField k | restrictField F u = pat}
        (fun _ => (1 : ℝ)) w =
      (2 : ℝ)⁻¹ ^ F.card *
        ∑ E ∈ F.powerset,
          bitSign (∑ g ∈ E, p g) * bitSign (∑ g ∈ E, w g) := by
  classical
  calc
    _ = ∏ g ∈ F, ((2 : ℝ)⁻¹ * (bitSign (p g + w g) + 1)) := by
      by_cases hw : w ∈ {u : BinField k | restrictField F u = pat}
      · rw [Set.indicator_of_mem hw]
        symm
        apply Finset.prod_eq_one
        intro g hg
        have he : w g = p g :=
          (congrFun (show restrictField F w = pat from hw) ⟨g, hg⟩).trans
            (hp ⟨g, hg⟩).symm
        rw [he, Bit.add_self, mask_sign_zero]
        norm_num
      · rw [Set.indicator_of_notMem hw]
        symm
        have hex : ∃ g ∈ F, w g ≠ p g := by
          by_contra h
          apply hw
          change restrictField F w = pat
          funext g
          have he : w g.val = p g.val := by
            by_contra hne
            exact h ⟨g.val, g.property, hne⟩
          exact he.trans (hp g)
        obtain ⟨g, hg, hne⟩ := hex
        apply Finset.prod_eq_zero hg
        have hn : p g + w g ≠ 0 := by
          intro he
          apply hne
          calc
            w g = p g + (p g + w g) := by
              rw [← add_assoc, Bit.add_self, zero_add]
            _ = p g := by rw [he, add_zero]
        have hone := (Bit.eq_zero_or_one (p g + w g)).resolve_left hn
        rw [hone, mask_sign_one, neg_add_cancel, mul_zero]
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_add]
      congr 1
      apply Finset.sum_congr rfl
      intro E _
      rw [Finset.prod_const_one, mul_one, ← mask_sign_sum,
        Finset.sum_add_distrib, mask_sign_add]

/-- Character-expansion criterion for independent fair bits on a finite set `F ⊆ ℤ^k`
(Section 5.1, Theorem 5.2):
if a probability measure `ν` on `BinField k` satisfies `∫ w, bitSign (∑ g ∈ E, w g) ∂ν = 0`
for every nonempty subset `E ⊆ F`, then every pattern `pat : F → Bit` has probability `2^{-|F|}`. -/
theorem indepFair_of_char_vanish {k : ℕ} (ν : Measure (BinField k)) [IsProbabilityMeasure ν]
    (F : Finset (Lat k))
    (hchar : ∀ E : Finset (Lat k), E ⊆ F → E.Nonempty →
      ∫ w, bitSign (∑ g ∈ E, w g) ∂ν = 0) :
    ∀ pat : F → Bit, ν {w : BinField k | restrictField F w = pat} = (2 : ENNReal)⁻¹ ^ F.card := by
  classical
  intro pat
  let p : BinField k := fun g => if h : g ∈ F then pat ⟨g, h⟩ else 0
  have hp (g : F) : p g.val = pat g := by
    simp [p, g.property]
  let C := {w : BinField k | restrictField F w = pat}
  have hC : MeasurableSet C := mask_meas_cylinder F pat
  let term : Finset (Lat k) → BinField k → ℝ := fun E w =>
    bitSign (∑ g ∈ E, p g) * bitSign (∑ g ∈ E, w g)
  have hi (E : Finset (Lat k)) : Integrable (term E) ν := by
    have hm : Measurable (fun w : BinField k => ∑ g ∈ E, w g) :=
      mask_meas_sum E (fun g (w : BinField k) => w g)
        (fun g => measurable_pi_apply g)
    exact (mask_integrable_sign ν hm).const_mul _
  have hsum : (∑ E ∈ F.powerset, ∫ w, term E w ∂ν) = 1 := by
    rw [Finset.sum_eq_single (∅ : Finset (Lat k))]
    · simp [term, mask_sign_zero, integral_const, Measure.real]
    · intro E hE hn
      dsimp only [term]
      rw [integral_const_mul,
        hchar E (Finset.mem_powerset.mp hE) (Finset.nonempty_iff_ne_empty.mpr hn),
        mul_zero]
    · simp
  have heq : C.indicator (fun _ => (1 : ℝ)) =
      fun w : BinField k => (2 : ℝ)⁻¹ ^ F.card * ∑ E ∈ F.powerset, term E w := by
    funext w
    exact mask_walsh_indicator F pat p hp w
  have hreal : (ν C).toReal = (2 : ℝ)⁻¹ ^ F.card := by
    calc
      (ν C).toReal = ∫ w, C.indicator (fun _ => (1 : ℝ)) w ∂ν := by
        rw [integral_indicator hC, setIntegral_const, smul_eq_mul, mul_one]
        <;> rfl
      _ = _ := by
        rw [heq, integral_const_mul, mask_integral_sum ν F.powerset term hi,
          hsum, mul_one]
  have hrhs : ((2 : ENNReal)⁻¹ ^ F.card).toReal = (2 : ℝ)⁻¹ ^ F.card := by
    simp
  have hfin : (2 : ENNReal)⁻¹ ^ F.card ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.toReal_top] at hrhs
    exact (ne_of_gt (show 0 < (2 : ℝ)⁻¹ ^ F.card by positivity)) hrhs.symm
  change ν C = _
  exact (ENNReal.ofReal_toReal (measure_ne_top ν C)).symm.trans
    ((congrArg ENNReal.ofReal (hreal.trans hrhs.symm)).trans
      (ENNReal.ofReal_toReal hfin))

/-- Adding an independent binary field `v` preserves `IndepFairOn k _ S` (Section 5.1):
if `μ₁` and `μ₂` are probability measures on `BinField k` and `μ₂` has `IndepFairOn k μ₂ S`,
then the convolution `(μ₁.prod μ₂).map (fun p => p.1 + p.2)` has `IndepFairOn k _ S`. -/
theorem indepFairOn_add_indep {k : ℕ} (μ₁ μ₂ : Measure (BinField k))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {S : Set (Lat k)} (hfair : IndepFairOn k μ₂ S) :
    IndepFairOn k ((μ₁.prod μ₂).map (fun p : BinField k × BinField k => p.1 + p.2)) S := by
  classical
  intro F hFS pat
  have hm := mask_meas_add (k := k)
  have hs := mask_meas_cylinder F pat
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  have he (w : BinField k) :
      Prod.mk w ⁻¹' ((fun p : BinField k × BinField k => p.1 + p.2) ⁻¹'
        {u : BinField k | restrictField F u = pat}) =
      {v : BinField k | restrictField F v = pat - restrictField F w} := by
    ext v
    change restrictField F w + restrictField F v = pat ↔
      restrictField F v = pat - restrictField F w
    rw [add_comm, eq_sub_iff_add_eq]
  simp_rw [he, hfair F hFS]
  simp [lintegral_const]

private lemma mask_meas_parity (k n : ℕ) :
    Measurable (simplexParity k n) := by
  unfold simplexParity
  exact mask_meas_sum (simplexSet k n)
    (fun i (w : BinField k) => w (fun j => (i j : ℤ)))
    (fun i => measurable_pi_apply _)

private lemma mask_parity_add (k n : ℕ) (w v : BinField k) :
    simplexParity k n (w + v) = simplexParity k n w + simplexParity k n v := by
  simp only [simplexParity, Pi.add_apply, Finset.sum_add_distrib]

private lemma mask_avg_abs_le (k N : ℕ) (w : BinField k) :
    |simplexAvg k N w| ≤ 1 := by
  unfold simplexAvg
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ))]
  have hs : |∑ n ∈ Finset.Icc 1 N, bitSign (simplexParity k n w)| ≤ (N : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp [mask_sign_abs, Nat.card_Icc]
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  rcases Nat.eq_zero_or_pos N with he | hn
  · simp [he]
  · have hne : (N : ℝ) ≠ 0 := by positivity
    rw [one_div, inv_mul_cancel₀ hne]

private lemma mask_integral_limit {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : ℕ → X → ℝ)
    (hf : ∀ n, Measurable (f n))
    (hb : ∀ n x, |f n x| ≤ 1)
    (hc : ∀ᵐ x ∂μ, ∃ L : ℝ, Tendsto (fun n => f n x) atTop (𝓝 L)) :
    ∃ L : ℝ, Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 L) := by
  classical
  have hint (n : ℕ) : Integrable (f n) μ := by
    refine (integrable_const (μ := μ) (1 : ℝ)).mono'
      (hf n).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact hb n x
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let G (N : ℕ) : Set X :=
    ⋂ m : ℕ, ⋂ n : ℕ, {x | dist (f (max N m) x) (f (max N n) x) < ε / 2}
  have hG (N : ℕ) : MeasurableSet (G N) := by
    exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun n =>
      measurableSet_lt ((hf (max N m)).dist (hf (max N n))) measurable_const
  have hmem (N : ℕ) (x : X) :
      x ∈ G N ↔ ∀ m ≥ N, ∀ n ≥ N, dist (f m x) (f n x) < ε / 2 := by
    simp only [G, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · intro h m hm n hn
      simpa only [max_eq_right hm, max_eq_right hn] using h m n
    · intro h m n
      exact h _ (le_max_left _ _) _ (le_max_left _ _)
  have hmono : Monotone G := by
    intro i j hij x hx
    apply (hmem j x).mpr
    intro m hm n hn
    exact (hmem i x).mp hx m (hij.trans hm) n (hij.trans hn)
  have hfull : (⋃ N, G N) =ᵐ[μ] (Set.univ : Set X) := by
    filter_upwards [hc] with x hx
    obtain ⟨L, hL⟩ := hx
    obtain ⟨N, hN⟩ :=
      Metric.cauchySeq_iff.mp hL.cauchySeq (ε / 2) (half_pos hε)
    exact ⟨fun _ => Set.mem_univ x,
      fun _ => Set.mem_iUnion.mpr ⟨N, (hmem N x).mpr hN⟩⟩
  have hu : μ (⋃ N, G N) = 1 := by
    rw [measure_congr hfull, measure_univ]
  have ht : Tendsto (fun N => (μ (G N)).toReal) atTop (𝓝 1) := by
    have ht' := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hu] at ht'
    simpa only [Function.comp_def, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht'
  have hlarge : ∀ᶠ N : ℕ in atTop, 1 - ε / 4 < (μ (G N)).toReal :=
    ht.eventually (Ioi_mem_nhds (by linarith : 1 - ε / 4 < 1))
  obtain ⟨N, hN⟩ := hlarge.exists
  have hadd : (μ (G N)).toReal + (μ (G N)ᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl (hG N), measure_univ, ENNReal.toReal_one]
  have hsmall : (μ (G N)ᶜ).toReal < ε / 4 := by linarith
  refine ⟨N, ?_⟩
  intro m hm n hn
  have h1 : Integrable (fun _ : X => ε / 2) μ := integrable_const _
  have h2 : Integrable ((G N)ᶜ.indicator (fun _ : X => (2 : ℝ))) μ :=
    (integrable_const _).indicator (hG N).compl
  rw [dist_eq_norm, ← integral_sub (hint m) (hint n)]
  refine lt_of_le_of_lt (norm_integral_le_integral_norm _) ?_
  refine lt_of_le_of_lt (integral_mono ((hint m).sub (hint n)).norm
    (h1.add h2) ?_) ?_
  · intro x
    change ‖f m x - f n x‖ ≤
      ε / 2 + (G N)ᶜ.indicator (fun _ : X => (2 : ℝ)) x
    by_cases hx : x ∈ G N
    · rw [Set.indicator_of_notMem (show x ∉ (G N)ᶜ from
        fun h => h hx), add_zero, ← dist_eq_norm]
      exact ((hmem N x).mp hx m hm n hn).le
    · rw [Set.indicator_of_mem (show x ∈ (G N)ᶜ from hx),
        Real.norm_eq_abs, sub_eq_add_neg]
      apply (abs_add_le _ _).trans
      rw [abs_neg]
      linarith [hb m x, hb n x]
  · change (∫ x, ε / 2 + (G N)ᶜ.indicator (fun _ : X => (2 : ℝ)) x ∂μ) < ε
    rw [integral_add h1 h2, integral_indicator (hG N).compl,
      integral_const, setIntegral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    linarith

private lemma mask_remove_initial_error (a b : ℕ → ℝ) (N₀ : ℕ) (η L : ℝ)
    (hη : 0 < η) (he : ∀ n, N₀ ≤ n → b n = η * a n)
    (hc : Tendsto (fun N : ℕ =>
      (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, b n) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ =>
      (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, a n) atTop (𝓝 (L / η)) := by
  let C := ∑ n ∈ Finset.Icc 1 N₀, (b n - η * a n)
  have ht0 : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun N : ℕ => (1 / (N : ℝ)) * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using ht0.mul_const C
  have hu : Tendsto (fun N : ℕ =>
      ((1 / (N : ℝ)) * (∑ n ∈ Finset.Icc 1 N, b n) -
        (1 / (N : ℝ)) * C) / η) atTop (𝓝 (L / η)) := by
    simpa only [sub_zero] using (hc.sub ht).div_const η
  apply hu.congr'
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have heq : C = (∑ n ∈ Finset.Icc 1 N, b n) -
      η * ∑ n ∈ Finset.Icc 1 N, a n := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_subset
    · intro n hn
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
      exact Finset.mem_Icc.mpr ⟨h1, h2.trans hN⟩
    · intro n hn hnot
      have h1 := (Finset.mem_Icc.mp hn).1
      have hn₀ : N₀ ≤ n := by
        by_contra h
        exact hnot (Finset.mem_Icc.mpr ⟨h1, (lt_of_not_ge h).le⟩)
      rw [he n hn₀, sub_self]
  rw [div_eq_iff hη.ne', heq, ← mul_sub, sub_sub_cancel,
    mul_comm η, ← mul_assoc]

/-- Adding an independent binary field `v` with constant strictly positive expected simplex sign
for all large `n` preserves failure of a.e. simplex-average convergence (end of Section 5.1):
if `ν₁` fails `ConvergesAE ν₁ (simplexAvg k)`, `ν₂` is a probability measure on `BinField k`
with `∃ N₀, ∃ η > 0, ∀ n ≥ N₀, ∫ v, bitSign (simplexParity k n v) ∂ν₂ = η`,
then the convolution `(ν₁.prod ν₂).map (· + ·)` also fails `ConvergesAE _ (simplexAvg k)`. -/
theorem not_convergesAE_add_pos_mean {k : ℕ}
    (ν₁ ν₂ : Measure (BinField k)) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hfail : ¬ ConvergesAE ν₁ (simplexAvg k))
    (N₀ : ℕ) (η : ℝ) (hη : 0 < η)
    (hmean : ∀ n : ℕ, N₀ ≤ n → ∫ v, bitSign (simplexParity k n v) ∂ν₂ = η) :
    ¬ ConvergesAE ((ν₁.prod ν₂).map (fun p : BinField k × BinField k => p.1 + p.2))
        (simplexAvg k) := by
  classical
  intro h
  unfold ConvergesAE at h
  have hp := ae_of_ae_map (mask_meas_add (k := k)).aemeasurable h
  apply hfail
  unfold ConvergesAE
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with w hw
  have hwadd : Measurable (fun v : BinField k => w + v) := by
    apply measurable_pi_iff.mpr
    intro i
    change Measurable (fun v : BinField k => w i + v i)
    exact measurable_const.add (measurable_pi_apply i)
  let f : ℕ → BinField k → ℝ :=
    fun n v => bitSign (simplexParity k n (w + v))
  have hf (n : ℕ) : Measurable (f n) :=
    mask_meas_sign.comp ((mask_meas_parity k n).comp hwadd)
  have hi (n : ℕ) : Integrable (f n) ν₂ :=
    mask_integrable_sign ν₂ ((mask_meas_parity k n).comp hwadd)
  have hm (N : ℕ) : Measurable (fun v : BinField k => simplexAvg k N (w + v)) := by
    unfold simplexAvg
    exact measurable_const.mul (mask_meas_sum (Finset.Icc 1 N) f hf)
  obtain ⟨L, hL⟩ := mask_integral_limit ν₂
    (fun N v => simplexAvg k N (w + v)) hm
    (fun N v => mask_avg_abs_le k N (w + v)) hw
  let a : ℕ → ℝ := fun n => bitSign (simplexParity k n w)
  let b : ℕ → ℝ := fun n => ∫ v, f n v ∂ν₂
  have he (n : ℕ) (hn : N₀ ≤ n) : b n = η * a n := by
    have hfactor (v : BinField k) :
        f n v = a n * bitSign (simplexParity k n v) := by
      dsimp only [f, a]
      rw [mask_parity_add, mask_sign_add]
    dsimp only [b]
    simp_rw [hfactor]
    rw [integral_const_mul, hmean n hn, mul_comm]
  refine ⟨L / η, ?_⟩
  apply mask_remove_initial_error a b N₀ η L hη he
  apply hL.congr'
  exact Eventually.of_forall fun N => by
    change (∫ v, (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, f n v ∂ν₂) =
      (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, b n
    rw [integral_const_mul, mask_integral_sum ν₂ (Finset.Icc 1 N) f hi]
    <;> rfl

private lemma mask_pair_thin {k R : ℕ} (hk : 2 ≤ k) (hR : 1 ≤ R)
    (F : Finset (Lat k)) (hF : F.card ≤ 2) :
    ThinProj k R (↑F : Set (Lat k)) := by
  intro E hE
  have hEF : E ⊆ F := hE
  rcases E.eq_empty_or_nonempty with he | he
  · simp [he]
  calc
    E.card ≤ F.card := Finset.card_le_card hEF
    _ ≤ 2 := hF
    _ ≤ k := hk
    _ = ∑ _i : Fin k, (1 : ℕ) := by simp
    _ ≤ ∑ i : Fin k, (E.image (dropCoord i)).card := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.card_pos.mpr (he.image (dropCoord i))
    _ ≤ R * ∑ i : Fin k, (E.image (dropCoord i)).card :=
      Nat.le_mul_of_pos_left _ hR

private lemma mask_common_period {k : ℕ} {K : Set (BinField k)}
    (hsub : IsSubshift k K) (hmin : IsMinimalSubshift k K)
    (w : BinField k) (hw : w ∈ K) (g : Lat k) (hgw : shift g w = w) :
    ∀ u ∈ K, shift g u = u := by
  let P : Set (BinField k) := K ∩ {u | shift g u = u}
  have hc : Continuous (shift g) := by
    exact continuous_pi fun i => continuous_apply (i + g)
  have hclosed : IsClosed P :=
    hsub.1.inter (isClosed_eq hc continuous_id)
  have hstay (a : Lat k) {u : BinField k} (hu : u ∈ P) : shift a u ∈ P := by
    refine ⟨?_, ?_⟩
    · rw [← hsub.2.2 a]
      exact ⟨u, hu.1, rfl⟩
    · change shift g (shift a u) = shift a u
      calc
        shift g (shift a u) = shift a (shift g u) := by
          funext i
          simp only [shift, add_assoc, add_comm g a]
        _ = shift a u := congrArg (shift a) hu.2
  have hinv (a : Lat k) : shift a '' P = P := by
    apply Set.Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      exact hstay a hu
    · intro u hu
      refine ⟨shift (-a) u, hstay (-a) hu, ?_⟩
      funext i
      simp [shift, add_assoc]
  have he : P = K :=
    hmin P hclosed ⟨w, hw, hgw⟩ (fun _ hu => hu.1) hinv
  intro u hu
  have huP : u ∈ P := by
    rw [he]
    exact hu
  exact huP.2

/-- Aperiodicity from fair pair laws (end of Section 5.1, Theorem 5.2):
if `k ≥ 2`, `(K, ν)` is a minimal subshift with `ν Kᶜ = 0`, and `IndepFairOn k ν S` holds
for every `ThinProj k R S` (`R ≥ 1`), then `K` is a free subshift (`IsFreeSubshift k K`). -/
theorem isFreeSubshift_of_indepFairOn_thinProj {k R : ℕ} (hk : 2 ≤ k) (hR : 1 ≤ R)
    {K : Set (BinField k)} {ν : Measure (BinField k)}
    (hsub : IsSubshift k K) (hmin : IsMinimalSubshift k K)
    [IsProbabilityMeasure ν] (hsupp : ν Kᶜ = 0)
    (hfair : ∀ S : Set (Lat k), ThinProj k R S → IndepFairOn k ν S) :
    IsFreeSubshift k K := by
  classical
  intro w hw g hgw
  by_contra hg
  have hperiod := mask_common_period hsub hmin w hw g hgw
  let F : Finset (Lat k) := {0, g}
  have hcard : F.card ≤ 2 := by
    simp [F, Ne.symm hg]
  have ht := mask_pair_thin hk hR F hcard
  let pat : F → Bit := fun t => if t.val = 0 then 0 else 1
  have hnull : ν {u : BinField k | restrictField F u = pat} = 0 := by
    refine measure_mono_null ?_ hsupp
    intro u hu huK
    change restrictField F u = pat at hu
    have hu0 : u 0 = 0 := by
      simpa [restrictField, pat] using
        congrFun hu (⟨0, by simp [F]⟩ : F)
    have hu1 : u g = 1 := by
      simpa [restrictField, pat, hg] using
        congrFun hu (⟨g, by simp [F]⟩ : F)
    have hug : u g = u 0 := by
      simpa [shift] using congrFun (hperiod u huK) 0
    exact mask_one_ne_zero (hu1.symm.trans (hug.trans hu0))
  rw [hfair _ ht F (Set.Subset.refl _) pat] at hnull
  exact (pow_ne_zero F.card (ENNReal.inv_ne_zero.mpr (by simp))) hnull

private lemma mask_odd_witness {U : Type*} [DecidableEq U]
    {m : ℕ} (A : Fin m → Finset U)
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (E : Finset U) (hnot : ¬ ∃ S : Finset (Fin m), E = S.biUnion A) :
    ∃ v : U → Bit, (∀ i, ∑ x ∈ A i, v x = 0) ∧ ∑ x ∈ E, v x = 1 := by
  classical
  let S := Finset.univ.filter fun i => A i ⊆ E
  have hsub : S.biUnion A ⊆ E := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hi).2 hxi
  have hex : ∃ x ∈ E, x ∉ S.biUnion A := by
    by_contra h
    apply hnot
    refine ⟨S, Finset.Subset.antisymm ?_ hsub⟩
    intro x hx
    by_contra hn
    exact h ⟨x, hx, hn⟩
  obtain ⟨x, hx, hxS⟩ := hex
  let δ : U → U → Bit := fun z t => if t = z then 1 else 0
  have hδ (z : U) (D : Finset U) :
      (∑ t ∈ D, δ z t) = if z ∈ D then 1 else 0 := by
    simp [δ]
  by_cases h : ∃ i, x ∈ A i
  · obtain ⟨i, hxi⟩ := h
    have hey : ∃ y ∈ A i, y ∉ E := by
      by_contra hy
      apply hxS
      refine Finset.mem_biUnion.mpr ⟨i, ?_, hxi⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro y hyi
      by_contra hyE
      exact hy ⟨y, hyi, hyE⟩
    obtain ⟨y, hyi, hyE⟩ := hey
    refine ⟨fun t => δ x t + δ y t, ?_, ?_⟩
    · intro j
      rw [Finset.sum_add_distrib, hδ, hδ]
      by_cases hij : i = j
      · subst j
        rw [if_pos hxi, if_pos hyi, Bit.add_self]
      · have hxj : x ∉ A j := Finset.disjoint_left.mp (hdisj hij) hxi
        have hyj : y ∉ A j := Finset.disjoint_left.mp (hdisj hij) hyi
        rw [if_neg hxj, if_neg hyj, add_zero]
    · rw [Finset.sum_add_distrib, hδ, hδ, if_pos hx, if_neg hyE, add_zero]
  · refine ⟨δ x, ?_, ?_⟩
    · intro i
      have hxi : x ∉ A i := fun hi => h ⟨i, hi⟩
      rw [hδ, if_neg hxi]
    · rw [hδ, if_pos hx]

private lemma mask_cancel_character {U : Type*} [Fintype U] [DecidableEq U]
    {m : ℕ} (A : Fin m → Finset U) (E : Finset U)
    (v : U → Bit) (hv : ∀ i, ∑ x ∈ A i, v x = 0)
    (hvE : ∑ x ∈ E, v x = 1) :
    let Ω : Finset (U → Bit) := Finset.univ.filter fun u =>
      ∀ i : Fin m, ∑ x ∈ A i, u x = 0
    (∑ u ∈ Ω, bitSign (∑ x ∈ E, u x)) = 0 := by
  classical
  intro Ω
  let χ : (U → Bit) → ℝ := fun u => bitSign (∑ x ∈ E, u x)
  have hclosed (u : U → Bit) (hu : u ∈ Ω) : u + v ∈ Ω := by
    have hu' := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro i
    simp only [Pi.add_apply, Finset.sum_add_distrib, hu' i, hv i, add_zero]
  have hinv (u : U → Bit) : u + v + v = u := by
    funext x
    simp only [Pi.add_apply, add_assoc, Bit.add_self, add_zero]
  have hperm : (∑ u ∈ Ω, χ (u + v)) = ∑ u ∈ Ω, χ u := by
    refine Finset.sum_bij (fun u _ => u + v)
      (fun u hu => hclosed u hu) ?_ ?_ ?_
    · intro a _ b _ hab
      exact add_right_cancel hab
    · intro b hb
      exact ⟨b + v, hclosed b hb, hinv b⟩
    · intro a _
      rfl
  have hneg (u : U → Bit) : χ (u + v) = -χ u := by
    simp only [χ, Pi.add_apply, Finset.sum_add_distrib, hvE,
      mask_sign_add, mask_sign_one, mul_neg_one]
  simp_rw [hneg, Finset.sum_neg_distrib] at hperm
  change (∑ u ∈ Ω, χ u) = 0
  linarith

/-- Parity expectation of the local mask rule (Section 5.1):
given a finite collection of disjoint nonempty subsets `A_1, ..., A_m` of a finite ground set `U`,
under the uniform distribution on `{u : U → Bit | ∀ i, ∑_{x ∈ A_i} u x = 0}`,
the expectation of `bitSign (∑_{x ∈ E} u x)` equals `1` if `E` is a union of some `A_i`'s,
and `0` otherwise! -/
theorem uniform_even_parity_char {U : Type*} [Fintype U] [DecidableEq U]
    {m : ℕ} (A : Fin m → Finset U)
    (hne : ∀ i, (A i).Nonempty)
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (E : Finset U) :
    let Ω : Finset (U → Bit) := Finset.univ.filter fun u => ∀ i : Fin m, ∑ x ∈ A i, u x = 0
    ((Ω.card : ℝ)⁻¹ * ∑ u ∈ Ω, bitSign (∑ x ∈ E, u x)) =
      if ∃ S : Finset (Fin m), E = S.biUnion A then 1 else 0 := by
  classical
  intro Ω
  by_cases h : ∃ S : Finset (Fin m), E = S.biUnion A
  · rw [if_pos h]
    obtain ⟨S, hS⟩ := h
    have hone (u : U → Bit) (hu : u ∈ Ω) :
        bitSign (∑ x ∈ E, u x) = 1 := by
      have hu' : ∀ i : Fin m, ∑ x ∈ A i, u x = 0 :=
        (Finset.mem_filter.mp hu).2
      have hd : Set.PairwiseDisjoint (↑S : Set (Fin m)) A := by
        intro i _ j _ hij
        exact hdisj hij
      rw [hS, Finset.sum_biUnion hd]
      simp [hu', mask_sign_zero]
    have hΩ : Ω.Nonempty := by
      refine ⟨(0 : U → Bit), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro i
      simp
    have hpos : 0 < Ω.card := Finset.card_pos.mpr hΩ
    have hne' : (Ω.card : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ hne']
  · rw [if_neg h]
    obtain ⟨v, hv, hvE⟩ := mask_odd_witness A hdisj E h
    have hz : (∑ u ∈ Ω, bitSign (∑ x ∈ E, u x)) = 0 :=
      mask_cancel_character A E v hv hvE
    rw [hz, mul_zero]

end SimplexParity
end
