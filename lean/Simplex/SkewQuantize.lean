-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.OdometerModel
public import Simplex.MaskLocalRule
public import Simplex.PoissonTorus
public import Simplex.PolySkewUE
public import Simplex.StrictErgodicPush
public import Simplex.ThinProj
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory Finset BigOperators
namespace SimplexParity.SkewQuantize

abbrev SSTor := AddCircle (1 : ℝ)
abbrev SSField (k : ℕ) := Lat k → SSTor
abbrev SSMark (k : ℕ) := Fin (4 * (k + 1))

def ssWave (z : SSTor) : ℂ :=
  AddCircle.fourier (T := (1 : ℝ)) (1 : ℤ) z

def ssChar {k : ℕ} (F : Finset (Lat k))
    (c : Lat k → ℤ) (w : SSField k) : ℂ :=
  ssWave (∑ g ∈ F, c g • w g)

def ssThinCancel {X : Type} [MeasurableSpace X] {k : ℕ}
    (B : ℕ) (μ : Measure X) (a : X → SSField k) : Prop :=
  ∀ (S : Set (Lat k)), ThinProj k B S →
    ∀ (F : Finset (Lat k)), (↑F : Set (Lat k)) ⊆ S →
    ∀ (c : Lat k → ℤ), (∃ g ∈ F, c g ≠ 0) →
      (∫ x, ssChar F c (a x) ∂μ) = 0

def ssUniform {X : Type} [MeasurableSpace X] {k : ℕ}
    (B : ℕ) (μ : Measure X) (m : X → Lat k → SSMark k) : Prop :=
  ∀ (S : Set (Lat k)), ThinProj k B S →
    ∀ (F : Finset (Lat k)), (↑F : Set (Lat k)) ⊆ S →
    ∀ f : (F → SSMark k) → ℝ,
      (∫ x, f (fun g : F => m x g.1) ∂μ) =
        (Fintype.card (F → SSMark k) : ℝ)⁻¹ *
          ∑ p : F → SSMark k, f p

def ssCutSpec {k : ℕ} (q : SSTor → SSMark k) : Prop :=
  ∀ r : ℝ, (q (r : SSTor)).val =
    ⌊((4 * (k + 1) : ℕ) : ℝ) * Int.fract r⌋₊

private def sqπ : ℝ →+ SSTor :=
  QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))

private lemma sqπ_continuous : Continuous sqπ := by
  change Continuous (fun r : ℝ => (r : SSTor))
  exact continuous_quotient_mk'

private lemma sqπ_zero_iff (r : ℝ) :
    sqπ r = 0 ↔ ∃ n : ℤ, (n : ℝ) = r := by
  change (QuotientAddGroup.mk r :
    ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  change (∃ n : ℤ, n • (1 : ℝ) = r) ↔ _
  simp [zsmul_eq_mul]

private lemma sqπ_int (n : ℤ) : sqπ (n : ℝ) = 0 :=
  (sqπ_zero_iff _).mpr ⟨n, rfl⟩

private lemma sqπ_fract (r : ℝ) : sqπ (Int.fract r) = sqπ r := by
  rw [Int.fract, map_sub, sqπ_int, sub_zero]

private lemma sqπ_inj {r s : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (hs : 0 ≤ s) (hs' : s < 1)
    (he : sqπ r = sqπ s) : r = s := by
  have hz : sqπ (r - s) = 0 := by
    rw [map_sub, he, sub_self]
  obtain ⟨n, hn⟩ := (sqπ_zero_iff _).mp hz
  have hl : (-1 : ℝ) < (n : ℝ) := by linarith
  have hu : (n : ℝ) < 1 := by linarith
  have hl' : (-1 : ℤ) < n := by exact_mod_cast hl
  have hu' : n < (1 : ℤ) := by exact_mod_cast hu
  have hn' : n = 0 := by omega
  rw [hn', Int.cast_zero] at hn
  linarith

private lemma sq_rep_exists (z : SSTor) :
    ∃ r : ℝ, (0 ≤ r ∧ r < 1) ∧ sqπ r = z := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, sqπ t = z := Quotient.exists_rep z
  exact ⟨Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩,
    (sqπ_fract t).trans ht⟩

private def sqRep (z : SSTor) : ℝ :=
  Classical.choose (sq_rep_exists z)

private lemma sqRep_bounds (z : SSTor) :
    0 ≤ sqRep z ∧ sqRep z < 1 :=
  (Classical.choose_spec (sq_rep_exists z)).1

private lemma sqRep_right (z : SSTor) : sqπ (sqRep z) = z :=
  (Classical.choose_spec (sq_rep_exists z)).2

private lemma sqRep_pi (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    sqRep (sqπ r) = r :=
  sqπ_inj (sqRep_bounds _).1 (sqRep_bounds _).2 hr hr' (sqRep_right _)

private lemma sqRep_fract (r : ℝ) :
    sqRep (sqπ r) = Int.fract r := by
  rw [← sqπ_fract r]
  exact sqRep_pi _ (Int.fract_nonneg r) (Int.fract_lt_one r)

private lemma sqRep_measurable : Measurable sqRep := by
  apply measurable_of_Iic
  intro t
  by_cases ht : t < 1
  · have he : sqRep ⁻¹' Set.Iic t = sqπ '' Set.Icc 0 t := by
      ext z
      constructor
      · intro hz
        exact ⟨sqRep z, ⟨(sqRep_bounds z).1, hz⟩, sqRep_right z⟩
      · rintro ⟨r, ⟨hr, hrt⟩, rfl⟩
        change sqRep (sqπ r) ≤ t
        rw [sqRep_pi r hr (lt_of_le_of_lt hrt ht)]
        exact hrt
    rw [he]
    exact (isCompact_Icc.image sqπ_continuous).isClosed.measurableSet
  · have he : sqRep ⁻¹' Set.Iic t = Set.univ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
      exact le_trans (sqRep_bounds z).2.le (le_of_not_gt ht)
    rw [he]
    exact MeasurableSet.univ

private lemma sqRep_continuousAt (z : SSTor) (hz : z ≠ 0) :
    ContinuousAt sqRep z := by
  rw [ContinuousAt, tendsto_def]
  intro s hs
  have hzs : sqRep z ∈ interior s :=
    mem_interior_iff_mem_nhds.mpr hs
  let K : Set ℝ := Set.Icc 0 1 ∩ (interior s)ᶜ
  have hK : IsCompact K :=
    isCompact_Icc.inter_right isOpen_interior.isClosed_compl
  have hc : IsClosed (sqπ '' K) :=
    (hK.image sqπ_continuous).isClosed
  have hzK : z ∉ sqπ '' K := by
    rintro ⟨r, ⟨⟨hr, hr'⟩, hrs⟩, he⟩
    rcases lt_or_eq_of_le hr' with hlt | heq
    · have her : sqRep z = r := by
        rw [← he, sqRep_pi r hr hlt]
      exact hrs (her ▸ hzs)
    · apply hz
      rw [← he, heq]
      exact (sqπ_zero_iff 1).mpr ⟨1, by simp⟩
  filter_upwards [hc.isOpen_compl.mem_nhds hzK] with y hy
  change sqRep y ∈ s
  apply interior_subset
  by_contra h
  exact hy ⟨sqRep y, ⟨⟨(sqRep_bounds y).1, (sqRep_bounds y).2.le⟩, h⟩,
    sqRep_right y⟩

private abbrev sqN (k : ℕ) : ℝ :=
  ((4 * (k + 1) : ℕ) : ℝ)

private lemma sqN_pos (k : ℕ) : 0 < sqN k := by
  unfold sqN
  positivity

private def sqCut (k : ℕ) (z : SSTor) : SSMark k :=
  ⟨⌊sqN k * sqRep z⌋₊, by
    apply (Nat.floor_lt (mul_nonneg (sqN_pos k).le (sqRep_bounds z).1)).mpr
    change sqN k * sqRep z < sqN k
    exact (mul_lt_mul_of_pos_left (sqRep_bounds z).2 (sqN_pos k)).trans_eq
      (mul_one _)⟩

private lemma sqCut_spec (k : ℕ) : ssCutSpec (sqCut k) := by
  intro r
  change ⌊sqN k * sqRep (sqπ r)⌋₊ = ⌊sqN k * Int.fract r⌋₊
  rw [sqRep_fract]

private lemma sqCut_iff {k : ℕ} (z : SSTor) (i : SSMark k) :
    sqCut k z = i ↔
      (i.val : ℝ) ≤ sqN k * sqRep z ∧
        sqN k * sqRep z < (i.val : ℝ) + 1 := by
  rw [Fin.ext_iff]
  exact Nat.floor_eq_iff (mul_nonneg (sqN_pos k).le (sqRep_bounds z).1)

private lemma sqCut_measurable (k : ℕ) : Measurable (sqCut k) := by
  classical
  have hm : Measurable (fun z : SSTor => sqN k * sqRep z) :=
    measurable_const.mul sqRep_measurable
  have hf (i : SSMark k) : MeasurableSet {z | sqCut k z = i} := by
    have he : {z | sqCut k z = i} =
        {z | (i.val : ℝ) ≤ sqN k * sqRep z} ∩
        {z | sqN k * sqRep z < (i.val : ℝ) + 1} := by
      ext z
      exact sqCut_iff z i
    rw [he]
    exact (measurableSet_le measurable_const hm).inter
      (measurableSet_lt hm measurable_const)
  intro s _
  have he : sqCut k ⁻¹' s = ⋃ i : s, {z | sqCut k z = i.val} := by
    ext z
    constructor
    · intro hz
      exact Set.mem_iUnion.mpr ⟨⟨sqCut k z, hz⟩, rfl⟩
    · intro hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      change sqCut k z = i.val at hi
      change sqCut k z ∈ s
      rw [hi]
      exact i.property
  rw [he]
  exact MeasurableSet.iUnion fun i => hf i.val

private def sqBoundary {k : ℕ} (i : SSMark k) : SSTor :=
  sqπ ((i.val : ℝ) / sqN k)

private lemma sqCut_continuousAt {k : ℕ} (z : SSTor)
    (hz : ∀ i : SSMark k, z ≠ sqBoundary i) :
    ContinuousAt (sqCut k) z := by
  have hz0 : z ≠ 0 := by
    intro he
    apply hz ⟨0, by omega⟩
    simp [sqBoundary, he]
  let i := sqCut k z
  have hi := (sqCut_iff z i).mp rfl
  have hlo : (i.val : ℝ) < sqN k * sqRep z := by
    apply lt_of_le_of_ne hi.1
    intro he
    apply hz i
    have hr : sqRep z = (i.val : ℝ) / sqN k := by
      apply (eq_div_iff (sqN_pos k).ne').mpr
      rw [mul_comm]
      exact he.symm
    unfold sqBoundary
    rw [← hr, sqRep_right]
  have ht : Tendsto (fun y : SSTor => sqN k * sqRep y)
      (𝓝 z) (𝓝 (sqN k * sqRep z)) :=
    continuousAt_const.mul (sqRep_continuousAt z hz0)
  have hev : ∀ᶠ y in 𝓝 z, sqN k * sqRep y ∈
      Set.Ioo (i.val : ℝ) ((i.val : ℝ) + 1) :=
    ht.eventually (Ioo_mem_nhds hlo hi.2)
  change Tendsto (sqCut k) (𝓝 z) (𝓝 i)
  refine (show Tendsto (fun _ : SSTor => i) (𝓝 z) (𝓝 i) from
    tendsto_const_nhds).congr' ?_
  filter_upwards [hev] with y hy
  exact ((sqCut_iff y i).mpr ⟨hy.1.le, hy.2⟩).symm

private def sqShift {k : ℕ} (i j : SSMark k) : SSTor :=
  sqπ (((j.val : ℝ) - (i.val : ℝ)) / sqN k)

private lemma sqCut_shift {k : ℕ} (z : SSTor) (i j : SSMark k)
    (h : sqCut k z = i) : sqCut k (z + sqShift i j) = j := by
  let r := sqRep z + ((j.val : ℝ) - (i.val : ℝ)) / sqN k
  have hn := sqN_pos k
  have hr : sqN k * r =
      sqN k * sqRep z + ((j.val : ℝ) - (i.val : ℝ)) := by
    dsimp [r]
    rw [mul_add, mul_div_cancel₀ _ hn.ne']
  obtain ⟨hl, hu⟩ := (sqCut_iff z i).mp h
  have hl' : (j.val : ℝ) ≤ sqN k * r := by linarith
  have hu' : sqN k * r < (j.val : ℝ) + 1 := by linarith
  have hj : (j.val : ℝ) + 1 ≤ sqN k := by
    unfold sqN
    exact_mod_cast j.isLt
  have hr0 : 0 ≤ r := by
    have hj0 : 0 ≤ (j.val : ℝ) := by positivity
    by_contra hneg
    have hneg' := mul_neg_of_pos_of_neg hn (lt_of_not_ge hneg)
    linarith
  have hr1 : r < 1 := by
    apply (mul_lt_mul_iff_right₀ hn).mp
    rw [mul_one]
    exact lt_of_lt_of_le hu' hj
  have he : z + sqShift i j = sqπ r := by
    dsimp [r, sqShift]
    rw [map_add, sqRep_right]
  rw [he, sqCut_iff, sqRep_pi r hr0 hr1]
  exact ⟨hl', hu'⟩

private lemma sq_wave_eq (z : SSTor) :
    ssWave z = (AddCircle.toCircle z : ℂ) := by
  change (AddCircle.toCircle ((1 : ℤ) • z) : ℂ) = _
  rw [one_smul]

private lemma sq_wave_zero : ssWave 0 = 1 := by
  rw [sq_wave_eq, AddCircle.toCircle_zero] <;> rfl

private lemma sq_wave_add (z w : SSTor) :
    ssWave (z + w) = ssWave z * ssWave w := by
  rw [sq_wave_eq, sq_wave_eq, sq_wave_eq, AddCircle.toCircle_add] <;> rfl

private lemma sq_wave_sum {ι : Type} (s : Finset ι) (u : ι → SSTor) :
    ssWave (∑ i ∈ s, u i) = ∏ i ∈ s, ssWave (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sq_wave_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, sq_wave_add, ih]

private lemma sq_mFourier {ι : Type} [Fintype ι]
    (c : ι → ℤ) (u : ι → SSTor) :
    UnitAddTorus.mFourier c u = ssWave (∑ i, c i • u i) := by
  classical
  change (∏ i, AddCircle.fourier (T := (1 : ℝ)) (c i) (u i)) = _
  rw [sq_wave_sum]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [sq_wave_eq] <;> rfl

private lemma sq_integrable {Y : Type}
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] (f : C(Y, ℂ)) :
    Integrable f ν := by
  rw [← integrableOn_univ]
  exact f.continuous.continuousOn.integrableOn_compact isCompact_univ

private lemma sq_integral_continuous {Y : Type}
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    Continuous (fun f : C(Y, ℂ) => ∫ y, f y ∂ν) := by
  suffices h : LipschitzWith 1 (fun f : C(Y, ℂ) => ∫ y, f y ∂ν) from
    h.continuous
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm, dist_eq_norm,
    ← integral_sub (sq_integrable ν f) (sq_integrable ν g)]
  have hb : ∀ᵐ y ∂ν, ‖f y - g y‖ ≤ ‖f - g‖ :=
    Filter.Eventually.of_forall fun y => (f - g).norm_coe_le_norm y
  have h := norm_integral_le_of_norm_le
    (integrable_const (μ := ν) ‖f - g‖) hb
  simpa using h

set_option maxHeartbeats 800000 in
private lemma sq_fourier_ext {ι : Type} [Fintype ι]
    (ν ρ : Measure (ι → SSTor))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (h : ∀ c : ι → ℤ,
      (∫ u, ssWave (∑ i, c i • u i) ∂ν) =
        ∫ u, ssWave (∑ i, c i • u i) ∂ρ) :
    ν = ρ := by
  classical
  let P : Set C(ι → SSTor, ℂ) :=
    {f | (∫ u, f u ∂ν) = ∫ u, f u ∂ρ}
  have hc : IsClosed P :=
    isClosed_eq (sq_integral_continuous ν) (sq_integral_continuous ρ)
  let V : Submodule ℂ C(ι → SSTor, ℂ) :=
    Submodule.span ℂ (Set.range (fun c : ι → ℤ => UnitAddTorus.mFourier c))
  have hv : (V : Set C(ι → SSTor, ℂ)) ⊆ P := by
    intro f hf
    change f ∈ Submodule.span ℂ
      (Set.range (fun c : ι → ℤ => UnitAddTorus.mFourier c)) at hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨c, rfl⟩ := hg
      change (∫ u, UnitAddTorus.mFourier c u ∂ν) =
        ∫ u, UnitAddTorus.mFourier c u ∂ρ
      simp_rw [sq_mFourier]
      exact h c
    | zero =>
      simp [P]
    | add f g _ _ hf hg =>
      change (∫ u, f u + g u ∂ν) = ∫ u, f u + g u ∂ρ
      rw [integral_add (sq_integrable ν f) (sq_integrable ν g),
        integral_add (sq_integrable ρ f) (sq_integrable ρ g)]
      exact congrArg₂ (· + ·) hf hg
    | smul a f _ hf =>
      change (∫ u, a * f u ∂ν) = ∫ u, a * f u ∂ρ
      rw [integral_const_mul, integral_const_mul]
      exact congrArg (fun z : ℂ => a * z) hf
  have hd : V.topologicalClosure = ⊤ := by
    unfold V
    exact UnitAddTorus.span_mFourier_closure_eq_top
  have he (f : C(ι → SSTor, ℂ)) :
      (∫ u, f u ∂ν) = ∫ u, f u ∂ρ := by
    have hf : f ∈ closure (V : Set C(ι → SSTor, ℂ)) := by
      change f ∈ V.topologicalClosure
      rw [hd]
      exact Submodule.mem_top
    exact closure_minimal hv hc hf
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(ι → SSTor, ℂ) :=
    ⟨fun u => (f u : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hg := he g
  change (∫ u, (f u : ℂ) ∂ν) = ∫ u, (f u : ℂ) ∂ρ at hg
  rw [integral_complex_ofReal, integral_complex_ofReal] at hg
  exact Complex.ofReal_injective hg

private def sqInvariant {X ι : Type} [MeasurableSpace X]
    (μ : Measure X) (b : X → ι → SSTor) : Prop :=
  ∀ (v : ι → SSTor) (D : Set (ι → SSTor)), MeasurableSet D →
    μ {x | b x + v ∈ D} = μ {x | b x ∈ D}

private lemma sq_invariant_of_cancel {X ι : Type}
    [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (b : X → ι → SSTor) (hb : Measurable b)
    (hc : ∀ c : ι → ℤ, c ≠ 0 →
      (∫ x, ssWave (∑ i, c i • b x i) ∂μ) = 0) :
    sqInvariant μ b := by
  classical
  intro v D hD
  have hb' : Measurable (fun x => b x + v) := hb.add measurable_const
  letI : IsProbabilityMeasure (μ.map b) := by
    constructor
    rw [Measure.map_apply hb MeasurableSet.univ, Set.preimage_univ, measure_univ]
  letI : IsProbabilityMeasure (μ.map (fun x => b x + v)) := by
    constructor
    rw [Measure.map_apply hb' MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have he : μ.map (fun x => b x + v) = μ.map b := by
    apply sq_fourier_ext
    intro c
    have ht : Continuous (fun u : ι → SSTor => ssWave (∑ i, c i • u i)) := by
      have hf : (fun u : ι → SSTor => ssWave (∑ i, c i • u i)) =
          ⇑(UnitAddTorus.mFourier c) := by
        funext u
        exact (sq_mFourier c u).symm
      rw [hf]
      exact (UnitAddTorus.mFourier c).continuous
    rw [integral_map hb'.aemeasurable ht.measurable.aestronglyMeasurable,
      integral_map hb.aemeasurable ht.measurable.aestronglyMeasurable]
    by_cases hzero : c = 0
    · subst c
      simp
    · simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, sq_wave_add]
      rw [integral_mul_const, hc c hzero, zero_mul]
  have he' := congrArg (fun σ : Measure (ι → SSTor) => σ D) he
  change (μ.map (fun x => b x + v)) D = (μ.map b) D at he'
  rw [Measure.map_apply hb' hD, Measure.map_apply hb hD] at he'
  exact he'

private lemma sq_restrict_cancel {X : Type} [MeasurableSpace X]
    {k B : ℕ} (μ : Measure X) (a : X → SSField k)
    (hcancel : ssThinCancel B μ a)
    (S : Set (Lat k)) (hS : ThinProj k B S)
    (F : Finset (Lat k)) (hF : (↑F : Set (Lat k)) ⊆ S)
    (c : F → ℤ) (hc : c ≠ 0) :
    (∫ x, ssWave (∑ g : F, c g • a x g.val) ∂μ) = 0 := by
  classical
  let d : Lat k → ℤ := fun g =>
    if h : g ∈ F then c ⟨g, h⟩ else 0
  have hd (g : F) : d g.val = c g := by
    simp [d, g.property]
  obtain ⟨g, hg⟩ := Function.ne_iff.mp hc
  have hne : ∃ u ∈ F, d u ≠ 0 := by
    refine ⟨g.val, g.property, ?_⟩
    rw [hd]
    exact hg
  refine Eq.trans ?_ (hcancel S hS F hF d hne)
  apply integral_congr_ae
  filter_upwards with x
  unfold ssChar
  congr 1
  rw [← Finset.sum_attach F (fun g => d g • a x g)]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [hd]

private lemma sq_restrict_law {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {k B : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (a : X → SSField k) (ha : Continuous a)
    (hcancel : ssThinCancel B μ a)
    (S : Set (Lat k)) (hS : ThinProj k B S)
    (F : Finset (Lat k)) (hF : (↑F : Set (Lat k)) ⊆ S) :
    Measurable (fun x => fun g : F => a x g.val) ∧
      sqInvariant μ (fun x => fun g : F => a x g.val) := by
  have hcont : Continuous (fun x => fun g : F => a x g.val) := by
    apply continuous_pi
    intro g
    have hg : Continuous (fun u : SSField k => u g.val) :=
      continuous_apply g.val
    exact hg.comp ha
  have hb : Measurable (fun x => fun g : F => a x g.val) :=
    hcont.measurable
  exact ⟨hb, sq_invariant_of_cancel μ _ hb
    (sq_restrict_cancel μ a hcancel S hS F hF)⟩

private lemma sq_coord_null {X ι : Type}
    [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (b : X → ι → SSTor) (hb : Measurable b)
    (hinv : sqInvariant μ b) (i : ι) (t : SSTor) :
    μ {x | b x i = t} = 0 := by
  classical
  let A : SSTor → Set X := fun z => {x | b x i = z}
  have hproj : Measurable (fun u : ι → SSTor => u i) :=
    measurable_pi_apply i
  have hm (z : SSTor) : MeasurableSet (A z) :=
    (hproj.comp hb) (measurableSet_singleton z)
  have he (z : SSTor) : μ (A t) = μ (A z) := by
    let D : Set (ι → SSTor) := {u | u i = z}
    have hD : MeasurableSet D :=
      hproj (measurableSet_singleton z)
    have h := hinv (fun _ => z - t) D hD
    have hset : {x | b x + (fun _ => z - t) ∈ D} = A t := by
      ext x
      change b x i + (z - t) = z ↔ b x i = t
      have hr : t + (z - t) = z := by abel
      constructor
      · intro hx
        exact add_right_cancel (hx.trans hr.symm)
      · intro hx
        rw [hx, hr]
    rw [hset] at h
    exact h
  let e : ℕ → SSTor := fun n => sqπ (1 / ((n : ℝ) + 2))
  have hbound (n : ℕ) :
      0 ≤ 1 / ((n : ℝ) + 2) ∧ 1 / ((n : ℝ) + 2) < 1 := by
    constructor
    · positivity
    · rw [div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 2), one_mul]
      have hn : 0 ≤ (n : ℝ) := by positivity
      linarith
  have hinj : Function.Injective e := by
    intro n m h
    have hnm := sqπ_inj (hbound n).1 (hbound n).2
      (hbound m).1 (hbound m).2 h
    simpa only [one_div, inv_inj, add_left_inj, Nat.cast_inj] using hnm
  have hd : Pairwise (fun n m : ℕ => Disjoint (A (e n)) (A (e m))) := by
    intro n m hnm
    rw [Set.disjoint_left]
    intro x hx hy
    change b x i = e n at hx
    change b x i = e m at hy
    exact hnm (hinj (hx.symm.trans hy))
  have hfin : μ (⋃ n : ℕ, A (e n)) ≠ ⊤ := measure_ne_top _ _
  rw [measure_iUnion hd (fun n => hm (e n))] at hfin
  have heq : (∑' n : ℕ, μ (A (e n))) = ∑' _ : ℕ, μ (A t) := by
    apply tsum_congr
    intro n
    exact (he (e n)).symm
  rw [heq] at hfin
  change μ (A t) = 0
  by_contra hn
  exact hfin (ENNReal.tsum_const_eq_top_of_ne_zero hn)

private lemma sq_average {X P : Type} [MeasurableSpace X]
    [Fintype P] [Nonempty P]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (b : X → P)
    (hm : ∀ p, MeasurableSet {x | b x = p})
    (he : ∀ p q, μ {x | b x = p} = μ {x | b x = q})
    (f : P → ℝ) :
    (∫ x, f (b x) ∂μ) =
      (Fintype.card P : ℝ)⁻¹ * ∑ p, f p := by
  classical
  let p₀ : P := Classical.arbitrary P
  let r : ℝ := (μ {x | b x = p₀}).toReal
  have hsum (g : P → ℝ) :
      (∫ x, g (b x) ∂μ) = r * ∑ p, g p := by
    let H : P → X → ℝ := fun p =>
      Set.indicator {x | b x = p} (fun _ => g p)
    have hi (p : P) : Integrable (H p) μ :=
      (integrable_const _).indicator (hm p)
    have hpoint (x : X) : g (b x) = ∑ p, H p x := by
      simp [H, Set.indicator]
    calc
      (∫ x, g (b x) ∂μ) = ∫ x, ∑ p, H p x ∂μ := by
        exact integral_congr_ae (Filter.Eventually.of_forall hpoint)
      _ = ∑ p, ∫ x, H p x ∂μ := by
        exact integral_finsetSum _ (fun p _ => hi p)
      _ = r * ∑ p, g p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro p _
        unfold H
        rw [integral_indicator (hm p), setIntegral_const, smul_eq_mul]
        change (μ {x | b x = p}).toReal * g p = r * g p
        rw [he p p₀]
  have hone : 1 = r * (Fintype.card P : ℝ) := by
    simpa using hsum (fun _ => 1)
  have hcard : (Fintype.card P : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := P)).ne'
  have hr : r = 1 / (Fintype.card P : ℝ) :=
    (eq_div_iff hcard).mpr hone.symm
  rw [hsum, hr, one_div]

private lemma sq_pattern_average {X ι : Type}
    [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    (k : ℕ) (μ : Measure X) [IsProbabilityMeasure μ]
    (b : X → ι → SSTor) (hb : Measurable b)
    (hinv : sqInvariant μ b) (f : (ι → SSMark k) → ℝ) :
    (∫ x, f (fun i => sqCut k (b x i)) ∂μ) =
      (Fintype.card (ι → SSMark k) : ℝ)⁻¹ *
        ∑ p : ι → SSMark k, f p := by
  classical
  letI : Nonempty (SSMark k) := ⟨⟨0, by omega⟩⟩
  let Q : (ι → SSTor) → (ι → SSMark k) :=
    fun u i => sqCut k (u i)
  let D : (ι → SSMark k) → Set (ι → SSTor) :=
    fun p => {u | Q u = p}
  have hQ : Measurable Q := by
    unfold Q
    apply measurable_pi_lambda
    intro i
    have hi : Measurable (fun u : ι → SSTor => u i) :=
      measurable_pi_apply i
    exact (sqCut_measurable k).comp hi
  have hD (p : ι → SSMark k) : MeasurableSet (D p) :=
    hQ (measurableSet_singleton p)
  have hle (p q : ι → SSMark k) :
      μ {x | Q (b x) = p} ≤ μ {x | Q (b x) = q} := by
    let v : ι → SSTor := fun i => sqShift (p i) (q i)
    calc
      μ {x | Q (b x) = p} ≤ μ {x | b x + v ∈ D q} := by
        apply measure_mono
        intro x hx
        change Q (b x) = p at hx
        change Q (b x + v) = q
        funext i
        exact sqCut_shift (b x i) (p i) (q i) (congrFun hx i)
      _ = μ {x | b x ∈ D q} := hinv v (D q) (hD q)
      _ = μ {x | Q (b x) = q} := rfl
  exact sq_average μ (fun x => Q (b x))
    (fun p => hb (hD p))
    (fun p q => le_antisymm (hle p q) (hle q p)) f

private lemma sq_thin_singleton {k B : ℕ} (hk : 2 ≤ k) (hB : 1 ≤ B)
    (g : Lat k) : ThinProj k B ({g} : Set (Lat k)) := by
  classical
  unfold ThinProj
  intro F hF
  by_cases hne : F.Nonempty
  · have he : F = {g} := by
      obtain ⟨u, hu⟩ := hne
      have hug : u = g := hF hu
      subst u
      ext v
      constructor
      · intro hv
        exact Finset.mem_singleton.mpr (hF hv)
      · intro hv
        rw [Finset.mem_singleton.mp hv]
        exact hu
    subst F
    simp <;> nlinarith
  · have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst F
    simp

private lemma sq_ae_cut {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {k B : ℕ} (hk : 2 ≤ k) (hB : 1 ≤ B)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (a : X → SSField k) (ha : Continuous a)
    (hcancel : ssThinCancel B μ a) (g : Lat k) :
    ∀ᵐ x ∂μ, ContinuousAt (sqCut k) (a x g) := by
  classical
  let F : Finset (Lat k) := {g}
  have hF : (↑F : Set (Lat k)) ⊆ {g} := by
    simp [F]
  obtain ⟨hb, hinv⟩ := sq_restrict_law μ a ha hcancel {g}
    (sq_thin_singleton hk hB g) F hF
  let i : F := ⟨g, by simp [F]⟩
  have hnull (t : SSTor) : μ {x | a x g = t} = 0 :=
    sq_coord_null μ (fun x => fun u : F => a x u.val) hb hinv i t
  have hall : ∀ᵐ x ∂μ, ∀ j : SSMark k, a x g ≠ sqBoundary j := by
    rw [ae_all_iff]
    intro j
    rw [ae_iff]
    simpa only [not_not] using hnull (sqBoundary j)
  filter_upwards [hall] with x hx
  exact sqCut_continuousAt (a x g) hx

theorem ss_quantize {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {k B : ℕ} (hk : 2 ≤ k) (hB : 1 ≤ B)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (a : X → SSField k) (ha : Continuous a)
    (hcancel : ssThinCancel B μ a) :
    ∃ q : SSTor → SSMark k,
      ssCutSpec q ∧ Measurable q ∧
      (∀ g : Lat k, ∀ᵐ x ∂μ, ContinuousAt q (a x g)) ∧
      ssUniform B μ (fun x g => q (a x g)) := by
  refine ⟨sqCut k, sqCut_spec k, sqCut_measurable k,
    sq_ae_cut hk hB μ a ha hcancel, ?_⟩
  intro S hS F hF f
  obtain ⟨hb, hinv⟩ := sq_restrict_law μ a ha hcancel S hS F hF
  exact sq_pattern_average k μ (fun x => fun g : F => a x g.val) hb hinv f

end SimplexParity.SkewQuantize
end
