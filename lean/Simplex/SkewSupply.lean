-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.OdometerModel
public import Simplex.MaskLocalRule
public import Simplex.PoissonTorus
public import Simplex.PolySkewUE
public import Simplex.StrictErgodicPush
public import Simplex.ThinProj
public import Simplex.InvertD
public import Simplex.Vandermonde
public import Simplex.EntropyCore
public import Simplex.RankAndDigits
public import Simplex.SkewQuantize
public import Simplex.SkewLocalRule
public import Simplex.SkewSparseEnc
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory Finset BigOperators
namespace SimplexParity

private abbrev SSTor := AddCircle (1 : ℝ)

private abbrev SSField (k : ℕ) := Lat k → SSTor

private abbrev SSMark (k : ℕ) := Fin (4 * (k + 1))

private instance ssLatCountable (k : ℕ) : Countable (Lat k) := by
  first
  | infer_instance
  | apply Function.Injective.countable (f := fun g : Lat k => List.ofFn g)
    intro g h he
    funext j
    simpa [j.isLt] using congrArg (fun l : List ℤ => l[j.1]?) he

private def ssStrict {k : ℕ} {X : Type}
    [TopologicalSpace X] [MeasurableSpace X]
    (S : Fin k → X ≃ₜ X) (μ : Measure X) : Prop :=
  (∀ i j x, S i (S j x) = S j (S i x)) ∧
  (∀ j, MeasurePreserving (S j) μ μ) ∧
  (∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U) ∧
  (∀ ν : Measure X, IsProbabilityMeasure ν →
    (∀ j, MeasurePreserving (S j) ν ν) → ν = μ)

private def ssPoly {k : ℕ} (d : ℕ) (I : Finset (Fin k))
    (w : SSField k) : Prop :=
  ∃ (c : Fin k → Lat k → ℝ) (t : Fin k → Lat k → Fin d → ℝ),
    (∀ i u, |c i u| ≤ 1) ∧
    (∀ i u s, 0 ≤ t i u s ∧ t i u s < 1) ∧
    ∀ g : Lat k, w g =
      ∑ i ∈ I,
        (((g i : ℝ) ^ d * c i (dropCoord i g) +
          ∑ s : Fin d, (g i : ℝ) ^ s.1 *
            t i (dropCoord i g) s : ℝ) : SSTor)

private lemma ss_poly_empty {k d : ℕ} :
    ssPoly (k := k) d ∅ 0 := by
  refine ⟨fun _ _ => 0, fun _ _ _ => 0, ?_, ?_, ?_⟩
  · intro i u
    simp
  · intro i u s
    simp
  · intro g
    simp

private lemma ss_poly_insert {k d : ℕ} {I : Finset (Fin k)}
    {i : Fin k} (hi : i ∉ I)
    {w z : SSField k} (hw : ssPoly d I w)
    (c : Lat k → ℝ) (t : Lat k → Fin d → ℝ)
    (hc : ∀ u, |c u| ≤ 1)
    (ht : ∀ u s, 0 ≤ t u s ∧ t u s < 1)
    (hz : ∀ g : Lat k, z g =
      (((g i : ℝ) ^ d * c (dropCoord i g) +
        ∑ s : Fin d, (g i : ℝ) ^ s.1 *
          t (dropCoord i g) s : ℝ) : SSTor)) :
    ssPoly d (insert i I) (w + z) := by
  classical
  obtain ⟨a, b, ha, hb, hw'⟩ := hw
  let a' : Fin k → Lat k → ℝ := fun j => if j = i then c else a j
  let b' : Fin k → Lat k → Fin d → ℝ :=
    fun j => if j = i then t else b j
  refine ⟨a', b', ?_, ?_, ?_⟩
  · intro j u
    by_cases hj : j = i
    · simpa [a', hj] using hc u
    · simpa [a', hj] using ha j u
  · intro j u s
    by_cases hj : j = i
    · simpa [b', hj] using ht u s
    · simpa [b', hj] using hb j u s
  · intro g
    rw [Pi.add_apply, hw' g, hz g, Finset.sum_insert hi, add_comm]
    congr 1
    · simp [a', b']
    · refine Finset.sum_congr rfl ?_
      intro j hj
      have hji : j ≠ i := by
        intro h
        subst j
        exact hi hj
      simp [a', b', hji]

private def ssColumn {k : ℕ} (d : ℕ) (i : Fin k)
    (F : Finset (Lat k)) (c : Lat k → ℤ) : Prop :=
  ∃ u : Lat k,
    1 ≤ (F.filter fun g => dropCoord i g = u).card ∧
    (F.filter fun g => dropCoord i g = u).card ≤ d ∧
    ∃ g ∈ F, dropCoord i g = u ∧ c g ≠ 0

private def ssWave (z : SSTor) : ℂ :=
  AddCircle.fourier (T := (1 : ℝ)) (1 : ℤ) z

private def ssChar {k : ℕ} (F : Finset (Lat k))
    (c : Lat k → ℤ) (w : SSField k) : ℂ :=
  ssWave (∑ g ∈ F, c g • w g)

private lemma ss_wave_add (x y : SSTor) :
    ssWave (x + y) = ssWave x * ssWave y := by
  unfold ssWave
  first
  | simpa using AddCircle.fourier_add' (T := (1 : ℝ)) (1 : ℤ) x y
  | simp [AddCircle.fourier_apply, AddCircle.toCircle_add]

private lemma ss_char_add {k : ℕ} (F : Finset (Lat k))
    (c : Lat k → ℤ) (w z : SSField k) :
    ssChar F c (w + z) = ssChar F c w * ssChar F c z := by
  unfold ssChar
  simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  exact ss_wave_add _ _

private def ssCancel {X : Type} [MeasurableSpace X] {k : ℕ}
    (d : ℕ) (I : Finset (Fin k)) (μ : Measure X)
    (a : X → SSField k) : Prop :=
  ∀ (F : Finset (Lat k)) (c : Lat k → ℤ),
    (∃ i ∈ I, ssColumn d i F c) →
    (∫ x, ssChar F c (a x) ∂μ) = 0

private lemma ss_cancel_empty {X : Type} [MeasurableSpace X] {k d : ℕ}
    (μ : Measure X) (a : X → SSField k) :
    ssCancel d ∅ μ a := by
  intro F c h
  obtain ⟨i, hi, _⟩ := h
  simp at hi

private lemma ss_cancel_insert {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y] {k d : ℕ}
    (μ : Measure X) (ρ : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (a : X → SSField k) (b : Y → SSField k)
    (I : Finset (Fin k)) (i : Fin k)
    (ha : ssCancel d I μ a)
    (hb : ∀ F c, ssColumn d i F c →
      (∫ y, ssChar F c (b y) ∂ρ) = 0) :
    ssCancel d (insert i I) (μ.prod ρ)
      (fun p : X × Y => a p.1 + b p.2) := by
  intro F c h
  obtain ⟨j, hj, hcol⟩ := h
  have he :
      (∫ p : X × Y, ssChar F c (a p.1 + b p.2) ∂μ.prod ρ) =
        (∫ x, ssChar F c (a x) ∂μ) *
          (∫ y, ssChar F c (b y) ∂ρ) := by
    simp only [ss_char_add]
    exact integral_prod_mul (fun x => ssChar F c (a x))
      (fun y => ssChar F c (b y))
  rw [he]
  rcases Finset.mem_insert.mp hj with hji | hjI
  · subst j
    rw [hb F c hcol, mul_zero]
  · rw [ha F c ⟨j, hjI, hcol⟩, zero_mul]

private def ssThinCancel {X : Type} [MeasurableSpace X] {k : ℕ}
    (B : ℕ) (μ : Measure X) (a : X → SSField k) : Prop :=
  ∀ (S : Set (Lat k)), ThinProj k B S →
    ∀ (F : Finset (Lat k)), (↑F : Set (Lat k)) ⊆ S →
    ∀ (c : Lat k → ℤ), (∃ g ∈ F, c g ≠ 0) →
      (∫ x, ssChar F c (a x) ∂μ) = 0

private lemma ss_thin_cancel {X : Type} [MeasurableSpace X]
    {k B : ℕ} (hk : 1 ≤ k)
    (μ : Measure X) (a : X → SSField k)
    (h : ssCancel (k * B) Finset.univ μ a) :
    ssThinCancel B μ a := by
  classical
  intro S hS F hFS c hc
  let E := F.filter fun g => c g ≠ 0
  have hEF : E ⊆ F := Finset.filter_subset _ _
  have hES : (↑E : Set (Lat k)) ⊆ S := by
    intro g hg
    exact hFS (hEF hg)
  have hne : E.Nonempty := by
    obtain ⟨g, hg, hcg⟩ := hc
    exact ⟨g, Finset.mem_filter.mpr ⟨hg, hcg⟩⟩
  obtain ⟨i, u, hlo, hhi⟩ := exists_short_column hk hS E hES hne
  have hcol : ssColumn (k * B) i E c := by
    obtain ⟨g, hg⟩ := Finset.card_pos.mp hlo
    obtain ⟨hgE, hgu⟩ := Finset.mem_filter.mp hg
    exact ⟨u, hlo, hhi, g, hgE, hgu, (Finset.mem_filter.mp hgE).2⟩
  have he (w : SSField k) : ssChar F c w = ssChar E c w := by
    unfold ssChar
    congr 1
    symm
    refine Finset.sum_subset hEF ?_
    intro g hg hge
    have hz : c g = 0 := by
      by_contra hn
      exact hge (Finset.mem_filter.mpr ⟨hg, hn⟩)
    simp [hz]
  simp_rw [he]
  exact h E c ⟨i, Finset.mem_univ _, hcol⟩

private def ssIndependent {X : Type} [MeasurableSpace X] {k : ℕ}
    (μ : Measure X) (ν : Measure (BinField k))
    (b : X → BinField k) (a : X → SSField k) : Prop :=
  ∀ f : BinField k × SSField k → ENNReal, Measurable f →
    (∫⁻ x, f (b x, a x) ∂μ) =
      ∫⁻ w, ∫⁻ x, f (w, a x) ∂μ ∂ν

private lemma ss_independent_zero {X : Type} [MeasurableSpace X]
    {k : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure (BinField k)) (b : X → BinField k)
    (hb : MeasurePreserving b μ ν) :
    ssIndependent μ ν b (fun _ => 0) := by
  intro f hf
  have hm : Measurable (fun w : BinField k => f (w, 0)) :=
    hf.comp (measurable_id.prodMk measurable_const)
  rw [← hb.map_eq]
  simp only [lintegral_const, measure_univ, mul_one]
  exact (lintegral_map hm hb.measurable).symm

private lemma ss_independent_step {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y] {k : ℕ}
    (μ : Measure X) (ρ : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (ν : Measure (BinField k))
    (b : X → BinField k) (a : X → SSField k)
    (u : Y → SSField k)
    (hb : Measurable b) (ha : Measurable a) (hu : Measurable u)
    (hind : ssIndependent μ ν b a) :
    ssIndependent (μ.prod ρ) ν
      (fun p : X × Y => b p.1)
      (fun p : X × Y => a p.1 + u p.2) := by
  intro f hf
  let G : BinField k × SSField k → ENNReal :=
    fun z => ∫⁻ y, f (z.1, z.2 + u y) ∂ρ
  have hm : Measurable
      (fun p : (BinField k × SSField k) × Y =>
        f (p.1.1, p.1.2 + u p.2)) :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).add (hu.comp measurable_snd)))
  have hG : Measurable G := by
    first
    | exact hm.lintegral_prod_right'
    | exact hm.lintegral_prod_right
  have hleft : Measurable
      (fun p : X × Y => f (b p.1, a p.1 + u p.2)) :=
    hf.comp ((hb.comp measurable_fst).prodMk
      ((ha.comp measurable_fst).add (hu.comp measurable_snd)))
  rw [lintegral_prod _ hleft.aemeasurable]
  refine (hind G hG).trans ?_
  apply lintegral_congr_ae
  filter_upwards with w
  have hright : Measurable
      (fun p : X × Y => f (w, a p.1 + u p.2)) :=
    hf.comp (measurable_const.prodMk
      ((ha.comp measurable_fst).add (hu.comp measurable_snd)))
  exact (lintegral_prod _ hright.aemeasurable).symm

private lemma ss_sum_meas {k : ℕ} :
    Measurable (fun p : BinField k × BinField k => p.1 + p.2) := by
  exact measurable_fst.add measurable_snd

private def ssSumLaw {k : ℕ} (ν ρ : Measure (BinField k)) :
    Measure (BinField k) :=
  (ν.prod ρ).map (fun p : BinField k × BinField k => p.1 + p.2)

private lemma ss_map_prob {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → Y}
    (hf : Measurable f) : IsProbabilityMeasure (μ.map f) := by
  constructor
  rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]

private lemma ss_sum_law {X : Type} [MeasurableSpace X] {k : ℕ}
    (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure (BinField k)) [IsProbabilityMeasure ν]
    (b : X → BinField k) (a : X → SSField k)
    (hb : Measurable b) (ha : Measurable a)
    (hind : ssIndependent μ ν b a)
    (v : SSField k → BinField k) (hv : Measurable v) :
    μ.map (fun x => b x + v (a x)) =
      ssSumLaw ν (μ.map (v ∘ a)) := by
  let P : X → BinField k × BinField k := fun x => (b x, v (a x))
  have hP : Measurable P := hb.prodMk (hv.comp ha)
  haveI : IsProbabilityMeasure (μ.map (v ∘ a)) :=
    ss_map_prob μ (hv.comp ha)
  have hpair : μ.map P = ν.prod (μ.map (v ∘ a)) := by
    ext s hs
    let f : BinField k × BinField k → ENNReal :=
      s.indicator (fun _ => 1)
    have hf : Measurable f := measurable_const.indicator hs
    have h := hind (fun p => f (p.1, v p.2))
      (hf.comp (measurable_fst.prodMk (hv.comp measurable_snd)))
    have he :
        (∫⁻ p, f p ∂μ.map P) =
          ∫⁻ p, f p ∂ν.prod (μ.map (v ∘ a)) := by
      rw [lintegral_map hf hP, lintegral_prod _ hf.aemeasurable]
      refine h.trans ?_
      apply lintegral_congr_ae
      filter_upwards with w
      have hm : Measurable (fun z : BinField k => f (w, z)) :=
        hf.comp (measurable_const.prodMk measurable_id)
      exact (lintegral_map hm (hv.comp ha)).symm
    exact (lintegral_indicator_one (μ := μ.map P) hs).symm.trans
      (he.trans (lintegral_indicator_one hs))
  unfold ssSumLaw
  rw [← hpair, Measure.map_map ss_sum_meas hP]
  rfl

private def ssFold {X : Type} [MeasurableSpace X] {k : ℕ}
    (T : Fin k → X ≃ᵐ X) (g : Lat k) (l : List (Fin k)) (x : X) : X :=
  l.foldl (fun z i => ((T i : Equiv.Perm X) ^ g i) z) x

private lemma ss_fold_cons {X : Type} [MeasurableSpace X] {k : ℕ}
    (T : Fin k → X ≃ᵐ X) (g : Lat k) (i : Fin k)
    (l : List (Fin k)) (x : X) :
    ssFold T g (i :: l) x =
      ssFold T g l (((T i : Equiv.Perm X) ^ g i) x) := by
  rfl

private lemma ss_fold_single {X : Type} [MeasurableSpace X] {k : ℕ}
    (T : Fin k → X ≃ᵐ X)
    (hc : ∀ i j x, T i (T j x) = T j (T i x))
    (g : Lat k) (l : List (Fin k)) (hl : l.Nodup)
    (j : Fin k) (x : X) :
    ssFold T (g + Pi.single j (1 : ℤ)) l x =
      ssFold T g l (if j ∈ l then T j x else x) := by
  induction l generalizing x with
  | nil => simp [ssFold]
  | cons i l ih =>
    obtain ⟨hil, hl'⟩ := List.nodup_cons.mp hl
    rw [ss_fold_cons, ss_fold_cons, ih hl']
    by_cases hij : i = j
    · subst i
      simp only [List.mem_cons, true_or, if_true, if_neg hil,
        Pi.add_apply, Pi.single_eq_same, zpow_add, zpow_one]
      rfl
    · have hji : j ≠ i := Ne.symm hij
      have hcomm : Commute (T i : Equiv.Perm X) (T j : Equiv.Perm X) := by
        change (T i : Equiv.Perm X) * (T j : Equiv.Perm X) =
          (T j : Equiv.Perm X) * (T i : Equiv.Perm X)
        ext z
        exact hc i j z
      have hpow := (hcomm.zpow_left (g i)).eq
      have he :
          ((T i : Equiv.Perm X) ^ g i) (T j x) =
            T j (((T i : Equiv.Perm X) ^ g i) x) :=
        congrArg (fun p : Equiv.Perm X => p x) hpow
      simp only [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero,
        List.mem_cons, hji, false_or]
      by_cases hj : j ∈ l
      · simp only [if_pos hj, he]
      · simp only [if_neg hj]

private lemma ss_act_generator {X : Type} [MeasurableSpace X] {k : ℕ}
    (T : Fin k → X ≃ᵐ X)
    (hc : ∀ i j x, T i (T j x) = T j (T i x))
    (g : Lat k) (j : Fin k) (x : X) :
    actZ T g (T j x) = actZ T (g + Pi.single j (1 : ℤ)) x := by
  have h (l : List (Fin k)) (hl : l.Nodup) (hj : j ∈ l) :
      ssFold T g l (T j x) =
        ssFold T (g + Pi.single j (1 : ℤ)) l x := by
    rw [ss_fold_single T hc g l hl j x, if_pos hj]
  unfold actZ
  apply h
  · first
    | exact (Finset.univ : Finset (Fin k)).nodup_toList
    | exact List.nodup_finRange k
    | simp [List.finRange, List.nodup_ofFn]
    | simp
  · first
    | simp
    | exact List.mem_finRange j
    | simp [List.finRange, List.mem_ofFn]

private lemma ss_perm_zpow_continuous {X : Type} [TopologicalSpace X]
    (p : Equiv.Perm X) (hp : Continuous p)
    (hi : Continuous (p⁻¹ : Equiv.Perm X)) (n : ℤ) :
    Continuous (p ^ n : Equiv.Perm X) := by
  have hnat (q : Equiv.Perm X) (hq : Continuous q) (m : ℕ) :
      Continuous (q ^ m : Equiv.Perm X) := by
    induction m with
    | zero =>
      rw [pow_zero]
      exact continuous_id
    | succ m ih =>
      rw [pow_succ]
      exact ih.comp hq
  cases n with
  | ofNat m =>
    change Continuous (p ^ (m : ℤ) : Equiv.Perm X)
    rw [zpow_natCast]
    exact hnat p hp m
  | negSucc m =>
    change Continuous (p ^ (-((m + 1 : ℕ) : ℤ)) : Equiv.Perm X)
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact hnat p⁻¹ hi (m + 1)

private lemma ss_fold_continuous {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : ℕ} (S : Fin k → X ≃ₜ X) (g : Lat k)
    (l : List (Fin k)) :
    Continuous (ssFold (fun j => (S j).toMeasurableEquiv) g l) := by
  induction l with
  | nil => exact continuous_id
  | cons i l ih =>
    have h := ss_perm_zpow_continuous
      ((S i).toMeasurableEquiv : Equiv.Perm X)
      (S i).continuous (S i).symm.continuous (g i)
    exact ih.comp h

private lemma ss_act_continuous {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : ℕ} (S : Fin k → X ≃ₜ X) (g : Lat k) :
    Continuous (actZ (fun j => (S j).toMeasurableEquiv) g) := by
  unfold actZ
  apply ss_fold_continuous

private lemma ss_prod_support {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ρ : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (hx : ∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U)
    (hy : ∀ U : Set Y, IsOpen U → U.Nonempty → 0 < ρ U)
    (U : Set (X × Y)) (ho : IsOpen U) (hne : U.Nonempty) :
    0 < μ.prod ρ U := by
  obtain ⟨⟨x, y⟩, hxy⟩ := hne
  have hn : U ∈ 𝓝 (x, y) := ho.mem_nhds hxy
  rw [nhds_prod_eq] at hn
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.mem_prod_iff.mp hn
  obtain ⟨s', hss, hos, hxs⟩ := mem_nhds_iff.mp hs
  obtain ⟨t', htt, hot, hyt⟩ := mem_nhds_iff.mp ht
  have hsub : s' ×ˢ t' ⊆ U := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact hst ⟨hss ha, htt hb⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos (ne_of_gt (hx s' hos ⟨x, hxs⟩))
    (ne_of_gt (hy t' hot ⟨y, hyt⟩))

private def ssTower (k d : ℕ) (ν : Measure (BinField k))
    (I : Finset (Fin k)) : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
    (_ : T2Space X) (_ : SecondCountableTopology X)
    (_ : MeasurableSpace X) (_ : BorelSpace X)
    (S : Fin k → X ≃ₜ X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
    (b : X → BinField k) (a : X → SSField k),
    ssStrict S μ ∧
    Continuous b ∧ Continuous a ∧
    (∀ j x, b (S j x) = shift (Pi.single j (1 : ℤ)) (b x)) ∧
    (∀ j x g, a (S j x) g = a x (g + Pi.single j (1 : ℤ))) ∧
    ssIndependent μ ν b a ∧
    (∀ x, ssPoly d I (a x)) ∧
    ssCancel d I μ a

private lemma ss_shift_cont {k : ℕ} (g : Lat k) :
    Continuous (shift g) := by
  exact continuous_pi fun u => continuous_apply (u + g)

private lemma ss_shift_zero {k : ℕ} :
    shift (0 : Lat k) = id := by
  funext w u
  change w (u + 0) = w u
  rw [add_zero]

private lemma ss_shift_comp {k : ℕ} (g h : Lat k) :
    shift g ∘ shift h = shift (g + h) := by
  funext w u
  change w (u + g + h) = w (u + (g + h))
  rw [add_assoc]

private lemma ss_stationary_mp {k : ℕ} {ν : Measure (BinField k)}
    (h : IsStationary k ν) (g : Lat k) :
    MeasurePreserving (shift g) ν ν := by
  first
  | exact h.2 g
  | exact ⟨(ss_shift_cont g).measurable, h.2 g⟩
  | refine ⟨(ss_shift_cont g).measurable, ?_⟩
    ext E hE
    rw [Measure.map_apply (ss_shift_cont g).measurable hE]
    exact h.2 g E hE

private lemma ss_stationary_of_mp {k : ℕ} (ν : Measure (BinField k))
    [IsProbabilityMeasure ν]
    (h : ∀ g : Lat k, MeasurePreserving (shift g) ν ν) :
    IsStationary k ν := by
  refine ⟨inferInstance, ?_⟩
  intro g
  first
  | exact h g
  | exact (h g).map_eq
  | intro E hE
    rw [← Measure.map_apply (ss_shift_cont g).measurable hE, (h g).map_eq]

private lemma ss_shift_all_mp {k : ℕ} (ν : Measure (BinField k))
    (h : ∀ j : Fin k, MeasurePreserving (shift (Pi.single j (1 : ℤ))) ν ν)
    (g : Lat k) :
    MeasurePreserving (shift g) ν ν := by
  let P : Lat k → Prop := fun v => MeasurePreserving (shift v) ν ν
  have hz : P 0 := by
    change MeasurePreserving (shift (0 : Lat k)) ν ν
    rw [ss_shift_zero]
    exact ⟨measurable_id, Measure.map_id⟩
  have hadd (v w : Lat k) (hv : P v) (hw : P w) : P (v + w) := by
    change MeasurePreserving (shift (v + w)) ν ν
    rw [← ss_shift_comp]
    exact MeasurePreserving.comp hv hw
  have hneg (v : Lat k) (hv : P v) : P (-v) := by
    change MeasurePreserving (shift v) ν ν at hv
    refine ⟨(ss_shift_cont (-v)).measurable, ?_⟩
    calc
      ν.map (shift (-v)) =
          (ν.map (shift v)).map (shift (-v)) := by rw [hv.map_eq]
      _ = ν := by
        rw [Measure.map_map (ss_shift_cont (-v)).measurable hv.measurable,
          ss_shift_comp, neg_add_cancel, ss_shift_zero, Measure.map_id]
  have hnat (j : Fin k) (n : ℕ) :
      P ((n : ℤ) • (Pi.single j (1 : ℤ) : Lat k)) := by
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_smul] using hz
    | succ n ih =>
      rw [Nat.cast_succ, add_smul, one_smul]
      exact hadd _ _ ih (h j)
  have hint (j : Fin k) (n : ℤ) :
      P (n • (Pi.single j (1 : ℤ) : Lat k)) := by
    cases n with
    | ofNat n => exact hnat j n
    | negSucc n =>
      change P ((-((n + 1 : ℕ) : ℤ)) • (Pi.single j (1 : ℤ) : Lat k))
      rw [neg_smul]
      exact hneg _ (hnat j (n + 1))
  have hsum (s : Finset (Fin k)) :
      P (∑ j ∈ s, g j • (Pi.single j (1 : ℤ) : Lat k)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hz
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact hadd _ _ (hint j (g j)) ih
  have he : (∑ j : Fin k, g j • (Pi.single j (1 : ℤ) : Lat k)) = g := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne (Ne.symm hji)]
    · simp
  have hh := hsum Finset.univ
  rw [he] at hh
  exact hh

private lemma ss_shift_mem {k : ℕ} {K : Set (BinField k)}
    (hK : IsSubshift k K) (g : Lat k) {w : BinField k} (hw : w ∈ K) :
    shift g w ∈ K := by
  rw [← hK.2.2 g]
  exact ⟨w, hw, rfl⟩

private def ss_sub_move {k : ℕ} {K : Set (BinField k)}
    (hK : IsSubshift k K) (g : Lat k) : ↥K ≃ₜ ↥K where
  toFun x := ⟨shift g x.val, ss_shift_mem hK g x.property⟩
  invFun x := ⟨shift (-g) x.val, ss_shift_mem hK (-g) x.property⟩
  left_inv x := by
    apply Subtype.ext
    change (shift (-g) ∘ shift g) x.val = x.val
    rw [ss_shift_comp, neg_add_cancel, ss_shift_zero]
    rfl
  right_inv x := by
    apply Subtype.ext
    change (shift g ∘ shift (-g)) x.val = x.val
    rw [ss_shift_comp, add_neg_cancel, ss_shift_zero]
    rfl
  continuous_toFun :=
    ((ss_shift_cont g).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((ss_shift_cont (-g)).comp continuous_subtype_val).subtype_mk _

private lemma ss_ambient_pos {k : ℕ} {K : Set (BinField k)}
    {ν : Measure (BinField k)} (hse : IsStrictlyErgodicSubshift k K ν)
    (V : Set (BinField k)) (hV : IsOpen V)
    (x : BinField k) (hx : x ∈ K) (hxV : x ∈ V) :
    0 < ν V := by
  haveI : IsProbabilityMeasure ν := hse.2.2.1.1
  by_contra hn
  have hz : ν V = 0 := le_antisymm (le_of_not_gt hn) bot_le
  let A : Set (BinField k) := {w | ∀ g : Lat k, shift g w ∉ V}
  have hc : IsClosed A := by
    have he : A = ⋂ g : Lat k, shift g ⁻¹' Vᶜ := by
      ext w
      simp [A]
    rw [he]
    exact isClosed_iInter fun g => hV.isClosed_compl.preimage (ss_shift_cont g)
  have ha : ∀ᵐ w ∂ν, ∀ g : Lat k, shift g w ∉ V := by
    apply ae_all_iff.mpr
    intro g
    have hm := ss_stationary_mp hse.2.2.1 g
    have hv : ν (shift g ⁻¹' V) = 0 := by
      rw [← Measure.map_apply hm.measurable hV.measurableSet, hm.map_eq, hz]
    rw [ae_iff]
    simp only [not_not]
    exact hv
  have hk : ∀ᵐ w ∂ν, w ∈ K := ae_iff.mpr hse.2.2.2.1
  have hne : (K ∩ A).Nonempty := (hk.and ha).exists
  have hmove (g : Lat k) (w : BinField k) (hw : w ∈ K ∩ A) :
      shift g w ∈ K ∩ A := by
    refine ⟨ss_shift_mem hse.1 g hw.1, ?_⟩
    intro v
    change (shift v ∘ shift g) w ∉ V
    rw [ss_shift_comp]
    exact hw.2 _
  have hinv (g : Lat k) : shift g '' (K ∩ A) = K ∩ A := by
    apply Set.Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      exact hmove g w hw
    · intro w hw
      refine ⟨shift (-g) w, hmove (-g) w hw, ?_⟩
      change (shift g ∘ shift (-g)) w = w
      rw [ss_shift_comp, add_neg_cancel, ss_shift_zero]
      rfl
  have he := hse.2.1 (K ∩ A) (hse.1.1.inter hc) hne
    Set.inter_subset_left hinv
  have hx' : x ∈ K ∩ A := by rw [he]; exact hx
  exact hx'.2 0 (by rw [ss_shift_zero]; exact hxV)

set_option maxHeartbeats 1000000 in
private lemma ss_base_system {k : ℕ}
    (K : Set (BinField k)) (ν : Measure (BinField k))
    (hse : IsStrictlyErgodicSubshift k K ν) :
    IsProbabilityMeasure ν ∧
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : T2Space X) (_ : SecondCountableTopology X)
      (_ : MeasurableSpace X) (_ : BorelSpace X)
      (S : Fin k → X ≃ₜ X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (b : X → BinField k),
      ssStrict S μ ∧ Continuous b ∧ MeasurePreserving b μ ν ∧
      ∀ j x, b (S j x) = shift (Pi.single j (1 : ℤ)) (b x) := by
  classical
  have hK := hse.1
  haveI : IsProbabilityMeasure ν := hse.2.2.1.1
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK.1.isCompact
  obtain ⟨w₀, hw₀⟩ := hK.2.1
  let f : BinField k → BinField k := K.piecewise id (fun _ => w₀)
  have hf : Measurable f :=
    measurable_id.piecewise hK.1.measurableSet measurable_const
  have hfK (w : BinField k) : f w ∈ K := by
    by_cases hw : w ∈ K
    · simp [f, hw]
    · simp [f, hw, hw₀]
  let r : BinField k → ↥K := fun w => ⟨f w, hfK w⟩
  let b : ↥K → BinField k := Subtype.val
  have hr : Measurable r := hf.subtype_mk
  have hb : Continuous b := continuous_subtype_val
  have hrb : r ∘ b = id := by
    funext x
    apply Subtype.ext
    change f x.val = x.val
    simp [f, x.property]
  have hinj : Function.Injective (fun θ : Measure ↥K => θ.map b) := by
    intro θ σ he
    change θ.map b = σ.map b at he
    have h := congrArg (fun ξ : Measure (BinField k) => ξ.map r) he
    change (θ.map b).map r = (σ.map b).map r at h
    rw [Measure.map_map hr hb.measurable, Measure.map_map hr hb.measurable,
      hrb, Measure.map_id, Measure.map_id] at h
    exact h
  let μ := ν.map r
  haveI : IsProbabilityMeasure μ := ss_map_prob ν hr
  have hmap : μ.map b = ν := by
    change (ν.map r).map b = ν
    rw [Measure.map_map hb.measurable hr]
    have hfull : ∀ᵐ w ∂ν, w ∈ K := ae_iff.mpr hse.2.2.2.1
    have he : (b ∘ r) =ᵐ[ν] id := by
      filter_upwards [hfull] with w hw
      change f w = w
      simp [f, hw]
    rw [Measure.map_congr he, Measure.map_id]
  let S : Fin k → ↥K ≃ₜ ↥K := fun j =>
    ss_sub_move hK (Pi.single j (1 : ℤ))
  have he (j : Fin k) (x : ↥K) :
      b (S j x) = shift (Pi.single j (1 : ℤ)) (b x) := rfl
  have htransport (θ : Measure ↥K) (j : Fin k) :
      (θ.map (S j)).map b =
        (θ.map b).map (shift (Pi.single j (1 : ℤ))) := by
    rw [Measure.map_map hb.measurable (S j).continuous.measurable,
      Measure.map_map (ss_shift_cont _).measurable hb.measurable]
    rfl
  refine ⟨inferInstance, ↥K, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, S, μ, inferInstance, b,
    ?_, hb, ⟨hb.measurable, hmap⟩, he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j x
    apply Subtype.ext
    change (shift (Pi.single i (1 : ℤ)) ∘ shift (Pi.single j (1 : ℤ))) (b x) =
      (shift (Pi.single j (1 : ℤ)) ∘ shift (Pi.single i (1 : ℤ))) (b x)
    rw [ss_shift_comp, ss_shift_comp, add_comm]
  · intro j
    refine ⟨(S j).continuous.measurable, hinj ?_⟩
    change (μ.map (S j)).map b = μ.map b
    rw [htransport, hmap, (ss_stationary_mp hse.2.2.1 _).map_eq]
  · intro U hU hne
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨x, hx⟩ := hne
    have hpos := ss_ambient_pos hse V hV x.val x.property hx
    rw [← hmap, Measure.map_apply hb.measurable hV.measurableSet] at hpos
    exact hpos
  · intro θ hθ hp
    letI : IsProbabilityMeasure θ := hθ
    haveI : IsProbabilityMeasure (θ.map b) := ss_map_prob θ hb.measurable
    apply hinj
    change θ.map b = μ.map b
    rw [hmap]
    apply hse.2.2.2.2
    · apply ss_stationary_of_mp
      apply ss_shift_all_mp
      intro j
      refine ⟨(ss_shift_cont _).measurable, ?_⟩
      rw [← htransport, (hp j).map_eq]
    · rw [Measure.map_apply hb.measurable hK.1.measurableSet.compl]
      have hpre : b ⁻¹' Kᶜ = ∅ := by
        ext x
        simp [b, x.property]
      rw [hpre, measure_empty]

private lemma ss_tower_empty {k d : ℕ}
    (K : Set (BinField k)) (ν : Measure (BinField k))
    (hse : IsStrictlyErgodicSubshift k K ν) :
    ssTower k d ν ∅ := by
  obtain ⟨_, X, tX, cX, t2X, scX, mX, bX, S, μ, hμ, b,
    hstrict, hb, hmp, he⟩ := ss_base_system K ν hse
  refine ⟨X, tX, cX, t2X, scX, mX, bX, S, μ, hμ, b,
    fun _ => 0, hstrict, hb, continuous_const, he, ?_,
    ss_independent_zero μ ν b hmp, ?_, ss_cancel_empty μ _⟩
  · intro j x g
    rfl
  · intro x
    exact ss_poly_empty

set_option maxHeartbeats 1500000 in
private lemma ss_tower_step {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    (ν : Measure (BinField k))
    (I : Finset (Fin k)) (i : Fin k) (hi : i ∉ I)
    (h : ssTower k d ν I) :
    ssTower k d ν (insert i I) := by
  obtain ⟨X, tX, cX, t2X, scX, mX, bX, S, μ, hμ, b, a,
    ⟨hc, hp, hs, hu⟩, hb, ha, heb, hea, hind, hpoly, hcancel⟩ := h
  obtain ⟨Y, tY, cY, t2Y, scY, mY, bY, T, ρ, hρ, obs, c, t,
    hcY, hpY, hsY, huXY, hobs, hformula, hc0, ht, hvan⟩ :=
      exists_poly_skew_axis_product hk hd i S μ hc hp hs hu
  let T' : Fin k → Y ≃ᵐ Y := fun j => (T j).toMeasurableEquiv
  let u : Y → SSField k := fun y g => obs (actZ T' g y)
  let R : Fin k → (X × Y) ≃ₜ (X × Y) :=
    fun j => (S j).prodCongr (T j)
  have hcu : Continuous u := by
    apply continuous_pi
    intro g
    exact hobs.comp (ss_act_continuous T g)
  have heu (j : Fin k) (y : Y) (g : Lat k) :
      u (T j y) g = u y (g + Pi.single j (1 : ℤ)) := by
    exact congrArg obs (ss_act_generator T' hcY g j y)
  have hstrict : ssStrict R (μ.prod ρ) := by
    refine ⟨?_, ?_, ss_prod_support μ ρ hs hsY, huXY⟩
    · intro j l p
      exact Prod.ext (hc j l p.1) (hcY j l p.2)
    · intro j
      exact (hp j).prod (hpY j)
  refine ⟨X × Y, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, R, μ.prod ρ,
    inferInstance, fun p => b p.1, fun p => a p.1 + u p.2,
    hstrict, hb.comp continuous_fst,
    (ha.comp continuous_fst).add (hcu.comp continuous_snd),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro j p
    exact heb j p.1
  · intro j p g
    change a (S j p.1) g + u (T j p.2) g =
      a p.1 (g + Pi.single j (1 : ℤ)) +
        u p.2 (g + Pi.single j (1 : ℤ))
    rw [hea, heu]
  · exact ss_independent_step μ ρ ν b a u hb.measurable ha.measurable
      hcu.measurable hind
  · intro p
    exact ss_poly_insert hi (hpoly p.1) (c p.2) (t p.2)
      (hc0 p.2) (ht p.2) (hformula p.2)
  · exact ss_cancel_insert μ ρ a u I i hcancel hvan

private lemma ss_tower_all {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    (K : Set (BinField k)) (ν : Measure (BinField k))
    (hse : IsStrictlyErgodicSubshift k K ν)
    (I : Finset (Fin k)) :
    ssTower k d ν I := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ss_tower_empty K ν hse
  | @insert i I hi ih => exact ss_tower_step hk hd ν I i hi ih

private def ssUniform {X : Type} [MeasurableSpace X] {k : ℕ}
    (B : ℕ) (μ : Measure X) (m : X → Lat k → SSMark k) : Prop :=
  ∀ (S : Set (Lat k)), ThinProj k B S →
    ∀ (F : Finset (Lat k)), (↑F : Set (Lat k)) ⊆ S →
    ∀ f : (F → SSMark k) → ℝ,
      (∫ x, f (fun g : F => m x g.1) ∂μ) =
        (Fintype.card (F → SSMark k) : ℝ)⁻¹ *
          ∑ p : F → SSMark k, f p

private def ssCutSpec {k : ℕ} (q : SSTor → SSMark k) : Prop :=
  ∀ r : ℝ, (q (r : SSTor)).val =
    ⌊((4 * (k + 1) : ℕ) : ℝ) * Int.fract r⌋₊

private lemma ss_quantize {X : Type}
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
  exact SkewQuantize.ss_quantize hk hB μ a ha hcancel

private def ssLocal {k : ℕ} (T : Finset (Lat k))
    (L : (T → SSMark k) → Bit)
    (m : Lat k → SSMark k) : BinField k :=
  fun g => L (fun t : T => m (g + t.1))

private def ssCode {k : ℕ} (T : Finset (Lat k))
    (L : (T → SSMark k) → Bit)
    (q : SSTor → SSMark k) (w : SSField k) : BinField k :=
  ssLocal T L (fun g => q (w g))

private def ssTest {k : ℕ} (B : ℕ)
    (T : Finset (Lat k)) (L : (T → SSMark k) → Bit)
    (f : BinField k → ℝ) (r : ℝ) : Prop :=
  Measurable f ∧
  ∃ (S : Set (Lat k)) (F : Finset (Lat k))
    (H : (F → SSMark k) → ℝ),
    ThinProj k B S ∧ (↑F : Set (Lat k)) ⊆ S ∧
    (∀ m : Lat k → SSMark k,
      f (ssLocal T L m) = H (fun g : F => m g.1)) ∧
    (Fintype.card (F → SSMark k) : ℝ)⁻¹ *
      (∑ p : F → SSMark k, H p) = r

private lemma ss_test_integral {X : Type} [MeasurableSpace X]
    {k B : ℕ} (μ : Measure X)
    (m : X → Lat k → SSMark k) (hm : ssUniform B μ m)
    (T : Finset (Lat k)) (L : (T → SSMark k) → Bit)
    (hv : Measurable (fun x => ssLocal T L (m x)))
    (f : BinField k → ℝ) (r : ℝ)
    (htest : ssTest B T L f r) :
    (∫ w, f w ∂μ.map (fun x => ssLocal T L (m x))) = r := by
  obtain ⟨hf, S, F, H, hS, hFS, he, hr⟩ := htest
  rw [integral_map hv.aemeasurable hf.aestronglyMeasurable]
  simp_rw [he]
  exact (hm S hS F hFS H).trans hr

private lemma ss_finite_local_rule {k R : ℕ} (hk : 2 ≤ k) (hR : 1 ≤ R) :
    ∃ (B : ℕ) (T : Finset (Lat k)) (L : (T → SSMark k) → Bit)
      (N : ℕ) (η : ℝ),
      1 ≤ B ∧ 0 < η ∧
      (∀ S : Set (Lat k), ThinProj k R S →
        ∀ E : Finset (Lat k), (↑E : Set (Lat k)) ⊆ S → E.Nonempty →
          ssTest B T L (fun w => bitSign (∑ g ∈ E, w g)) 0) ∧
      (∀ n : ℕ, N ≤ n →
        ssTest B T L (fun w => bitSign (simplexParity k n w)) η) := by
  exact SkewLocalRule.ss_finite_local_rule hk hR

private lemma ss_local_continuous {k : ℕ} (T : Finset (Lat k))
    (L : (T → SSMark k) → Bit) :
    Continuous (ssLocal T L) := by
  have hL : Continuous L := continuous_of_discreteTopology
  apply continuous_pi
  intro g
  exact hL.comp (continuous_pi fun t : T => continuous_apply (g + t.1))

private lemma ss_code_measurable {k : ℕ} (T : Finset (Lat k))
    (L : (T → SSMark k) → Bit)
    (q : SSTor → SSMark k) (hq : Measurable q) :
    Measurable (ssCode T L q) := by
  have hm : Measurable (fun w : SSField k => fun g => q (w g)) := by
    apply measurable_pi_lambda
    intro g
    exact hq.comp (measurable_pi_apply g)
  exact (ss_local_continuous T L).measurable.comp hm

private lemma ss_code_ae_continuous {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] {k : ℕ}
    (μ : Measure X) (a : X → SSField k) (ha : Continuous a)
    (T : Finset (Lat k)) (L : (T → SSMark k) → Bit)
    (q : SSTor → SSMark k)
    (hq : ∀ g : Lat k, ∀ᵐ x ∂μ, ContinuousAt q (a x g)) :
    ∀ᵐ x ∂μ, ContinuousAt (fun z => ssCode T L q (a z)) x := by
  have h : ∀ᵐ x ∂μ, ∀ g : Lat k, ContinuousAt q (a x g) :=
    ae_all_iff.mpr hq
  filter_upwards [h] with x hx
  have hm : ContinuousAt (fun z : X => fun g => q (a z g)) x := by
    apply continuousAt_pi.mpr
    intro g
    have hg : ContinuousAt (fun z => a z g) x :=
      ((continuous_apply g).comp ha).continuousAt
    have ht : Tendsto q (𝓝 (a x g)) (𝓝 (q (a x g))) := hx g
    exact ht.comp (show Tendsto (fun z : X => a z g) (𝓝 x) (𝓝 (a x g)) from hg)
  exact (ss_local_continuous T L).continuousAt.comp hm

private lemma ss_code_equivariant {X : Type} [TopologicalSpace X]
    {k : ℕ} (S : Fin k → X ≃ₜ X) (a : X → SSField k)
    (ha : ∀ j x g, a (S j x) g = a x (g + Pi.single j (1 : ℤ)))
    (T : Finset (Lat k)) (L : (T → SSMark k) → Bit)
    (q : SSTor → SSMark k) (j : Fin k) (x : X) :
    ssCode T L q (a (S j x)) =
      shift (Pi.single j (1 : ℤ)) (ssCode T L q (a x)) := by
  funext g
  change L (fun t : T => q (a (S j x) (g + t.1))) =
    L (fun t : T => q (a x (g + Pi.single j (1 : ℤ) + t.1)))
  congr 1
  funext t
  rw [ha, add_right_comm]

private lemma ss_mask_fair {X : Type} [MeasurableSpace X]
    {k R B : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (m : X → Lat k → SSMark k) (hm : ssUniform B μ m)
    (T : Finset (Lat k)) (L : (T → SSMark k) → Bit)
    (hv : Measurable (fun x => ssLocal T L (m x)))
    (hchar : ∀ S : Set (Lat k), ThinProj k R S →
      ∀ E : Finset (Lat k), (↑E : Set (Lat k)) ⊆ S → E.Nonempty →
        ssTest B T L (fun w => bitSign (∑ g ∈ E, w g)) 0) :
    ∀ S : Set (Lat k), ThinProj k R S →
      IndepFairOn k (μ.map (fun x => ssLocal T L (m x))) S := by
  haveI : IsProbabilityMeasure (μ.map (fun x => ssLocal T L (m x))) :=
    ss_map_prob μ hv
  intro S hS F hFS
  apply indepFair_of_char_vanish
  intro E hEF hne
  have hES : (↑E : Set (Lat k)) ⊆ S := by
    intro g hg
    exact hFS (hEF hg)
  exact ss_test_integral μ m hm T L hv _ _ (hchar S hS E hES hne)

private lemma ss_mask_mean {X : Type} [MeasurableSpace X]
    {k B : ℕ} (μ : Measure X)
    (m : X → Lat k → SSMark k) (hm : ssUniform B μ m)
    (T : Finset (Lat k)) (L : (T → SSMark k) → Bit)
    (hv : Measurable (fun x => ssLocal T L (m x)))
    (N : ℕ) (η : ℝ)
    (hmean : ∀ n : ℕ, N ≤ n →
      ssTest B T L (fun w => bitSign (simplexParity k n w)) η) :
    ∀ n : ℕ, N ≤ n →
      (∫ w, bitSign (simplexParity k n w)
        ∂μ.map (fun x => ssLocal T L (m x))) = η := by
  intro n hn
  exact ss_test_integral μ m hm T L hv _ _ (hmean n hn)

private def ssSigns {h m : ℕ}
    (A : Fin h → (Fin m → ℝ) →ₗ[ℝ] ℝ) (b : Fin h → ℝ)
    (z : Fin m → ℝ) : Fin h → Bool :=
  fun r => decide (0 < A r z - b r)

private def ssRegular {h m : ℕ}
    (A : Fin h → (Fin m → ℝ) →ₗ[ℝ] ℝ) (b : Fin h → ℝ) :
    Set (Fin m → ℝ) :=
  {z | ∀ r, A r z ≠ b r}

private lemma ss_sign_card {h m : ℕ}
    (A : Fin h → (Fin m → ℝ) →ₗ[ℝ] ℝ) (b : Fin h → ℝ) :
    (ssSigns A b '' ssRegular A b).ncard ≤ (h + 1) ^ m := by
  exact (card_affine_signPatterns_le A b).trans
    (sum_choose_le_add_one_pow h m)

private lemma ss_decoder_card {X α : Type} [Fintype α]
    {h m : ℕ} (f : X → α)
    (A : Fin h → (Fin m → ℝ) →ₗ[ℝ] ℝ) (b : Fin h → ℝ)
    (decode : (Fin h → Bool) → α)
    (he : ∀ x, ∃ z ∈ ssRegular A b, f x = decode (ssSigns A b z)) :
    (Set.range f).ncard ≤ (h + 1) ^ m := by
  have hs : Set.range f ⊆ decode '' (ssSigns A b '' ssRegular A b) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨z, hz, hez⟩ := he x
    exact ⟨_, ⟨z, hz, rfl⟩, hez.symm⟩
  calc
    (Set.range f).ncard ≤
        (decode '' (ssSigns A b '' ssRegular A b)).ncard :=
      Set.ncard_le_ncard hs
    _ ≤ (ssSigns A b '' ssRegular A b).ncard :=
      Set.ncard_image_le
    _ ≤ (h + 1) ^ m := ss_sign_card A b

private lemma ss_entropy_range {X α : Type} [MeasurableSpace X]
    [Fintype α] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → α) (hf : ∀ a, MeasurableSet (f ⁻¹' {a}))
    (n : ℕ) (hn : (Set.range f).ncard ≤ n) :
    shannonEntropy μ f ≤ Real.log (n : ℝ) := by
  classical
  letI : Fintype ↥(Set.range f) := (Set.toFinite (Set.range f)).fintype
  obtain ⟨x, _⟩ :=
    (show ∀ᵐ _x ∂μ, True from Filter.Eventually.of_forall fun _ => trivial).exists
  letI : Nonempty ↥(Set.range f) := ⟨⟨f x, x, rfl⟩⟩
  let g : X → ↥(Set.range f) := fun x => ⟨f x, x, rfl⟩
  have hg : ∀ a, MeasurableSet (g ⁻¹' {a}) := by
    intro a
    have he : g ⁻¹' {a} = f ⁻¹' {a.1} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    rw [he]
    exact hf a.1
  have hc : Fintype.card ↥(Set.range f) ≤ n := by
    rw [← Nat.card_eq_fintype_card]
    first
    | rw [Nat.card_coe_set_eq]
      exact hn
    | simpa using hn
    | simpa [Set.ncard, Set.encard, Nat.card] using hn
  calc
    shannonEntropy μ f ≤ shannonEntropy μ g :=
      shannonEntropy_comp_le μ g hg Subtype.val
    _ ≤ Real.log (Fintype.card ↥(Set.range f) : ℝ) :=
      shannonEntropy_le_log_card μ g hg
    _ ≤ Real.log (n : ℝ) := by
      apply Real.log_le_log
      · exact_mod_cast Fintype.card_pos
      · exact_mod_cast hc

private lemma ss_entropy_decoder {X α : Type} [MeasurableSpace X]
    [Fintype α] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → α) (hf : ∀ a, MeasurableSet (f ⁻¹' {a}))
    {h m : ℕ} (A : Fin h → (Fin m → ℝ) →ₗ[ℝ] ℝ)
    (b : Fin h → ℝ) (decode : (Fin h → Bool) → α)
    (he : ∀ x, ∃ z ∈ ssRegular A b, f x = decode (ssSigns A b z)) :
    shannonEntropy μ f ≤ (m : ℝ) * Real.log ((h : ℝ) + 1) := by
  have hle := ss_entropy_range μ f hf ((h + 1) ^ m)
    (ss_decoder_card f A b decode he)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.log_pow] using hle

private lemma ss_sparse_encoding {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    (T : Finset (Lat k)) (L : (T → SSMark k) → Bit)
    (q : SSTor → SSMark k) (hq : ssCutSpec q)
    (D : ℕ → Finset (Lat k)) (hD : AdmissibleDigits k D) :
    ∃ m h : ℕ → ℕ,
      Tendsto (fun p : ℕ =>
        ((m p : ℝ) * Real.log ((h p : ℝ) + 1)) /
          ((digitSumSet D p).card : ℝ)) atTop (𝓝 0) ∧
      ∀ p : ℕ,
        ∃ (A : Fin (h p) → (Fin (m p) → ℝ) →ₗ[ℝ] ℝ)
          (b : Fin (h p) → ℝ)
          (decode : (Fin (h p) → Bool) → (digitSumSet D p → Bit)),
          ∀ w : SSField k, ssPoly d Finset.univ w →
            ∃ z ∈ ssRegular A b,
              restrictField (digitSumSet D p) (ssCode T L q w) =
                decode (ssSigns A b z) := by
  exact SkewSparseEnc.ss_sparse_encoding hk hd T L q hq D hD

private lemma ss_restrict_meas {k : ℕ} (F : Finset (Lat k)) :
    Measurable (restrictField F) := by
  apply measurable_pi_lambda
  intro g
  exact measurable_pi_apply g.val

private lemma ss_restrict_fiber {k : ℕ} (F : Finset (Lat k))
    (a : F → Bit) :
    MeasurableSet (restrictField F ⁻¹' {a}) := by
  exact (ss_restrict_meas F) (measurableSet_singleton a)

private lemma ss_mask_sparse {X : Type} [MeasurableSpace X]
    {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (a : X → SSField k) (ha : Measurable a)
    (hpoly : ∀ x, ssPoly d Finset.univ (a x))
    (T : Finset (Lat k)) (L : (T → SSMark k) → Bit)
    (q : SSTor → SSMark k) (hq : ssCutSpec q) (hm : Measurable q) :
    SparseDigitZeroEntropy k (μ.map (ssCode T L q ∘ a)) := by
  let v := ssCode T L q ∘ a
  have hv : Measurable v := (ss_code_measurable T L q hm).comp ha
  haveI : IsProbabilityMeasure (μ.map v) :=
    ss_map_prob μ hv
  have hp : MeasurePreserving v μ (μ.map v) := ⟨hv, rfl⟩
  intro D hD
  obtain ⟨m, h, hlim, henc⟩ := ss_sparse_encoding hk hd T L q hq D hD
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hlim ?_ ?_
  · intro p
    exact div_nonneg (shannonEntropy_nonneg (μ.map v) _)
      (Nat.cast_nonneg _)
  · intro p
    obtain ⟨A, b, decode, he⟩ := henc p
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [← shannonEntropy_comp_measurePreserving hp
      (restrictField (digitSumSet D p)) (ss_restrict_fiber _)]
    refine ss_entropy_decoder μ _ ?_ A b decode ?_
    · intro pat
      exact hv (ss_restrict_fiber _ pat)
    · intro x
      exact he (a x) (hpoly x)

private lemma ss_fst_mp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ρ : Measure Y) [IsProbabilityMeasure ρ] :
    MeasurePreserving (Prod.fst : X × Y → X) (μ.prod ρ) μ := by
  refine ⟨measurable_fst, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_fst hs]
  have he : (Prod.fst : X × Y → X) ⁻¹' s = s ×ˢ Set.univ := by
    ext p
    simp
  rw [he, Measure.prod_prod, measure_univ, mul_one]

private lemma ss_snd_mp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ρ : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] :
    MeasurePreserving (Prod.snd : X × Y → Y) (μ.prod ρ) ρ := by
  refine ⟨measurable_snd, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_snd hs]
  have he : (Prod.snd : X × Y → Y) ⁻¹' s = Set.univ ×ˢ s := by
    ext p
    simp
  rw [he, Measure.prod_prod, measure_univ, one_mul]

private lemma ss_entropy_add {k : ℕ}
    (μ ρ : Measure (BinField k))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (F : Finset (Lat k)) :
    shannonEntropy (ssSumLaw μ ρ) (restrictField F) ≤
      shannonEntropy μ (restrictField F) +
        shannonEntropy ρ (restrictField F) := by
  let A : BinField k × BinField k → F → Bit :=
    restrictField F ∘ Prod.fst
  let B : BinField k × BinField k → F → Bit :=
    restrictField F ∘ Prod.snd
  let P : BinField k × BinField k → (F → Bit) × (F → Bit) :=
    fun p => (A p, B p)
  let add : BinField k × BinField k → BinField k :=
    fun p => p.1 + p.2
  have hA : Measurable A := (ss_restrict_meas F).comp measurable_fst
  have hB : Measurable B := (ss_restrict_meas F).comp measurable_snd
  have hP : Measurable P := hA.prodMk hB
  have hpa : MeasurePreserving add (μ.prod ρ) (ssSumLaw μ ρ) :=
    ⟨ss_sum_meas, rfl⟩
  have hfst :
      shannonEntropy (μ.prod ρ) A = shannonEntropy μ (restrictField F) :=
    shannonEntropy_comp_measurePreserving (ss_fst_mp μ ρ)
      (restrictField F) (ss_restrict_fiber F)
  have hsnd :
      shannonEntropy (μ.prod ρ) B = shannonEntropy ρ (restrictField F) :=
    shannonEntropy_comp_measurePreserving (ss_snd_mp μ ρ)
      (restrictField F) (ss_restrict_fiber F)
  have hpair :
      shannonEntropy (μ.prod ρ) P ≤
        shannonEntropy (μ.prod ρ) A + shannonEntropy (μ.prod ρ) B :=
    shannonEntropy_pair_le_add (μ.prod ρ) A B
      (fun a => hA (measurableSet_singleton a))
      (fun b => hB (measurableSet_singleton b))
  rw [hfst, hsnd] at hpair
  rw [← shannonEntropy_comp_measurePreserving hpa
    (restrictField F) (ss_restrict_fiber F)]
  refine le_trans ?_ hpair
  exact shannonEntropy_comp_le (μ.prod ρ) P
    (fun p => hP (measurableSet_singleton p))
    (fun p : (F → Bit) × (F → Bit) => p.1 + p.2)

private lemma ss_sparse_add {k : ℕ}
    (μ ρ : Measure (BinField k))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (hμ : SparseDigitZeroEntropy k μ)
    (hρ : SparseDigitZeroEntropy k ρ) :
    SparseDigitZeroEntropy k (ssSumLaw μ ρ) := by
  haveI : IsProbabilityMeasure (ssSumLaw μ ρ) :=
    ss_map_prob (μ.prod ρ) ss_sum_meas
  intro D hD
  have hlim := (hμ D hD).add (hρ D hD)
  rw [zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hlim ?_ ?_
  · intro p
    exact div_nonneg (shannonEntropy_nonneg (ssSumLaw μ ρ) _)
      (Nat.cast_nonneg _)
  · intro p
    dsimp only
    rw [← add_div]
    exact div_le_div_of_nonneg_right
      (ss_entropy_add μ ρ (digitSumSet D p)) (Nat.cast_nonneg _)

private lemma ss_push {k : ℕ} (hk : 2 ≤ k)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (S : Fin k → X ≃ₜ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hs : ssStrict S μ) (π : X → BinField k)
    (hm : Measurable π)
    (he : ∀ j x, π (S j x) = shift (Pi.single j (1 : ℤ)) (π x))
    (hc : μ {x | ¬ ContinuousAt (fun z => π z 0) x} = 0) :
    ∃ K : Set (BinField k),
      IsStrictlyErgodicSubshift k K (μ.map π) ∧
      (ZeroLatticeEntropy k (μ.map π) → ZeroTopoEntropy k K) := by
  obtain ⟨hcomm, hmp, hsupp, huniq⟩ := hs
  have hk' : 1 ≤ k := by omega
  exact ⟨{w | ∀ U : Set (BinField k), IsOpen U → w ∈ U → 0 < μ.map π U},
    strictlyErgodic_push_of_ae_continuous hk' S μ
      hcomm hmp hsupp huniq π hm he hc⟩

private lemma ss_strict_parts {k : ℕ} {K : Set (BinField k)}
    {ν : Measure (BinField k)}
    (h : IsStrictlyErgodicSubshift k K ν) :
    IsSubshift k K ∧ IsMinimalSubshift k K ∧ ν Kᶜ = 0 := by
  exact ⟨h.1, h.2.1, h.2.2.2.1⟩

private lemma ss_lattice_zero {k : ℕ} (hk : 2 ≤ k)
    (K : Set (BinField k)) (ν : Measure (BinField k))
    (hse : IsStrictlyErgodicSubshift k K ν)
    (hs : SparseDigitZeroEntropy k ν) :
    ZeroLatticeEntropy k ν := by
  have hk' : 1 ≤ k := by omega
  exact zeroLatticeEntropy_of_sparseDigitZeroEntropy hk' hse.2.2.1 hs

set_option maxHeartbeats 1500000 in
private lemma ss_finish {k R : ℕ} (hk : 2 ≤ k) (hR : 1 ≤ R)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (ν₀ : Measure (BinField k)) [IsProbabilityMeasure ν₀]
    (hsparse₀ : SparseDigitZeroEntropy k ν₀)
    (hfail₀ : ¬ ConvergesAE ν₀ (simplexAvg k))
    (S : Fin k → X ≃ₜ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hstrict : ssStrict S μ)
    (b : X → BinField k) (a : X → SSField k)
    (hb : Continuous b) (ha : Continuous a)
    (heb : ∀ j x, b (S j x) = shift (Pi.single j (1 : ℤ)) (b x))
    (hea : ∀ j x g, a (S j x) g = a x (g + Pi.single j (1 : ℤ)))
    (hind : ssIndependent μ ν₀ b a)
    (T : Finset (Lat k)) (L : (T → SSMark k) → Bit)
    (q : SSTor → SSMark k) (hq : Measurable q)
    (hqc : ∀ g : Lat k, ∀ᵐ x ∂μ, ContinuousAt q (a x g))
    (hsparse : SparseDigitZeroEntropy k (μ.map (ssCode T L q ∘ a)))
    (hfair : ∀ U : Set (Lat k), ThinProj k R U →
      IndepFairOn k (μ.map (ssCode T L q ∘ a)) U)
    (N : ℕ) (η : ℝ) (hη : 0 < η)
    (hmean : ∀ n : ℕ, N ≤ n →
      (∫ w, bitSign (simplexParity k n w)
        ∂μ.map (ssCode T L q ∘ a)) = η) :
    ∃ (K : Set (BinField k)) (ν : Measure (BinField k)),
      IsStrictlyErgodicSubshift k K ν ∧
      IsFreeSubshift k K ∧
      ZeroTopoEntropy k K ∧
      ZeroLatticeEntropy k ν ∧
      SparseDigitZeroEntropy k ν ∧
      (∀ U : Set (Lat k), ThinProj k R U → IndepFairOn k ν U) ∧
      ¬ ConvergesAE ν (simplexAvg k) := by
  let v := ssCode T L q
  let ρ := μ.map (v ∘ a)
  let π : X → BinField k := fun x => b x + v (a x)
  let ν := ssSumLaw ν₀ ρ
  have hv : Measurable v := ss_code_measurable T L q hq
  haveI : IsProbabilityMeasure ρ :=
    ss_map_prob μ (hv.comp ha.measurable)
  haveI : IsProbabilityMeasure ν :=
    ss_map_prob (ν₀.prod ρ) ss_sum_meas
  have hm : Measurable π := hb.measurable.add (hv.comp ha.measurable)
  have he : ∀ j x, π (S j x) = shift (Pi.single j (1 : ℤ)) (π x) := by
    intro j x
    have hev := ss_code_equivariant S a hea T L q j x
    change b (S j x) + ssCode T L q (a (S j x)) =
      shift (Pi.single j (1 : ℤ)) (b x + ssCode T L q (a x))
    rw [heb, hev]
    rfl
  have hc : μ {x | ¬ ContinuousAt (fun z => π z 0) x} = 0 := by
    apply ae_iff.mp
    filter_upwards [ss_code_ae_continuous μ a ha T L q hqc] with x hx
    have hπ : ContinuousAt π x := hb.continuousAt.add hx
    exact (continuous_apply (0 : Lat k)).continuousAt.comp hπ
  have hlaw : μ.map π = ν :=
    ss_sum_law μ ν₀ b a hb.measurable ha.measurable hind v hv
  obtain ⟨K, hse, htop⟩ := ss_push hk S μ hstrict π hm he hc
  rw [hlaw] at hse htop
  have hs : SparseDigitZeroEntropy k ν :=
    ss_sparse_add ν₀ ρ hsparse₀ hsparse
  have hz := ss_lattice_zero hk K ν hse hs
  have hf : ∀ U : Set (Lat k), ThinProj k R U → IndepFairOn k ν U := by
    intro U hU
    exact indepFairOn_add_indep ν₀ ρ (hfair U hU)
  obtain ⟨hsub, hmin, hsupp⟩ := ss_strict_parts hse
  have hfree : IsFreeSubshift k K :=
    isFreeSubshift_of_indepFairOn_thinProj hk hR hsub hmin hsupp hf
  have hfail : ¬ ConvergesAE ν (simplexAvg k) :=
    not_convergesAE_add_pos_mean ν₀ ρ hfail₀ N η hη hmean
  exact ⟨K, ν, hse, hfree, htop hz, hz, hs, hf, hfail⟩

set_option maxHeartbeats 2000000 in
theorem exists_thinProj_fair_witness {k R : ℕ} (hk : 2 ≤ k) (hR : 1 ≤ R)
    (K₀ : Set (BinField k)) (ν₀ : Measure (BinField k))
    (hse₀ : IsStrictlyErgodicSubshift k K₀ ν₀)
    (htopo₀ : ZeroTopoEntropy k K₀)
    (hsparse₀ : SparseDigitZeroEntropy k ν₀)
    (hfail₀ : ¬ ConvergesAE ν₀ (simplexAvg k)) :
    ∃ (K : Set (BinField k)) (ν : Measure (BinField k)),
      IsStrictlyErgodicSubshift k K ν ∧
      IsFreeSubshift k K ∧
      ZeroTopoEntropy k K ∧
      ZeroLatticeEntropy k ν ∧
      SparseDigitZeroEntropy k ν ∧
      (∀ S : Set (Lat k), ThinProj k R S → IndepFairOn k ν S) ∧
      ¬ ConvergesAE ν (simplexAvg k) := by
  obtain ⟨B, T, L, N, η, hB, hη, hchar, hmean⟩ :=
    ss_finite_local_rule hk hR
  have hk' : 1 ≤ k := by omega
  have hd : 1 ≤ k * B := Nat.mul_pos hk' hB
  haveI : IsProbabilityMeasure ν₀ := (ss_base_system K₀ ν₀ hse₀).1
  obtain ⟨X, tX, cX, t2X, scX, mX, bX, S, μ, hμ, b, a,
    hstrict, hb, ha, heb, hea, hind, hpoly, hcancel⟩ :=
      ss_tower_all hk hd K₀ ν₀ hse₀ Finset.univ
  have hthin := ss_thin_cancel hk' μ a hcancel
  obtain ⟨q, hspec, hq, hqc, hunif⟩ :=
    ss_quantize hk hB μ a ha hthin
  let m : X → Lat k → SSMark k := fun x g => q (a x g)
  have hv : Measurable (fun x => ssLocal T L (m x)) :=
    (ss_code_measurable T L q hq).comp ha.measurable
  have hsparse := ss_mask_sparse hk hd μ a ha.measurable hpoly T L q hspec hq
  have hfair := ss_mask_fair μ m hunif T L hv hchar
  have hpos := ss_mask_mean μ m hunif T L hv N η hmean
  exact ss_finish hk hR ν₀ hsparse₀ hfail₀ S μ hstrict b a hb ha heb hea
    hind T L q hq hqc hsparse hfair N η hη hpos

end SimplexParity
end
