-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.Defs

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
namespace SimplexParity

/-- Restricting a uniquely ergodic compact metrizable zero-dimensional `ℤ^k`-system `(X, S_X, μ_X)`
to the topological support of `μ_X` produces a strictly ergodic (uniquely ergodic + full support)
compact metrizable zero-dimensional `ℤ^k`-system `(X', S_X', μ_X')`, preserving any measure-theoretic
isomorphism `(Φ, Ψ)` with `(Y, S_Y, μ_Y)` (Section 5: "Restrict to its support to obtain a
strictly ergodic model"). -/
theorem restrict_to_support_strictly_ergodic {k : ℕ}
    {X Y : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [TotallyDisconnectedSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y]
    (S_X : Fin k → X ≃ₜ X) (μ_X : Measure X) [IsProbabilityMeasure μ_X]
    (S_Y : Fin k → Y → Y) (μ_Y : Measure Y) [IsProbabilityMeasure μ_Y]
    (Φ : X → Y) (Ψ : Y → X)
    (hcomm : ∀ i j x, S_X i (S_X j x) = S_X j (S_X i x))
    (hmp : ∀ j, MeasurePreserving (S_X j) μ_X μ_X)
    (huniq : ∀ ν : Measure X, IsProbabilityMeasure ν →
      (∀ j, MeasurePreserving (S_X j) ν ν) → ν = μ_X)
    (hΦ : MeasurePreserving Φ μ_X μ_Y)
    (hΨ : MeasurePreserving Ψ μ_Y μ_X)
    (hΨΦ : ∀ᵐ x ∂μ_X, Ψ (Φ x) = x)
    (hΦΨ : ∀ᵐ y ∂μ_Y, Φ (Ψ y) = y)
    (hinter : ∀ j : Fin k, ∀ᵐ x ∂μ_X, Φ (S_X j x) = S_Y j (Φ x)) :
    ∃ (X' : Type) (_ : TopologicalSpace X') (_ : CompactSpace X') (_ : T2Space X')
      (_ : SecondCountableTopology X') (_ : TotallyDisconnectedSpace X')
      (_ : MeasurableSpace X') (_ : BorelSpace X')
      (S_X' : Fin k → X' ≃ₜ X') (μ_X' : Measure X') (_ : IsProbabilityMeasure μ_X')
      (Φ' : X' → Y) (Ψ' : Y → X'),
      (∀ i j x, S_X' i (S_X' j x) = S_X' j (S_X' i x)) ∧
      (∀ j, MeasurePreserving (S_X' j) μ_X' μ_X') ∧
      (∀ U : Set X', IsOpen U → U.Nonempty → 0 < μ_X' U) ∧
      (∀ ν : Measure X', IsProbabilityMeasure ν →
        (∀ j, MeasurePreserving (S_X' j) ν ν) → ν = μ_X') ∧
      MeasurePreserving Φ' μ_X' μ_Y ∧
      MeasurePreserving Ψ' μ_Y μ_X' ∧
      (∀ᵐ x ∂μ_X', Ψ' (Φ' x) = x) ∧
      (∀ᵐ y ∂μ_Y, Φ' (Ψ' y) = y) ∧
      (∀ j : Fin k, ∀ᵐ x ∂μ_X', Φ' (S_X' j x) = S_Y j (Φ' x)) := by
  classical
  let K : Set X := {x | ∀ U : Set X, IsOpen U → x ∈ U → 0 < μ_X U}
  have hKc_eq : Kᶜ = ⋃ (U : {U : Set X // IsOpen U ∧ μ_X U = 0}), U.1 := by
    ext x
    simp only [K, mem_compl_iff, mem_ofPred_eq, not_forall, not_lt, nonpos_iff_eq_zero,
      mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨U, hU, hxU, hμU⟩; exact ⟨U, ⟨hU, hμU⟩, hxU⟩
    · rintro ⟨U, ⟨hU, hμU⟩, hxU⟩; exact ⟨U, hU, hxU, hμU⟩
  have hKc_open : IsOpen Kᶜ := by
    rw [hKc_eq]; exact isOpen_iUnion (fun U => U.2.1)
  have hK_closed : IsClosed K := isOpen_compl_iff.mp hKc_open
  have hK_meas : MeasurableSet K := hK_closed.measurableSet
  have hμKc : μ_X Kᶜ = 0 := by
    obtain ⟨s, hs_count, hs_eq⟩ :=
      TopologicalSpace.isOpen_iUnion_countable
        (fun U : {U : Set X // IsOpen U ∧ μ_X U = 0} => U.1) (fun U => U.2.1)
    rw [hKc_eq, ← hs_eq]
    have : Countable s := hs_count.to_subtype
    rw [biUnion_eq_iUnion]
    exact measure_iUnion_null (fun U : s => U.1.2.2)
  have hμK : μ_X K = 1 := by
    have h1 := measure_add_measure_compl (μ := μ_X) hK_meas
    rw [hμKc, add_zero, measure_univ] at h1
    exact h1
  have hK_nonempty : K.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, measure_empty] at hμK
    exact zero_ne_one hμK
  obtain ⟨x₀, hx₀⟩ := hK_nonempty
  have hmp_symm : ∀ j, MeasurePreserving (S_X j).symm μ_X μ_X := by
    intro j
    refine ⟨(S_X j).symm.continuous.measurable, ?_⟩
    ext E hE
    rw [Measure.map_apply (S_X j).symm.continuous.measurable hE]
    have hpre : (S_X j) ⁻¹' ((S_X j).symm ⁻¹' E) = E := by
      ext x; simp
    have hE' : MeasurableSet ((S_X j).symm ⁻¹' E) :=
      (S_X j).symm.continuous.measurable hE
    have h := (hmp j).measure_preimage hE'.nullMeasurableSet
    rw [hpre] at h
    exact h.symm
  have hK_fwd : ∀ j x, x ∈ K → S_X j x ∈ K := by
    intro j x hx U hU hSxU
    have hpre_open : IsOpen ((S_X j) ⁻¹' U) := (S_X j).continuous.isOpen_preimage U hU
    have hpos : 0 < μ_X ((S_X j) ⁻¹' U) := hx _ hpre_open hSxU
    rwa [(hmp j).measure_preimage hU.measurableSet.nullMeasurableSet] at hpos
  have hK_bwd : ∀ j x, x ∈ K → (S_X j).symm x ∈ K := by
    intro j x hx U hU hSxU
    have hpre_open : IsOpen ((S_X j).symm ⁻¹' U) := (S_X j).symm.continuous.isOpen_preimage U hU
    have hpos : 0 < μ_X ((S_X j).symm ⁻¹' U) := hx _ hpre_open hSxU
    rwa [(hmp_symm j).measure_preimage hU.measurableSet.nullMeasurableSet] at hpos
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_closed.isCompact
  have hme : MeasurableEmbedding (Subtype.val : K → X) :=
    MeasurableEmbedding.subtypeVal hK_meas
  let S_X' : Fin k → K ≃ₜ K := fun j =>
    { toFun := fun x => ⟨S_X j x.1, hK_fwd j x.1 x.2⟩
      invFun := fun x => ⟨(S_X j).symm x.1, hK_bwd j x.1 x.2⟩
      left_inv := fun x => Subtype.ext ((S_X j).symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext ((S_X j).apply_symm_apply x.1)
      continuous_toFun := ((S_X j).continuous.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := ((S_X j).symm.continuous.comp continuous_subtypeVal).subtype_mk _ }
  let μ_X' : Measure K := μ_X.comap (Subtype.val : K → X)
  have hμ'_apply : ∀ E : Set K, MeasurableSet E → μ_X' E = μ_X (Subtype.val '' E) := by
    intro E hE
    exact Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs => hme.measurableSet_image.mpr hs) μ_X hE
  have hμ'_map : μ_X'.map (Subtype.val : K → X) = μ_X := by
    ext A hA
    rw [Measure.map_apply hme.measurable hA, hμ'_apply _ (hme.measurable hA)]
    have himg : (Subtype.val : K → X) '' ((Subtype.val : K → X) ⁻¹' A) = A ∩ K := by
      ext x; simp [and_comm]
    rw [himg]
    have hsplit := measure_inter_add_sdiff (μ := μ_X) A hK_meas
    have hdiff0 : μ_X (A \ K) = 0 :=
      measure_mono_null (fun x hx => hx.2) hμKc
    rw [hdiff0, add_zero] at hsplit
    exact hsplit
  have hval_mp : MeasurePreserving (Subtype.val : K → X) μ_X' μ_X :=
    ⟨hme.measurable, hμ'_map⟩
  have : IsProbabilityMeasure μ_X' := by
    constructor
    rw [hμ'_apply Set.univ MeasurableSet.univ, Subtype.coe_image_univ]
    exact hμK
  have hcomm' : ∀ i j x, S_X' i (S_X' j x) = S_X' j (S_X' i x) := by
    intro i j x; exact Subtype.ext (hcomm i j x.1)
  have hmp' : ∀ j, MeasurePreserving (S_X' j) μ_X' μ_X' := by
    intro j
    refine ⟨(S_X' j).continuous.measurable, ?_⟩
    ext E hE
    rw [Measure.map_apply (S_X' j).continuous.measurable hE,
      hμ'_apply _ ((S_X' j).continuous.measurable hE), hμ'_apply E hE]
    have himg : (Subtype.val : K → X) '' ((S_X' j) ⁻¹' E) =
        (S_X j) ⁻¹' ((Subtype.val : K → X) '' E) := by
      ext y
      constructor
      · rintro ⟨⟨z, hz⟩, hzE, rfl⟩
        exact ⟨⟨S_X j z, hK_fwd j z hz⟩, hzE, rfl⟩
      · rintro ⟨⟨w, hw⟩, hwE, hyw⟩
        change w = S_X j y at hyw
        have hyK : y ∈ K := by
          have := hK_bwd j w hw
          rwa [hyw, (S_X j).symm_apply_apply] at this
        refine ⟨⟨y, hyK⟩, ?_, rfl⟩
        change ⟨S_X j y, _⟩ ∈ E
        convert hwE using 1
        exact Subtype.ext hyw.symm
    rw [himg, (hmp j).measure_preimage (hme.measurableSet_image.mpr hE).nullMeasurableSet]
  have hsupp' : ∀ U : Set K, IsOpen U → U.Nonempty → 0 < μ_X' U := by
    intro U hU ⟨⟨x, hx⟩, hxU⟩
    obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU
    have hxV : x ∈ V := hxU
    have hpos : 0 < μ_X V := hx V hV_open hxV
    have hEq : μ_X' ((Subtype.val : K → X) ⁻¹' V) = μ_X V := by
      rw [← Measure.map_apply hme.measurable hV_open.measurableSet, hμ'_map]
    rwa [hEq]
  have huniq' : ∀ ν : Measure K, IsProbabilityMeasure ν →
      (∀ j, MeasurePreserving (S_X' j) ν ν) → ν = μ_X' := by
    intro ν hν_prob hν_mp
    have hν_map_prob : IsProbabilityMeasure (ν.map (Subtype.val : K → X)) :=
      ⟨by rw [Measure.map_apply hme.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hν_map_mp : ∀ j, MeasurePreserving (S_X j) (ν.map Subtype.val) (ν.map Subtype.val) := by
      intro j
      refine ⟨(S_X j).continuous.measurable, ?_⟩
      rw [Measure.map_map (S_X j).continuous.measurable hme.measurable]
      have hcomp : (S_X j) ∘ (Subtype.val : K → X) = (Subtype.val : K → X) ∘ (S_X' j) := by
        ext x; rfl
      rw [hcomp, ← Measure.map_map hme.measurable (S_X' j).continuous.measurable, (hν_mp j).map_eq]
    have hEq : ν.map (Subtype.val : K → X) = μ_X := huniq _ hν_map_prob hν_map_mp
    ext E hE
    rw [hμ'_apply E hE, ← hEq, Measure.map_apply hme.measurable (hme.measurableSet_image.mpr hE)]
    rw [Set.preimage_image_eq E Subtype.val_injective]
  let Φ' : K → Y := fun x => Φ x.1
  let gΨ : Y → X := fun y => if Ψ y ∈ K then Ψ y else x₀
  have hgΨ_meas : Measurable gΨ :=
    Measurable.ite (hΨ.measurable hK_meas) hΨ.measurable measurable_const
  have hgΨ_mem : ∀ y, gΨ y ∈ K := by
    intro y; dsimp only [gΨ]; split_ifs with h; exact h; exact hx₀
  let Ψ' : Y → K := fun y => ⟨gΨ y, hgΨ_mem y⟩
  have hΨ'_meas : Measurable Ψ' := hgΨ_meas.subtype_mk
  have hΨ_ae_K : ∀ᵐ y ∂μ_Y, Ψ y ∈ K := by
    rw [ae_iff]
    have : {y | ¬ Ψ y ∈ K} = Ψ ⁻¹' Kᶜ := rfl
    rw [this, hΨ.measure_preimage hK_meas.compl.nullMeasurableSet, hμKc]
  have hvalΨ'_ae : (fun y => (Ψ' y).1) =ᵐ[μ_Y] Ψ := by
    filter_upwards [hΨ_ae_K] with y hy
    change (if Ψ y ∈ K then Ψ y else x₀) = Ψ y
    split_ifs; rfl
  have hΦ'_mp : MeasurePreserving Φ' μ_X' μ_Y := hΦ.comp hval_mp
  have hΨ'_mp : MeasurePreserving Ψ' μ_Y μ_X' := by
    refine ⟨hΨ'_meas, ?_⟩
    ext E hE
    rw [Measure.map_apply hΨ'_meas hE, hμ'_apply E hE]
    have hmap_val : (μ_Y.map Ψ').map (Subtype.val : K → X) = μ_X := by
      rw [Measure.map_map hme.measurable hΨ'_meas]
      calc μ_Y.map ((Subtype.val : K → X) ∘ Ψ')
          = μ_Y.map Ψ := Measure.map_congr hvalΨ'_ae
        _ = μ_X := hΨ.map_eq
    rw [← hmap_val, Measure.map_apply hme.measurable (hme.measurableSet_image.mpr hE),
      Set.preimage_image_eq E Subtype.val_injective, Measure.map_apply hΨ'_meas hE]
  have hΨ'Φ' : ∀ᵐ x ∂μ_X', Ψ' (Φ' x) = x := by
    have h1 : ∀ᵐ x ∂μ_X', Ψ (Φ x.1) = x.1 := hval_mp.quasiMeasurePreserving.ae hΨΦ
    filter_upwards [h1] with x hx
    apply Subtype.ext
    have hxK : Ψ (Φ x.1) ∈ K := by rw [hx]; exact x.2
    show (if Ψ (Φ x.1) ∈ K then Ψ (Φ x.1) else x₀) = x.1
    split_ifs; exact hx
  have hΦ'Ψ' : ∀ᵐ y ∂μ_Y, Φ' (Ψ' y) = y := by
    filter_upwards [hΨ_ae_K, hΦΨ] with y hyK hy
    show Φ (if Ψ y ∈ K then Ψ y else x₀) = y
    split_ifs; exact hy
  have hinter' : ∀ j : Fin k, ∀ᵐ x ∂μ_X', Φ' (S_X' j x) = S_Y j (Φ' x) := by
    intro j
    exact hval_mp.quasiMeasurePreserving.ae (hinter j)
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, S_X', μ_X', inferInstance, Φ', Ψ',
    hcomm', hmp', hsupp', huniq', hΦ'_mp, hΨ'_mp, hΨ'Φ', hΦ'Ψ', hinter'⟩

end SimplexParity
end
