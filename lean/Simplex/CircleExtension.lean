-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory Finset BigOperators
namespace SimplexParity

private abbrev Fiber := AddCircle (1 : ℝ)

private def wave (m : ℤ) : C(Fiber, ℂ) := AddCircle.fourier m

private lemma wave_zero (x : Fiber) : wave 0 x = 1 := by
  change (AddCircle.toCircle ((0 : ℤ) • x) : ℂ) = 1
  simp

private lemma wave_add (m : ℤ) (x y : Fiber) :
    wave m (x + y) = wave m x * wave m y := by
  change (AddCircle.toCircle (m • (x + y)) : ℂ) = _
  rw [smul_add, AddCircle.toCircle_add]
  rfl

private lemma wave_add_index (m n : ℤ) (x : Fiber) :
    wave (m + n) x = wave m x * wave n x := by
  change (AddCircle.toCircle ((m + n) • x) : ℂ) = _
  rw [add_smul, AddCircle.toCircle_add]
  rfl

private lemma wave_unit (m : ℤ) (x : Fiber) :
    wave m x * star (wave m x) = 1 := by
  have hn : ‖wave m x‖ = 1 := Circle.norm_coe _
  change wave m x * (starRingEnd ℂ) (wave m x) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
  simp

private lemma wave_neg (m : ℤ) (x : Fiber) :
    wave (-m) x = star (wave m x) := by
  have hn : wave m x ≠ 0 := by
    intro h
    have hu := wave_unit m x
    rw [h, zero_mul] at hu
    exact zero_ne_one hu
  apply mul_left_cancel₀ hn
  rw [← wave_add_index, add_neg_cancel, wave_zero, wave_unit]

private lemma wave_injective (x y : Fiber) (h : wave 1 x = wave 1 y) :
    x = y := by
  change (AddCircle.toCircle ((1 : ℤ) • x) : ℂ) =
    (AddCircle.toCircle ((1 : ℤ) • y) : ℂ) at h
  rw [one_zsmul, one_zsmul] at h
  exact AddCircle.injective_toCircle (by norm_num : (1 : ℝ) ≠ 0) (Subtype.ext h)

private lemma wave_fiber_countable (m : ℤ) (hm : m ≠ 0) (c : ℂ) :
    {t : ℝ | wave m (t : Fiber) = c}.Countable := by
  classical
  let B := {t : ℝ | wave m (t : Fiber) = c}
  by_cases hB : B.Nonempty
  · obtain ⟨x, hx⟩ := hB
    change wave m (x : Fiber) = c at hx
    let r : ℤ → ℝ := fun n => ((n : ℝ) + (m : ℝ) * x) / (m : ℝ)
    apply (Set.countable_range r).mono
    intro y hy
    change wave m (y : Fiber) = c at hy
    have hxy : m • (y : Fiber) = m • (x : Fiber) := by
      apply wave_injective
      change (AddCircle.toCircle ((1 : ℤ) • (m • (y : Fiber))) : ℂ) =
        (AddCircle.toCircle ((1 : ℤ) • (m • (x : Fiber))) : ℂ)
      rw [one_zsmul, one_zsmul]
      exact hy.trans hx.symm
    let π : ℝ →+ Fiber := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
    have hzero : π (m • y - m • x) = 0 := by
      rw [map_sub, map_zsmul, map_zsmul]
      exact sub_eq_zero.mpr hxy
    have hmem : m • y - m • x ∈ AddSubgroup.zmultiples (1 : ℝ) := by
      have hk : m • y - m • x ∈ π.ker := hzero
      unfold π at hk
      rw [QuotientAddGroup.ker_mk'] at hk
      exact hk
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    refine ⟨n, ?_⟩
    change ((n : ℝ) + (m : ℝ) * x) / (m : ℝ) = y
    rw [div_eq_iff (Int.cast_ne_zero.mpr hm)]
    simp only [zsmul_eq_mul, mul_one] at hn
    rw [hn, sub_add_cancel, mul_comm]
  · change B.Countable
    rw [Set.not_nonempty_iff_eq_empty.mp hB]
    exact Set.countable_empty

private lemma independent_avoiding_countable (B : Set ℝ) (hB : B.Countable)
    (n : ℕ) :
    ∃ a : Fin n → ℝ, LinearIndependent ℚ (Fin.cons (1 : ℝ) a) ∧
      ∀ i, a i ∉ B := by
  classical
  induction n with
  | zero =>
    refine ⟨Fin.elim0, ?_, fun i => Fin.elim0 i⟩
    rw [Fintype.linearIndependent_iff]
    intro q hq i
    have hi : i = 0 := by omega
    subst i
    simpa [Fin.sum_univ_succ, Rat.smul_def] using hq
  | succ n ih =>
    obtain ⟨a, ha, havoid⟩ := ih
    let v : Fin (n + 1) → ℝ := Fin.cons (1 : ℝ) a
    let L : (Fin (n + 1) → ℚ) → ℝ := fun q => ∑ i, q i • v i
    have hex : ∃ t : ℝ, t ∉ B ∪ Set.range L := by
      by_contra! hall
      have he : B ∪ Set.range L = Set.univ := Set.eq_univ_of_forall hall
      have hz := (hB.union (Set.countable_range L)).measure_zero (volume : Measure ℝ)
      rw [he] at hz
      exact (ne_of_gt (isOpen_univ.measure_pos (volume : Measure ℝ)
        Set.univ_nonempty)) hz
    obtain ⟨t, ht⟩ := hex
    have htB : t ∉ B := fun h => ht (Or.inl h)
    have htL : t ∉ Set.range L := fun h => ht (Or.inr h)
    refine ⟨Fin.cons t a, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro q hq
      let r : Fin (n + 1) → ℚ :=
        Fin.cons (q 0) (fun i : Fin n => q i.succ.succ)
      have he : q (Fin.succ 0) • t + (∑ i, r i • v i) = 0 := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hq
        rw [Fin.sum_univ_succ]
        simp only [r, v, Fin.cons_zero, Fin.cons_succ] at hq ⊢
        exact (add_left_comm _ _ _).trans hq
      have hqt : q (Fin.succ 0) = 0 := by
        by_contra hne
        apply htL
        refine ⟨fun i => (-(q (Fin.succ 0))⁻¹) * r i, ?_⟩
        change (∑ i, ((-(q (Fin.succ 0))⁻¹) * r i) • v i) = t
        simp only [mul_smul, ← Finset.smul_sum]
        have hr : (∑ i, r i • v i) = -(q (Fin.succ 0) • t) :=
          eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he)
        rw [hr, neg_smul, smul_neg, neg_neg, inv_smul_smul₀ hne]
      rw [hqt, zero_smul, zero_add] at he
      have hr := Fintype.linearIndependent_iff.mp ha r he
      intro i
      cases i using Fin.cases with
      | zero => exact hr 0
      | succ i =>
        cases i using Fin.cases with
        | zero => exact hqt
        | succ i => exact hr i.succ
    · intro i
      cases i using Fin.cases with
      | zero => exact htB
      | succ i => exact havoid i

section Hilbert

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private def eigenvalues (U : E →ₗᵢ[ℂ] E) : Set ℂ :=
  {c | c * star c = 1 ∧ ∃ u : E, u ≠ 0 ∧ U u = c • u}

private lemma eigen_orthogonal (U : E →ₗᵢ[ℂ] E)
    {c d : ℂ} (hc : c * star c = 1) (hne : c ≠ d)
    {u v : E} (hu : U u = c • u) (hv : U v = d • v) :
    inner ℂ u v = 0 := by
  change c * (starRingEnd ℂ) c = 1 at hc
  have he : c * inner ℂ u v = d * inner ℂ u v := by
    calc
      c * inner ℂ u v = c * inner ℂ (U u) (U v) := by
        rw [U.inner_map_map]
      _ = d * inner ℂ u v := by
        rw [hu, hv, inner_smul_left, inner_smul_right, ← mul_assoc, hc, one_mul]
  have hz : (c - d) * inner ℂ u v = 0 := by
    rw [sub_mul, he, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

private lemma orthogonal_dist_lower {u v : E} (hu : u ≠ 0)
    (h : inner ℂ u v = 0) : ‖u‖ ≤ dist u v := by
  rw [dist_eq_norm]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hu)
  have hh := norm_inner_le_norm (𝕜 := ℂ) u (u - v)
  rw [inner_sub_right, h, sub_zero, inner_self_eq_norm_sq_to_K] at hh
  simpa [pow_two, abs_of_nonneg (norm_nonneg u)] using hh

private lemma eigenvalues_countable [TopologicalSpace.SeparableSpace E]
    (U : E →ₗᵢ[ℂ] E) : (eigenvalues U).Countable := by
  classical
  let D := eigenvalues U
  have hex : ∀ c : D, ∃ u : E, u ≠ 0 ∧ U u = (c : ℂ) • u :=
    fun c => c.property.2
  choose u hu hU using hex
  obtain ⟨⟨s, hs, hdense⟩⟩ := (inferInstance : TopologicalSpace.SeparableSpace E)
  letI : Countable s := Set.countable_coe_iff.mpr hs
  have hd : ∀ c : D, ∃ y : s, dist (u c) (y : E) < ‖u c‖ / 2 := by
    intro c
    obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.mp (hdense (u c)) _
      (half_pos (norm_pos_iff.mpr (hu c)))
    exact ⟨⟨y, hy⟩, hyd⟩
  choose n hn using hd
  have hinj : Function.Injective n := by
    intro c d hcd
    by_contra hne
    have hne' : (c : ℂ) ≠ (d : ℂ) := fun h => hne (Subtype.ext h)
    have h₁ := eigen_orthogonal U c.property.1 hne' (hU c) (hU d)
    have h₂ := eigen_orthogonal U d.property.1 hne'.symm (hU d) (hU c)
    have h₃ := orthogonal_dist_lower (hu c) h₁
    have h₄ := orthogonal_dist_lower (hu d) h₂
    rw [dist_comm (u d) (u c)] at h₄
    have h₅ := hn c
    have h₆ := hn d
    rw [← hcd, dist_comm (u d)] at h₆
    have h₇ := dist_triangle (u c) (n c : E) (u d)
    linarith
  exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)

private lemma hilbert_represent [CompleteSpace E]
    (A : E →ₗᵢ[ℂ] F) (w : F) :
    ∃ g : E, ∀ f : E, inner ℂ g f = inner ℂ w (A f) := by
  let K : Submodule ℂ F := A.toLinearMap.range
  have hK : IsComplete (K : Set F) := by
    change IsComplete (Set.range ⇑A)
    first
    | exact A.isometry.isUniformInducing.isComplete_range
    | exact A.isometry.isComplete_range
    | exact isComplete_range A.isometry.isUniformInducing
  letI : CompleteSpace K := by
    first
    | exact hK.completeSpace_coe
    | exact completeSpace_coe_iff_isComplete.mpr hK
    | exact isComplete_iff_completeSpace_coe.mp hK
  obtain ⟨hex⟩ := (inferInstance : K.HasOrthogonalProjection)
  obtain ⟨v, hv, horth⟩ := hex w
  change ∃ g : E, A g = v at hv
  obtain ⟨g, rfl⟩ := hv
  refine ⟨g, fun f => ?_⟩
  have hh : inner ℂ (A f) (w - A g) = 0 := horth (A f) ⟨f, rfl⟩
  have hh' : inner ℂ (w - A g) (A f) = 0 := inner_eq_zero_symm.mp hh
  rw [inner_sub_left, A.inner_map_map] at hh'
  exact (sub_eq_zero.mp hh').symm

private lemma intertwining_orthogonal [CompleteSpace E]
    (U : E →ₗᵢ[ℂ] E) (V : F →ₗᵢ[ℂ] F) (A : E →ₗᵢ[ℂ] F)
    (hcomm : ∀ f, V (A f) = A (U f))
    {c : ℂ} (hc : c * star c = 1) (havoid : c ∉ eigenvalues U)
    {w : F} (hw : V w = c • w) (f : E) :
    inner ℂ w (A f) = 0 := by
  obtain ⟨g, hg⟩ := hilbert_represent A w
  change c * (starRingEnd ℂ) c = 1 at hc
  have hs (x : E) : inner ℂ g (U x) = c * inner ℂ g x := by
    rw [hg, hg]
    have h := V.inner_map_map w (A x)
    rw [hw, hcomm, inner_smul_left] at h
    rw [← h, ← mul_assoc, hc, one_mul]
  have he : U g = c • g := by
    have hsc : (starRingEnd ℂ) c * c = 1 := (mul_comm _ _).trans hc
    have h₁ : inner ℂ (U g - c • g) (U g) = 0 := by
      rw [inner_sub_left, U.inner_map_map, inner_smul_left, hs,
        ← mul_assoc, hsc, one_mul, sub_self]
    have h₂ : inner ℂ (c • g) (U g - c • g) = 0 := by
      rw [inner_smul_left, inner_sub_right, hs, inner_smul_right, sub_self, mul_zero]
    have h₃ : inner ℂ (U g) (U g - c • g) = 0 :=
      inner_eq_zero_symm.mp h₁
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [inner_sub_left, h₃, h₂, sub_zero]
  have hg0 : g = 0 := by
    by_contra hn
    exact havoid ⟨hc, g, hn, he⟩
  rw [← hg, hg0, inner_zero_left]

private lemma choose_angles [TopologicalSpace.SeparableSpace E]
    (U : E →ₗᵢ[ℂ] E) (k : ℕ) :
    ∃ a : Fin k → ℝ, LinearIndependent ℚ (Fin.cons (1 : ℝ) a) ∧
      ∀ i (m : ℤ), m ≠ 0 → wave m (a i : Fiber) ∉ eigenvalues U := by
  classical
  let B : Set ℝ := ⋃ m : ℤ, ⋃ (_ : m ≠ 0), ⋃ c ∈ eigenvalues U,
    {t : ℝ | wave m (t : Fiber) = c}
  have hB : B.Countable := by
    refine Set.countable_iUnion fun m => Set.countable_iUnion fun hm => ?_
    exact (eigenvalues_countable U).biUnion fun c _ => wave_fiber_countable m hm c
  obtain ⟨a, ha, havoid⟩ := independent_avoiding_countable B hB k
  refine ⟨a, ha, fun i m hm h => havoid i ?_⟩
  exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm,
    Set.mem_iUnion.mpr ⟨wave m (a i : Fiber), Set.mem_iUnion.mpr ⟨h, rfl⟩⟩⟩⟩

end Hilbert

section Pullback

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

private def pull {μ : Measure Y} {ν : Measure Z}
    (T : Z → Y) (hT : MeasurePreserving T ν μ) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 ν :=
  Lp.compMeasurePreservingₗᵢ ℂ T hT

private lemma pull_ae {μ : Measure Y} {ν : Measure Z}
    (T : Z → Y) (hT : MeasurePreserving T ν μ) (f : Lp ℂ 2 μ) :
    ⇑(pull T hT f) =ᵐ[ν] f ∘ T := by
  exact Lp.coeFn_compMeasurePreserving f hT

private lemma pull_eventually {μ : Measure Y} {ν : Measure Z}
    {T : Z → Y} (hT : MeasurePreserving T ν μ)
    {f g : Y → ℂ} (h : f =ᵐ[μ] g) :
    ∀ᵐ z ∂ν, f (T z) = g (T z) := by
  have hh : ∀ᵐ y ∂ν.map T, f y = g y := by
    rw [hT.map_eq]
    exact h
  exact ae_of_ae_map hT.measurable.aemeasurable hh

private lemma pull_intertwines {μ : Measure Y} {ν : Measure Z}
    (S : Y → Y) (R : Z → Z) (P : Z → Y)
    (hS : MeasurePreserving S μ μ) (hR : MeasurePreserving R ν ν)
    (hP : MeasurePreserving P ν μ) (h : ∀ z, P (R z) = S (P z))
    (f : Lp ℂ 2 μ) :
    pull R hR (pull P hP f) = pull P hP (pull S hS f) := by
  apply Lp.ext
  filter_upwards [pull_ae R hR (pull P hP f), pull_ae P hP (pull S hS f),
    pull_eventually hR (pull_ae P hP f), pull_eventually hP (pull_ae S hS f)]
    with z h₁ h₂ h₃ h₄
  change pull R hR (pull P hP f) z = pull P hP (pull S hS f) z
  rw [h₁, h₂]
  change pull P hP f (R z) = pull S hS f (P z)
  rw [h₃, h₄]
  change f (P (R z)) = f (S (P z))
  rw [h]

private lemma pull_eigen {ν : Measure Z}
    (R : Z → Z) (hR : MeasurePreserving R ν ν)
    (w : Lp ℂ 2 ν) (g : Z → ℂ) (hw : ⇑w =ᵐ[ν] g)
    (c : ℂ) (hg : ∀ z, g (R z) = c * g z) :
    pull R hR w = c • w := by
  apply Lp.ext
  filter_upwards [pull_ae R hR w, pull_eventually hR hw, hw, Lp.coeFn_smul c w]
    with z h₁ h₂ h₃ h₄
  rw [h₁, h₄]
  change w (R z) = c * w z
  rw [h₂, h₃, hg]

end Pullback

private lemma continuous_lift {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    {g : Y → ℂ} (hg : Continuous g) :
    ∃ f : Lp ℂ 2 μ, ⇑f =ᵐ[μ] g := by
  have hm : MemLp g 2 μ :=
    hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact ⟨hm.toLp g, hm.coeFn_toLp⟩

private def separating_prefix {X : Type} [TopologicalSpace X]
    (x y : X) (r : ℕ → ℝ) (n : ℕ) (U : ℕ → Set X) : Prop :=
  (∀ i, i < n → IsOpen (U i) ∧ x ∈ U i ∧ y ∉ closure (U i)) ∧
  ∀ i, i < n → ∀ j, j < n → r i < r j → closure (U i) ⊆ U j

private lemma separating_prefix_step {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (x y : X) (h : x ≠ y)
    (r : ℕ → ℝ) (n : ℕ) (U : ℕ → Set X)
    (hU : separating_prefix x y r n U) :
    ∃ V : ℕ → Set X, separating_prefix x y r (n + 1) V ∧
      ∀ i, i < n → V i = U i := by
  classical
  let L := {i : Fin n // r i.val < r n}
  let H := {i : Fin n // r n < r i.val}
  let s : Set X := {x} ∪ ⋃ i : L, closure (U i.val.val)
  let t : Set X := ({y} : Set X)ᶜ ∩ ⋂ i : H, U i.val.val
  have hs : IsClosed s := by
    apply IsClosed.union isClosed_singleton
    exact isClosed_iUnion_of_finite fun _ => isClosed_closure
  have ht : IsOpen t := by
    apply IsOpen.inter (show IsClosed ({y} : Set X) from isClosed_singleton).isOpen_compl
    exact isOpen_iInter_of_finite fun i => (hU.1 i.val.val i.val.isLt).1
  have hst : s ⊆ t := by
    intro z hz
    rcases hz with hz | hz
    · have hzx : z = x := hz
      subst z
      exact ⟨h, Set.mem_iInter.mpr fun i => (hU.1 i.val.val i.val.isLt).2.1⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      constructor
      · intro hzy
        have he : z = y := hzy
        subst z
        exact (hU.1 i.val.val i.val.isLt).2.2 hi
      · apply Set.mem_iInter.mpr
        intro j
        exact hU.2 i.val.val i.val.isLt j.val.val j.val.isLt
          (lt_trans i.property j.property) hi
  obtain ⟨w, hw, hsw, hwt⟩ := normal_exists_closure_subset hs ht hst
  let V : ℕ → Set X := fun i => if i = n then w else U i
  have hlt (i : ℕ) (hi : i < n) : V i = U i := if_neg hi.ne
  have heq : V n = w := if_pos rfl
  refine ⟨V, ⟨?_, ?_⟩, hlt⟩
  · intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | hi'
    · rw [hlt i hi']
      exact hU.1 i hi'
    · subst i
      rw [heq]
      exact ⟨hw, hsw (Or.inl rfl), fun hy => (hwt hy).1 rfl⟩
  · intro i hi j hj hij
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | hi'
    · rw [hlt i hi']
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | hj'
      · rw [hlt j hj']
        exact hU.2 i hi' j hj' hij
      · subst j
        rw [heq]
        intro z hz
        exact hsw (Or.inr (Set.mem_iUnion.mpr
          ⟨(⟨⟨i, hi'⟩, hij⟩ : L), hz⟩))
    · subst i
      rw [heq]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | hj'
      · rw [hlt j hj']
        intro z hz
        exact Set.mem_iInter.mp (hwt hz).2 (⟨⟨j, hj'⟩, hij⟩ : H)
      · subst j
        exact (lt_irrefl _ hij).elim

private lemma separating_opens {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (x y : X) (h : x ≠ y)
    (r : ℕ → ℝ) :
    ∃ U : ℕ → Set X,
      (∀ i, IsOpen (U i) ∧ x ∈ U i ∧ y ∉ closure (U i)) ∧
      ∀ i j, r i < r j → closure (U i) ⊆ U j := by
  classical
  let G := fun n : ℕ => {U : ℕ → Set X // separating_prefix x y r n U}
  have step : ∀ n (u : G n), ∃ v : G (n + 1),
      ∀ i, i < n → v.val i = u.val i := by
    intro n u
    obtain ⟨V, hV, he⟩ := separating_prefix_step x y h r n u.val u.property
    exact ⟨⟨V, hV⟩, he⟩
  choose nextU hnext using step
  let base : G 0 := ⟨fun _ => ∅, by
    constructor
    · intro i hi
      omega
    · intro i hi
      omega⟩
  let u : (n : ℕ) → G n := Nat.rec (motive := G) base nextU
  have stable (i n : ℕ) (hi : i < n) :
      (u n).val i = (u (i + 1)).val i := by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hn | hn
      · exact (hnext n (u n) i hn).trans (ih hn)
      · subst n
        rfl
  let U : ℕ → Set X := fun i => (u (i + 1)).val i
  refine ⟨U, fun i => (u (i + 1)).property.1 i (by omega), ?_⟩
  intro i j hij
  have hi : i < i + j + 1 := by omega
  have hj : j < i + j + 1 := by omega
  have hs := (u (i + j + 1)).property.2 i hi j hj hij
  rw [stable i _ hi, stable j _ hj] at hs
  exact hs

private lemma compact_complex_separates {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (x y : X) (h : x ≠ y) :
    ∃ f : C(X, ℂ), f x ≠ f y := by
  classical
  have hen : ∃ d : ℕ → ℚ, Function.Surjective d := by
    first
    | exact exists_surjective_nat ℚ
    | exact exists_surjective_nat (α := ℚ)
    | obtain ⟨⟨e, he⟩⟩ := (inferInstance : Countable ℚ)
      exact ⟨Function.invFun e, fun q => ⟨e q, Function.leftInverse_invFun he q⟩⟩
  obtain ⟨d, hd⟩ := hen
  let r : ℕ → ℝ := fun i => (d i : ℝ)
  have hr (a b : ℝ) (hab : a < b) : ∃ i, a < r i ∧ r i < b := by
    obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hab
    obtain ⟨i, hi⟩ := hd q
    exact ⟨i, by simpa only [r, hi] using haq, by simpa only [r, hi] using hqb⟩
  obtain ⟨U, ho, hsub⟩ := separating_opens x y h r
  let A : X → Set ℝ := fun p =>
    {t | t = 1 ∨ ∃ i, t = r i ∧ 0 < r i ∧ p ∈ U i}
  let f : X → ℝ := fun p => sInf (A p)
  have hone (p : X) : (1 : ℝ) ∈ A p := Or.inl rfl
  have hne (p : X) : (A p).Nonempty := ⟨1, hone p⟩
  have hlow (p : X) : (0 : ℝ) ∈ lowerBounds (A p) := by
    intro t ht
    rcases ht with he | ⟨i, he, hi, _⟩
    · rw [he]
      exact zero_le_one
    · rw [he]
      exact hi.le
  have hbd (p : X) : BddBelow (A p) := ⟨0, hlow p⟩
  have hf₀ (p : X) : 0 ≤ f p := le_csInf (hne p) (hlow p)
  have hf₁ (p : X) : f p ≤ 1 := csInf_le (hbd p) (hone p)
  have hle (p : X) (i : ℕ) (hi : 0 < r i) (hp : p ∈ U i) :
      f p ≤ r i :=
    csInf_le (hbd p) (show r i ∈ A p from Or.inr ⟨i, rfl, hi, hp⟩)
  have hcut (p : X) (b : ℝ) (hp : f p < b) (hb : b ≤ 1) :
      ∃ i, 0 < r i ∧ r i < b ∧ p ∈ U i := by
    by_contra hn
    apply hp.not_ge
    apply le_csInf (hne p)
    intro t ht
    rcases ht with he | ⟨i, he, hi, hpi⟩
    · rw [he]
      exact hb
    · rw [he]
      exact le_of_not_gt fun hlt => hn ⟨i, hi, hlt, hpi⟩
  have hf : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro p
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      by_cases ha₀ : a < 0
      · exact Filter.Eventually.of_forall fun q => ha₀.trans_le (hf₀ q)
      obtain ⟨i, hai, hip⟩ := hr a (f p) ha
      have hi : 0 < r i := lt_of_le_of_lt (le_of_not_gt ha₀) hai
      have hp : p ∉ closure (U i) := by
        intro hpi
        obtain ⟨j, hij, hjp⟩ := hr (r i) (f p) hip
        exact hjp.not_ge (hle p j (hi.trans hij) (hsub i j hij hpi))
      have hn : (closure (U i))ᶜ ∈ 𝓝 p :=
        isClosed_closure.isOpen_compl.mem_nhds hp
      filter_upwards [hn] with q hq
      apply lt_of_lt_of_le hai
      apply le_of_not_gt
      intro hqi
      obtain ⟨j, _, hji, hqj⟩ := hcut q (r i) hqi (hip.le.trans (hf₁ p))
      exact hq (subset_closure (hsub j i hji (subset_closure hqj)))
    · intro b hb
      by_cases hb₁ : 1 < b
      · exact Filter.Eventually.of_forall fun q => (hf₁ q).trans_lt hb₁
      obtain ⟨i, hi, hib, hpi⟩ := hcut p b hb (le_of_not_gt hb₁)
      filter_upwards [(ho i).1.mem_nhds hpi] with q hq
      exact (hle q i hi hq).trans_lt hib
  let g : C(X, ℂ) := ⟨fun z => (f z : ℂ), Complex.continuous_ofReal.comp hf⟩
  refine ⟨g, ?_⟩
  change (f x : ℂ) ≠ (f y : ℂ)
  intro he
  have he' : f x = f y := Complex.ofReal_injective he
  obtain ⟨i, hi, hi₁⟩ := hr 0 1 zero_lt_one
  have hx : f x < 1 := (hle x i hi (ho i).2.1).trans_lt hi₁
  rw [he'] at hx
  obtain ⟨j, _, _, hy⟩ := hcut y 1 hx le_rfl
  exact (ho j).2.2 (subset_closure hy)

private lemma compact_complex_separable (X : Type) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X] :
    TopologicalSpace.SeparableSpace C(X, ℂ) := by
  classical
  obtain ⟨B, hB, _, hb⟩ := TopologicalSpace.exists_countable_basis X
  obtain ⟨D, hD, _, hd⟩ := TopologicalSpace.exists_countable_basis ℂ
  letI : Countable B := Set.countable_coe_iff.mpr hB
  letI : Countable D := Set.countable_coe_iff.mpr hD
  let fits (t : Finset (B × D)) (f : C(X, ℂ)) : Prop :=
    ∀ p ∈ t, Set.MapsTo f (p.1 : Set X) (p.2 : Set ℂ)
  have hrep : ∀ t : Finset (B × D), ∃ g : C(X, ℂ),
      (∃ f : C(X, ℂ), fits t f) → fits t g := by
    intro t
    by_cases ht : ∃ f : C(X, ℂ), fits t f
    · obtain ⟨f, hf⟩ := ht
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose g hg using hrep
  refine ⟨⟨Set.range g, Set.countable_range g, ?_⟩⟩
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hε₄ : 0 < ε / 4 := by positivity
  have hloc : ∀ x : X, ∃ p : B × D,
      x ∈ (p.1 : Set X) ∧
      Set.MapsTo f (p.1 : Set X) (p.2 : Set ℂ) ∧
      (p.2 : Set ℂ) ⊆ Metric.ball (f x) (ε / 4) := by
    intro x
    obtain ⟨V, hV, hxV, hVsub⟩ :=
      hd.mem_nhds_iff.mp (Metric.ball_mem_nhds (f x) hε₄)
    obtain ⟨U, hU, hxU, hUsub⟩ := hb.mem_nhds_iff.mp
      ((f.continuous.isOpen_preimage V (hd.isOpen hV)).mem_nhds
        (show x ∈ f ⁻¹' V from hxV))
    exact ⟨(⟨U, hU⟩, ⟨V, hV⟩), hxU, fun _ hz => hUsub hz, hVsub⟩
  choose p hp hmap hball using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => ((p x).1 : Set X))
    (fun x => hb.isOpen (p x).1.property)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hp x⟩)
  let t := s.image p
  have ht : fits t f := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact hmap i
  have hgt := hg t ⟨f, ht⟩
  refine ⟨g t, ⟨t, rfl⟩, ?_⟩
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [dist_eq_norm]
  have hpoint (x : X) : ‖(f - g t) x‖ ≤ ε / 2 := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
    obtain ⟨his, hxi⟩ := Set.mem_iUnion.mp hi
    have hpi : p i ∈ t := Finset.mem_image.mpr ⟨i, his, rfl⟩
    have h₁ : dist (f x) (f i) < ε / 4 :=
      Metric.mem_ball.mp (hball i (hmap i hxi))
    have h₂ : dist (g t x) (f i) < ε / 4 :=
      Metric.mem_ball.mp (hball i (hgt (p i) hpi hxi))
    change ‖f x - g t x‖ ≤ ε / 2
    rw [← dist_eq_norm]
    have h₃ := dist_triangle (f x) (f i) (g t x)
    rw [dist_comm (f i) (g t x)] at h₃
    linarith
  first
  | exact (ContinuousMap.norm_le _ (half_pos hε).le).mpr hpoint
  | exact (ContinuousMap.norm_le (half_pos hε).le).mpr hpoint

private lemma compact_base_metrizable (X : Type) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X] :
    TopologicalSpace.MetrizableSpace X := by
  classical
  obtain ⟨⟨s, hs, hsd⟩⟩ := compact_complex_separable X
  letI : Countable s := Set.countable_coe_iff.mpr hs
  let e : X → s → ℂ := fun x f => f.val x
  have he : Continuous e := continuous_pi fun f => f.val.continuous
  have hinj : Function.Injective e := by
    intro x y hxy
    by_contra hne
    obtain ⟨f, hf⟩ := compact_complex_separates x y hne
    have hev (z : X) : Continuous (fun g : C(X, ℂ) => g z) := by
      fun_prop
    have hc : IsClosed {g : C(X, ℂ) | g x = g y} :=
      isClosed_eq (hev x) (hev y)
    have hsub : s ⊆ {g : C(X, ℂ) | g x = g y} := by
      intro g hg
      exact congrFun hxy ⟨g, hg⟩
    exact hf (closure_minimal hsub hc (hsd f))
  first
  | exact (he.isClosedEmbedding hinj).isEmbedding.metrizableSpace
  | exact (he.isEmbedding hinj).metrizableSpace
  | infer_instance

private lemma base_L2_separable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    TopologicalSpace.SeparableSpace (Lp ℂ 2 μ) := by
  letI : TopologicalSpace.MetrizableSpace X := compact_base_metrizable X
  letI := TopologicalSpace.metrizableSpaceMetric X
  let A : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
  have hd : DenseRange A := by
    unfold A
    apply ContinuousMap.toLp_denseRange
    norm_num
  obtain ⟨⟨s, hs, hs'⟩⟩ := compact_complex_separable X
  refine ⟨⟨A '' s, hs.image A, ?_⟩⟩
  intro y
  apply closure_minimal _ isClosed_closure (hd y)
  rintro _ ⟨x, rfl⟩
  exact image_closure_subset_closure_image A.continuous
    (Set.mem_image_of_mem A (hs' x))

section Moments

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

private def mixed (f : C(X, ℂ)) (m : ℤ) : C(X × Fiber, ℂ) :=
  ⟨fun p => f p.1 * wave m p.2,
    (f.continuous.comp continuous_fst).mul ((wave m).continuous.comp continuous_snd)⟩

private lemma mixed_apply (f : C(X, ℂ)) (m : ℤ) (p : X × Fiber) :
    mixed f m p = f p.1 * wave m p.2 := rfl

private lemma mixed_mul (f g : C(X, ℂ)) (m n : ℤ) :
    mixed f m * mixed g n = mixed (f * g) (m + n) := by
  apply ContinuousMap.ext
  intro p
  change (f p.1 * wave m p.2) * (g p.1 * wave n p.2) =
    (f p.1 * g p.1) * wave (m + n) p.2
  rw [wave_add_index]
  ac_rfl

private lemma mixed_star (f : C(X, ℂ)) (m : ℤ) :
    star (mixed f m) = mixed (star f) (-m) := by
  apply ContinuousMap.ext
  intro p
  change star (f p.1 * wave m p.2) = star (f p.1) * wave (-m) p.2
  rw [star_mul, wave_neg, mul_comm]

private lemma mixed_one : mixed (1 : C(X, ℂ)) 0 = 1 := by
  apply ContinuousMap.ext
  intro p
  change (1 : ℂ) * wave 0 p.2 = 1
  rw [wave_zero, one_mul]

private lemma mixed_separates (p q : X × Fiber) (hne : p ≠ q) :
    ∃ f : C(X, ℂ), ∃ m : ℤ, mixed f m p ≠ mixed f m q := by
  by_cases h : p.1 = q.1
  · have h₂ : p.2 ≠ q.2 := fun he => hne (Prod.ext h he)
    refine ⟨1, 1, ?_⟩
    change (1 : ℂ) * wave 1 p.2 ≠ 1 * wave 1 q.2
    rw [one_mul, one_mul]
    exact fun he => h₂ (wave_injective _ _ he)
  · obtain ⟨f, hf⟩ := compact_complex_separates p.1 q.1 h
    refine ⟨f, 0, ?_⟩
    simpa only [mixed_apply, wave_zero, mul_one] using hf

private lemma mixed_moment_nonzero
    (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure (X × Fiber)) [IsProbabilityMeasure ν]
    (S : X → X) (R : X × Fiber → X × Fiber)
    (hS : MeasurePreserving S μ μ) (hR : MeasurePreserving R ν ν)
    (hP : MeasurePreserving Prod.fst ν μ)
    (a : Fiber) (hfst : ∀ p, (R p).1 = S p.1)
    (hsnd : ∀ p, (R p).2 = p.2 + a)
    (f : C(X, ℂ)) (m : ℤ)
    (havoid : wave (-m) a ∉ eigenvalues (pull S hS)) :
    (∫ p, mixed f m p ∂ν) = 0 := by
  let g : X × Fiber → ℂ := fun p => wave (-m) p.2
  have hg : Continuous g := (wave (-m)).continuous.comp continuous_snd
  obtain ⟨w, hw⟩ := continuous_lift ν hg
  obtain ⟨v, hv⟩ := continuous_lift μ f.continuous
  have hgw (p : X × Fiber) : g (R p) = wave (-m) a * g p := by
    change wave (-m) (R p).2 = wave (-m) a * wave (-m) p.2
    rw [hsnd, wave_add, mul_comm]
  have he := pull_eigen R hR w g hw (wave (-m) a) hgw
  have hz := intertwining_orthogonal (pull S hS) (pull R hR) (pull Prod.fst hP)
    (pull_intertwines S R Prod.fst hS hR hP hfst)
    (wave_unit (-m) a) havoid he v
  calc
    (∫ p, mixed f m p ∂ν) = inner ℂ w (pull Prod.fst hP v) := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hw, pull_ae Prod.fst hP v, pull_eventually hP hv] with p h₁ h₂ h₃
      rw [h₁, h₂]
      change f p.1 * wave m p.2 = v p.1 * star (wave (-m) p.2)
      rw [h₃, wave_neg, star_star]
    _ = 0 := hz

private lemma mixed_moment_zero
    (μ : Measure X) (ν : Measure (X × Fiber))
    (hP : MeasurePreserving Prod.fst ν μ) (f : C(X, ℂ)) :
    (∫ p, mixed f 0 p ∂ν) = ∫ x, f x ∂μ := by
  calc
    (∫ p, mixed f 0 p ∂ν) = ∫ p, f p.1 ∂ν := by
      simp only [mixed_apply, wave_zero, mul_one]
    _ = ∫ x, f x ∂ν.map Prod.fst :=
      (integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable).symm
    _ = ∫ x, f x ∂μ := by rw [hP.map_eq]

private lemma mixed_span_mul
    (M : Submodule ℂ C(X × Fiber, ℂ))
    (hM : M = Submodule.span ℂ
      (Set.range fun p : C(X, ℂ) × ℤ => mixed p.1 p.2))
    (f g : C(X × Fiber, ℂ)) (hf : f ∈ M) (hg : g ∈ M) :
    f * g ∈ M := by
  subst M
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨a, m⟩, rfl⟩ := hx
    induction hg using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨b, n⟩, rfl⟩ := hy
      rw [mixed_mul]
      exact Submodule.subset_span ⟨(a * b, m + n), rfl⟩
    | zero =>
      rw [mul_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [mul_add]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hx
  | zero =>
    rw [zero_mul]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [add_mul]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c hx

private lemma mixed_span_star
    (M : Submodule ℂ C(X × Fiber, ℂ))
    (hM : M = Submodule.span ℂ
      (Set.range fun p : C(X, ℂ) × ℤ => mixed p.1 p.2))
    (f : C(X × Fiber, ℂ)) (hf : f ∈ M) :
    star f ∈ M := by
  subst M
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨a, m⟩, rfl⟩ := hx
    rw [mixed_star]
    exact Submodule.subset_span ⟨(star a, -m), rfl⟩
  | zero =>
    rw [star_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [star_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [star_smul]
    exact Submodule.smul_mem _ _ hx

private lemma mixed_span_dense :
    Dense (↑(Submodule.span ℂ
      (Set.range fun p : C(X, ℂ) × ℤ => mixed p.1 p.2)) :
      Set C(X × Fiber, ℂ)) := by
  let M := Submodule.span ℂ
    (Set.range fun p : C(X, ℂ) × ℤ => mixed p.1 p.2)
  have hm (f : C(X, ℂ)) (m : ℤ) : mixed f m ∈ M :=
    Submodule.subset_span ⟨(f, m), rfl⟩
  have hone : (1 : C(X × Fiber, ℂ)) ∈ M := by
    rw [← mixed_one]
    exact hm 1 0
  let A : StarSubalgebra ℂ C(X × Fiber, ℂ) :=
    { carrier := M
      zero_mem' := M.zero_mem
      one_mem' := hone
      add_mem' := fun ha hb => M.add_mem ha hb
      mul_mem' := fun ha hb => mixed_span_mul M rfl _ _ ha hb
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact M.smul_mem c hone
      star_mem' := fun ha => mixed_span_star M rfl _ ha }
  have hsep : A.SeparatesPoints := by
    intro p q hpq
    obtain ⟨f, m, h⟩ := mixed_separates p q hpq
    exact ⟨⇑(mixed f m), ⟨mixed f m, hm f m, rfl⟩, h⟩
  have htop : A.topologicalClosure = ⊤ := by
    apply ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    exact hsep
  intro f
  change f ∈ A.topologicalClosure
  rw [htop]
  trivial

private lemma continuousMap_integrable {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (f : C(Y, ℂ)) :
    Integrable f ν :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma continuous_moment {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    Continuous (fun f : C(Y, ℂ) => ∫ y, f y ∂ν) := by
  have hl : LipschitzWith 1 (fun f : C(Y, ℂ) => ∫ y, f y ∂ν) := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro f g
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      ← integral_sub (continuousMap_integrable ν f) (continuousMap_integrable ν g)]
    calc
      ‖∫ y, f y - g y ∂ν‖ ≤ ∫ _ : Y, ‖f - g‖ ∂ν := by
        apply norm_integral_le_of_norm_le (integrable_const _)
        exact Filter.Eventually.of_forall fun y => (f - g).norm_coe_le_norm y
      _ = ‖f - g‖ := by simp
  exact hl.continuous

open MeasureTheory.Measure in
private lemma measure_ext_complex {Y : Type} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (ν ρ : Measure Y) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (h : ∀ f : C(Y, ℂ), (∫ y, f y ∂ν) = ∫ y, f y ∂ρ) :
    ν = ρ := by
  letI : TopologicalSpace.MetrizableSpace Y := compact_base_metrizable Y
  letI := TopologicalSpace.metrizableSpaceMetric Y
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(Y, ℂ) :=
    ⟨fun y => (f y : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have he := h g
  change (∫ y, (f y : ℂ) ∂ν) = ∫ y, (f y : ℂ) ∂ρ at he
  rw [integral_complex_ofReal, integral_complex_ofReal] at he
  exact Complex.ofReal_injective he

private lemma mixed_moments_determine
    (ν ρ : Measure (X × Fiber)) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (h : ∀ (f : C(X, ℂ)) (m : ℤ),
      (∫ p, mixed f m p ∂ν) = ∫ p, mixed f m p ∂ρ) :
    ν = ρ := by
  let M := Submodule.span ℂ
    (Set.range fun p : C(X, ℂ) × ℤ => mixed p.1 p.2)
  let K : Set C(X × Fiber, ℂ) :=
    {f | (∫ p, f p ∂ν) = ∫ p, f p ∂ρ}
  have hK : IsClosed K := isClosed_eq (continuous_moment ν) (continuous_moment ρ)
  have hsub : (M : Set C(X × Fiber, ℂ)) ⊆ K := by
    intro f hf
    change f ∈ Submodule.span ℂ
      (Set.range fun p : C(X, ℂ) × ℤ => mixed p.1 p.2) at hf
    change (∫ p, f p ∂ν) = ∫ p, f p ∂ρ
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨a, m⟩, rfl⟩ := hx
      exact h a m
    | zero => simp
    | add x y _ _ hx hy =>
      change (∫ p, x p + y p ∂ν) = ∫ p, x p + y p ∂ρ
      rw [integral_add (continuousMap_integrable ν x) (continuousMap_integrable ν y),
        integral_add (continuousMap_integrable ρ x) (continuousMap_integrable ρ y),
        hx, hy]
    | smul c x _ hx =>
      change (∫ p, c * x p ∂ν) = ∫ p, c * x p ∂ρ
      rw [integral_const_mul, integral_const_mul, hx]
  apply measure_ext_complex ν ρ
  intro f
  exact closure_minimal hsub hK (mixed_span_dense f)

end Moments

section Extension

variable {k : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

private def rotated (S : Fin k → X ≃ₜ X) (a : Fin k → ℝ) (j : Fin k) :
    (X × Fiber) ≃ₜ (X × Fiber) :=
  (S j).prodCongr (Homeomorph.addRight (a j : Fiber))

private lemma rotated_apply (S : Fin k → X ≃ₜ X) (a : Fin k → ℝ)
    (j : Fin k) (p : X × Fiber) :
    rotated S a j p = (S j p.1, p.2 + (a j : Fiber)) := rfl

private lemma rotated_commute (S : Fin k → X ≃ₜ X) (a : Fin k → ℝ)
    (hcomm : ∀ i j x, S i (S j x) = S j (S i x))
    (i j : Fin k) (p : X × Fiber) :
    rotated S a i (rotated S a j p) = rotated S a j (rotated S a i p) := by
  apply Prod.ext
  · exact hcomm i j p.1
  · change p.2 + (a j : Fiber) + (a i : Fiber) =
      p.2 + (a i : Fiber) + (a j : Fiber)
    exact add_right_comm _ _ _

private lemma rotated_preserving (S : Fin k → X ≃ₜ X) (a : Fin k → ℝ)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : ∀ j, MeasurePreserving (S j) μ μ) (j : Fin k) :
    MeasurePreserving (rotated S a j)
      (μ.prod (AddCircle.haarAddCircle (T := (1 : ℝ))))
      (μ.prod (AddCircle.haarAddCircle (T := (1 : ℝ)))) := by
  have hrot : MeasurePreserving (fun x : Fiber => x + (a j : Fiber))
      (AddCircle.haarAddCircle (T := (1 : ℝ)))
      (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
    measurePreserving_add_right _ _
  exact (hmp j).prod hrot

private lemma product_full_support
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hsupp : ∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U)
    (U : Set (X × Fiber)) (hU : IsOpen U) (hne : U.Nonempty) :
    0 < (μ.prod (AddCircle.haarAddCircle (T := (1 : ℝ)))) U := by
  obtain ⟨⟨x, y⟩, hxy⟩ := hne
  have hn := hU.mem_nhds hxy
  rw [nhds_prod_eq] at hn
  obtain ⟨V, hV, W, hW, hsub⟩ := mem_prod_iff.mp hn
  obtain ⟨V', hV'V, hoV, hx⟩ := mem_nhds_iff.mp hV
  obtain ⟨W', hW'W, hoW, hy⟩ := mem_nhds_iff.mp hW
  have hsub' : V' ×ˢ W' ⊆ U :=
    fun p hp => hsub ⟨hV'V hp.1, hW'W hp.2⟩
  apply lt_of_lt_of_le _ (measure_mono hsub')
  rw [Measure.prod_prod]
  apply pos_iff_ne_zero.mpr
  exact mul_ne_zero (ne_of_gt (hsupp V' hoV ⟨x, hx⟩))
    (ne_of_gt (hoW.measure_pos _ ⟨y, hy⟩))

private lemma invariant_marginal
    (S : Fin k → X ≃ₜ X) (a : Fin k → ℝ) (μ : Measure X)
    (huniq : ∀ ρ : Measure X, IsProbabilityMeasure ρ →
      (∀ j, MeasurePreserving (S j) ρ ρ) → ρ = μ)
    (ν : Measure (X × Fiber)) [IsProbabilityMeasure ν]
    (hν : ∀ j, MeasurePreserving (rotated S a j) ν ν) :
    MeasurePreserving Prod.fst ν μ := by
  refine ⟨measurable_fst, huniq (ν.map Prod.fst) ?_ ?_⟩
  · constructor
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  · intro j
    refine ⟨(S j).continuous.measurable, ?_⟩
    rw [Measure.map_map (S j).continuous.measurable measurable_fst]
    calc
      ν.map (S j ∘ Prod.fst) = ν.map (Prod.fst ∘ rotated S a j) := rfl
      _ = (ν.map (rotated S a j)).map Prod.fst :=
        (Measure.map_map measurable_fst (hν j).measurable).symm
      _ = ν.map Prod.fst := by rw [(hν j).map_eq]

private lemma invariant_moments
    (S : Fin k → X ≃ₜ X) (a : Fin k → ℝ)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : ∀ j, MeasurePreserving (S j) μ μ)
    (huniq : ∀ ρ : Measure X, IsProbabilityMeasure ρ →
      (∀ j, MeasurePreserving (S j) ρ ρ) → ρ = μ)
    (j : Fin k)
    (havoid : ∀ m : ℤ, m ≠ 0 →
      wave m (a j : Fiber) ∉ eigenvalues (pull (S j) (hmp j)))
    (ν : Measure (X × Fiber)) [IsProbabilityMeasure ν]
    (hν : ∀ i, MeasurePreserving (rotated S a i) ν ν)
    (f : C(X, ℂ)) (m : ℤ) :
    (∫ p, mixed f m p ∂ν) = if m = 0 then (∫ x, f x ∂μ) else 0 := by
  have hP := invariant_marginal S a μ huniq ν hν
  by_cases hm : m = 0
  · subst m
    rw [if_pos rfl]
    exact mixed_moment_zero μ ν hP f
  · rw [if_neg hm]
    exact mixed_moment_nonzero μ ν (S j) (rotated S a j) (hmp j) (hν j)
      hP (a j : Fiber) (fun _ => rfl) (fun _ => rfl) f m
      (havoid (-m) (neg_ne_zero.mpr hm))

private lemma rotated_unique
    (S : Fin k → X ≃ₜ X) (a : Fin k → ℝ)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : ∀ j, MeasurePreserving (S j) μ μ)
    (huniq : ∀ ρ : Measure X, IsProbabilityMeasure ρ →
      (∀ j, MeasurePreserving (S j) ρ ρ) → ρ = μ)
    (j : Fin k)
    (havoid : ∀ m : ℤ, m ≠ 0 →
      wave m (a j : Fiber) ∉ eigenvalues (pull (S j) (hmp j)))
    (ν : Measure (X × Fiber)) (hprob : IsProbabilityMeasure ν)
    (hν : ∀ i, MeasurePreserving (rotated S a i) ν ν) :
    ν = μ.prod (AddCircle.haarAddCircle (T := (1 : ℝ))) := by
  letI : IsProbabilityMeasure ν := hprob
  apply mixed_moments_determine
  intro f m
  exact (invariant_moments S a μ hmp huniq j havoid ν hν f m).trans
    (invariant_moments S a μ hmp huniq j havoid _
      (rotated_preserving S a μ hmp) f m).symm

end Extension

/-- Given a strictly ergodic compact metrizable `ℤ^k`-system `(X, S_X, μ_X)` (`k ≥ 1`),
there exist rotation angles `α : Fin k → ℝ` such that `1, α_0, ..., α_{k-1}` are
`ℚ`-linearly independent and the product system `(X × AddCircle 1, S_X × (+α), μ_X × haar)`
is strictly ergodic (uniquely ergodic with full support) (Section 5, Theorem 5.1). -/
theorem exists_strictly_ergodic_circle_extension {k : ℕ} (hk : 1 ≤ k)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (S_X : Fin k → X ≃ₜ X) (μ_X : Measure X) [IsProbabilityMeasure μ_X]
    (hcomm : ∀ i j x, S_X i (S_X j x) = S_X j (S_X i x))
    (hmp : ∀ j, MeasurePreserving (S_X j) μ_X μ_X)
    (hsupp : ∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ_X U)
    (huniq : ∀ ν : Measure X, IsProbabilityMeasure ν →
      (∀ j, MeasurePreserving (S_X j) ν ν) → ν = μ_X) :
    ∃ α : Fin k → ℝ,
      LinearIndependent ℚ (Fin.cons (1 : ℝ) α) ∧
      let S_rot : Fin k → (X × AddCircle (1 : ℝ)) ≃ₜ (X × AddCircle (1 : ℝ)) :=
        fun j => (S_X j).prodCongr (Homeomorph.addRight (α j : AddCircle (1 : ℝ)))
      let μ_rot : Measure (X × AddCircle (1 : ℝ)) :=
        μ_X.prod (AddCircle.haarAddCircle (T := (1 : ℝ)))
      (∀ i j p, S_rot i (S_rot j p) = S_rot j (S_rot i p)) ∧
      (∀ j, MeasurePreserving (S_rot j) μ_rot μ_rot) ∧
      (∀ U : Set (X × AddCircle (1 : ℝ)), IsOpen U → U.Nonempty → 0 < μ_rot U) ∧
      (∀ ν : Measure (X × AddCircle (1 : ℝ)), IsProbabilityMeasure ν →
        (∀ j, MeasurePreserving (S_rot j) ν ν) → ν = μ_rot) := by
  let j : Fin k := ⟨0, hk⟩
  letI : TopologicalSpace.SeparableSpace (Lp ℂ 2 μ_X) := base_L2_separable μ_X
  obtain ⟨α, hα, havoid⟩ := choose_angles (pull (S_X j) (hmp j)) k
  refine ⟨α, hα, ?_⟩
  exact ⟨rotated_commute S_X α hcomm,
    rotated_preserving S_X α μ_X hmp,
    product_full_support μ_X hsupp,
    rotated_unique S_X α μ_X hmp huniq j (havoid j)⟩

end SimplexParity
end
