-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.EntropyCore
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory Finset BigOperators
namespace SimplexParity

/-- Conditional Shannon entropy `H(Y | m)` of a finite-valued observation `Y : X → α`
given a sub-σ-algebra `m` on `(X, μ)`:
`H(Y | m) = ∑_{a : α} ∫ x, negMulLog (μ[1_{Y = a} | m] x) ∂μ`. -/
def condEntropySubalg {X α : Type*} {m₀ : MeasurableSpace X}
    (μ : Measure X) (m : MeasurableSpace X) (Y : X → α) [Fintype α] : ℝ :=
  ∑ a : α, ∫ x, Real.negMulLog (μ[Set.indicator (Y ⁻¹' {a}) (fun _ => (1 : ℝ)) | m] x) ∂μ

private def eventFun {X : Type*} (A : Set X) : X → ℝ :=
  A.indicator (fun _ => 1)

private abbrev eventProb {X : Type*} {m₀ : MeasurableSpace X}
    (μ : Measure X) (m : MeasurableSpace X) (A : Set X) : X → ℝ :=
  μ[eventFun A | m]

private def eventCost {X : Type*} {m₀ : MeasurableSpace X}
    (μ : Measure X) (m : MeasurableSpace X) (A : Set X) : ℝ :=
  ∫ x, Real.negMulLog (eventProb μ m A x) ∂μ

private lemma eventFun_bounds {X : Type*} (A : Set X) (x : X) :
    eventFun A x ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  by_cases hx : x ∈ A <;> simp [eventFun, hx]

private lemma eventFun_mono {X : Type*} {A B : Set X} (h : A ⊆ B) (x : X) :
    eventFun A x ≤ eventFun B x := by
  classical
  by_cases hx : x ∈ A
  · simp [eventFun, hx, h hx]
  · simpa [eventFun, hx] using (eventFun_bounds B x).1

private lemma eventFun_inter {X : Type*} (A B : Set X) :
    eventFun (A ∩ B) = B.indicator (eventFun A) := by
  classical
  funext x
  by_cases hx : x ∈ B <;> simp [eventFun, Set.indicator, hx]

private lemma eventFun_integrable {X : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A) :
    Integrable (eventFun A) μ :=
  (integrable_const (1 : ℝ)).indicator hA

private lemma eventProb_measurable {X : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) (m : MeasurableSpace X) (A : Set X) :
    Measurable[m] (eventProb μ m A) := by
  unfold eventProb
  exact stronglyMeasurable_condExp.measurable

private lemma eventProb_bounds {X : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    {A : Set X} (hA : MeasurableSet[m₀] A) :
    ∀ᵐ x ∂μ, eventProb μ m A x ∈ Set.Icc (0 : ℝ) 1 := by
  letI : MeasurableSpace X := m₀
  have hlo : (fun _ : X => (0 : ℝ)) ≤ᵐ[μ] eventProb μ m A := by
    apply condExp_nonneg
    exact ae_of_all μ fun x => (eventFun_bounds A x).1
  have hhi : eventProb μ m A ≤ᵐ[μ] μ[fun _ : X => (1 : ℝ) | m] := by
    apply condExp_mono (eventFun_integrable μ hA) (integrable_const (1 : ℝ))
    exact ae_of_all μ fun x => (eventFun_bounds A x).2
  rw [condExp_const hm] at hhi
  filter_upwards [hlo, hhi] with x hx hy
  exact ⟨hx, hy⟩

private lemma eventProb_mono {X : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (m : MeasurableSpace X)
    {A B : Set X} (hA : MeasurableSet[m₀] A) (hB : MeasurableSet[m₀] B)
    (h : A ⊆ B) :
    eventProb μ m A ≤ᵐ[μ] eventProb μ m B := by
  letI : MeasurableSpace X := m₀
  apply condExp_mono (eventFun_integrable μ hA) (eventFun_integrable μ hB)
  exact ae_of_all μ (eventFun_mono h)

private lemma continuous_bound_on_unit {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℝ} (hf : ∀ᵐ x ∂μ, f x ∈ Set.Icc (0 : ℝ) 1)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ C : ℝ, ∀ᵐ x ∂μ, ‖g (f x)‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hg.continuousOn
  exact ⟨C, hf.mono fun x hx => hC (f x) hx⟩

private lemma bounded_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    Integrable f μ := by
  exact (integrable_const C).mono' hf.aestronglyMeasurable hb

private lemma bounded_mul_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {w f : X → ℝ} (hw : Measurable w)
    {C : ℝ} (hb : ∀ᵐ x ∂μ, ‖w x‖ ≤ C) (hf : Integrable f μ) :
    Integrable (w * f) μ := by
  refine (hf.norm.const_mul C).mono'
    (hw.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [hb] with x hx
  change ‖w x * f x‖ ≤ C * ‖f x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private lemma negMulLog_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (hb : ∀ᵐ x ∂μ, f x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x => Real.negMulLog (f x)) μ := by
  obtain ⟨C, hC⟩ := continuous_bound_on_unit μ hb Real.continuous_negMulLog
  exact bounded_integrable μ (Real.continuous_negMulLog.measurable.comp hf) hC

private lemma eventCost_integrable {X : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    {A : Set X} (hA : MeasurableSet[m₀] A) :
    Integrable (fun x => Real.negMulLog (eventProb μ m A x)) μ := by
  letI : MeasurableSpace X := m₀
  exact negMulLog_integrable μ ((eventProb_measurable μ m A).mono hm le_rfl)
    (eventProb_bounds μ hm hA)

private lemma comap_top_le_of_fibers {X α : Type*} {m₀ : MeasurableSpace X}
    [Fintype α] (Y : X → α)
    (hY : ∀ a : α, MeasurableSet[m₀] (Y ⁻¹' {a})) :
    MeasurableSpace.comap Y ⊤ ≤ m₀ := by
  classical
  intro s hs
  obtain ⟨t, _, rfl⟩ := hs
  have he : Y ⁻¹' t = ⋃ a : t, Y ⁻¹' {a.1} := by
    ext x
    simp
  rw [he]
  exact MeasurableSet.iUnion fun a => hY a.1

private lemma pair_fibers_eq {X α β : Type*} (Y : X → α) (Z : X → β)
    (a : α) (b : β) :
    (fun x => (Y x, Z x)) ⁻¹' {(a, b)} = Y ⁻¹' {a} ∩ Z ⁻¹' {b} := by
  ext x
  simp

private lemma pair_fibers_measurable {X α β : Type*} {m₀ : MeasurableSpace X}
    (Y : X → α) (Z : X → β)
    (hY : ∀ a : α, MeasurableSet[m₀] (Y ⁻¹' {a}))
    (hZ : ∀ b : β, MeasurableSet[m₀] (Z ⁻¹' {b})) :
    ∀ c : α × β, MeasurableSet[m₀] ((fun x => (Y x, Z x)) ⁻¹' {c}) := by
  rintro ⟨a, b⟩
  rw [pair_fibers_eq]
  exact (hY a).inter (hZ b)

/-- Nonnegativity of `condEntropySubalg` for a probability measure and `m ≤ m₀`. -/
theorem condEntropySubalg_nonneg {X α : Type*} {m₀ : MeasurableSpace X}
    (μ : Measure X) [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    [Fintype α] (Y : X → α) (hY : ∀ a : α, MeasurableSet[m₀] (Y ⁻¹' {a})) :
    0 ≤ condEntropySubalg μ m Y := by
  letI : MeasurableSpace X := m₀
  unfold condEntropySubalg
  apply Finset.sum_nonneg
  intro a _
  apply integral_nonneg_of_ae
  filter_upwards [eventProb_bounds μ hm (hY a)] with x hx
  exact Real.negMulLog_nonneg hx.1 hx.2

/-- For the trivial σ-algebra `⊥`, `condEntropySubalg μ ⊥ Y = shannonEntropy μ Y`. -/
theorem condEntropySubalg_bot {X α : Type*} {m₀ : MeasurableSpace X}
    (μ : Measure X) [IsProbabilityMeasure μ] [Fintype α]
    (Y : X → α) (hY : ∀ a : α, MeasurableSet[m₀] (Y ⁻¹' {a})) :
    condEntropySubalg μ ⊥ Y = @shannonEntropy X α m₀ _ μ Y := by
  letI : MeasurableSpace X := m₀
  unfold condEntropySubalg shannonEntropy
  apply Finset.sum_congr rfl
  intro a _
  simp [condExp_bot, integral_indicator (hY a), integral_const, measureReal_def]

private lemma finite_weight_setIntegral_condExp {X : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    {f : X → ℝ} (hf : Integrable f μ)
    {s : Set X} (hs : MeasurableSet[m] s)
    (q : X → ℝ) (r : Finset ℝ) (hr : ∀ x, q x ∈ r)
    (hq : ∀ y : ℝ, MeasurableSet[m] (q ⁻¹' {y})) (p : ℝ → ℝ) :
    (∫ x in s, p (q x) * f x ∂μ) =
      ∫ x in s, p (q x) * μ[f | m] x ∂μ := by
  classical
  letI : MeasurableSpace X := m₀
  have hq' : ∀ y : ℝ, MeasurableSet[m₀] (q ⁻¹' {y}) :=
    fun y => hm _ (hq y)
  have split (u : X → ℝ) (hu : Integrable u μ) :
      (∫ x in s, p (q x) * u x ∂μ) =
        ∑ y ∈ r, p y * ∫ x in q ⁻¹' {y} ∩ s, u x ∂μ := by
    calc
      _ = ∫ x in s, ∑ y ∈ r,
          (q ⁻¹' {y}).indicator (fun z => p y * u z) x ∂μ := by
        apply integral_congr_ae
        apply ae_of_all
        intro x
        change p (q x) * u x =
          ∑ y ∈ r, (q ⁻¹' {y}).indicator (fun z => p y * u z) x
        rw [Finset.sum_eq_single_of_mem (q x) (hr x)]
        · simp
        · intro y _ hy
          simp [hy.symm]
      _ = _ := by
        rw [integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro y _
          rw [integral_indicator (hq' y), Measure.restrict_restrict (hq' y),
            integral_const_mul]
        · exact fun y _ => ((hu.const_mul (p y)).indicator (hq' y)).integrableOn
  rw [split f hf, split _ integrable_condExp]
  apply Finset.sum_congr rfl
  intro y _
  rw [setIntegral_condExp hm hf ((hq y).inter hs)]

private lemma uniform_finite_weight {X : Type*} [MeasurableSpace X]
    {w : X → ℝ} (hw : Measurable w) (lo : ℝ) {δ : ℝ} (hd : 0 < δ)
    (n : ℕ) :
    ∃ (q : X → ℝ) (r : Finset ℝ), Measurable q ∧ (∀ x, q x ∈ r) ∧
      ∀ x, lo ≤ w x → w x ≤ lo + (n : ℝ) * δ → ‖w x - q x‖ ≤ δ := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => lo, {lo}, measurable_const, fun _ => by simp, ?_⟩
    intro x hx hy
    simp only [Nat.cast_zero, zero_mul, add_zero] at hy
    rw [le_antisymm hy hx, sub_self, norm_zero]
    exact hd.le
  | succ n ih =>
    obtain ⟨q, r, hq, hr, he⟩ := ih
    let t := lo + (n : ℝ) * δ
    let s := {x | w x ≤ t}
    have hs : MeasurableSet s := measurableSet_le hw measurable_const
    refine ⟨s.piecewise q (fun _ => t), insert t r,
      hq.piecewise hs measurable_const, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ s
      · simp [Set.piecewise, hx, hr x]
      · simp [Set.piecewise, hx]
    · intro x hx hy
      by_cases hsx : x ∈ s
      · simp only [Set.piecewise, if_pos hsx]
        exact he x hx hsx
      · have ht : t < w x := lt_of_not_ge hsx
        simp only [Set.piecewise, if_neg hsx, Real.norm_eq_abs]
        rw [abs_of_pos (sub_pos.mpr ht)]
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc] at hy
        change w x ≤ t + δ at hy
        linarith

private lemma weighted_integral_error {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {w q u : X → ℝ}
    (hw : Measurable w) (hq : Measurable q)
    {C δ : ℝ} (hb : ∀ᵐ x ∂μ, ‖w x‖ ≤ C)
    (he : ∀ᵐ x ∂μ, ‖w x - q x‖ ≤ δ)
    (hu : Integrable u μ) :
    ‖(∫ x, (w * u) x ∂μ) - ∫ x, q x * u x ∂μ‖ ≤
      δ * ∫ x, ‖u x‖ ∂μ := by
  have hqb : ∀ᵐ x ∂μ, ‖q x‖ ≤ C + δ := by
    filter_upwards [hb, he] with x hx hy
    have h := norm_sub_le (w x) (w x - q x)
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add hx hy)
  have hi : Integrable (w * u) μ := bounded_mul_integrable μ hw hb hu
  have hj : Integrable (fun x => q x * u x) μ :=
    bounded_mul_integrable μ hq hqb hu
  rw [← integral_sub hi hj, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_ae (hi.sub hj).norm (hu.norm.const_mul δ)
  filter_upwards [he] with x hx
  change ‖w x * u x - q x * u x‖ ≤ δ * ‖u x‖
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private lemma weighted_setIntegral_condExp {X : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    {f w : X → ℝ} (hf : Integrable f μ) (hw : Measurable[m] w)
    {C : ℝ} (hb : ∀ᵐ x ∂μ, ‖w x‖ ≤ C)
    {s : Set X} (hs : MeasurableSet[m] s) :
    (∫ x in s, (w * f) x ∂μ) = ∫ x in s, (w * μ[f | m]) x ∂μ := by
  letI : MeasurableSpace X := m₀
  let v := μ[f | m]
  have hv : Integrable v μ := integrable_condExp
  let a := ∫ x in s, (w * f) x ∂μ
  let b := ∫ x in s, (w * v) x ∂μ
  let M := (∫ x in s, ‖f x‖ ∂μ) + (∫ x in s, ‖v x‖ ∂μ)
  change a = b
  by_contra hab
  have hp : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hM : 0 < |M| + 1 := by positivity
  let δ := ‖a - b‖ / (|M| + 1)
  have hd : 0 < δ := div_pos hp hM
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + C) / δ)
  have hn' := (div_lt_iff₀ hd).mp hn
  obtain ⟨q, r, hq, hr, he⟩ :=
    @uniform_finite_weight X m w hw (-C) δ hd n
  have he' : ∀ᵐ x ∂μ, ‖w x - q x‖ ≤ δ := by
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs] at hx
    obtain ⟨hlo, hhi⟩ := abs_le.mp hx
    exact he x hlo (by linarith)
  have hqf : ∀ y : ℝ, MeasurableSet[m] (q ⁻¹' {y}) :=
    fun y => hq (measurableSet_singleton y)
  have hqeq : (∫ x in s, q x * f x ∂μ) =
      ∫ x in s, q x * v x ∂μ :=
    finite_weight_setIntegral_condExp μ hm hf hs q r hr hqf id
  have hw₀ : Measurable[m₀] w := hw.mono hm le_rfl
  have hq₀ : Measurable[m₀] q := hq.mono hm le_rfl
  have hfu := weighted_integral_error (μ.restrict s) (u := f) hw₀ hq₀
    (ae_restrict_of_ae hb) (ae_restrict_of_ae he') hf.integrableOn
  have hvu := weighted_integral_error (μ.restrict s) (u := v) hw₀ hq₀
    (ae_restrict_of_ae hb) (ae_restrict_of_ae he') hv.integrableOn
  rw [hqeq] at hfu
  let c := ∫ x in s, q x * v x ∂μ
  have ht := dist_triangle a c b
  rw [dist_comm c b] at ht
  simp only [dist_eq_norm] at ht
  have hbound : ‖a - b‖ ≤ δ * M := by
    unfold M
    rw [mul_add]
    exact ht.trans (add_le_add hfu hvu)
  have hlt : M < |M| + 1 := by linarith [le_abs_self M]
  have hl := mul_lt_mul_of_pos_left hlt hd
  have hcancel : δ * (|M| + 1) = ‖a - b‖ :=
    div_mul_cancel₀ _ hM.ne'
  rw [hcancel] at hl
  exact hbound.not_gt hl

private lemma weighted_integral_condExp {X : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    {f w : X → ℝ} (hf : Integrable f μ) (hw : Measurable[m] w)
    {C : ℝ} (hb : ∀ᵐ x ∂μ, ‖w x‖ ≤ C) :
    (∫ x, (w * f) x ∂μ) = ∫ x, (w * μ[f | m]) x ∂μ := by
  letI : MeasurableSpace X := m₀
  simpa using weighted_setIntegral_condExp μ hm hf hw hb
    (MeasurableSet.univ : MeasurableSet[m] (Set.univ : Set X))

private lemma negMulLog_tangent_eps {x y ε : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 < ε) :
    Real.negMulLog y ≤ Real.negMulLog x + ε +
      ((-Real.log (max ε x) - 1) * y - (-Real.log (max ε x) - 1) * x) := by
  let t := max ε x
  have ht : 0 < t := lt_of_lt_of_le he (le_max_left _ _)
  have hxt : x ≤ t := le_max_right _ _
  have htx : t ≤ x + ε := max_le (by linarith) (by linarith)
  have hxlog : x * Real.log x ≤ x * Real.log t := by
    rcases hx.eq_or_lt with h | h
    · rw [← h]
      simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h hxt) hx
  have hylog : -y * Real.log y ≤ t - y * Real.log t - y := by
    rcases hy.eq_or_lt with h | h
    · rw [← h]
      simpa using ht.le
    · have hlog := Real.log_le_sub_one_of_pos (div_pos ht h)
      rw [Real.log_div ht.ne' h.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_right hlog h.le
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ h.ne', one_mul] at hmul
      linarith
  change Real.negMulLog y ≤ Real.negMulLog x + ε +
    ((-Real.log t - 1) * y - (-Real.log t - 1) * x)
  unfold Real.negMulLog
  linarith

private lemma integral_negMulLog_condExp_le {X : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m₁ m₂ : MeasurableSpace X}
    (h12 : m₁ ≤ m₂) (h2 : m₂ ≤ m₀)
    {A : Set X} (hA : MeasurableSet[m₀] A) :
    eventCost μ m₂ A ≤ eventCost μ m₁ A := by
  letI : MeasurableSpace X := m₀
  let p := eventProb μ m₁ A
  let q := eventProb μ m₂ A
  have h1 := h12.trans h2
  have hp : Measurable[m₁] p := eventProb_measurable μ m₁ A
  have hp0 : Measurable[m₀] p := hp.mono h1 le_rfl
  have hpb : ∀ᵐ x ∂μ, p x ∈ Set.Icc (0 : ℝ) 1 := eventProb_bounds μ h1 hA
  have hqb : ∀ᵐ x ∂μ, q x ∈ Set.Icc (0 : ℝ) 1 := eventProb_bounds μ h2 hA
  have hpi : Integrable p μ := integrable_condExp
  have hqi : Integrable q μ := integrable_condExp
  have hHp : Integrable (fun x => Real.negMulLog (p x)) μ :=
    eventCost_integrable μ h1 hA
  have hHq : Integrable (fun x => Real.negMulLog (q x)) μ :=
    eventCost_integrable μ h2 hA
  have htower : μ[q | m₁] =ᵐ[μ] p := condExp_condExp_of_le h12 h2
  apply le_of_forall_pos_le_add
  intro ε he
  let slope : ℝ → ℝ := fun t => -Real.log (max ε t) - 1
  have hsc : Continuous slope := by
    have hlog : Continuous (fun t : ℝ => Real.log (max ε t)) := by
      exact (continuous_const.max continuous_id).log
        (fun t => (lt_of_lt_of_le he (le_max_left ε t)).ne')
    exact hlog.neg.sub continuous_const
  let w : X → ℝ := fun x => slope (p x)
  have hw : Measurable[m₁] w := hsc.measurable.comp hp
  have hw0 : Measurable[m₀] w := hw.mono h1 le_rfl
  obtain ⟨C, hC⟩ := continuous_bound_on_unit μ hpb hsc
  have hwb : ∀ᵐ x ∂μ, ‖w x‖ ≤ C := hC
  have hwp : Integrable (w * p) μ := bounded_mul_integrable μ hw0 hwb hpi
  have hwq : Integrable (w * q) μ := bounded_mul_integrable μ hw0 hwb hqi
  have hweq : (∫ x, (w * q) x ∂μ) = ∫ x, (w * p) x ∂μ := by
    rw [weighted_integral_condExp μ h1 hqi hw hwb]
    apply integral_congr_ae
    filter_upwards [htower] with x hx
    exact congrArg (w x * ·) hx
  have hbound :
      (∫ x, Real.negMulLog (q x) ∂μ) ≤
        ∫ x, (Real.negMulLog (p x) + ε) + ((w * q) x - (w * p) x) ∂μ := by
    apply integral_mono_ae hHq
      ((hHp.add (integrable_const ε)).add (hwq.sub hwp))
    filter_upwards [hpb, hqb] with x hx hy
    exact negMulLog_tangent_eps hx.1 hy.1 he
  have hsum : Integrable (fun x => Real.negMulLog (p x) + ε) μ :=
    hHp.add (integrable_const ε)
  have hdiff : Integrable (fun x => (w * q) x - (w * p) x) μ :=
    hwq.sub hwp
  rw [integral_add hsum hdiff,
      integral_add hHp (integrable_const ε), integral_sub hwq hwp,
      hweq, sub_self, add_zero] at hbound
  simpa [eventCost, p, q, integral_const, measureReal_def] using hbound

/-- Conditioning reduces entropy: if `m₁ ≤ m₂ ≤ m₀`, then `H(Y | m₂) ≤ H(Y | m₁)`. -/
theorem condEntropySubalg_antitone {X α : Type*} {m₀ : MeasurableSpace X}
    (μ : Measure X) [IsProbabilityMeasure μ] {m₁ m₂ : MeasurableSpace X}
    (h12 : m₁ ≤ m₂) (h2 : m₂ ≤ m₀) [Fintype α]
    (Y : X → α) (hY : ∀ a : α, MeasurableSet[m₀] (Y ⁻¹' {a})) :
    condEntropySubalg μ m₂ Y ≤ condEntropySubalg μ m₁ Y := by
  letI : MeasurableSpace X := m₀
  unfold condEntropySubalg
  apply Finset.sum_le_sum
  intro a _
  exact integral_negMulLog_condExp_le μ h12 h2 (hY a)

/-- In particular, `H(Y | m) ≤ H(Y)`. -/
theorem condEntropySubalg_le_shannonEntropy {X α : Type*} {m₀ : MeasurableSpace X}
    (μ : Measure X) [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    [Fintype α] (Y : X → α) (hY : ∀ a : α, MeasurableSet[m₀] (Y ⁻¹' {a})) :
    condEntropySubalg μ m Y ≤ @shannonEntropy X α m₀ _ μ Y := by
  rw [← condEntropySubalg_bot μ Y hY]
  exact condEntropySubalg_antitone μ bot_le hm Y hY

private lemma integral_over_fibers {X β : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [Fintype β] (Z : X → β)
    (hZ : ∀ b : β, MeasurableSet[m₀] (Z ⁻¹' {b}))
    {f : X → ℝ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∑ b : β, ∫ x in Z ⁻¹' {b}, f x ∂μ := by
  classical
  calc
    (∫ x, f x ∂μ) =
        ∫ x, ∑ b : β, (Z ⁻¹' {b}).indicator f x ∂μ := by
          apply integral_congr_ae
          apply ae_of_all
          intro x
          simp [Set.indicator]
    _ = ∑ b : β, ∫ x, (Z ⁻¹' {b}).indicator f x ∂μ := by
          rw [integral_finsetSum]
          exact fun b _ => hf.indicator (hZ b)
    _ = _ := by
          apply Finset.sum_congr rfl
          intro b _
          exact integral_indicator (hZ b)

private lemma setIntegral_over_fibers {X β : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [Fintype β] (Z : X → β)
    (hZ : ∀ b : β, MeasurableSet[m₀] (Z ⁻¹' {b}))
    {f : X → ℝ} (hf : Integrable f μ) (s : Set X) :
    (∫ x in s, f x ∂μ) = ∑ b : β, ∫ x in Z ⁻¹' {b} ∩ s, f x ∂μ := by
  rw [integral_over_fibers (μ.restrict s) Z hZ hf.integrableOn]
  apply Finset.sum_congr rfl
  intro b _
  rw [Measure.restrict_restrict (hZ b)]

private lemma eventProb_unique {X : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    {A : Set X} (hA : MeasurableSet[m₀] A)
    {g : X → ℝ} (hgm : Measurable[m] g) (hgi : Integrable g μ)
    (he : ∀ s : Set X, MeasurableSet[m] s →
      (∫ x in s, g x ∂μ) = ∫ x in s, eventFun A x ∂μ) :
    g =ᵐ[μ] eventProb μ m A := by
  letI : MeasurableSpace X := m₀
  apply ae_eq_condExp_of_forall_setIntegral_eq hm (eventFun_integrable μ hA)
  · exact fun s _ _ => hgi.integrableOn
  · exact fun s hs _ => he s hs
  · exact hgm.aestronglyMeasurable

private lemma eventProb_sum_inter {X α : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    [Fintype α] (Y : X → α)
    (hY : ∀ a : α, MeasurableSet[m₀] (Y ⁻¹' {a}))
    {B : Set X} (hB : MeasurableSet[m₀] B) :
    (fun x => ∑ a : α, eventProb μ m (Y ⁻¹' {a} ∩ B) x) =ᵐ[μ]
      eventProb μ m B := by
  classical
  letI : MeasurableSpace X := m₀
  have hmeas : ∀ a : α, Measurable[m] (eventProb μ m (Y ⁻¹' {a} ∩ B)) :=
    fun a => eventProb_measurable μ m _
  have hint : ∀ a : α, Integrable (eventProb μ m (Y ⁻¹' {a} ∩ B)) μ :=
    fun _ => integrable_condExp
  apply eventProb_unique μ hm hB
  · fun_prop
  · apply integrable_finsetSum
    exact fun a _ => hint a
  · intro s hs
    rw [integral_finsetSum]
    · rw [setIntegral_over_fibers μ Y hY (eventFun_integrable μ hB) s]
      apply Finset.sum_congr rfl
      intro a _
      rw [eventProb, setIntegral_condExp hm
        (eventFun_integrable μ ((hY a).inter hB)) hs]
      rw [Set.inter_comm (Y ⁻¹' {a}) B, eventFun_inter,
        integral_indicator (hY a), Measure.restrict_restrict (hY a)]
    · exact fun a _ => (hint a).integrableOn

private lemma trace_on_fiber {X β : Type*} (m : MeasurableSpace X)
    (Z : X → β) (b : β) {s : Set X}
    (hs : MeasurableSet[MeasurableSpace.comap Z ⊤ ⊔ m] s) :
    ∃ t : Set X, MeasurableSet[m] t ∧ Z ⁻¹' {b} ∩ s = Z ⁻¹' {b} ∩ t := by
  let n : MeasurableSpace X := {
    MeasurableSet' := fun u => ∃ t : Set X, MeasurableSet[m] t ∧
      ∀ x, Z x = b → (x ∈ u ↔ x ∈ t)
    measurableSet_empty := ⟨∅, MeasurableSet.empty, fun _ _ => Iff.rfl⟩
    measurableSet_compl := by
      intro u hu
      obtain ⟨t, ht, he⟩ := hu
      exact ⟨tᶜ, ht.compl, fun x hx => not_congr (he x hx)⟩
    measurableSet_iUnion := by
      intro u hu
      choose t ht he using hu
      refine ⟨⋃ i, t i, MeasurableSet.iUnion ht, ?_⟩
      intro x hx
      simp only [Set.mem_iUnion]
      exact exists_congr fun i => he i x hx
  }
  letI : MeasurableSpace X := m
  have hn : MeasurableSpace.comap Z ⊤ ⊔ m ≤ n := by
    apply sup_le
    · intro u hu
      obtain ⟨v, _, rfl⟩ := hu
      by_cases hb : b ∈ v
      · refine ⟨Set.univ, MeasurableSet.univ, ?_⟩
        intro x hx
        simp [hx, hb]
      · refine ⟨∅, MeasurableSet.empty, ?_⟩
        intro x hx
        simp [hx, hb]
    · intro u hu
      exact ⟨u, hu, fun _ _ => Iff.rfl⟩
  obtain ⟨t, ht, he⟩ := hn s hs
  refine ⟨t, ht, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  exact and_congr_right fun hx => he x hx

private def eventRatio {X : Type*} {m₀ : MeasurableSpace X}
    (μ : Measure X) (m : MeasurableSpace X) (A B : Set X) (x : X) : ℝ :=
  eventProb μ m (A ∩ B) x / eventProb μ m B x

private lemma eventRatio_measurable {X : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) (m : MeasurableSpace X) (A B : Set X) :
    Measurable[m] (eventRatio μ m A B) := by
  letI : MeasurableSpace X := m₀
  exact (eventProb_measurable μ m (A ∩ B)).div (eventProb_measurable μ m B)

private lemma eventRatio_bounds {X : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    {A B : Set X} (hA : MeasurableSet[m₀] A) (hB : MeasurableSet[m₀] B) :
    ∀ᵐ x ∂μ, eventRatio μ m A B x ∈ Set.Icc (0 : ℝ) 1 := by
  letI : MeasurableSpace X := m₀
  filter_upwards [eventProb_bounds μ hm (hA.inter hB),
    eventProb_bounds μ hm hB,
    eventProb_mono μ m (hA.inter hB) hB Set.inter_subset_right] with x hu hv huv
  unfold eventRatio
  refine ⟨div_nonneg hu.1 hv.1, ?_⟩
  rcases hv.1.eq_or_lt with h | h
  · rw [← h]
    simp
  · exact (div_le_iff₀ h).2 (by simpa using huv)

private lemma eventRatio_mul {X : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    {A B : Set X} (hA : MeasurableSet[m₀] A) (hB : MeasurableSet[m₀] B) :
    eventRatio μ m A B * eventProb μ m B =ᵐ[μ] eventProb μ m (A ∩ B) := by
  letI : MeasurableSpace X := m₀
  filter_upwards [eventProb_bounds μ hm (hA.inter hB),
    eventProb_mono μ m (hA.inter hB) hB Set.inter_subset_right] with x hu huv
  change eventProb μ m (A ∩ B) x / eventProb μ m B x * eventProb μ m B x =
    eventProb μ m (A ∩ B) x
  by_cases hv : eventProb μ m B x = 0
  · have hz : eventProb μ m (A ∩ B) x = 0 :=
      le_antisymm (huv.trans hv.le) hu.1
    simp [hz]
  · exact div_mul_cancel₀ _ hv

private lemma integral_on_event {X : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    {B : Set X} (hB : MeasurableSet[m₀] B)
    {w : X → ℝ} (hw : Measurable[m] w)
    {C : ℝ} (hb : ∀ᵐ x ∂μ, ‖w x‖ ≤ C)
    {s : Set X} (hs : MeasurableSet[m] s) :
    (∫ x in B ∩ s, w x ∂μ) = ∫ x in s, (w * eventProb μ m B) x ∂μ := by
  classical
  letI : MeasurableSpace X := m₀
  have he : w * eventFun B = B.indicator w := by
    funext x
    by_cases hx : x ∈ B <;> simp [eventFun, hx]
  rw [← weighted_setIntegral_condExp μ hm (eventFun_integrable μ hB) hw hb hs,
    he, integral_indicator hB, Measure.restrict_restrict hB]

private lemma integral_eventRatio {X : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    {A B : Set X} (hA : MeasurableSet[m₀] A) (hB : MeasurableSet[m₀] B)
    {s : Set X} (hs : MeasurableSet[m] s) :
    (∫ x in B ∩ s, eventRatio μ m A B x ∂μ) =
      ∫ x in B ∩ s, eventFun A x ∂μ := by
  letI : MeasurableSpace X := m₀
  have hb : ∀ᵐ x ∂μ, ‖eventRatio μ m A B x‖ ≤ 1 := by
    filter_upwards [eventRatio_bounds μ hm hA hB] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  rw [integral_on_event μ hm hB (eventRatio_measurable μ m A B) hb hs]
  calc
    _ = ∫ x in s, eventProb μ m (A ∩ B) x ∂μ :=
      integral_congr_ae (ae_restrict_of_ae (eventRatio_mul μ hm hA hB))
    _ = ∫ x in s, eventFun (A ∩ B) x ∂μ :=
      setIntegral_condExp hm (eventFun_integrable μ (hA.inter hB)) hs
    _ = _ := by
      rw [eventFun_inter, integral_indicator hB, Measure.restrict_restrict hB]

private lemma eventProb_sup_fiber {X β : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    [Fintype β] (Z : X → β)
    (hZ : ∀ b : β, MeasurableSet[m₀] (Z ⁻¹' {b}))
    {A : Set X} (hA : MeasurableSet[m₀] A) :
    (fun x => eventRatio μ m A (Z ⁻¹' {Z x}) x) =ᵐ[μ]
      eventProb μ (MeasurableSpace.comap Z ⊤ ⊔ m) A := by
  classical
  let n := MeasurableSpace.comap Z ⊤ ⊔ m
  letI : MeasurableSpace X := m₀
  let r := fun b : β => eventRatio μ m A (Z ⁻¹' {b})
  let g := fun x => r (Z x) x
  have hn : n ≤ m₀ := sup_le (comap_top_le_of_fibers Z hZ) hm
  have hmn : m ≤ n := le_sup_right
  have hr : ∀ b, Measurable[n] (r b) :=
    fun b => (eventRatio_measurable μ m A _).mono hmn le_rfl
  have hz : ∀ b : β, MeasurableSet[n] (Z ⁻¹' {b}) := by
    intro b
    exact (show MeasurableSpace.comap Z ⊤ ≤ n from le_sup_left) _
      ⟨{b}, trivial, rfl⟩
  have hg : Measurable[n] g := by
    have he : g = fun x => ∑ b : β, (Z ⁻¹' {b}).indicator (r b) x := by
      funext x
      simp [g, Set.indicator]
    rw [he]
    have hterm : ∀ b : β, Measurable[n] ((Z ⁻¹' {b}).indicator (r b)) :=
      fun b => (hr b).indicator (hz b)
    fun_prop
  have hgb : ∀ᵐ x ∂μ, ‖g x‖ ≤ 1 := by
    have hall : ∀ᵐ x ∂μ, ∀ b : β, r b x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ae_all_iff]
      exact fun b => eventRatio_bounds μ hm hA (hZ b)
    filter_upwards [hall] with x hx
    have h := hx (Z x)
    change ‖r (Z x) x‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have hgi : Integrable g μ := bounded_integrable μ (hg.mono hn le_rfl) hgb
  apply eventProb_unique μ hn hA hg hgi
  intro s hs
  rw [setIntegral_over_fibers μ Z hZ hgi s,
    setIntegral_over_fibers μ Z hZ (eventFun_integrable μ hA) s]
  apply Finset.sum_congr rfl
  intro b _
  obtain ⟨t, ht, he⟩ := trace_on_fiber m Z b hs
  rw [he]
  calc
    (∫ x in Z ⁻¹' {b} ∩ t, g x ∂μ) =
        ∫ x in Z ⁻¹' {b} ∩ t, r b x ∂μ := by
          apply setIntegral_congr_fun ((hZ b).inter (hm t ht))
          intro x hx
          have hx' : Z x = b := hx.1
          simp [g, hx']
    _ = _ := integral_eventRatio μ hm hA (hZ b) ht

private def ratioCost {X : Type*} {m₀ : MeasurableSpace X}
    (μ : Measure X) (m : MeasurableSpace X) (A B : Set X) : ℝ :=
  ∫ x, Real.negMulLog (eventRatio μ m A B x) * eventProb μ m B x ∂μ

private lemma ratioCost_integrable {X : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    {A B : Set X} (hA : MeasurableSet[m₀] A) (hB : MeasurableSet[m₀] B) :
    Integrable (fun x =>
      Real.negMulLog (eventRatio μ m A B x) * eventProb μ m B x) μ := by
  letI : MeasurableSpace X := m₀
  have hmeas := (eventRatio_measurable μ m A B).mono hm le_rfl
  obtain ⟨C, hC⟩ := continuous_bound_on_unit μ
    (eventRatio_bounds μ hm hA hB) Real.continuous_negMulLog
  exact bounded_mul_integrable μ
    (Real.continuous_negMulLog.measurable.comp hmeas) hC integrable_condExp

private lemma eventCost_sup_eq {X β : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    [Fintype β] (Z : X → β)
    (hZ : ∀ b : β, MeasurableSet[m₀] (Z ⁻¹' {b}))
    {A : Set X} (hA : MeasurableSet[m₀] A) :
    eventCost μ (MeasurableSpace.comap Z ⊤ ⊔ m) A =
      ∑ b : β, ratioCost μ m A (Z ⁻¹' {b}) := by
  let n := MeasurableSpace.comap Z ⊤ ⊔ m
  letI : MeasurableSpace X := m₀
  have hn : n ≤ m₀ := sup_le (comap_top_le_of_fibers Z hZ) hm
  unfold eventCost
  rw [integral_over_fibers μ Z hZ (eventCost_integrable μ hn hA)]
  apply Finset.sum_congr rfl
  intro b _
  let B := Z ⁻¹' {b}
  let w := fun x => Real.negMulLog (eventRatio μ m A B x)
  have hw : Measurable[m] w :=
    Real.continuous_negMulLog.measurable.comp (eventRatio_measurable μ m A B)
  obtain ⟨C, hC⟩ := continuous_bound_on_unit μ
    (eventRatio_bounds μ hm hA (hZ b)) Real.continuous_negMulLog
  have hb : ∀ᵐ x ∂μ, ‖w x‖ ≤ C := hC
  calc
    _ = ∫ x in B, w x ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (eventProb_sup_fiber μ hm Z hZ hA),
        ae_restrict_mem (hZ b)] with x hx hxb
      have hz : Z x = b := hxb
      change eventRatio μ m A (Z ⁻¹' {Z x}) x = eventProb μ n A x at hx
      rw [hz] at hx
      exact congrArg Real.negMulLog hx.symm
    _ = _ := by
      have he := integral_on_event μ hm (hZ b) hw hb
        (MeasurableSet.univ : MeasurableSet[m] (Set.univ : Set X))
      simpa [ratioCost, w, B] using he

private lemma negMulLog_ratio_identity {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.negMulLog (u / v) * v = Real.negMulLog u + u * Real.log v := by
  rcases hu.eq_or_lt with h | h
  · rw [← h]
    simp [Real.negMulLog]
  · have hv : 0 < v := lt_of_lt_of_le h huv
    unfold Real.negMulLog
    rw [Real.log_div h.ne' hv.ne']
    field_simp
    <;> ring

private lemma negMulLog_ratio_sum {α : Type*} [Fintype α] (u : α → ℝ) (v : ℝ)
    (hu : ∀ a, 0 ≤ u a) (huv : ∀ a, u a ≤ v) (hs : ∑ a, u a = v) :
    (∑ a, Real.negMulLog (u a)) =
      Real.negMulLog v + ∑ a, Real.negMulLog (u a / v) * v := by
  have h : (∑ a, Real.negMulLog (u a / v) * v) =
      ∑ a, (Real.negMulLog (u a) + u a * Real.log v) := by
    apply Finset.sum_congr rfl
    intro a _
    exact negMulLog_ratio_identity (hu a) (huv a)
  rw [h, Finset.sum_add_distrib, ← Finset.sum_mul, hs]
  unfold Real.negMulLog
  ring

private lemma eventCost_chain_column {X α : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    [Fintype α] (Y : X → α)
    (hY : ∀ a : α, MeasurableSet[m₀] (Y ⁻¹' {a}))
    {B : Set X} (hB : MeasurableSet[m₀] B) :
    (∑ a : α, eventCost μ m (Y ⁻¹' {a} ∩ B)) =
      eventCost μ m B + ∑ a : α, ratioCost μ m (Y ⁻¹' {a}) B := by
  classical
  letI : MeasurableSpace X := m₀
  let u := fun a : α => eventProb μ m (Y ⁻¹' {a} ∩ B)
  let v := eventProb μ m B
  have hu : ∀ᵐ x ∂μ, ∀ a : α, 0 ≤ u a x := by
    rw [ae_all_iff]
    intro a
    exact (eventProb_bounds μ hm ((hY a).inter hB)).mono fun _ hx => hx.1
  have huv : ∀ᵐ x ∂μ, ∀ a : α, u a x ≤ v x := by
    rw [ae_all_iff]
    intro a
    exact eventProb_mono μ m ((hY a).inter hB) hB Set.inter_subset_right
  have hs : ∀ᵐ x ∂μ, ∑ a : α, u a x = v x :=
    eventProb_sum_inter μ hm Y hY hB
  have hi : ∀ a : α, Integrable (fun x => Real.negMulLog (u a x)) μ :=
    fun a => eventCost_integrable μ hm ((hY a).inter hB)
  have hj : ∀ a : α, Integrable (fun x =>
      Real.negMulLog (eventRatio μ m (Y ⁻¹' {a}) B x) * v x) μ :=
    fun a => ratioCost_integrable μ hm (hY a) hB
  have hj' : Integrable (fun x => ∑ a : α,
      Real.negMulLog (eventRatio μ m (Y ⁻¹' {a}) B x) * v x) μ := by
    apply integrable_finsetSum
    exact fun a _ => hj a
  unfold eventCost ratioCost
  rw [← integral_finsetSum (Finset.univ : Finset α)
        (f := fun a x => Real.negMulLog (u a x)) (fun a _ => hi a),
      ← integral_finsetSum (Finset.univ : Finset α)
        (f := fun a x => Real.negMulLog (eventRatio μ m (Y ⁻¹' {a}) B x) * v x)
        (fun a _ => hj a),
      ← integral_add (eventCost_integrable μ hm hB) hj']
  apply integral_congr_ae
  filter_upwards [hu, huv, hs] with x hx hy hz
  exact negMulLog_ratio_sum (fun a => u a x) (v x) hx hy hz

/-- Chain rule for conditional entropy given `m`:
`H(Y, Z | m) = H(Z | m) + H(Y | MeasurableSpace.comap Z ⊤ ⊔ m)`. -/
theorem condEntropySubalg_pair_eq {X α β : Type*} {m₀ : MeasurableSpace X}
    (μ : Measure X) [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    [Fintype α] [Fintype β]
    (Y : X → α) (Z : X → β)
    (hY : ∀ a : α, MeasurableSet[m₀] (Y ⁻¹' {a}))
    (hZ : ∀ b : β, MeasurableSet[m₀] (Z ⁻¹' {b})) :
    condEntropySubalg μ m (fun x => (Y x, Z x)) =
      condEntropySubalg μ m Z +
        condEntropySubalg μ (MeasurableSpace.comap Z ⊤ ⊔ m) Y := by
  letI : MeasurableSpace X := m₀
  change (∑ c : α × β, eventCost μ m ((fun x => (Y x, Z x)) ⁻¹' {c})) =
    (∑ b : β, eventCost μ m (Z ⁻¹' {b})) +
    ∑ a : α, eventCost μ (MeasurableSpace.comap Z ⊤ ⊔ m) (Y ⁻¹' {a})
  rw [Fintype.sum_prod_type]
  simp_rw [pair_fibers_eq]
  rw [Finset.sum_comm]
  calc
    _ = ∑ b : β, (eventCost μ m (Z ⁻¹' {b}) +
          ∑ a : α, ratioCost μ m (Y ⁻¹' {a}) (Z ⁻¹' {b})) := by
      apply Finset.sum_congr rfl
      intro b _
      exact eventCost_chain_column μ hm Y hY (hZ b)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ)
        (t := Finset.univ) (f := fun b a =>
          ratioCost μ m (Y ⁻¹' {a}) (Z ⁻¹' {b}))]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      exact (eventCost_sup_eq μ hm Z hZ (hY a)).symm

/-- Conditional subadditivity given `m`: `H(Y, Z | m) ≤ H(Y | m) + H(Z | m)`. -/
theorem condEntropySubalg_pair_le_add {X α β : Type*} {m₀ : MeasurableSpace X}
    (μ : Measure X) [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    [Fintype α] [Fintype β]
    (Y : X → α) (Z : X → β)
    (hY : ∀ a : α, MeasurableSet[m₀] (Y ⁻¹' {a}))
    (hZ : ∀ b : β, MeasurableSet[m₀] (Z ⁻¹' {b})) :
    condEntropySubalg μ m (fun x => (Y x, Z x)) ≤
      condEntropySubalg μ m Y + condEntropySubalg μ m Z := by
  have hn := sup_le (comap_top_le_of_fibers Z hZ) hm
  rw [condEntropySubalg_pair_eq μ hm Y Z hY hZ, add_comm]
  exact add_le_add_left (condEntropySubalg_antitone μ le_sup_right hn Y hY) _

private lemma eventCost_empty {X : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) (m : MeasurableSpace X) :
    eventCost μ m ∅ = 0 := by
  simp [eventCost, eventProb, eventFun, Real.negMulLog]

private lemma condEntropySubalg_graph {X α β : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) (m : MeasurableSpace X) [Fintype α] [Fintype β]
    (Y : X → α) (g : α → β) :
    condEntropySubalg μ m (fun x => (Y x, g (Y x))) = condEntropySubalg μ m Y := by
  classical
  letI : MeasurableSpace X := m₀
  change (∑ c : α × β, eventCost μ m ((fun x => (Y x, g (Y x))) ⁻¹' {c})) =
    ∑ a : α, eventCost μ m (Y ⁻¹' {a})
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (g a)]
  · have he : (fun x => (Y x, g (Y x))) ⁻¹' {(a, g a)} = Y ⁻¹' {a} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
      exact ⟨fun h => h.1, fun h => ⟨h, congrArg g h⟩⟩
    rw [he]
  · intro b _ hb
    have he : (fun x => (Y x, g (Y x))) ⁻¹' {(a, b)} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
        Set.notMem_empty, iff_false]
      rintro ⟨hx, hy⟩
      exact hb (hy.symm.trans (congrArg g hx))
    rw [he, eventCost_empty]
  · simp

/-- Data-processing / function bound: `H(g ∘ Y | m) ≤ H(Y | m)`. -/
theorem condEntropySubalg_comp_le {X α β : Type*} {m₀ : MeasurableSpace X}
    (μ : Measure X) [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    [Fintype α] [Fintype β] (Y : X → α)
    (hY : ∀ a : α, MeasurableSet[m₀] (Y ⁻¹' {a})) (g : α → β) :
    condEntropySubalg μ m (g ∘ Y) ≤ condEntropySubalg μ m Y := by
  letI : MeasurableSpace X := m₀
  have hg : ∀ b : β, MeasurableSet[m₀] ((g ∘ Y) ⁻¹' {b}) := by
    intro b
    exact comap_top_le_of_fibers Y hY _ ⟨g ⁻¹' {b}, trivial, rfl⟩
  have hn := sup_le (comap_top_le_of_fibers (g ∘ Y) hg) hm
  have h := condEntropySubalg_pair_eq μ hm Y (g ∘ Y) hY hg
  change condEntropySubalg μ m (fun x => (Y x, g (Y x))) = _ at h
  rw [condEntropySubalg_graph] at h
  have hp := condEntropySubalg_nonneg μ hn Y hY
  linarith

private lemma eventProb_comp_equiv {X : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    (T : @MeasurableEquiv X X m₀ m₀) (hT : @MeasurePreserving X X m₀ m₀ T μ μ)
    (hmT : MeasurableSpace.comap T m = m)
    {A : Set X} (hA : MeasurableSet[m₀] A) :
    eventProb μ m A ∘ T =ᵐ[μ] eventProb μ m (T ⁻¹' A) := by
  letI : MeasurableSpace X := m₀
  have ht : @Measurable X X m m T := by
    intro s hs
    show MeasurableSet[m] (T ⁻¹' s)
    rw [← hmT]
    exact ⟨s, hs, rfl⟩
  have hg : Measurable[m] (eventProb μ m A ∘ T) :=
    (eventProb_measurable μ m A).comp ht
  have hi : Integrable (eventProb μ m A ∘ T) μ := by
    apply bounded_integrable μ (hg.mono hm le_rfl) (C := 1)
    filter_upwards [hT.quasiMeasurePreserving.ae (eventProb_bounds μ hm hA)] with x hx
    change ‖eventProb μ m A (T x)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  apply eventProb_unique μ hm (T.measurable hA) hg hi
  intro s hs
  have hs' : MeasurableSet[MeasurableSpace.comap T m] s := by
    rw [hmT]
    exact hs
  obtain ⟨t, htm, rfl⟩ := hs'
  have he : eventFun (T ⁻¹' A) = eventFun A ∘ T := by
    classical
    funext x
    by_cases hx : T x ∈ A <;> simp [eventFun, hx]
  rw [he]
  calc
    (∫ x in T ⁻¹' t, (eventProb μ m A ∘ T) x ∂μ) =
        ∫ x in t, eventProb μ m A x ∂μ :=
      hT.setIntegral_preimage_emb T.measurableEmbedding _ _
    _ = ∫ x in t, eventFun A x ∂μ :=
      setIntegral_condExp hm (eventFun_integrable μ hA) htm
    _ = _ := (hT.setIntegral_preimage_emb T.measurableEmbedding _ _).symm

/-- Invariance of `condEntropySubalg` under an automorphism preserving `μ` and `m`. -/
theorem condEntropySubalg_comp_equiv {X α : Type*} {m₀ : MeasurableSpace X}
    (μ : Measure X) [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    (T : @MeasurableEquiv X X m₀ m₀) (hT : @MeasurePreserving X X m₀ m₀ T μ μ)
    (hmT : MeasurableSpace.comap T m = m)
    [Fintype α] (Y : X → α) (hY : ∀ a : α, MeasurableSet[m₀] (Y ⁻¹' {a})) :
    condEntropySubalg μ m (Y ∘ T) = condEntropySubalg μ m Y := by
  letI : MeasurableSpace X := m₀
  unfold condEntropySubalg
  apply Finset.sum_congr rfl
  intro a _
  let f := fun x => Real.negMulLog (eventProb μ m (Y ⁻¹' {a}) x)
  calc
    _ = ∫ x, f (T x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [eventProb_comp_equiv μ hm T hT hmT (hY a)] with x hx
      exact congrArg Real.negMulLog hx.symm
    _ = _ := hT.integral_comp T.measurableEmbedding f

/-- Join of translates `x ↦ (v : E) ↦ α (actZ T v.1 x)` over a finite lattice set `E ⊆ ℤ^d`. -/
def joinObs {X α : Type*} [MeasurableSpace X] {d : ℕ}
    (T : Fin d → X ≃ᵐ X) (E : Finset (Lat d)) (α_obs : X → α) (x : X) : E → α :=
  fun v => α_obs (actZ T v.1 x)

private lemma condEntropySubalg_factor {X α β : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    [Fintype α] [Fintype β] [Nonempty β]
    (Y : X → α) (Z : X → β)
    (hY : ∀ a : α, MeasurableSet[m₀] (Y ⁻¹' {a}))
    (h : ∀ x y, Y x = Y y → Z x = Z y) :
    condEntropySubalg μ m Z ≤ condEntropySubalg μ m Y := by
  classical
  letI : MeasurableSpace X := m₀
  let g : α → β := fun a =>
    if ha : ∃ x, Y x = a then Z (Classical.choose ha) else Classical.arbitrary β
  have he : g ∘ Y = Z := by
    funext x
    have ha : ∃ y, Y y = Y x := ⟨x, rfl⟩
    change g (Y x) = Z x
    simp only [g, dif_pos ha]
    exact h _ _ (Classical.choose_spec ha)
  rw [← he]
  exact condEntropySubalg_comp_le μ hm Y hY g

private lemma condEntropySubalg_same_fibers {X α β : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (Y : X → α) (Z : X → β)
    (hY : ∀ a : α, MeasurableSet[m₀] (Y ⁻¹' {a}))
    (hZ : ∀ b : β, MeasurableSet[m₀] (Z ⁻¹' {b}))
    (h : ∀ x y, Y x = Y y ↔ Z x = Z y) :
    condEntropySubalg μ m Y = condEntropySubalg μ m Z := by
  letI : MeasurableSpace X := m₀
  apply le_antisymm
  · exact condEntropySubalg_factor μ hm Z Y hZ fun x y => (h x y).2
  · exact condEntropySubalg_factor μ hm Y Z hY fun x y => (h x y).1

private lemma comap_top_le_of_factor {X α β : Type*}
    (Y : X → α) (Z : X → β)
    (h : ∀ x y, Z x = Z y → Y x = Y y) :
    MeasurableSpace.comap Y ⊤ ≤ MeasurableSpace.comap Z ⊤ := by
  intro s hs
  obtain ⟨t, _, rfl⟩ := hs
  refine ⟨Z '' (Y ⁻¹' t), trivial, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    change Y x ∈ t
    rw [← h y x he]
    exact hy
  · intro hx
    exact ⟨x, hx, rfl⟩

private lemma comap_comp_aux {X : Type*} (f g : X → X) (m : MeasurableSpace X) :
    MeasurableSpace.comap (g ∘ f) m =
      MeasurableSpace.comap f (MeasurableSpace.comap g m) := by
  apply le_antisymm
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact ⟨g ⁻¹' t, ⟨t, ht, rfl⟩, rfl⟩
  · intro s hs
    obtain ⟨t, ⟨u, hu, rfl⟩, rfl⟩ := hs
    exact ⟨u, hu, rfl⟩

private def preservingPerms {X : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) (m : MeasurableSpace X) : Subgroup (Equiv.Perm X) where
  carrier := by
    letI : MeasurableSpace X := m₀
    exact {p | ∃ T : @MeasurableEquiv X X m₀ m₀,
      T.toEquiv = p ∧ @MeasurePreserving X X m₀ m₀ T μ μ ∧
      MeasurableSpace.comap T m = m}
  one_mem' := by
    letI : MeasurableSpace X := m₀
    refine ⟨MeasurableEquiv.refl X, rfl, MeasurePreserving.id μ, ?_⟩
    change MeasurableSpace.comap (id : X → X) m = m
    simp
  mul_mem' := by
    letI : MeasurableSpace X := m₀
    rintro p q ⟨T, rfl, hT, hmT⟩ ⟨U, rfl, hU, hmU⟩
    refine ⟨U.trans T, rfl, hT.comp hU, ?_⟩
    change MeasurableSpace.comap (T ∘ U) m = m
    rw [comap_comp_aux, hmT, hmU]
  inv_mem' := by
    letI : MeasurableSpace X := m₀
    rintro p ⟨T, rfl, hT, hmT⟩
    refine ⟨T.symm, rfl, ?_, ?_⟩
    · refine ⟨T.symm.measurable, ?_⟩
      calc
        Measure.map T.symm μ = Measure.map T.symm (Measure.map T μ) := by
          rw [hT.map_eq]
        _ = μ := by
          rw [Measure.map_map T.symm.measurable T.measurable]
          have he : (T.symm ∘ T) = (id : X → X) := by
            funext x
            exact T.symm_apply_apply x
          rw [he, Measure.map_id]
    · have he : (T ∘ T.symm) = (id : X → X) := by
        funext x
        exact T.apply_symm_apply x
      calc
        MeasurableSpace.comap T.symm m =
            MeasurableSpace.comap T.symm (MeasurableSpace.comap T m) := by
              rw [hmT]
        _ = MeasurableSpace.comap (T ∘ T.symm) m :=
          (comap_comp_aux T.symm T m).symm
        _ = m := by simp [he]

private def actionPerm {d : ℕ} (sys : CommSystem d) (v : Lat d) :
    List (Fin d) → Equiv.Perm sys.X
  | [] => 1
  | j :: l => actionPerm sys v l * (sys.S j : Equiv.Perm sys.X) ^ (v j)

private lemma actionPerm_apply {d : ℕ} (sys : CommSystem d) (v : Lat d)
    (l : List (Fin d)) (x : sys.X) :
    actionPerm sys v l x =
      l.foldl (fun y j => (sys.S j : Equiv.Perm sys.X) ^ (v j) <| y) x := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    rw [actionPerm, List.foldl_cons]
    exact ih _

private lemma actionPerm_commute {d : ℕ} (sys : CommSystem d)
    (u v : Lat d) (i : Fin d) (l : List (Fin d)) :
    Commute ((sys.S i : Equiv.Perm sys.X) ^ (u i)) (actionPerm sys v l) := by
  induction l with
  | nil =>
    rw [actionPerm]
    exact Commute.one_right _
  | cons j l ih =>
    rw [actionPerm]
    have hc : Commute (sys.S i : Equiv.Perm sys.X) (sys.S j : Equiv.Perm sys.X) := by
      show (sys.S i : Equiv.Perm sys.X) * (sys.S j : Equiv.Perm sys.X) =
        (sys.S j : Equiv.Perm sys.X) * (sys.S i : Equiv.Perm sys.X)
      exact Equiv.ext (sys.hcomm i j)
    exact ih.mul_right ((hc.zpow_left (u i)).zpow_right (v j))

private lemma actionPerm_add {d : ℕ} (sys : CommSystem d)
    (u v : Lat d) (l : List (Fin d)) :
    actionPerm sys (u + v) l = actionPerm sys u l * actionPerm sys v l := by
  induction l with
  | nil => simp [actionPerm]
  | cons j l ih =>
    rw [actionPerm, actionPerm, actionPerm, Pi.add_apply, zpow_add, ih]
    have hc := actionPerm_commute sys u v j l
    calc
      _ = actionPerm sys u l *
          ((actionPerm sys v l * (sys.S j : Equiv.Perm sys.X) ^ (u j)) *
            (sys.S j : Equiv.Perm sys.X) ^ (v j)) := by
              simp only [mul_assoc]
      _ = _ := by
        rw [← hc.eq]
        simp only [mul_assoc]

private lemma actZ_add_sys {d : ℕ} (sys : CommSystem d)
    (u v : Lat d) (x : sys.X) :
    actZ sys.S (u + v) x = actZ sys.S u (actZ sys.S v x) := by
  change (List.finRange d).foldl
      (fun y j => (sys.S j : Equiv.Perm sys.X) ^ ((u + v) j) <| y) x =
    (List.finRange d).foldl
      (fun y j => (sys.S j : Equiv.Perm sys.X) ^ (u j) <| y)
      (actZ sys.S v x)
  rw [← actionPerm_apply sys (u + v), ← actionPerm_apply sys u, actionPerm_add]
  exact congrArg (actionPerm sys u (List.finRange d))
    (actionPerm_apply sys v (List.finRange d) x)

private lemma actZ_preserving {d : ℕ} (sys : CommSystem d)
    {m : MeasurableSpace sys.X}
    (hmT : ∀ j : Fin d, MeasurableSpace.comap (sys.S j) m = m)
    (v : Lat d) :
    ∃ T : @MeasurableEquiv sys.X sys.X sys.instMeas sys.instMeas,
      (∀ x, T x = @actZ sys.X sys.instMeas d sys.S v x) ∧
      @MeasurePreserving sys.X sys.X sys.instMeas sys.instMeas T sys.μ sys.μ ∧
      MeasurableSpace.comap T m = m := by
  letI : MeasurableSpace sys.X := sys.instMeas
  let G := preservingPerms sys.μ m
  have hgen : ∀ j : Fin d, (sys.S j : Equiv.Perm sys.X) ∈ G :=
    fun j => ⟨sys.S j, rfl, sys.hmp j, hmT j⟩
  have hp : ∀ l : List (Fin d), actionPerm sys v l ∈ G := by
    intro l
    induction l with
    | nil => exact G.one_mem
    | cons j l ih =>
      rw [actionPerm]
      exact G.mul_mem ih (G.zpow_mem (hgen j) (v j))
  obtain ⟨T, hT, hmp, hcom⟩ := hp (List.finRange d)
  refine ⟨T, ?_, hmp, hcom⟩
  intro x
  change T.toEquiv x = _
  rw [hT]
  exact actionPerm_apply sys v (List.finRange d) x

private lemma site_fibers {d : ℕ} (sys : CommSystem d)
    {m : MeasurableSpace sys.X}
    (hmT : ∀ j : Fin d, MeasurableSpace.comap (sys.S j) m = m)
    {α : Type*} (obs : sys.X → α)
    (hobs : ∀ a : α, MeasurableSet[sys.instMeas] (obs ⁻¹' {a}))
    (v : Lat d) (a : α) :
    MeasurableSet[sys.instMeas]
      ((fun x => obs (@actZ sys.X sys.instMeas d sys.S v x)) ⁻¹' {a}) := by
  letI : MeasurableSpace sys.X := sys.instMeas
  obtain ⟨T, he, _, _⟩ := actZ_preserving sys hmT v
  have h : (fun x => obs (actZ sys.S v x)) = obs ∘ T := by
    funext x
    simp [he]
  rw [h]
  exact T.measurable (hobs a)

private lemma joinObs_fibers {d : ℕ} (sys : CommSystem d)
    {m : MeasurableSpace sys.X}
    (hmT : ∀ j : Fin d, MeasurableSpace.comap (sys.S j) m = m)
    {α : Type*} (obs : sys.X → α)
    (hobs : ∀ a : α, MeasurableSet[sys.instMeas] (obs ⁻¹' {a}))
    (F : Finset (Lat d)) (a : F → α) :
    MeasurableSet[sys.instMeas]
      (@joinObs sys.X α sys.instMeas d sys.S F obs ⁻¹' {a}) := by
  letI : MeasurableSpace sys.X := sys.instMeas
  have he : joinObs sys.S F obs ⁻¹' {a} =
      ⋂ v : F, (fun x => obs (actZ sys.S v.1 x)) ⁻¹' {a v} := by
    ext x
    simp [joinObs, funext_iff]
  rw [he]
  exact MeasurableSet.iInter fun v => site_fibers sys hmT obs hobs v.1 (a v)

private abbrev blockEntropy {d : ℕ} (sys : CommSystem d)
    (m : MeasurableSpace sys.X) {α : Type*} [Fintype α]
    (obs : sys.X → α) (F : Finset (Lat d)) : ℝ :=
  condEntropySubalg sys.μ m (@joinObs sys.X α sys.instMeas d sys.S F obs)

private lemma joinObs_eq_of_subset {d : ℕ} (sys : CommSystem d)
    {α : Type*} (obs : sys.X → α) {F G : Finset (Lat d)} (h : F ⊆ G)
    (x y : sys.X) (he : joinObs sys.S G obs x = joinObs sys.S G obs y) :
    joinObs sys.S F obs x = joinObs sys.S F obs y := by
  funext v
  exact congrFun he ⟨v.1, h v.2⟩

private lemma blockEntropy_mono {d : ℕ} (sys : CommSystem d)
    {m : MeasurableSpace sys.X} (hm : m ≤ sys.instMeas)
    (hmT : ∀ j : Fin d, MeasurableSpace.comap (sys.S j) m = m)
    {α : Type*} [Fintype α] [Nonempty α] (obs : sys.X → α)
    (hobs : ∀ a : α, MeasurableSet[sys.instMeas] (obs ⁻¹' {a}))
    {F G : Finset (Lat d)} (h : F ⊆ G) :
    blockEntropy sys m obs F ≤ blockEntropy sys m obs G := by
  letI : MeasurableSpace sys.X := sys.instMeas
  exact condEntropySubalg_factor sys.μ hm (joinObs sys.S G obs) (joinObs sys.S F obs)
    (joinObs_fibers sys hmT obs hobs G) (joinObs_eq_of_subset sys obs h)

private lemma blockEntropy_increment {d : ℕ} (sys : CommSystem d)
    {m : MeasurableSpace sys.X} (hm : m ≤ sys.instMeas)
    (hmT : ∀ j : Fin d, MeasurableSpace.comap (sys.S j) m = m)
    {α : Type*} [Fintype α] [Nonempty α] (obs : sys.X → α)
    (hobs : ∀ a : α, MeasurableSet[sys.instMeas] (obs ⁻¹' {a}))
    (v : Lat d) (F : Finset (Lat d)) :
    blockEntropy sys m obs (insert v F) - blockEntropy sys m obs F =
      condEntropySubalg sys.μ
        (MeasurableSpace.comap (@joinObs sys.X α sys.instMeas d sys.S F obs) ⊤ ⊔ m)
        (fun x => obs (@actZ sys.X sys.instMeas d sys.S v x)) := by
  letI : MeasurableSpace sys.X := sys.instMeas
  let Y := fun x => obs (actZ sys.S v x)
  let Z := joinObs sys.S F obs
  let U := joinObs sys.S (insert v F) obs
  have hY : ∀ a, MeasurableSet (Y ⁻¹' {a}) := site_fibers sys hmT obs hobs v
  have hZ : ∀ a, MeasurableSet (Z ⁻¹' {a}) := joinObs_fibers sys hmT obs hobs F
  have hU : ∀ a, MeasurableSet (U ⁻¹' {a}) :=
    joinObs_fibers sys hmT obs hobs (insert v F)
  have he : ∀ x y, U x = U y ↔ (Y x, Z x) = (Y y, Z y) := by
    intro x y
    constructor
    · intro h
      apply Prod.ext
      · exact congrFun h ⟨v, Finset.mem_insert_self _ _⟩
      · exact joinObs_eq_of_subset sys obs (Finset.subset_insert _ _) x y h
    · intro h
      have hy : Y x = Y y := congrArg Prod.fst h
      have hz : Z x = Z y := congrArg Prod.snd h
      funext w
      obtain ⟨w, hw⟩ := w
      rcases Finset.mem_insert.mp hw with hw | hw
      · subst w
        exact hy
      · exact congrFun hz ⟨w, hw⟩
  have hc := condEntropySubalg_same_fibers sys.μ hm U (fun x => (Y x, Z x))
    hU (pair_fibers_measurable Y Z hY hZ) he
  rw [condEntropySubalg_pair_eq sys.μ hm Y Z hY hZ] at hc
  change condEntropySubalg sys.μ m U - condEntropySubalg sys.μ m Z = _
  rw [hc, add_sub_cancel_left]

private lemma blockEntropy_diminishing {d : ℕ} (sys : CommSystem d)
    {m : MeasurableSpace sys.X} (hm : m ≤ sys.instMeas)
    (hmT : ∀ j : Fin d, MeasurableSpace.comap (sys.S j) m = m)
    {α : Type*} [Fintype α] [Nonempty α] (obs : sys.X → α)
    (hobs : ∀ a : α, MeasurableSet[sys.instMeas] (obs ⁻¹' {a}))
    (v : Lat d) (F G : Finset (Lat d)) (h : F ⊆ G) :
    blockEntropy sys m obs (insert v G) - blockEntropy sys m obs G ≤
      blockEntropy sys m obs (insert v F) - blockEntropy sys m obs F := by
  letI : MeasurableSpace sys.X := sys.instMeas
  rw [blockEntropy_increment sys hm hmT obs hobs v G,
    blockEntropy_increment sys hm hmT obs hobs v F]
  have hle := comap_top_le_of_factor (joinObs sys.S F obs) (joinObs sys.S G obs)
    (joinObs_eq_of_subset sys obs h)
  exact condEntropySubalg_antitone sys.μ (sup_le_sup hle (le_refl m))
    (sup_le (comap_top_le_of_fibers _ (joinObs_fibers sys hmT obs hobs G)) hm)
    _ (site_fibers sys hmT obs hobs v)

private lemma blockEntropy_translate {d : ℕ} (sys : CommSystem d)
    {m : MeasurableSpace sys.X} (hm : m ≤ sys.instMeas)
    (hmT : ∀ j : Fin d, MeasurableSpace.comap (sys.S j) m = m)
    {α : Type*} [Fintype α] [Nonempty α] (obs : sys.X → α)
    (hobs : ∀ a : α, MeasurableSet[sys.instMeas] (obs ⁻¹' {a}))
    (E : Finset (Lat d)) (v : Lat d) :
    blockEntropy sys m obs (E.image (fun u => u + v)) =
      blockEntropy sys m obs E := by
  letI : MeasurableSpace sys.X := sys.instMeas
  obtain ⟨T, he, hT, hTm⟩ := actZ_preserving sys hmT v
  let F := E.image (fun u => u + v)
  let U := joinObs sys.S F obs
  let V := joinObs sys.S E obs ∘ T
  have hU : ∀ a, MeasurableSet (U ⁻¹' {a}) :=
    joinObs_fibers sys hmT obs hobs F
  have hV : ∀ a, MeasurableSet (V ⁻¹' {a}) :=
    fun a => T.measurable (joinObs_fibers sys hmT obs hobs E a)
  have hcoord : ∀ x (u : E),
      V x u = obs (actZ sys.S (u.1 + v) x) := by
    intro x u
    change obs (actZ sys.S u.1 (T x)) = _
    rw [he, actZ_add_sys]
  have hf : ∀ x y, U x = U y ↔ V x = V y := by
    intro x y
    constructor
    · intro h
      funext u
      rw [hcoord, hcoord]
      exact congrFun h ⟨u.1 + v, Finset.mem_image_of_mem _ u.2⟩
    · intro h
      funext w
      obtain ⟨w, hw⟩ := w
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      have h' := congrFun h ⟨u, hu⟩
      rw [hcoord, hcoord] at h'
      exact h'
  exact (condEntropySubalg_same_fibers sys.μ hm U V hU hV hf).trans
    (condEntropySubalg_comp_equiv sys.μ hm T hT hTm (joinObs sys.S E obs)
      (joinObs_fibers sys hmT obs hobs E))

private lemma blockEntropy_empty {d : ℕ} (sys : CommSystem d)
    {m : MeasurableSpace sys.X} (hm : m ≤ sys.instMeas)
    (hmT : ∀ j : Fin d, MeasurableSpace.comap (sys.S j) m = m)
    {α : Type*} [Fintype α] [Nonempty α] (obs : sys.X → α)
    (hobs : ∀ a : α, MeasurableSet[sys.instMeas] (obs ⁻¹' {a})) :
    blockEntropy sys m obs ∅ = 0 := by
  letI : MeasurableSpace sys.X := sys.instMeas
  have hf := joinObs_fibers sys hmT obs hobs (∅ : Finset (Lat d))
  apply le_antisymm
  · apply (condEntropySubalg_le_shannonEntropy sys.μ hm _ hf).trans
    have h := shannonEntropy_le_log_card sys.μ _ hf
    simpa [Fintype.card_fun] using h
  · exact condEntropySubalg_nonneg sys.μ hm _ hf

private lemma finite_cover_entropy {ι κ : Type*} [DecidableEq ι]
    (H : Finset ι → ℝ) (h0 : H ∅ = 0)
    (hmono : ∀ F G, F ⊆ G → H F ≤ H G)
    (hdec : ∀ v F G, F ⊆ G →
      H (insert v G) - H G ≤ H (insert v F) - H F)
    (I : Finset κ) (C : κ → Finset ι) (k : ℕ) (F : Finset ι)
    (hcover : ∀ v ∈ F, k ≤ (I.filter (fun i => v ∈ C i)).card) :
    (k : ℝ) * H F ≤ ∑ i ∈ I, H (F ∩ C i) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp [h0]
  | @insert v F hv ih =>
    have hcv : (k : ℝ) ≤ ((I.filter (fun i => v ∈ C i)).card : ℝ) := by
      exact_mod_cast hcover v (Finset.mem_insert_self _ _)
    have hcf : ∀ w ∈ F, k ≤ (I.filter (fun i => w ∈ C i)).card :=
      fun w hw => hcover w (Finset.mem_insert_of_mem hw)
    have hbase := ih hcf
    let Δ := H (insert v F) - H F
    have hd : 0 ≤ Δ := sub_nonneg.mpr (hmono F _ (Finset.subset_insert _ _))
    have hstep :
        (k : ℝ) * Δ ≤ ∑ i ∈ I, (H (insert v F ∩ C i) - H (F ∩ C i)) := by
      calc
        (k : ℝ) * Δ ≤ ((I.filter (fun i => v ∈ C i)).card : ℝ) * Δ :=
          mul_le_mul_of_nonneg_right hcv hd
        _ = ∑ i ∈ I, if v ∈ C i then Δ else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : v ∈ C i
          · rw [if_pos hi]
            have he : insert v F ∩ C i = insert v (F ∩ C i) := by
              ext x
              by_cases hx : x = v
              · subst x
                simp [hi]
              · simp [hx]
            rw [he]
            exact hdec v (F ∩ C i) F Finset.inter_subset_left
          · rw [if_neg hi]
            apply sub_nonneg.mpr
            apply hmono
            intro x hx
            obtain ⟨hxF, hxC⟩ := Finset.mem_inter.mp hx
            exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hxF, hxC⟩
    rw [Finset.sum_sub_distrib] at hstep
    dsimp [Δ] at hstep
    rw [mul_sub] at hstep
    linarith

private lemma cube_mem_aux {d L : ℕ} (v : Lat d) :
    v ∈ latticeCube d L ↔ ∀ j : Fin d, 0 ≤ v j ∧ v j < (L : ℤ) := by
  classical
  unfold latticeCube
  constructor
  · intro h
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
    intro j
    have hj := Finset.mem_range.mp (Fintype.mem_piFinset.mp hu j)
    change 0 ≤ (u j : ℤ) ∧ (u j : ℤ) < (L : ℤ)
    exact ⟨Int.ofNat_nonneg _, by exact_mod_cast hj⟩
  · intro h
    refine Finset.mem_image.mpr ⟨fun j => (v j).toNat, ?_, ?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro j
      apply Finset.mem_range.mpr
      have hj := h j
      omega
    · funext j
      exact Int.toNat_of_nonneg (h j).1

private lemma cube_card_le_aux (d L : ℕ) :
    (latticeCube d L).card ≤ L ^ d := by
  classical
  let f : (Fin d → Fin L) → Lat d := fun u j => ((u j).val : ℤ)
  have hsub : latticeCube d L ⊆ Finset.univ.image f := by
    intro v hv
    have h := (cube_mem_aux v).mp hv
    have hlt (j : Fin d) : (v j).toNat < L := by
      have hj := h j
      omega
    refine Finset.mem_image.mpr
      ⟨fun j => ⟨(v j).toNat, hlt j⟩, Finset.mem_univ _, ?_⟩
    funext j
    exact Int.toNat_of_nonneg (h j).1
  calc
    _ ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin d → Fin L)).card := Finset.card_image_le
    _ = _ := by simp [Fintype.card_fun]

private def coveringOrigins {d : ℕ} (L R : ℕ) : Finset (Lat d) :=
  (latticeCube d (L + 2 * R)).image (fun u => u - fun _ => (R : ℤ))

private lemma coveringOrigins_card {d : ℕ} (L R : ℕ) :
    (coveringOrigins (d := d) L R).card ≤ (L + 2 * R) ^ d := by
  exact Finset.card_image_le.trans (cube_card_le_aux d (L + 2 * R))

private lemma coveringOrigins_mem {d L R : ℕ} {v e : Lat d}
    (hv : v ∈ latticeCube d L) (he : latSupNorm e ≤ R) :
    v - e ∈ coveringOrigins L R := by
  let r : Lat d := fun _ => (R : ℤ)
  refine Finset.mem_image.mpr ⟨v - e + r, ?_, ?_⟩
  · apply (cube_mem_aux _).2
    intro j
    have hvj := (cube_mem_aux v).1 hv j
    have hej : (e j).natAbs ≤ R :=
      (Finset.le_sup (f := fun i : Fin d => (e i).natAbs)
        (Finset.mem_univ j)).trans he
    change 0 ≤ v j - e j + (R : ℤ) ∧
      v j - e j + (R : ℤ) < ((L + 2 * R : ℕ) : ℤ)
    omega
  · change v - e + r - r = v - e
    exact add_sub_cancel_right _ _

private lemma coveringOrigins_cover {d : ℕ} (E : Finset (Lat d))
    (L : ℕ) (v : Lat d) (hv : v ∈ latticeCube d L) :
    E.card ≤ ((coveringOrigins L (E.sup latSupNorm)).filter
      (fun t => v ∈ E.image (fun u => u + t))).card := by
  classical
  let P := E.image (fun e => v - e)
  have hcard : P.card = E.card := by
    apply Finset.card_image_of_injective
    intro x y h
    change v - x = v - y at h
    simpa using congrArg (fun z => v - z) h
  rw [← hcard]
  apply Finset.card_le_card
  intro t ht
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
  apply Finset.mem_filter.mpr
  refine ⟨coveringOrigins_mem hv (Finset.le_sup he), ?_⟩
  apply Finset.mem_image.mpr
  exact ⟨e, he, by rw [add_comm, sub_add_cancel]⟩

private lemma blockEntropy_cube_bound {d : ℕ} (sys : CommSystem d)
    {m : MeasurableSpace sys.X} (hm : m ≤ sys.instMeas)
    (hmT : ∀ j : Fin d, MeasurableSpace.comap (sys.S j) m = m)
    {α : Type*} [Fintype α] [Nonempty α] (obs : sys.X → α)
    (hobs : ∀ a : α, MeasurableSet[sys.instMeas] (obs ⁻¹' {a}))
    (E : Finset (Lat d)) (L : ℕ) :
    (E.card : ℝ) * blockEntropy sys m obs (latticeCube d L) ≤
      (((L + 2 * E.sup latSupNorm : ℕ) : ℝ) ^ d) * blockEntropy sys m obs E := by
  classical
  letI : MeasurableSpace sys.X := sys.instMeas
  let H := blockEntropy sys m obs
  let I := coveringOrigins (d := d) L (E.sup latSupNorm)
  let C := fun t : Lat d => E.image (fun u => u + t)
  have hmono : ∀ F G, F ⊆ G → H F ≤ H G :=
    fun _ _ h => blockEntropy_mono sys hm hmT obs hobs h
  have hdec : ∀ v F G, F ⊆ G →
      H (insert v G) - H G ≤ H (insert v F) - H F :=
    blockEntropy_diminishing sys hm hmT obs hobs
  have hcover : ∀ v ∈ latticeCube d L, E.card ≤
      (I.filter (fun t => v ∈ C t)).card :=
    coveringOrigins_cover E L
  have hmain := finite_cover_entropy H (blockEntropy_empty sys hm hmT obs hobs)
    hmono hdec I C E.card (latticeCube d L) hcover
  have hpos : 0 ≤ H E :=
    condEntropySubalg_nonneg sys.μ hm _ (joinObs_fibers sys hmT obs hobs E)
  calc
    _ ≤ ∑ t ∈ I, H (latticeCube d L ∩ C t) := hmain
    _ ≤ ∑ _t ∈ I, H E := by
      apply Finset.sum_le_sum
      intro t _
      exact (hmono _ _ Finset.inter_subset_right).trans
        (blockEntropy_translate sys hm hmT obs hobs E t).le
    _ = (I.card : ℝ) * H E := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hpos
      exact_mod_cast coveringOrigins_card (d := d) L (E.sup latSupNorm)

private lemma normalized_cube_bound {d L R k : ℕ} (hL : 0 < L) (hk : 0 < k)
    {a b : ℝ}
    (h : (k : ℝ) * a ≤ (((L + 2 * R : ℕ) : ℝ) ^ d) * b) :
    ((L : ℝ) ^ d)⁻¹ * a ≤
      (1 + ((2 * R : ℕ) : ℝ) / (L : ℝ)) ^ d * (b / (k : ℝ)) := by
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have he : (1 : ℝ) + ((2 * R : ℕ) : ℝ) / (L : ℝ) =
      ((L + 2 * R : ℕ) : ℝ) / (L : ℝ) := by
    rw [Nat.cast_add, add_div, div_self hl.ne']
  rw [he, div_pow]
  have hden : 0 < (L : ℝ) ^ d := pow_pos hl d
  calc
    ((L : ℝ) ^ d)⁻¹ * a = ((k : ℝ) * a) / ((L : ℝ) ^ d * (k : ℝ)) := by
      field_simp
    _ ≤ ((((L + 2 * R : ℕ) : ℝ) ^ d) * b) / ((L : ℝ) ^ d * (k : ℝ)) :=
      div_le_div_of_nonneg_right h (mul_pos hden hk').le
    _ = _ := by
      rw [div_mul_div_comm]

private lemma cube_ratio_tendsto (d R : ℕ) (b : ℝ) :
    Tendsto (fun L : ℕ => (1 + ((2 * R : ℕ) : ℝ) / (L : ℝ)) ^ d * b)
      atTop (𝓝 b) := by
  have hz : Tendsto (fun L : ℕ => ((2 * R : ℕ) : ℝ) / (L : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hz).pow d
  simpa using h.mul_const b

private lemma limsup_of_eventually_le_tendsto {f g : ℕ → ℝ} {b : ℝ}
    (hf : ∀ n, 0 ≤ f n)
    (hfg : ∀ᶠ n in atTop, f n ≤ g n)
    (hg : Tendsto g atTop (𝓝 b)) :
    Filter.limsup f atTop ≤ b := by
  have hc : IsCoboundedUnder (· ≤ ·) atTop f := by
    refine ⟨0, ?_⟩
    intro a ha
    have he : ∀ᶠ n in atTop, f n ≤ a := ha
    obtain ⟨n, hn⟩ := he.exists
    exact (hf n).trans hn
  exact (limsup_le_limsup hfg hc hg.isBoundedUnder_le).trans hg.limsup_eq.le

/-- Lexicographic past entropy upper bound (Section 4.1, Theorem 4.2):
for any commuting probability-preserving `ℤ^d`-action `T` (`d ≥ 1`) preserving `m ≤ m₀`,
any finite-valued measurable observation `α_obs : X → α`, and any nonempty finite `E ⊆ ℤ^d`,
`limsup_{L → ∞} L^{-d} H(⋁_{v ∈ Q_L^d} T^v α | m) ≤ H(⋁_{v ∈ E} T^v α | m) / |E|`. -/
theorem limsup_cube_condEntropy_le {d : ℕ} (hd : 1 ≤ d) (sys : CommSystem d)
    {m : MeasurableSpace sys.X} (hm : m ≤ sys.instMeas)
    (hmT : ∀ j : Fin d, MeasurableSpace.comap (sys.S j) m = m)
    {α : Type*} [Fintype α] (obs : sys.X → α)
    (hobs : ∀ a : α, MeasurableSet[sys.instMeas] (obs ⁻¹' {a}))
    (E : Finset (Lat d)) (hE : E.Nonempty) :
    Filter.limsup
      (fun L : ℕ => ((L : ℝ) ^ d)⁻¹ *
        condEntropySubalg sys.μ m (@joinObs sys.X α sys.instMeas d sys.S (latticeCube d L) obs))
      atTop ≤
      condEntropySubalg sys.μ m (@joinObs sys.X α sys.instMeas d sys.S E obs) / (E.card : ℝ) := by
  classical
  letI : MeasurableSpace sys.X := sys.instMeas
  have hx : (Set.univ : Set sys.X).Nonempty := by
    by_contra h
    have he : (Set.univ : Set sys.X) = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hz : sys.μ Set.univ = 0 := by rw [he, measure_empty]
    simp at hz
  letI : Nonempty α := ⟨obs (Classical.choose hx)⟩
  let H := blockEntropy sys m obs
  let R := E.sup latSupNorm
  let b := H E / (E.card : ℝ)
  let f := fun L : ℕ => ((L : ℝ) ^ d)⁻¹ * H (latticeCube d L)
  let g := fun L : ℕ => (1 + ((2 * R : ℕ) : ℝ) / (L : ℝ)) ^ d * b
  have hf : ∀ L, 0 ≤ f L := by
    intro L
    exact mul_nonneg (by positivity)
      (condEntropySubalg_nonneg sys.μ hm _
        (joinObs_fibers sys hmT obs hobs (latticeCube d L)))
  have hfg : ∀ᶠ L in atTop, f L ≤ g L := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with L hL
    exact normalized_cube_bound hL (Finset.card_pos.mpr hE)
      (blockEntropy_cube_bound sys hm hmT obs hobs E L)
  have hg : Tendsto g atTop (𝓝 b) := cube_ratio_tendsto d R b
  exact limsup_of_eventually_le_tendsto hf hfg hg

end SimplexParity
end
