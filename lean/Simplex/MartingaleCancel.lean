-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.BorelCantelli

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory Finset BigOperators
namespace SimplexParity

/-- Real hyperbolic tangent `tanh x = (exp x - exp (-x)) / (exp x + exp (-x))`. -/
def realTanh (x : ℝ) : ℝ :=
  (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x))

/-- `realTanh` is strictly increasing and bounded in `(-1, 1)`. -/
theorem realTanh_strictMono : StrictMono realTanh := by
  intro x y hxy
  unfold realTanh
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h : Real.exp x * Real.exp (-y) < Real.exp y * Real.exp (-x) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_lt_exp]
    linarith
  nlinarith only [h]

theorem abs_realTanh_lt_one (x : ℝ) : |realTanh x| < 1 := by
  unfold realTanh
  apply abs_lt.mpr
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith [Real.exp_pos x]
  · rw [div_lt_iff₀ (by positivity)]
    linarith [Real.exp_pos (-x)]

/-- Strict monotonicity orthogonality identity (Section 3.1 & Section 4):
if `c > 0`, `h` and `P` are measurable, `(h - P) * (tanh h - tanh P)` is integrable, and
`∫ x, c * ((h x - P x) * (realTanh (h x) - realTanh (P x))) ∂μ = 0`, then `h =ᵐ[μ] P`. -/
theorem ae_eq_of_integral_tanh_mul_eq_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {c : ℝ} (hc : 0 < c) {h P : X → ℝ}
    (hh : Measurable h) (hP : Measurable P)
    (hint : Integrable (fun x => (h x - P x) * (realTanh (h x) - realTanh (P x))) μ)
    (hzero : ∫ x, c * ((h x - P x) * (realTanh (h x) - realTanh (P x))) ∂μ = 0) :
    h =ᵐ[μ] P := by
  rw [integral_const_mul] at hzero
  have hzero' := (mul_eq_zero.mp hzero).resolve_left hc.ne'
  have hn : ∀ x, 0 ≤ (h x - P x) * (realTanh (h x) - realTanh (P x)) := by
    intro x
    rcases le_total (h x) (P x) with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (sub_nonpos.mpr (realTanh_strictMono.monotone hle))
    · exact mul_nonneg (sub_nonneg.mpr hle)
        (sub_nonneg.mpr (realTanh_strictMono.monotone hle))
  have heq := (integral_eq_zero_iff_of_nonneg hn hint).mp hzero'
  filter_upwards [heq] with x hx
  change (h x - P x) * (realTanh (h x) - realTanh (P x)) = 0 at hx
  rcases mul_eq_zero.mp hx with h₁ | h₂
  · exact sub_eq_zero.mp h₁
  · exact realTanh_strictMono.injective (sub_eq_zero.mp h₂)

/-- Binary entropy in nats `H₂(p) = negMulLog p + negMulLog (1 - p)`. -/
def binEntropy (p : ℝ) : ℝ :=
  Real.negMulLog p + Real.negMulLog (1 - p)

/-- Mutual information slack `log 2 - H₂((1 + c) / 2) → 0` as `c → 0` (Sections 3.1 & 4). -/
theorem tendsto_log_two_sub_binEntropy :
    Tendsto (fun c : ℝ => Real.log 2 - binEntropy ((1 + c) / 2)) (𝓝 0) (𝓝 0) := by
  have hhalf : Continuous (fun c : ℝ => (1 + c) / 2) := by
    fun_prop
  have hcont : Continuous (fun c : ℝ => Real.log 2 - binEntropy ((1 + c) / 2)) := by
    unfold binEntropy
    exact continuous_const.sub
      ((Real.continuous_negMulLog.comp hhalf).add
        (Real.continuous_negMulLog.comp (continuous_const.sub hhalf)))
  have hval : Real.log 2 - binEntropy ((1 + (0 : ℝ)) / 2) = 0 := by
    rw [add_zero, binEntropy, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    unfold Real.negMulLog
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  simpa only [hval] using hcont.tendsto 0

private theorem integrable_of_abs_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} {C : ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) :
    Integrable f μ := by
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  exact Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using hb x

private theorem integrable_and_integral_sum {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ ∧
      (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine ⟨(hf i).add ih.1, ?_⟩
    rw [integral_add (hf i) ih.1, ih.2]

private theorem integral_abs_sq_le_integral_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, |f x| ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  let u : ℝ := ∫ x, |f x| ∂μ
  have habs : Integrable (fun x => |f x|) μ := by
    simpa only [Real.norm_eq_abs] using hf.norm
  have hle : (∫ x, (2 * u) * |f x| - u ^ 2 ∂μ) ≤ ∫ x, f x ^ 2 ∂μ := by
    refine integral_mono ((habs.const_mul (2 * u)).sub (integrable_const (u ^ 2)))
      hf2 ?_
    intro x
    change (2 * u) * |f x| - u ^ 2 ≤ f x ^ 2
    nlinarith [sq_nonneg (|f x| - u), sq_abs (f x)]
  have hc : (∫ _x : X, u ^ 2 ∂μ) = u ^ 2 := by
    simp
  rw [integral_sub (habs.const_mul (2 * u)) (integrable_const (u ^ 2)),
    integral_const_mul, hc] at hle
  change (2 * u) * u - u ^ 2 ≤ ∫ x, f x ^ 2 ∂μ at hle
  change u ^ 2 ≤ ∫ x, f x ^ 2 ∂μ
  linarith only [hle]

/-- Pairwise orthogonal `L²` average bound:
if `Y : Fin m → X → ℝ` (`m ≥ 1`) are pairwise orthogonal in `L²(μ)` with `|Y a x| ≤ C`,
then `∫ x, |(m : ℝ)⁻¹ * ∑ a : Fin m, Y a x| ∂μ ≤ C / Real.sqrt m`. -/
theorem integral_abs_avg_le_of_pairwise_ortho {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {m : ℕ} (hm : 1 ≤ m)
    {C : ℝ} (hC : 0 ≤ C) (Y : Fin m → X → ℝ)
    (hmeas : ∀ a, Measurable (Y a))
    (hbdd : ∀ a x, |Y a x| ≤ C)
    (hortho : ∀ a b : Fin m, a ≠ b → ∫ x, Y a x * Y b x ∂μ = 0) :
    ∫ x, |(m : ℝ)⁻¹ * ∑ a : Fin m, Y a x| ∂μ ≤ C / Real.sqrt (m : ℝ) := by
  let S : X → ℝ := fun x => ∑ a : Fin m, Y a x
  have hY : ∀ i, Integrable (Y i) μ := fun i =>
    integrable_of_abs_bound (hmeas i) (hbdd i)
  have hS : Integrable S μ :=
    (integrable_and_integral_sum Finset.univ Y hY).1
  have hp (i j : Fin m) : Integrable (fun x => Y i x * Y j x) μ := by
    refine integrable_of_abs_bound (C := C * C) ((hmeas i).mul (hmeas j)) ?_
    intro x
    change |Y i x * Y j x| ≤ C * C
    rw [abs_mul]
    exact mul_le_mul (hbdd i x) (hbdd j x) (abs_nonneg _) hC
  have hrow (i : Fin m) :
      Integrable (fun x => Y i x * S x) μ ∧
      (∫ x, Y i x * S x ∂μ) = ∫ x, Y i x * Y i x ∂μ := by
    have h := integrable_and_integral_sum Finset.univ
      (fun j x => Y i x * Y j x) (hp i)
    simp only [S, Finset.mul_sum]
    refine ⟨h.1, h.2.trans ?_⟩
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      exact hortho i j (Ne.symm hji)
    · simp
  have hsquare : Integrable (fun x => S x ^ 2) μ ∧
      (∫ x, S x ^ 2 ∂μ) ≤ (m : ℝ) * C ^ 2 := by
    have h := integrable_and_integral_sum Finset.univ
      (fun i x => Y i x * S x) (fun i => (hrow i).1)
    have heq : (fun x => S x ^ 2) = (fun x => ∑ i : Fin m, Y i x * S x) := by
      funext x
      rw [sq]
      exact Finset.sum_mul Finset.univ (fun i => Y i x) (S x)
    rw [heq]
    refine ⟨h.1, h.2.le.trans ?_⟩
    calc
      (∑ i : Fin m, ∫ x, Y i x * S x ∂μ) ≤ ∑ _i : Fin m, C ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [(hrow i).2]
        calc
          (∫ x, Y i x * Y i x ∂μ) ≤ ∫ _x : X, C ^ 2 ∂μ := by
            refine integral_mono (hp i i) (integrable_const (C ^ 2)) ?_
            intro x
            change Y i x * Y i x ≤ C ^ 2
            rw [← sq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hbdd i x) 2
          _ = C ^ 2 := by simp
      _ = (m : ℝ) * C ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hsq := (integral_abs_sq_le_integral_sq hS hsquare.1).trans hsquare.2
  have hm' : 0 < (m : ℝ) := by
    exact_mod_cast (show 0 < m from hm)
  have hroot : (∫ x, |S x| ∂μ) ≤ Real.sqrt (m : ℝ) * C := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hm'.le]
    exact hsq
  change (∫ x, |(m : ℝ)⁻¹ * S x| ∂μ) ≤ _
  simp_rw [abs_mul, abs_of_pos (inv_pos.mpr hm')]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hroot (inv_pos.mpr hm').le).trans ?_
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hm')]
  apply le_of_eq
  calc
    (m : ℝ)⁻¹ * (Real.sqrt (m : ℝ) * C) * Real.sqrt (m : ℝ) =
        (m : ℝ)⁻¹ * (Real.sqrt (m : ℝ)) ^ 2 * C := by ring
    _ = C := by rw [Real.sq_sqrt hm'.le, inv_mul_cancel₀ hm'.ne', one_mul]

private theorem ae_tendsto_zero_of_summable_abs_integrals
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : ℕ → X → ℝ) (hm : ∀ l, Measurable (f l))
    (hi : ∀ l, Integrable (f l) μ)
    (hsum : Summable fun l => ∫ x, |f l x| ∂μ) :
    ∀ᵐ x ∂μ, Tendsto (fun l => f l x) atTop (𝓝 0) := by
  let g : ℕ → X → ENNReal := fun l x => ENNReal.ofReal |f l x|
  have hg (l : ℕ) : Measurable (g l) := by
    have hcont : Continuous (fun r : ℝ => ENNReal.ofReal |r|) :=
      ENNReal.continuous_ofReal.comp continuous_abs
    exact hcont.measurable.comp (hm l)
  have hiabs (l : ℕ) : Integrable (fun x => |f l x|) μ := by
    simpa only [Real.norm_eq_abs] using (hi l).norm
  have heq (l : ℕ) :
      (∫⁻ x, g l x ∂μ) = ENNReal.ofReal (∫ x, |f l x| ∂μ) := by
    exact (ofReal_integral_eq_lintegral_ofReal (hiabs l)
      (Eventually.of_forall fun x => abs_nonneg (f l x))).symm
  have hnonneg : ∀ l, 0 ≤ ∫ x, |f l x| ∂μ := by
    intro l
    exact integral_nonneg fun x => abs_nonneg _
  have hts : (∫⁻ x, ∑' l, g l x ∂μ) = ∑' l, ∫⁻ x, g l x ∂μ := by
    first
    | exact lintegral_tsum (fun l => (hg l).aemeasurable)
    | exact lintegral_tsum hg
  have hfin : (∫⁻ x, ∑' l, g l x ∂μ) ≠ ⊤ := by
    rw [hts]
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum]
    exact ENNReal.ofReal_ne_top
  have hpartial (n : ℕ) :
      Measurable (fun x => ∑ l ∈ Finset.range n, g l x) := by
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact measurable_const
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (hg n)
  have hmeas : Measurable (fun x => ∑' l, g l x) := by
    simp_rw [ENNReal.tsum_eq_iSup_nat]
    exact Measurable.iSup hpartial
  filter_upwards [ae_lt_top hmeas hfin] with x hx
  have hx' : (∑' l, g l x) ≠ ⊤ := ne_of_lt hx
  have hs : Summable (fun l => |f l x|) := by
    simpa only [g, ENNReal.toReal_ofReal (abs_nonneg _)] using
      (ENNReal.summable_toReal hx')
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs] using hs.tendsto_atTop_zero

private theorem exists_subseq_interval {N : ℕ → ℕ} (hmono : StrictMono N)
    {L M : ℕ} (hM : N L ≤ M) :
    ∃ l, L ≤ l ∧ N l ≤ M ∧ M < N (l + 1) := by
  induction M, hM using Nat.le_induction with
  | base =>
    exact ⟨L, le_rfl, le_rfl, hmono (Nat.lt_succ_self L)⟩
  | succ M _ ih =>
    obtain ⟨l, hl, hle, hlt⟩ := ih
    by_cases h : M + 1 < N (l + 1)
    · exact ⟨l, hl, by omega, h⟩
    · refine ⟨l + 1, by omega, by omega, ?_⟩
      exact lt_of_le_of_lt (Nat.succ_le_of_lt hlt)
        (hmono (Nat.lt_succ_self (l + 1)))

private theorem abs_avg_interpolation (b : ℕ → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ n, |b n| ≤ C)
    {k M q : ℕ} (hk : 1 ≤ k) (hkm : k ≤ M) (hmq : M ≤ q) :
    |(1 / (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, b n| ≤
      |(1 / (k : ℝ)) * ∑ n ∈ Finset.Icc 1 k, b n| +
        ((q : ℝ) - (k : ℝ)) / (k : ℝ) * C := by
  let T : ℕ → ℝ := fun r => ∑ n ∈ Finset.Icc 1 r, b n
  have hdiff : ∀ r : ℕ, k ≤ r →
      |T r| ≤ |T k| + ((r : ℝ) - (k : ℝ)) * C := by
    intro r hkr
    induction r, hkr using Nat.le_induction with
    | base => simp
    | succ r _ ih =>
      have he : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have he' : T (r + 1) = b (r + 1) + T r := by
        unfold T
        rw [he, Finset.sum_insert (by simp)]
      rw [he', Nat.cast_add, Nat.cast_one]
      refine (abs_add_le _ _).trans ?_
      linarith [hb (r + 1)]
  have hk' : 0 < (k : ℝ) := by
    exact_mod_cast (show 0 < k from hk)
  have hkm' : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkm
  have hmq' : (M : ℝ) ≤ (q : ℝ) := by exact_mod_cast hmq
  have hm' : 0 < (M : ℝ) := hk'.trans_le hkm'
  change |1 / (M : ℝ) * T M| ≤ |1 / (k : ℝ) * T k| + _
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hm'),
    abs_mul, abs_of_pos (one_div_pos.mpr hk')]
  calc
    1 / (M : ℝ) * |T M| ≤ 1 / (k : ℝ) * |T M| :=
      mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hk' hkm') (abs_nonneg _)
    _ ≤ 1 / (k : ℝ) * (|T k| + ((q : ℝ) - (k : ℝ)) * C) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [hdiff M hkm, mul_le_mul_of_nonneg_right hmq' hC]
    _ = 1 / (k : ℝ) * |T k| + ((q : ℝ) - (k : ℝ)) / (k : ℝ) * C := by
      ring

/-- Almost sure vanishing of bounded Cesàro averages from summable `L¹` norms along
a subsequence `N l` with `N (l + 1) / N l → 1` (used in Sections 3.1 and 4 with
`N l = l^{2^{k+1}}` and `N l = ⌊(1 + ε)^l⌋`). -/
theorem ae_tendsto_zero_of_subseq_l1_summable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (a : ℕ → X → ℝ) (ha : ∀ n, Measurable (a n))
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ n x, |a n x| ≤ C)
    (N : ℕ → ℕ) (hNpos : ∀ l, 1 ≤ N l) (hNmono : StrictMono N)
    (hNratio : Tendsto (fun l => ((N (l + 1) : ℝ) - (N l : ℝ)) / (N l : ℝ)) atTop (𝓝 0))
    (hsum : Summable fun l => ∫ x, |(1 / (N l : ℝ)) * ∑ n ∈ Finset.Icc 1 (N l), a n x| ∂μ) :
    ∀ᵐ x ∂μ, Tendsto (fun M : ℕ => (1 / (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, a n x) atTop (𝓝 0) := by
  let A : ℕ → X → ℝ :=
    fun M x => (1 / (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, a n x
  have hai : ∀ n, Integrable (a n) μ := fun n =>
    integrable_of_abs_bound (ha n) (hbdd n)
  have hAi (l : ℕ) : Integrable (A (N l)) μ := by
    exact (integrable_and_integral_sum (Finset.Icc 1 (N l)) a hai).1.const_mul
      (1 / (N l : ℝ))
  have hAm (l : ℕ) : Measurable (A (N l)) := by
    have hmeas (s : Finset ℕ) : Measurable (fun x => ∑ n ∈ s, a n x) := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact measurable_const
      | @insert n s hn ih =>
        simp only [Finset.sum_insert hn]
        exact (ha n).add ih
    exact measurable_const.mul (hmeas (Finset.Icc 1 (N l)))
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun l => A (N l) x) atTop (𝓝 0) :=
    ae_tendsto_zero_of_summable_abs_integrals (fun l => A (N l)) hAm hAi hsum
  filter_upwards [hlim] with x hx
  have hbound : Tendsto
      (fun l => |A (N l) x| + ((N (l + 1) : ℝ) - (N l : ℝ)) / (N l : ℝ) * C)
      atTop (𝓝 0) := by
    simpa only [abs_zero, zero_mul, add_zero] using hx.abs.add (hNratio.mul_const C)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hbound.eventually (Iio_mem_nhds hε))
  filter_upwards [eventually_ge_atTop (N L)] with M hM
  obtain ⟨l, hl, hle, hlt⟩ := exists_subseq_interval hNmono hM
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt
    (abs_avg_interpolation (fun n => a n x) hC (fun n => hbdd n x)
      (hNpos l) hle hlt.le)
    (hL l hl)

end SimplexParity
end
