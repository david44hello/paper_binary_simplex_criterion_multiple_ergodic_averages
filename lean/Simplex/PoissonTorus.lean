-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory Finset BigOperators
namespace SimplexParity

/-- Poisson-type analytic function `f(t) = 1 / (5 - 4 cos(2π t))` used in Section 5.1
(Theorem 5.2) to build the strictly ergodic polynomial skew product. -/
def poissonKernel (t : ℝ) : ℝ :=
  1 / (5 - 4 * Real.cos (2 * Real.pi * t))

private def wave (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))

private lemma wave_continuous (k : ℤ) : Continuous (wave k) := by
  unfold wave
  exact Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)

private lemma wave_add_time (k : ℤ) (x y : ℝ) :
    wave k (x + y) = wave k x * wave k y := by
  unfold wave
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma wave_add_freq (k j : ℤ) (x : ℝ) :
    wave (k + j) x = wave k x * wave j x := by
  unfold wave
  rw [Int.cast_add, mul_add, add_mul, Complex.exp_add]

private lemma wave_one (k : ℤ) : wave k 1 = 1 := by
  unfold wave
  rw [show -2 * Real.pi * Complex.I * (k : ℂ) * ((1 : ℝ) : ℂ) =
      ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast
        ring]
  rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

private lemma wave_integral_zero (k : ℤ) (hk : k ≠ 0) :
    (∫ t in (0 : ℝ)..1, wave k t) = 0 := by
  let a : ℝ := (-1 / 2) / (k : ℝ)
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hak : (a : ℂ) * (k : ℂ) = -1 / 2 := by
    have h : a * (k : ℝ) = -1 / 2 := div_mul_cancel₀ _ hk'
    simpa using congrArg Complex.ofReal h
  have ha : wave k a = -1 := by
    unfold wave
    rw [show -2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) =
        (Real.pi : ℂ) * Complex.I by
          calc
            _ = (-2 * (Real.pi : ℂ) * Complex.I) *
                ((a : ℂ) * (k : ℂ)) := by ring
            _ = _ := by rw [hak]; ring]
    exact Complex.exp_pi_mul_I
  have hi (u v : ℝ) : IntervalIntegrable (wave k) volume u v :=
    (wave_continuous k).intervalIntegrable _ _
  have hadd (u v w : ℝ) :
      (∫ t in u..v, wave k t) + (∫ t in v..w, wave k t) =
        ∫ t in u..w, wave k t :=
    intervalIntegral.integral_add_adjacent_intervals (hi u v) (hi v w)
  have hshift :
      (∫ t in (0 : ℝ)..a, wave k t) =
        ∫ t in (1 : ℝ)..1 + a, wave k t := by
    calc
      _ = ∫ t in (0 : ℝ)..a, wave k (t + 1) := by
        simp only [wave_add_time, wave_one, mul_one]
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm a]
  have hsum :
      (∫ t in (0 : ℝ)..a, wave k t) + (∫ t in a..1 + a, wave k t) =
      (∫ t in (0 : ℝ)..a, wave k t) + (∫ t in (0 : ℝ)..1, wave k t) := by
    rw [hadd 0 a (1 + a), ← hadd 0 1 (1 + a), ← hshift, add_comm]
  have he :
      (∫ t in (0 : ℝ)..1, wave k (t + a)) =
        ∫ t in (0 : ℝ)..1, wave k t := by
    rw [intervalIntegral.integral_comp_add_right, zero_add]
    exact add_left_cancel hsum
  simp only [wave_add_time, ha, mul_neg_one, intervalIntegral.integral_neg] at he
  have hmul : (2 : ℂ) * (∫ t in (0 : ℝ)..1, wave k t) = 0 := by
    calc
      _ = (∫ t in (0 : ℝ)..1, wave k t) -
          -(∫ t in (0 : ℝ)..1, wave k t) := by ring
      _ = 0 := sub_eq_zero.mpr he.symm
  exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)

private lemma poisson_denom_ge (t : ℝ) :
    1 ≤ 5 - 4 * Real.cos (2 * Real.pi * t) := by
  linarith [Real.cos_le_one (2 * Real.pi * t)]

private lemma poisson_denom_pos (t : ℝ) :
    0 < 5 - 4 * Real.cos (2 * Real.pi * t) :=
  lt_of_lt_of_le zero_lt_one (poisson_denom_ge t)

private lemma poisson_continuous : Continuous poissonKernel := by
  have hc : Continuous (fun t : ℝ => Real.cos (2 * Real.pi * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  unfold poissonKernel
  exact continuous_const.div
    (continuous_const.sub (continuous_const.mul hc))
    (fun t => ne_of_gt (poisson_denom_pos t))

private def poissonTerm (k : ℤ) (t : ℝ) : ℂ :=
  (poissonKernel t : ℂ) * wave k t

private def poissonCoeff (k : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..1, poissonTerm k t

private lemma poissonTerm_continuous (k : ℤ) : Continuous (poissonTerm k) := by
  unfold poissonTerm
  exact (Complex.continuous_ofReal.comp poisson_continuous).mul
    (wave_continuous k)

private lemma poissonTerm_norm_le (k : ℤ) (t : ℝ) :
    ‖poissonTerm k t‖ ≤ 1 := by
  have hw : ‖wave k t‖ = 1 := by
    simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hp := poisson_denom_pos t
  rw [poissonTerm, norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs,
    poissonKernel, abs_of_nonneg (div_nonneg zero_le_one hp.le),
    div_le_iff₀ hp, one_mul]
  exact poisson_denom_ge t

private lemma poissonCoeff_norm_le (k : ℤ) : ‖poissonCoeff k‖ ≤ 1 := by
  unfold poissonCoeff
  calc
    _ ≤ (1 : ℝ) * |(1 : ℝ) - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t _
      exact poissonTerm_norm_le k t
    _ = 1 := by norm_num

private lemma wave_cos (t : ℝ) :
    wave 1 t + wave (-1) t =
      2 * (Real.cos (2 * Real.pi * t) : ℂ) := by
  let x : ℂ := ((2 * Real.pi * t : ℝ) : ℂ)
  have hp : wave 1 t = Complex.exp (-x * Complex.I) := by
    unfold wave x
    congr 1
    push_cast
    ring
  have hm : wave (-1) t = Complex.exp (x * Complex.I) := by
    unfold wave x
    congr 1
    push_cast
    ring
  rw [hp, hm, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
  change _ = 2 * Complex.cos x
  ring

private lemma poissonTerm_recurrence (k : ℤ) (t : ℝ) :
    5 * poissonTerm k t -
      2 * (poissonTerm (k + 1) t + poissonTerm (k - 1) t) =
        wave k t := by
  have hp :
      ((5 : ℂ) - 4 * (Real.cos (2 * Real.pi * t) : ℂ)) *
        (poissonKernel t : ℂ) = 1 := by
    have h : (5 - 4 * Real.cos (2 * Real.pi * t)) * poissonKernel t = 1 := by
      unfold poissonKernel
      rw [one_div, mul_inv_cancel₀ (ne_of_gt (poisson_denom_pos t))]
    simpa using congrArg Complex.ofReal h
  unfold poissonTerm
  rw [sub_eq_add_neg k 1, wave_add_freq k 1, wave_add_freq k (-1)]
  calc
    _ = ((5 : ℂ) - 2 * (wave 1 t + wave (-1) t)) *
          (poissonKernel t : ℂ) * wave k t := by ring
    _ = ((5 : ℂ) - 4 * (Real.cos (2 * Real.pi * t) : ℂ)) *
          (poissonKernel t : ℂ) * wave k t := by
      rw [wave_cos]
      ring
    _ = wave k t := by rw [hp, one_mul]

private lemma poissonCoeff_recurrence (k : ℤ) :
    5 * poissonCoeff k -
      2 * (poissonCoeff (k + 1) + poissonCoeff (k - 1)) =
        ∫ t in (0 : ℝ)..1, wave k t := by
  have hi (j : ℤ) :
      IntervalIntegrable (poissonTerm j) volume (0 : ℝ) 1 :=
    (poissonTerm_continuous j).intervalIntegrable _ _
  have hl :
      IntervalIntegrable (fun t => (5 : ℂ) * poissonTerm k t)
        volume (0 : ℝ) 1 :=
    (continuous_const.mul (poissonTerm_continuous k)).intervalIntegrable _ _
  have hr :
      IntervalIntegrable
        (fun t => (2 : ℂ) * (poissonTerm (k + 1) t + poissonTerm (k - 1) t))
        volume (0 : ℝ) 1 :=
    (continuous_const.mul
      ((poissonTerm_continuous (k + 1)).add
        (poissonTerm_continuous (k - 1)))).intervalIntegrable _ _
  unfold poissonCoeff
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi (k + 1)) (hi (k - 1)),
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hl hr]
  apply intervalIntegral.integral_congr
  intro t _
  exact poissonTerm_recurrence k t

private lemma bounded_poisson_recurrence (f : ℕ → ℂ)
    (hb : ∀ j : ℕ, ‖f j‖ ≤ 1)
    (hr : ∀ j : ℕ, 5 * f (j + 1) - 2 * (f (j + 1 + 1) + f j) = 0) :
    ∀ j : ℕ, 2 * f (j + 1) = f j := by
  let D : ℕ → ℂ := fun j => 2 * f (j + 1) - f j
  have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  have hd (j : ℕ) : ‖D (j + 1)‖ = 2 * ‖D j‖ := by
    have h : D (j + 1) = 2 * D j := by
      unfold D
      calc
        _ = 2 * (2 * f (j + 1) - f j) -
            (5 * f (j + 1) - 2 * (f (j + 1 + 1) + f j)) := by ring
        _ = _ := by rw [hr j, sub_zero]
    rw [h, norm_mul, htwo]
  have hbound (j : ℕ) : ‖D j‖ ≤ 3 := by
    unfold D
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, htwo]
    linarith [hb j, hb (j + 1)]
  intro n
  apply sub_eq_zero.mp
  change D n = 0
  by_contra hn
  have hpos : 0 < ‖D n‖ := norm_pos_iff.mpr hn
  have hg (j : ℕ) : ((j : ℝ) + 1) * ‖D n‖ ≤ ‖D (n + j)‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, show n + j.succ = n + j + 1 by omega, hd]
      have hnonneg : 0 ≤ (j : ℝ) * ‖D n‖ :=
        mul_nonneg (Nat.cast_nonneg j) (norm_nonneg _)
      linarith only [ih, hnonneg]
  obtain ⟨j, hj⟩ := exists_nat_gt (3 / ‖D n‖)
  have hj' := (div_lt_iff₀ hpos).mp hj
  linarith only [hj', hg j, hbound (n + j), hpos]

private lemma poissonCoeff_pos_step :
    ∀ j : ℕ, 2 * poissonCoeff ((j + 1 : ℕ) : ℤ) = poissonCoeff (j : ℤ) := by
  refine bounded_poisson_recurrence (fun j => poissonCoeff (j : ℤ))
    (fun j => poissonCoeff_norm_le _) ?_
  intro j
  have h := poissonCoeff_recurrence ((j : ℤ) + 1)
  rw [wave_integral_zero ((j : ℤ) + 1) (by omega),
    add_sub_cancel_right] at h
  simpa only [Nat.cast_add, Nat.cast_one] using h

private lemma poissonCoeff_neg_step :
    ∀ j : ℕ, 2 * poissonCoeff (-((j + 1 : ℕ) : ℤ)) =
      poissonCoeff (-(j : ℤ)) := by
  refine bounded_poisson_recurrence (fun j => poissonCoeff (-(j : ℤ)))
    (fun j => poissonCoeff_norm_le _) ?_
  intro j
  have h := poissonCoeff_recurrence (-((j : ℤ) + 1))
  rw [wave_integral_zero (-((j : ℤ) + 1)) (by omega),
    show -((j : ℤ) + 1) + 1 = -(j : ℤ) by omega,
    show -((j : ℤ) + 1) - 1 = -((j : ℤ) + 1 + 1) by omega,
    add_comm (poissonCoeff (-(j : ℤ)))
      (poissonCoeff (-((j : ℤ) + 1 + 1)))] at h
  simpa only [Nat.cast_add, Nat.cast_one] using h

private lemma poissonCoeff_zero_ne : poissonCoeff 0 ≠ 0 := by
  have hp : 2 * poissonCoeff 1 = poissonCoeff 0 := by
    simpa using poissonCoeff_pos_step 0
  have hm : 2 * poissonCoeff (-1) = poissonCoeff 0 := by
    simpa using poissonCoeff_neg_step 0
  have hz : (∫ t in (0 : ℝ)..1, wave 0 t) = 1 := by
    simp [wave, intervalIntegral.integral_const]
  intro hzero
  have h := poissonCoeff_recurrence 0
  rw [hz, zero_add, zero_sub, mul_add, hp, hm, hzero] at h
  norm_num at h

private lemma nonzero_of_double_step (f : ℕ → ℂ) (h0 : f 0 ≠ 0)
    (hs : ∀ j : ℕ, 2 * f (j + 1) = f j) (j : ℕ) : f j ≠ 0 := by
  induction j with
  | zero => exact h0
  | succ j ih =>
    intro h
    apply ih
    rw [← hs j, h, mul_zero]

/-- Every integer Fourier coefficient of `poissonKernel` is nonzero (equals `(1/3) * 2^{-|m|}`). -/
theorem poisson_fourier_ne_zero (m : ℤ) :
    (∫ t in (0 : ℝ)..1,
      (poissonKernel t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) ≠ 0 := by
  change poissonCoeff m ≠ 0
  cases m with
  | ofNat j =>
    exact nonzero_of_double_step (fun i => poissonCoeff (i : ℤ))
      poissonCoeff_zero_ne poissonCoeff_pos_step j
  | negSucc j =>
    exact nonzero_of_double_step (fun i => poissonCoeff (-(i : ℤ)))
      (by simpa using poissonCoeff_zero_ne) poissonCoeff_neg_step (j + 1)

private lemma linear_factor_coefficients {ι : Type*} (a : ι → ℝ) (s : Finset ι) :
    ∀ d : ℕ, s.card < d →
      ∃ c : ℕ → ℝ, ∀ x : ℝ,
        (∑ i ∈ Finset.range d, x ^ i * c i) = ∏ j ∈ s, (x - a j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro d hd
    have hd' : 0 < d := by simpa using hd
    refine ⟨fun i => if i = 0 then 1 else 0, ?_⟩
    intro x
    simp [mul_ite, hd']
  | @insert b s hb ih =>
    intro d hd
    rw [Finset.card_insert_of_notMem hb] at hd
    cases d with
    | zero => omega
    | succ k =>
      obtain ⟨c, hc⟩ := ih k (by omega)
      refine ⟨fun i => (if i = 0 then 0 else c (i - 1)) -
        a b * (if i < k then c i else 0), ?_⟩
      intro x
      have hshift :
          (∑ i ∈ Finset.range (k + 1),
            x ^ i * (if i = 0 then 0 else c (i - 1))) =
          x * (∑ i ∈ Finset.range k, x ^ i * c i) := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp [pow_succ, mul_assoc, mul_comm, mul_left_comm]
      have hpad :
          (∑ i ∈ Finset.range (k + 1),
            x ^ i * (a b * (if i < k then c i else 0))) =
          a b * (∑ i ∈ Finset.range k, x ^ i * c i) := by
        rw [Finset.sum_range_succ, Finset.mul_sum,
          if_neg (lt_irrefl k), mul_zero, mul_zero, add_zero]
        apply Finset.sum_congr rfl
        intro i hi
        rw [if_pos (Finset.mem_range.mp hi)]
        ring
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hshift, hpad, hc, Finset.prod_insert hb]
      ring

private lemma interpolate_one {d l : ℕ} (hld : l ≤ d)
    (a : Fin l → ℝ) (ha : Function.Injective a) (r : Fin l) (y : ℝ) :
    ∃ c : Fin d → ℝ, ∀ i : Fin l,
      (∑ j : Fin d, a i ^ j.1 * c j) = if i = r then y else 0 := by
  classical
  let s : Finset (Fin l) := Finset.univ.erase r
  have hs : s.card < d := by
    have hr := r.isLt
    simp only [s, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨c, hc⟩ := linear_factor_coefficients a s d hs
  let P : ℝ → ℝ := fun x => ∏ j ∈ s, (x - a j)
  have hp : P (a r) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    apply sub_ne_zero.mpr
    intro h
    exact (Finset.mem_erase.mp hj).1 (ha h.symm)
  refine ⟨fun j => c j.1 * (y / P (a r)), ?_⟩
  intro i
  have he : (∑ j : Fin d, a i ^ j.1 * c j.1) = P (a i) := by
    have h := hc (a i)
    rw [← Fin.sum_univ_eq_sum_range] at h
    exact h
  simp only [← mul_assoc, ← Finset.sum_mul, he]
  by_cases h : i = r
  · subst i
    rw [if_pos rfl, mul_comm, div_mul_cancel₀ _ hp]
  · have hz : P (a i) = 0 := by
      apply Finset.prod_eq_zero (show i ∈ s from
        Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
      exact sub_self _
    rw [hz, zero_mul, if_neg h]

private lemma real_vandermonde_surjective {d l : ℕ} (hld : l ≤ d)
    (a : Fin l → ℝ) (ha : Function.Injective a) (y : Fin l → ℝ) :
    ∃ t : Fin d → ℝ, ∀ i : Fin l, (∑ j : Fin d, a i ^ j.1 * t j) = y i := by
  classical
  let c : Fin l → Fin d → ℝ :=
    fun r => Classical.choose (interpolate_one hld a ha r (y r))
  have hc (r i : Fin l) :
      (∑ j : Fin d, a i ^ j.1 * c r j) = if i = r then y r else 0 :=
    Classical.choose_spec (interpolate_one hld a ha r (y r)) i
  refine ⟨fun j => ∑ r : Fin l, c r j, ?_⟩
  intro i
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [hc]

/-- Surjectivity of the integer Vandermonde evaluation map on the torus `(AddCircle 1)^d → (AddCircle 1)^l`
for `l ≤ d` distinct integer evaluation points `n : Fin l → ℤ` (Section 5.1, Theorem 5.2). -/
theorem vandermonde_torus_surjective {d l : ℕ} (hld : l ≤ d)
    (n : Fin l → ℤ) (hn : Function.Injective n) :
    Function.Surjective (fun t : Fin d → AddCircle (1 : ℝ) =>
      fun r : Fin l => ∑ s : Fin d, ((n r) ^ s.1 : ℤ) • t s) := by
  classical
  intro y
  let q : ℝ →+ AddCircle (1 : ℝ) :=
    QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  have hq : Function.Surjective q :=
    QuotientAddGroup.mk'_surjective _
  let v : Fin l → ℝ := fun r => Classical.choose (hq (y r))
  have hv (r : Fin l) : q (v r) = y r :=
    Classical.choose_spec (hq (y r))
  let a : Fin l → ℝ := fun r => (n r : ℝ)
  have ha : Function.Injective a := by
    intro i j h
    apply hn
    change (n i : ℝ) = (n j : ℝ) at h
    exact_mod_cast h
  obtain ⟨t, ht⟩ := real_vandermonde_surjective hld a ha v
  refine ⟨fun s => q (t s), ?_⟩
  funext i
  change (∑ s : Fin d, ((n i) ^ s.1 : ℤ) • q (t s)) = y i
  calc
    _ = q (∑ s : Fin d, a i ^ s.1 * t s) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro s _
      change ((n i) ^ s.1 : ℤ) • q (t s) =
        q ((n i : ℝ) ^ s.1 * t s)
      rw [← map_zsmul, zsmul_eq_mul, Int.cast_pow]
    _ = y i := by rw [ht i, hv i]

private lemma fract_translate (x : ℝ) (z : ℤ) :
    Int.fract (x + (z : ℝ)) = Int.fract x := by
  have hf : ⌊x + (z : ℝ)⌋ = ⌊x⌋ + z := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor
    · linarith [Int.floor_le x]
    · linarith [Int.lt_floor_add_one x]
  unfold Int.fract
  rw [hf, Int.cast_add]
  ring

private lemma breakpoint_bound {u v a : ℝ}
    (hu : 0 ≤ u) (hv : v < 1)
    (hb : Int.fract a ≤ v → Int.fract a ≤ u)
    (z : ℤ) (hz : a + (z : ℝ) ≤ v) :
    a + (z : ℝ) ≤ u := by
  by_contra h
  have hlt : u < a + (z : ℝ) := lt_of_not_ge h
  have hf : ⌊a + (z : ℝ)⌋ = 0 := by
    apply Int.floor_eq_iff.mpr
    rw [Int.cast_zero]
    constructor <;> linarith
  have he : Int.fract a = a + (z : ℝ) := by
    rw [← fract_translate a z]
    unfold Int.fract
    rw [hf, Int.cast_zero, sub_zero]
  rw [he] at hb
  exact h (hb hz)

private lemma halfCircle_agree {u v s : ℝ}
    (hu : 0 ≤ u) (hv : v < 1) (huv : u ≤ v)
    (hzero : Int.fract (-s) ≤ v → Int.fract (-s) ≤ u)
    (hhalf : Int.fract (1 / 2 - s) ≤ v → Int.fract (1 / 2 - s) ≤ u) :
    Int.fract (u + s) < 1 / 2 ↔ Int.fract (v + s) < 1 / 2 := by
  have hzero' := breakpoint_bound hu hv hzero ⌊v + s⌋
    (by linarith [Int.floor_le (v + s)])
  have hf : ⌊u + s⌋ = ⌊v + s⌋ := by
    apply Int.floor_eq_iff.mpr
    constructor
    · linarith
    · linarith [Int.lt_floor_add_one (v + s)]
  unfold Int.fract
  rw [hf]
  constructor
  · intro h
    by_contra h'
    have hb := breakpoint_bound hu hv hhalf ⌊v + s⌋ (by linarith)
    linarith
  · intro h
    linarith

private lemma fract_reduce_shift (x s : ℝ) :
    Int.fract (Int.fract x + s) = Int.fract (x + s) := by
  rw [show Int.fract x + s = (x + s) + ((-⌊x⌋ : ℤ) : ℝ) by
    unfold Int.fract
    rw [Int.cast_neg]
    ring]
  exact fract_translate (x + s) (-⌊x⌋)

/-- Circle interval-subdivision pattern bound (Section 5, Theorem 5.1):
for any finite set `S : Finset ℝ` of `M` shift amounts, the map
`θ : ℝ ↦ (fun s : S => decide (Int.fract (θ + s.1) < 1 / 2))`
takes at most `2 * M + 1` distinct values on `ℝ` (hence has entropy `≤ log (2 * M + 1)`). -/
theorem card_halfCircle_patterns_le (S : Finset ℝ) :
    let pat : ℝ → (S → Bool) := fun θ s => decide (Int.fract (θ + s.1) < (1 / 2 : ℝ))
    (Set.range pat).ncard ≤ 2 * S.card + 1 := by
  classical
  intro pat
  let A : Finset ℝ := S.image (fun s => Int.fract (-s))
  let C : Finset ℝ := S.image (fun s => Int.fract (1 / 2 - s))
  let B : Finset ℝ := insert 0 (A ∪ C)
  have hA : A.card ≤ S.card := Finset.card_image_le
  have hC : C.card ≤ S.card := Finset.card_image_le
  have hB : B.card ≤ 2 * S.card + 1 := by
    calc
      B.card ≤ (A ∪ C).card + 1 := Finset.card_insert_le _ _
      _ ≤ A.card + C.card + 1 :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 2 * S.card + 1 := by omega
  have hsub : Set.range pat ⊆ (↑(B.image pat) : Set (S → Bool)) := by
    rintro _ ⟨θ, rfl⟩
    let v := Int.fract θ
    have hv0 : 0 ≤ v := Int.fract_nonneg θ
    have hv1 : v < 1 := Int.fract_lt_one θ
    let T := B.filter (fun b => b ≤ v)
    have h0 : (0 : ℝ) ∈ T := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hv0⟩
    have hT : T.Nonempty := ⟨0, h0⟩
    let u := T.max' hT
    have huT : u ∈ T := Finset.max'_mem _ _
    have huB : u ∈ B := (Finset.mem_filter.mp huT).1
    have huv : u ≤ v := (Finset.mem_filter.mp huT).2
    have hu0 : 0 ≤ u := Finset.le_max' T 0 h0
    have hmax (b : ℝ) (hb : b ∈ B) (hbv : b ≤ v) : b ≤ u :=
      Finset.le_max' T b (Finset.mem_filter.mpr ⟨hb, hbv⟩)
    change pat θ ∈ B.image pat
    refine Finset.mem_image.mpr ⟨u, huB, ?_⟩
    funext s
    have hz : Int.fract (-s.1) ∈ B := by
      apply Finset.mem_insert.mpr
      right
      apply Finset.mem_union.mpr
      left
      exact Finset.mem_image.mpr ⟨s.1, s.2, rfl⟩
    have hh : Int.fract (1 / 2 - s.1) ∈ B := by
      apply Finset.mem_insert.mpr
      right
      apply Finset.mem_union.mpr
      right
      exact Finset.mem_image.mpr ⟨s.1, s.2, rfl⟩
    have he := halfCircle_agree (s := s.1) hu0 hv1 huv
      (hmax _ hz) (hmax _ hh)
    have ht : Int.fract (v + s.1) = Int.fract (θ + s.1) :=
      fract_reduce_shift θ s.1
    change decide (Int.fract (u + s.1) < (1 / 2 : ℝ)) =
      decide (Int.fract (θ + s.1) < (1 / 2 : ℝ))
    simp only [he, ht]
  calc
    (Set.range pat).ncard ≤ (↑(B.image pat) : Set (S → Bool)).ncard :=
      Set.ncard_le_ncard hsub
    _ = (B.image pat).card := Set.ncard_coe_finset _
    _ ≤ B.card := Finset.card_image_le
    _ ≤ 2 * S.card + 1 := hB

end SimplexParity
end
