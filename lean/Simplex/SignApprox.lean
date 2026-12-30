-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.Defs
public import Mathlib.MeasureTheory.Function.SimpleFuncDense

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory Finset BigOperators
namespace SimplexParity

/-- The convergence event `{x | ∃ L, Tendsto (fun N => a N x) atTop (𝓝 L)}` is measurable
whenever each `a N : X → ℝ` is measurable. -/
theorem measurableSet_converges {X : Type*} [MeasurableSpace X]
    (a : ℕ → X → ℝ) (ha : ∀ N, Measurable (a N)) :
    MeasurableSet {x : X | ∃ L : ℝ, Tendsto (fun N => a N x) atTop (𝓝 L)} := by
  have he :
      {x : X | ∃ L : ℝ, Tendsto (fun N => a N x) atTop (𝓝 L)} =
        ⋂ r : ℕ, ⋃ M : ℕ, ⋂ m : ℕ, ⋂ (_ : M ≤ m),
          ⋂ n : ℕ, ⋂ (_ : M ≤ n),
            {x : X | dist (a m x) (a n x) < 1 / ((r : ℝ) + 1)} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · rintro ⟨L, hL⟩ r
      exact Metric.cauchySeq_iff.mp hL.cauchySeq
        (1 / ((r : ℝ) + 1)) (by positivity)
    · intro h
      apply cauchySeq_tendsto_of_complete
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
      obtain ⟨M, hM⟩ := h r
      exact ⟨M, fun m hm n hn => (hM m hm n hn).trans hr⟩
  rw [he]
  refine MeasurableSet.iInter fun r => MeasurableSet.iUnion fun M => ?_
  refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => ?_
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
  let c : ℝ := 1 / ((r : ℝ) + 1)
  have hd : Measurable (fun x : X => a m x - a n x) :=
    (ha m).sub (ha n)
  have hl : MeasurableSet {x : X | -c < a m x - a n x} :=
    measurableSet_lt measurable_const hd
  have hu : MeasurableSet {x : X | a m x - a n x < c} :=
    measurableSet_lt hd measurable_const
  simp only [Real.dist_eq, abs_lt]
  exact hl.inter hu

/-- The simplex-average convergence event on `BinField k` is Borel measurable. -/
theorem measurableSet_simplexAvg_converges (k : ℕ) :
    MeasurableSet {w : BinField k | ∃ L : ℝ, Tendsto (fun N => simplexAvg k N w) atTop (𝓝 L)} := by
  classical
  have hp (n : ℕ) : Measurable (simplexParity k n) := by
    unfold simplexParity
    induction simplexSet k n using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact measurable_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have he : Measurable (fun w : BinField k => w (fun j => (i j : ℤ))) :=
        measurable_pi_apply _
      exact he.add ih
  have hs : Measurable bitSign := Measurable.of_discrete
  apply measurableSet_converges (simplexAvg k)
  intro N
  unfold simplexAvg
  refine measurable_const.mul ?_
  induction Finset.Icc (1 : ℕ) N using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact measurable_const
  | @insert n s hn ih =>
    simp only [Finset.sum_insert hn]
    exact (hs.comp (hp n)).add ih

private theorem convergesAE_of_uniform_approx
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (a : ℕ → X → ℝ)
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ b : ℕ → X → ℝ, ConvergesAE μ b ∧
        ∀ N x, dist (a N x) (b N x) ≤ ε) :
    ConvergesAE μ a := by
  have h' (r : ℕ) := h (1 / ((r : ℝ) + 1)) (by positivity)
  let b : ℕ → ℕ → X → ℝ := fun r => (h' r).choose
  have hb (r : ℕ) : ConvergesAE μ (b r) :=
    (h' r).choose_spec.1
  have hclose (r N : ℕ) (x : X) :
      dist (a N x) (b r N x) ≤ 1 / ((r : ℝ) + 1) :=
    (h' r).choose_spec.2 N x
  have hall : ∀ᵐ x ∂μ, ∀ r : ℕ, ∃ L : ℝ,
      Tendsto (fun N => b r N x) atTop (𝓝 L) := by
    exact ae_all_iff.mpr fun r => hb r
  unfold ConvergesAE
  filter_upwards [hall] with x hx
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε'
  obtain ⟨L, hL⟩ := hx r
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hL.cauchySeq (ε / 3) hε'
  refine ⟨M, ?_⟩
  intro m hm n hn
  calc
    dist (a m x) (a n x)
        ≤ dist (a m x) (b r m x) + dist (b r m x) (a n x) :=
      dist_triangle _ _ _
    _ ≤ dist (a m x) (b r m x) +
        (dist (b r m x) (b r n x) + dist (b r n x) (a n x)) :=
      add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε := by
      rw [dist_comm (b r n x) (a n x)]
      linarith [hclose r m x, hclose r n x, hM m hm n hn]

private def weightedAvg {X : Type*} (T : ℕ → X → X) (w : ℕ → X → ℝ)
    (q : X → ℝ) (N : ℕ) (x : X) : ℝ :=
  (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, q (T n x) * w n x

private theorem weightedAvg_add {X : Type*}
    (T : ℕ → X → X) (w : ℕ → X → ℝ)
    (g q : X → ℝ) (t : ℝ) (N : ℕ) (x : X) :
    weightedAvg T w (fun y => g y + t * q y) N x =
      weightedAvg T w g N x + t * weightedAvg T w q N x := by
  unfold weightedAvg
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem weightedAvg_close {X : Type*}
    (T : ℕ → X → X) (w : ℕ → X → ℝ) (q g : X → ℝ)
    (B t : ℝ) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hw : ∀ n x, |w n x| ≤ B)
    (hclose : ∀ x, |q x - g x| ≤ t) (N : ℕ) (x : X) :
    dist (weightedAvg T w q N x) (weightedAvg T w g N x) ≤ t * B := by
  have hN : 0 ≤ 1 / (N : ℝ) := by positivity
  rw [Real.dist_eq]
  unfold weightedAvg
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hN]
  calc
    _ ≤ (1 / (N : ℝ)) * ∑ _n ∈ Finset.Icc 1 N, t * B := by
      apply mul_le_mul_of_nonneg_left _ hN
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro n _
      rw [← sub_mul, abs_mul]
      exact mul_le_mul (hclose (T n x)) (hw n x) (abs_nonneg _) ht
    _ ≤ t * B := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      by_cases hn : N = 0
      · subst N
        simpa using mul_nonneg ht hB
      · have hn' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        rw [← mul_assoc, one_div, inv_mul_cancel₀ hn', one_mul]

private theorem sign_residual {X : Type*} [MeasurableSpace X]
    (q : X → ℝ) (hq : Measurable q) (D t : ℝ) (ht : t ≤ D)
    (hbound : ∀ x, |q x| ≤ D + t) :
    ∃ b : X → Bit, Measurable b ∧
      ∀ x, |q x - t * bitSign (b x)| ≤ D := by
  let b : X → Bit := fun x => if q x < 0 then 1 else 0
  have hb : Measurable b :=
    Measurable.ite (measurableSet_lt hq measurable_const)
      measurable_const measurable_const
  have hone : bitSign 1 = -1 := by
    unfold bitSign
    apply if_neg
    intro h
    exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (congrArg Bit.val h)
  have hzero : bitSign 0 = 1 := by simp [bitSign]
  refine ⟨b, hb, ?_⟩
  intro x
  obtain ⟨hl, hu⟩ := abs_le.mp (hbound x)
  apply abs_le.mpr
  by_cases hx : q x < 0
  · simp only [b, if_pos hx, hone]
    constructor <;> linarith
  · simp only [b, if_neg hx, hzero]
    constructor <;> linarith

private theorem weightedAvg_sign_approx
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (T : ℕ → X → X) (w : ℕ → X → ℝ)
    (hsign : ∀ b : X → Bit, Measurable b →
      ConvergesAE μ (weightedAvg T w (fun y => bitSign (b y))))
    (t : ℝ) (ht : 0 < t) (m : ℕ) (q : X → ℝ)
    (hq : Measurable q) (hbound : ∀ x, |q x| ≤ ((m : ℝ) + 1) * t) :
    ∃ g : X → ℝ, ConvergesAE μ (weightedAvg T w g) ∧
      ∀ x, |q x - g x| ≤ t := by
  induction m generalizing q with
  | zero =>
    refine ⟨fun _ => 0, ?_, ?_⟩
    · unfold ConvergesAE
      refine Eventually.of_forall fun x => ⟨0, ?_⟩
      simpa [weightedAvg] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · intro x
      simpa using hbound x
  | succ m ih =>
    have htD : t ≤ ((m : ℝ) + 1) * t := by
      rw [add_mul, one_mul]
      exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) ht.le)
    have hbound' (x : X) : |q x| ≤ ((m : ℝ) + 1) * t + t := by
      simpa only [Nat.cast_succ, add_mul, one_mul] using hbound x
    obtain ⟨b, hb, hres⟩ :=
      sign_residual q hq (((m : ℝ) + 1) * t) t htD hbound'
    let r : X → ℝ := fun y => q y - t * bitSign (b y)
    have hbit : Measurable bitSign := Measurable.of_discrete
    have hr : Measurable r :=
      hq.sub (measurable_const.mul (hbit.comp hb))
    obtain ⟨g, hg, hclose⟩ := ih r hr hres
    refine ⟨fun y => g y + t * bitSign (b y), ?_, ?_⟩
    · have hb' := hsign b hb
      unfold ConvergesAE at hg hb' ⊢
      filter_upwards [hg, hb'] with x hx hy
      obtain ⟨L, hL⟩ := hx
      obtain ⟨K, hK⟩ := hy
      refine ⟨L + t * K, ?_⟩
      have he (N : ℕ) :=
        weightedAvg_add T w g (fun y => bitSign (b y)) t N x
      simp only [he]
      exact hL.add (tendsto_const_nhds.mul hK)
    · intro x
      have he : q x - (g x + t * bitSign (b x)) = r x - g x := by
        dsimp only [r]
        ring
      rw [he]
      exact hclose x

private theorem weightedAvg_converges
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (T : ℕ → X → X) (w : ℕ → X → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hw : ∀ n x, |w n x| ≤ B)
    (hsign : ∀ b : X → Bit, Measurable b →
      ConvergesAE μ (weightedAvg T w (fun y => bitSign (b y))))
    (q : X → ℝ) (hq : BoundedMeasurable q) :
    ConvergesAE μ (weightedAvg T w q) := by
  obtain ⟨hq, M, hM⟩ := hq
  apply convergesAE_of_uniform_approx
  intro ε hε
  let t : ℝ := ε / (B + 1)
  have hBp : 0 < B + 1 := by linarith
  have ht : 0 < t := div_pos hε hBp
  have htB : t * B ≤ ε := by
    have he : t * (B + 1) = ε := div_mul_cancel₀ ε hBp.ne'
    linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (M / t)
  have hm' : M < (m : ℝ) * t := (div_lt_iff₀ ht).mp hm
  have hbound (x : X) : |q x| ≤ ((m : ℝ) + 1) * t := by
    linarith [hM x]
  obtain ⟨g, hg, hclose⟩ :=
    weightedAvg_sign_approx μ T w hsign t ht m q hq hbound
  refine ⟨weightedAvg T w g, hg, ?_⟩
  intro N x
  exact (weightedAvg_close T w q g B t hB ht.le hw hclose N x).trans htB

private theorem multiAvg_update {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (f : Fin k → X → ℝ) (i : Fin k) (q : X → ℝ) :
    multiAvg S (Function.update f i q) =
      weightedAvg (fun n x => (S i)^[n] x)
        (fun n x => ∏ j ∈ Finset.univ.erase i, f j ((S j)^[n] x)) q := by
  funext N x
  unfold multiAvg weightedAvg
  congr 1
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j => Function.update f i q j ((S j)^[n] x)) (Finset.mem_univ i)]
  rw [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private theorem prod_abs_bound {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) (h : ∀ i, |a i| ≤ |b i|) :
    |∏ i ∈ s, a i| ≤ ∏ i ∈ s, |b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, abs_mul]
    exact mul_le_mul (h i) ih (abs_nonneg _) (abs_nonneg _)

private theorem boundedMeasurable_bitSign {X : Type*} [MeasurableSpace X]
    (b : X → Bit) (hb : Measurable b) :
    BoundedMeasurable (fun x => bitSign (b x)) := by
  have hs : Measurable bitSign := Measurable.of_discrete
  refine ⟨hs.comp hb, 1, ?_⟩
  intro x
  by_cases hx : b x = 0 <;> simp [bitSign, hx]

/-- Reduction of `P_k` to binary sign observations `(-1)^{f_j}` (Section 3, reverse direction):
if `multiAvg` converges a.e. for every tuple of measurable binary sign functions `bitSign ∘ f_j`,
then it converges a.e. for every tuple of bounded measurable real functions. -/
theorem pk_of_binary_signs (k : ℕ)
    (hbin : ∀ (sys : CommSystem k) (f : Fin k → sys.X → Bit),
      (∀ j : Fin k, Measurable (f j)) →
      ConvergesAE sys.μ (multiAvg sys.S (fun j x => bitSign (f j x)))) :
    Pk k := by
  classical
  intro sys
  have aux (s : Finset (Fin k)) :
      ∀ f : Fin k → sys.X → ℝ,
        (∀ j, BoundedMeasurable (f j)) →
        (∀ j, j ∉ s → ∃ b : sys.X → Bit, Measurable b ∧
          f j = fun y => bitSign (b y)) →
        ConvergesAE sys.μ (multiAvg sys.S f) := by
    induction s using Finset.induction_on with
    | empty =>
      intro f _ hs
      have h (j : Fin k) := hs j (Finset.notMem_empty j)
      let b : Fin k → sys.X → Bit := fun j => (h j).choose
      have hb (j : Fin k) : Measurable (b j) := (h j).choose_spec.1
      have he : f = fun j y => bitSign (b j y) := by
        funext j
        exact (h j).choose_spec.2
      rw [he]
      exact hbin sys b hb
    | @insert i s hi ih =>
      intro f hf hs
      let T : ℕ → sys.X → sys.X := fun n x => (sys.S i)^[n] x
      let w : ℕ → sys.X → ℝ :=
        fun n x => ∏ j ∈ Finset.univ.erase i, f j ((sys.S j)^[n] x)
      have hsign : ∀ b : sys.X → Bit, Measurable b →
          ConvergesAE sys.μ (weightedAvg T w (fun y => bitSign (b y))) := by
        intro b hb
        have he : multiAvg sys.S (Function.update f i (fun y => bitSign (b y))) =
            weightedAvg T w (fun y => bitSign (b y)) :=
          multiAvg_update sys.S f i (fun y => bitSign (b y))
        rw [← he]
        apply ih
        · intro j
          by_cases hj : j = i
          · subst j
            rw [Function.update_self]
            exact boundedMeasurable_bitSign b hb
          · rw [Function.update_of_ne hj]
            exact hf j
        · intro j hj
          by_cases hji : j = i
          · subst j
            rw [Function.update_self]
            exact ⟨b, hb, rfl⟩
          · rw [Function.update_of_ne hji]
            exact hs j (by simp [hji, hj])
      let M : Fin k → ℝ := fun j => (hf j).2.choose
      have hM (j : Fin k) (x : sys.X) : |f j x| ≤ M j :=
        (hf j).2.choose_spec x
      let B : ℝ := ∏ j ∈ Finset.univ.erase i, |M j|
      have hB : 0 ≤ B := by
        exact Finset.prod_nonneg fun j _ => abs_nonneg (M j)
      have hw (n : ℕ) (x : sys.X) : |w n x| ≤ B := by
        exact prod_abs_bound (Finset.univ.erase i)
          (fun j => f j ((sys.S j)^[n] x)) M
          (fun j => (hM j _).trans (le_abs_self _))
      have hu : Function.update f i (f i) = f := by
        funext j
        by_cases hj : j = i
        · subst j
          rw [Function.update_self]
        · rw [Function.update_of_ne hj]
      have he : multiAvg sys.S f = weightedAvg T w (f i) := by
        have he' := multiAvg_update sys.S f i (f i)
        rw [hu] at he'
        exact he'
      rw [he]
      exact weightedAvg_converges sys.μ T w B hB hw hsign (f i) (hf i)
  intro f hf
  apply aux Finset.univ f hf
  intro j hj
  exact (hj (Finset.mem_univ j)).elim

end SimplexParity
end
