-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.Defs
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory Finset BigOperators
namespace SimplexParity

/-- Discrete Shannon entropy of a finite probability weight function `p : α → ℝ`. -/
def weightEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a : α, Real.negMulLog (p a)

private lemma negMulLog_eq_mul_neg_log (x : ℝ) :
    Real.negMulLog x = x * (-Real.log x) := by
  unfold Real.negMulLog
  ring

private lemma sum_fiber_mass {X α : Type*} [MeasurableSpace X] [Fintype α]
    (μ : Measure X) [IsProbabilityMeasure μ] (Y : X → α) (s : Set X)
    (h : ∀ a : α, MeasurableSet (s ∩ Y ⁻¹' {a})) :
    (∑ a : α, (μ (s ∩ Y ⁻¹' {a})).toReal) = (μ s).toReal := by
  classical
  have aux (t : Finset α) :
      (∑ a ∈ t, (μ (s ∩ Y ⁻¹' {a})).toReal) =
        (μ (s ∩ Y ⁻¹' (↑t : Set α))).toReal := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have he :
          s ∩ Y ⁻¹' (↑(insert a t) : Set α) =
            (s ∩ Y ⁻¹' (↑t : Set α)) ∪ (s ∩ Y ⁻¹' {a}) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Finset.mem_coe,
          Finset.mem_insert, Set.mem_union, Set.mem_singleton_iff]
        tauto
      have hd : Disjoint (s ∩ Y ⁻¹' (↑t : Set α)) (s ∩ Y ⁻¹' {a}) := by
        refine Set.disjoint_left.mpr ?_
        intro x hx hy
        have hxt : Y x ∈ t := hx.2
        have hxa : Y x = a := hy.2
        exact ha (hxa ▸ hxt)
      rw [Finset.sum_insert ha, ih, he, measure_union hd (h a),
        ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), add_comm]
  simpa using aux Finset.univ

private lemma sum_probability_mass {X α : Type*} [MeasurableSpace X] [Fintype α]
    (μ : Measure X) [IsProbabilityMeasure μ] (Y : X → α)
    (hY : ∀ a : α, MeasurableSet (Y ⁻¹' {a})) :
    (∑ a : α, (μ (Y ⁻¹' {a})).toReal) = 1 := by
  simpa using sum_fiber_mass μ Y Set.univ (fun a => by
    rw [Set.univ_inter]
    exact hY a)

private lemma negMulLog_jensen {ι : Type*} {s : Finset ι} {w p : ι → ℝ}
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hp : ∀ i ∈ s, 0 ≤ p i) :
    ∑ i ∈ s, w i * Real.negMulLog (p i) ≤
      Real.negMulLog (∑ i ∈ s, w i * p i) := by
  have hm : ∀ i ∈ s, p i ∈ Set.Ici (0 : ℝ) := fun i hi => hp i hi
  simpa only [smul_eq_mul] using
    Real.concaveOn_negMulLog.le_map_sum hw0 hw1 hm

private lemma negMulLog_sum_bound {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) :
    Real.negMulLog (∑ i, p i) ≤ ∑ i, Real.negMulLog (p i) := by
  simp only [negMulLog_eq_mul_neg_log, Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i hi
  rcases (hp i).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · have hle : p i ≤ ∑ j, p j :=
      Finset.single_le_sum (fun j _ => hp j) hi
    exact mul_le_mul_of_nonneg_left
      (neg_le_neg (Real.log_le_log h hle)) (hp i)

/-- Nonnegativity of discrete Shannon entropy for a probability measure. -/
theorem shannonEntropy_nonneg {X α : Type*} [MeasurableSpace X] [Fintype α]
    (μ : Measure X) [IsProbabilityMeasure μ] (Y : X → α) :
    0 ≤ shannonEntropy μ Y := by
  unfold shannonEntropy
  refine Finset.sum_nonneg ?_
  intro a _
  have hp : (μ (Y ⁻¹' {a})).toReal ≤ 1 := by
    calc
      _ ≤ (μ Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.subset_univ _))
      _ = 1 := by simp
  rw [negMulLog_eq_mul_neg_log]
  exact mul_nonneg ENNReal.toReal_nonneg
    (neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg hp))

/-- Cardinality upper bound `H(Y) ≤ log |α|` for a finite-valued measurable observation. -/
theorem shannonEntropy_le_log_card {X α : Type*} [MeasurableSpace X] [Fintype α] [Nonempty α]
    (μ : Measure X) [IsProbabilityMeasure μ] (Y : X → α)
    (hY : ∀ a : α, MeasurableSet (Y ⁻¹' {a})) :
    shannonEntropy μ Y ≤ Real.log (Fintype.card α : ℝ) := by
  have hn : 0 < (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hw : (∑ _a : α, (Fintype.card α : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  have hj := negMulLog_jensen
    (s := Finset.univ)
    (w := fun _ : α => (Fintype.card α : ℝ)⁻¹)
    (p := fun a => (μ (Y ⁻¹' {a})).toReal)
    (fun _ _ => (inv_pos.mpr hn).le) hw
    (fun _ _ => ENNReal.toReal_nonneg)
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_probability_mass μ Y hY,
    mul_one, negMulLog_eq_mul_neg_log ((Fintype.card α : ℝ)⁻¹),
    Real.log_inv, neg_neg] at hj
  unfold shannonEntropy
  exact le_of_mul_le_mul_left hj (inv_pos.mpr hn)

/-- Function/data-processing monotonicity `H(g ∘ Y) ≤ H(Y)` for finite-valued measurable maps. -/
theorem shannonEntropy_comp_le {X α β : Type*} [MeasurableSpace X] [Fintype α] [Fintype β]
    (μ : Measure X) [IsProbabilityMeasure μ] (Y : X → α)
    (hY : ∀ a : α, MeasurableSet (Y ⁻¹' {a})) (g : α → β) :
    shannonEntropy μ (g ∘ Y) ≤ shannonEntropy μ Y := by
  classical
  let p : α → ℝ := fun a => (μ (Y ⁻¹' {a})).toReal
  have hpiece (b : β) (a : α) :
      (g ∘ Y) ⁻¹' {b} ∩ Y ⁻¹' {a} =
        if g a = b then Y ⁻¹' {a} else ∅ := by
    ext x
    by_cases h : Y x = a <;> by_cases e : g a = b <;>
      simp [Function.comp_apply, h, e]
  have hg (b : β) :
      (μ ((g ∘ Y) ⁻¹' {b})).toReal =
        ∑ a : α, if g a = b then p a else 0 := by
    have hm (a : α) : MeasurableSet ((g ∘ Y) ⁻¹' {b} ∩ Y ⁻¹' {a}) := by
      rw [hpiece]
      split
      · exact hY a
      · exact MeasurableSet.empty
    rw [← sum_fiber_mass μ Y ((g ∘ Y) ⁻¹' {b}) hm]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [hpiece]
    by_cases e : g a = b <;> simp [e, p]
  unfold shannonEntropy
  simp_rw [hg]
  calc
    _ ≤ ∑ b : β, ∑ a : α, Real.negMulLog (if g a = b then p a else 0) := by
      refine Finset.sum_le_sum ?_
      intro b _
      apply negMulLog_sum_bound
      intro a
      split
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro a _
      have he (b : β) :
          Real.negMulLog (if g a = b then p a else 0) =
            if g a = b then Real.negMulLog (p a) else 0 := by
        by_cases h : g a = b <;> simp [h, negMulLog_eq_mul_neg_log]
      simp_rw [he]
      simp [p]

private lemma gibbs_cell {u v w m : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hm : 0 ≤ m)
    (huv : u ≤ v) (huw : u ≤ w) (hvm : v ≤ m) :
    Real.negMulLog u + u * (-Real.log m) ≤
      u * (-Real.log v) + u * (-Real.log w) + (v * w / m - u) := by
  rcases hu.eq_or_lt with h | h
  · subst u
    simpa [negMulLog_eq_mul_neg_log] using div_nonneg (mul_nonneg hv hw) hm
  · have hv' : 0 < v := h.trans_le huv
    have hw' : 0 < w := h.trans_le huw
    have hm' : 0 < m := hv'.trans_le hvm
    have hp : 0 < v * w / m := div_pos (mul_pos hv' hw') hm'
    have hg := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hp h)) h.le
    have he : u * (v * w / m / u - 1) = v * w / m - u := by
      rw [mul_sub, mul_one, div_eq_mul_inv (v * w / m) u,
        mul_left_comm u, mul_inv_cancel₀ h.ne', mul_one]
    rw [he, Real.log_div hp.ne' h.ne',
      Real.log_div (mul_pos hv' hw').ne' hm'.ne',
      Real.log_mul hv'.ne' hw'.ne'] at hg
    rw [negMulLog_eq_mul_neg_log]
    linarith only [hg]

private lemma entropy_matrix {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β → ℝ) (r : α → ℝ) (c : β → ℝ) (m : ℝ)
    (hp : ∀ a b, 0 ≤ p a b)
    (hr : ∀ a, ∑ b, p a b = r a)
    (hc : ∀ b, ∑ a, p a b = c b)
    (ht : ∑ a, r a = m) :
    (∑ a, ∑ b, Real.negMulLog (p a b)) + Real.negMulLog m ≤
      (∑ a, Real.negMulLog (r a)) + ∑ b, Real.negMulLog (c b) := by
  have hr0 (a : α) : 0 ≤ r a := by
    rw [← hr a]
    exact Finset.sum_nonneg (fun b _ => hp a b)
  have hc0 (b : β) : 0 ≤ c b := by
    rw [← hc b]
    exact Finset.sum_nonneg (fun a _ => hp a b)
  have hm0 : 0 ≤ m := by
    rw [← ht]
    exact Finset.sum_nonneg (fun a _ => hr0 a)
  have hpr (a : α) (b : β) : p a b ≤ r a := by
    rw [← hr a]
    exact Finset.single_le_sum (fun j _ => hp a j) (Finset.mem_univ b)
  have hpc (a : α) (b : β) : p a b ≤ c b := by
    rw [← hc b]
    exact Finset.single_le_sum (fun i _ => hp i b) (Finset.mem_univ a)
  have hrm (a : α) : r a ≤ m := by
    rw [← ht]
    exact Finset.single_le_sum (fun i _ => hr0 i) (Finset.mem_univ a)
  have hmass : (∑ a, ∑ b, p a b) = m := by
    simp_rw [hr]
    exact ht
  have hct : (∑ b, c b) = m := by
    simp_rw [← hc]
    rw [Finset.sum_comm]
    exact hmass
  have hprod : (∑ a, ∑ b, r a * c b / m) = m := by
    simp_rw [← Finset.sum_div, ← Finset.mul_sum, hct, ← Finset.sum_mul, ht]
    by_cases hm : m = 0
    · simp [hm]
    · field_simp
  have hml : (∑ a, ∑ b, p a b * (-Real.log m)) = Real.negMulLog m := by
    simp only [← Finset.sum_mul, hmass, negMulLog_eq_mul_neg_log]
  have hrl : (∑ a, ∑ b, p a b * (-Real.log (r a))) =
      ∑ a, Real.negMulLog (r a) := by
    simp only [← Finset.sum_mul, hr, negMulLog_eq_mul_neg_log]
  have hcl : (∑ a, ∑ b, p a b * (-Real.log (c b))) =
      ∑ b, Real.negMulLog (c b) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hc, negMulLog_eq_mul_neg_log]
  have hsum :
      (∑ a, ∑ b, (Real.negMulLog (p a b) + p a b * (-Real.log m))) ≤
        ∑ a, ∑ b, (p a b * (-Real.log (r a)) + p a b * (-Real.log (c b)) +
          (r a * c b / m - p a b)) := by
    refine Finset.sum_le_sum ?_
    intro a _
    refine Finset.sum_le_sum ?_
    intro b _
    exact gibbs_cell (hp a b) (hr0 a) (hc0 b) hm0 (hpr a b) (hpc a b) (hrm a)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  rw [hml, hrl, hcl, hprod, hmass, sub_self, add_zero] at hsum
  exact hsum

private def entropyOn {X α : Type*} [MeasurableSpace X] [Fintype α]
    (μ : Measure X) (Y : X → α) (E : Set X) : ℝ :=
  ∑ a : α, Real.negMulLog (μ (Y ⁻¹' {a} ∩ E)).toReal

private lemma pair_fiber {X α β : Type*} (Y : X → α) (Z : X → β) (a : α) (b : β) :
    (fun x => (Y x, Z x)) ⁻¹' {(a, b)} = Y ⁻¹' {a} ∩ Z ⁻¹' {b} := by
  ext x
  simp

private lemma entropyOn_pair {X α β : Type*} [MeasurableSpace X] [Fintype α] [Fintype β]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (Y : X → α) (Z : X → β)
    (hY : ∀ a : α, MeasurableSet (Y ⁻¹' {a}))
    (hZ : ∀ b : β, MeasurableSet (Z ⁻¹' {b}))
    (E : Set X) (hE : MeasurableSet E) :
    entropyOn μ (fun x => (Y x, Z x)) E + Real.negMulLog (μ E).toReal ≤
      entropyOn μ Y E + entropyOn μ Z E := by
  unfold entropyOn
  rw [Fintype.sum_prod_type]
  simp only [pair_fiber]
  refine entropy_matrix
    (fun a b => (μ ((Y ⁻¹' {a} ∩ Z ⁻¹' {b}) ∩ E)).toReal)
    (fun a => (μ (Y ⁻¹' {a} ∩ E)).toReal)
    (fun b => (μ (Z ⁻¹' {b} ∩ E)).toReal)
    (μ E).toReal (fun _ _ => ENNReal.toReal_nonneg) ?_ ?_ ?_
  · intro a
    have h := sum_fiber_mass μ Z (Y ⁻¹' {a} ∩ E)
      (fun b => ((hY a).inter hE).inter (hZ b))
    simpa only [Set.inter_assoc, Set.inter_left_comm, Set.inter_comm] using h
  · intro b
    have h := sum_fiber_mass μ Y (Z ⁻¹' {b} ∩ E)
      (fun a => ((hZ b).inter hE).inter (hY a))
    simpa only [Set.inter_assoc, Set.inter_left_comm, Set.inter_comm] using h
  · have h := sum_fiber_mass μ Y E (fun a => hE.inter (hY a))
    simpa only [Set.inter_comm] using h

private lemma shannonEntropy_pair_expansion {X α β : Type*}
    [MeasurableSpace X] [Fintype α] [Fintype β]
    (μ : Measure X) (Y : X → α) (Z : X → β) :
    shannonEntropy μ (fun x => (Y x, Z x)) =
      ∑ b : β, entropyOn μ Y (Z ⁻¹' {b}) := by
  unfold shannonEntropy entropyOn
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [pair_fiber]

/-- Subadditivity `H(Y, Z) ≤ H(Y) + H(Z)` of discrete Shannon entropy. -/
theorem shannonEntropy_pair_le_add {X α β : Type*} [MeasurableSpace X] [Fintype α] [Fintype β]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (Y : X → α) (Z : X → β)
    (hY : ∀ a : α, MeasurableSet (Y ⁻¹' {a})) (hZ : ∀ b : β, MeasurableSet (Z ⁻¹' {b})) :
    shannonEntropy μ (fun x => (Y x, Z x)) ≤ shannonEntropy μ Y + shannonEntropy μ Z := by
  simpa [entropyOn, shannonEntropy, negMulLog_eq_mul_neg_log] using
    entropyOn_pair μ Y Z hY hZ Set.univ MeasurableSet.univ

/-- Concavity of discrete Shannon entropy for finite convex combinations of distributions. -/
theorem weightEntropy_convex_comb_ge {ι α : Type*} [Fintype α] {s : Finset ι}
    {w : ι → ℝ} {p : ι → α → ℝ}
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hp0 : ∀ i ∈ s, ∀ a, 0 ≤ p i a) :
    ∑ i ∈ s, w i * weightEntropy (p i) ≤ weightEntropy (fun a => ∑ i ∈ s, w i * p i a) := by
  unfold weightEntropy
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum ?_
  intro a _
  exact negMulLog_jensen hw0 hw1 (fun i hi => hp0 i hi a)

/-- Conditional Shannon entropy `H(Y | Z) = H(Y, Z) - H(Z)` for finite-valued observables. -/
def condShannonEntropy {X α β : Type*} [MeasurableSpace X] [Fintype α] [Fintype β]
    (μ : Measure X) (Y : X → α) (Z : X → β) : ℝ :=
  shannonEntropy μ (fun x => (Y x, Z x)) - shannonEntropy μ Z

/-- Chain rule / conditional subadditivity:
`H(Y₁, Y₂ | Z) ≤ H(Y₁ | Z) + H(Y₂ | Z)`. -/
theorem condShannonEntropy_pair_le_add {X α β γ : Type*} [MeasurableSpace X]
    [Fintype α] [Fintype β] [Fintype γ]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (Y₁ : X → α) (Y₂ : X → β) (Z : X → γ)
    (hY₁ : ∀ a : α, MeasurableSet (Y₁ ⁻¹' {a}))
    (hY₂ : ∀ b : β, MeasurableSet (Y₂ ⁻¹' {b}))
    (hZ : ∀ c : γ, MeasurableSet (Z ⁻¹' {c})) :
    condShannonEntropy μ (fun x => (Y₁ x, Y₂ x)) Z ≤
      condShannonEntropy μ Y₁ Z + condShannonEntropy μ Y₂ Z := by
  have hsum :
      (∑ c : γ, (entropyOn μ (fun x => (Y₁ x, Y₂ x)) (Z ⁻¹' {c}) +
        Real.negMulLog (μ (Z ⁻¹' {c})).toReal)) ≤
      ∑ c : γ, (entropyOn μ Y₁ (Z ⁻¹' {c}) + entropyOn μ Y₂ (Z ⁻¹' {c})) := by
    exact Finset.sum_le_sum (fun c _ =>
      entropyOn_pair μ Y₁ Y₂ hY₁ hY₂ (Z ⁻¹' {c}) (hZ c))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  unfold condShannonEntropy
  rw [shannonEntropy_pair_expansion μ (fun x => (Y₁ x, Y₂ x)) Z,
    shannonEntropy_pair_expansion μ Y₁ Z, shannonEntropy_pair_expansion μ Y₂ Z]
  unfold shannonEntropy
  linarith only [hsum]

/-- Measure-preserving invariance of Shannon entropy: `H_μ(Y ∘ T) = H_μ(Y)`. -/
theorem shannonEntropy_comp_measurePreserving {X Y α : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype α] {μ : Measure X} {ν : Measure Y} {T : X → Y}
    (hT : MeasurePreserving T μ ν) (f : Y → α) (hf : ∀ a : α, MeasurableSet (f ⁻¹' {a})) :
    shannonEntropy μ (f ∘ T) = shannonEntropy ν f := by
  unfold shannonEntropy
  refine Finset.sum_congr rfl ?_
  intro a _
  have he : μ (T ⁻¹' (f ⁻¹' {a})) = ν (f ⁻¹' {a}) := by
    rw [← hT.map_eq, Measure.map_apply hT.measurable (hf a)]
  exact congrArg (fun v : ENNReal => Real.negMulLog v.toReal) he

private lemma uniform_entropy_average {ι α : Type*} [Fintype α]
    (s : Finset ι) (hs : s.Nonempty) (p : ι → α → ℝ)
    (hp : ∀ i ∈ s, ∀ a, 0 ≤ p i a) :
    (∑ i ∈ s, weightEntropy (p i)) ≤
      (s.card : ℝ) * weightEntropy (fun a => (s.card : ℝ)⁻¹ * ∑ i ∈ s, p i a) := by
  have hn : 0 < (s.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hs
  have hw : (∑ _i ∈ s, (s.card : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  have h := weightEntropy_convex_comb_ge
    (s := s) (w := fun _ => (s.card : ℝ)⁻¹) (p := p)
    (fun _ _ => (inv_pos.mpr hn).le) hw hp
  simp only [← Finset.mul_sum] at h
  calc
    _ = (s.card : ℝ) * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, weightEntropy (p i)) := by
      rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h hn.le

private lemma finite_dirac_sum {X : Type*} [MeasurableSpace X]
    (P : Finset X) (s : Set X) (hs : MeasurableSet s) :
    (∑ x ∈ P, Measure.dirac x) s =
      ∑ x ∈ P, s.indicator (fun _ => (1 : ENNReal)) x := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_apply, ih,
      Measure.dirac_apply' a hs]
    rfl

private lemma uniform_measure_on_finset {X : Type*} [MeasurableSpace X] [Fintype X]
    (P : Finset X) (hP : P.Nonempty) (hd : ∀ s : Set X, MeasurableSet s) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧
      shannonEntropy μ id = Real.log (P.card : ℝ) ∧
      ∀ s : Set X, (μ s).toReal =
        (P.card : ℝ)⁻¹ * ∑ x ∈ P, s.indicator (fun _ => (1 : ℝ)) x := by
  classical
  let μ : Measure X := (P.card : ENNReal)⁻¹ • ∑ x ∈ P, Measure.dirac x
  have hcard : P.card ≠ 0 := (Finset.card_pos.mpr hP).ne'
  have hnr : (P.card : ℝ) ≠ 0 := by exact_mod_cast hcard
  have hne : (P.card : ENNReal) ≠ 0 := by exact_mod_cast hcard
  have hcount : (∑ x ∈ P, Measure.dirac x) Set.univ = (P.card : ENNReal) := by
    rw [finite_dirac_sum P Set.univ (hd Set.univ)]
    simp
  have hprob : IsProbabilityMeasure μ := by
    constructor
    dsimp only [μ]
    rw [Measure.smul_apply, smul_eq_mul, hcount]
    exact ENNReal.inv_mul_cancel hne (by simp)
  have hm (s : Set X) : (μ s).toReal =
      (P.card : ℝ)⁻¹ * ∑ x ∈ P, s.indicator (fun _ => (1 : ℝ)) x := by
    dsimp only [μ]
    rw [Measure.smul_apply, smul_eq_mul, finite_dirac_sum P s (hd s),
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp [Set.indicator, ← Finset.sum_filter]
  refine ⟨μ, hprob, ?_, hm⟩
  have hpoint (x : X) :
      (μ (id ⁻¹' {x})).toReal = if x ∈ P then (P.card : ℝ)⁻¹ else 0 := by
    rw [hm]
    by_cases hx : x ∈ P <;> simp [Set.indicator, hx]
  unfold shannonEntropy
  calc
    _ = ∑ x : X, if x ∈ P then Real.negMulLog ((P.card : ℝ)⁻¹) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [hpoint]
      by_cases hx : x ∈ P <;> simp [hx, negMulLog_eq_mul_neg_log]
    _ = Real.log (P.card : ℝ) := by
      rw [← Finset.sum_filter]
      have he : (Finset.univ.filter (fun x => x ∈ P)) = P := by
        ext x
        simp
      rw [he, Finset.sum_const, nsmul_eq_mul, negMulLog_eq_mul_neg_log,
        Real.log_inv, neg_neg, ← mul_assoc, mul_inv_cancel₀ hnr, one_mul]

private lemma entropy_of_factor {X A B : Type*} [MeasurableSpace X]
    [Fintype A] [Fintype B] [Nonempty B]
    (μ : Measure X) [IsProbabilityMeasure μ] (hd : ∀ s : Set X, MeasurableSet s)
    (U : X → A) (V : X → B)
    (h : ∀ x y, U x = U y → V x = V y) :
    shannonEntropy μ V ≤ shannonEntropy μ U := by
  classical
  let f : A → B := fun a =>
    if ha : ∃ x, U x = a then V ha.choose else Classical.choice (inferInstance : Nonempty B)
  have hf : f ∘ U = V := by
    funext x
    have hx : ∃ y, U y = U x := ⟨x, rfl⟩
    simp only [Function.comp_apply, f, dif_pos hx]
    exact h _ _ hx.choose_spec
  have he := shannonEntropy_comp_le μ U (fun _ => hd _) f
  rw [hf] at he
  exact he

private lemma bit_card : Fintype.card Bit = 2 := by
  let e : Bit ≃ ZMod 2 :=
    ⟨Bit.val, fun x => ⟨x⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, ZMod.card]

private def readSites {I : Type*} [DecidableEq I] (F S : Finset I)
    (p : F → Bit) : S → Bit :=
  fun i => if h : i.1 ∈ F then p ⟨i.1, h⟩ else 0

private lemma readSites_self {I : Type*} [DecidableEq I] (F : Finset I) :
    readSites F F = (id : (F → Bit) → (F → Bit)) := by
  funext p i
  simp [readSites, i.property]

private lemma entropy_disjoint_cover {I J A : Type*} [DecidableEq I] [Fintype A]
    (F : Finset I) [MeasurableSpace (F → Bit)]
    (μ : Measure (F → Bit)) [IsProbabilityMeasure μ]
    (hd : ∀ s : Set (F → Bit), MeasurableSet s)
    (T : J → Finset I) (Y : J → (F → Bit) → A)
    (S : Finset I) (G : Finset J)
    (hsub : ∀ o ∈ G, T o ⊆ S)
    (hdis : ∀ o ∈ G, ∀ o' ∈ G, o ≠ o' → Disjoint (T o) (T o'))
    (hread : ∀ o ∈ G, ∀ p q, Y o p = Y o q →
      ∀ i : F, i.1 ∈ T o → p i = q i) :
    shannonEntropy μ (readSites F S) - (S.card : ℝ) * Real.log 2 ≤
      ∑ o ∈ G, (shannonEntropy μ (Y o) - ((T o).card : ℝ) * Real.log 2) := by
  classical
  induction G using Finset.induction_on generalizing S with
  | empty =>
    letI : Nonempty (S → Bit) := ⟨fun _ => 0⟩
    have h := shannonEntropy_le_log_card μ (readSites F S) (fun _ => hd _)
    rw [Fintype.card_fun, Fintype.card_coe, bit_card, Nat.cast_pow,
      Real.log_pow] at h
    rw [Finset.sum_empty, sub_nonpos]
    simpa using h
  | @insert o G ho ih =>
    have ho' : o ∈ insert o G := Finset.mem_insert_self _ _
    have hto : T o ⊆ S := hsub o ho'
    have hsub' : ∀ j ∈ G, T j ⊆ S \ T o := by
      intro j hj i hi
      have hj' : j ∈ insert o G := Finset.mem_insert_of_mem hj
      have hjo : j ≠ o := by
        intro he
        exact ho (he ▸ hj)
      refine Finset.mem_sdiff.mpr ⟨hsub j hj' hi, ?_⟩
      intro hio
      exact Finset.disjoint_left.mp (hdis j hj' o ho' hjo) hi hio
    have hdis' : ∀ j ∈ G, ∀ l ∈ G, j ≠ l → Disjoint (T j) (T l) := by
      intro j hj l hl hne
      exact hdis j (Finset.mem_insert_of_mem hj) l (Finset.mem_insert_of_mem hl) hne
    have hread' : ∀ j ∈ G, ∀ p q, Y j p = Y j q →
        ∀ i : F, i.1 ∈ T j → p i = q i := by
      intro j hj
      exact hread j (Finset.mem_insert_of_mem hj)
    have hi := ih (S \ T o) hsub' hdis' hread'
    have hc : ((S \ T o).card : ℝ) = (S.card : ℝ) - ((T o).card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hto, Nat.cast_sub (Finset.card_le_card hto)]
    rw [hc] at hi
    letI : Nonempty (S → Bit) := ⟨fun _ => 0⟩
    have hf : shannonEntropy μ (readSites F S) ≤
        shannonEntropy μ (fun p => (Y o p, readSites F (S \ T o) p)) := by
      apply entropy_of_factor μ hd
      intro p q hpq
      have h₁ : Y o p = Y o q := congrArg Prod.fst hpq
      have h₂ : readSites F (S \ T o) p = readSites F (S \ T o) q :=
        congrArg Prod.snd hpq
      funext i
      by_cases hit : i.1 ∈ T o
      · by_cases hif : i.1 ∈ F
        · simp only [readSites, dif_pos hif]
          exact hread o ho' p q h₁ ⟨i.1, hif⟩ hit
        · simp [readSites, hif]
      · exact congrFun h₂ ⟨i.1, Finset.mem_sdiff.mpr ⟨i.property, hit⟩⟩
    have hp := shannonEntropy_pair_le_add μ (Y o) (readSites F (S \ T o))
      (fun _ => hd _) (fun _ => hd _)
    rw [Finset.sum_insert ho]
    linarith only [hi, hf, hp]

private lemma latticeCube_mem_iff {k n : ℕ} (z : Lat k) :
    z ∈ latticeCube k n ↔ ∀ j : Fin k, 0 ≤ z j ∧ z j < (n : ℤ) := by
  unfold latticeCube
  rw [Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩ j
    have hj := Finset.mem_range.mp (Fintype.mem_piFinset.mp hu j)
    dsimp
    omega
  · intro h
    refine ⟨fun j => (z j).toNat, ?_, ?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro j
      apply Finset.mem_range.mpr
      have hj := h j
      omega
    · funext j
      exact Int.toNat_of_nonneg (h j).1

private lemma latticeCube_card (k n : ℕ) :
    (latticeCube k n).card = n ^ k := by
  unfold latticeCube
  have hinj : Function.Injective (fun u : Fin k → ℕ => fun j => (u j : ℤ)) := by
    intro u v h
    funext j
    have hj : (u j : ℤ) = (v j : ℤ) := congrFun h j
    exact_mod_cast hj
  rw [Finset.card_image_of_injective _ hinj]
  simp [Fintype.card_piFinset]

private def cubeResidue {k : ℕ} (b : ℕ) (o : Lat k) : Lat k :=
  fun j => o j % (b : ℤ)

private lemma cubeResidue_mem {k b : ℕ} (hb : 1 ≤ b) (o : Lat k) :
    cubeResidue b o ∈ latticeCube k b := by
  apply (latticeCube_mem_iff _).mpr
  intro j
  have hb' : 0 < (b : ℤ) := by omega
  exact ⟨Int.emod_nonneg _ hb'.ne', Int.emod_lt_of_pos _ hb'⟩

private lemma cube_translate_subset {k L b : ℕ} (hbL : b ≤ L)
    (o : Lat k) (ho : o ∈ latticeCube k (L - b + 1)) :
    (latticeCube k b).image (fun v => v + o) ⊆ latticeCube k L := by
  intro z hz
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
  apply (latticeCube_mem_iff _).mpr
  intro j
  have hvj := (latticeCube_mem_iff _).mp hv j
  have hoj := (latticeCube_mem_iff _).mp ho j
  change 0 ≤ v j + o j ∧ v j + o j < (L : ℤ)
  omega

private lemma cube_translates_disjoint {k b : ℕ} (o o' : Lat k)
    (he : cubeResidue b o = cubeResidue b o') (hne : o ≠ o') :
    Disjoint ((latticeCube k b).image (fun v => v + o))
      ((latticeCube k b).image (fun v => v + o')) := by
  refine Finset.disjoint_left.mpr ?_
  intro z hz hz'
  obtain ⟨u, hu, hu'⟩ := Finset.mem_image.mp hz
  obtain ⟨v, hv, hv'⟩ := Finset.mem_image.mp hz'
  have huv : u + o = v + o' := hu'.trans hv'.symm
  have heq : u = v := by
    funext j
    have huj := (latticeCube_mem_iff _).mp hu j
    have hvj := (latticeCube_mem_iff _).mp hv j
    have hr : o j % (b : ℤ) = o' j % (b : ℤ) := congrFun he j
    have hadd : u j + o j = v j + o' j := congrFun huv j
    have hmod :
        (u j + o j - o j) % (b : ℤ) = (v j + o' j - o' j) % (b : ℤ) := by
      calc
        _ = ((u j + o j) % (b : ℤ) - o j % (b : ℤ)) % (b : ℤ) :=
          Int.sub_emod _ _ _
        _ = ((v j + o' j) % (b : ℤ) - o' j % (b : ℤ)) % (b : ℤ) := by
          rw [hadd, hr]
        _ = _ := (Int.sub_emod _ _ _).symm
    simpa [Int.emod_eq_of_lt huj.1 huj.2, Int.emod_eq_of_lt hvj.1 hvj.2] using hmod
  rw [heq] at huv
  exact hne (add_left_cancel huv)

private lemma sum_partition_by_value {I J : Type*} [DecidableEq J]
    (s : Finset I) (t : Finset J) (f : I → J) (a : I → ℝ)
    (hf : ∀ i ∈ s, f i ∈ t) :
    (∑ j ∈ t, ∑ i ∈ s.filter (fun i => f i = j), a i) = ∑ i ∈ s, a i := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i hi
  simp [hf i hi]

private lemma entropy_one_offset {k L b : ℕ} (hbL : b ≤ L)
    [MeasurableSpace (latticeCube k L → Bit)]
    (μ : Measure (latticeCube k L → Bit)) [IsProbabilityMeasure μ]
    (hd : ∀ s : Set (latticeCube k L → Bit), MeasurableSet s)
    (Y : Lat k → (latticeCube k L → Bit) → (latticeCube k b → Bit))
    (hY : ∀ o p (v : latticeCube k b) (h : v.1 + o ∈ latticeCube k L),
      Y o p v = p ⟨v.1 + o, h⟩)
    (r : Lat k) :
    shannonEntropy μ id - (L : ℝ) ^ k * Real.log 2 ≤
      ∑ o ∈ (latticeCube k (L - b + 1)).filter (fun o => cubeResidue b o = r),
        (shannonEntropy μ (Y o) - (b : ℝ) ^ k * Real.log 2) := by
  classical
  let G := (latticeCube k (L - b + 1)).filter (fun o => cubeResidue b o = r)
  let T : Lat k → Finset (Lat k) :=
    fun o => (latticeCube k b).image (fun v => v + o)
  have hsub : ∀ o ∈ G, T o ⊆ latticeCube k L := by
    intro o ho
    exact cube_translate_subset hbL o (Finset.mem_filter.mp ho).1
  have hdis : ∀ o ∈ G, ∀ o' ∈ G, o ≠ o' → Disjoint (T o) (T o') := by
    intro o ho o' ho' hne
    exact cube_translates_disjoint o o'
      ((Finset.mem_filter.mp ho).2.trans (Finset.mem_filter.mp ho').2.symm) hne
  have hread : ∀ o ∈ G, ∀ p q, Y o p = Y o q →
      ∀ i : latticeCube k L, i.1 ∈ T o → p i = q i := by
    intro o _ p q hpq i hi
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hi
    have hin : v + o ∈ latticeCube k L := he.symm ▸ i.property
    have hx := congrFun hpq ⟨v, hv⟩
    rw [hY o p ⟨v, hv⟩ hin, hY o q ⟨v, hv⟩ hin] at hx
    have hei : (⟨v + o, hin⟩ : latticeCube k L) = i := Subtype.ext he
    change p ⟨v + o, hin⟩ = q ⟨v + o, hin⟩ at hx
    rw [hei] at hx
    exact hx
  have hcard (o : Lat k) : ((T o).card : ℝ) = (b : ℝ) ^ k := by
    have hinj : Function.Injective (fun v : Lat k => v + o) := by
      intro u v h
      exact add_right_cancel h
    dsimp only [T]
    rw [Finset.card_image_of_injective _ hinj, latticeCube_card, Nat.cast_pow]
  have h := entropy_disjoint_cover (latticeCube k L) μ hd T Y
    (latticeCube k L) G hsub hdis hread
  rw [readSites_self, latticeCube_card, Nat.cast_pow] at h
  simpa only [hcard, G] using h

/-- Tiling entropy bound for subshift cube patterns (end of Section 5, Theorem 5.1). -/
theorem topoEntropy_tiling_bound {k L b : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) (hbL : b ≤ L)
    (P : Finset (latticeCube k L → Bit)) (hP : P.Nonempty) :
    let origins : Finset (Lat k) := latticeCube k (L - b + 1)
    let subblock : Lat k → (latticeCube k L → Bit) → (latticeCube k b → Bit) :=
      fun o pat g =>
        if h : g.1 + o ∈ latticeCube k L then pat ⟨g.1 + o, h⟩ else 0
    let avgLaw : (latticeCube k b → Bit) → ℝ :=
      fun q =>
        ((P.card * origins.card : ℕ) : ℝ)⁻¹ *
          ∑ pat ∈ P, ((origins.filter fun o => subblock o pat = q).card : ℝ)
    Real.log (P.card : ℝ) ≤
      (((L - b + 1 : ℕ) : ℝ) ^ k / ((b : ℝ) ^ k)) * weightEntropy avgLaw +
        (((L : ℝ) ^ k - ((L - b + 1 : ℕ) : ℝ) ^ k)) * Real.log 2 := by
  classical
  intro origins subblock avgLaw
  letI : MeasurableSpace (latticeCube k L → Bit) := ⊤
  have hd : ∀ s : Set (latticeCube k L → Bit), MeasurableSet s := by
    intro s
    trivial
  obtain ⟨μ, hprob, hid, hm⟩ := uniform_measure_on_finset P hP hd
  letI : IsProbabilityMeasure μ := hprob
  have hsubblock : ∀ o p (v : latticeCube k b) (h : v.1 + o ∈ latticeCube k L),
      subblock o p v = p ⟨v.1 + o, h⟩ := by
    intro o p v h
    simp [subblock, h]
  have horigCard : (origins.card : ℝ) = ((L - b + 1 : ℕ) : ℝ) ^ k := by
    simp only [origins, latticeCube_card, Nat.cast_pow]
  have horig : origins.Nonempty := by
    apply Finset.card_pos.mp
    change 0 < (latticeCube k (L - b + 1)).card
    rw [latticeCube_card]
    exact pow_pos (Nat.succ_pos _) _
  let law : Lat k → (latticeCube k b → Bit) → ℝ :=
    fun o q => (μ ((subblock o) ⁻¹' {q})).toReal
  have havgLaw :
      avgLaw = fun q => (origins.card : ℝ)⁻¹ * ∑ o ∈ origins, law o q := by
    funext q
    have hpat (pat : latticeCube k L → Bit) :
        ((origins.filter (fun o => subblock o pat = q)).card : ℝ) =
          ∑ o ∈ origins, ((subblock o) ⁻¹' {q}).indicator (fun _ => (1 : ℝ)) pat := by
      calc
        _ = ∑ o ∈ origins, if subblock o pat = q then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter]
          simp
        _ = _ := by
          refine Finset.sum_congr rfl ?_
          intro o _
          by_cases h : subblock o pat = q <;> simp [Set.indicator, h]
    simp only [avgLaw, law, hpat, hm, Nat.cast_mul, mul_inv_rev]
    rw [Finset.sum_comm, ← Finset.mul_sum, mul_assoc]
  have havg := uniform_entropy_average origins horig law
    (fun _ _ _ => ENNReal.toReal_nonneg)
  rw [← havgLaw, horigCard] at havg
  change (∑ o ∈ origins, shannonEntropy μ (subblock o)) ≤
    ((L - b + 1 : ℕ) : ℝ) ^ k * weightEntropy avgLaw at havg
  have hsum :
      (∑ _r ∈ latticeCube k b,
        (shannonEntropy μ id - (L : ℝ) ^ k * Real.log 2)) ≤
      ∑ r ∈ latticeCube k b,
        ∑ o ∈ origins.filter (fun o => cubeResidue b o = r),
          (shannonEntropy μ (subblock o) - (b : ℝ) ^ k * Real.log 2) := by
    refine Finset.sum_le_sum ?_
    intro r _
    exact entropy_one_offset hbL μ hd subblock hsubblock r
  have hpartition := sum_partition_by_value origins (latticeCube k b)
    (cubeResidue b)
    (fun o => shannonEntropy μ (subblock o) - (b : ℝ) ^ k * Real.log 2)
    (fun o _ => cubeResidue_mem hb o)
  rw [hpartition, Finset.sum_const, nsmul_eq_mul, latticeCube_card, Nat.cast_pow,
    hid, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, horigCard] at hsum
  have hb' : 0 < (b : ℝ) := by
    exact_mod_cast (show 0 < b by omega)
  have hbk : 0 < (b : ℝ) ^ k := pow_pos hb' _
  have hcancel :
      (b : ℝ) ^ k * (((L - b + 1 : ℕ) : ℝ) ^ k / (b : ℝ) ^ k) =
        ((L - b + 1 : ℕ) : ℝ) ^ k := by
    rw [div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hbk.ne', mul_one]
  apply le_of_mul_le_mul_left _ hbk
  rw [mul_add, ← mul_assoc, hcancel]
  linarith only [hsum, havg]

end SimplexParity
end
