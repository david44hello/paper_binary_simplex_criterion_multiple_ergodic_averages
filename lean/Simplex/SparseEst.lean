-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.NoisySigns
public import Simplex.IrrationalHeight
public import Simplex.RankAndDigits
public import Simplex.CarryEncode
public import Simplex.CondEntropy
public import Mathlib.Probability.Martingale.Convergence

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory Finset BigOperators
namespace SimplexParity
namespace SparseEstImpl

/-- Floor set `B_p(r) = {⌊(s + r) / q⌋ : s ∈ F_p}` used in Section 4 (Theorem 4.1). -/
def floorDigitSet {k : ℕ} (q : ℕ) (r : Lat k) (D : ℕ → Finset (Lat k)) (p : ℕ) : Finset (Lat k) :=
  (digitSumSet D p).image (fun s i => (s i + r i) / (q : ℤ))

private lemma sp_bitSign_measurable : Measurable bitSign := by
  exact measurable_of_countable bitSign

private lemma sp_bitSign_bound (b : Bit) : |bitSign b| ≤ 1 := by
  unfold bitSign
  split <;> simp

private lemma sp_sign_measurable {X : Type*} [MeasurableSpace X]
    {h : X → ℝ} (hh : Measurable h) :
    Measurable (fun x => if 0 ≤ h x then (0 : Bit) else 1) := by
  exact Measurable.ite (measurableSet_le measurable_const hh)
    measurable_const measurable_const

private lemma sp_pow_measurable {X : Type*} [MeasurableSpace X]
    (e : X ≃ᵐ X) (n : ℤ) :
    Measurable (fun x => ((e : Equiv.Perm X) ^ n) x) := by
  have aux : ∀ (u : Equiv.Perm X), Measurable u →
      ∀ m : ℕ, Measurable (fun x => (u ^ m) x) := by
    intro u hu m
    induction m with
    | zero =>
      rw [pow_zero]
      exact measurable_id
    | succ m ih =>
      rw [pow_succ]
      exact ih.comp hu
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_coe, zpow_natCast]
    exact aux _ e.measurable m
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow]
    exact aux _ e.symm.measurable (m + 1)

private lemma sp_act_measurable {k : ℕ} (sys : CommSystem k) (g : Lat k) :
    Measurable (actZ sys.S g) := by
  have aux : ∀ L : List (Fin k),
      Measurable (fun x : sys.X =>
        L.foldl (fun y j => ((sys.S j : Equiv.Perm sys.X) ^ (g j)) y) x) := by
    intro L
    induction L with
    | nil => exact measurable_id
    | cons j L ih =>
      exact ih.comp (sp_pow_measurable (sys.S j) (g j))
  exact aux (List.finRange k)

private lemma sp_pi_fibers {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {A : ι → Type*} (Y : ∀ j, X → A j)
    (hY : ∀ j a, MeasurableSet ((Y j) ⁻¹' {a})) :
    ∀ a : ∀ j, A j, MeasurableSet ((fun x j => Y j x) ⁻¹' {a}) := by
  intro a
  have he :
      (fun x j => Y j x) ⁻¹' {a} = ⋂ j, (Y j) ⁻¹' {a j} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
    exact funext_iff
  rw [he]
  exact MeasurableSet.iInter fun j => hY j (a j)

private lemma sp_pair_fibers {X A B : Type*} [MeasurableSpace X]
    (Y : X → A) (Z : X → B)
    (hY : ∀ a, MeasurableSet (Y ⁻¹' {a}))
    (hZ : ∀ b, MeasurableSet (Z ⁻¹' {b})) :
    ∀ c, MeasurableSet ((fun x => (Y x, Z x)) ⁻¹' {c}) := by
  rintro ⟨a, b⟩
  have he :
      (fun x => (Y x, Z x)) ⁻¹' {(a, b)} =
        Y ⁻¹' {a} ∩ Z ⁻¹' {b} := by
    ext x
    simp
  rw [he]
  exact (hY a).inter (hZ b)

private lemma sp_join_fibers {k : ℕ} (sys : CommSystem k)
    {A : Type*} (a : sys.X → A)
    (ha : ∀ y, MeasurableSet (a ⁻¹' {y}))
    (B : Finset (Lat k)) :
    ∀ b, MeasurableSet ((joinObs sys.S B a) ⁻¹' {b}) := by
  apply sp_pi_fibers (fun g : B => fun x => a (actZ sys.S g.1 x))
  intro g y
  exact (sp_act_measurable sys g.1) (ha y)

private lemma sp_entropy_factor {X A B : Type*} [MeasurableSpace X]
    [Fintype A] [Fintype B] [Nonempty B]
    (μ : Measure X) [IsProbabilityMeasure μ] (U : X → A) (V : X → B)
    (hU : ∀ a, MeasurableSet (U ⁻¹' {a}))
    (hf : ∀ x y, U x = U y → V x = V y) :
    shannonEntropy μ V ≤ shannonEntropy μ U := by
  classical
  let g : A → B := fun a =>
    if h : ∃ x, U x = a then V (Classical.choose h)
    else Classical.arbitrary B
  have he : g ∘ U = V := by
    funext x
    have hx : ∃ y, U y = U x := ⟨x, rfl⟩
    simp only [Function.comp_apply, g, dif_pos hx]
    exact hf _ _ (Classical.choose_spec hx)
  rw [← he]
  exact shannonEntropy_comp_le μ U hU g

private lemma sp_pi_entropy_le {X ι : Type*} [MeasurableSpace X]
    [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ j, Fintype (A j)]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (Y : ∀ j, X → A j) (d : ∀ j, A j)
    (hY : ∀ j a, MeasurableSet ((Y j) ⁻¹' {a})) :
    shannonEntropy μ (fun x j => Y j x) ≤
      ∑ j, shannonEntropy μ (Y j) := by
  classical
  letI : Nonempty (∀ j, A j) := ⟨d⟩
  let U : Finset ι → X → ∀ j, A j :=
    fun s x j => if j ∈ s then Y j x else d j
  have hU : ∀ s a, MeasurableSet ((U s) ⁻¹' {a}) := by
    intro s
    apply sp_pi_fibers (fun j x => if j ∈ s then Y j x else d j)
    intro j a
    by_cases hj : j ∈ s
    · simpa only [if_pos hj] using hY j a
    · simp only [if_neg hj]
      by_cases he : d j = a
      · simp [Set.preimage, he]
      · simp [Set.preimage, he]
  have aux : ∀ s : Finset ι,
      shannonEntropy μ (U s) ≤ ∑ j ∈ s, shannonEntropy μ (Y j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      let V : X → Unit := fun _ => ()
      have hV : ∀ a, MeasurableSet (V ⁻¹' {a}) := by
        rintro ⟨⟩
        simp [V]
      have h₀ := sp_entropy_factor μ V (U ∅) hV (by
        intro x y _
        funext j
        simp [U])
      have h₁ := shannonEntropy_le_log_card μ V hV
      simpa using h₀.trans h₁
    | @insert i s hi ih =>
      have hf : ∀ x y, (Y i x, U s x) = (Y i y, U s y) →
          U (insert i s) x = U (insert i s) y := by
        intro x y hxy
        have h₁ := congrArg Prod.fst hxy
        have h₂ := congrArg Prod.snd hxy
        change Y i x = Y i y at h₁
        change U s x = U s y at h₂
        funext j
        by_cases hji : j = i
        · subst j
          simp [U, h₁]
        · simpa [U, hji] using congrFun h₂ j
      calc
        shannonEntropy μ (U (insert i s)) ≤
            shannonEntropy μ (fun x => (Y i x, U s x)) :=
          sp_entropy_factor μ _ _ (sp_pair_fibers _ _ (hY i) (hU s)) hf
        _ ≤ shannonEntropy μ (Y i) + shannonEntropy μ (U s) :=
          shannonEntropy_pair_le_add μ _ _ (hY i) (hU s)
        _ ≤ shannonEntropy μ (Y i) + ∑ j ∈ s, shannonEntropy μ (Y j) :=
          add_le_add_right ih _
        _ = ∑ j ∈ insert i s, shannonEntropy μ (Y j) := by
          rw [Finset.sum_insert hi]
  simpa [U] using aux Finset.univ

private lemma sp_floor_card_le {k : ℕ} (q : ℕ) (r : Lat k)
    (D : ℕ → Finset (Lat k)) (p : ℕ) :
    (floorDigitSet q r D p).card ≤ (digitSumSet D p).card := by
  exact Finset.card_image_le

private lemma sp_floor_translate {k : ℕ} {q : ℕ} (hq : 1 ≤ q)
    (r s g : Lat k) (D : ℕ → Finset (Lat k)) (p : ℕ)
    (ht : s + (q : ℤ) • g ∈ digitSumSet D p) :
    (fun j => (s j + r j) / (q : ℤ) + g j) ∈ floorDigitSet q r D p := by
  apply Finset.mem_image.mpr
  refine ⟨s + (q : ℤ) • g, ht, ?_⟩
  funext j
  have hq' : (q : ℤ) ≠ 0 := by omega
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show s j + (q : ℤ) * g j + r j =
      s j + r j + (q : ℤ) * g j by ring]
  exact Int.add_mul_ediv_left _ _ hq'

private lemma sp_digits_two {k : ℕ} (hk : 1 ≤ k)
    {D : ℕ → Finset (Lat k)} (hD : AdmissibleDigits k D) (n : ℕ) :
    2 ≤ (D n).card := by
  let i : Fin k := ⟨0, hk⟩
  obtain ⟨u, hu, v, hv, c, hc, he⟩ :=
    hD.2.1 n 0 i.succ (Fin.succ_pos i)
  have huv : u ≠ v := by
    intro huv
    subst v
    have h := congrFun he i
    simp [vertexVec, basisVec] at h
    exact hc (by simpa [eq_comm] using h)
  have hsub : ({u, v} : Finset (Lat k)) ⊆ D n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hu
    · exact hv
  simpa [huv] using Finset.card_le_card hsub

private lemma sp_digits_card_lower {k : ℕ} (hk : 1 ≤ k)
    {D : ℕ → Finset (Lat k)} (hD : AdmissibleDigits k D) (p : ℕ) :
    2 ^ p ≤ (digitSumSet D p).card := by
  classical
  unfold digitSumSet
  rw [Finset.card_image_of_injOn (hD.2.2.1 p)]
  rw [Fintype.card_piFinset]
  calc
    2 ^ p = ∏ _j : Fin p, (2 : ℕ) := by simp
    _ ≤ ∏ j : Fin p, (D j.val).card := by
      exact Finset.prod_le_prod (fun j _ => sp_digits_two hk hD j.val)

private lemma sp_digits_card_tendsto {k : ℕ} (hk : 1 ≤ k)
    {D : ℕ → Finset (Lat k)} (hD : AdmissibleDigits k D) :
    Tendsto (fun p => ((digitSumSet D p).card : ℝ)) atTop atTop := by
  have hp : Tendsto (fun p : ℕ => (2 : ℝ) ^ p) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  apply tendsto_atTop_mono _ hp
  intro p
  exact_mod_cast sp_digits_card_lower hk hD p

abbrev SPDigitSpace {k : ℕ} (D : ℕ → Finset (Lat k)) :=
  (j : ℕ) → D j

def sp_digit_measure {k : ℕ} (D : ℕ → Finset (Lat k)) :
    Measure (SPDigitSpace D) :=
  Measure.infinitePi (fun j =>
    ((Fintype.card (D j) : ENNReal)⁻¹) •
      (Measure.count : Measure (D j)))

def sp_height {k : ℕ} (α : Fin k → ℝ) (g : Lat k) : ℝ :=
  ∑ j : Fin k, α j * (g j : ℝ)

def sp_prefix {k : ℕ} {D : ℕ → Finset (Lat k)}
    (ω : SPDigitSpace D) (p : ℕ) : Lat k :=
  ∑ j : Fin p, (ω j.val).val

def sp_offset {k : ℕ} {D : ℕ → Finset (Lat k)}
    (q : ℕ) (ω : SPDigitSpace D) (p : ℕ) (g : Lat k) : Prop :=
  sp_prefix ω p + (q : ℤ) • g ∈ digitSumSet D p

private lemma sp_prefix_mem {k : ℕ} {D : ℕ → Finset (Lat k)}
    (ω : SPDigitSpace D) (p : ℕ) :
    sp_prefix ω p ∈ digitSumSet D p := by
  apply Finset.mem_image.mpr
  refine ⟨fun j : Fin p => (ω j.val).val, ?_, rfl⟩
  exact Fintype.mem_piFinset.mpr fun j => (ω j.val).property

private lemma sp_offset_site {k : ℕ} {D : ℕ → Finset (Lat k)}
    {q : ℕ} (hq : 1 ≤ q) (r : Lat k)
    (ω : SPDigitSpace D) (p : ℕ) (g : Lat k)
    (hg : sp_offset q ω p g) :
    (fun j => (sp_prefix ω p j + r j) / (q : ℤ) + g j) ∈
      floorDigitSet q r D p := by
  exact sp_floor_translate hq r (sp_prefix ω p) g D p hg

def sp_past {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ) (q : ℕ)
    (D : ℕ → Finset (Lat k)) :
    MeasurableSpace (SPDigitSpace D × (sys.X × NoiseSpace k)) := by
  classical
  exact MeasurableSpace.comap Prod.fst
      (inferInstance : MeasurableSpace (SPDigitSpace D)) ⊔
    ⨆ p : ℕ, ⨆ g : Lat k,
      MeasurableSpace.comap
        (fun z : SPDigitSpace D × (sys.X × NoiseSpace k) =>
          if sp_offset q z.1 p g ∧ sp_height α g < 0 then
            noisyBit sys.S c h g z.2
          else 0) ⊤

def sp_extended {k : ℕ} (sys : CommSystem k)
    (D : ℕ → Finset (Lat k)) :
    Measure (SPDigitSpace D × (sys.X × NoiseSpace k)) :=
  (sp_digit_measure D).prod (sys.μ.prod (noiseMeasure k))

def sp_lift {k : ℕ} (sys : CommSystem k)
    (D : ℕ → Finset (Lat k)) (h : sys.X → ℝ) :
    SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ :=
  fun z => h z.2.1

def sp_predictor {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ) (q : ℕ)
    (D : ℕ → Finset (Lat k)) :
    SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ :=
  (sp_extended sys D)[sp_lift sys D h | sp_past sys h c α q D]

def sp_origin {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (D : ℕ → Finset (Lat k)) :
    SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ :=
  fun z => bitSign (noisyBit sys.S c h 0 z.2)

def sp_residual {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ) (q : ℕ)
    (D : ℕ → Finset (Lat k)) : sys.X × NoiseSpace k → ℝ :=
  fun x => ∫ ω,
    sp_origin sys h c D (ω, x) -
      max (-1 : ℝ) (min 1
        ((sp_extended sys D)[sp_origin sys h c D | sp_past sys h c α q D] (ω, x)))
    ∂sp_digit_measure D

private lemma sp_unit_probability : IsProbabilityMeasure unitProb := by
  constructor
  unfold unitProb
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
  simp [Measure.restrict_apply, Real.volume_Icc]
  change volume (Set.Icc (0 : ℝ) 1 ∩ Set.Icc 0 1) = 1
  rw [Set.inter_self, Real.volume_Icc]
  norm_num

private lemma sp_noise_probability (k : ℕ) :
    IsProbabilityMeasure (noiseMeasure k) := by
  letI : IsProbabilityMeasure unitProb := sp_unit_probability
  unfold noiseMeasure
  infer_instance

private lemma sp_digit_probability {k : ℕ} (hk : 1 ≤ k)
    {D : ℕ → Finset (Lat k)} (hD : AdmissibleDigits k D) :
    IsProbabilityMeasure (sp_digit_measure D) := by
  haveI hprob (j : ℕ) : IsProbabilityMeasure
      (((Fintype.card (D j) : ENNReal)⁻¹) •
        (Measure.count : Measure (D j))) := by
    constructor
    have hn : Fintype.card (D j) ≠ 0 := by
      have h := sp_digits_two hk hD j
      simpa only [Fintype.card_coe] using
        (show (D j).card ≠ 0 by omega)
    have hn' : (Fintype.card (D j) : ENNReal) ≠ 0 := by
      exact_mod_cast hn
    rw [Measure.smul_apply, smul_eq_mul]
    simpa using ENNReal.inv_mul_cancel hn' (ENNReal.natCast_ne_top _)
  unfold sp_digit_measure
  infer_instance

private def sp_axis {k : ℕ} (i : Fin k) (n : ℤ) : Lat k :=
  fun j => if j = i then n else 0

private def sp_noise_shift {k : ℕ} (j : Fin k) :
    NoiseSpace k ≃ᵐ NoiseSpace k where
  toFun u g := u (g + sp_axis j 1)
  invFun u g := u (g - sp_axis j 1)
  left_inv u := by
    funext g
    simp
  right_inv u := by
    funext g
    simp
  measurable_toFun := by
    apply measurable_pi_iff.mpr
    intro g
    exact measurable_pi_apply (g + sp_axis j 1)
  measurable_invFun := by
    apply measurable_pi_iff.mpr
    intro g
    exact measurable_pi_apply (g - sp_axis j 1)

private lemma sp_noise_shift_comm {k : ℕ} (i j : Fin k)
    (u : NoiseSpace k) :
    sp_noise_shift i (sp_noise_shift j u) =
      sp_noise_shift j (sp_noise_shift i u) := by
  funext g
  change u (g + sp_axis i 1 + sp_axis j 1) =
    u (g + sp_axis j 1 + sp_axis i 1)
  rw [add_right_comm]

private lemma sp_noise_reindex {k : ℕ} (e : Equiv.Perm (Lat k)) :
    MeasurePreserving (fun u : NoiseSpace k => fun g => u (e g))
      (noiseMeasure k) (noiseMeasure k) := by
  classical
  letI : IsProbabilityMeasure unitProb := sp_unit_probability
  let T : NoiseSpace k → NoiseSpace k := fun u g => u (e g)
  have hT : Measurable T := by
    apply measurable_pi_iff.mpr
    intro g
    exact measurable_pi_apply (e g)
  refine ⟨hT, ?_⟩
  change (noiseMeasure k).map T = noiseMeasure k
  unfold noiseMeasure
  apply Measure.eq_infinitePi
  intro s t ht
  have he : T ⁻¹' (Set.pi (↑s : Set (Lat k)) t) =
      Set.pi (↑(s.image e) : Set (Lat k)) (fun g => t (e.symm g)) := by
    ext u
    constructor
    · intro hu g hg
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hg
      change u (e a) ∈ t (e.symm (e a))
      rw [e.symm_apply_apply]
      exact hu a ha
    · intro hu g hg
      have h := hu (e g) (Finset.mem_image_of_mem e hg)
      change u (e g) ∈ t (e.symm (e g)) at h
      rw [e.symm_apply_apply] at h
      exact h
  have ht' : ∀ g ∈ s, MeasurableSet (t g) := by
    intro g hg
    first
    | exact ht g hg
    | exact ht g
  have ht'' : ∀ g ∈ s.image e, MeasurableSet (t (e.symm g)) := by
    intro g hg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hg
    rw [e.symm_apply_apply]
    exact ht' a ha
  have hs : MeasurableSet (Set.pi (↑s : Set (Lat k)) t) :=
    MeasurableSet.pi s.countable_toSet ht'
  rw [Measure.map_apply hT hs, he,
    Measure.infinitePi_pi _ (s := s.image e)
      (t := fun g => t (e.symm g)) ht'',
    Finset.prod_image e.injective.injOn]
  apply Finset.prod_congr rfl
  intro j _
  change unitProb (t (e.symm (e j))) = unitProb (t j)
  rw [e.symm_apply_apply]

private lemma sp_noise_shift_mp {k : ℕ} (j : Fin k) :
    MeasurePreserving (sp_noise_shift j) (noiseMeasure k) (noiseMeasure k) := by
  let e : Equiv.Perm (Lat k) :=
    { toFun := fun g => g + sp_axis j 1
      invFun := fun g => g - sp_axis j 1
      left_inv := fun g => add_sub_cancel_right g _
      right_inv := fun g => sub_add_cancel g _ }
  exact sp_noise_reindex e

private lemma sp_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} {C : ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) :
    Integrable f μ := by
  apply Integrable.of_bound hf.aestronglyMeasurable C
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using hb x

private lemma sp_abs_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ} {C : ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂μ| ≤ C := by
  calc
    |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _x, C ∂μ :=
      integral_mono (sp_integrable hf hb).abs (integrable_const C) hb
    _ = C := by simp

private lemma sp_noisy_measurable {k : ℕ} (sys : CommSystem k)
    {h : sys.X → ℝ} (hh : Measurable h) (c : ℝ) (g : Lat k) :
    Measurable (noisyBit sys.S c h g) := by
  have hu : Measurable (fun z : sys.X × NoiseSpace k => (z.2 g).1) :=
    measurable_subtype_coe.comp
      ((measurable_pi_apply g).comp measurable_snd)
  have ht : Measurable realTanh :=
    realTanh_strictMono.monotone.measurable
  have hv : Measurable (fun z : sys.X × NoiseSpace k =>
      (1 + c * realTanh (h (actZ sys.S g z.1))) / 2) := by
    exact (measurable_const.add
      (measurable_const.mul
        (ht.comp (hh.comp ((sp_act_measurable sys g).comp measurable_fst))))).div_const _
  exact Measurable.ite (measurableSet_le hu hv)
    measurable_const measurable_const

private lemma sp_prefix_measurable {k : ℕ}
    (D : ℕ → Finset (Lat k)) (p : ℕ) :
    Measurable (fun ω : SPDigitSpace D => sp_prefix ω p) := by
  let U : SPDigitSpace D → ((j : Fin p) → D j.val) :=
    fun ω j => ω j.val
  have hU : Measurable U := by
    apply measurable_pi_iff.mpr
    intro j
    exact measurable_pi_apply j.val
  let F : ((j : Fin p) → D j.val) → Lat k :=
    fun u => ∑ j : Fin p, (u j).val
  exact (measurable_of_countable F).comp hU

private lemma sp_offset_measurable {k : ℕ}
    (D : ℕ → Finset (Lat k)) (q p : ℕ) (g : Lat k) :
    MeasurableSet {ω : SPDigitSpace D | sp_offset q ω p g} := by
  let A : Set (Lat k) := {t | t + (q : ℤ) • g ∈ digitSumSet D p}
  exact (sp_prefix_measurable D p) (Set.to_countable A).measurableSet

private lemma sp_past_le {k : ℕ} (sys : CommSystem k)
    {h : sys.X → ℝ} (hh : Measurable h)
    (c : ℝ) (α : Fin k → ℝ) (q : ℕ) (D : ℕ → Finset (Lat k)) :
    sp_past sys h c α q D ≤
      (inferInstance : MeasurableSpace
        (SPDigitSpace D × (sys.X × NoiseSpace k))) := by
  classical
  unfold sp_past
  apply sup_le
  · exact measurable_iff_comap_le.mp measurable_fst
  · refine iSup_le fun p => iSup_le fun g => ?_
    let A : Set (SPDigitSpace D × (sys.X × NoiseSpace k)) :=
      {z | sp_offset q z.1 p g ∧ sp_height α g < 0}
    have hA : MeasurableSet A := by
      by_cases hg : sp_height α g < 0
      · simp only [A, hg, and_true]
        change MeasurableSet (Prod.fst ⁻¹'
          {ω : SPDigitSpace D | sp_offset q ω p g})
        exact measurable_fst (sp_offset_measurable D q p g)
      · simp [A, hg]
    let Y : SPDigitSpace D × (sys.X × NoiseSpace k) → Bit :=
      fun z => if sp_offset q z.1 p g ∧ sp_height α g < 0 then
        noisyBit sys.S c h g z.2 else 0
    have hY : Measurable Y :=
      Measurable.ite hA
        ((sp_noisy_measurable sys hh c g).comp measurable_snd)
        measurable_const
    apply measurable_iff_comap_le.mp
    intro s _
    exact hY (Set.to_countable s).measurableSet

private def sp_W {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ) (q : ℕ)
    (D : ℕ → Finset (Lat k)) :
    SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ :=
  fun z => sp_origin sys h c D z -
    max (-1 : ℝ) (min 1
      ((sp_extended sys D)[sp_origin sys h c D |
        sp_past sys h c α q D] z))

private lemma sp_W_bound {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ) (q : ℕ)
    (D : ℕ → Finset (Lat k))
    (z : SPDigitSpace D × (sys.X × NoiseSpace k)) :
    |sp_W sys h c α q D z| ≤ 2 := by
  have h₁ : |sp_origin sys h c D z| ≤ 1 :=
    sp_bitSign_bound _
  have h₂ : ∀ r : ℝ, |max (-1 : ℝ) (min 1 r)| ≤ 1 := by
    intro r
    exact abs_le.mpr ⟨le_max_left _ _,
      max_le (by norm_num) (min_le_left _ _)⟩
  unfold sp_W
  exact (abs_sub _ _).trans
    ((add_le_add h₁ (h₂ _)).trans (by norm_num))

private lemma sp_W_measurable {k : ℕ} (sys : CommSystem k)
    {h : sys.X → ℝ} (hh : Measurable h)
    (c : ℝ) (α : Fin k → ℝ) (q : ℕ) (D : ℕ → Finset (Lat k)) :
    Measurable (sp_W sys h c α q D) := by
  have ho : Measurable (sp_origin sys h c D) :=
    sp_bitSign_measurable.comp
      ((sp_noisy_measurable sys hh c 0).comp measurable_snd)
  have he : Measurable[sp_past sys h c α q D]
      ((sp_extended sys D)[sp_origin sys h c D |
        sp_past sys h c α q D]) :=
    stronglyMeasurable_condExp.measurable
  have he' : Measurable
      ((sp_extended sys D)[sp_origin sys h c D |
        sp_past sys h c α q D]) :=
    he.mono (sp_past_le sys hh c α q D) le_rfl
  exact ho.sub (measurable_const.max (measurable_const.min he'))

private lemma sp_row_nn_meas {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    {F : X × Y → ℝ} (hm : Measurable F) (hn : ∀ p, 0 ≤ F p) :
    Measurable (fun x => ∫ y, F (x, y) ∂ν) := by
  have he : (fun x => ∫ y, F (x, y) ∂ν) =
      (fun x => (∫⁻ y, ENNReal.ofReal (F (x, y)) ∂ν).toReal) := by
    funext x
    exact integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun y => hn (x, y))
      (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [he]
  exact (hm.ennreal_ofReal.lintegral_prod_right' (ν := ν)).ennreal_toReal

private lemma sp_row_add {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    {F : X × Y → ℝ} (hm : Measurable F)
    {C : ℝ} (hb : ∀ p, |F p| ≤ C) (x : X) :
    (∫ y, F (x, y) + C ∂ν) = (∫ y, F (x, y) ∂ν) + C := by
  have hi : Integrable (fun y => F (x, y)) ν :=
    sp_integrable (hm.comp (measurable_const.prodMk measurable_id))
      (fun y => hb (x, y))
  rw [integral_add hi (integrable_const C)]
  simp

private lemma sp_row_meas {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    {F : X × Y → ℝ} (hm : Measurable F)
    {C : ℝ} (hb : ∀ p, |F p| ≤ C) :
    Measurable (fun x => ∫ y, F (x, y) ∂ν) := by
  have hn : ∀ p, 0 ≤ F p + C := by
    intro p
    linarith [(abs_le.mp (hb p)).1]
  have ht := sp_row_nn_meas ν (F := fun p => F p + C)
    (hm.add measurable_const) hn
  have he : (fun x => ∫ y, F (x, y) ∂ν) =
      (fun x => (∫ y, F (x, y) + C ∂ν) - C) := by
    funext x
    rw [sp_row_add ν hm hb, add_sub_cancel_right]
  rw [he]
  exact ht.sub measurable_const

private lemma sp_row_integrable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    {F : X × Y → ℝ} (hm : Measurable F)
    {C : ℝ} (hb : ∀ p, |F p| ≤ C) :
    Integrable (fun x => ∫ y, F (x, y) ∂ν) μ := by
  apply sp_integrable (sp_row_meas ν hm hb) (C := C)
  intro x
  exact sp_abs_integral ν
    (hm.comp (measurable_const.prodMk measurable_id))
    (fun y => hb (x, y))

private lemma sp_nn_iterated {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    {F : X × Y → ℝ} (hm : Measurable F)
    (hn : ∀ p, 0 ≤ F p) {C : ℝ} (hb : ∀ p, |F p| ≤ C) :
    (∫ x, ∫ y, F (x, y) ∂ν ∂μ) =
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (F (x, y)) ∂ν ∂μ).toReal := by
  have hnn : ∀ x, 0 ≤ ∫ y, F (x, y) ∂ν :=
    fun x => integral_nonneg fun y => hn (x, y)
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall hnn)
    (sp_row_nn_meas ν hm hn).aestronglyMeasurable]
  apply congrArg ENNReal.toReal
  apply lintegral_congr_ae
  filter_upwards with x
  have hi : Integrable (fun y => F (x, y)) ν :=
    sp_integrable (hm.comp (measurable_const.prodMk measurable_id))
      (fun y => hb (x, y))
  exact ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun y => hn (x, y))

private lemma sp_iterated_add {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    {F : X × Y → ℝ} (hm : Measurable F)
    {C : ℝ} (hb : ∀ p, |F p| ≤ C) :
    (∫ x, ∫ y, F (x, y) + C ∂ν ∂μ) =
      (∫ x, ∫ y, F (x, y) ∂ν ∂μ) + C := by
  simp_rw [sp_row_add ν hm hb]
  rw [integral_add (sp_row_integrable μ ν hm hb) (integrable_const C)]
  simp

private lemma sp_fubini {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    {F : X × Y → ℝ} (hm : Measurable F)
    {C : ℝ} (hb : ∀ p, |F p| ≤ C) :
    (∫ x, ∫ y, F (x, y) ∂ν ∂μ) =
      ∫ y, ∫ x, F (x, y) ∂μ ∂ν := by
  let G : X × Y → ℝ := fun p => F p + C
  have hG : Measurable G := hm.add measurable_const
  have hn : ∀ p, 0 ≤ G p := by
    intro p
    unfold G
    linarith [(abs_le.mp (hb p)).1]
  have hGbd : ∀ p, |G p| ≤ C + |C| := by
    intro p
    exact (abs_add_le _ _).trans (add_le_add (hb p) le_rfl)
  have hswap :
      (∫ x, ∫ y, G (x, y) ∂ν ∂μ) =
        ∫ y, ∫ x, G (x, y) ∂μ ∂ν := by
    refine (sp_nn_iterated μ ν hG hn hGbd).trans ?_
    refine Eq.trans ?_ (sp_nn_iterated ν μ (F := G ∘ Prod.swap)
      (hG.comp measurable_swap) (fun p => hn p.swap)
      (fun p => hGbd p.swap)).symm
    apply congrArg ENNReal.toReal
    exact lintegral_lintegral_swap
      (f := fun x y => ENNReal.ofReal (G (x, y))) hG.ennreal_ofReal.aemeasurable
  apply add_right_cancel (b := C)
  refine (sp_iterated_add μ ν hm hb).symm.trans ?_
  exact hswap.trans (sp_iterated_add ν μ (F := F ∘ Prod.swap)
    (hm.comp measurable_swap) (fun p => hb p.swap))

private lemma sp_residual_bm {k : ℕ} (hk : 1 ≤ k)
    (sys : CommSystem k) {h : sys.X → ℝ} (hh : Measurable h)
    (c : ℝ) (α : Fin k → ℝ) (q : ℕ) (D : ℕ → Finset (Lat k))
    (hD : AdmissibleDigits k D) :
    BoundedMeasurable (sp_residual sys h c α q D) := by
  letI : IsProbabilityMeasure (sp_digit_measure D) :=
    sp_digit_probability hk hD
  have hm := sp_W_measurable sys hh c α q D
  have hm' : Measurable (fun z =>
      ∫ ω, sp_W sys h c α q D (ω, z) ∂sp_digit_measure D) := by
    exact sp_row_meas (sp_digit_measure D)
      (F := sp_W sys h c α q D ∘ Prod.swap)
      (hm.comp measurable_swap)
      (fun p => sp_W_bound sys h c α q D p.swap)
  have hb : ∀ z, |sp_residual sys h c α q D z| ≤ 2 := by
    intro z
    exact sp_abs_integral (sp_digit_measure D)
      (hm.comp (measurable_id.prodMk measurable_const))
      (fun ω => sp_W_bound sys h c α q D (ω, z))
  first
  | exact ⟨hm', 2, hb⟩
  | exact ⟨hm', 2, by norm_num, hb⟩

private lemma sp_prefix_succ {k : ℕ} {D : ℕ → Finset (Lat k)}
    (ω : SPDigitSpace D) (p : ℕ) :
    sp_prefix ω (p + 1) = sp_prefix ω p + (ω p).val := by
  unfold sp_prefix
  rw [Fin.sum_univ_castSucc]
  rfl

private def sp_related {k : ℕ} {D : ℕ → Finset (Lat k)}
    (q p : ℕ) (ω ω' : SPDigitSpace D) (t : Lat k) : Prop :=
  (∀ j ≥ p, ω' j = ω j) ∧
    sp_prefix ω' p - sp_prefix ω p = (q : ℤ) • t

private lemma sp_prefix_translate {k : ℕ} {D : ℕ → Finset (Lat k)}
    {q p : ℕ} {ω ω' : SPDigitSpace D} {t : Lat k}
    (hr : sp_related q p ω ω' t) {n : ℕ} (hn : p ≤ n) :
    sp_prefix ω' n - sp_prefix ω n = (q : ℤ) • t := by
  induction n, hn using Nat.le_induction with
  | base => exact hr.2
  | succ n hn ih =>
    rw [sp_prefix_succ, sp_prefix_succ, hr.1 n hn,
      add_sub_add_right_eq_sub]
    exact ih

private lemma sp_offset_translate {k : ℕ} {D : ℕ → Finset (Lat k)}
    {q p : ℕ} {ω ω' : SPDigitSpace D} {t : Lat k}
    (hr : sp_related q p ω ω' t) {n : ℕ} (hn : p ≤ n) (g : Lat k) :
    sp_offset q ω' n g ↔ sp_offset q ω n (g + t) := by
  have he := sp_prefix_translate hr hn
  have he' : sp_prefix ω' n = sp_prefix ω n + (q : ℤ) • t := by
    rw [← he]
    abel
  unfold sp_offset
  rw [he', smul_add, add_assoc, add_comm ((q : ℤ) • t)]

private lemma sp_offset_succ {k : ℕ} {D : ℕ → Finset (Lat k)}
    {q p : ℕ} {ω : SPDigitSpace D} {g : Lat k}
    (hg : sp_offset q ω p g) :
    sp_offset q ω (p + 1) g := by
  classical
  obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hg
  have ha' := Fintype.mem_piFinset.mp ha
  let b : Fin (p + 1) → Lat k :=
    Fin.lastCases (ω p).val a
  apply Finset.mem_image.mpr
  refine ⟨b, Fintype.mem_piFinset.mpr ?_, ?_⟩
  · intro j
    cases j using Fin.lastCases with
    | last => simpa [b] using (ω p).property
    | cast j => simpa [b] using ha' j
  · rw [Fin.sum_univ_castSucc, sp_prefix_succ]
    simp only [b, Fin.lastCases_castSucc, Fin.lastCases_last]
    rw [he]
    abel

private lemma sp_offset_mono {k : ℕ} {D : ℕ → Finset (Lat k)}
    {q p n : ℕ} {ω : SPDigitSpace D} {g : Lat k}
    (hpn : p ≤ n) (hg : sp_offset q ω p g) :
    sp_offset q ω n g := by
  induction n, hpn using Nat.le_induction with
  | base => exact hg
  | succ n _ ih => exact sp_offset_succ ih

private lemma sp_offset_union_translate {k : ℕ}
    {D : ℕ → Finset (Lat k)} {q p : ℕ}
    {ω ω' : SPDigitSpace D} {t : Lat k}
    (hr : sp_related q p ω ω' t) (g : Lat k) :
    (∃ n, sp_offset q ω' n g) ↔
      (∃ n, sp_offset q ω n (g + t)) := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨max p n, (sp_offset_translate hr (le_max_left p n) g).mp
      (sp_offset_mono (le_max_right p n) hn)⟩
  · rintro ⟨n, hn⟩
    exact ⟨max p n, (sp_offset_translate hr (le_max_left p n) g).mpr
      (sp_offset_mono (le_max_right p n) hn)⟩

private lemma sp_height_add {k : ℕ} (α : Fin k → ℝ) (g t : Lat k) :
    sp_height α (g + t) = sp_height α g + sp_height α t := by
  simp [sp_height, mul_add, Finset.sum_add_distrib]

private lemma sp_height_axis {k : ℕ} (α : Fin k → ℝ) (i : Fin k) (n : ℤ) :
    sp_height α (sp_axis i n) = α i * (n : ℝ) := by
  simp [sp_height, sp_axis, mul_ite]

private lemma sp_height_injective {k : ℕ} (α : Fin k → ℝ)
    (hli : LinearIndependent ℚ α) :
    Function.Injective (sp_height α) := by
  intro g t he
  have hz : ∑ j : Fin k, ((g j : ℚ) - (t j : ℚ)) • α j = 0 := by
    simp only [Rat.smul_def, Rat.cast_sub, Rat.cast_intCast, sub_mul,
      Finset.sum_sub_distrib]
    unfold sp_height at he
    simpa only [mul_comm, sub_eq_zero] using he
  have hc := Fintype.linearIndependent_iff.mp hli
    (fun j => (g j : ℚ) - (t j : ℚ)) hz
  funext j
  have hj : (g j : ℚ) = (t j : ℚ) := sub_eq_zero.mp (hc j)
  exact_mod_cast hj

private lemma sp_positive_digit_pair {k : ℕ}
    {D : ℕ → Finset (Lat k)} (hD : AdmissibleDigits k D)
    (n : ℕ) (r s : Fin (k + 1)) (hrs : r ≠ s) :
    ∃ u ∈ D n, ∃ v ∈ D n, ∃ a : ℤ,
      0 < a ∧ u - v = a • (vertexVec s - vertexVec r) := by
  have h : ∃ u ∈ D n, ∃ v ∈ D n, ∃ a : ℤ,
      a ≠ 0 ∧ u - v = a • (vertexVec s - vertexVec r) := by
    rcases lt_or_gt_of_ne hrs with hlt | hgt
    · exact hD.2.1 n r s hlt
    · obtain ⟨u, hu, v, hv, a, ha, he⟩ := hD.2.1 n s r hgt
      refine ⟨v, hv, u, hu, a, ha, ?_⟩
      rw [← neg_sub u v, he, ← neg_sub (vertexVec r) (vertexVec s),
        smul_neg]
  obtain ⟨u, hu, v, hv, a, ha, he⟩ := h
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · refine ⟨v, hv, u, hu, -a, by omega, ?_⟩
    rw [neg_smul, ← he, neg_sub]
  · exact ⟨u, hu, v, hv, a, hpos, he⟩

private lemma sp_block_pair {k q : ℕ} (hq : 1 ≤ q)
    (A : Fin q → Finset (Lat k)) (d : Lat k)
    (hp : ∀ j, ∃ u ∈ A j, ∃ v ∈ A j, ∃ a : ℤ,
      0 < a ∧ u - v = a • d) :
    ∃ u v : Fin q → Lat k,
      (∀ j, u j ∈ A j) ∧ (∀ j, v j ∈ A j) ∧
      ∃ b : ℕ, 1 ≤ b ∧
        (∑ j, u j) - (∑ j, v j) = ((q : ℤ) * (b : ℤ)) • d := by
  classical
  choose u hu v hv a ha he using hp
  obtain ⟨l, r, hlr, hrq, hd⟩ := exists_subarray_sum_dvd hq a
  let J := Finset.univ.filter (fun j : Fin q => l ≤ j.val ∧ j.val < r)
  have hJ : J.Nonempty := by
    refine ⟨⟨l, by omega⟩, ?_⟩
    simp [J, hlr]
  have hpos : 0 < ∑ j ∈ J, a j :=
    Finset.sum_pos (fun j _ => ha j) hJ
  obtain ⟨b, hb⟩ := hd
  change (∑ j ∈ J, a j) = (q : ℤ) * b at hb
  have hbpos : 0 < b := by
    by_contra! h
    have hq₀ : 0 ≤ (q : ℤ) := by omega
    have h' := mul_nonpos_of_nonneg_of_nonpos hq₀ h
    rw [← hb] at h'
    exact (not_lt_of_ge h') hpos
  let w : Fin q → Lat k := fun j => if j ∈ J then u j else v j
  refine ⟨w, v, ?_, hv, b.toNat, by omega, ?_⟩
  · intro j
    unfold w
    split
    · exact hu j
    · exact hv j
  · have hcast : (b.toNat : ℤ) = b := by omega
    rw [hcast, ← hb, Finset.sum_smul, ← Finset.sum_sub_distrib]
    calc
      (∑ j, (w j - v j)) =
          ∑ j : Fin q, if j ∈ J then a j • d else 0 := by
            apply Finset.sum_congr rfl
            intro j _
            by_cases hj : j ∈ J
            · simp [w, hj, he j]
            · simp [w, hj]
      _ = ∑ j ∈ J, a j • d := by
        rw [← Finset.sum_filter]
        simp

private def sp_avg {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ x ∈ s, f x

private lemma sp_avg_mono {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (h : ∀ x ∈ s, f x ≤ g x) :
    sp_avg s f ≤ sp_avg s g := by
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)

private lemma sp_avg_const {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (C : ℝ) : sp_avg s (fun _ => C) = C := by
  have hn : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hs).ne'
  unfold sp_avg
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hn, one_mul]

private lemma sp_avg_add {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    sp_avg s (fun x => f x + g x) = sp_avg s f + sp_avg s g := by
  simp only [sp_avg, Finset.sum_add_distrib, mul_add]

private lemma sp_avg_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : ι → κ → ℝ) :
    sp_avg s (fun x => ∑ j ∈ t, f x j) =
      ∑ j ∈ t, sp_avg s (fun x => f x j) := by
  unfold sp_avg
  rw [Finset.sum_comm, Finset.mul_sum]

private lemma sp_avg_abs {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) {C : ℝ} (hf : ∀ x ∈ s, |f x| ≤ C) :
    |sp_avg s f| ≤ C := by
  calc
    |sp_avg s f| ≤ sp_avg s (fun x => |f x|) := by
      unfold sp_avg
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s.card : ℝ)⁻¹)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
        (by positivity)
    _ ≤ sp_avg s (fun _ => C) := sp_avg_mono hf
    _ = C := sp_avg_const s hs C

private lemma sp_meas_sum {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma sp_meas_prod {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma sp_meas_avg {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x => sp_avg s (fun i => f i x)) := by
  exact measurable_const.mul (sp_meas_sum s f hf)

private lemma sp_prod_bound {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i ∈ s, |f i| ≤ C) :
    |∏ i ∈ s, f i| ≤ C ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, abs_mul, Finset.card_insert_of_notMem hi,
      pow_succ']
    exact mul_le_mul (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
      (abs_nonneg _) hC

private lemma sp_int_avg {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => sp_avg s (fun i => f i x)) μ ∧
    (∫ x, sp_avg s (fun i => f i x) ∂μ) =
      sp_avg s (fun i => ∫ x, f i x ∂μ) := by
  unfold sp_avg
  constructor
  · exact (integrable_finsetSum _ hf).const_mul _
  · rw [integral_const_mul, integral_finsetSum _ hf]

private lemma sp_sq_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Integrable f μ) (hf₂ : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  let a := ∫ x, f x ∂μ
  have h : (∫ x, (2 * a) * f x ∂μ) ≤
      ∫ x, f x ^ 2 + a ^ 2 ∂μ := by
    apply integral_mono (hf.const_mul (2 * a)) (hf₂.add (integrable_const _))
    intro x
    change 2 * a * f x ≤ f x ^ 2 + a ^ 2
    nlinarith [sq_nonneg (f x - a)]
  rw [integral_const_mul, integral_add hf₂ (integrable_const _)] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  change a ^ 2 ≤ _
  change 2 * a * a ≤ _ at h
  linarith

private lemma sp_dyadic_jensen {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (m : ℕ)
    (f : X → ℝ) (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∫ x, f x ∂μ) ^ (2 ^ m) ≤ ∫ x, f x ^ (2 ^ m) ∂μ := by
  induction m generalizing f C with
  | zero => simp
  | succ m ih =>
    have hs : ∀ x, |f x ^ 2| ≤ C ^ 2 := by
      intro x
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb x) _
    have hi := sp_integrable (μ := μ) hf hb
    have hi₂ := sp_integrable (μ := μ) (hf.pow_const 2) hs
    have hsq := sp_sq_integral μ hi hi₂
    have hpow := pow_le_pow_left₀ (sq_nonneg _) hsq (2 ^ m : ℕ)
    have hrec := ih (fun x => f x ^ 2) (hf.pow_const 2) hs
    simp only [pow_succ' 2 m, pow_mul]
    exact hpow.trans hrec

private lemma sp_ortho_avg {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (V : Finset ℕ) (hV : V.Nonempty) (Y : ℕ → X → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ v ∈ V, Measurable (Y v))
    (hb : ∀ v ∈ V, ∀ z, |Y v z| ≤ C)
    (ho : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → ∫ z, Y v z * Y w z ∂μ = 0) :
    (∫ z, |sp_avg V (fun v => Y v z)| ∂μ) ≤
      C / Real.sqrt (V.card : ℝ) := by
  classical
  let e : Fin V.card ≃ V :=
    (Fintype.equivFinOfCardEq (show Fintype.card V = V.card by simp)).symm
  have he : ∀ z, (∑ a : Fin V.card, Y (e a).val z) = ∑ v ∈ V, Y v z := by
    intro z
    calc
      (∑ a : Fin V.card, Y (e a).val z) =
          ∑ a : V, Y a.val z := e.sum_comp (fun a : V => Y a.val z)
      _ = ∑ v ∈ V, Y v z := by
        exact Finset.sum_attach V (fun v => Y v z)
  have h := integral_abs_avg_le_of_pairwise_ortho
    (μ := μ) (m := V.card) (Finset.card_pos.mpr hV) hC
    (fun a => Y (e a).val)
    (fun a => hm _ (e a).property)
    (fun a z => hb _ (e a).property z)
    (by
      intro a b hab
      apply ho _ (e a).property _ (e b).property
      intro he'
      exact hab (e.injective (Subtype.ext he')))
  simpa only [sp_avg, he] using h

private def sp_corner {m : ℕ} (x y : Fin m → ℕ) (w : Fin m → Bool) :
    Fin m → ℕ :=
  fun j => if w j then y j else x j

private lemma sp_pi_nonempty {m : ℕ} {I : Fin m → Finset ℕ}
    (hI : ∀ j, (I j).Nonempty) :
    (Fintype.piFinset I).Nonempty := by
  classical
  choose x hx using hI
  exact ⟨x, Fintype.mem_piFinset.mpr hx⟩

private lemma sp_corner_mem {m : ℕ} {I : Fin m → Finset ℕ}
    {x y : Fin m → ℕ} (hx : x ∈ Fintype.piFinset I)
    (hy : y ∈ Fintype.piFinset I) (w : Fin m → Bool) :
    sp_corner x y w ∈ Fintype.piFinset I := by
  apply Fintype.mem_piFinset.mpr
  intro j
  unfold sp_corner
  split
  · exact Fintype.mem_piFinset.mp hy j
  · exact Fintype.mem_piFinset.mp hx j

private lemma sp_corner_injective {m : ℕ} {x y : Fin m → ℕ}
    (hxy : ∀ j, x j ≠ y j) :
    Function.Injective (sp_corner x y) := by
  intro w w' he
  funext j
  have hj := congrFun he j
  cases hw : w j <;> cases hw' : w' j <;>
    simp [sp_corner, hw, hw', hxy j, Ne.symm (hxy j)] at hj ⊢

private lemma sp_coincidence_card {m : ℕ} (I : Fin m → Finset ℕ)
    (x : Fin m → ℕ) (j : Fin m) :
    ((Fintype.piFinset I).filter (fun y => x j = y j)).card *
      (I j).card ≤ (Fintype.piFinset I).card := by
  classical
  let H := Fintype.piFinset I
  let S := H.filter (fun y => x j = y j)
  let T : (Fin m → ℕ) × ℕ → (Fin m → ℕ) :=
    fun a => Function.update a.1 j a.2
  have hT : ∀ a ∈ S ×ˢ I j, T a ∈ H := by
    rintro ⟨y, b⟩ ha
    obtain ⟨hy, hb⟩ := Finset.mem_product.mp ha
    have hy' := (Finset.mem_filter.mp hy).1
    apply Fintype.mem_piFinset.mpr
    intro l
    by_cases hl : l = j
    · subst l
      simpa [T] using hb
    · simpa [T, hl] using Fintype.mem_piFinset.mp hy' l
  have hinj : Set.InjOn T (↑(S ×ˢ I j) : Set ((Fin m → ℕ) × ℕ)) := by
    rintro ⟨y, b⟩ hy ⟨z, c⟩ hz he
    have hy₁ : x j = y j :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hy).1).2
    have hz₁ : x j = z j :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hz).1).2
    have hbc : b = c := by simpa [T] using congrFun he j
    have hyz : y = z := by
      funext l
      by_cases hl : l = j
      · subst l
        exact hy₁.symm.trans hz₁
      · simpa [T, hl] using congrFun he l
    exact Prod.ext hyz hbc
  change S.card * (I j).card ≤ H.card
  rw [← Finset.card_product]
  exact Finset.card_le_card_of_injOn T hT hinj

private lemma sp_coincidence_avg {m : ℕ} (I : Fin m → Finset ℕ)
    (hI : ∀ j, (I j).Nonempty)
    (x : Fin m → ℕ) (j : Fin m)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hsize : 1 ≤ (I j).card * δ) :
    sp_avg (Fintype.piFinset I)
      (fun y => if x j = y j then C else 0) ≤ C * δ := by
  classical
  let H := Fintype.piFinset I
  let S := H.filter (fun y => x j = y j)
  have hH : 0 < (H.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (sp_pi_nonempty hI)
  have hcard : (S.card : ℝ) * (I j).card ≤ H.card := by
    exact_mod_cast sp_coincidence_card I x j
  have hs : (S.card : ℝ) ≤ H.card * δ := by
    calc
      (S.card : ℝ) = S.card * (1 : ℝ) := by ring
      _ ≤ S.card * ((I j).card * δ) :=
        mul_le_mul_of_nonneg_left hsize (by positivity)
      _ = ((S.card : ℝ) * (I j).card) * δ := by ring
      _ ≤ H.card * δ := mul_le_mul_of_nonneg_right hcard hδ
  change (H.card : ℝ)⁻¹ * (∑ y ∈ H, if x j = y j then C else 0) ≤ _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (H.card : ℝ)⁻¹ * ((S.card : ℝ) * C) ≤ C * δ
  rw [inv_mul_le_iff₀ hH]
  calc
    (S.card : ℝ) * C ≤ (H.card * δ) * C :=
      mul_le_mul_of_nonneg_right hs hC
    _ = (H.card : ℝ) * (C * δ) := by ring

private lemma sp_coincidence_split {m : ℕ} (I : Fin m → Finset ℕ)
    (hI : ∀ j, (I j).Nonempty)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hsize : ∀ j, 1 ≤ (I j).card * δ)
    (x : Fin m → ℕ) (F : (Fin m → ℕ) → ℝ)
    (hb : ∀ y ∈ Fintype.piFinset I, F y ≤ C)
    (hg : ∀ y ∈ Fintype.piFinset I, (∀ j, x j ≠ y j) → F y ≤ C * δ) :
    sp_avg (Fintype.piFinset I) F ≤ ((m : ℝ) + 1) * C * δ := by
  classical
  let H := Fintype.piFinset I
  let E : (Fin m → ℕ) → Fin m → ℝ :=
    fun y j => if x j = y j then C else 0
  have hE : ∀ y j, 0 ≤ E y j := by
    intro y j
    unfold E
    split <;> positivity
  have hpoint : ∀ y ∈ H, F y ≤ C * δ + ∑ j, E y j := by
    intro y hy
    by_cases h : ∀ j, x j ≠ y j
    · exact (hg y hy h).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hE y j))
    · push_neg at h
      obtain ⟨j, hj⟩ := h
      have hsingle : C ≤ ∑ l, E y l := by
        have ht := Finset.single_le_sum
          (f := E y) (fun l _ => hE y l) (Finset.mem_univ j)
        simpa [E, hj] using ht
      exact (hb y hy).trans
        (hsingle.trans (le_add_of_nonneg_left (mul_nonneg hC hδ)))
  calc
    sp_avg H F ≤ sp_avg H (fun y => C * δ + ∑ j, E y j) :=
      sp_avg_mono hpoint
    _ = C * δ + ∑ j, sp_avg H (fun y => E y j) := by
      rw [sp_avg_add, sp_avg_const H (sp_pi_nonempty hI), sp_avg_sum]
    _ ≤ C * δ + ∑ _j : Fin m, C * δ := by
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro j _
      exact sp_coincidence_avg I hI x j hC hδ (hsize j)
    _ = ((m : ℝ) + 1) * C * δ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring

private def sp_cube_product {X : Type*} {m : ℕ}
    (B : (Fin m → ℕ) → ℕ → X → ℝ)
    (x y : Fin m → ℕ) (v : ℕ) (z : X) : ℝ :=
  ∏ w : Fin m → Bool, B (sp_corner x y w) v z

private lemma sp_cube_product_bound {X : Type*} {m : ℕ}
    (B : (Fin m → ℕ) → ℕ → X → ℝ)
    (hb : ∀ x v z, |B x v z| ≤ 2)
    (x y : Fin m → ℕ) (v : ℕ) (z : X) :
    |sp_cube_product B x y v z| ≤ (2 : ℝ) ^ (2 ^ m) := by
  have h := sp_prod_bound Finset.univ
    (fun w : Fin m → Bool => B (sp_corner x y w) v z)
    (by norm_num : (0 : ℝ) ≤ 2)
    (fun w _ => hb _ _ _)
  simpa [sp_cube_product, Fintype.card_fun] using h

private lemma sp_cube_product_meas {X : Type*} [MeasurableSpace X] {m : ℕ}
    (B : (Fin m → ℕ) → ℕ → X → ℝ)
    (hm : ∀ x v, Measurable (B x v))
    (x y : Fin m → ℕ) (v : ℕ) :
    Measurable (sp_cube_product B x y v) := by
  exact sp_meas_prod Finset.univ
    (fun w : Fin m → Bool => B (sp_corner x y w) v)
    (fun _ _ => hm _ _)

private lemma sp_sqrt_size {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hn : 1 ≤ (n : ℝ) * δ ^ 2) :
    1 ≤ Real.sqrt (n : ℝ) * δ := by
  have h : 1 ≤ (Real.sqrt (n : ℝ) * δ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hn
  have h' : 0 ≤ Real.sqrt (n : ℝ) * δ := by positivity
  nlinarith

private lemma sp_integrated_cube {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m : ℕ}
    (I : Fin m → Finset ℕ) (hI : ∀ j, (I j).Nonempty)
    (V : Finset ℕ) (hV : V.Nonempty)
    (B : (Fin m → ℕ) → ℕ → X → ℝ)
    (hm : ∀ x v, Measurable (B x v))
    (hb : ∀ x v z, |B x v z| ≤ 2)
    (ho : ∀ x ∈ Fintype.piFinset I, ∀ y ∈ Fintype.piFinset I,
      (∀ j, x j ≠ y j) →
      ∀ v ∈ V, ∀ w ∈ V, v ≠ w →
        ∫ z, sp_cube_product B x y v z *
          sp_cube_product B x y w z ∂μ = 0)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hsize : ∀ j, 1 ≤ (I j).card * δ)
    (hvert : 1 ≤ (V.card : ℝ) * δ ^ 2) :
    let H := Fintype.piFinset I
    (∫ z, sp_avg H (fun x => sp_avg H (fun y =>
      |sp_avg V (fun v => sp_cube_product B x y v z)|)) ∂μ) ≤
        ((m : ℝ) + 1) * (2 : ℝ) ^ (2 ^ m) * δ := by
  classical
  let H := Fintype.piFinset I
  let C : ℝ := 2 ^ (2 ^ m : ℕ)
  let Y := sp_cube_product B
  let G : (Fin m → ℕ) → (Fin m → ℕ) → X → ℝ :=
    fun x y z => |sp_avg V (fun v => Y x y v z)|
  have hH : H.Nonempty := sp_pi_nonempty hI
  have hC : 0 ≤ C := by unfold C; positivity
  have hYm : ∀ x y v, Measurable (Y x y v) :=
    sp_cube_product_meas B hm
  have hYb : ∀ x y v z, |Y x y v z| ≤ C :=
    sp_cube_product_bound B hb
  have hGm : ∀ x y, Measurable (G x y) := by
    intro x y
    exact continuous_abs.measurable.comp
      (sp_meas_avg V (Y x y) (fun v _ => hYm x y v))
  have hGb : ∀ x y z, |G x y z| ≤ C := by
    intro x y z
    unfold G
    rw [abs_abs]
    exact sp_avg_abs V hV _ (fun v _ => hYb x y v z)
  have hGi : ∀ x y, Integrable (G x y) μ :=
    fun x y => sp_integrable (hGm x y) (hGb x y)
  have hrow : ∀ x, Integrable
      (fun z => sp_avg H (fun y => G x y z)) μ ∧
      (∫ z, sp_avg H (fun y => G x y z) ∂μ) =
        sp_avg H (fun y => ∫ z, G x y z ∂μ) :=
    fun x => sp_int_avg μ H (G x) (fun y _ => hGi x y)
  have hall := sp_int_avg μ H
    (fun x z => sp_avg H (fun y => G x y z))
    (fun x _ => (hrow x).1)
  change (∫ z, sp_avg H (fun x => sp_avg H (fun y => G x y z)) ∂μ) ≤
    ((m : ℝ) + 1) * C * δ
  rw [hall.2]
  calc
    _ ≤ sp_avg H (fun _ => ((m : ℝ) + 1) * C * δ) := by
      apply sp_avg_mono
      intro x hx
      rw [(hrow x).2]
      apply sp_coincidence_split I hI hC hδ hsize x
      · intro y _
        exact (le_abs_self _).trans
          (sp_abs_integral μ (hGm x y) (hGb x y))
      · intro y hy hxy
        have h₀ := sp_ortho_avg μ V hV (Y x y) hC
          (fun v _ => hYm x y v)
          (fun v _ => hYb x y v)
          (ho x hx y hy hxy)
        have hp : 0 < (V.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hV
        have hs := sp_sqrt_size hδ hvert
        apply h₀.trans
        rw [div_le_iff₀ (Real.sqrt_pos.2 hp)]
        calc
          C = C * 1 := by ring
          _ ≤ C * (Real.sqrt (V.card : ℝ) * δ) :=
            mul_le_mul_of_nonneg_left hs hC
          _ = C * δ * Real.sqrt (V.card : ℝ) := by ring
    _ = _ := sp_avg_const H hH _

private def sp_cs_input {m : ℕ}
    (I : Fin m → Finset ℕ) (V : Finset ℕ)
    (f : Fin m → (Fin m → ℕ) → ℕ → ℝ)
    (B : (Fin m → ℕ) → ℕ → ℝ) : ℝ :=
  sp_avg (Fintype.piFinset I) (fun x =>
    |sp_avg V (fun v => (∏ j, f j x v) * B x v)|)

set_option maxHeartbeats 800000 in
private lemma sp_cs_moment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m : ℕ}
    (I : Fin m → Finset ℕ) (hI : ∀ j, (I j).Nonempty)
    (V : Finset ℕ) (hV : V.Nonempty)
    (B : (Fin m → ℕ) → ℕ → X → ℝ)
    (hm : ∀ x v, Measurable (B x v))
    (hb : ∀ x v z, |B x v z| ≤ 2)
    (ho : ∀ x ∈ Fintype.piFinset I, ∀ y ∈ Fintype.piFinset I,
      (∀ j, x j ≠ y j) →
      ∀ v ∈ V, ∀ w ∈ V, v ≠ w →
        ∫ z, sp_cube_product B x y v z *
          sp_cube_product B x y w z ∂μ = 0)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hsize : ∀ j, 1 ≤ (I j).card * δ)
    (hvert : 1 ≤ (V.card : ℝ) * δ ^ 2)
    (A : X → ℝ) (hAm : Measurable A) (hAb : ∀ z, |A z| ≤ 2)
    (hA : ∀ z, ∃ f : Fin m → (Fin m → ℕ) → ℕ → ℝ,
      (∀ j x y v, (∀ l ≠ j, x l = y l) → f j x v = f j y v) ∧
      (∀ j x v, |f j x v| ≤ 1) ∧
      A z = sp_cs_input I V f (fun x v => B x v z)) :
    (∫ z, A z ∂μ) ^ (2 ^ m) ≤
      ((m : ℝ) + 1) * (2 : ℝ) ^ (2 ^ m) * δ := by
  classical
  let H := Fintype.piFinset I
  let C : ℝ := 2 ^ (2 ^ m : ℕ)
  let Y := sp_cube_product B
  let G : (Fin m → ℕ) → (Fin m → ℕ) → X → ℝ :=
    fun x y z => |sp_avg V (fun v => Y x y v z)|
  let R : X → ℝ := fun z => sp_avg H (fun x =>
    sp_avg H (fun y => G x y z))
  have hH : H.Nonempty := sp_pi_nonempty hI
  have hGm : ∀ x y, Measurable (G x y) := by
    intro x y
    exact continuous_abs.measurable.comp (sp_meas_avg V (Y x y)
      (fun v _ => sp_cube_product_meas B hm x y v))
  have hGb : ∀ x y z, |G x y z| ≤ C := by
    intro x y z
    unfold G
    rw [abs_abs]
    exact sp_avg_abs V hV _
      (fun v _ => sp_cube_product_bound B hb x y v z)
  have hRm : Measurable R := by
    apply sp_meas_avg H (fun x z => sp_avg H (fun y => G x y z))
    intro x _
    exact sp_meas_avg H (G x) (fun y _ => hGm x y)
  have hRb : ∀ z, |R z| ≤ C := by
    intro z
    apply sp_avg_abs H hH
    intro x _
    exact sp_avg_abs H hH _ (fun y _ => hGb x y z)
  have hpoint : ∀ z, A z ^ (2 ^ m) ≤ R z := by
    intro z
    obtain ⟨f, hfi, hfb, he⟩ := hA z
    rw [he]
    exact iterated_cauchy_schwarz_duplication I hI V hV f hfi hfb
      (fun x v => B x v z)
  have hAp : Integrable (fun z => A z ^ (2 ^ m)) μ := by
    apply sp_integrable (C := (2 : ℝ) ^ (2 ^ m : ℕ))
      (hAm.pow_const (2 ^ m : ℕ))
    intro z
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hAb z) _
  calc
    (∫ z, A z ∂μ) ^ (2 ^ m) ≤ ∫ z, A z ^ (2 ^ m) ∂μ :=
      sp_dyadic_jensen μ m A hAm hAb
    _ ≤ ∫ z, R z ∂μ :=
      integral_mono hAp (sp_integrable hRm hRb) hpoint
    _ ≤ _ := sp_integrated_cube μ I hI V hV B hm hb ho hδ hsize hvert

private lemma sp_moment_root {m : ℕ} {x d : ℝ} (hd : 0 ≤ d)
    (hx : x ^ (2 ^ m) ≤
      ((m : ℝ) + 1) * (2 : ℝ) ^ (2 ^ m) * d ^ (2 ^ m)) :
    x ≤ ((m : ℝ) + 1) * (2 : ℝ) ^ (2 ^ m) * d := by
  let C : ℝ := ((m : ℝ) + 1) * (2 : ℝ) ^ (2 ^ m : ℕ)
  have hC : 1 ≤ C := by
    have h₁ : (1 : ℝ) ≤ (m : ℝ) + 1 := by simp
    have h₂ : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ m : ℕ) :=
      one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le h₁ h₂
  have hp : C ≤ C ^ (2 ^ m : ℕ) := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ hC
        (show 1 ≤ (2 ^ m : ℕ) from Nat.one_le_iff_ne_zero.mpr (by positivity)))
  have hpow : x ^ (2 ^ m) ≤ (C * d) ^ (2 ^ m) := by
    rw [mul_pow]
    exact hx.trans (mul_le_mul_of_nonneg_right hp (by positivity))
  change x ≤ C * d
  by_contra! h
  exact (not_lt_of_ge hpow)
    (pow_lt_pow_left₀ h (mul_nonneg (by linarith) hd) (by positivity))

private def sp_horizontal {k : ℕ} (i : Fin k) (x : Fin k → ℕ) : Lat k :=
  fun j => (x j : ℤ) -
    (if j = i then ∑ l ∈ Finset.univ.erase i, (x l : ℤ) else 0)

private def sp_delta {k : ℕ} (i : Fin k) (x : Fin k → ℕ) (v : ℕ) : Lat k :=
  sp_horizontal i x + sp_axis i (v : ℤ)

private lemma sp_horizontal_injective {k : ℕ} (i : Fin k) :
    Function.Injective (sp_horizontal i) := by
  intro x y h
  have he : ∀ j ≠ i, x j = y j := by
    intro j hj
    have h' := congrFun h j
    simpa [sp_horizontal, hj] using h'
  have hs : (∑ l ∈ Finset.univ.erase i, (x l : ℤ)) =
      ∑ l ∈ Finset.univ.erase i, (y l : ℤ) := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [he l (Finset.mem_erase.mp hl).1]
  funext j
  by_cases hj : j = i
  · subst j
    have h' := congrFun h i
    simp only [sp_horizontal, if_true, hs] at h'
    omega
  · exact he j hj

private lemma sp_delta_height {k : ℕ} (α : Fin k → ℝ)
    (i : Fin k) (x : Fin k → ℕ) (v : ℕ) :
    sp_height α (sp_delta i x v) =
      sp_height α (sp_horizontal i x) + α i * (v : ℝ) := by
  rw [sp_delta, sp_height_add, sp_height_axis]
  simp

private lemma sp_max_corner {k : ℕ} (α : Fin k → ℝ)
    (hli : LinearIndependent ℚ α) (i : Fin k)
    (x y : Fin k → ℕ) (hxy : ∀ j, x j ≠ y j) :
    ∃ a : Fin k → Bool,
      ∀ w : Fin k → Bool, w ≠ a →
        sp_height α (sp_horizontal i (sp_corner x y w)) <
          sp_height α (sp_horizontal i (sp_corner x y a)) := by
  classical
  let F : (Fin k → Bool) → ℝ :=
    fun w => sp_height α (sp_horizontal i (sp_corner x y w))
  have hinj : Function.Injective F :=
    (sp_height_injective α hli).comp
      ((sp_horizontal_injective i).comp (sp_corner_injective hxy))
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ F
    Finset.univ_nonempty
  refine ⟨a, fun w hw => ?_⟩
  exact lt_of_le_of_ne (ha w (Finset.mem_univ w))
    (fun he => hw (hinj he))

private def sp_translate {k : ℕ} (sys : CommSystem k) (g : Lat k)
    (z : sys.X × NoiseSpace k) : sys.X × NoiseSpace k :=
  (actZ sys.S g z.1, fun t => z.2 (t + g))

private lemma sp_translate_measurable {k : ℕ} (sys : CommSystem k)
    (g : Lat k) : Measurable (sp_translate sys g) := by
  have hu : Measurable (fun z : sys.X × NoiseSpace k =>
      fun t : Lat k => z.2 (t + g)) := by
    apply measurable_pi_iff.mpr
    intro t
    exact (measurable_pi_apply (t + g)).comp measurable_snd
  exact ((sp_act_measurable sys g).comp measurable_fst).prodMk hu

private def sp_run {k : ℕ} (sys : CommSystem k) (g : Lat k)
    (L : List (Fin k)) (x : sys.X) : sys.X :=
  L.foldl (fun y j => ((sys.S j : Equiv.Perm sys.X) ^ (g j)) y) x

private lemma sp_run_cons {k : ℕ} (sys : CommSystem k) (g : Lat k)
    (j : Fin k) (L : List (Fin k)) (x : sys.X) :
    sp_run sys g (j :: L) x =
      sp_run sys g L (((sys.S j : Equiv.Perm sys.X) ^ (g j)) x) := rfl

private lemma sp_run_comm {k : ℕ} (sys : CommSystem k)
    (g : Lat k) (i : Fin k) (n : ℤ) (L : List (Fin k)) (x : sys.X) :
    sp_run sys g L (((sys.S i : Equiv.Perm sys.X) ^ n) x) =
      ((sys.S i : Equiv.Perm sys.X) ^ n) (sp_run sys g L x) := by
  induction L generalizing x with
  | nil => rfl
  | cons j L ih =>
    have hc : Commute (sys.S j : Equiv.Perm sys.X)
        (sys.S i : Equiv.Perm sys.X) := by
      exact Equiv.ext (sys.hcomm j i)
    have hp := (hc.zpow_left (g j)).zpow_right n
    have he :
        ((sys.S j : Equiv.Perm sys.X) ^ (g j))
          (((sys.S i : Equiv.Perm sys.X) ^ n) x) =
        ((sys.S i : Equiv.Perm sys.X) ^ n)
          (((sys.S j : Equiv.Perm sys.X) ^ (g j)) x) :=
      congrArg (fun e : Equiv.Perm sys.X => e x) hp.eq
    rw [sp_run_cons, sp_run_cons, he, ih]

private lemma sp_run_add {k : ℕ} (sys : CommSystem k)
    (g t : Lat k) (L : List (Fin k)) (x : sys.X) :
    sp_run sys (g + t) L x = sp_run sys g L (sp_run sys t L x) := by
  induction L generalizing x with
  | nil => rfl
  | cons j L ih =>
    rw [sp_run_cons, Pi.add_apply, zpow_add, ih, sp_run_cons, sp_run_cons]
    change sp_run sys g L
        (sp_run sys t L (((sys.S j : Equiv.Perm sys.X) ^ (g j))
          (((sys.S j : Equiv.Perm sys.X) ^ (t j)) x))) = _
    rw [sp_run_comm]

private lemma sp_act_add {k : ℕ} (sys : CommSystem k)
    (g t : Lat k) (x : sys.X) :
    actZ sys.S (g + t) x = actZ sys.S g (actZ sys.S t x) :=
  sp_run_add sys g t (List.finRange k) x

private lemma sp_run_zero {k : ℕ} (sys : CommSystem k)
    (L : List (Fin k)) (x : sys.X) :
    sp_run sys 0 L x = x := by
  induction L generalizing x with
  | nil => rfl
  | cons j L ih =>
    rw [sp_run_cons, Pi.zero_apply, zpow_zero, ih]
    rfl

private lemma sp_act_zero {k : ℕ} (sys : CommSystem k) (x : sys.X) :
    actZ sys.S 0 x = x :=
  sp_run_zero sys (List.finRange k) x

private lemma sp_perm_iterate {X : Type*} (e : Equiv.Perm X)
    (n : ℕ) (x : X) : (e ^ n) x = e^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Function.iterate_succ_apply]
    exact ih (e x)

private lemma sp_run_axis {k : ℕ} (sys : CommSystem k)
    (i : Fin k) (n : ℕ) (L : List (Fin k)) (hL : L.Nodup)
    (x : sys.X) :
    sp_run sys (sp_axis i n) L x =
      if i ∈ L then (sys.S i)^[n] x else x := by
  induction L generalizing x with
  | nil => simp [sp_run]
  | cons j L ih =>
    obtain ⟨hj, hL⟩ := List.nodup_cons.mp hL
    rw [sp_run_cons, ih hL]
    by_cases hji : j = i
    · subst j
      simp [sp_axis, hj, zpow_natCast, sp_perm_iterate]
    · simp [sp_axis, hji, Ne.symm hji]

private lemma sp_act_axis {k : ℕ} (sys : CommSystem k)
    (i : Fin k) (n : ℕ) (x : sys.X) :
    actZ sys.S (sp_axis i n) x = (sys.S i)^[n] x := by
  have ht := sp_run_axis sys i n (List.finRange k)
    (List.nodup_finRange k) x
  rw [if_pos (List.mem_finRange i)] at ht
  exact ht

private lemma sp_power_mp {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ)
    (n : ℤ) :
    MeasurePreserving (fun x => ((e : Equiv.Perm X) ^ n) x) μ μ := by
  have hi : MeasurePreserving e.symm μ μ := by
    refine ⟨e.symm.measurable, ?_⟩
    calc
      Measure.map e.symm μ = Measure.map e.symm (Measure.map e μ) := by
        rw [he.map_eq]
      _ = μ := by
        rw [Measure.map_map e.symm.measurable e.measurable]
        have hid : e.symm ∘ e = (id : X → X) := by
          funext x
          exact e.symm_apply_apply x
        rw [hid, Measure.map_id]
  have aux : ∀ t : Equiv.Perm X, MeasurePreserving t μ μ →
      ∀ m : ℕ, MeasurePreserving (fun x => (t ^ m) x) μ μ := by
    intro t ht m
    induction m with
    | zero =>
      rw [pow_zero]
      exact MeasurePreserving.id μ
    | succ m ih =>
      rw [pow_succ]
      exact ih.comp ht
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_coe, zpow_natCast]
    exact aux _ he m
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow]
    exact aux _ hi (m + 1)

private lemma sp_act_mp {k : ℕ} (sys : CommSystem k) (g : Lat k) :
    MeasurePreserving (actZ sys.S g) sys.μ sys.μ := by
  have aux : ∀ L : List (Fin k),
      MeasurePreserving (sp_run sys g L) sys.μ sys.μ := by
    intro L
    induction L with
    | nil => exact MeasurePreserving.id _
    | cons j L ih =>
      exact ih.comp (sp_power_mp (sys.S j) (sys.hmp j) (g j))
  exact aux (List.finRange k)

private lemma sp_translate_add {k : ℕ} (sys : CommSystem k)
    (g t : Lat k) (z : sys.X × NoiseSpace k) :
    sp_translate sys g (sp_translate sys t z) =
      sp_translate sys (g + t) z := by
  apply Prod.ext
  · exact (sp_act_add sys g t z.1).symm
  · funext a
    change z.2 (a + g + t) = z.2 (a + (g + t))
    rw [add_assoc]

private lemma sp_translate_zero {k : ℕ} (sys : CommSystem k)
    (z : sys.X × NoiseSpace k) :
    sp_translate sys 0 z = z := by
  apply Prod.ext
  · exact sp_act_zero sys z.1
  · funext a
    exact congrArg z.2 (add_zero a)

private lemma sp_translate_mp {k : ℕ} (sys : CommSystem k) (g : Lat k) :
    MeasurePreserving (sp_translate sys g)
      (sys.μ.prod (noiseMeasure k)) (sys.μ.prod (noiseMeasure k)) := by
  letI : IsProbabilityMeasure (noiseMeasure k) := sp_noise_probability k
  let e : Equiv.Perm (Lat k) :=
    { toFun := fun a => a + g
      invFun := fun a => a - g
      left_inv := fun a => add_sub_cancel_right a g
      right_inv := fun a => sub_add_cancel a g }
  exact (sp_act_mp sys g).prod (sp_noise_reindex e)

private lemma sp_translate_integral {k : ℕ} (sys : CommSystem k)
    (g : Lat k) {F : sys.X × NoiseSpace k → ℝ} (hF : Measurable F) :
    (∫ z, F (sp_translate sys g z) ∂sys.μ.prod (noiseMeasure k)) =
      ∫ z, F z ∂sys.μ.prod (noiseMeasure k) := by
  have ht := sp_translate_mp sys g
  rw [← integral_map ht.measurable.aemeasurable hF.aestronglyMeasurable,
    ht.map_eq]

private lemma sp_translate_iterate {k : ℕ} (sys : CommSystem k)
    (i : Fin k) (n : ℕ) (z : sys.X × NoiseSpace k) :
    (prodEquiv sys.S sp_noise_shift i)^[n] z =
      sp_translate sys (sp_axis i (n : ℤ)) z := by
  induction n generalizing z with
  | zero =>
    have he : sp_axis i (0 : ℤ) = 0 := by
      funext j
      simp [sp_axis]
    rw [Nat.cast_zero, he, sp_translate_zero]
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    have hone : prodEquiv sys.S sp_noise_shift i z =
        sp_translate sys (sp_axis i 1) z := by
      apply Prod.ext
      · change sys.S i z.1 = actZ sys.S (sp_axis i 1) z.1
        simpa using (sp_act_axis sys i 1 z.1).symm
      · rfl
    rw [hone, sp_translate_add]
    have he : sp_axis i (n : ℤ) + sp_axis i 1 =
        sp_axis i ((n + 1 : ℕ) : ℤ) := by
      funext j
      by_cases hj : j = i <;> simp [sp_axis, hj]
    rw [he]

private lemma sp_noisy_translate {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (a g : Lat k)
    (z : sys.X × NoiseSpace k) :
    noisyBit sys.S c h a (sp_translate sys g z) =
      noisyBit sys.S c h (a + g) z := by
  unfold noisyBit
  rw [sp_act_add] <;> rfl

private def sp_ordered {k : ℕ} (sys : CommSystem k)
    {D : ℕ → Finset (Lat k)} (α : Fin k → ℝ) (q : ℕ)
    (W : SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ)
    (ω : SPDigitSpace D) : Prop :=
  ∀ (p : ℕ) (ω₀ : SPDigitSpace D) (g t : Lat k),
    sp_related q p ω₀ ω t →
    ∃ m : MeasurableSpace (sys.X × NoiseSpace k),
      (∀ (ω' : SPDigitSpace D) (t' : Lat k),
        sp_related q p ω₀ ω' t' →
        sp_height α t' < sp_height α t →
        Measurable[m] (fun z => W (ω', sp_translate sys (g + t') z))) ∧
      (∀ G : sys.X × NoiseSpace k → ℝ, Measurable[m] G →
        ∫ z, W (ω, sp_translate sys (g + t) z) * G z
          ∂sys.μ.prod (noiseMeasure k) = 0)

private def sp_slice_past {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ) (q : ℕ)
    {D : ℕ → Finset (Lat k)} (ω : SPDigitSpace D) :
    MeasurableSpace (sys.X × NoiseSpace k) :=
  MeasurableSpace.comap (fun z => (ω, z)) (sp_past sys h c α q D)

private lemma sp_product_rows {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    {F : X × Y → ℝ} (hm : Measurable F)
    {C : ℝ} (hb : ∀ p, |F p| ≤ C) :
    (∫ p, F p ∂μ.prod ν) = ∫ x, ∫ y, F (x, y) ∂ν ∂μ := by
  let G : X × Y → ℝ := fun p => F p + C
  have hG : Measurable G := hm.add measurable_const
  have hn : ∀ p, 0 ≤ G p := by
    intro p
    unfold G
    linarith [(abs_le.mp (hb p)).1]
  have hGb : ∀ p, |G p| ≤ C + |C| := by
    intro p
    exact (abs_add_le _ _).trans (add_le_add (hb p) le_rfl)
  have he : (∫ p, G p ∂μ.prod ν) =
      ∫ x, ∫ y, G (x, y) ∂ν ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall hn) hG.aestronglyMeasurable,
      sp_nn_iterated μ ν hG hn hGb]
    apply congrArg ENNReal.toReal
    exact lintegral_prod _ hG.ennreal_ofReal.aemeasurable
  apply add_right_cancel (b := C)
  rw [← sp_iterated_add μ ν hm hb]
  calc
    _ = ∫ p, G p ∂μ.prod ν := by
      unfold G
      rw [integral_add (sp_integrable hm hb) (integrable_const C)]
      simp
    _ = _ := he

private lemma sp_clip_zero {X : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {m : MeasurableSpace X} (hm : m ≤ m₀)
    {f : X → ℝ} (hf : Measurable[m₀] f) (hb : ∀ x, |f x| ≤ 1)
    {A : Set X} (hA : MeasurableSet[m] A) :
    (∫ x in A, f x - max (-1 : ℝ) (min 1 (μ[f | m] x)) ∂μ) = 0 := by
  letI : MeasurableSpace X := m₀
  have hi : Integrable f μ := sp_integrable hf hb
  have hlo : μ[(fun _ => (-1 : ℝ)) | m] ≤ᵐ[μ] μ[f | m] :=
    condExp_mono (integrable_const _) hi
      (Filter.Eventually.of_forall fun x => (abs_le.mp (hb x)).1)
  have hup : μ[f | m] ≤ᵐ[μ] μ[(fun _ => (1 : ℝ)) | m] :=
    condExp_mono hi (integrable_const _)
      (Filter.Eventually.of_forall fun x => (abs_le.mp (hb x)).2)
  rw [condExp_const hm] at hlo hup
  calc
    _ = ∫ x in A, f x - μ[f | m] x ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hlo, ae_restrict_of_ae hup] with x hl hu
      change -1 ≤ μ[f | m] x at hl
      change μ[f | m] x ≤ 1 at hu
      rw [min_eq_right hu, max_eq_right hl]
    _ = 0 := by
      rw [integral_sub hi.integrableOn integrable_condExp.integrableOn,
        setIntegral_condExp hm hi hA, sub_self]

private lemma sp_zero_rows {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    {W : X × Y → ℝ} (hm : Measurable W) (hb : ∀ p, |W p| ≤ 2)
    {A : Set (X × Y)} (hA : MeasurableSet A)
    (hz : ∀ s : Set X, MeasurableSet s →
      (∫ p in Prod.fst ⁻¹' s ∩ A, W p ∂μ.prod ν) = 0) :
    ∀ᵐ x ∂μ, (∫ y in (fun y => (x, y)) ⁻¹' A, W (x, y) ∂ν) = 0 := by
  classical
  let F := A.indicator W
  have hFm : Measurable F := hm.indicator hA
  have hFb : ∀ p, |F p| ≤ 2 := by
    intro p
    by_cases hp : p ∈ A
    · simpa [F, hp] using hb p
    · simp [F, hp]
  let R : X → ℝ := fun x => ∫ y, F (x, y) ∂ν
  have hRm : Measurable R := sp_row_meas ν hFm hFb
  have hRi : Integrable R μ := sp_row_integrable μ ν hFm hFb
  have htest : ∀ s : Set X, MeasurableSet s →
      (∫ x, s.indicator R x ∂μ) = 0 := by
    intro s hs
    let B : Set (X × Y) := Prod.fst ⁻¹' s ∩ A
    have hB : MeasurableSet B := (measurable_fst hs).inter hA
    have hBm : Measurable (B.indicator W) := hm.indicator hB
    have hBb : ∀ p, |B.indicator W p| ≤ 2 := by
      intro p
      by_cases hp : p ∈ B
      · simpa [hp] using hb p
      · simp [hp]
    calc
      _ = ∫ x, ∫ y, B.indicator W (x, y) ∂ν ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        by_cases hx : x ∈ s
        · simp [B, F, R, Set.indicator, hx]
        · simp [B, Set.indicator, hx]
      _ = ∫ p, B.indicator W p ∂μ.prod ν :=
        (sp_product_rows μ ν hBm hBb).symm
      _ = 0 := by
        rw [integral_indicator hB]
        exact hz s hs
  let s := {x | 0 ≤ R x}
  have hs : MeasurableSet s := measurableSet_le measurable_const hRm
  have hzero : (∫ x, |R x| ∂μ) = 0 := by
    calc
      _ = ∫ x, s.indicator R x - sᶜ.indicator R x ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        by_cases hx : 0 ≤ R x
        · simp [s, hx, abs_of_nonneg hx]
        · simp [s, hx, abs_of_neg (lt_of_not_ge hx)]
      _ = 0 := by
        rw [integral_sub (hRi.indicator hs) (hRi.indicator hs.compl),
          htest s hs, htest sᶜ hs.compl, sub_zero]
  have hr := (integral_eq_zero_iff_of_nonneg
    (fun x => abs_nonneg (R x)) hRi.abs).mp hzero
  filter_upwards [hr] with x hx
  have hAx : MeasurableSet ((fun y => (x, y)) ⁻¹' A) :=
    (measurable_const.prodMk measurable_id) hA
  rw [← integral_indicator hAx]
  have he : ((fun y => (x, y)) ⁻¹' A).indicator
      (fun y => W (x, y)) = fun y => F (x, y) := by
    funext y
    by_cases hy : (x, y) ∈ A <;> simp [F, hy]
  rw [he]
  exact abs_eq_zero.mp hx

private def sp_meet {X ι : Type*} (A : ι → Set X) (s : Finset ι) :
    Set X := {x | ∀ i ∈ s, x ∈ A i}

private lemma sp_meet_meas {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {A : ι → Set X} (hA : ∀ i, MeasurableSet (A i)) (s : Finset ι) :
    MeasurableSet (sp_meet A s) := by
  have he : sp_meet A s = ⋂ i ∈ s, A i := by
    ext x
    simp [sp_meet]
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hA i

private lemma sp_fibers_meas {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Countable Y]
    {f : X → Y} (h : ∀ y, MeasurableSet (f ⁻¹' {y})) :
    Measurable f := by
  intro s _
  have he : f ⁻¹' s = ⋃ y ∈ s, f ⁻¹' {y} := by
    ext x
    simp
  rw [he]
  exact MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun _ => h y

private lemma sp_disjoint_zero {X ι : Type*}
    [MeasurableSpace X] [Countable ι]
    {μ : Measure X} {f : X → ℝ} (hi : Integrable f μ)
    (A : ι → Set X) (hm : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hz : ∀ i, (∫ x in A i, f x ∂μ) = 0) :
    (∫ x in ⋃ i, A i, f x ∂μ) = 0 := by
  rw [integral_iUnion hm hd hi.integrableOn]
  simp only [hz, tsum_zero]

private lemma sp_meet_zero {X ι : Type*}
    [m₀ : MeasurableSpace X] [Countable ι]
    {μ : Measure X} {f : X → ℝ} (hi : Integrable f μ)
    (A : ι → Set X) (hm : ∀ i, MeasurableSet (A i))
    (hz : ∀ s, (∫ x in sp_meet A s, f x ∂μ) = 0) :
    ∀ t, MeasurableSet[MeasurableSpace.generateFrom (Set.range (sp_meet A))] t →
      (∫ x in t, f x ∂μ) = 0 := by
  classical
  have hle : MeasurableSpace.generateFrom (Set.range (sp_meet A)) ≤ m₀ := by
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨s, rfl⟩
    exact sp_meet_meas hm s
  have hπ : IsPiSystem (Set.range (sp_meet A)) := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
    refine ⟨s ∪ t, ?_⟩
    ext x
    simp [sp_meet, or_imp, forall_and]
  have h₀ : (∫ x, f x ∂μ) = 0 := by
    have he : sp_meet A ∅ = Set.univ := by
      ext x
      simp [sp_meet]
    simpa only [he, Measure.restrict_univ] using hz ∅
  intro t ht
  refine MeasurableSpace.induction_on_inter
    (m := MeasurableSpace.generateFrom (Set.range (sp_meet A)))
    (C := fun u _ => (∫ x in u, f x ∂μ) = 0)
    rfl hπ ?_ ?_ ?_ ?_ t ht
  · simp
  · rintro _ ⟨s, rfl⟩
    exact hz s
  · intro u hu ih
    have h := integral_add_compl (hle u hu) hi
    rw [ih, zero_add] at h
    exact h.trans h₀
  · intro B h₁ h₂ ih
    first
    | exact sp_disjoint_zero hi B (fun n => hle _ (h₂ n)) h₁ ih
    | exact sp_disjoint_zero hi B (fun n => hle _ (h₁ n)) h₂ ih

private lemma sp_mul_zero {X : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {m : MeasurableSpace X} (hle : m ≤ m₀)
    {W : X → ℝ} (hW : Measurable[m₀] W) (hb : ∀ x, |W x| ≤ 2)
    (hz : ∀ A, MeasurableSet[m] A → (∫ x in A, W x ∂μ) = 0)
    {G : X → ℝ} (hG : Measurable[m] G) :
    (∫ x, W x * G x ∂μ) = 0 := by
  classical
  letI : MeasurableSpace X := m₀
  by_cases hi : Integrable (fun x => W x * G x) μ
  · by_contra hne
    let ε : ℝ := |∫ x, W x * G x ∂μ| / 4
    have hε : 0 < ε := div_pos (abs_pos.mpr hne) (by norm_num)
    let t : X → ℤ := fun x => ⌊G x / ε⌋
    let A : ℤ → Set X := fun n => t ⁻¹' {n}
    have hA : ∀ n, MeasurableSet[m] (A n) := by
      intro n
      have he : A n = {x | (n : ℝ) ≤ G x / ε} ∩
          {x | G x / ε < (n : ℝ) + 1} := by
        ext x
        exact Int.floor_eq_iff
      rw [he]
      exact (measurableSet_le measurable_const (hG.div_const ε)).inter
        (measurableSet_lt (hG.div_const ε) measurable_const)
    have ht : Measurable[m] t :=
      @sp_fibers_meas X ℤ m _ _ t hA
    let Q : X → ℝ := fun x => (t x : ℝ) * ε
    have hQ : Measurable[m] Q :=
      (measurable_of_countable (fun n : ℤ => (n : ℝ) * ε)).comp ht
    have happrox : ∀ x, |G x - Q x| ≤ ε := by
      intro x
      have hl : (t x : ℝ) * ε ≤ G x :=
        (le_div_iff₀ hε).mp (Int.floor_le _)
      have hu : G x < ((t x : ℝ) + 1) * ε :=
        (div_lt_iff₀ hε).mp (Int.lt_floor_add_one _)
      unfold Q
      rw [abs_of_nonneg (sub_nonneg.mpr hl)]
      linarith
    let E : X → ℝ := fun x => W x * G x - W x * Q x
    have hEm : Measurable[m₀] E :=
      (hW.mul (hG.mono hle le_rfl)).sub (hW.mul (hQ.mono hle le_rfl))
    have hEb : ∀ x, |E x| ≤ 2 * ε := by
      intro x
      unfold E
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (hb x) (happrox x) (abs_nonneg _) (by norm_num)
    have hiQ : Integrable (fun x => W x * Q x) μ := by
      have he : (fun x => W x * Q x) =
          (fun x => W x * G x) - E := by
        funext x
        simp [E]
      rw [he]
      exact hi.sub (sp_integrable hEm hEb)
    have hd : Pairwise (fun n l => Disjoint (A n) (A l)) := by
      intro n l hnl
      apply Set.disjoint_left.mpr
      intro x hx hy
      change t x = n at hx
      change t x = l at hy
      exact hnl (hx.symm.trans hy)
    have hu : (⋃ n, A n) = Set.univ := by
      ext x
      simp [A]
    have hq : ∀ n, (∫ x in A n, W x * Q x ∂μ) = 0 := by
      intro n
      calc
        _ = ∫ x in A n, W x * ((n : ℝ) * ε) ∂μ := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem (hle _ (hA n))] with x hx
          change t x = n at hx
          simp only [Q, hx]
        _ = 0 := by rw [integral_mul_const, hz _ (hA n), zero_mul]
    have hzQ := sp_disjoint_zero hiQ A (fun n => hle _ (hA n)) hd hq
    rw [hu, Measure.restrict_univ] at hzQ
    have herr := sp_abs_integral μ hEm hEb
    unfold E at herr
    rw [integral_sub hi hiQ, hzQ, sub_zero] at herr
    unfold ε at herr hε
    linarith
  · exact integral_undef hi

set_option maxHeartbeats 1200000 in
private lemma sp_slice_orthogonal {k : ℕ} (hk : 1 ≤ k)
    (sys : CommSystem k) {h : sys.X → ℝ} (hh : Measurable h)
    (c : ℝ) (α : Fin k → ℝ) (q : ℕ)
    (D : ℕ → Finset (Lat k)) (hD : AdmissibleDigits k D) :
    ∀ᵐ ω ∂sp_digit_measure D,
      ∀ G : sys.X × NoiseSpace k → ℝ,
        Measurable[sp_slice_past sys h c α q ω] G →
        ∫ z, sp_W sys h c α q D (ω, z) * G z
          ∂sys.μ.prod (noiseMeasure k) = 0 := by
  classical
  letI : IsProbabilityMeasure (noiseMeasure k) := sp_noise_probability k
  letI : IsProbabilityMeasure (sp_digit_measure D) :=
    sp_digit_probability hk hD
  let μ := sys.μ.prod (noiseMeasure k)
  let ρ := sp_digit_measure D
  let W := sp_W sys h c α q D
  let Y : (ℕ × Lat k) → SPDigitSpace D × (sys.X × NoiseSpace k) → Bit :=
    fun a z => if sp_offset q z.1 a.1 a.2 ∧ sp_height α a.2 < 0 then
      noisyBit sys.S c h a.2 z.2 else 0
  let C : ((ℕ × Lat k) × Bit) → Set (SPDigitSpace D × (sys.X × NoiseSpace k)) :=
    fun a => Y a.1 ⁻¹' {a.2}
  have hY : ∀ a, Measurable[sp_past sys h c α q D, ⊤] (Y a) := by
    rintro ⟨n, g⟩
    apply measurable_iff_comap_le.mpr
    unfold sp_past
    exact le_sup_of_le_right (le_iSup_of_le n (le_iSup_of_le g le_rfl))
  have hC : ∀ a, MeasurableSet[sp_past sys h c α q D] (C a) := by
    intro a
    exact hY a.1 (show MeasurableSet[⊤] ({a.2} : Set Bit) from trivial)
  have hle := sp_past_le sys hh c α q D
  have hWm : Measurable W := sp_W_measurable sys hh c α q D
  have hWb : ∀ z, |W z| ≤ 2 := sp_W_bound sys h c α q D
  have ho : Measurable (sp_origin sys h c D) :=
    sp_bitSign_measurable.comp
      ((sp_noisy_measurable sys hh c 0).comp measurable_snd)
  have hz : ∀ A, MeasurableSet[sp_past sys h c α q D] A →
      (∫ z in A, W z ∂ρ.prod μ) = 0 := by
    intro A hA
    exact sp_clip_zero (ρ.prod μ) hle ho
      (fun z => sp_bitSign_bound _) hA
  have htests : ∀ s : Finset ((ℕ × Lat k) × Bit),
      ∀ᵐ ω ∂ρ, (∫ z in (fun z => (ω, z)) ⁻¹' sp_meet C s,
        W (ω, z) ∂μ) = 0 := by
    intro s
    have hs : MeasurableSet[sp_past sys h c α q D] (sp_meet C s) :=
      @sp_meet_meas _ _ (sp_past sys h c α q D) _ C hC s
    apply sp_zero_rows ρ μ hWm hWb (hle _ hs)
    intro B hB
    apply hz
    have hfst : Measurable[sp_past sys h c α q D]
        (Prod.fst : SPDigitSpace D × (sys.X × NoiseSpace k) → SPDigitSpace D) := by
      apply measurable_iff_comap_le.mpr
      unfold sp_past
      exact le_sup_left
    exact (hfst hB).inter hs
  filter_upwards [ae_all_iff.mpr htests] with ω hω
  let T : sys.X × NoiseSpace k → SPDigitSpace D × (sys.X × NoiseSpace k) :=
    fun z => (ω, z)
  let A : ((ℕ × Lat k) × Bit) → Set (sys.X × NoiseSpace k) :=
    fun a => T ⁻¹' C a
  have hTm : Measurable T := measurable_const.prodMk measurable_id
  have hAm : ∀ a, MeasurableSet (A a) :=
    fun a => hTm (hle _ (hC a))
  have hsub : sp_slice_past sys h c α q ω ≤
      MeasurableSpace.generateFrom (Set.range (sp_meet A)) := by
    unfold sp_slice_past
    apply measurable_iff_comap_le.mp
    apply measurable_iff_le_map.mpr
    unfold sp_past
    apply sup_le
    · intro s hs
      obtain ⟨u, hu, rfl⟩ := hs
      change MeasurableSet[MeasurableSpace.generateFrom (Set.range (sp_meet A))]
        ((fun _ : sys.X × NoiseSpace k => ω) ⁻¹' u)
      exact measurable_const hu
    · refine iSup_le fun n => iSup_le fun g => ?_
      have hy : Measurable[MeasurableSpace.generateFrom
          (Set.range (sp_meet A)), ⊤] (Y (n, g) ∘ T) := by
        refine @sp_fibers_meas _ Bit
          (MeasurableSpace.generateFrom (Set.range (sp_meet A)))
          ⊤ _ (Y (n, g) ∘ T) ?_
        intro b
        have he : (Y (n, g) ∘ T) ⁻¹' {b} =
            sp_meet A {((n, g), b)} := by
          ext z
          simp [sp_meet, A, C]
        rw [he]
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨{((n, g), b)}, rfl⟩
      intro s hs
      obtain ⟨u, hu, rfl⟩ := hs
      exact hy hu
  have hgen : MeasurableSpace.generateFrom (Set.range (sp_meet A)) ≤
      (inferInstance : MeasurableSpace (sys.X × NoiseSpace k)) := by
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨s, rfl⟩
    exact sp_meet_meas hAm s
  have hrow : Measurable (fun z => W (ω, z)) := hWm.comp hTm
  have hi : Integrable (fun z => W (ω, z)) μ :=
    sp_integrable hrow (fun z => hWb (ω, z))
  have hzω : ∀ s, (∫ z in sp_meet A s, W (ω, z) ∂μ) = 0 := by
    intro s
    exact hω s
  intro G hG
  exact sp_mul_zero μ hgen hrow (fun z => hWb (ω, z))
    (sp_meet_zero hi A hAm hzω) (hG.mono hsub le_rfl)

private lemma sp_offset_of_lower {k : ℕ} {D : ℕ → Finset (Lat k)}
    {q p : ℕ} {ω₀ ω ω' : SPDigitSpace D} {t t' : Lat k}
    (hr : sp_related q p ω₀ ω t)
    (hr' : sp_related q p ω₀ ω' t')
    (α : Fin k → ℝ) (hlt : sp_height α t' < sp_height α t)
    (a : Lat k) (ha : ∃ n, sp_offset q ω' n a)
    (ha' : sp_height α a ≤ 0) :
    (∃ n, sp_offset q ω n (a + t' - t)) ∧
      sp_height α (a + t' - t) < 0 := by
  constructor
  · apply (sp_offset_union_translate hr _).mpr
    rw [sub_add_cancel]
    exact (sp_offset_union_translate hr' a).mp ha
  · have he := sp_height_add α (a + t' - t) t
    rw [sub_add_cancel, sp_height_add] at he
    linarith

private lemma sp_past_bit {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ) (q : ℕ)
    {D : ℕ → Finset (Lat k)} (ω : SPDigitSpace D)
    (s a : Lat k) (ha : ∃ n, sp_offset q ω n a)
    (hlt : sp_height α a < 0) :
    let m := MeasurableSpace.comap
      (fun z => (ω, sp_translate sys s z)) (sp_past sys h c α q D)
    Measurable[m] (fun z => noisyBit sys.S c h a (sp_translate sys s z)) := by
  classical
  obtain ⟨n, hn⟩ := ha
  let T := fun z => (ω, sp_translate sys s z)
  let m := MeasurableSpace.comap T (sp_past sys h c α q D)
  let Y : SPDigitSpace D × (sys.X × NoiseSpace k) → Bit :=
    fun z => if sp_offset q z.1 n a ∧ sp_height α a < 0 then
      noisyBit sys.S c h a z.2 else 0
  have hY : Measurable[sp_past sys h c α q D] Y := by
    apply measurable_iff_comap_le.mpr
    unfold sp_past
    exact le_sup_of_le_right (le_iSup_of_le n (le_iSup_of_le a le_rfl))
  have hT : Measurable[m, sp_past sys h c α q D] T :=
    measurable_iff_comap_le.mpr le_rfl
  have he : (fun z => noisyBit sys.S c h a (sp_translate sys s z)) =
      Y ∘ T := by
    funext z
    simp [Y, T, hn, hlt]
  rw [he]
  exact hY.comp hT

set_option maxHeartbeats 800000 in
private lemma sp_lower_W {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ)
    {D : ℕ → Finset (Lat k)} {q p : ℕ}
    {ω₀ ω ω' : SPDigitSpace D} {t t' : Lat k}
    (hr : sp_related q p ω₀ ω t)
    (hr' : sp_related q p ω₀ ω' t')
    (hlt : sp_height α t' < sp_height α t) (g : Lat k) :
    let m := MeasurableSpace.comap
      (fun z => (ω, sp_translate sys (g + t) z))
      (sp_past sys h c α q D)
    Measurable[m] (fun z =>
      sp_W sys h c α q D (ω', sp_translate sys (g + t') z)) := by
  classical
  let m := MeasurableSpace.comap
    (fun z => (ω, sp_translate sys (g + t) z))
    (sp_past sys h c α q D)
  let T := fun z => (ω', sp_translate sys (g + t') z)
  have hbit : ∀ a : Lat k, (∃ n, sp_offset q ω' n a) →
      sp_height α a ≤ 0 →
      Measurable[m] (fun z =>
        noisyBit sys.S c h a (sp_translate sys (g + t') z)) := by
    intro a ha ha'
    obtain ⟨hb, hb'⟩ := sp_offset_of_lower hr hr' α hlt a ha ha'
    have hm := sp_past_bit sys h c α q ω (g + t) (a + t' - t) hb hb'
    have he : (fun z => noisyBit sys.S c h a
        (sp_translate sys (g + t') z)) =
        (fun z => noisyBit sys.S c h (a + t' - t)
          (sp_translate sys (g + t) z)) := by
      funext z
      rw [sp_noisy_translate, sp_noisy_translate]
      have he' : a + (g + t') = a + t' - t + (g + t) := by abel
      rw [he']
    rw [he]
    exact hm
  have hT : Measurable[m, sp_past sys h c α q D] T := by
    apply measurable_iff_le_map.mpr
    unfold sp_past
    apply sup_le
    · intro s hs
      obtain ⟨u, hu, rfl⟩ := hs
      change MeasurableSet[m]
        ((fun _ : sys.X × NoiseSpace k => ω') ⁻¹' u)
      exact measurable_const hu
    · refine iSup_le fun n => iSup_le fun a => ?_
      let Y : SPDigitSpace D × (sys.X × NoiseSpace k) → Bit :=
        fun z => if sp_offset q z.1 n a ∧ sp_height α a < 0 then
          noisyBit sys.S c h a z.2 else 0
      have hY : Measurable[m] (Y ∘ T) := by
        by_cases ha : sp_offset q ω' n a ∧ sp_height α a < 0
        · have hm := hbit a ⟨n, ha.1⟩ ha.2.le
          simpa only [Y, T, Function.comp_def, if_pos ha] using hm
        · simp only [Y, T, Function.comp_def, if_neg ha]
          exact measurable_const
      intro s hs
      obtain ⟨u, hu, rfl⟩ := hs
      exact hY hu
  have hz : ∃ n, sp_offset q ω' n 0 := by
    refine ⟨0, ?_⟩
    unfold sp_offset
    rw [smul_zero, add_zero]
    exact sp_prefix_mem ω' 0
  have ho : Measurable[m] (sp_origin sys h c D ∘ T) :=
    sp_bitSign_measurable.comp (hbit 0 hz (by simp [sp_height]))
  have he : Measurable[sp_past sys h c α q D]
      ((sp_extended sys D)[sp_origin sys h c D |
        sp_past sys h c α q D]) :=
    stronglyMeasurable_condExp.measurable
  exact ho.sub (measurable_const.max (measurable_const.min (he.comp hT)))

set_option maxHeartbeats 800000 in
private lemma sp_ordered_of_slice {k : ℕ} (sys : CommSystem k)
    {h : sys.X → ℝ} (hh : Measurable h)
    (c : ℝ) (α : Fin k → ℝ) (q : ℕ)
    {D : ℕ → Finset (Lat k)} (ω : SPDigitSpace D)
    (hs : ∀ G : sys.X × NoiseSpace k → ℝ,
      Measurable[sp_slice_past sys h c α q ω] G →
      ∫ z, sp_W sys h c α q D (ω, z) * G z
        ∂sys.μ.prod (noiseMeasure k) = 0) :
    sp_ordered sys α q (sp_W sys h c α q D) ω := by
  intro p ω₀ g t hr
  let s := g + t
  let T := fun z => (ω, sp_translate sys s z)
  refine ⟨MeasurableSpace.comap T (sp_past sys h c α q D), ?_, ?_⟩
  · intro ω' t' hr' hlt
    exact sp_lower_W sys h c α hr hr' hlt g
  · intro G hG
    have hm : MeasurableSpace.comap T (sp_past sys h c α q D) ≤
        (inferInstance : MeasurableSpace (sys.X × NoiseSpace k)) := by
      intro A hA
      obtain ⟨B, hB, rfl⟩ := hA
      have hT : Measurable T :=
        measurable_const.prodMk (sp_translate_measurable sys s)
      exact hT (sp_past_le sys hh c α q D _ hB)
    have hGa : Measurable G := hG.mono hm le_rfl
    let U := sp_translate sys (-s)
    have hU : Measurable[sp_slice_past sys h c α q ω,
        MeasurableSpace.comap T (sp_past sys h c α q D)] U := by
      intro A hA
      obtain ⟨B, hB, rfl⟩ := hA
      refine ⟨B, hB, ?_⟩
      ext z
      simp only [Set.mem_preimage, T, U, sp_translate_add,
        add_neg_cancel, sp_translate_zero]
    let F : sys.X × NoiseSpace k → ℝ :=
      fun z => sp_W sys h c α q D (ω, z) * G (U z)
    have hF : Measurable F :=
      ((sp_W_measurable sys hh c α q D).comp
        (measurable_const.prodMk measurable_id)).mul
          (hGa.comp (sp_translate_measurable sys (-s)))
    have he : (∫ z, F z ∂sys.μ.prod (noiseMeasure k)) = 0 :=
      hs (G ∘ U) (hG.comp hU)
    calc
      _ = ∫ z, F (sp_translate sys s z) ∂sys.μ.prod (noiseMeasure k) := by
        apply integral_congr_ae
        filter_upwards with z
        simp only [F, U, sp_translate_add, neg_add_cancel, sp_translate_zero]
        rfl
      _ = ∫ z, F z ∂sys.μ.prod (noiseMeasure k) :=
        sp_translate_integral sys s hF
      _ = 0 := he

private lemma sp_ordered_ae {k : ℕ} (hk : 1 ≤ k)
    (sys : CommSystem k) {h : sys.X → ℝ} (hh : Measurable h)
    (c : ℝ) (α : Fin k → ℝ) (q : ℕ)
    (D : ℕ → Finset (Lat k)) (hD : AdmissibleDigits k D) :
    ∀ᵐ ω ∂sp_digit_measure D,
      sp_ordered sys α q (sp_W sys h c α q D) ω := by
  filter_upwards [sp_slice_orthogonal hk sys hh c α q D hD] with ω hω
  exact sp_ordered_of_slice sys hh c α q ω hω

private def sp_window {k : ℕ} (i : Fin k) (N : ℕ)
    (u : ℤ) (x : Fin k → ℕ) (v : ℕ) : ℝ :=
  if 1 ≤ u + (v : ℤ) - ∑ j ∈ Finset.univ.erase i, (x j : ℤ) ∧
     u + (v : ℤ) - (∑ j ∈ Finset.univ.erase i, (x j : ℤ)) ≤ (N : ℤ)
  then 1 else 0

private def sp_B {k : ℕ} (sys : CommSystem k)
    {D : ℕ → Finset (Lat k)}
    (W : SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ)
    (i : Fin k) (N : ℕ)
    (ω : (Fin k → ℕ) → ℕ → SPDigitSpace D)
    (u : ℤ) (x : Fin k → ℕ) (v : ℕ)
    (z : sys.X × NoiseSpace k) : ℝ :=
  sp_window i N u x v *
    W (ω x v, sp_translate sys (sp_axis i u + sp_delta i x v) z)

private lemma sp_B_measurable {k : ℕ} (sys : CommSystem k)
    {D : ℕ → Finset (Lat k)}
    {W : SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ}
    (hW : Measurable W) (i : Fin k) (N : ℕ)
    (ω : (Fin k → ℕ) → ℕ → SPDigitSpace D)
    (u : ℤ) (x : Fin k → ℕ) (v : ℕ) :
    Measurable (sp_B sys W i N ω u x v) := by
  exact measurable_const.mul
    (hW.comp (measurable_const.prodMk (sp_translate_measurable sys _)))

private lemma sp_B_bound {k : ℕ} (sys : CommSystem k)
    {D : ℕ → Finset (Lat k)}
    {W : SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ}
    (hW : ∀ z, |W z| ≤ 2) (i : Fin k) (N : ℕ)
    (ω : (Fin k → ℕ) → ℕ → SPDigitSpace D)
    (u : ℤ) (x : Fin k → ℕ) (v : ℕ) (z : sys.X × NoiseSpace k) :
    |sp_B sys W i N ω u x v z| ≤ 2 := by
  unfold sp_B sp_window
  split
  · rw [one_mul]
    exact hW _
  · simp

set_option maxHeartbeats 800000 in
private lemma sp_cube_ortho_lt {k : ℕ} (sys : CommSystem k)
    {D : ℕ → Finset (Lat k)}
    (α : Fin k → ℝ) (hα : ∀ j, 0 < α j)
    (hli : LinearIndependent ℚ α)
    (q p : ℕ)
    (W : SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ)
    (i : Fin k) (N : ℕ) (ω₀ : SPDigitSpace D)
    (ω : (Fin k → ℕ) → ℕ → SPDigitSpace D)
    (u : ℤ) (x y : Fin k → ℕ) (hxy : ∀ j, x j ≠ y j)
    (v w : ℕ) (hvw : v < w)
    (hrv : ∀ a, sp_related q p ω₀ (ω (sp_corner x y a) v)
      (sp_delta i (sp_corner x y a) v))
    (hrw : ∀ a, sp_related q p ω₀ (ω (sp_corner x y a) w)
      (sp_delta i (sp_corner x y a) w))
    (hord : ∀ a, sp_ordered sys α q W (ω (sp_corner x y a) w)) :
    let B := sp_B sys W i N ω u
    ∫ z, sp_cube_product B x y v z * sp_cube_product B x y w z
      ∂sys.μ.prod (noiseMeasure k) = 0 := by
  classical
  let B := sp_B sys W i N ω u
  let C := sp_corner x y
  obtain ⟨a, ha⟩ := sp_max_corner α hli i x y hxy
  let t := sp_delta i (C a) w
  obtain ⟨m, hm, hz⟩ :=
    hord a p ω₀ (sp_axis i u) t (hrw a)
  have hlow : ∀ b, sp_height α (sp_delta i (C b) v) < sp_height α t := by
    intro b
    have hle : sp_height α (sp_horizontal i (C b)) ≤
        sp_height α (sp_horizontal i (C a)) := by
      by_cases hba : b = a
      · subst b
        exact le_rfl
      · exact (ha b hba).le
    have hvw' : (v : ℝ) < (w : ℝ) := by exact_mod_cast hvw
    unfold t
    rw [sp_delta_height, sp_delta_height]
    exact add_lt_add_of_le_of_lt hle (mul_lt_mul_of_pos_left hvw' (hα i))
  have hsame : ∀ b ≠ a,
      sp_height α (sp_delta i (C b) w) < sp_height α t := by
    intro b hba
    unfold t
    rw [sp_delta_height, sp_delta_height]
    exact add_lt_add_left (ha b hba) _
  let S := (Finset.univ : Finset (Fin k → Bool)).erase a
  let G : sys.X × NoiseSpace k → ℝ := fun z =>
    (∏ b : Fin k → Bool, B (C b) v z) *
      ∏ b ∈ S, B (C b) w z
  have hG : Measurable[m] G := by
    have h₁ : ∀ b : Fin k → Bool, Measurable[m] (B (C b) v) := by
      intro b
      exact measurable_const.mul (hm _ _ (hrv b) (hlow b))
    have h₂ : ∀ b ∈ S, Measurable[m] (B (C b) w) := by
      intro b hb
      exact measurable_const.mul
        (hm _ _ (hrw b) (hsame b (Finset.mem_erase.mp hb).1))
    exact (sp_meas_prod Finset.univ
      (fun b => B (C b) v) (fun b _ => h₁ b)).mul
        (sp_meas_prod S (fun b => B (C b) w) h₂)
  let r := sp_window i N u (C a) w
  have hzero := hz G hG
  change (∫ z, sp_cube_product B x y v z * sp_cube_product B x y w z
    ∂sys.μ.prod (noiseMeasure k)) = 0
  calc
    _ = r * ∫ z, W (ω (C a) w, sp_translate sys (sp_axis i u + t) z) *
        G z ∂sys.μ.prod (noiseMeasure k) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      change (∏ b, B (C b) v z) * (∏ b, B (C b) w z) =
        r * (W (ω (C a) w, sp_translate sys (sp_axis i u + t) z) * G z)
      rw [← Finset.mul_prod_erase Finset.univ
        (fun b => B (C b) w z) (Finset.mem_univ a)]
      have he : B (C a) w z =
          r * W (ω (C a) w, sp_translate sys (sp_axis i u + t) z) := rfl
      rw [he]
      unfold G S
      ring
    _ = 0 := by rw [hzero, mul_zero]

private def sp_grid {k : ℕ} {D : ℕ → Finset (Lat k)}
    (i : Fin k) (q p N : ℕ) (δ : ℝ) (P : SPDigitSpace D → Prop)
    (ω₀ : SPDigitSpace D) (I : Fin k → Finset ℕ) (V : Finset ℕ)
    (ω : (Fin k → ℕ) → ℕ → SPDigitSpace D) : Prop :=
  (∀ j, (I j).Nonempty) ∧ V.Nonempty ∧
  (∀ j, 1 ≤ (I j).card * δ) ∧
  (1 ≤ (V.card : ℝ) * δ ^ 2) ∧
  (∀ j, ∀ a ∈ I j, a ≤ 2 * N) ∧
  (∀ v ∈ V, v ≤ 2 * N) ∧
  ∀ x ∈ Fintype.piFinset I, ∀ v ∈ V,
    sp_related q p ω₀ (ω x v) (sp_delta i x v) ∧ P (ω x v)

private lemma sp_grid_ortho {k : ℕ} (sys : CommSystem k)
    {D : ℕ → Finset (Lat k)}
    (α : Fin k → ℝ) (hα : ∀ j, 0 < α j)
    (hli : LinearIndependent ℚ α)
    (q p N : ℕ) (i : Fin k)
    (W : SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ)
    {δ : ℝ} {ω₀ : SPDigitSpace D}
    {I : Fin k → Finset ℕ} {V : Finset ℕ}
    {ω : (Fin k → ℕ) → ℕ → SPDigitSpace D}
    (hgrid : sp_grid i q p N δ (sp_ordered sys α q W) ω₀ I V ω)
    (u : ℤ) :
    let B := sp_B sys W i N ω u
    ∀ x ∈ Fintype.piFinset I, ∀ y ∈ Fintype.piFinset I,
      (∀ j, x j ≠ y j) →
      ∀ v ∈ V, ∀ w ∈ V, v ≠ w →
        ∫ z, sp_cube_product B x y v z * sp_cube_product B x y w z
          ∂sys.μ.prod (noiseMeasure k) = 0 := by
  classical
  obtain ⟨_, _, _, _, _, _, hr⟩ := hgrid
  intro B x hx y hy hxy v hv w hw hvw
  have hmem := fun a => sp_corner_mem hx hy a
  rcases lt_or_gt_of_ne hvw with hlt | hgt
  · exact sp_cube_ortho_lt sys α hα hli q p W i N ω₀ ω u x y hxy v w hlt
      (fun a => (hr _ (hmem a) v hv).1)
      (fun a => (hr _ (hmem a) w hw).1)
      (fun a => (hr _ (hmem a) w hw).2)
  · have h := sp_cube_ortho_lt sys α hα hli q p W i N ω₀ ω u x y hxy w v hgt
      (fun a => (hr _ (hmem a) w hw).1)
      (fun a => (hr _ (hmem a) v hv).1)
      (fun a => (hr _ (hmem a) v hv).2)
    calc
      _ = ∫ z, sp_cube_product B x y w z * sp_cube_product B x y v z
          ∂sys.μ.prod (noiseMeasure k) := by
        apply integral_congr_ae
        filter_upwards with z
        exact mul_comm _ _
      _ = 0 := h

private def sp_score {k : ℕ} (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (i : Fin k)
    {D : ℕ → Finset (Lat k)}
    (W : SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ)
    (N : ℕ) (τ : sys.X × NoiseSpace k → ℝ) (ω : SPDigitSpace D) : ℝ :=
  ∫ z, τ z * multiAvg (prodEquiv sys.S sp_noise_shift)
    (Function.update (fun j (x : sys.X × NoiseSpace k) => f j x.1)
      i (fun x => W (ω, x))) N z ∂sys.μ.prod (noiseMeasure k)

private lemma sp_avg_mul {ι : Type*} (s : Finset ι)
    (a : ℝ) (f : ι → ℝ) :
    sp_avg s (fun x => a * f x) = a * sp_avg s f := by
  unfold sp_avg
  rw [← Finset.mul_sum]
  ring

private lemma sp_avg_nonneg {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) :
    0 ≤ sp_avg s f := by
  exact mul_nonneg (by positivity) (Finset.sum_nonneg hf)

private lemma sp_mul_bound {a b : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 2) : |a * b| ≤ 2 := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) (by norm_num)).trans (by norm_num)

private def sp_factor {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (f : Fin k → X → ℝ)
    (i : Fin k) (n : ℕ) (z : X) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, f j ((S j)^[n] z)

private lemma sp_factor_meas {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (f : Fin k → X → ℝ)
    (hf : ∀ j, Measurable (f j)) (i : Fin k) (n : ℕ) :
    Measurable (sp_factor S f i n) := by
  exact sp_meas_prod (Finset.univ.erase i)
    (fun j z => f j ((S j)^[n] z))
    (fun j _ => (hf j).comp ((S j).measurable.iterate n))

private lemma sp_factor_bound {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (f : Fin k → X → ℝ)
    (hf : ∀ j z, |f j z| ≤ 1) (i : Fin k) (n : ℕ) (z : X) :
    |sp_factor S f i n z| ≤ 1 := by
  have ht := sp_prod_bound (Finset.univ.erase i)
    (fun j => f j ((S j)^[n] z)) (by norm_num : (0 : ℝ) ≤ 1)
    (fun j _ => hf j _)
  simpa only [sp_factor, one_pow] using ht

private lemma sp_updated_expand {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (f : Fin k → X → ℝ)
    (i : Fin k) (Z : X → ℝ) (N : ℕ) (z : X) :
    multiAvg S (Function.update f i Z) N z =
      sp_avg (Finset.Icc 1 N)
        (fun n => sp_factor S f i n z * Z ((S i)^[n] z)) := by
  have hc : (Finset.Icc 1 N).card = N := by simp [Nat.card_Icc]
  unfold multiAvg sp_avg
  rw [hc, one_div]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [← Finset.prod_erase_mul Finset.univ
    (fun j => Function.update f i Z j ((S j)^[n] z))
    (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private def sp_response {X Y : Type*}
    [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (f : Fin k → X → ℝ)
    (i : Fin k) (W : Y × X → ℝ) (N : ℕ) (p : Y × X) : ℝ :=
  sp_avg (Finset.Icc 1 N) (fun n =>
    sp_factor S f i n p.2 * W (p.1, (S i)^[n] p.2))

private lemma sp_response_meas {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (f : Fin k → X → ℝ)
    (hf : ∀ j, Measurable (f j))
    (i : Fin k) (W : Y × X → ℝ) (hm : Measurable W) (N : ℕ) :
    Measurable (sp_response S f i W N) := by
  apply sp_meas_avg (Finset.Icc 1 N)
    (fun n (p : Y × X) =>
      sp_factor S f i n p.2 * W (p.1, (S i)^[n] p.2))
  intro n _
  exact ((sp_factor_meas S f hf i n).comp measurable_snd).mul
    (hm.comp (measurable_fst.prodMk
      (((S i).measurable.iterate n).comp measurable_snd)))

private lemma sp_response_bound {X Y : Type*}
    [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (f : Fin k → X → ℝ)
    (hf : ∀ j z, |f j z| ≤ 1)
    (i : Fin k) (W : Y × X → ℝ) (hb : ∀ p, |W p| ≤ 2)
    (N : ℕ) (p : Y × X) :
    |sp_response S f i W N p| ≤ 2 := by
  by_cases hN : N = 0
  · subst N
    simp [sp_response, sp_avg]
  · have hn : (Finset.Icc 1 N).Nonempty :=
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    apply sp_avg_abs _ hn
    intro n _
    exact sp_mul_bound (sp_factor_bound S f hf i n p.2) (hb _)

private lemma sp_response_mean {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {k : ℕ}
    (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (S : Fin k → X ≃ᵐ X) (f : Fin k → X → ℝ)
    (i : Fin k) (W : Y × X → ℝ) (hm : Measurable W)
    (hb : ∀ p, |W p| ≤ 2) (N : ℕ) (z : X) :
    multiAvg S (Function.update f i
      (fun x => ∫ y, W (y, x) ∂ρ)) N z =
      ∫ y, sp_response S f i W N (y, z) ∂ρ := by
  let F : ℕ → Y → ℝ := fun n y =>
    sp_factor S f i n z * W (y, (S i)^[n] z)
  have hi : ∀ n ∈ Finset.Icc 1 N, Integrable (F n) ρ := by
    intro n _
    have hw : Integrable (fun y => W (y, (S i)^[n] z)) ρ :=
      sp_integrable (hm.comp (measurable_id.prodMk measurable_const))
        (fun y => hb (y, (S i)^[n] z))
    exact hw.const_mul _
  rw [sp_updated_expand]
  change _ = ∫ y, sp_avg (Finset.Icc 1 N) (fun n => F n y) ∂ρ
  rw [(sp_int_avg ρ _ F hi).2]
  unfold F
  simp_rw [integral_const_mul]

private def sp_dual_sign (a : ℝ) : ℝ :=
  if 0 ≤ a then 1 else -1

private lemma sp_dual_sign_mul (a : ℝ) :
    sp_dual_sign a * a = |a| := by
  unfold sp_dual_sign
  split
  · rename_i h
    rw [one_mul, abs_of_nonneg h]
  · rename_i h
    rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

private lemma sp_dual_sign_bound (a : ℝ) :
    |sp_dual_sign a| ≤ 1 := by
  unfold sp_dual_sign
  split <;> norm_num

private lemma sp_dual_sign_meas {X : Type*} [MeasurableSpace X]
    {f : X → ℝ} (hf : Measurable f) :
    Measurable (fun x => sp_dual_sign (f x)) := by
  exact Measurable.ite (measurableSet_le measurable_const hf)
    measurable_const measurable_const

set_option maxHeartbeats 800000 in
private lemma sp_score_duality {k : ℕ} (hk : 1 ≤ k)
    (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (hfm : ∀ j, Measurable (f j))
    (hfbd : ∀ j x, |f j x| ≤ 1)
    (i : Fin k) (D : ℕ → Finset (Lat k)) (hD : AdmissibleDigits k D)
    (W : SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ)
    (hWm : Measurable W) (hWb : ∀ z, |W z| ≤ 2) (N : ℕ) :
    ∃ τ : sys.X × NoiseSpace k → ℝ,
      Measurable τ ∧ (∀ z, |τ z| ≤ 1) ∧
      Measurable (sp_score sys f i W N τ) ∧
      (∀ ω, |sp_score sys f i W N τ ω| ≤ 2) ∧
      (∫ z, |multiAvg (prodEquiv sys.S sp_noise_shift)
        (Function.update (fun j (x : sys.X × NoiseSpace k) => f j x.1)
          i (fun x => ∫ ω, W (ω, x) ∂sp_digit_measure D)) N z|
        ∂sys.μ.prod (noiseMeasure k)) =
        ∫ ω, sp_score sys f i W N τ ω ∂sp_digit_measure D := by
  letI : IsProbabilityMeasure (noiseMeasure k) := sp_noise_probability k
  letI : IsProbabilityMeasure (sp_digit_measure D) :=
    sp_digit_probability hk hD
  let μ := sys.μ.prod (noiseMeasure k)
  let ρ := sp_digit_measure D
  let S := prodEquiv sys.S sp_noise_shift
  let f' : Fin k → sys.X × NoiseSpace k → ℝ := fun j z => f j z.1
  have hf'm : ∀ j, Measurable (f' j) :=
    fun j => (hfm j).comp measurable_fst
  have hf'b : ∀ j z, |f' j z| ≤ 1 := fun j z => hfbd j z.1
  let A := sp_response S f' i W N
  have hAm : Measurable A :=
    sp_response_meas S f' hf'm i W hWm N
  have hAb : ∀ p, |A p| ≤ 2 :=
    sp_response_bound S f' hf'b i W hWb N
  let M : sys.X × NoiseSpace k → ℝ :=
    fun z => ∫ ω, A (ω, z) ∂ρ
  have hMm : Measurable M :=
    sp_row_meas ρ (F := A ∘ Prod.swap)
      (hAm.comp measurable_swap) (fun p => hAb p.swap)
  let τ : sys.X × NoiseSpace k → ℝ := fun z => sp_dual_sign (M z)
  have hτm : Measurable τ := sp_dual_sign_meas hMm
  have hτb : ∀ z, |τ z| ≤ 1 := fun z => sp_dual_sign_bound _
  let F : SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ :=
    fun p => τ p.2 * A p
  have hFm : Measurable F := (hτm.comp measurable_snd).mul hAm
  have hFb : ∀ p, |F p| ≤ 2 :=
    fun p => sp_mul_bound (hτb p.2) (hAb p)
  have hscore : sp_score sys f i W N τ =
      fun ω => ∫ z, F (ω, z) ∂μ := by
    funext ω
    unfold sp_score
    apply integral_congr_ae
    filter_upwards with z
    rw [sp_updated_expand]
    rfl
  refine ⟨τ, hτm, hτb, ?_, ?_, ?_⟩
  · rw [hscore]
    exact sp_row_meas μ hFm hFb
  · intro ω
    rw [hscore]
    exact sp_abs_integral μ
      (hFm.comp (measurable_const.prodMk measurable_id))
      (fun z => hFb (ω, z))
  · rw [hscore, sp_fubini ρ μ hFm hFb]
    apply integral_congr_ae
    filter_upwards with z
    change |multiAvg S (Function.update f' i
      (fun x => ∫ ω, W (ω, x) ∂ρ)) N z| =
        ∫ ω, τ z * A (ω, z) ∂ρ
    rw [sp_response_mean ρ S f' i W hWm hWb N z, integral_const_mul]
    exact (sp_dual_sign_mul (M z)).symm

private def sp_law {k : ℕ} (D : ℕ → Finset (Lat k)) (j : ℕ) :
    Measure (D j) :=
  ((Fintype.card (D j) : ENNReal)⁻¹) •
    (Measure.count : Measure (D j))

private lemma sp_law_prob {k : ℕ} (hk : 1 ≤ k)
    {D : ℕ → Finset (Lat k)} (hD : AdmissibleDigits k D) (j : ℕ) :
    IsProbabilityMeasure (sp_law D j) := by
  constructor
  have hn : Fintype.card (D j) ≠ 0 := by
    rw [Fintype.card_coe]
    have h := sp_digits_two hk hD j
    omega
  have hn' : (Fintype.card (D j) : ENNReal) ≠ 0 := by
    exact_mod_cast hn
  unfold sp_law
  rw [Measure.smul_apply, smul_eq_mul]
  simpa using ENNReal.inv_mul_cancel hn' (ENNReal.natCast_ne_top _)

private lemma sp_count_perm {X : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (e : Equiv.Perm X) (t : Set X) :
    Measure.count (e ⁻¹' t) = Measure.count t := by
  classical
  let s := (e ⁻¹' t).toFinset
  have hs : (↑s : Set X) = e ⁻¹' t := by
    ext x
    simp [s]
  have he : (↑(s.image e) : Set X) = t := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact (show y ∈ e ⁻¹' t by simpa [s] using hy)
    · intro hx
      apply Finset.mem_image.mpr
      exact ⟨e.symm x, by simpa [s] using hx, e.apply_symm_apply x⟩
  calc
    Measure.count (e ⁻¹' t) = Measure.count (↑s : Set X) := by rw [hs]
    _ = Measure.count (↑(s.image e) : Set X) := by
      rw [Measure.count_apply_finset, Measure.count_apply_finset,
        Finset.card_image_of_injective _ e.injective]
    _ = Measure.count t := by rw [he]

private lemma sp_digit_perms {k : ℕ} (hk : 1 ≤ k)
    {D : ℕ → Finset (Lat k)} (hD : AdmissibleDigits k D)
    (e : ∀ j, Equiv.Perm (D j)) :
    MeasurePreserving (fun ω : SPDigitSpace D => fun j => e j (ω j))
      (sp_digit_measure D) (sp_digit_measure D) := by
  classical
  letI : ∀ j, IsProbabilityMeasure (sp_law D j) := sp_law_prob hk hD
  let T : SPDigitSpace D → SPDigitSpace D := fun ω j => e j (ω j)
  have hT : Measurable T := by
    apply measurable_pi_iff.mpr
    intro j
    exact (measurable_of_countable (e j)).comp (measurable_pi_apply j)
  refine ⟨hT, ?_⟩
  change (Measure.infinitePi (sp_law D)).map T =
    Measure.infinitePi (sp_law D)
  apply Measure.eq_infinitePi
  intro s t ht
  have hm : ∀ j ∈ s, MeasurableSet (t j) :=
    fun j _ => (Set.to_countable _).measurableSet
  have hm' : ∀ j ∈ s, MeasurableSet (e j ⁻¹' t j) :=
    fun j _ => (Set.to_countable _).measurableSet
  have he : T ⁻¹' Set.pi (↑s : Set ℕ) t =
      Set.pi (↑s : Set ℕ) (fun j => e j ⁻¹' t j) := by
    ext ω
    rfl
  rw [Measure.map_apply hT (MeasurableSet.pi s.countable_toSet hm), he,
    Measure.infinitePi_pi _ (s := s) (t := fun j => e j ⁻¹' t j) hm']
  apply Finset.prod_congr rfl
  intro j _
  unfold sp_law
  rw [Measure.smul_apply, Measure.smul_apply, sp_count_perm]

private lemma sp_extend_digits {k : ℕ} (hk : 1 ≤ k)
    {D : ℕ → Finset (Lat k)} (hD : AdmissibleDigits k D)
    {ι : Type} (e : ι ↪ ℕ) (a : ι → Lat k)
    (ha : ∀ l, a l ∈ D (e l)) :
    ∃ u : SPDigitSpace D, ∀ l, (u (e l)).val = a l := by
  classical
  have hne : ∀ j, (D j).Nonempty := by
    intro j
    apply Finset.card_pos.mp
    have h := sp_digits_two hk hD j
    omega
  choose d hd using hne
  let g := Function.extend e a d
  have hmem : ∀ j, g j ∈ D j := by
    intro j
    by_cases hj : ∃ l, e l = j
    · obtain ⟨l, rfl⟩ := hj
      unfold g
      rw [e.injective.extend_apply]
      exact ha l
    · unfold g
      rw [Function.extend_apply' _ _ _ hj]
      exact hd j
  refine ⟨fun j => ⟨g j, hmem j⟩, ?_⟩
  intro l
  exact e.injective.extend_apply a d l

private lemma sp_trial_switch {k : ℕ} (hk : 1 ≤ k)
    {D : ℕ → Finset (Lat k)} (hD : AdmissibleDigits k D)
    {ι : Type} (e : ι ↪ ℕ) (a b : ι → Lat k)
    (ha : ∀ l, a l ∈ D (e l)) (hb : ∀ l, b l ∈ D (e l)) :
    ∃ T : SPDigitSpace D → SPDigitSpace D,
      MeasurePreserving T (sp_digit_measure D) (sp_digit_measure D) ∧
      (∀ η, (∀ l, (η (e l)).val = a l) ↔
        (∀ l, (T η (e l)).val = b l)) ∧
      ∀ η j, (∀ l, e l ≠ j) → T η j = η j := by
  classical
  obtain ⟨u, hu⟩ := sp_extend_digits hk hD e a ha
  obtain ⟨v, hv⟩ := sp_extend_digits hk hD e b hb
  let E : ∀ j, Equiv.Perm (D j) := fun j =>
    if ∃ l, e l = j then Equiv.swap (u j) (v j) else Equiv.refl _
  let T : SPDigitSpace D → SPDigitSpace D := fun η j => E j (η j)
  refine ⟨T, sp_digit_perms hk hD E, ?_, ?_⟩
  · intro η
    have hE : ∀ l, E (e l) (u (e l)) = v (e l) := by
      intro l
      simp [E, show ∃ r, e r = e l from ⟨l, rfl⟩]
    constructor
    · intro h l
      have he : η (e l) = u (e l) :=
        Subtype.ext ((h l).trans (hu l).symm)
      change (E (e l) (η (e l))).val = _
      rw [he, hE, hv]
    · intro h l
      have he : E (e l) (η (e l)) = v (e l) :=
        Subtype.ext ((h l).trans (hv l).symm)
      have he' := (E (e l)).injective (he.trans (hE l).symm)
      rw [he', hu]
  · intro η j hj
    have h : ¬ ∃ l, e l = j := by
      rintro ⟨l, hl⟩
      exact hj l hl
    simp [T, E, h]

private lemma sp_cylinder_mass {k : ℕ} (hk : 1 ≤ k)
    {D : ℕ → Finset (Lat k)} (hD : AdmissibleDigits k D)
    {ι : Type} [Fintype ι] (e : ι ↪ ℕ) (a : ι → Lat k)
    (ha : ∀ l, a l ∈ D (e l)) :
    (sp_digit_measure D {η | ∀ l, (η (e l)).val = a l}).toReal =
      ∏ l, ((D (e l)).card : ℝ)⁻¹ := by
  classical
  letI : ∀ j, IsProbabilityMeasure (sp_law D j) := sp_law_prob hk hD
  obtain ⟨u, hu⟩ := sp_extend_digits hk hD e a ha
  let s := Finset.univ.image e
  have he : {η : SPDigitSpace D | ∀ l, (η (e l)).val = a l} =
      Set.pi (↑s : Set ℕ) (fun j => {u j}) := by
    ext η
    constructor
    · intro h j hj
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hj
      exact Subtype.ext ((h l).trans (hu l).symm)
    · intro h l
      have ht : η (e l) = u (e l) :=
        h (e l) (Finset.mem_image_of_mem e (Finset.mem_univ l))
      rw [ht, hu]
  rw [he]
  change (Measure.infinitePi (sp_law D)
    (Set.pi (↑s : Set ℕ) (fun j => {u j}))).toReal = _
  rw [Measure.infinitePi_pi _ (s := s) (t := fun j => {u j})
    (fun j _ => measurableSet_singleton _)]
  unfold s
  rw [Finset.prod_image e.injective.injOn, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro l _
  simp [sp_law, Measure.smul_apply, Measure.count_singleton]

private lemma sp_trial_mgf {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ}
    (A : Fin n → Set X) (hm : ∀ j, MeasurableSet (A j))
    (hp : ∀ s : Finset (Fin n),
      (μ {x | ∀ j ∈ s, x ∈ A j}).toReal =
        ∏ j ∈ s, (μ (A j)).toReal) (t : ℝ) :
    let Z := fun j => (A j).indicator (fun _ => (1 : ℝ))
    (∫ x, Real.exp (t * ∑ j, Z j x) ∂μ) =
      ∏ j, ∫ x, Real.exp (t * Z j x) ∂μ := by
  classical
  let Z := fun j => (A j).indicator (fun _ => (1 : ℝ))
  let E := fun s : Finset (Fin n) => {x | ∀ j ∈ s, x ∈ A j}
  let c := Real.exp t - 1
  have hE : ∀ s, MeasurableSet (E s) := by
    intro s
    exact sp_meet_meas hm s
  have he : ∀ j x, Real.exp (t * Z j x) = c * Z j x + 1 := by
    intro j x
    by_cases h : x ∈ A j <;> simp [Z, c, h]
  have hi : ∀ j, Integrable (Z j) μ :=
    fun j => (integrable_const _).indicator (hm j)
  have hz : ∀ j, (∫ x, Z j x ∂μ) = (μ (A j)).toReal := by
    intro j
    unfold Z
    rw [integral_indicator (hm j), setIntegral_const]
    simp [Measure.real]
  have hsingle : ∀ j, (∫ x, Real.exp (t * Z j x) ∂μ) =
      c * (μ (A j)).toReal + 1 := by
    intro j
    simp_rw [he]
    rw [integral_add ((hi j).const_mul c) (integrable_const _),
      integral_const_mul, hz]
    simp
  let U := fun (s : Finset (Fin n)) (x : X) => ∏ j ∈ s, c * Z j x
  have hu : ∀ s, U s = fun x =>
      (∏ _j ∈ s, c) * (E s).indicator (fun _ => (1 : ℝ)) x := by
    intro s
    funext x
    unfold U
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases h : x ∈ E s
    · rw [Set.indicator_of_mem h]
      exact Finset.prod_eq_one fun j hj => Set.indicator_of_mem (h j hj) _
    · rw [Set.indicator_of_notMem h]
      change ¬ ∀ j ∈ s, x ∈ A j at h
      push_neg at h
      obtain ⟨j, hj, hx⟩ := h
      exact Finset.prod_eq_zero hj (Set.indicator_of_notMem hx _)
  have hUi : ∀ s, Integrable (U s) μ := by
    intro s
    rw [hu]
    exact ((integrable_const _).indicator (hE s)).const_mul _
  have hUint : ∀ s, (∫ x, U s x ∂μ) =
      ∏ j ∈ s, c * (μ (A j)).toReal := by
    intro s
    rw [hu, integral_const_mul, integral_indicator (hE s),
      setIntegral_const, Finset.prod_mul_distrib]
    change _ * ((μ (E s)).toReal * 1) = _
    rw [mul_one]
    exact congrArg (fun r => (∏ _j ∈ s, c) * r) (hp s)
  have hsum : ∀ x, Real.exp (t * ∑ j, Z j x) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset, U s x := by
    intro x
    rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [he]
    rw [Finset.prod_add]
    simp [U]
  change (∫ x, Real.exp (t * ∑ j, Z j x) ∂μ) =
    ∏ j, ∫ x, Real.exp (t * Z j x) ∂μ
  simp_rw [hsum, hsingle]
  rw [integral_finsetSum _ (fun s _ => hUi s), Finset.prod_add]
  simp [hUint]

private def sp_cells_sum {X S : Type} [Fintype S]
    {B : S → Type} [∀ s, Fintype (B s)]
    (C : ∀ s, B s → Set X) (H : ∀ s, B s → X → ℝ) (x : X) : ℝ :=
  ∑ s, ∑ b : B s, (C s b).indicator (H s b) x

private lemma sp_cells_eval {X S : Type} [Fintype S]
    {B : S → Type} [∀ s, Fintype (B s)]
    (C : ∀ s, B s → Set X)
    (hs : ∀ s b t d x, x ∈ C s b → x ∈ C t d → s = t)
    (hb : ∀ s b d x, x ∈ C s b → x ∈ C s d → b = d)
    (H : ∀ s, B s → X → ℝ) (s : S) (b : B s) (x : X)
    (hx : x ∈ C s b) :
    sp_cells_sum C H x = H s b x := by
  classical
  unfold sp_cells_sum
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single b]
    · exact Set.indicator_of_mem hx _
    · intro d _ hd
      exact Set.indicator_of_notMem
        (fun h => hd (hb s d b x h hx)) _
    · simp
  · intro t _ ht
    apply Finset.sum_eq_zero
    intro d _
    exact Set.indicator_of_notMem
      (fun h => ht (hs t d s b x h hx)) _
  · simp

private lemma sp_cells_integral {X S : Type} [MeasurableSpace X]
    [Fintype S] {B : S → Type} [∀ s, Fintype (B s)]
    (μ : Measure X) (C : ∀ s, B s → Set X)
    (hC : ∀ s b, MeasurableSet (C s b))
    (H : ∀ s, B s → X → ℝ) (hi : ∀ s b, Integrable (H s b) μ) :
    (∫ x, sp_cells_sum C H x ∂μ) =
      ∑ s, ∑ b : B s, ∫ x in C s b, H s b x ∂μ := by
  classical
  have h₁ : ∀ s b, Integrable ((C s b).indicator (H s b)) μ :=
    fun s b => (hi s b).indicator (hC s b)
  have h₂ : ∀ s, Integrable
      (fun x => ∑ b : B s, (C s b).indicator (H s b) x) μ :=
    fun s => integrable_finsetSum _ (fun b _ => h₁ s b)
  unfold sp_cells_sum
  rw [integral_finsetSum _ (fun s _ => h₂ s)]
  apply Finset.sum_congr rfl
  intro s _
  rw [integral_finsetSum _ (fun b _ => h₁ s b)]
  apply Finset.sum_congr rfl
  intro b _
  rw [integral_indicator (hC s b)]

set_option maxHeartbeats 800000 in
private lemma sp_cells_average {X S : Type} [MeasurableSpace X]
    [Fintype S] {B : S → Type} [∀ s, Fintype (B s)]
    (hne : ∀ s, Nonempty (B s))
    (μ : Measure X) [IsProbabilityMeasure μ]
    (C : ∀ s, B s → Set X) (hC : ∀ s b, MeasurableSet (C s b))
    (hcover : ∀ x, ∃ s b, x ∈ C s b)
    (hs : ∀ s b t d x, x ∈ C s b → x ∈ C t d → s = t)
    (hb : ∀ s b d x, x ∈ C s b → x ∈ C s d → b = d)
    (T : ∀ s, B s → B s → X → X)
    (hT : ∀ s b d, MeasurePreserving (T s b d) μ μ)
    (hmap : ∀ s b d x, x ∈ C s b ↔ T s b d x ∈ C s d)
    (F : X → ℝ) (hFm : Measurable F) (hFb : ∀ x, |F x| ≤ 2) :
    ∃ G : X → ℝ, Measurable G ∧ (∀ x, |G x| ≤ 2) ∧
      (∫ x, F x ∂μ) = (∫ x, G x ∂μ) ∧
      ∀ s b x, x ∈ C s b →
        G x = sp_avg Finset.univ (fun d => F (T s b d x)) := by
  classical
  let H : ∀ s, B s → X → ℝ :=
    fun s b x => sp_avg Finset.univ (fun d => F (T s b d x))
  let G := sp_cells_sum C H
  have hHm : ∀ s b, Measurable (H s b) := by
    intro s b
    exact sp_meas_avg Finset.univ (fun d => F ∘ T s b d)
      (fun d _ => hFm.comp (hT s b d).measurable)
  have hHb : ∀ s b x, |H s b x| ≤ 2 := by
    intro s b x
    letI := hne s
    exact sp_avg_abs _ Finset.univ_nonempty _ (fun d _ => hFb _)
  have hHi : ∀ s b, Integrable (H s b) μ :=
    fun s b => sp_integrable (hHm s b) (hHb s b)
  have hG : ∀ s b x, x ∈ C s b → G x = H s b x :=
    sp_cells_eval C hs hb H
  have hGm : Measurable G := by
    apply sp_meas_sum Finset.univ
      (fun s x => ∑ b : B s, (C s b).indicator (H s b) x)
    intro s _
    exact sp_meas_sum Finset.univ
      (fun b => (C s b).indicator (H s b))
      (fun b _ => (hHm s b).indicator (hC s b))
  have hGb : ∀ x, |G x| ≤ 2 := by
    intro x
    obtain ⟨s, b, hx⟩ := hcover x
    rw [hG s b x hx]
    exact hHb s b x
  let J := fun s (b : B s) => ∫ x in C s b, F x ∂μ
  have hrow : ∀ s b, (∫ x in C s b, H s b x ∂μ) =
      sp_avg Finset.univ (J s) := by
    intro s b
    have hi : ∀ d ∈ Finset.univ, Integrable
        (fun x => F (T s b d x)) (μ.restrict (C s b)) := by
      intro d _
      exact sp_integrable (hFm.comp (hT s b d).measurable)
        (fun x => hFb _)
    unfold H
    rw [(sp_int_avg (μ.restrict (C s b)) Finset.univ
      (fun d x => F (T s b d x)) hi).2]
    apply congrArg (sp_avg Finset.univ)
    funext d
    have he : C s b = T s b d ⁻¹' C s d := by
      ext x
      exact hmap s b d x
    let U := (C s d).indicator F
    have hU : Measurable U := hFm.indicator (hC s d)
    calc
      _ = ∫ x, U (T s b d x) ∂μ := by
        rw [← integral_indicator (hC s b)]
        apply integral_congr_ae
        filter_upwards with x
        by_cases hx : x ∈ C s b
        · simp [U, hx, (hmap s b d x).mp hx]
        · have hx' := mt (hmap s b d x).mpr hx
          simp [U, hx, hx']
      _ = ∫ x, U x ∂μ := by
        rw [← integral_map (hT s b d).measurable.aemeasurable
          hU.aestronglyMeasurable, (hT s b d).map_eq]
      _ = J s d := integral_indicator (hC s d)
  have hid : sp_cells_sum C (fun _ _ => F) = F := by
    funext x
    obtain ⟨s, b, hx⟩ := hcover x
    exact sp_cells_eval C hs hb (fun _ _ => F) s b x hx
  refine ⟨G, hGm, hGb, ?_, hG⟩
  calc
    (∫ x, F x ∂μ) = ∑ s, ∑ b : B s, J s b := by
      have h := sp_cells_integral μ C hC (fun _ _ => F)
        (fun _ _ => sp_integrable hFm hFb)
      rw [hid] at h
      exact h
    _ = ∑ s, ∑ b : B s, ∫ x in C s b, H s b x ∂μ := by
      apply Finset.sum_congr rfl
      intro s _
      letI := hne s
      simp_rw [hrow]
      rw [Finset.sum_const, nsmul_eq_mul]
      have hn : (((Finset.univ : Finset (B s)).card : ℝ)) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr
          (Finset.univ_nonempty : (Finset.univ : Finset (B s)).Nonempty)).ne'
      unfold sp_avg
      rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    _ = ∫ x, G x ∂μ := (sp_cells_integral μ C hC H hHi).symm

private abbrev SPAddr (k q : ℕ) := Option (Fin k) × Fin q

private abbrev SPChoices {n : ℕ} (k : ℕ) (s : Finset (Fin n)) :=
  Option (Fin k) → s → Bool

private def sp_dir {k : ℕ} (i : Fin k) : Option (Fin k) → Lat k
  | none => basisVec i
  | some j => basisVec j - if j = i then 0 else basisVec i

private lemma sp_dir_pair {k : ℕ} {D : ℕ → Finset (Lat k)}
    (hD : AdmissibleDigits k D) (i : Fin k) (j : Option (Fin k)) (l : ℕ) :
    ∃ u ∈ D l, ∃ v ∈ D l, ∃ a : ℤ, 0 < a ∧ u - v = a • sp_dir i j := by
  cases j with
  | none =>
    simpa [sp_dir, vertexVec] using
      sp_positive_digit_pair hD l 0 i.succ (Fin.succ_pos i).ne
  | some j =>
    by_cases hj : j = i
    · subst j
      simpa [sp_dir, vertexVec] using
        sp_positive_digit_pair hD l 0 i.succ (Fin.succ_pos i).ne
    · have hn : i.succ ≠ j.succ := by
        intro he
        exact hj (Fin.succ_injective _ he).symm
      simpa [sp_dir, vertexVec, hj] using
        sp_positive_digit_pair hD l i.succ j.succ hn

private lemma sp_dir_unit {k : ℕ} (i : Fin k) (j : Option (Fin k)) :
    sp_dir i j (j.getD i) = 1 := by
  cases j with
  | none => simp [sp_dir, basisVec]
  | some j =>
    by_cases hj : j = i <;> simp [sp_dir, basisVec, hj]

private lemma sp_dir_sum {k : ℕ} (i : Fin k) (a : Option (Fin k) → ℕ) :
    (∑ j, (a j : ℤ) • sp_dir i j) =
      sp_delta i (fun j => a (some j)) (a none) := by
  classical
  let F := fun j => (a j : ℤ) • sp_dir i j
  have he : (∑ j ∈ Finset.univ.erase (none : Option (Fin k)), F j) =
      ∑ j : Fin k, F (some j) := by
    symm
    apply Finset.sum_bij (fun j _ => some j)
    · intro j _
      simp
    · intro x _ y _ h
      exact Option.some.inj h
    · intro j hj
      cases j with
      | none => simp at hj
      | some j => exact ⟨j, Finset.mem_univ _, rfl⟩
    · intro j _
      rfl
  have hnone : F none = sp_axis i (a none : ℤ) := by
    funext l
    by_cases hl : l = i <;> simp [F, sp_dir, sp_axis, basisVec, hl]
  have hsome : (∑ j : Fin k, F (some j)) =
      sp_horizontal i (fun j => a (some j)) := by
    funext l
    rw [Finset.sum_apply]
    have ht : ∀ j : Fin k, F (some j) l =
        (if j = l then (a (some j) : ℤ) else 0) -
          (if l = i then (if j = i then 0 else (a (some j) : ℤ)) else 0) := by
      intro j
      by_cases hj : j = i
      · subst j
        simp [F, sp_dir, basisVec, mul_ite, eq_comm]
      · simp only [F, sp_dir, if_neg hj]
        simp [basisVec, mul_sub, mul_ite, eq_comm]
    have hs : (∑ j : Fin k, if j = i then 0 else (a (some j) : ℤ)) =
        ∑ j ∈ Finset.univ.erase i, (a (some j) : ℤ) := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun j => if j = i then 0 else (a (some j) : ℤ)) (Finset.mem_univ i)]
      simp only [if_true, zero_add]
      apply Finset.sum_congr rfl
      intro j hj
      rw [if_neg (Finset.mem_erase.mp hj).1]
    simp_rw [ht]
    rw [Finset.sum_sub_distrib]
    by_cases hl : l = i
    · simp [sp_horizontal, hl, hs]
    · simp [sp_horizontal, hl]
  change (∑ j, F j) = _
  rw [← Finset.add_sum_erase Finset.univ F (Finset.mem_univ none),
    he, hnone, hsome, sp_delta, add_comm]

private def sp_read {k n q : ℕ} {D : ℕ → Finset (Lat k)}
    (e : (Fin n × SPAddr k q) ↪ ℕ) (r : Fin n)
    (η : SPDigitSpace D) (a : SPAddr k q) : Lat k :=
  (η (e (r, a))).val

private lemma sp_read_meas {k n q : ℕ} (D : ℕ → Finset (Lat k))
    (e : (Fin n × SPAddr k q) ↪ ℕ) (r : Fin n) :
    Measurable (sp_read (D := D) e r) := by
  apply measurable_pi_iff.mpr
  intro a
  exact measurable_subtype_coe.comp (measurable_pi_apply (e (r, a)))

private def sp_selected {k n q : ℕ}
    (e : (Fin n × SPAddr k q) ↪ ℕ) (s : Finset (Fin n)) :
    (s × SPAddr k q) ↪ ℕ where
  toFun a := e (a.1.val, a.2)
  inj' := by
    rintro ⟨r, a⟩ ⟨t, b⟩ h
    have h' : (r.val, a) = (t.val, b) := e.injective h
    obtain ⟨hrt, hab⟩ := Prod.mk.inj h'
    exact Prod.ext (Subtype.ext hrt) hab

private def sp_cell {k n q : ℕ} {D : ℕ → Finset (Lat k)}
    (e : (Fin n × SPAddr k q) ↪ ℕ)
    (w : Fin n → (Option (Fin k) → Bool) → SPAddr k q → Lat k)
    (s : Finset (Fin n)) (b : SPChoices k s) : Set (SPDigitSpace D) :=
  {η | (∀ r : s, sp_read e r.val η = w r.val (fun j => b j r)) ∧
    ∀ r ∉ s, sp_read e r η ∉ Set.range (w r)}

private lemma sp_cell_meas {k n q : ℕ} (D : ℕ → Finset (Lat k))
    (e : (Fin n × SPAddr k q) ↪ ℕ)
    (w : Fin n → (Option (Fin k) → Bool) → SPAddr k q → Lat k)
    (s : Finset (Fin n)) (b : SPChoices k s) :
    MeasurableSet (sp_cell (D := D) e w s b) := by
  let R := fun η : SPDigitSpace D => fun r => sp_read e r η
  have hR : Measurable R := measurable_pi_iff.mpr (sp_read_meas D e)
  let A : Set (Fin n → SPAddr k q → Lat k) :=
    {y | (∀ r : s, y r.val = w r.val (fun j => b j r)) ∧
      ∀ r ∉ s, y r ∉ Set.range (w r)}
  exact hR (Set.to_countable A).measurableSet

private lemma sp_cell_cover {k n q : ℕ} {D : ℕ → Finset (Lat k)}
    (e : (Fin n × SPAddr k q) ↪ ℕ)
    (w : Fin n → (Option (Fin k) → Bool) → SPAddr k q → Lat k)
    (η : SPDigitSpace D) :
    ∃ s b, η ∈ sp_cell e w s b := by
  classical
  let s := Finset.univ.filter (fun r => sp_read e r η ∈ Set.range (w r))
  have h : ∀ r : s, ∃ a, w r.val a = sp_read e r.val η :=
    fun r => (Finset.mem_filter.mp r.property).2
  choose a ha using h
  refine ⟨s, fun j r => a r j, fun r => (ha r).symm, ?_⟩
  intro r hr h'
  exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)

private lemma sp_cell_set_unique {k n q : ℕ} {D : ℕ → Finset (Lat k)}
    (e : (Fin n × SPAddr k q) ↪ ℕ)
    (w : Fin n → (Option (Fin k) → Bool) → SPAddr k q → Lat k)
    (s : Finset (Fin n)) (b : SPChoices k s)
    (t : Finset (Fin n)) (d : SPChoices k t)
    (η : SPDigitSpace D) (hs : η ∈ sp_cell e w s b)
    (ht : η ∈ sp_cell e w t d) : s = t := by
  ext r
  constructor
  · intro hr
    by_contra hn
    exact ht.2 r hn ⟨_, (hs.1 ⟨r, hr⟩).symm⟩
  · intro hr
    by_contra hn
    exact hs.2 r hn ⟨_, (ht.1 ⟨r, hr⟩).symm⟩

private lemma sp_cell_bits_unique {k n q : ℕ} {D : ℕ → Finset (Lat k)}
    (e : (Fin n × SPAddr k q) ↪ ℕ)
    (w : Fin n → (Option (Fin k) → Bool) → SPAddr k q → Lat k)
    (hw : ∀ r, Function.Injective (w r))
    (s : Finset (Fin n)) (b d : SPChoices k s)
    (η : SPDigitSpace D) (hb : η ∈ sp_cell e w s b)
    (hd : η ∈ sp_cell e w s d) : b = d := by
  funext j r
  exact congrFun (hw r.val ((hb.1 r).symm.trans (hd.1 r))) j

private lemma sp_cell_switch {k n q : ℕ} (hk : 1 ≤ k)
    {D : ℕ → Finset (Lat k)} (hD : AdmissibleDigits k D)
    (e : (Fin n × SPAddr k q) ↪ ℕ)
    (w : Fin n → (Option (Fin k) → Bool) → SPAddr k q → Lat k)
    (hw : ∀ r b a, w r b a ∈ D (e (r, a)))
    (s : Finset (Fin n)) (b d : SPChoices k s) :
    ∃ T : SPDigitSpace D → SPDigitSpace D,
      MeasurePreserving T (sp_digit_measure D) (sp_digit_measure D) ∧
      (∀ η, η ∈ sp_cell e w s b ↔ T η ∈ sp_cell e w s d) ∧
      ∀ η j, (∀ a, sp_selected e s a ≠ j) → T η j = η j := by
  classical
  let g := sp_selected e s
  let U : SPChoices k s → s × SPAddr k q → Lat k :=
    fun c a => w a.1.val (fun j => c j a.1) a.2
  obtain ⟨T, hT, hpair, hoff⟩ := sp_trial_switch hk hD g (U b) (U d)
    (fun a => hw _ _ _) (fun a => hw _ _ _)
  have he : ∀ c : SPChoices k s, ∀ η : SPDigitSpace D,
      (∀ r : s, sp_read e r.val η = w r.val (fun j => c j r)) ↔
        ∀ a, (η (g a)).val = U c a := by
    intro c η
    constructor
    · intro h a
      exact congrFun (h a.1) a.2
    · intro h r
      funext a
      exact h (r, a)
  have hread : ∀ η r, r ∉ s → sp_read e r (T η) = sp_read e r η := by
    intro η r hr
    funext a
    unfold sp_read
    rw [hoff]
    intro l hl
    have ht : (l.1.val, l.2) = (r, a) := e.injective hl
    have hr' := congrArg Prod.fst ht
    change l.1.val = r at hr'
    exact hr (hr' ▸ l.1.property)
  refine ⟨T, hT, ?_, hoff⟩
  intro η
  change ((_ ∧ _) ↔ (_ ∧ _))
  rw [he, he, hpair]
  apply and_congr_right
  intro _
  constructor
  · intro h r hr
    rw [hread η r hr]
    exact h r hr
  · intro h r hr
    have ht := h r hr
    rw [hread η r hr] at ht
    exact ht

private lemma sp_prefix_unique {k : ℕ} {D : ℕ → Finset (Lat k)}
    (hD : AdmissibleDigits k D) {p q : ℕ} {ω₀ ω ω' : SPDigitSpace D}
    {t : Lat k} (h : sp_related q p ω₀ ω t)
    (h' : sp_related q p ω₀ ω' t) : ω = ω' := by
  have he : sp_prefix ω p = sp_prefix ω' p := by
    have ht := congrArg (fun u => u + sp_prefix ω₀ p)
      (h.2.trans h'.2.symm)
    simpa using ht
  have hu : (fun j : Fin p => (ω j.val).val) ∈
      Fintype.piFinset (fun j : Fin p => D j.val) :=
    Fintype.mem_piFinset.mpr fun j => (ω j.val).property
  have hv : (fun j : Fin p => (ω' j.val).val) ∈
      Fintype.piFinset (fun j : Fin p => D j.val) :=
    Fintype.mem_piFinset.mpr fun j => (ω' j.val).property
  have hh := hD.2.2.1 p hu hv he
  funext j
  by_cases hj : j < p
  · exact Subtype.ext (congrFun hh ⟨j, hj⟩)
  · exact (h.1 j (by omega)).trans (h'.1 j (by omega)).symm

private lemma sp_coordinate_radius {k : ℕ} {D : ℕ → Finset (Lat k)}
    (ω : SPDigitSpace D) (p : ℕ) (j : Fin k) :
    (sp_prefix ω p j).natAbs ≤ digitRadius D p := by
  induction p with
  | zero =>
    simp [sp_prefix, digitRadius]
  | succ p ih =>
    have h₁ : ((ω p).val j).natAbs ≤ latSupNorm (ω p).val :=
      Finset.le_sup (f := fun l => ((ω p).val l).natAbs)
        (Finset.mem_univ j)
    have h₂ : latSupNorm (ω p).val ≤ (D p).sup latSupNorm :=
      Finset.le_sup (f := latSupNorm) (ω p).property
    rw [sp_prefix_succ, Pi.add_apply]
    unfold digitRadius at ih ⊢
    rw [Finset.sum_range_succ, ← add_assoc]
    exact (Int.natAbs_add_le _ _).trans
      (Nat.add_le_add ih (h₁.trans h₂))

private lemma sp_related_bound {k : ℕ} {D : ℕ → Finset (Lat k)}
    {q p N : ℕ} (hq : 1 ≤ q) (hN : digitRadius D p ≤ N)
    {ω₀ ω : SPDigitSpace D} {t : Lat k}
    (hr : sp_related q p ω₀ ω t) (j : Fin k) (a : ℕ)
    (ha : t j = (a : ℤ)) : a ≤ 2 * N := by
  have h₁ := (sp_coordinate_radius ω p j).trans hN
  have h₂ := (sp_coordinate_radius ω₀ p j).trans hN
  have he := congrFun hr.2 j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ha] at he
  have hq' : (1 : ℤ) ≤ q := by omega
  have ht := mul_le_mul_of_nonneg_right hq' (Int.ofNat_nonneg a)
  omega

private def sp_amount {n : ℕ} (s : Finset (Fin n))
    (a : Fin n → ℕ) (b : s → Bool) : ℕ :=
  ∑ r : s, if b r then a r.val else 0

private def sp_coords {k n : ℕ} {s : Finset (Fin n)}
    (A : Option (Fin k) → (s → Bool) → ℕ) (b : SPChoices k s) :
    (Fin k → ℕ) × ℕ :=
  (fun j => A (some j) (b (some j)), A none (b none))

private def sp_displacement {k n : ℕ} {s : Finset (Fin n)}
    (i : Fin k) (A : Option (Fin k) → (s → Bool) → ℕ)
    (b : SPChoices k s) : Lat k :=
  sp_delta i (sp_coords A b).1 (sp_coords A b).2

private lemma sp_single_displacement {k n : ℕ} {s : Finset (Fin n)}
    (i : Fin k) (A : Option (Fin k) → (s → Bool) → ℕ)
    (hA : ∀ j, A j (fun _ => false) = 0)
    (j : Option (Fin k)) (v : s → Bool) :
    sp_displacement i A
      (Function.update (fun _ _ => false) j v) =
        (A j v : ℤ) • sp_dir i j := by
  classical
  let b : SPChoices k s := Function.update (fun _ _ => false) j v
  let a := fun l => A l (b l)
  change sp_delta i (fun l => a (some l)) (a none) = _
  rw [← sp_dir_sum]
  rw [Finset.sum_eq_single j]
  · simp [a, b]
  · intro l _ hl
    simp [a, b, hl, hA]
  · simp

private lemma sp_avg_product {X Y : Type} (H : Finset X) (V : Finset Y)
    (f : X × Y → ℝ) :
    sp_avg (H ×ˢ V) f = sp_avg H (fun x => sp_avg V (fun v => f (x, v))) := by
  classical
  unfold sp_avg
  rw [Finset.card_product, Nat.cast_mul, mul_inv_rev, Finset.sum_product,
    ← Finset.mul_sum]
  ring

set_option maxHeartbeats 1000000 in
private lemma sp_grid_from_choices {k n : ℕ}
    (i : Fin k) {q p N : ℕ} (hq : 1 ≤ q)
    {D : ℕ → Finset (Lat k)} (hD : AdmissibleDigits k D)
    (hN : digitRadius D p ≤ N)
    (s : Finset (Fin n)) (A : Option (Fin k) → (s → Bool) → ℕ)
    (hA : ∀ j, A j (fun _ => false) = 0)
    (Ω : SPChoices k s → SPDigitSpace D)
    (hinj : Function.Injective Ω)
    (ω₀ : SPDigitSpace D)
    (hr : ∀ b, sp_related q p ω₀ (Ω b) (sp_displacement i A b))
    (P : SPDigitSpace D → Prop) (hP : ∀ b, P (Ω b))
    (F : SPDigitSpace D → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hsize : 1 ≤ ((2 ^ s.card : ℕ) : ℝ) * δ ^ 2) :
    ∃ (I : Fin k → Finset ℕ) (V : Finset ℕ)
      (ω : (Fin k → ℕ) → ℕ → SPDigitSpace D),
      sp_grid i q p N δ P ω₀ I V ω ∧
      sp_avg Finset.univ (fun b => F (Ω b)) =
        sp_avg (Fintype.piFinset I) (fun x => sp_avg V (fun v => F (ω x v))) := by
  classical
  let Z : SPChoices k s := fun _ _ => false
  have hcoord : Function.Injective (sp_coords A) := by
    intro b d he
    have ht : sp_displacement i A b = sp_displacement i A d := by
      unfold sp_displacement
      rw [he]
    apply hinj
    apply sp_prefix_unique hD (hr b)
    rw [ht]
    exact hr d
  have hAi : ∀ j, Function.Injective (A j) := by
    intro j b d he
    let u : SPChoices k s := Function.update Z j b
    let v : SPChoices k s := Function.update Z j d
    have ht : sp_displacement i A u = sp_displacement i A v := by
      unfold u v Z
      rw [sp_single_displacement i A hA, sp_single_displacement i A hA, he]
    have huv : u = v := by
      apply hinj
      apply sp_prefix_unique hD (hr u)
      rw [ht]
      exact hr v
    simpa [u, v] using congrFun huv j
  have hbound : ∀ j b, A j b ≤ 2 * N := by
    intro j b
    let u : SPChoices k s := Function.update Z j b
    apply sp_related_bound hq hN (hr u) (j.getD i)
    unfold u Z
    rw [sp_single_displacement i A hA]
    simp [Pi.smul_apply, sp_dir_unit]
  let L := fun j => Finset.univ.image (A j)
  let I := fun j : Fin k => L (some j)
  let V := L none
  let H := Fintype.piFinset I
  have hL : ∀ j, (L j).Nonempty := by
    intro j
    exact Finset.univ_nonempty.image _
  have hcard : ∀ j, (L j).card = 2 ^ s.card := by
    intro j
    unfold L
    rw [Finset.card_image_of_injective _ (hAi j)]
    simp [Fintype.card_fun]
  have hLN : ∀ j, ∀ a ∈ L j, a ≤ 2 * N := by
    intro j a ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact hbound j b
  have hLsize : ∀ j, 1 ≤ ((L j).card : ℝ) * δ := by
    intro j
    rw [hcard]
    apply hsize.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  have himage : Finset.univ.image (sp_coords A) = H ×ˢ V := by
    ext z
    constructor
    · intro hz
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hz
      apply Finset.mem_product.mpr
      constructor
      · apply Fintype.mem_piFinset.mpr
        intro j
        exact Finset.mem_image_of_mem (A (some j)) (Finset.mem_univ _)
      · exact Finset.mem_image_of_mem (A none) (Finset.mem_univ _)
    · intro hz
      obtain ⟨hx, hv⟩ := Finset.mem_product.mp hz
      have hxs : ∀ j, ∃ b, A (some j) b = z.1 j := by
        intro j
        obtain ⟨b, _, hb⟩ := Finset.mem_image.mp
          (Fintype.mem_piFinset.mp hx j)
        exact ⟨b, hb⟩
      choose a ha using hxs
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hv
      let d : SPChoices k s := fun j => Option.casesOn j b a
      refine Finset.mem_image.mpr ⟨d, Finset.mem_univ _, ?_⟩
      exact Prod.ext (funext ha) hb
  let U := Function.extend (sp_coords A) Ω (fun _ => ω₀)
  let ω := fun x v => U (x, v)
  have hU : ∀ b, U (sp_coords A b) = Ω b :=
    fun b => hcoord.extend_apply Ω (fun _ => ω₀) b
  refine ⟨I, V, ω, ?_, ?_⟩
  · refine ⟨fun j => hL (some j), hL none,
      fun j => hLsize (some j), ?_,
      fun j => hLN (some j), hLN none, ?_⟩
    · unfold V
      rw [hcard]
      exact hsize
    · intro x hx v hv
      have hmem : (x, v) ∈ Finset.univ.image (sp_coords A) := by
        rw [himage]
        exact Finset.mem_product.mpr ⟨hx, hv⟩
      obtain ⟨b, _, he⟩ := Finset.mem_image.mp hmem
      have hw : ω x v = Ω b := by
        change U (x, v) = _
        rw [← he, hU]
      rw [hw]
      have ht := hr b
      unfold sp_displacement at ht
      rw [he] at ht
      exact ⟨ht, hP b⟩
  · calc
      _ = sp_avg (Finset.univ.image (sp_coords A)) (fun z => F (U z)) := by
        unfold sp_avg
        rw [Finset.card_image_of_injective _ hcoord,
          Finset.sum_image hcoord.injOn]
        simp_rw [hU]
      _ = sp_avg (H ×ˢ V) (fun z => F (U z)) := by rw [himage]
      _ = _ := sp_avg_product H V (fun z => F (U z))

private lemma sp_selected_sum {k n q p : ℕ}
    {D : ℕ → Finset (Lat k)}
    (e : (Fin n × SPAddr k q) ↪ ℕ) (he : ∀ a, e a < p)
    (s : Finset (Fin n)) (η ξ : SPDigitSpace D)
    (hoff : ∀ j, (∀ a, sp_selected e s a ≠ j) → η j = ξ j) :
    sp_prefix η p - sp_prefix ξ p =
      ∑ r : s, ∑ j : Option (Fin k), ∑ l : Fin q,
        (sp_read e r.val η (j, l) - sp_read e r.val ξ (j, l)) := by
  classical
  let g := sp_selected e s
  let f : s × SPAddr k q → Fin p :=
    fun a => ⟨g a, he (a.1.val, a.2)⟩
  have hf : Function.Injective f := by
    intro a b h
    exact g.injective (congrArg Fin.val h)
  let U := fun j : Fin p => (η j.val).val - (ξ j.val).val
  have hsum : (∑ j ∈ Finset.univ.image f, U j) = ∑ j, U j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have ho : ∀ a, g a ≠ j.val := by
      intro a ha
      exact hj (Finset.mem_image.mpr
        ⟨a, Finset.mem_univ _, Fin.ext ha⟩)
    unfold U
    rw [hoff j.val ho, sub_self]
  unfold sp_prefix
  rw [← Finset.sum_sub_distrib]
  change (∑ j, U j) = _
  rw [← hsum, Finset.sum_image hf.injOn]
  simp only [Fintype.sum_prod_type]
  rfl

private lemma sp_choice_sum {k n q : ℕ} (i : Fin k)
    (s : Finset (Fin n)) (a : Fin n → Option (Fin k) → ℕ)
    (b : SPChoices k s) :
    (∑ r : s, ∑ j : Option (Fin k),
      if b j r then ((q : ℤ) * (a r.val j : ℤ)) • sp_dir i j else 0) =
      (q : ℤ) • sp_displacement i
        (fun j => sp_amount s (fun r => a r j)) b := by
  classical
  let A := fun j => sp_amount s (fun r => a r j)
  let v := fun j => A j (b j)
  change _ = (q : ℤ) • sp_delta i (fun j => v (some j)) (v none)
  rw [← sp_dir_sum, Finset.smul_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hv : (v j : ℤ) =
      ∑ r : s, if b j r then (a r.val j : ℤ) else 0 := by
    simp [v, A, sp_amount]
  rw [hv, Finset.sum_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  cases h : b j r <;> simp [h, mul_smul]

set_option maxHeartbeats 800000 in
private lemma sp_choice_related {k n q p : ℕ} (i : Fin k)
    {D : ℕ → Finset (Lat k)}
    (e : (Fin n × SPAddr k q) ↪ ℕ) (he : ∀ a, e a < p)
    (w : Fin n → (Option (Fin k) → Bool) → SPAddr k q → Lat k)
    (a : Fin n → Option (Fin k) → ℕ)
    (hdiff : ∀ r b j,
      (∑ l : Fin q, w r b (j, l)) -
        (∑ l : Fin q, w r (fun _ => false) (j, l)) =
      if b j then ((q : ℤ) * (a r j : ℤ)) • sp_dir i j else 0)
    (s : Finset (Fin n)) (Ω : SPChoices k s → SPDigitSpace D)
    (hΩ : ∀ b, Ω b ∈ sp_cell e w s b)
    (hoff : ∀ b d j, (∀ l, sp_selected e s l ≠ j) → Ω b j = Ω d j)
    (b : SPChoices k s) :
    sp_related q p (Ω (fun _ _ => false)) (Ω b)
      (sp_displacement i (fun j => sp_amount s (fun r => a r j)) b) := by
  let z : SPChoices k s := fun _ _ => false
  constructor
  · intro j hj
    apply hoff
    intro l hl
    have hlt : sp_selected e s l < p := he (l.1.val, l.2)
    omega
  · rw [sp_selected_sum e he s (Ω b) (Ω z) (hoff b z),
      ← sp_choice_sum i s a b]
    apply Finset.sum_congr rfl
    intro r _
    rw [(hΩ b).1 r, (hΩ z).1 r]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_sub_distrib]
    exact hdiff r.val (fun j => b j r) j

private lemma sp_make_words {k n q : ℕ} (i : Fin k) (hq : 1 ≤ q)
    {D : ℕ → Finset (Lat k)} (hD : AdmissibleDigits k D)
    (e : (Fin n × SPAddr k q) ↪ ℕ) :
    ∃ (w : Fin n → (Option (Fin k) → Bool) → SPAddr k q → Lat k)
      (a : Fin n → Option (Fin k) → ℕ),
      (∀ r b l, w r b l ∈ D (e (r, l))) ∧
      (∀ r, Function.Injective (w r)) ∧
      ∀ r b j,
        (∑ l : Fin q, w r b (j, l)) -
          (∑ l : Fin q, w r (fun _ => false) (j, l)) =
        if b j then ((q : ℤ) * (a r j : ℤ)) • sp_dir i j else 0 := by
  classical
  have hp : ∀ (r : Fin n) (j : Option (Fin k)),
      ∃ u v : Fin q → Lat k,
        (∀ l, u l ∈ D (e (r, j, l))) ∧
        (∀ l, v l ∈ D (e (r, j, l))) ∧
        ∃ b : ℕ, 1 ≤ b ∧
          (∑ l, u l) - (∑ l, v l) =
            ((q : ℤ) * (b : ℤ)) • sp_dir i j := by
    intro r j
    exact sp_block_pair hq (fun l => D (e (r, j, l))) (sp_dir i j)
      (fun l => sp_dir_pair hD i j _)
  choose u v hu hv a ha hd using hp
  let w : Fin n → (Option (Fin k) → Bool) → SPAddr k q → Lat k :=
    fun r b l => if b l.1 then u r l.1 l.2 else v r l.1 l.2
  have hdiff : ∀ r b j,
      (∑ l : Fin q, w r b (j, l)) -
        (∑ l : Fin q, w r (fun _ => false) (j, l)) =
      if b j then ((q : ℤ) * (a r j : ℤ)) • sp_dir i j else 0 := by
    intro r b j
    cases h : b j <;> simp [w, h, hd]
  refine ⟨w, a, ?_, ?_, hdiff⟩
  · intro r b l
    unfold w
    split
    · exact hu _ _ _
    · exact hv _ _ _
  · intro r b d h
    funext j
    have hne : ((q : ℤ) * (a r j : ℤ)) • sp_dir i j ≠ 0 := by
      intro hh
      have ht := congrFun hh (j.getD i)
      rw [Pi.smul_apply, sp_dir_unit, smul_eq_mul, mul_one,
        Pi.zero_apply] at ht
      have hq' : 0 < (q : ℤ) := by omega
      have ha' : 0 < (a r j : ℤ) := by
        have := ha r j
        omega
      exact (mul_pos hq' ha').ne' ht
    have he := hdiff r b j
    rw [h, hdiff r d j] at he
    cases hb : b j <;> cases hd' : d j
    · rfl
    · rw [hb, hd'] at he
      exact (hne he).elim
    · rw [hb, hd'] at he
      exact (hne he.symm).elim
    · rfl

private lemma sp_low_trials {k n q : ℕ} (hk : 1 ≤ k)
    {D : ℕ → Finset (Lat k)} (hD : AdmissibleDigits k D)
    (e : (Fin n × SPAddr k q) ↪ ℕ)
    (w : Fin n → (Option (Fin k) → Bool) → SPAddr k q → Lat k)
    (hw : ∀ r b l, w r b l ∈ D (e (r, l)))
    (M : ℕ) (hM : ∀ j, (D j).card ≤ M) :
    let A := fun r => {η : SPDigitSpace D |
      sp_read e r η = w r (fun _ => false)}
    let X := fun r => (A r).indicator (fun _ => (1 : ℝ))
    (∀ r, Measurable (X r)) ∧
    (∀ r η, X r η = 0 ∨ X r η = 1) ∧
    (∀ t : ℝ, (∫ η, Real.exp (t * ∑ r, X r η) ∂sp_digit_measure D) =
      ∏ r, ∫ η, Real.exp (t * X r η) ∂sp_digit_measure D) ∧
    (∀ r, ((M : ℝ)⁻¹) ^ ((k + 1) * q) ≤
      ∫ η, X r η ∂sp_digit_measure D) := by
  classical
  letI : IsProbabilityMeasure (sp_digit_measure D) := sp_digit_probability hk hD
  let μ := sp_digit_measure D
  let z : Option (Fin k) → Bool := fun _ => false
  let A := fun r => {η : SPDigitSpace D | sp_read e r η = w r z}
  let X := fun r => (A r).indicator (fun _ => (1 : ℝ))
  let m := fun r => ∏ l : SPAddr k q, ((D (e (r, l))).card : ℝ)⁻¹
  have hA : ∀ r, MeasurableSet (A r) :=
    fun r => (sp_read_meas D e r) (measurableSet_singleton _)
  have hmass : ∀ s : Finset (Fin n),
      (μ {η | ∀ r ∈ s, η ∈ A r}).toReal = ∏ r ∈ s, m r := by
    intro s
    let g := sp_selected e s
    let u := fun a : s × SPAddr k q => w a.1.val z a.2
    have he : {η : SPDigitSpace D | ∀ r ∈ s, η ∈ A r} =
        {η | ∀ a, (η (g a)).val = u a} := by
      ext η
      constructor
      · intro h a
        exact congrFun (h a.1.val a.1.property) a.2
      · intro h r hr
        change sp_read e r η = w r z
        funext l
        exact h (⟨r, hr⟩, l)
    rw [he, sp_cylinder_mass hk hD g u (fun a => hw _ _ _),
      Fintype.prod_prod_type]
    exact Finset.prod_attach s m
  have hmass₁ : ∀ r, (μ (A r)).toReal = m r := by
    intro r
    simpa using hmass {r}
  have hind : ∀ s : Finset (Fin n),
      (μ {η | ∀ j ∈ s, η ∈ A j}).toReal =
        ∏ j ∈ s, (μ (A j)).toReal := by
    intro s
    simp_rw [hmass₁]
    exact hmass s
  refine ⟨fun r => measurable_const.indicator (hA r), ?_,
    fun t => sp_trial_mgf μ A hA hind t, ?_⟩
  · intro r η
    by_cases h : η ∈ A r
    · exact Or.inr (Set.indicator_of_mem h _)
    · exact Or.inl (Set.indicator_of_notMem h _)
  · intro r
    change _ ≤ ∫ η, X r η ∂μ
    have hx : (∫ η, X r η ∂μ) = m r := by
      unfold X
      rw [integral_indicator (hA r), setIntegral_const]
      simpa [Measure.real] using hmass₁ r
    rw [hx]
    calc
      _ = ∏ _l : SPAddr k q, (M : ℝ)⁻¹ := by simp [SPAddr]
      _ ≤ m r := by
        have hle : ∀ l : SPAddr k q,
            (M : ℝ)⁻¹ ≤ ((D (e (r, l))).card : ℝ)⁻¹ := by
          intro l
          have ht : 0 < ((D (e (r, l))).card : ℝ) := by
            have h := sp_digits_two hk hD (e (r, l))
            exact_mod_cast (show 0 < (D (e (r, l))).card by omega)
          exact inv_anti₀ ht (by exact_mod_cast hM (e (r, l)))
        have hprod : ∀ s : Finset (SPAddr k q),
            (∏ _l ∈ s, (M : ℝ)⁻¹) ≤
              ∏ l ∈ s, ((D (e (r, l))).card : ℝ)⁻¹ := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert l s hl ih =>
            rw [Finset.prod_insert hl, Finset.prod_insert hl]
            exact mul_le_mul (hle l) ih
              (by rw [Finset.prod_const]; positivity) (by positivity)
        exact hprod Finset.univ

private lemma sp_low_count {k n q : ℕ}
    {D : ℕ → Finset (Lat k)}
    (e : (Fin n × SPAddr k q) ↪ ℕ)
    (w : Fin n → (Option (Fin k) → Bool) → SPAddr k q → Lat k)
    (s : Finset (Fin n)) (b : SPChoices k s)
    (η : SPDigitSpace D) (hη : η ∈ sp_cell e w s b) :
    let A := fun r => {ξ : SPDigitSpace D |
      sp_read e r ξ = w r (fun _ => false)}
    let X := fun r => (A r).indicator (fun _ => (1 : ℝ))
    Real.exp (Real.log 2 * ∑ r, X r η) ≤ ((2 ^ s.card : ℕ) : ℝ) := by
  classical
  let A := fun r => {ξ : SPDigitSpace D |
    sp_read e r ξ = w r (fun _ => false)}
  let X := fun r => (A r).indicator (fun _ => (1 : ℝ))
  have hoff : ∀ r ∉ s, X r η = 0 := by
    intro r hr
    apply Set.indicator_of_notMem
    intro h
    exact hη.2 r hr ⟨fun _ => false, Eq.symm h⟩
  have hs : (∑ r, X r η) ≤ (s.card : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ s)
      (fun r _ hr => hoff r hr)]
    calc
      _ ≤ ∑ _r ∈ s, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro r _
        by_cases h : η ∈ A r <;> simp [X, h]
      _ = _ := by simp
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    _ ≤ Real.exp (Real.log 2 * (s.card : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hlog.le)
    _ = _ := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_cast

set_option maxHeartbeats 1600000 in
private lemma sp_trial_average {k n q p N : ℕ} (hk : 1 ≤ k)
    (i : Fin k) (hq : 1 ≤ q)
    {D : ℕ → Finset (Lat k)} (hD : AdmissibleDigits k D)
    (hN : digitRadius D p ≤ N)
    (e : (Fin n × SPAddr k q) ↪ ℕ) (he : ∀ a, e a < p)
    (w : Fin n → (Option (Fin k) → Bool) → SPAddr k q → Lat k)
    (a : Fin n → Option (Fin k) → ℕ)
    (hw : ∀ r b l, w r b l ∈ D (e (r, l)))
    (hwi : ∀ r, Function.Injective (w r))
    (hdiff : ∀ r b j,
      (∑ l : Fin q, w r b (j, l)) -
        (∑ l : Fin q, w r (fun _ => false) (j, l)) =
      if b j then ((q : ℤ) * (a r j : ℤ)) • sp_dir i j else 0)
    (P : SPDigitSpace D → Prop) (hP : ∀ᵐ η ∂sp_digit_measure D, P η)
    (F : SPDigitSpace D → ℝ) (hFm : Measurable F) (hFb : ∀ η, |F η| ≤ 2) :
    let A := fun r => {ξ : SPDigitSpace D |
      sp_read e r ξ = w r (fun _ => false)}
    let X := fun r => (A r).indicator (fun _ => (1 : ℝ))
    ∃ G : SPDigitSpace D → ℝ,
      Measurable G ∧ (∀ η, |G η| ≤ 2) ∧
      (∫ η, F η ∂sp_digit_measure D) = (∫ η, G η ∂sp_digit_measure D) ∧
      ∀ᵐ η ∂sp_digit_measure D,
        ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
          1 ≤ Real.exp (Real.log 2 * ∑ r, X r η) * δ ^ 2 →
          ∃ (ω₀ : SPDigitSpace D) (I : Fin k → Finset ℕ)
            (V : Finset ℕ) (ω : (Fin k → ℕ) → ℕ → SPDigitSpace D),
            sp_grid i q p N δ P ω₀ I V ω ∧
            G η = sp_avg (Fintype.piFinset I) (fun x =>
              sp_avg V (fun v => F (ω x v))) := by
  classical
  letI : IsProbabilityMeasure (sp_digit_measure D) := sp_digit_probability hk hD
  let μ := sp_digit_measure D
  let C := sp_cell (D := D) e w
  choose T hT hmap hoff using sp_cell_switch hk hD e w hw
  have hne : ∀ s : Finset (Fin n), Nonempty (SPChoices k s) :=
    fun _ => ⟨fun _ _ => false⟩
  obtain ⟨G, hGm, hGb, hFG, hG⟩ := sp_cells_average hne μ C
    (sp_cell_meas D e w) (sp_cell_cover e w)
    (sp_cell_set_unique e w) (sp_cell_bits_unique e w hwi)
    T hT hmap F hFm hFb
  have hall : ∀ᵐ η ∂μ, ∀ (s : Finset (Fin n)) (b d : SPChoices k s),
      P (T s b d η) := by
    apply ae_all_iff.mpr
    intro s
    apply ae_all_iff.mpr
    intro b
    apply ae_all_iff.mpr
    intro d
    exact (hT s b d).quasiMeasurePreserving.ae hP
  refine ⟨G, hGm, hGb, hFG, ?_⟩
  filter_upwards [hall] with η hη
  intro δ hδ hδ₁ hsize
  obtain ⟨s, b, hb⟩ := sp_cell_cover e w η
  let Ω := fun d => T s b d η
  have hΩ : ∀ d, Ω d ∈ sp_cell e w s d :=
    fun d => (hmap s b d η).mp hb
  have hinj : Function.Injective Ω := by
    intro d d' hd
    have ht := hΩ d
    rw [hd] at ht
    exact sp_cell_bits_unique e w hwi s d d' _ ht (hΩ d')
  have ho : ∀ d d' j, (∀ l, sp_selected e s l ≠ j) → Ω d j = Ω d' j := by
    intro d d' j hj
    exact (hoff s b d η j hj).trans (hoff s b d' η j hj).symm
  let L := fun j => sp_amount s (fun r => a r j)
  have hL : ∀ j, L j (fun _ => false) = 0 := by
    intro j
    simp [L, sp_amount]
  have hrel := sp_choice_related i e he w a hdiff s Ω hΩ ho
  have hbig : 1 ≤ ((2 ^ s.card : ℕ) : ℝ) * δ ^ 2 :=
    hsize.trans (mul_le_mul_of_nonneg_right
      (sp_low_count e w s b η hb) (sq_nonneg _))
  obtain ⟨I, V, ω, hg, havg⟩ :=
    sp_grid_from_choices i hq hD hN s L hL Ω hinj
      (Ω (fun _ _ => false)) hrel P (hη s b) F hδ hδ₁ hbig
  exact ⟨Ω (fun _ _ => false), I, V, ω, hg,
    (hG s b η hb).trans havg⟩

private lemma sp_trial_positions {k q p : ℕ} (hq : 1 ≤ q)
    (hp : 2 * ((k + 1) * q) ≤ p) :
    ∃ (n : ℕ) (e : (Fin n × SPAddr k q) ↪ ℕ),
      (∀ a, e a < p) ∧
      (1 / (2 * (((k + 1) * q : ℕ) : ℝ))) * (p : ℝ) ≤ (n : ℝ) := by
  classical
  let L := (k + 1) * q
  let n := p / L
  have hL : 0 < L := Nat.mul_pos (Nat.succ_pos _) hq
  have hcard : Fintype.card (Fin n × SPAddr k q) ≤ Fintype.card (Fin p) := by
    simp only [SPAddr, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    exact Nat.div_mul_le_self p L
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  let e : (Fin n × SPAddr k q) ↪ ℕ :=
    { toFun := fun a => (f a).val
      inj' := fun _ _ h => f.injective (Fin.ext h) }
  have hmod := Nat.mod_lt p hL
  have hdiv := Nat.div_add_mod p L
  have hnat : p ≤ n * (2 * L) := by
    change 2 * L ≤ p at hp
    have he : n * (2 * L) = 2 * (L * (p / L)) := by
      unfold n
      ring
    rw [he]
    omega
  refine ⟨n, e, fun a => (f a).isLt, ?_⟩
  change (1 / (2 * (L : ℝ))) * (p : ℝ) ≤ (n : ℝ)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  exact_mod_cast hnat

set_option maxHeartbeats 1000000 in
private lemma sp_grid_trials {k : ℕ} (hk : 1 ≤ k)
    (i : Fin k) (q : ℕ) (hq : 1 ≤ q)
    (D : ℕ → Finset (Lat k)) (hD : AdmissibleDigits k D) :
    ∃ p₀ : ℕ, ∃ d r : ℝ, 0 < d ∧ 0 < r ∧ r ≤ 1 ∧
      ∀ p N : ℕ, p₀ ≤ p → digitRadius D p ≤ N →
      ∃ (n : ℕ) (X : Fin n → SPDigitSpace D → ℝ),
        d * (p : ℝ) ≤ (n : ℝ) ∧
        (∀ j, Measurable (X j)) ∧
        (∀ j ω, X j ω = 0 ∨ X j ω = 1) ∧
        (∀ t : ℝ,
          (∫ ω, Real.exp (t * ∑ j, X j ω) ∂sp_digit_measure D) =
            ∏ j, ∫ ω, Real.exp (t * X j ω) ∂sp_digit_measure D) ∧
        (∀ j, r ≤ ∫ ω, X j ω ∂sp_digit_measure D) ∧
        ∀ P : SPDigitSpace D → Prop,
          (∀ᵐ ω ∂sp_digit_measure D, P ω) →
        ∀ F : SPDigitSpace D → ℝ,
          Measurable F → (∀ ω, |F ω| ≤ 2) →
        ∃ G : SPDigitSpace D → ℝ,
          Measurable G ∧ (∀ ω, |G ω| ≤ 2) ∧
          (∫ ω, F ω ∂sp_digit_measure D) =
            (∫ ω, G ω ∂sp_digit_measure D) ∧
          ∀ᵐ η ∂sp_digit_measure D,
            ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
              1 ≤ Real.exp (Real.log 2 * ∑ j, X j η) * δ ^ 2 →
              ∃ (ω₀ : SPDigitSpace D) (I : Fin k → Finset ℕ)
                (V : Finset ℕ) (ω : (Fin k → ℕ) → ℕ → SPDigitSpace D),
                sp_grid i q p N δ P ω₀ I V ω ∧
                G η = sp_avg (Fintype.piFinset I) (fun x =>
                  sp_avg V (fun v => F (ω x v))) := by
  classical
  obtain ⟨M, hM⟩ := hD.1
  have hcard : ∀ j, (D j).card ≤ M := by
    first
    | exact hM
    | exact hM.2
    | exact hM.1
  have hM₂ : 2 ≤ M := (sp_digits_two hk hD 0).trans (hcard 0)
  have hMr : (1 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (show 1 ≤ M by omega)
  have hMp : (0 : ℝ) < (M : ℝ) := by linarith
  let L := (k + 1) * q
  have hL : 0 < L := Nat.mul_pos (Nat.succ_pos _) hq
  let d : ℝ := 1 / (2 * (L : ℝ))
  let r : ℝ := ((M : ℝ)⁻¹) ^ L
  have hd : 0 < d := by unfold d; positivity
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : r ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr hMp.le) (inv_le_one_of_one_le₀ hMr)
  refine ⟨2 * L, d, r, hd, hr, hr₁, ?_⟩
  intro p N hp hN
  obtain ⟨n, e, he, hn⟩ := sp_trial_positions (k := k) hq hp
  obtain ⟨w, a, hw, hwi, hdiff⟩ := sp_make_words i hq hD e
  let A := fun j => {η : SPDigitSpace D |
    sp_read e j η = w j (fun _ => false)}
  let X := fun j => (A j).indicator (fun _ => (1 : ℝ))
  obtain ⟨hm, hv, hind, hmean⟩ := sp_low_trials hk hD e w hw M hcard
  refine ⟨n, X, hn, hm, hv, hind, hmean, ?_⟩
  intro P hP F hFm hFb
  exact sp_trial_average hk i hq hD hN e he w a hw hwi hdiff P hP F hFm hFb

private lemma sp_bad_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {G : X → ℝ} (hm : Measurable G) (hb : ∀ x, |G x| ≤ 2)
    {A : Set X} (hA : MeasurableSet A)
    {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ᵐ x ∂μ, x ∉ A → G x ≤ L) :
    (∫ x, G x ∂μ) ≤ L + 2 * (μ A).toReal := by
  let B := A.indicator (fun _ => (2 : ℝ))
  have hi : Integrable B μ := (integrable_const _).indicator hA
  have he : (∫ x, B x ∂μ) = (μ A).toReal * 2 := by
    unfold B
    rw [integral_indicator hA, setIntegral_const]
    rfl
  calc
    _ ≤ ∫ x, L + B x ∂μ := by
      apply integral_mono_ae (sp_integrable hm hb)
        ((integrable_const L).add hi)
      filter_upwards [hg] with x hx
      change G x ≤ L + B x
      by_cases ha : x ∈ A
      · have h := (abs_le.mp (hb x)).2
        simp only [B, Set.indicator_of_mem ha]
        linarith
      · simpa [B, ha] using hx ha
    _ = _ := by
      rw [integral_add (integrable_const L) hi, he]
      simp [mul_comm]

private lemma sp_trial_size {k : ℕ} {p n : ℕ} {b d r S : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hb : 0 < b)
    (hsmall : b ≤ Real.log 2 * (r / 2) * d /
      (((2 ^ k : ℕ) : ℝ) + ((2 ^ k : ℕ) : ℝ)))
    (hn : d * (p : ℝ) ≤ (n : ℝ))
    (hS : (r / 2) * (n : ℝ) ≤ S) :
    let δ := Real.exp (-b * (p : ℝ)) ^ (2 ^ k : ℕ)
    0 ≤ δ ∧ δ ≤ 1 ∧ 1 ≤ Real.exp (Real.log 2 * S) * δ ^ 2 := by
  let M : ℝ := ((2 ^ k : ℕ) : ℝ)
  have hM : 0 < M := by unfold M; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrate : b * (M + M) ≤ Real.log 2 * (r / 2) * d :=
    (le_div_iff₀ (add_pos hM hM)).mp hsmall
  have hmain : (M + M) * (b * (p : ℝ)) ≤ Real.log 2 * S := by
    calc
      _ = b * (M + M) * (p : ℝ) := by ring
      _ ≤ Real.log 2 * (r / 2) * d * (p : ℝ) :=
        mul_le_mul_of_nonneg_right hrate (by positivity)
      _ = Real.log 2 * ((r / 2) * (d * (p : ℝ))) := by ring
      _ ≤ Real.log 2 * S :=
        mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ r / 2)).trans hS)
          hlog.le
  have he : Real.exp (-b * (p : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (by positivity))
  refine ⟨by positivity, pow_le_one₀ (Real.exp_pos _).le he, ?_⟩
  rw [← Real.exp_nat_mul, sq, ← Real.exp_add, ← Real.exp_add,
    Real.one_le_exp_iff]
  change 0 ≤ Real.log 2 * S +
    (M * (-b * (p : ℝ)) + M * (-b * (p : ℝ)))
  linarith

set_option maxHeartbeats 800000 in
private lemma sp_grid_partition {k : ℕ} (hk : 1 ≤ k)
    (i : Fin k) (q : ℕ) (hq : 1 ≤ q)
    (D : ℕ → Finset (Lat k)) (hD : AdmissibleDigits k D) :
    ∃ K b : ℝ, 0 ≤ K ∧ 0 < b ∧
      ∀ p N : ℕ, digitRadius D p ≤ N →
      ∀ P : SPDigitSpace D → Prop,
        (∀ᵐ ω ∂sp_digit_measure D, P ω) →
      ∀ F : SPDigitSpace D → ℝ,
        Measurable F → (∀ ω, |F ω| ≤ 2) →
      ∀ L : ℝ, 0 ≤ L →
        (∀ (ω₀ : SPDigitSpace D) (I : Fin k → Finset ℕ) (V : Finset ℕ)
          (ω : (Fin k → ℕ) → ℕ → SPDigitSpace D),
          sp_grid i q p N (Real.exp (-b * (p : ℝ)) ^ (2 ^ k : ℕ))
            P ω₀ I V ω →
          sp_avg (Fintype.piFinset I) (fun x =>
            sp_avg V (fun v => F (ω x v))) ≤ L) →
        (∫ ω, F ω ∂sp_digit_measure D) ≤ L + K * Real.exp (-b * (p : ℝ)) := by
  classical
  letI : IsProbabilityMeasure (sp_digit_measure D) :=
    sp_digit_probability hk hD
  let μ := sp_digit_measure D
  obtain ⟨p₀, d, r, hd, hr, hr₁, htrials⟩ :=
    sp_grid_trials hk i q hq D hD
  let M : ℝ := ((2 ^ k : ℕ) : ℝ)
  let b := min (r / 8 * d) (Real.log 2 * (r / 2) * d / (M + M))
  have hM : 0 < M := by unfold M; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 < b := by
    unfold b
    exact lt_min (by positivity) (by positivity)
  have hb₁ : b ≤ r / 8 * d := min_le_left _ _
  have hb₂ : b ≤ Real.log 2 * (r / 2) * d / (M + M) := min_le_right _ _
  let K := 2 * Real.exp (b * (p₀ : ℝ))
  have hK : 2 ≤ K := by
    have h := Real.one_le_exp_iff.mpr
      (show 0 ≤ b * (p₀ : ℝ) by positivity)
    unfold K
    linarith
  refine ⟨K, b, by linarith, hb, ?_⟩
  intro p N hN P hP F hFm hFb L hL hgood
  by_cases hp : p₀ ≤ p
  · obtain ⟨n, X, hn, hXm, hXv, hXi, hXr, havg⟩ :=
      htrials p N hp hN
    obtain ⟨G, hGm, hGb, hFG, hgrid⟩ := havg P hP F hFm hFb
    let S : SPDigitSpace D → ℝ := fun ω => ∑ j, X j ω
    let A : Set (SPDigitSpace D) := {ω | S ω < (r / 2) * (n : ℝ)}
    have hSm : Measurable S :=
      sp_meas_sum Finset.univ X (fun j _ => hXm j)
    have hA : MeasurableSet A :=
      measurableSet_lt hSm measurable_const
    have hbad : (μ A).toReal ≤ Real.exp (-b * (p : ℝ)) := by
      have ht := bernoulli_lower_tail_exp (μ := μ) X hXm hXv hXi hr hr₁ hXr
      apply ht.trans
      apply Real.exp_le_exp.mpr
      have h₁ := mul_le_mul_of_nonneg_right hb₁
        (by positivity : (0 : ℝ) ≤ p)
      have h₂ := mul_le_mul_of_nonneg_left hn
        (by positivity : 0 ≤ r / 8)
      linarith
    have hpoint : ∀ᵐ η ∂μ, η ∉ A → G η ≤ L := by
      filter_upwards [hgrid] with η hη
      intro ha
      have hS : (r / 2) * (n : ℝ) ≤ S η := le_of_not_gt ha
      obtain ⟨hδ, hδ₁, hsize⟩ :=
        sp_trial_size (k := k) hd hr hb hb₂ hn hS
      obtain ⟨ω₀, I, V, ω, hg, he⟩ := hη _ hδ hδ₁ hsize
      rw [he]
      exact hgood ω₀ I V ω hg
    rw [hFG]
    calc
      _ ≤ L + 2 * (μ A).toReal :=
        sp_bad_integral μ hGm hGb hA hL hpoint
      _ ≤ L + K * Real.exp (-b * (p : ℝ)) :=
        add_le_add le_rfl (mul_le_mul hK hbad ENNReal.toReal_nonneg
          (by linarith))
  · have hpp : (p : ℝ) ≤ (p₀ : ℝ) := by
      exact_mod_cast (le_of_not_ge hp)
    have he : 1 ≤ Real.exp (b * (p₀ : ℝ) + -b * (p : ℝ)) := by
      apply Real.one_le_exp_iff.mpr
      linarith [mul_le_mul_of_nonneg_left hpp hb.le]
    have hlarge : 2 ≤ K * Real.exp (-b * (p : ℝ)) := by
      unfold K
      rw [mul_assoc, ← Real.exp_add]
      linarith
    have ht := (le_abs_self _).trans (sp_abs_integral μ hFm hFb)
    exact ht.trans (hlarge.trans (le_add_of_nonneg_left hL))

private def sp_xvec {k : ℕ} (x : Fin k → ℕ) : Lat k :=
  fun j => (x j : ℤ)

private def sp_xsum {k : ℕ} (i : Fin k) (x : Fin k → ℕ) : ℤ :=
  ∑ j ∈ Finset.univ.erase i, (x j : ℤ)

private def sp_time {k : ℕ} (i : Fin k) (u : ℤ)
    (x : Fin k → ℕ) (v : ℕ) : ℤ :=
  u + (v : ℤ) - sp_xsum i x

private def sp_span {k : ℕ} (i : Fin k) (N : ℕ) : Finset ℤ :=
  Finset.Icc (1 - ((2 * N : ℕ) : ℤ))
    ((N : ℤ) + (((Finset.univ.erase i).card * (2 * N) : ℕ) : ℤ))

private lemma sp_span_card {k : ℕ} (i : Fin k) (N : ℕ) :
    (sp_span i N).card = (2 * k + 1) * N := by
  let m := (Finset.univ.erase i).card
  have hm : m + 1 = k := by
    unfold m
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    have hi := i.isLt
    omega
  unfold sp_span
  rw [Int.card_Icc]
  calc
    _ = N + m * (2 * N) + 2 * N := by
      unfold m
      omega
    _ = (2 * k + 1) * N := by
      rw [← hm]
      ring

private lemma sp_xsum_bounds {k : ℕ} (i : Fin k) (N : ℕ)
    (x : Fin k → ℕ) (hx : ∀ j, x j ≤ 2 * N) :
    0 ≤ sp_xsum i x ∧
      sp_xsum i x ≤ (((Finset.univ.erase i).card * (2 * N) : ℕ) : ℤ) := by
  constructor
  · exact Finset.sum_nonneg fun j _ => Int.ofNat_nonneg _
  · calc
      sp_xsum i x ≤ ∑ _j ∈ Finset.univ.erase i, ((2 * N : ℕ) : ℤ) := by
        apply Finset.sum_le_sum
        intro j _
        exact_mod_cast hx j
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]

private lemma sp_time_axis {k : ℕ} (i : Fin k) (u : ℤ)
    (x : Fin k → ℕ) (v : ℕ) :
    sp_axis i (sp_time i u x v) + sp_xvec x =
      sp_axis i u + sp_delta i x v := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [sp_axis, sp_time, sp_xsum, sp_xvec, sp_delta,
      sp_horizontal, Pi.add_apply, if_true]
    ring
  · simp [sp_axis, sp_xvec, sp_delta, sp_horizontal, hj]

private lemma sp_other_axis {k : ℕ} (i j : Fin k) (hji : j ≠ i)
    (u : ℤ) (x y : Fin k → ℕ) (v : ℕ)
    (hxy : ∀ l ≠ j, x l = y l) :
    sp_axis j (sp_time i u x v) + sp_xvec x =
      sp_axis j (sp_time i u y v) + sp_xvec y := by
  let E := Finset.univ.erase i
  have hj : j ∈ E := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
  have hs : (∑ l ∈ E.erase j, (x l : ℤ)) =
      ∑ l ∈ E.erase j, (y l : ℤ) := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [hxy l (Finset.mem_erase.mp hl).1]
  have hx : sp_xsum i x =
      (x j : ℤ) + ∑ l ∈ E.erase j, (x l : ℤ) :=
    (Finset.add_sum_erase E (fun l => (x l : ℤ)) hj).symm
  have hy : sp_xsum i y =
      (y j : ℤ) + ∑ l ∈ E.erase j, (y l : ℤ) :=
    (Finset.add_sum_erase E (fun l => (y l : ℤ)) hj).symm
  funext l
  by_cases hl : l = j
  · subst l
    simp only [Pi.add_apply, sp_axis, if_true, sp_time, sp_xvec, hx, hy, hs]
    ring
  · simp [sp_axis, sp_xvec, hl, hxy l hl]

private lemma sp_window_sum {k : ℕ} (i : Fin k) (N : ℕ)
    (x : Fin k → ℕ) (hx : ∀ j, x j ≤ 2 * N)
    (v : ℕ) (hv : v ≤ 2 * N) (F : ℤ → ℝ) :
    (∑ n ∈ Finset.Icc 1 N, F (n : ℤ)) =
      ∑ u ∈ sp_span i N, sp_window i N u x v * F (sp_time i u x v) := by
  classical
  let U := sp_span i N
  let P : ℤ → Prop := fun u =>
    1 ≤ sp_time i u x v ∧ sp_time i u x v ≤ (N : ℤ)
  have hs := sp_xsum_bounds i N x hx
  have he : (∑ u ∈ U, sp_window i N u x v * F (sp_time i u x v)) =
      ∑ u ∈ U.filter P, F (sp_time i u x v) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    change (if P u then (1 : ℝ) else 0) * _ =
      if P u then _ else _
    split <;> simp
  change _ = ∑ u ∈ U, sp_window i N u x v * F (sp_time i u x v)
  rw [he]
  apply Finset.sum_bij (fun (n : ℕ) _ => (n : ℤ) - (v : ℤ) + sp_xsum i x)
  · intro n hn
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hn
    apply Finset.mem_filter.mpr
    constructor
    · unfold U sp_span
      apply Finset.mem_Icc.mpr
      omega
    · unfold P sp_time
      omega
  · intro n hn m hm he'
    omega
  · intro u hu
    obtain ⟨_, hp⟩ := Finset.mem_filter.mp hu
    change 1 ≤ sp_time i u x v ∧ sp_time i u x v ≤ (N : ℤ) at hp
    refine ⟨(sp_time i u x v).toNat, Finset.mem_Icc.mpr ?_, ?_⟩
    · omega
    · unfold sp_time at *
      omega
  · intro n hn
    have ht : sp_time i ((n : ℤ) - (v : ℤ) + sp_xsum i x) x v = n := by
      unfold sp_time
      ring
    rw [ht]

private def sp_afactor {k : ℕ} (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (i : Fin k) (u : ℤ)
    (j : Fin k) (x : Fin k → ℕ) (v : ℕ)
    (z : sys.X × NoiseSpace k) : ℝ :=
  if j = i then 1 else
    f j (actZ sys.S (sp_axis j (sp_time i u x v) + sp_xvec x) z.1)

private lemma sp_afactor_indep {k : ℕ} (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (i : Fin k) (u : ℤ)
    (z : sys.X × NoiseSpace k) (j : Fin k)
    (x y : Fin k → ℕ) (v : ℕ) (hxy : ∀ l ≠ j, x l = y l) :
    sp_afactor sys f i u j x v z = sp_afactor sys f i u j y v z := by
  by_cases hj : j = i
  · simp [sp_afactor, hj]
  · simp only [sp_afactor, if_neg hj, sp_other_axis i j hj u x y v hxy]

private lemma sp_afactor_meas {k : ℕ} (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (hf : ∀ j, Measurable (f j))
    (i : Fin k) (u : ℤ) (j : Fin k) (x : Fin k → ℕ) (v : ℕ) :
    Measurable (sp_afactor sys f i u j x v) := by
  change Measurable (fun z : sys.X × NoiseSpace k =>
    if j = i then (1 : ℝ) else
      f j (actZ sys.S (sp_axis j (sp_time i u x v) + sp_xvec x) z.1))
  by_cases hj : j = i
  · simp only [if_pos hj]
    exact measurable_const
  · simp only [if_neg hj]
    exact (hf j).comp ((sp_act_measurable sys _).comp measurable_fst)

private lemma sp_afactor_bound {k : ℕ} (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (hf : ∀ j z, |f j z| ≤ 1)
    (i : Fin k) (u : ℤ) (j : Fin k) (x : Fin k → ℕ) (v : ℕ)
    (z : sys.X × NoiseSpace k) :
    |sp_afactor sys f i u j x v z| ≤ 1 := by
  unfold sp_afactor
  split
  · norm_num
  · exact hf j _

private def sp_shift_term {k : ℕ} (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (i : Fin k)
    {D : ℕ → Finset (Lat k)}
    (W : SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ)
    (N : ℕ) (ω : (Fin k → ℕ) → ℕ → SPDigitSpace D)
    (u : ℤ) (x : Fin k → ℕ) (v : ℕ)
    (z : sys.X × NoiseSpace k) : ℝ :=
  (∏ j, sp_afactor sys f i u j x v z) * sp_B sys W i N ω u x v z

private lemma sp_shift_term_meas {k : ℕ} (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (hf : ∀ j, Measurable (f j))
    (i : Fin k) {D : ℕ → Finset (Lat k)}
    (W : SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ)
    (hm : Measurable W) (N : ℕ)
    (ω : (Fin k → ℕ) → ℕ → SPDigitSpace D)
    (u : ℤ) (x : Fin k → ℕ) (v : ℕ) :
    Measurable (sp_shift_term sys f i W N ω u x v) := by
  exact (sp_meas_prod Finset.univ
    (fun j => sp_afactor sys f i u j x v)
    (fun j _ => sp_afactor_meas sys f hf i u j x v)).mul
      (sp_B_measurable sys hm i N ω u x v)

private lemma sp_shift_term_bound {k : ℕ} (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (hf : ∀ j z, |f j z| ≤ 1)
    (i : Fin k) {D : ℕ → Finset (Lat k)}
    (W : SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ)
    (hb : ∀ z, |W z| ≤ 2) (N : ℕ)
    (ω : (Fin k → ℕ) → ℕ → SPDigitSpace D)
    (u : ℤ) (x : Fin k → ℕ) (v : ℕ) (z : sys.X × NoiseSpace k) :
    |sp_shift_term sys f i W N ω u x v z| ≤ 2 := by
  have hp := sp_prod_bound Finset.univ
    (fun j => sp_afactor sys f i u j x v z)
    (by norm_num : (0 : ℝ) ≤ 1)
    (fun j _ => sp_afactor_bound sys f hf i u j x v z)
  rw [one_pow] at hp
  exact sp_mul_bound hp (sp_B_bound sys hb i N ω u x v z)

private def sp_raw_term {k : ℕ} (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (i : Fin k)
    {D : ℕ → Finset (Lat k)}
    (W : SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ)
    (ω : SPDigitSpace D) (x : Fin k → ℕ)
    (z : sys.X × NoiseSpace k) (n : ℤ) : ℝ :=
  (∏ j ∈ Finset.univ.erase i,
    f j (actZ sys.S (sp_axis j n + sp_xvec x) z.1)) *
    W (ω, sp_translate sys (sp_axis i n + sp_xvec x) z)

private lemma sp_raw_nat {k : ℕ} (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (i : Fin k)
    {D : ℕ → Finset (Lat k)}
    (W : SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ)
    (ω : SPDigitSpace D) (x : Fin k → ℕ)
    (z : sys.X × NoiseSpace k) (n : ℕ) :
    let S := prodEquiv sys.S sp_noise_shift
    let f' := fun j (z : sys.X × NoiseSpace k) => f j z.1
    let z' := sp_translate sys (sp_xvec x) z
    sp_factor S f' i n z' * W (ω, (S i)^[n] z') =
      sp_raw_term sys f i W ω x z n := by
  simp only [sp_factor, sp_raw_term, sp_translate_iterate, sp_translate_add]
  rfl

private lemma sp_raw_window {k : ℕ} (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (i : Fin k)
    {D : ℕ → Finset (Lat k)}
    (W : SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ)
    (N : ℕ) (ω : (Fin k → ℕ) → ℕ → SPDigitSpace D)
    (u : ℤ) (x : Fin k → ℕ) (v : ℕ) (z : sys.X × NoiseSpace k) :
    sp_window i N u x v *
      sp_raw_term sys f i W (ω x v) x z (sp_time i u x v) =
        sp_shift_term sys f i W N ω u x v z := by
  have he : (∏ j, sp_afactor sys f i u j x v z) =
      ∏ j ∈ Finset.univ.erase i,
        f j (actZ sys.S (sp_axis j (sp_time i u x v) + sp_xvec x) z.1) := by
    rw [← Finset.prod_erase_mul Finset.univ
      (fun j => sp_afactor sys f i u j x v z) (Finset.mem_univ i)]
    have hi : sp_afactor sys f i u i x v z = 1 := by simp [sp_afactor]
    rw [hi, mul_one]
    apply Finset.prod_congr rfl
    intro j hj
    simp only [sp_afactor, if_neg (Finset.mem_erase.mp hj).1]
  unfold sp_raw_term sp_shift_term sp_B
  rw [he, sp_time_axis]
  ring

set_option maxHeartbeats 800000 in
private lemma sp_shifted_response {k : ℕ} (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (i : Fin k)
    {D : ℕ → Finset (Lat k)}
    (W : SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ)
    (N : ℕ) (ω : (Fin k → ℕ) → ℕ → SPDigitSpace D)
    (x : Fin k → ℕ) (hx : ∀ j, x j ≤ 2 * N)
    (v : ℕ) (hv : v ≤ 2 * N) (z : sys.X × NoiseSpace k) :
    sp_response (prodEquiv sys.S sp_noise_shift)
      (fun j (z : sys.X × NoiseSpace k) => f j z.1) i W N
      (ω x v, sp_translate sys (sp_xvec x) z) =
        (N : ℝ)⁻¹ * ∑ u ∈ sp_span i N,
          sp_shift_term sys f i W N ω u x v z := by
  have hc : (Finset.Icc 1 N).card = N := by simp [Nat.card_Icc]
  let F := sp_raw_term sys f i W (ω x v) x z
  unfold sp_response sp_avg
  rw [hc]
  congr 1
  calc
    _ = ∑ n ∈ Finset.Icc 1 N, F (n : ℤ) := by
      apply Finset.sum_congr rfl
      intro n _
      exact sp_raw_nat sys f i W (ω x v) x z n
    _ = ∑ u ∈ sp_span i N, sp_window i N u x v *
        F (sp_time i u x v) :=
      sp_window_sum i N x hx v hv F
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      exact sp_raw_window sys f i W N ω u x v z

set_option maxHeartbeats 800000 in
private lemma sp_shifted_score {k : ℕ} (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (hfm : ∀ j, Measurable (f j))
    (hfbd : ∀ j x, |f j x| ≤ 1)
    (i : Fin k) {D : ℕ → Finset (Lat k)}
    (W : SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ)
    (hWm : Measurable W) (hWb : ∀ z, |W z| ≤ 2)
    (N : ℕ) (τ : sys.X × NoiseSpace k → ℝ)
    (hτm : Measurable τ) (hτb : ∀ z, |τ z| ≤ 1)
    (ω : (Fin k → ℕ) → ℕ → SPDigitSpace D)
    (x : Fin k → ℕ) (hx : ∀ j, x j ≤ 2 * N)
    (v : ℕ) (hv : v ≤ 2 * N) :
    sp_score sys f i W N τ (ω x v) =
      (N : ℝ)⁻¹ * ∑ u ∈ sp_span i N,
        ∫ z, τ (sp_translate sys (sp_xvec x) z) *
          sp_shift_term sys f i W N ω u x v z
            ∂sys.μ.prod (noiseMeasure k) := by
  letI : IsProbabilityMeasure (noiseMeasure k) := sp_noise_probability k
  let μ := sys.μ.prod (noiseMeasure k)
  let S := prodEquiv sys.S sp_noise_shift
  let f' := fun j (z : sys.X × NoiseSpace k) => f j z.1
  let A := sp_response S f' i W N
  let T := sp_translate sys (sp_xvec x)
  let F : sys.X × NoiseSpace k → ℝ :=
    fun z => τ z * A (ω x v, z)
  let G : ℤ → sys.X × NoiseSpace k → ℝ :=
    fun u z => τ (T z) * sp_shift_term sys f i W N ω u x v z
  have hA : Measurable A :=
    sp_response_meas S f' (fun j => (hfm j).comp measurable_fst)
      i W hWm N
  have hF : Measurable F :=
    hτm.mul (hA.comp (measurable_const.prodMk measurable_id))
  have hGi : ∀ u ∈ sp_span i N, Integrable (G u) μ := by
    intro u _
    apply sp_integrable (C := 2)
    · exact (hτm.comp (sp_translate_measurable sys _)).mul
        (sp_shift_term_meas sys f hfm i W hWm N ω u x v)
    · intro z
      exact sp_mul_bound (hτb _) (sp_shift_term_bound sys f hfbd i W hWb
        N ω u x v z)
  calc
    sp_score sys f i W N τ (ω x v) = ∫ z, F z ∂μ := by
      unfold sp_score
      apply integral_congr_ae
      filter_upwards with z
      rw [sp_updated_expand]
      rfl
    _ = ∫ z, F (T z) ∂μ :=
      (sp_translate_integral sys (sp_xvec x) hF).symm
    _ = ∫ z, (N : ℝ)⁻¹ * ∑ u ∈ sp_span i N, G u z ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      change τ (T z) * A (ω x v, T z) = _
      have he : A (ω x v, T z) =
          (N : ℝ)⁻¹ * ∑ u ∈ sp_span i N,
            sp_shift_term sys f i W N ω u x v z :=
        sp_shifted_response sys f i W N ω x hx v hv z
      rw [he]
      unfold G
      rw [← Finset.mul_sum]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ hGi]

private lemma sp_abs_row_bound {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (V : Finset ι) (hV : V.Nonempty)
    (T : X → ℝ) (hTm : Measurable T) (hTb : ∀ z, |T z| ≤ 1)
    (M : ι → X → ℝ) (hMm : ∀ v, Measurable (M v))
    (hMb : ∀ v z, |M v z| ≤ 2) :
    sp_avg V (fun v => ∫ z, T z * M v z ∂μ) ≤
      ∫ z, |sp_avg V (fun v => M v z)| ∂μ := by
  let G : ι → X → ℝ := fun v z => T z * M v z
  have hGi : ∀ v ∈ V, Integrable (G v) μ :=
    fun v _ => sp_integrable (hTm.mul (hMm v))
      (fun z => sp_mul_bound (hTb z) (hMb v z))
  have hMi : Integrable (fun z => sp_avg V (fun v => M v z)) μ :=
    (sp_int_avg μ V M
      (fun v _ => sp_integrable (hMm v) (hMb v))).1
  have hG := sp_int_avg μ V G hGi
  change sp_avg V (fun v => ∫ z, G v z ∂μ) ≤ _
  rw [← hG.2]
  apply integral_mono hG.1 hMi.abs
  intro z
  change sp_avg V (fun v => T z * M v z) ≤ |sp_avg V (fun v => M v z)|
  rw [sp_avg_mul]
  calc
    _ ≤ |T z * sp_avg V (fun v => M v z)| := le_abs_self _
    _ ≤ _ := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hTb z) (abs_nonneg _)).trans
        (by rw [one_mul])

set_option maxHeartbeats 800000 in
private lemma sp_compare_rows {X ι κ : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (H : Finset ι) (hH : H.Nonempty)
    (V : Finset κ) (hV : V.Nonempty)
    (T : ι → X → ℝ) (hTm : ∀ x, Measurable (T x))
    (hTb : ∀ x z, |T x z| ≤ 1)
    (M : ι → κ → X → ℝ) (hMm : ∀ x v, Measurable (M x v))
    (hMb : ∀ x v z, |M x v z| ≤ 2) :
    sp_avg H (fun x => sp_avg V (fun v =>
      ∫ z, T x z * M x v z ∂μ)) ≤
        ∫ z, sp_avg H (fun x => |sp_avg V (fun v => M x v z)|) ∂μ := by
  let G : ι → X → ℝ := fun x z => |sp_avg V (fun v => M x v z)|
  have hGi : ∀ x ∈ H, Integrable (G x) μ := by
    intro x _
    exact (sp_int_avg μ V (M x)
      (fun v _ => sp_integrable (hMm x v) (hMb x v))).1.abs
  change _ ≤ ∫ z, sp_avg H (fun x => G x z) ∂μ
  rw [(sp_int_avg μ H G hGi).2]
  apply sp_avg_mono
  intro x _
  exact sp_abs_row_bound μ V hV (T x) (hTm x) (hTb x)
    (M x) (hMm x) (hMb x)

private lemma sp_span_max {k : ℕ} (i : Fin k) (N : ℕ)
    (F : ℤ → ℝ) (hn : ∀ u, 0 ≤ F u) :
    ∃ u : ℤ, (N : ℝ)⁻¹ * ∑ t ∈ sp_span i N, F t ≤
      (2 * (k : ℝ) + 1) * F u := by
  classical
  let U := sp_span i N
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image (insert 0 U) F
    (Finset.insert_nonempty _ _)
  refine ⟨u, ?_⟩
  have hs : (∑ t ∈ U, F t) ≤ ∑ _t ∈ U, F u :=
    Finset.sum_le_sum fun t ht => hu t (Finset.mem_insert_of_mem ht)
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  have hc : (U.card : ℝ) = (2 * (k : ℝ) + 1) * N := by
    unfold U
    rw [sp_span_card]
    push_cast
    ring
  rw [hc] at hs
  by_cases hN : N = 0
  · subst N
    simp only [Nat.cast_zero, inv_zero, zero_mul]
    exact mul_nonneg (by positivity) (hn u)
  · have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    calc
      _ ≤ (N : ℝ)⁻¹ * ((2 * (k : ℝ) + 1) * N * F u) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by
        calc
          _ = ((N : ℝ)⁻¹ * N) * ((2 * (k : ℝ) + 1) * F u) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hNr, one_mul]

set_option maxHeartbeats 1200000 in
private lemma sp_grid_reindex {k : ℕ} (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (hfm : ∀ j, Measurable (f j))
    (hfbd : ∀ j x, |f j x| ≤ 1)
    (i : Fin k) {D : ℕ → Finset (Lat k)}
    (W : SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ)
    (hWm : Measurable W) (hWb : ∀ z, |W z| ≤ 2)
    (N : ℕ) (τ : sys.X × NoiseSpace k → ℝ)
    (hτm : Measurable τ) (hτb : ∀ z, |τ z| ≤ 1)
    (I : Fin k → Finset ℕ) (hI : ∀ j, (I j).Nonempty)
    (V : Finset ℕ) (hV : V.Nonempty)
    (hIN : ∀ j, ∀ a ∈ I j, a ≤ 2 * N)
    (hVN : ∀ v ∈ V, v ≤ 2 * N)
    (ω : (Fin k → ℕ) → ℕ → SPDigitSpace D) :
    ∃ (u : ℤ) (A : sys.X × NoiseSpace k → ℝ),
      Measurable A ∧ (∀ z, |A z| ≤ 2) ∧
      (∀ z, ∃ a : Fin k → (Fin k → ℕ) → ℕ → ℝ,
        (∀ j x y v, (∀ l ≠ j, x l = y l) → a j x v = a j y v) ∧
        (∀ j x v, |a j x v| ≤ 1) ∧
        A z = sp_cs_input I V a (fun x v => sp_B sys W i N ω u x v z)) ∧
      sp_avg (Fintype.piFinset I) (fun x =>
        sp_avg V (fun v => sp_score sys f i W N τ (ω x v))) ≤
          (2 * (k : ℝ) + 1) * ∫ z, A z ∂sys.μ.prod (noiseMeasure k) := by
  classical
  letI : IsProbabilityMeasure (noiseMeasure k) := sp_noise_probability k
  let μ := sys.μ.prod (noiseMeasure k)
  let H := Fintype.piFinset I
  have hH : H.Nonempty := sp_pi_nonempty hI
  let U := sp_span i N
  let M := sp_shift_term sys f i W N ω
  let T : (Fin k → ℕ) → sys.X × NoiseSpace k → ℝ :=
    fun x z => τ (sp_translate sys (sp_xvec x) z)
  let A : ℤ → sys.X × NoiseSpace k → ℝ :=
    fun u z => sp_avg H (fun x => |sp_avg V (fun v => M u x v z)|)
  let J : ℤ → ℝ := fun u => ∫ z, A u z ∂μ
  let E : ℤ → (Fin k → ℕ) → ℕ → ℝ :=
    fun u x v => ∫ z, T x z * M u x v z ∂μ
  have hMm : ∀ u x v, Measurable (M u x v) :=
    sp_shift_term_meas sys f hfm i W hWm N ω
  have hMb : ∀ u x v z, |M u x v z| ≤ 2 :=
    sp_shift_term_bound sys f hfbd i W hWb N ω
  have hTm : ∀ x, Measurable (T x) :=
    fun x => hτm.comp (sp_translate_measurable sys _)
  have hTb : ∀ x z, |T x z| ≤ 1 := fun x z => hτb _
  have hAm : ∀ u, Measurable (A u) := by
    intro u
    apply sp_meas_avg H
      (fun x z => |sp_avg V (fun v => M u x v z)|)
    intro x _
    exact continuous_abs.measurable.comp
      (sp_meas_avg V (M u x) (fun v _ => hMm u x v))
  have hAb : ∀ u z, |A u z| ≤ 2 := by
    intro u z
    apply sp_avg_abs H hH
    intro x _
    rw [abs_abs]
    exact sp_avg_abs V hV _ (fun v _ => hMb u x v z)
  have hJn : ∀ u, 0 ≤ J u := by
    intro u
    apply integral_nonneg
    intro z
    exact sp_avg_nonneg H _ (fun x _ => abs_nonneg _)
  have hrow : ∀ u, sp_avg H (fun x => sp_avg V (E u x)) ≤ J u := by
    intro u
    exact sp_compare_rows μ H hH V hV T hTm hTb (M u) (hMm u) (hMb u)
  have he : ∀ x ∈ H, ∀ v ∈ V,
      sp_score sys f i W N τ (ω x v) =
        (N : ℝ)⁻¹ * ∑ u ∈ U, E u x v := by
    intro x hx v hv
    exact sp_shifted_score sys f hfm hfbd i W hWm hWb N τ hτm hτb
      ω x (fun j => hIN j _ (Fintype.mem_piFinset.mp hx j))
      v (hVN v hv)
  obtain ⟨u, hu⟩ := sp_span_max i N J hJn
  refine ⟨u, A u, hAm u, hAb u, ?_, ?_⟩
  · intro z
    refine ⟨fun j x v => sp_afactor sys f i u j x v z, ?_, ?_, ?_⟩
    · exact sp_afactor_indep sys f i u z
    · exact fun j x v => sp_afactor_bound sys f hfbd i u j x v z
    · rfl
  · calc
      _ ≤ sp_avg H (fun x => sp_avg V
          (fun v => (N : ℝ)⁻¹ * ∑ t ∈ U, E t x v)) := by
        apply sp_avg_mono
        intro x hx
        apply sp_avg_mono
        intro v hv
        exact (he x hx v hv).le
      _ = (N : ℝ)⁻¹ * ∑ t ∈ U,
          sp_avg H (fun x => sp_avg V (E t x)) := by
        simp_rw [sp_avg_mul, sp_avg_sum]
      _ ≤ (N : ℝ)⁻¹ * ∑ t ∈ U, J t :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun t _ => hrow t) (by positivity)
      _ ≤ (2 * (k : ℝ) + 1) * J u := hu

set_option maxHeartbeats 800000 in
private lemma sp_good_grid_bound {k : ℕ} (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (hfm : ∀ j, Measurable (f j))
    (hfbd : ∀ j x, |f j x| ≤ 1)
    (i : Fin k) {D : ℕ → Finset (Lat k)}
    (W : SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ)
    (hWm : Measurable W) (hWb : ∀ z, |W z| ≤ 2)
    (α : Fin k → ℝ) (hα : ∀ j, 0 < α j)
    (hli : LinearIndependent ℚ α)
    (q p N : ℕ) (τ : sys.X × NoiseSpace k → ℝ)
    (hτm : Measurable τ) (hτb : ∀ z, |τ z| ≤ 1)
    {d : ℝ} (hd : 0 ≤ d)
    (ω₀ : SPDigitSpace D) (I : Fin k → Finset ℕ) (V : Finset ℕ)
    (ω : (Fin k → ℕ) → ℕ → SPDigitSpace D)
    (hgrid : sp_grid i q p N (d ^ (2 ^ k : ℕ))
      (sp_ordered sys α q W) ω₀ I V ω) :
    sp_avg (Fintype.piFinset I) (fun x =>
      sp_avg V (fun v => sp_score sys f i W N τ (ω x v))) ≤
        (2 * (k : ℝ) + 1) *
          (((k : ℝ) + 1) * (2 : ℝ) ^ (2 ^ k) * d) := by
  letI : IsProbabilityMeasure (noiseMeasure k) := sp_noise_probability k
  have horth := sp_grid_ortho sys α hα hli q p N i W hgrid
  obtain ⟨hI, hV, hsize, hvert, hIN, hVN, _⟩ := hgrid
  obtain ⟨u, A, hAm, hAb, hA, hle⟩ :=
    sp_grid_reindex sys f hfm hfbd i W hWm hWb N τ hτm hτb
      I hI V hV hIN hVN ω
  have hmom := sp_cs_moment (sys.μ.prod (noiseMeasure k))
    I hI V hV (sp_B sys W i N ω u)
    (sp_B_measurable sys hWm i N ω u)
    (sp_B_bound sys hWb i N ω u)
    (horth u) (pow_nonneg hd _) hsize hvert A hAm hAb hA
  exact hle.trans
    (mul_le_mul_of_nonneg_left (sp_moment_root hd hmom) (by positivity))

private lemma sp_exponential_bound {k : ℕ} (hk : 1 ≤ k)
    (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (hfm : ∀ j, Measurable (f j))
    (hfbd : ∀ j x, |f j x| ≤ 1)
    (i : Fin k) (h : sys.X → ℝ) (hh : Measurable h)
    (c : ℝ) (α : Fin k → ℝ) (hα : ∀ j, 0 < α j)
    (hli : LinearIndependent ℚ α)
    (q : ℕ) (hq : 1 ≤ q) (D : ℕ → Finset (Lat k))
    (hD : AdmissibleDigits k D) :
    ∃ C a : ℝ, 0 ≤ C ∧ 0 < a ∧
      ∀ p N : ℕ, digitRadius D p ≤ N →
        (∫ z, |multiAvg (prodEquiv sys.S sp_noise_shift)
          (Function.update (fun j (x : sys.X × NoiseSpace k) => f j x.1)
            i (sp_residual sys h c α q D)) N z|
          ∂sys.μ.prod (noiseMeasure k)) ≤ C * Real.exp (-a * (p : ℝ)) := by
  let W := sp_W sys h c α q D
  have hWm : Measurable W := sp_W_measurable sys hh c α q D
  have hWb : ∀ z, |W z| ≤ 2 := sp_W_bound sys h c α q D
  have hP : ∀ᵐ ω ∂sp_digit_measure D, sp_ordered sys α q W ω :=
    sp_ordered_ae hk sys hh c α q D hD
  obtain ⟨K, b, hK, hb, hpart⟩ := sp_grid_partition hk i q hq D hD
  let C₀ : ℝ := (2 * (k : ℝ) + 1) * (((k : ℝ) + 1) * 2 ^ (2 ^ k : ℕ))
  have hC₀ : 0 ≤ C₀ := by unfold C₀; positivity
  refine ⟨C₀ + K, b, add_nonneg hC₀ hK, hb, ?_⟩
  intro p N hN
  obtain ⟨τ, hτm, hτb, hFm, hFb, he⟩ :=
    sp_score_duality hk sys f hfm hfbd i D hD W hWm hWb N
  let d := Real.exp (-b * (p : ℝ))
  have hd : 0 ≤ d := (Real.exp_pos _).le
  have hgood : ∀ (ω₀ : SPDigitSpace D) (I : Fin k → Finset ℕ)
      (V : Finset ℕ) (ω : (Fin k → ℕ) → ℕ → SPDigitSpace D),
      sp_grid i q p N (d ^ (2 ^ k : ℕ))
        (sp_ordered sys α q W) ω₀ I V ω →
      sp_avg (Fintype.piFinset I) (fun x =>
        sp_avg V (fun v => sp_score sys f i W N τ (ω x v))) ≤ C₀ * d := by
    intro ω₀ I V ω hg
    have ht := sp_good_grid_bound sys f hfm hfbd i W hWm hWb
      α hα hli q p N τ hτm hτb hd ω₀ I V ω hg
    unfold C₀
    exact ht.trans_eq (by ring)
  have htotal := hpart p N hN (sp_ordered sys α q W) hP
    (sp_score sys f i W N τ) hFm hFb (C₀ * d) (mul_nonneg hC₀ hd) hgood
  calc
    _ = ∫ ω, sp_score sys f i W N τ ω ∂sp_digit_measure D := he
    _ ≤ C₀ * d + K * d := htotal
    _ = (C₀ + K) * Real.exp (-b * (p : ℝ)) := by
      unfold d
      ring

lemma sp_residual_estimate {k : ℕ} (hk : 1 ≤ k)
    (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (hfm : ∀ j, Measurable (f j))
    (hfbd : ∀ j x, |f j x| ≤ 1)
    (i : Fin k) (h : sys.X → ℝ) (hh : Measurable h)
    {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (α : Fin k → ℝ) (hα : ∀ j, 0 < α j)
    (hli : LinearIndependent ℚ α)
    (q : ℕ) (hq : 1 ≤ q) (D : ℕ → Finset (Lat k))
    (hD : AdmissibleDigits k D) :
    IsProbabilityMeasure (noiseMeasure k) ∧
    ∃ R : Fin k → NoiseSpace k ≃ᵐ NoiseSpace k,
      (∀ j, MeasurePreserving (R j) (noiseMeasure k) (noiseMeasure k)) ∧
      (∀ j₁ j₂ ω, R j₁ (R j₂ ω) = R j₂ (R j₁ ω)) ∧
      BoundedMeasurable (sp_residual sys h c α q D) ∧
      ∃ C a : ℝ, 0 ≤ C ∧ 0 < a ∧
        ∀ p N : ℕ, digitRadius D p ≤ N →
          (∫ z, |multiAvg (prodEquiv sys.S R)
            (Function.update (fun j (x : sys.X × NoiseSpace k) => f j x.1)
              i (sp_residual sys h c α q D)) N z|
            ∂sys.μ.prod (noiseMeasure k)) ≤ C * Real.exp (-a * (p : ℝ)) := by
  refine ⟨sp_noise_probability k, sp_noise_shift, sp_noise_shift_mp,
    sp_noise_shift_comm, sp_residual_bm hk sys hh c α q D hD, ?_⟩
  exact sp_exponential_bound hk sys f hfm hfbd i h hh c α hα hli q hq D hD

end SparseEstImpl
end SimplexParity
end
