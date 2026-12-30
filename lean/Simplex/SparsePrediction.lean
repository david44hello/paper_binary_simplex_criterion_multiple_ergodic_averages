-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.NoisySigns
public import Simplex.SparseEst
public import Simplex.IrrationalHeight
public import Simplex.RankAndDigits
public import Simplex.CarryEncode
public import Simplex.CondEntropy
public import Mathlib.Probability.Martingale.Convergence

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory Finset BigOperators
namespace SimplexParity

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

private abbrev SPDigitSpace {k : ℕ} (D : ℕ → Finset (Lat k)) :=
  (j : ℕ) → D j

private def sp_digit_measure {k : ℕ} (D : ℕ → Finset (Lat k)) :
    Measure (SPDigitSpace D) :=
  Measure.infinitePi (fun j =>
    ((Fintype.card (D j) : ENNReal)⁻¹) •
      (Measure.count : Measure (D j)))

private def sp_height {k : ℕ} (α : Fin k → ℝ) (g : Lat k) : ℝ :=
  ∑ j : Fin k, α j * (g j : ℝ)

private def sp_prefix {k : ℕ} {D : ℕ → Finset (Lat k)}
    (ω : SPDigitSpace D) (p : ℕ) : Lat k :=
  ∑ j : Fin p, (ω j.val).val

private def sp_offset {k : ℕ} {D : ℕ → Finset (Lat k)}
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

private def sp_masked {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ) (q : ℕ)
    (D : ℕ → Finset (Lat k)) (n : ℕ) (g : Lat k) :
    SPDigitSpace D × (sys.X × NoiseSpace k) → Bit :=
  fun z =>
    @ite _ (sp_offset q z.1 n g ∧ sp_height α g < 0)
      (Classical.propDecidable _)
      (noisyBit sys.S c h g z.2)
      0

private def sp_past {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ) (q : ℕ)
    (D : ℕ → Finset (Lat k)) :
    MeasurableSpace (SPDigitSpace D × (sys.X × NoiseSpace k)) :=
  MeasurableSpace.comap Prod.fst
      (inferInstance : MeasurableSpace (SPDigitSpace D)) ⊔
    ⨆ p : ℕ, ⨆ g : Lat k,
      MeasurableSpace.comap (sp_masked sys h c α q D p g) ⊤

private def sp_extended {k : ℕ} (sys : CommSystem k)
    (D : ℕ → Finset (Lat k)) :
    Measure (SPDigitSpace D × (sys.X × NoiseSpace k)) :=
  (sp_digit_measure D).prod (sys.μ.prod (noiseMeasure k))

private def sp_lift {k : ℕ} (sys : CommSystem k)
    (D : ℕ → Finset (Lat k)) (h : sys.X → ℝ) :
    SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ :=
  fun z => h z.2.1

private def sp_predictor {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ) (q : ℕ)
    (D : ℕ → Finset (Lat k)) :
    SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ :=
  (sp_extended sys D)[sp_lift sys D h | sp_past sys h c α q D]

private def sp_origin {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (D : ℕ → Finset (Lat k)) :
    SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ :=
  fun z => bitSign (noisyBit sys.S c h 0 z.2)

private def sp_residual {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ) (q : ℕ)
    (D : ℕ → Finset (Lat k)) : sys.X × NoiseSpace k → ℝ :=
  fun x => ∫ ω,
    sp_origin sys h c D (ω, x) -
      max (-1 : ℝ) (min 1
        ((sp_extended sys D)[sp_origin sys h c D | sp_past sys h c α q D] (ω, x)))
    ∂sp_digit_measure D

private lemma sp_length_schedule :
    ∃ N : ℕ → ℕ, (∀ l, 1 ≤ N l) ∧ StrictMono N ∧
      Tendsto (fun l => ((N (l + 1) : ℝ) - (N l : ℝ)) / (N l : ℝ))
        atTop (𝓝 0) ∧
      ∀ l : ℕ, Real.exp (Real.sqrt ((l : ℝ) + 1)) ≤ (N l : ℝ) := by
  let s : ℕ → ℝ := fun l => Real.sqrt ((l : ℝ) + 1)
  let E : ℕ → ℝ := fun l => Real.exp (s l)
  let N : ℕ → ℕ := fun l => ⌊E l⌋₊ + l + 1
  have hspos : ∀ l, 0 < s l := by
    intro l
    unfold s
    positivity
  have hsq : ∀ l, s l ^ 2 = (l : ℝ) + 1 := by
    intro l
    exact Real.sq_sqrt (by positivity)
  have hsmono : Monotone s := by
    intro l m hlm
    apply Real.sqrt_le_sqrt
    exact add_le_add_left (Nat.cast_le.mpr hlm) _
  have hemono : Monotone E := by
    intro l m hlm
    exact Real.exp_le_exp.mpr (hsmono hlm)
  have hmono : StrictMono N := by
    intro l m hlm
    have hfloor : ⌊E l⌋₊ ≤ ⌊E m⌋₊ := Nat.floor_mono (hemono hlm.le)
    unfold N
    omega
  have hpos : ∀ l, 1 ≤ N l := by
    intro l
    unfold N
    omega
  have hlo : ∀ l, E l + (l : ℝ) ≤ (N l : ℝ) := by
    intro l
    have h := Nat.lt_floor_add_one (E l)
    unfold N
    push_cast
    linarith
  have hhi : ∀ l, (N l : ℝ) ≤ E l + (l : ℝ) + 1 := by
    intro l
    have h := Nat.floor_le (show 0 ≤ E l from (Real.exp_pos _).le)
    unfold N
    push_cast
    linarith
  have heN : ∀ l, E l ≤ (N l : ℝ) := by
    intro l
    exact (le_add_of_nonneg_right (Nat.cast_nonneg l)).trans (hlo l)
  have hnat : Tendsto (fun l : ℕ => (l : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hst : Tendsto s atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hnat.eventually (eventually_ge_atTop (b ^ 2))] with l hl
    have h := hsq l
    have hp := hspos l
    nlinarith
  have hNt : Tendsto (fun l => (N l : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ hnat
    intro l
    exact Nat.cast_le.mpr (hmono.id_le l)
  have hd : Tendsto (fun l => s (l + 1) - s l) atTop (𝓝 0) := by
    have ht : Tendsto (fun l => 1 / s l) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hst
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds (x := (0 : ℝ))) ht
    · intro l
      exact sub_nonneg.mpr (hsmono (Nat.le_succ l))
    · intro l
      apply (le_div_iff₀ (hspos l)).mpr
      have h₀ := hsq l
      have h₁ := hsq (l + 1)
      push_cast at h₁
      nlinarith [sq_nonneg (s (l + 1) - s l)]
  have hedt : Tendsto (fun l => Real.exp (s (l + 1) - s l)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuous_exp.continuousAt.tendsto.comp hd)
  have htwo : Tendsto (fun l => 2 / (N l : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hNt
  have hupper : Tendsto (fun l =>
      (Real.exp (s (l + 1) - s l) - 1) + 2 / (N l : ℝ))
      atTop (𝓝 0) := by
    simpa using (hedt.sub (tendsto_const_nhds (x := (1 : ℝ)))).add htwo
  refine ⟨N, hpos, hmono, ?_, heN⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := (0 : ℝ))) hupper
  · intro l
    exact div_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr (hmono.monotone (Nat.le_succ l))))
      (Nat.cast_nonneg _)
  · intro l
    have hn : 0 < (N l : ℝ) := by
      exact_mod_cast (show 0 < N l from hpos l)
    have hδ : 0 ≤ Real.exp (s (l + 1) - s l) - 1 := by
      apply sub_nonneg.mpr
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (sub_nonneg.mpr (hsmono (Nat.le_succ l)))
    have hm := mul_le_mul_of_nonneg_left (heN l) hδ
    have he : Real.exp (s (l + 1) - s l) * E l = E (l + 1) := by
      unfold E
      rw [← Real.exp_add, sub_add_cancel]
    have h₁ := hhi (l + 1)
    push_cast at h₁
    apply (div_le_iff₀ hn).mpr
    rw [add_mul, div_mul_cancel₀ _ hn.ne']
    linarith [hlo l]

private lemma sp_radius_choice (R : ℕ → ℕ) (hR : ∀ p, 2 ≤ R p)
    (hlog : Tendsto (fun p : ℕ =>
      Real.log (Real.log (R p : ℝ)) / (p : ℝ)) atTop (𝓝 0))
    (a : ℝ) (ha : 0 < a) :
    ∀ᶠ l : ℕ in atTop, ∃ p : ℕ,
      (R p : ℝ) ≤ Real.exp (Real.sqrt ((l : ℝ) + 1)) ∧
      Real.exp (-a * (p : ℝ)) ≤ 1 / ((l : ℝ) + 1) ^ 2 := by
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.1
    (hlog.eventually (gt_mem_nhds (by positivity : 0 < a / 8)))
  have hnat : Tendsto (fun l : ℕ => (l : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun l : ℕ => Real.log ((l : ℝ) + 1)) atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact tendsto_atTop_mono (fun l => le_add_of_nonneg_right zero_le_one) hnat
  filter_upwards [ht.eventually (eventually_ge_atTop
    (a * ((p₀ : ℝ) + 1)))] with l hl
  let L := (l : ℝ) + 1
  have hL : 0 < L := by unfold L; positivity
  change a * ((p₀ : ℝ) + 1) ≤ Real.log L at hl
  let p : ℕ := ⌊2 * Real.log L / a⌋₊ + 1
  have hlogL : a ≤ Real.log L := by
    nlinarith [mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) p₀)]
  have hp : 0 < (p : ℝ) := by
    unfold p
    positivity
  have hlo : 2 * Real.log L ≤ (p : ℝ) * a := by
    apply (div_le_iff₀ ha).mp
    unfold p
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hhi : (p : ℝ) * a ≤ 2 * Real.log L + a := by
    have hnonneg : 0 ≤ 2 * Real.log L / a :=
      div_nonneg (mul_nonneg (by norm_num) (ha.le.trans hlogL)) ha.le
    have h := (le_div_iff₀ ha).mp (Nat.floor_le hnonneg)
    unfold p
    push_cast
    linarith
  have hge : p₀ ≤ p := by
    have h' : (p₀ : ℝ) ≤ (p : ℝ) := by
      apply le_of_mul_le_mul_right _ ha
      nlinarith
    exact_mod_cast h'
  have hbound : Real.log (Real.log (R p : ℝ)) < a / 8 * (p : ℝ) :=
    (div_lt_iff₀ hp).mp (hp₀ p hge)
  have hr : 1 < (R p : ℝ) := by
    exact_mod_cast (show 1 < R p from hR p)
  refine ⟨p, ?_, ?_⟩
  · have hl' : Real.log (Real.log (R p : ℝ)) ≤
        Real.log (Real.sqrt L) := by
      rw [Real.log_sqrt hL.le]
      linarith
    have he := Real.exp_le_exp.mpr hl'
    rw [Real.exp_log (Real.log_pos hr),
      Real.exp_log (Real.sqrt_pos.2 hL)] at he
    have he' := Real.exp_le_exp.mpr he
    rw [Real.exp_log (zero_lt_one.trans hr)] at he'
    exact he'
  · calc
      Real.exp (-a * (p : ℝ)) ≤ Real.exp (-(Real.log L + Real.log L)) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = 1 / L ^ 2 := by
        rw [Real.exp_neg, Real.exp_add, Real.exp_log hL, one_div, pow_two]

private lemma sp_exp_summable (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n)
    (R : ℕ → ℕ) (hR : ∀ p, 2 ≤ R p)
    (hlog : Tendsto (fun p : ℕ =>
      Real.log (Real.log (R p : ℝ)) / (p : ℝ)) atTop (𝓝 0))
    (C a : ℝ) (hC : 0 ≤ C) (ha : 0 < a)
    (hest : ∀ p n : ℕ, R p ≤ n → F n ≤ C * Real.exp (-a * (p : ℝ)))
    (N : ℕ → ℕ)
    (hN : ∀ l : ℕ, Real.exp (Real.sqrt ((l : ℝ) + 1)) ≤ (N l : ℝ)) :
    Summable (fun l => F (N l)) := by
  have hev : ∀ᶠ l : ℕ in atTop, F (N l) ≤ C * (1 / ((l : ℝ) + 1) ^ 2) := by
    filter_upwards [sp_radius_choice R hR hlog a ha] with l hl
    obtain ⟨p, hp, he⟩ := hl
    have hle : R p ≤ N l := by
      exact_mod_cast hp.trans (hN l)
    exact (hest p (N l) hle).trans (mul_le_mul_of_nonneg_left he hC)
  obtain ⟨l₀, hl₀⟩ := eventually_atTop.1 hev
  let t : ℕ → ℝ := fun n => 2 * C / (((n + l₀ : ℕ) : ℝ) + 1)
  have ht : ∀ n, 0 ≤ t n := by
    intro n
    unfold t
    positivity
  have hcomp : ∀ n, F (N (n + l₀)) ≤ t n - t (n + 1) := by
    intro n
    apply (hl₀ (n + l₀) (Nat.le_add_left _ _)).trans
    let x := ((n + l₀ : ℕ) : ℝ) + 1
    have hx : 1 ≤ x := by
      unfold x
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hx' : 0 < x := zero_lt_one.trans_le hx
    have he : t (n + 1) = 2 * C / (x + 1) := by
      unfold t x
      push_cast
      ring
    rw [he]
    change C * (1 / x ^ 2) ≤ 2 * C / x - 2 * C / (x + 1)
    field_simp
    <;> nlinarith [mul_nonneg hC (sub_nonneg.mpr hx)]
  have htel : ∀ n : ℕ,
      (∑ i ∈ Finset.range n, (t i - t (i + 1))) = t 0 - t n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hsum : Summable (fun n => t n - t (n + 1)) := by
    have hb : ∀ n : ℕ, (∑ i ∈ Finset.range n, (t i - t (i + 1))) ≤ t 0 := by
      intro n
      rw [htel]
      exact sub_le_self _ (ht n)
    apply summable_of_sum_le (c := t 0) (fun n => (hF _).trans (hcomp n))
    intro u
    have hsub : u ⊆ Finset.range (u.sup id + 1) := by
      intro n hn
      exact Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ => (hF _).trans (hcomp n))).trans (hb _)
  apply (summable_nat_add_iff l₀).mp
  exact Summable.of_nonneg_of_le (fun n => hF _) hcomp hsum

private lemma sp_realTanh_measurable : Measurable realTanh := by
  unfold realTanh
  exact (Real.measurable_exp.sub
    (Real.measurable_exp.comp measurable_id.neg)).div
    (Real.measurable_exp.add (Real.measurable_exp.comp measurable_id.neg))

private lemma sp_noisy_measurable {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (hh : Measurable h) (c : ℝ) (g : Lat k) :
    Measurable (noisyBit sys.S c h g) := by
  have hm : Measurable (fun z : sys.X × NoiseSpace k =>
      realTanh (h (actZ sys.S g z.1))) :=
    sp_realTanh_measurable.comp
      (hh.comp ((sp_act_measurable sys g).comp measurable_fst))
  have hu : Measurable (fun z : sys.X × NoiseSpace k => (z.2 g).val) :=
    measurable_subtype_coe.comp ((measurable_pi_apply g).comp measurable_snd)
  unfold noisyBit
  exact Measurable.ite
    (measurableSet_le hu
      ((measurable_const.add (measurable_const.mul hm)).div_const _))
    measurable_const measurable_const

private lemma sp_unit_cut (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    unitProb {u | u.val ≤ t} = ENNReal.ofReal t := by
  let A : Set (Set.Icc (0 : ℝ) 1) := {u | u.val ≤ t}
  have him : Subtype.val '' A = Set.Icc (0 : ℝ) t := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.property.1, hu⟩
    · intro hx
      exact ⟨⟨x, hx.1, hx.2.trans ht₁⟩, hx.2, rfl⟩
  have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) 1 :=
    fun _ hx => ⟨hx.1, hx.2.trans ht₁⟩
  change unitProb A = _
  unfold unitProb
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
    him, Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_self_of_subset_left hsub, Real.volume_Icc, sub_zero]

private lemma sp_unit_probability : IsProbabilityMeasure unitProb := by
  constructor
  have he : {u : Set.Icc (0 : ℝ) 1 | u.val ≤ 1} = Set.univ :=
    Set.eq_univ_of_forall fun u => u.property.2
  simpa only [he, ENNReal.ofReal_one] using sp_unit_cut 1 zero_le_one le_rfl

private lemma sp_noise_probability (k : ℕ) :
    IsProbabilityMeasure (noiseMeasure k) := by
  letI : IsProbabilityMeasure unitProb := sp_unit_probability
  unfold noiseMeasure
  infer_instance

private lemma sp_digit_probability {k : ℕ} (hk : 1 ≤ k)
    {D : ℕ → Finset (Lat k)} (hD : AdmissibleDigits k D) :
    IsProbabilityMeasure (sp_digit_measure D) := by
  let ρ : (j : ℕ) → Measure (D j) := fun j =>
    ((Fintype.card (D j) : ENNReal)⁻¹) • Measure.count
  have hρ : ∀ j, IsProbabilityMeasure (ρ j) := by
    intro j
    have hc : 0 < Fintype.card (D j) := by
      rw [Fintype.card_coe]
      exact lt_of_lt_of_le (by decide) (sp_digits_two hk hD j)
    have hc' : (Fintype.card (D j) : ENNReal) ≠ 0 := by
      exact_mod_cast hc.ne'
    constructor
    unfold ρ
    rw [Measure.smul_apply, smul_eq_mul]
    simpa using ENNReal.inv_mul_cancel hc' (ENNReal.natCast_ne_top _)
  letI : ∀ j, IsProbabilityMeasure (ρ j) := hρ
  change IsProbabilityMeasure (Measure.infinitePi ρ)
  infer_instance

private lemma sp_extended_probability {k : ℕ} (hk : 1 ≤ k)
    (sys : CommSystem k) {D : ℕ → Finset (Lat k)}
    (hD : AdmissibleDigits k D) :
    IsProbabilityMeasure (sp_extended sys D) := by
  letI := sp_digit_probability hk hD
  letI := sp_noise_probability k
  unfold sp_extended
  infer_instance

private lemma sp_prefix_measurable {k : ℕ} (D : ℕ → Finset (Lat k))
    (p : ℕ) : Measurable (fun ω : SPDigitSpace D => sp_prefix ω p) := by
  unfold sp_prefix
  apply Finset.measurable_fun_sum
  intro j _
  exact measurable_subtype_coe.comp (measurable_pi_apply j.val)

private lemma sp_past_le {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (hh : Measurable h) (c : ℝ)
    (α : Fin k → ℝ) (q : ℕ) (D : ℕ → Finset (Lat k)) :
    sp_past sys h c α q D ≤
      (inferInstance : MeasurableSpace
        (SPDigitSpace D × (sys.X × NoiseSpace k))) := by
  classical
  unfold sp_past
  refine sup_le measurable_fst.comap_le (iSup_le fun p => iSup_le fun g => ?_)
  let A : Set (Lat k) := {s |
    s + (q : ℤ) • g ∈ digitSumSet D p ∧ sp_height α g < 0}
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have hoff : MeasurableSet {z : SPDigitSpace D × (sys.X × NoiseSpace k) |
      sp_offset q z.1 p g ∧ sp_height α g < 0} :=
    measurable_fst ((sp_prefix_measurable D p) hA)
  have hm : Measurable (sp_masked sys h c α q D p g) := by
    unfold sp_masked
    exact Measurable.ite hoff
      ((sp_noisy_measurable sys h hh c g).comp measurable_snd)
      measurable_const
  exact hm.comap_le

private lemma sp_origin_measurable {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (hh : Measurable h) (c : ℝ)
    (D : ℕ → Finset (Lat k)) :
    Measurable (sp_origin sys h c D) :=
  sp_bitSign_measurable.comp
    ((sp_noisy_measurable sys h hh c 0).comp measurable_snd)

private def sp_clip (x : ℝ) : ℝ := max (-1 : ℝ) (min 1 x)

private lemma sp_clip_measurable : Measurable sp_clip := by
  exact measurable_const.max (measurable_const.min measurable_id)

private lemma sp_clip_bound (x : ℝ) : |sp_clip x| ≤ 1 := by
  exact abs_le.mpr ⟨le_max_left _ _,
    max_le (by norm_num) (min_le_left _ _)⟩

private lemma sp_mul_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {u v : X → ℝ}
    (hu : Integrable u μ) (hv : Measurable v)
    {B : ℝ} (hb : ∀ x, |v x| ≤ B) :
    Integrable (fun x => u x * v x) μ := by
  apply (hu.norm.mul_const B).mono'
    (hu.aestronglyMeasurable.mul hv.aestronglyMeasurable)
  filter_upwards with x
  change ‖u x * v x‖ ≤ ‖u x‖ * B
  simp only [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)

private lemma sp_integrable_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {u : X → ℝ}
    (hu : Measurable u) {B : ℝ} (hb : ∀ x, |u x| ≤ B) :
    Integrable u μ := by
  apply (integrable_const B).mono' hu.aestronglyMeasurable
  filter_upwards with x
  exact (Real.norm_eq_abs _).le.trans (hb x)

private lemma sp_integrable_of_square {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {u : X → ℝ}
    (hu : Measurable u) (h₂ : Integrable (fun x => u x ^ 2) μ) :
    Integrable u μ := by
  apply ((integrable_const (1 : ℝ)).add h₂).mono' hu.aestronglyMeasurable
  filter_upwards with x
  change ‖u x‖ ≤ 1 + u x ^ 2
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (u x + 1)],
    by nlinarith [sq_nonneg (u x - 1)]⟩

private lemma sp_measurable_lintegral_right {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] {f : X × Y → ENNReal}
    (hf : Measurable f) :
    Measurable (fun x => ∫⁻ y, f (x, y) ∂ν) := by
  first
  | exact hf.lintegral_prod_right'
  | exact hf.lintegral_prod_left'
  | exact Measurable.lintegral_prod_right hf
  | exact Measurable.lintegral_prod_left hf

private lemma sp_measurable_lintegral_left {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] {f : X × Y → ENNReal}
    (hf : Measurable f) :
    Measurable (fun y => ∫⁻ x, f (x, y) ∂μ) := by
  exact sp_measurable_lintegral_right μ
    (hf.comp (measurable_snd.prodMk measurable_fst))

open scoped NNReal in
private lemma sp_real_enorm (x : ℝ) :
    ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  change ENNReal.ofReal (‖x‖₊ : ℝ) = (‖x‖₊ : ENNReal)
  rw [ENNReal.ofReal_coe_nnreal]

private lemma sp_measurable_integral_left {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] {f : X × Y → ℝ}
    (hf : Measurable f) :
    Measurable (fun y => ∫ x, f (x, y) ∂μ) := by
  let A : Set Y := {y | (∫⁻ x, ‖f (x, y)‖ₑ ∂μ) < ⊤}
  have hn : Measurable (fun z => ‖f z‖ₑ) := by
    simp only [← sp_real_enorm]
    exact hf.norm.ennreal_ofReal
  have hA : MeasurableSet A :=
    measurableSet_lt (sp_measurable_lintegral_left μ hn) measurable_const
  let G : Y → ℝ := fun y =>
    (∫⁻ x, ENNReal.ofReal (f (x, y)) ∂μ).toReal -
    (∫⁻ x, ENNReal.ofReal (-f (x, y)) ∂μ).toReal
  have hG : Measurable G :=
    (sp_measurable_lintegral_left μ hf.ennreal_ofReal).ennreal_toReal.sub
      (sp_measurable_lintegral_left μ hf.neg.ennreal_ofReal).ennreal_toReal
  have he : (fun y => ∫ x, f (x, y) ∂μ) = A.indicator G := by
    funext y
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy]
      have hi : Integrable (fun x => f (x, y)) μ :=
        ⟨(hf.comp measurable_prodMk_right).aestronglyMeasurable, hy⟩
      exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi
    · rw [Set.indicator_of_notMem hy]
      exact integral_undef (fun hi => hy hi.hasFiniteIntegral)
  rw [he]
  exact hG.indicator hA

private lemma sp_integrable_comp_mp {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X → Y}
    (hT : MeasurePreserving T μ ν) {f : Y → ℝ}
    (hf : Integrable f ν) :
    Integrable (fun x => f (T x)) μ := by
  have hi : Integrable f (μ.map T) := by
    rw [hT.map_eq]
    exact hf
  exact (integrable_map_measure hi.aestronglyMeasurable
    hT.measurable.aemeasurable).mp hi

private lemma sp_ofReal_lintegral_finite {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) < ⊤ := by
  apply lt_of_le_of_lt _ hf.hasFiniteIntegral
  apply lintegral_mono
  intro x
  change ENNReal.ofReal (f x) ≤ ‖f x‖ₑ
  rw [← sp_real_enorm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

private lemma sp_integral_toReal_finite {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ENNReal} (hf : Measurable f)
    (hfin : (∫⁻ x, f x ∂μ) < ⊤) :
    Integrable (fun x => (f x).toReal) μ ∧
    (∫ x, (f x).toReal ∂μ) = (∫⁻ x, f x ∂μ).toReal := by
  have ha : ∀ᵐ x ∂μ, f x < ⊤ := by
    first
    | exact ae_lt_top hf hfin.ne
    | exact ae_lt_top hf.aemeasurable hfin.ne
    | exact ae_lt_top' hf.aemeasurable hfin.ne
  have he : (fun x => ENNReal.ofReal (f x).toReal) =ᵐ[μ] f := by
    filter_upwards [ha] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  have hi : Integrable (fun x => (f x).toReal) μ := by
    refine ⟨hf.ennreal_toReal.aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖(f x).toReal‖ₑ ∂μ) < ⊤
    have he' : (fun x => ‖(f x).toReal‖ₑ) =ᵐ[μ] f := by
      filter_upwards [he] with x hx
      change ‖(f x).toReal‖ₑ = f x
      rw [← sp_real_enorm, Real.norm_eq_abs,
        abs_of_nonneg ENNReal.toReal_nonneg]
      exact hx
    rwa [lintegral_congr_ae he']
  refine ⟨hi, ?_⟩
  have hnonneg : 0 ≤ᵐ[μ] (fun x => (f x).toReal) :=
    Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  have h := ofReal_integral_eq_lintegral_ofReal hi hnonneg
  rw [lintegral_congr_ae he] at h
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (integral_nonneg
    (fun _ => ENNReal.toReal_nonneg))] at h'
  exact h'

private lemma sp_fubini_real {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) (ρ : Measure Z)
    (e : X → Y → Z) (he : ∀ x, Measurable (e x))
    (hT : ∀ G : Z → ENNReal, Measurable G →
      Measurable (fun x => ∫⁻ y, G (e x y) ∂ν) ∧
      (∫⁻ z, G z ∂ρ) = ∫⁻ x, ∫⁻ y, G (e x y) ∂ν ∂μ)
    (F : Z → ℝ) (hF : Measurable F) (hi : Integrable F ρ) :
    (∫ z, F z ∂ρ) = ∫ x, ∫ y, F (e x y) ∂ν ∂μ := by
  let G : Z → ENNReal := fun z => ENNReal.ofReal (F z)
  let H : Z → ENNReal := fun z => ENNReal.ofReal (-F z)
  obtain ⟨hG, hGe⟩ := hT G hF.ennreal_ofReal
  obtain ⟨hH, hHe⟩ := hT H hF.neg.ennreal_ofReal
  have hGf : (∫⁻ x, ∫⁻ y, G (e x y) ∂ν ∂μ) < ⊤ := by
    rw [← hGe]
    exact sp_ofReal_lintegral_finite hi
  have hHf : (∫⁻ x, ∫⁻ y, H (e x y) ∂ν ∂μ) < ⊤ := by
    rw [← hHe]
    exact sp_ofReal_lintegral_finite hi.neg
  obtain ⟨hGi, hGt⟩ := sp_integral_toReal_finite hG hGf
  obtain ⟨hHi, hHt⟩ := sp_integral_toReal_finite hH hHf
  have hnorm : Measurable (fun z => ‖F z‖ₑ) := by
    simp only [← sp_real_enorm]
    exact hF.norm.ennreal_ofReal
  obtain ⟨hNm, hNe⟩ := hT (fun z => ‖F z‖ₑ) hnorm
  have hNf : (∫⁻ x, ∫⁻ y, ‖F (e x y)‖ₑ ∂ν ∂μ) < ⊤ := by
    rw [← hNe]
    exact hi.hasFiniteIntegral
  have hsec :
      (fun x => ∫ y, F (e x y) ∂ν) =ᵐ[μ]
      (fun x => (∫⁻ y, G (e x y) ∂ν).toReal -
        (∫⁻ y, H (e x y) ∂ν).toReal) := by
    filter_upwards [ae_lt_top hNm hNf.ne] with x hx
    have hi' : Integrable (fun y => F (e x y)) ν :=
      ⟨(hF.comp (he x)).aestronglyMeasurable, hx⟩
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi'
  rw [integral_congr_ae hsec, integral_sub hGi hHi, hGt, hHt, ← hGe, ← hHe]
  exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi

private lemma sp_integral_prod {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {F : X × Y → ℝ} (hF : Measurable F) (hi : Integrable F (μ.prod ν)) :
    (∫ z, F z ∂μ.prod ν) = ∫ x, ∫ y, F (x, y) ∂ν ∂μ := by
  refine sp_fubini_real μ ν (μ.prod ν) (fun x y => (x, y))
    (fun _ => measurable_prodMk_left) ?_ F hF hi
  intro G hG
  refine ⟨sp_measurable_lintegral_right ν hG, ?_⟩
  exact lintegral_prod _ hG.aemeasurable

private lemma sp_integral_prod_symm {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {F : X × Y → ℝ} (hF : Measurable F) (hi : Integrable F (μ.prod ν)) :
    (∫ z, F z ∂μ.prod ν) = ∫ y, ∫ x, F (x, y) ∂μ ∂ν := by
  refine sp_fubini_real ν μ (μ.prod ν) (fun y x => (x, y))
    (fun _ => measurable_prodMk_right) ?_ F hF hi
  intro G hG
  refine ⟨sp_measurable_lintegral_left μ hG, ?_⟩
  exact lintegral_prod_symm _ hG.aemeasurable

private lemma sp_residual_bounded {k : ℕ} (hk : 1 ≤ k)
    (sys : CommSystem k) (h : sys.X → ℝ) (hh : Measurable h)
    (c : ℝ) (α : Fin k → ℝ) (q : ℕ)
    (D : ℕ → Finset (Lat k)) (hD : AdmissibleDigits k D) :
    BoundedMeasurable (sp_residual sys h c α q D) := by
  letI := sp_digit_probability hk hD
  let μ := sp_extended sys D
  let Y := sp_origin sys h c D
  let Q := μ[Y | sp_past sys h c α q D]
  let F := fun z => Y z - sp_clip (Q z)
  have hm := sp_past_le sys h hh c α q D
  have hQ : Measurable Q :=
    (stronglyMeasurable_condExp.measurable).mono hm le_rfl
  have hF : Measurable F :=
    (sp_origin_measurable sys h hh c D).sub (sp_clip_measurable.comp hQ)
  have hb : ∀ z, |F z| ≤ 2 := by
    intro z
    apply (abs_sub _ _).trans
    have hy : |Y z| ≤ 1 := sp_bitSign_bound _
    linarith [sp_clip_bound (Q z)]
  change BoundedMeasurable
    (fun x => ∫ ω, F (ω, x) ∂sp_digit_measure D)
  refine ⟨sp_measurable_integral_left (sp_digit_measure D) hF, 2, ?_⟩
  intro x
  have hfx : Measurable (fun ω => F (ω, x)) :=
    hF.comp measurable_prodMk_right
  have hif : Integrable (fun ω => F (ω, x)) (sp_digit_measure D) :=
    sp_integrable_bound hfx (fun ω => hb (ω, x))
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ _ω, (2 : ℝ) ∂sp_digit_measure D := by
      apply integral_mono hif.norm (integrable_const _)
      intro ω
      exact (Real.norm_eq_abs _).le.trans (hb (ω, x))
    _ = 2 := by simp

private def sp_walk {k : ℕ} (sys : CommSystem k) (g : Lat k)
    (L : List (Fin k)) (x : sys.X) : sys.X :=
  L.foldl (fun y j => ((sys.S j : Equiv.Perm sys.X) ^ (g j)) y) x

private lemma sp_walk_commute {k : ℕ} (sys : CommSystem k) (g : Lat k)
    (i : Fin k) (n : ℤ) (L : List (Fin k)) (x : sys.X) :
    sp_walk sys g L (((sys.S i : Equiv.Perm sys.X) ^ n) x) =
      ((sys.S i : Equiv.Perm sys.X) ^ n) (sp_walk sys g L x) := by
  induction L generalizing x with
  | nil => rfl
  | cons j L ih =>
    have hc : Commute (sys.S j : Equiv.Perm sys.X)
        (sys.S i : Equiv.Perm sys.X) := by
      apply Equiv.ext
      exact sys.hcomm j i
    have hp := (hc.zpow_left (g j)).zpow_right n
    have he :
        ((sys.S j : Equiv.Perm sys.X) ^ (g j))
          (((sys.S i : Equiv.Perm sys.X) ^ n) x) =
        ((sys.S i : Equiv.Perm sys.X) ^ n)
          (((sys.S j : Equiv.Perm sys.X) ^ (g j)) x) :=
      congrArg (fun e : Equiv.Perm sys.X => e x) hp.eq
    change sp_walk sys g L
      (((sys.S j : Equiv.Perm sys.X) ^ (g j))
        (((sys.S i : Equiv.Perm sys.X) ^ n) x)) =
      ((sys.S i : Equiv.Perm sys.X) ^ n)
        (sp_walk sys g L (((sys.S j : Equiv.Perm sys.X) ^ (g j)) x))
    rw [he, ih]

private lemma sp_act_add {k : ℕ} (sys : CommSystem k) (g h : Lat k)
    (x : sys.X) :
    actZ sys.S (g + h) x = actZ sys.S g (actZ sys.S h x) := by
  have aux : ∀ (L : List (Fin k)) (y : sys.X),
      sp_walk sys (g + h) L y =
        sp_walk sys g L (sp_walk sys h L y) := by
    intro L
    induction L with
    | nil => intro y; rfl
    | cons j L ih =>
      intro y
      change sp_walk sys (g + h) L
        (((sys.S j : Equiv.Perm sys.X) ^ ((g + h) j)) y) =
        sp_walk sys g L
          (((sys.S j : Equiv.Perm sys.X) ^ (g j))
            (sp_walk sys h L (((sys.S j : Equiv.Perm sys.X) ^ (h j)) y)))
      rw [Pi.add_apply, zpow_add, ih]
      change sp_walk sys g L
        (sp_walk sys h L (((sys.S j : Equiv.Perm sys.X) ^ (g j))
          (((sys.S j : Equiv.Perm sys.X) ^ (h j)) y))) = _
      rw [sp_walk_commute]
  exact aux (List.finRange k) x

private lemma sp_act_preserving {k : ℕ} (sys : CommSystem k) (g : Lat k) :
    MeasurePreserving (actZ sys.S g) sys.μ sys.μ := by
  have hpow : ∀ j : Fin k, ∀ n : ℤ,
      MeasurePreserving (fun x => ((sys.S j : Equiv.Perm sys.X) ^ n) x)
        sys.μ sys.μ := by
    intro j n
    have aux : ∀ (e : Equiv.Perm sys.X),
        MeasurePreserving e sys.μ sys.μ →
        ∀ m : ℕ, MeasurePreserving (fun x => (e ^ m) x) sys.μ sys.μ := by
      intro e he m
      induction m with
      | zero =>
        rw [pow_zero]
        exact MeasurePreserving.id sys.μ
      | succ m ih =>
        rw [pow_succ]
        exact ih.comp he
    cases n with
    | ofNat m =>
      rw [Int.ofNat_eq_coe, zpow_natCast]
      exact aux _ (sys.hmp j) m
    | negSucc m =>
      rw [zpow_negSucc, ← inv_pow]
      have hinv : MeasurePreserving (sys.S j).symm sys.μ sys.μ := by
        refine ⟨(sys.S j).symm.measurable, ?_⟩
        calc
          sys.μ.map (sys.S j).symm =
              (sys.μ.map (sys.S j)).map (sys.S j).symm := by
                rw [(sys.hmp j).map_eq]
          _ = sys.μ := by
            rw [Measure.map_map (sys.S j).symm.measurable (sys.S j).measurable]
            have he : (sys.S j).symm ∘ (sys.S j) = id := by
              funext x
              simp
            rw [he, Measure.map_id]
      exact aux _ hinv (m + 1)
  have aux : ∀ L : List (Fin k),
      MeasurePreserving (sp_walk sys g L) sys.μ sys.μ := by
    intro L
    induction L with
    | nil => exact MeasurePreserving.id sys.μ
    | cons j L ih => exact ih.comp (hpow j (g j))
  exact aux (List.finRange k)

private lemma sp_prod_preserving {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {T : X → X} {R : Y → Y}
    (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R ν ν) :
    MeasurePreserving (fun z : X × Y => (T z.1, R z.2))
      (μ.prod ν) (μ.prod ν) := by
  let F : X × Y → X × Y := fun z => (T z.1, R z.2)
  have hF : Measurable F :=
    (hT.measurable.comp measurable_fst).prodMk
      (hR.measurable.comp measurable_snd)
  refine ⟨hF, ?_⟩
  ext E hE
  change (μ.prod ν).map F E = (μ.prod ν) E
  rw [Measure.map_apply hF hE, Measure.prod_apply (hF hE),
    Measure.prod_apply hE]
  let M : X → ENNReal := fun x => ν (Prod.mk x ⁻¹' E)
  have hM : Measurable M := by
    first
    | exact measurable_measure_prodMk_left hE
    | exact Measure.measurable_measure_prodMk_left hE
  calc
    _ = ∫⁻ x, M (T x) ∂μ := by
      apply lintegral_congr
      intro x
      have hx : MeasurableSet (Prod.mk (T x) ⁻¹' E) :=
        measurable_prodMk_left hE
      exact hR.measure_preimage hx.nullMeasurableSet
    _ = ∫⁻ x, M x ∂μ.map T :=
      (lintegral_map hM hT.measurable).symm
    _ = _ := by rw [hT.map_eq]

private lemma sp_noise_shift_preserving {k : ℕ} (v : Lat k) :
    MeasurePreserving (fun u : NoiseSpace k => fun g => u (g + v))
      (noiseMeasure k) (noiseMeasure k) := by
  classical
  letI := sp_unit_probability
  let R : NoiseSpace k → NoiseSpace k := fun u g => u (g + v)
  have hR : Measurable R := by
    apply measurable_pi_lambda
    intro g
    exact measurable_pi_apply (g + v)
  refine ⟨hR, ?_⟩
  change (noiseMeasure k).map R =
    Measure.infinitePi (fun _ : Lat k => unitProb)
  apply Measure.eq_infinitePi
  intro s t ht
  let f : Lat k → Lat k := fun g => g + v
  let t' : Lat k → Set (Set.Icc (0 : ℝ) 1) := fun g => t (g - v)
  have hinj : Function.Injective f := fun _ _ he => add_right_cancel he
  have htf : ∀ i, t' (f i) = t i := by
    intro i
    change t (i + v - v) = t i
    rw [add_sub_cancel_right]
  have he : R ⁻¹' ((s : Set (Lat k)).pi t) =
      (↑(s.image f) : Set (Lat k)).pi t' := by
    ext u
    change (∀ i ∈ s, u (i + v) ∈ t i) ↔
      ∀ j ∈ s.image f, u j ∈ t' j
    constructor
    · intro h j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      rw [htf]
      exact h i hi
    · intro h i hi
      have hh := h (f i) (Finset.mem_image_of_mem f hi)
      rw [htf] at hh
      exact hh
  have ht' : ∀ j ∈ s.image f, MeasurableSet (t' j) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    rw [htf]
    exact ht i hi
  rw [Measure.map_apply hR
    (MeasurableSet.pi s.countable_toSet (fun i hi => ht i hi)), he]
  unfold noiseMeasure
  rw [Measure.infinitePi_pi _ ht', Finset.prod_image hinj.injOn]
  exact Finset.prod_congr rfl fun i _ => congrArg unitProb (htf i)

private def sp_noise_equiv {k : ℕ} (v : Lat k) :
    NoiseSpace k ≃ᵐ NoiseSpace k where
  toFun u g := u (g + v)
  invFun u g := u (g - v)
  left_inv u := by
    funext g
    exact congrArg u (sub_add_cancel g v)
  right_inv u := by
    funext g
    exact congrArg u (add_sub_cancel_right g v)
  measurable_toFun := (sp_noise_shift_preserving v).measurable
  measurable_invFun := by
    apply measurable_pi_lambda
    intro g
    exact measurable_pi_apply (g - v)

private def sp_noise_action {k : ℕ} (j : Fin k) :
    NoiseSpace k ≃ᵐ NoiseSpace k :=
  sp_noise_equiv (basisVec j)

private lemma sp_noise_action_comm {k : ℕ} (i j : Fin k) (u : NoiseSpace k) :
    sp_noise_action i (sp_noise_action j u) =
      sp_noise_action j (sp_noise_action i u) := by
  funext g
  change u (g + basisVec i + basisVec j) =
    u (g + basisVec j + basisVec i)
  rw [add_right_comm]

private lemma sp_noisy_translate {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (v g : Lat k)
    (z : sys.X × NoiseSpace k) :
    noisyBit sys.S c h g (actZ sys.S v z.1, sp_noise_equiv v z.2) =
      noisyBit sys.S c h (g + v) z := by
  unfold noisyBit
  simp only [sp_act_add sys]
  rfl

private lemma sp_pull_integral {X : Type*} {m₀ : MeasurableSpace X}
    {μ : Measure X} [IsProbabilityMeasure μ]
    {m : MeasurableSpace X} (hm : m ≤ m₀)
    (u v : X → ℝ) (hu : Integrable u μ)
    (hv : Measurable[m] v)
    (huv : Integrable (fun x => u x * v x) μ) :
    (∫ x, u x * v x ∂μ) = ∫ x, μ[u | m] x * v x ∂μ := by
  have he : μ[u * v | m] =ᵐ[μ] μ[u | m] * v :=
    condExp_mul_of_aestronglyMeasurable_right
      hv.stronglyMeasurable.aestronglyMeasurable huv hu
  exact (integral_condExp (μ := μ) (f := u * v) hm).symm.trans
    (integral_congr_ae he)

private lemma sp_condExp_clip {X : Type*} {m₀ : MeasurableSpace X}
    {μ : Measure X} [IsProbabilityMeasure μ]
    {m : MeasurableSpace X} (hm : m ≤ m₀)
    (Y : X → ℝ) (hY : Measurable[m₀] Y) (hb : ∀ x, |Y x| ≤ 1) :
    (fun x => sp_clip (μ[Y | m] x)) =ᵐ[μ] μ[Y | m] := by
  letI : MeasurableSpace X := m₀
  have hi : Integrable Y μ := sp_integrable_bound hY hb
  have hl : (fun _ : X => (-1 : ℝ)) ≤ᵐ[μ] Y :=
    Eventually.of_forall fun x => (abs_le.mp (hb x)).1
  have hu : Y ≤ᵐ[μ] (fun _ : X => (1 : ℝ)) :=
    Eventually.of_forall fun x => (abs_le.mp (hb x)).2
  have hl' := condExp_mono (m := m) (integrable_const _) hi hl
  have hu' := condExp_mono (m := m) hi (integrable_const _) hu
  have hc : ∀ a : ℝ, μ[(fun _ : X => a) | m] = fun _ => a := by
    intro a
    exact condExp_of_stronglyMeasurable hm stronglyMeasurable_const
      (integrable_const _)
  rw [hc] at hl' hu'
  filter_upwards [hl', hu'] with x hx hy
  exact (show max (-1 : ℝ) (min 1 (μ[Y | m] x)) = μ[Y | m] x by
    rw [min_eq_right hy, max_eq_right hx])

private lemma sp_difference_centered {X : Type*} {m₀ : MeasurableSpace X}
    {μ : Measure X} [IsProbabilityMeasure μ]
    {m : MeasurableSpace X} (hm : m ≤ m₀)
    (Y : X → ℝ) (hY : Measurable[m₀] Y) (hb : ∀ x, |Y x| ≤ 1)
    (V : X → ℝ) (hV : Measurable[m] V)
    (hVb : ∃ B : ℝ, ∀ x, |V x| ≤ B) :
    (∫ x, (Y x - sp_clip (μ[Y | m] x)) * V x ∂μ) = 0 := by
  letI : MeasurableSpace X := m₀
  obtain ⟨B, hB⟩ := hVb
  have hi : Integrable Y μ := sp_integrable_bound hY hb
  have hVm : Measurable[m₀] V := hV.mono hm le_rfl
  have hYV := sp_mul_integrable hi hVm hB
  have hQ : Measurable[m] (μ[Y | m]) :=
    stronglyMeasurable_condExp.measurable
  have hC : Measurable[m₀] (fun x => sp_clip (μ[Y | m] x)) :=
    sp_clip_measurable.comp (hQ.mono hm le_rfl)
  have hCi : Integrable (fun x => sp_clip (μ[Y | m] x)) μ :=
    sp_integrable_bound hC (fun x => sp_clip_bound _)
  have hCV := sp_mul_integrable hCi hVm hB
  have hclip := sp_condExp_clip (μ := μ) hm Y hY hb
  simp_rw [sub_mul]
  rw [integral_sub hYV hCV, sp_pull_integral hm Y V hi hV hYV]
  apply sub_eq_zero.mpr
  apply integral_congr_ae
  filter_upwards [hclip] with x hx
  exact congrArg (fun t => t * V x) hx.symm

private lemma sp_positive_vertex_pair {k : ℕ}
    {D : ℕ → Finset (Lat k)} (hD : AdmissibleDigits k D)
    (n : ℕ) (r s : Fin (k + 1)) (hrs : r < s) :
    ∃ u ∈ D n, ∃ v ∈ D n, ∃ b : ℤ,
      0 < b ∧ u - v = b • (vertexVec s - vertexVec r) := by
  obtain ⟨u, hu, v, hv, b, hb, he⟩ := hD.2.1 n r s hrs
  rcases lt_or_gt_of_ne hb with hn | hp
  · refine ⟨v, hv, u, hu, -b, neg_pos.mpr hn, ?_⟩
    rw [neg_smul, ← he, neg_sub]
  · exact ⟨u, hu, v, hv, b, hp, he⟩

private def SPBlockPairs {k : ℕ} (q : ℕ) (D : ℕ → Finset (Lat k)) : Prop :=
  ∀ (J : Fin q → ℕ) (r s : Fin (k + 1)), r < s →
    ∃ (u v : Fin q → Lat k) (b : ℤ),
      (∀ j, u j ∈ D (J j)) ∧ (∀ j, v j ∈ D (J j)) ∧
      0 < b ∧
      (∑ j : Fin q, (u j - v j)) =
        (q : ℤ) • (b • (vertexVec s - vertexVec r))

private lemma sp_block_pairs {k q : ℕ} (hq : 1 ≤ q)
    {D : ℕ → Finset (Lat k)} (hD : AdmissibleDigits k D) :
    SPBlockPairs q D := by
  classical
  intro J r s hrs
  have hp : ∀ j : Fin q, ∃ u ∈ D (J j), ∃ v ∈ D (J j), ∃ b : ℤ,
      0 < b ∧ u - v = b • (vertexVec s - vertexVec r) :=
    fun j => sp_positive_vertex_pair hD (J j) r s hrs
  choose u hu v hv a ha he using hp
  obtain ⟨l, t, hlt, htq, hdvd⟩ := exists_subarray_sum_dvd hq a
  let I := Finset.univ.filter (fun j : Fin q => l ≤ j.val ∧ j.val < t)
  have hI : I.Nonempty := by
    refine ⟨⟨l, by omega⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hlt⟩
  have hpos : 0 < ∑ j ∈ I, a j :=
    Finset.sum_pos (fun j _ => ha j) hI
  obtain ⟨b, hb⟩ := hdvd
  change (∑ j ∈ I, a j) = (q : ℤ) * b at hb
  have hbpos : 0 < b := by
    by_contra hn
    have hn' : b ≤ 0 := le_of_not_gt hn
    have hh := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ (q : ℤ) by omega) hn'
    rw [← hb] at hh
    exact (not_lt_of_ge hh) hpos
  let w : Fin q → Lat k := fun j => if j ∈ I then v j else u j
  have hw : ∀ j, w j ∈ D (J j) := by
    intro j
    unfold w
    split
    · exact hv j
    · exact hu j
  refine ⟨u, w, b, hu, hw, hbpos, ?_⟩
  calc
    (∑ j : Fin q, (u j - w j)) = ∑ j ∈ I, (u j - w j) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ I)
      intro j _ hj
      simp [w, hj]
    _ = ∑ j ∈ I, a j • (vertexVec s - vertexVec r) := by
      apply Finset.sum_congr rfl
      intro j hj
      simpa only [w, if_pos hj] using he j
    _ = (q : ℤ) • (b • (vertexVec s - vertexVec r)) := by
      rw [← Finset.sum_smul, hb, mul_smul]

private lemma sp_prefix_succ {k : ℕ} {D : ℕ → Finset (Lat k)}
    (ω : SPDigitSpace D) (p : ℕ) :
    sp_prefix ω (p + 1) = sp_prefix ω p + (ω p).val := by
  unfold sp_prefix
  rw [Fin.sum_univ_castSucc]
  rfl

private lemma sp_offset_succ {k : ℕ} {D : ℕ → Finset (Lat k)}
    (q : ℕ) (ω : SPDigitSpace D) (p : ℕ) (g : Lat k)
    (hg : sp_offset q ω p g) :
    sp_offset q ω (p + 1) g := by
  obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hg
  let v : Fin (p + 1) → Lat k := Fin.snoc u (ω p).val
  have hv : v ∈ Fintype.piFinset (fun j : Fin (p + 1) => D j.val) := by
    apply Fintype.mem_piFinset.mpr
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [v] using (ω p).property
    · simpa [v] using Fintype.mem_piFinset.mp hu i
  apply Finset.mem_image.mpr
  refine ⟨v, hv, ?_⟩
  change (∑ j, v j) = sp_prefix ω (p + 1) + (q : ℤ) • g
  rw [Fin.sum_univ_castSucc, sp_prefix_succ]
  simp only [v, Fin.snoc_castSucc, Fin.snoc_last]
  change (∑ j, u j) = sp_prefix ω p + (q : ℤ) • g at he
  rw [he, add_right_comm]

private lemma sp_offset_mono {k : ℕ} {D : ℕ → Finset (Lat k)}
    (q : ℕ) (ω : SPDigitSpace D) {n p : ℕ} (hn : n ≤ p)
    (g : Lat k) (hg : sp_offset q ω n g) :
    sp_offset q ω p g := by
  induction p, hn using Nat.le_induction with
  | base => exact hg
  | succ p _ ih => exact sp_offset_succ q ω p g ih

private def sp_patch {k : ℕ} {D : ℕ → Finset (Lat k)}
    (p : ℕ) (ξ ω : SPDigitSpace D) : SPDigitSpace D :=
  fun j => if j < p then ξ j else ω j

private def sp_cell {k : ℕ} {D : ℕ → Finset (Lat k)}
    (p : ℕ) (ξ : SPDigitSpace D) : Set (SPDigitSpace D) :=
  {ω | ∀ j : ℕ, j < p → ω j = ξ j}

private lemma sp_patch_measurable {k : ℕ} {D : ℕ → Finset (Lat k)}
    (p : ℕ) (ξ : SPDigitSpace D) :
    Measurable (sp_patch p ξ) := by
  apply measurable_pi_lambda
  intro j
  by_cases hj : j < p
  · simp only [sp_patch, if_pos hj]
    exact measurable_const
  · simp only [sp_patch, if_neg hj]
    exact measurable_pi_apply j

private lemma sp_patch_twice {k : ℕ} {D : ℕ → Finset (Lat k)}
    (p : ℕ) (ξ η ω : SPDigitSpace D) :
    sp_patch p ξ (sp_patch p η ω) = sp_patch p ξ ω := by
  funext j
  by_cases hj : j < p <;> simp [sp_patch, hj]

private lemma sp_patch_cell {k : ℕ} {D : ℕ → Finset (Lat k)}
    (p : ℕ) (ξ ω : SPDigitSpace D) (hω : ω ∈ sp_cell p ξ) :
    sp_patch p ξ ω = ω := by
  funext j
  by_cases hj : j < p
  · exact (if_pos hj).trans (hω j hj).symm
  · exact if_neg hj

private lemma sp_patch_prefix {k : ℕ} {D : ℕ → Finset (Lat k)}
    (p : ℕ) (ξ ω : SPDigitSpace D) :
    sp_prefix (sp_patch p ξ ω) p = sp_prefix ξ p := by
  unfold sp_prefix
  apply Finset.sum_congr rfl
  intro j _
  simp [sp_patch, j.isLt]

private lemma sp_patch_delta {k : ℕ} {D : ℕ → Finset (Lat k)}
    (p : ℕ) (ξ η ω : SPDigitSpace D) (v : Lat k)
    (he : sp_prefix η p = sp_prefix ξ p + v)
    (n : ℕ) (hn : p ≤ n) :
    sp_prefix (sp_patch p η ω) n =
      sp_prefix (sp_patch p ξ ω) n + v := by
  induction n, hn using Nat.le_induction with
  | base => rw [sp_patch_prefix, sp_patch_prefix, he]
  | succ n hn ih =>
    rw [sp_prefix_succ, sp_prefix_succ, ih]
    simp only [sp_patch, if_neg (not_lt.mpr hn)]
    exact add_right_comm _ _ _

private lemma sp_patch_offset {k : ℕ} {D : ℕ → Finset (Lat k)}
    (q p : ℕ) (ξ η ω : SPDigitSpace D) (d g : Lat k)
    (he : sp_prefix η p = sp_prefix ξ p + (q : ℤ) • d)
    (n : ℕ) (hg : sp_offset q (sp_patch p η ω) n g) :
    sp_offset q (sp_patch p ξ ω) (max p n) (g + d) := by
  have h := sp_offset_mono q (sp_patch p η ω) (le_max_right p n) g hg
  unfold sp_offset at h ⊢
  rw [sp_patch_delta p ξ η ω _ he _ (le_max_left p n)] at h
  rw [smul_add, ← add_assoc, add_right_comm]
  exact h

private lemma sp_height_add {k : ℕ} (α : Fin k → ℝ) (g d : Lat k) :
    sp_height α (g + d) = sp_height α g + sp_height α d := by
  simp [sp_height, mul_add, Finset.sum_add_distrib]

private lemma sp_cell_box {k : ℕ} {D : ℕ → Finset (Lat k)}
    (p : ℕ) (ξ : SPDigitSpace D) :
    sp_cell p ξ = (↑(Finset.range p) : Set ℕ).pi (fun j => {ξ j}) := by
  ext ω
  change (∀ j : ℕ, j < p → ω j = ξ j) ↔
    ∀ j ∈ Finset.range p, ω j ∈ ({ξ j} : Set (D j))
  simp

private lemma sp_cell_measurable {k : ℕ} {D : ℕ → Finset (Lat k)}
    (p : ℕ) (ξ : SPDigitSpace D) :
    MeasurableSet (sp_cell p ξ) := by
  rw [sp_cell_box]
  exact MeasurableSet.pi (Finset.range p).countable_toSet
    (fun j _ => measurableSet_singleton (ξ j))

private def sp_letter {k : ℕ} (D : ℕ → Finset (Lat k)) (j : ℕ) :
    Measure (D j) :=
  ((Fintype.card (D j) : ENNReal)⁻¹) • Measure.count

private lemma sp_letter_probability {k : ℕ} (hk : 1 ≤ k)
    {D : ℕ → Finset (Lat k)} (hD : AdmissibleDigits k D) (j : ℕ) :
    IsProbabilityMeasure (sp_letter D j) := by
  have hc : 0 < Fintype.card (D j) := by
    rw [Fintype.card_coe]
    exact lt_of_lt_of_le (by decide) (sp_digits_two hk hD j)
  have hc' : (Fintype.card (D j) : ENNReal) ≠ 0 := by
    exact_mod_cast hc.ne'
  constructor
  unfold sp_letter
  rw [Measure.smul_apply, smul_eq_mul]
  simpa using ENNReal.inv_mul_cancel hc' (ENNReal.natCast_ne_top _)

private lemma sp_cell_mass_ne_zero {k : ℕ} (hk : 1 ≤ k)
    {D : ℕ → Finset (Lat k)} (hD : AdmissibleDigits k D)
    (p : ℕ) (ξ : SPDigitSpace D) :
    (sp_digit_measure D).real (sp_cell p ξ) ≠ 0 := by
  letI := sp_digit_probability hk hD
  letI : ∀ j, IsProbabilityMeasure (sp_letter D j) :=
    sp_letter_probability hk hD
  have hn : sp_digit_measure D (sp_cell p ξ) ≠ 0 := by
    rw [sp_cell_box]
    change Measure.infinitePi (sp_letter D)
      ((↑(Finset.range p) : Set ℕ).pi (fun j => {ξ j})) ≠ 0
    rw [Measure.infinitePi_pi _ (fun j _ => measurableSet_singleton (ξ j))]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    simp [sp_letter, Measure.smul_apply]
  exact ENNReal.toReal_ne_zero.mpr ⟨hn, measure_ne_top _ _⟩

private lemma sp_patch_preserving {k : ℕ} (hk : 1 ≤ k)
    {D : ℕ → Finset (Lat k)} (hD : AdmissibleDigits k D)
    (p : ℕ) :
    MeasurePreserving
      (fun z : SPDigitSpace D × SPDigitSpace D => sp_patch p z.1 z.2)
      ((sp_digit_measure D).prod (sp_digit_measure D)) (sp_digit_measure D) := by
  classical
  letI := sp_digit_probability hk hD
  letI : ∀ j, IsProbabilityMeasure (sp_letter D j) :=
    sp_letter_probability hk hD
  let T : SPDigitSpace D × SPDigitSpace D → SPDigitSpace D :=
    fun z => sp_patch p z.1 z.2
  have hT : Measurable T := by
    apply measurable_pi_lambda
    intro j
    by_cases hj : j < p
    · simp only [T, sp_patch, if_pos hj]
      exact (measurable_pi_apply j).comp measurable_fst
    · simp only [T, sp_patch, if_neg hj]
      exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hT, ?_⟩
  change ((sp_digit_measure D).prod (sp_digit_measure D)).map T =
    Measure.infinitePi (sp_letter D)
  apply Measure.eq_infinitePi
  intro s t ht
  let a : (j : ℕ) → Set (D j) :=
    fun j => if j < p then t j else Set.univ
  let b : (j : ℕ) → Set (D j) :=
    fun j => if j < p then Set.univ else t j
  have ha : ∀ j ∈ s, MeasurableSet (a j) := by
    intro j hj
    unfold a
    split
    · exact ht j hj
    · exact MeasurableSet.univ
  have hb : ∀ j ∈ s, MeasurableSet (b j) := by
    intro j hj
    unfold b
    split
    · exact MeasurableSet.univ
    · exact ht j hj
  have he : T ⁻¹' ((s : Set ℕ).pi t) =
      ((s : Set ℕ).pi a) ×ˢ ((s : Set ℕ).pi b) := by
    ext z
    change (∀ j ∈ s, sp_patch p z.1 z.2 j ∈ t j) ↔
      (∀ j ∈ s, z.1 j ∈ a j) ∧ (∀ j ∈ s, z.2 j ∈ b j)
    constructor
    · intro h
      constructor
      · intro j hj
        by_cases hp : j < p
        · simpa [a, sp_patch, hp] using h j hj
        · simp [a, hp]
      · intro j hj
        by_cases hp : j < p
        · simp [b, hp]
        · simpa [b, sp_patch, hp] using h j hj
    · rintro ⟨h₁, h₂⟩ j hj
      by_cases hp : j < p
      · simpa [a, sp_patch, hp] using h₁ j hj
      · simpa [b, sp_patch, hp] using h₂ j hj
  rw [Measure.map_apply hT
    (MeasurableSet.pi s.countable_toSet (fun j hj => ht j hj)),
    he, Measure.prod_prod]
  change Measure.infinitePi (sp_letter D) ((s : Set ℕ).pi a) *
      Measure.infinitePi (sp_letter D) ((s : Set ℕ).pi b) = _
  rw [Measure.infinitePi_pi _ ha, Measure.infinitePi_pi _ hb,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j < p <;> simp [a, b, hj]

private lemma sp_patch_integral {k : ℕ} (hk : 1 ≤ k)
    {D : ℕ → Finset (Lat k)} (hD : AdmissibleDigits k D)
    (p : ℕ) (ξ : SPDigitSpace D) (H : SPDigitSpace D → ℝ)
    (hH : Measurable H) {B : ℝ} (hB : ∀ ω, |H ω| ≤ B) :
    (∫ ω, (sp_cell p ξ).indicator H ω ∂sp_digit_measure D) =
      (sp_digit_measure D).real (sp_cell p ξ) *
        ∫ ω, H (sp_patch p ξ ω) ∂sp_digit_measure D := by
  classical
  letI := sp_digit_probability hk hD
  let ρ := sp_digit_measure D
  let C := sp_cell p ξ
  let U := C.indicator H
  let T : SPDigitSpace D × SPDigitSpace D → SPDigitSpace D :=
    fun z => sp_patch p z.1 z.2
  have hT : MeasurePreserving T (ρ.prod ρ) ρ :=
    sp_patch_preserving hk hD p
  have hC : MeasurableSet C := sp_cell_measurable p ξ
  have hU : Measurable U := hH.indicator hC
  have hi : Integrable U ρ :=
    (sp_integrable_bound (μ := ρ) hH hB).indicator hC
  let b := ∫ ω, H (sp_patch p ξ ω) ∂ρ
  have hsec : ∀ ω, (∫ η, U (T (ω, η)) ∂ρ) =
      C.indicator (fun _ => b) ω := by
    intro ω
    by_cases hω : ω ∈ C
    · rw [Set.indicator_of_mem hω]
      apply integral_congr_ae
      filter_upwards with η
      have he : T (ω, η) = sp_patch p ξ η := by
        funext j
        by_cases hj : j < p
        · simp only [T, sp_patch, if_pos hj, hω j hj]
        · simp only [T, sp_patch, if_neg hj]
      have ht : T (ω, η) ∈ C := by
        intro j hj
        exact (if_pos hj).trans (hω j hj)
      change C.indicator H (T (ω, η)) = H (sp_patch p ξ η)
      rw [Set.indicator_of_mem ht, he]
    · rw [Set.indicator_of_notMem hω]
      have hz : ∀ η, U (T (ω, η)) = 0 := by
        intro η
        apply Set.indicator_of_notMem
        intro ht
        apply hω
        intro j hj
        have h := ht j hj
        simpa only [T, sp_patch, if_pos hj] using h
      simp_rw [hz]
      simp
  change (∫ ω, U ω ∂ρ) = ρ.real C * b
  calc
    _ = ∫ ω, U ω ∂(ρ.prod ρ).map T := by rw [hT.map_eq]
    _ = ∫ z, U (T z) ∂ρ.prod ρ :=
      integral_map hT.measurable.aemeasurable hU.aestronglyMeasurable
    _ = ∫ ω, ∫ η, U (T (ω, η)) ∂ρ ∂ρ :=
      sp_integral_prod (hU.comp hT.measurable) (sp_integrable_comp_mp hT hi)
    _ = ∫ ω, C.indicator (fun _ => b) ω ∂ρ := by
      simp_rw [hsec]
    _ = _ := by
      rw [integral_indicator hC, setIntegral_const, smul_eq_mul]

private lemma sp_patch_integral_prod {k : ℕ} (hk : 1 ≤ k)
    {D : ℕ → Finset (Lat k)} (hD : AdmissibleDigits k D)
    {X : Type} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (p : ℕ) (ξ : SPDigitSpace D) (H : SPDigitSpace D × X → ℝ)
    (hH : Measurable H) {B : ℝ} (hB : ∀ z, |H z| ≤ B) :
    (∫ z, (Prod.fst ⁻¹' sp_cell p ξ).indicator H z
      ∂(sp_digit_measure D).prod ν) =
      (sp_digit_measure D).real (sp_cell p ξ) *
        ∫ z, H (sp_patch p ξ z.1, z.2) ∂(sp_digit_measure D).prod ν := by
  letI := sp_digit_probability hk hD
  let ρ := sp_digit_measure D
  let C : Set (SPDigitSpace D × X) := Prod.fst ⁻¹' sp_cell p ξ
  let A : SPDigitSpace D × X → SPDigitSpace D × X :=
    fun z => (sp_patch p ξ z.1, z.2)
  have hC : MeasurableSet C := measurable_fst (sp_cell_measurable p ξ)
  have hA : Measurable A :=
    ((sp_patch_measurable p ξ).comp measurable_fst).prodMk measurable_snd
  have hi : Integrable H (ρ.prod ν) := sp_integrable_bound hH hB
  have hAi : Integrable (H ∘ A) (ρ.prod ν) :=
    sp_integrable_bound (hH.comp hA) (fun z => hB (A z))
  change (∫ z, C.indicator H z ∂ρ.prod ν) =
    ρ.real (sp_cell p ξ) * ∫ z, (H ∘ A) z ∂ρ.prod ν
  rw [sp_integral_prod_symm (hH.indicator hC) (hi.indicator hC),
    sp_integral_prod_symm (hH.comp hA) hAi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have h := sp_patch_integral hk hD p ξ (fun ω => H (ω, x))
    (hH.comp measurable_prodMk_right) (fun ω => hB (ω, x))
  have he : ∀ ω, C.indicator H (ω, x) =
      (sp_cell p ξ).indicator (fun η => H (η, x)) ω := by
    intro ω
    by_cases hω : ω ∈ sp_cell p ξ
    · have hz : (ω, x) ∈ C := hω
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hω]
    · have hz : (ω, x) ∉ C := hω
      rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hω]
  simp_rw [he]
  exact h

private def sp_patch_lift {k : ℕ} (sys : CommSystem k)
    {D : ℕ → Finset (Lat k)} (p : ℕ) (ξ : SPDigitSpace D)
    (z : SPDigitSpace D × (sys.X × NoiseSpace k)) :
    SPDigitSpace D × (sys.X × NoiseSpace k) :=
  (sp_patch p ξ z.1, z.2)

private def sp_rebase {k : ℕ} (sys : CommSystem k)
    {D : ℕ → Finset (Lat k)} (p : ℕ) (ξ : SPDigitSpace D)
    (g : Lat k) (z : SPDigitSpace D × (sys.X × NoiseSpace k)) :
    SPDigitSpace D × (sys.X × NoiseSpace k) :=
  (sp_patch p ξ z.1, actZ sys.S g z.2.1, sp_noise_equiv g z.2.2)

private lemma sp_rebase_fst {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ)
    (q : ℕ) {D : ℕ → Finset (Lat k)}
    (p : ℕ) (ξ : SPDigitSpace D) :
    Measurable[MeasurableSpace.comap (sp_patch_lift sys p ξ)
      (sp_past sys h c α q D)]
      (fun z : SPDigitSpace D × (sys.X × NoiseSpace k) =>
        (sp_patch_lift sys p ξ z).1) := by
  intro s hs
  refine ⟨Prod.fst ⁻¹' s, ?_, rfl⟩
  have hl : MeasurableSpace.comap Prod.fst
      (inferInstance : MeasurableSpace (SPDigitSpace D)) ≤
      sp_past sys h c α q D := le_sup_left
  exact hl _ ⟨s, hs, rfl⟩

private lemma sp_rebase_patch {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ)
    (q : ℕ) {D : ℕ → Finset (Lat k)}
    (p : ℕ) (ξ η : SPDigitSpace D) (d : Lat k) :
    Measurable[MeasurableSpace.comap (sp_patch_lift sys p ξ)
      (sp_past sys h c α q D)]
      (fun z : SPDigitSpace D × (sys.X × NoiseSpace k) =>
        (sp_rebase sys p η d z).1) := by
  have he' :
      (fun z : SPDigitSpace D × (sys.X × NoiseSpace k) =>
        (sp_rebase sys p η d z).1) =
      sp_patch p η ∘ (fun z => (sp_patch_lift sys p ξ z).1) := by
    funext z
    exact (sp_patch_twice p η ξ z.1).symm
  rw [he']
  exact (sp_patch_measurable p η).comp (sp_rebase_fst sys h c α q p ξ)

private lemma sp_rebase_M {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ)
    (q : ℕ) {D : ℕ → Finset (Lat k)}
    (p : ℕ) (ξ : SPDigitSpace D) (n : ℕ) (g : Lat k) :
    Measurable[MeasurableSpace.comap (sp_patch_lift sys p ξ)
      (sp_past sys h c α q D)]
      (sp_masked sys h c α q D n g ∘ sp_patch_lift sys p ξ) := by
  intro s _
  refine ⟨sp_masked sys h c α q D n g ⁻¹' s, ?_, rfl⟩
  have hl : MeasurableSpace.comap (sp_masked sys h c α q D n g) ⊤ ≤
      sp_past sys h c α q D := by
    unfold sp_past
    exact le_sup_of_le_right (le_iSup_of_le n (le_iSup_of_le g le_rfl))
  exact hl _ ⟨s, trivial, rfl⟩

private lemma sp_rebase_MR {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ)
    (q : ℕ) {D : ℕ → Finset (Lat k)}
    (p : ℕ) (ξ η : SPDigitSpace D) (d : Lat k)
    (he : sp_prefix η p = sp_prefix ξ p + (q : ℤ) • d)
    (hd : sp_height α d < 0) (n : ℕ) (g : Lat k) :
    Measurable[MeasurableSpace.comap (sp_patch_lift sys p ξ)
      (sp_past sys h c α q D)]
      (sp_masked sys h c α q D n g ∘ sp_rebase sys p η d) := by
  let E : Set (SPDigitSpace D × (sys.X × NoiseSpace k)) :=
    {z | sp_offset q (sp_rebase sys p η d z).1 n g ∧ sp_height α g < 0}
  let B : Set (Lat k) :=
    {s | s + (q : ℤ) • g ∈ digitSumSet D n ∧ sp_height α g < 0}
  have hE : MeasurableSet[MeasurableSpace.comap (sp_patch_lift sys p ξ)
      (sp_past sys h c α q D)] E :=
    (sp_rebase_patch sys h c α q p ξ η d)
      ((sp_prefix_measurable D n) (Set.to_countable B).measurableSet)
  have he' :
      sp_masked sys h c α q D n g ∘ sp_rebase sys p η d =
      fun z => @ite _ (z ∈ E) (Classical.propDecidable _)
        (sp_masked sys h c α q D (max p n) (g + d) (sp_patch_lift sys p ξ z)) 0 := by
    funext z
    by_cases hz : z ∈ E
    · have hz' : sp_offset q (sp_rebase sys p η d z).1 n g ∧ sp_height α g < 0 := hz
      have ho : sp_offset q (sp_patch_lift sys p ξ z).1 (max p n) (g + d) :=
        sp_patch_offset q p ξ η z.1 d g he n hz'.1
      have hh : sp_height α (g + d) < 0 := by
        rw [sp_height_add]
        exact add_neg hz'.2 hd
      simp only [Function.comp_apply, sp_masked, if_pos hz, if_pos hz',
        if_pos (And.intro ho hh)]
      exact sp_noisy_translate sys h c d g z.2
    · have hz' : ¬ (sp_offset q (sp_rebase sys p η d z).1 n g ∧ sp_height α g < 0) := hz
      simp only [Function.comp_apply, sp_masked, if_neg hz, if_neg hz']
  rw [he']
  letI : DecidablePred (· ∈ E) := fun z => Classical.propDecidable (z ∈ E)
  exact Measurable.ite hE
    (sp_rebase_M sys h c α q p ξ (max p n) (g + d)) measurable_const

private lemma sp_rebase_origin {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ)
    (q : ℕ) {D : ℕ → Finset (Lat k)}
    (p : ℕ) (ξ η : SPDigitSpace D) (d : Lat k)
    (he : sp_prefix η p = sp_prefix ξ p + (q : ℤ) • d)
    (hd : sp_height α d < 0) :
    Measurable[MeasurableSpace.comap (sp_patch_lift sys p ξ)
      (sp_past sys h c α q D)]
      (sp_origin sys h c D ∘ sp_rebase sys p η d) := by
  have he' :
      sp_origin sys h c D ∘ sp_rebase sys p η d =
      bitSign ∘ (sp_masked sys h c α q D p d ∘ sp_patch_lift sys p ξ) := by
    funext z
    have ho : sp_offset q (sp_patch_lift sys p ξ z).1 p d := by
      change sp_prefix (sp_patch p ξ z.1) p + (q : ℤ) • d ∈ digitSumSet D p
      rw [sp_patch_prefix, ← he]
      exact sp_prefix_mem η p
    change bitSign (noisyBit sys.S c h 0
        (actZ sys.S d z.2.1, sp_noise_equiv d z.2.2)) =
      bitSign (sp_masked sys h c α q D p d (sp_patch_lift sys p ξ z))
    rw [sp_noisy_translate sys h c d 0 z.2, zero_add]
    simp only [sp_masked, if_pos (And.intro ho hd)]
    rfl
  rw [he']
  exact sp_bitSign_measurable.comp (sp_rebase_M sys h c α q p ξ p d)

private lemma sp_past_comap_le {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ) (q : ℕ)
    (D : ℕ → Finset (Lat k))
    (R : SPDigitSpace D × (sys.X × NoiseSpace k) →
      SPDigitSpace D × (sys.X × NoiseSpace k))
    {m' : MeasurableSpace (SPDigitSpace D × (sys.X × NoiseSpace k))}
    (h1 : MeasurableSpace.comap (fun z => (R z).1)
      (inferInstance : MeasurableSpace (SPDigitSpace D)) ≤ m')
    (h2 : ∀ n g, MeasurableSpace.comap (sp_masked sys h c α q D n g ∘ R) ⊤ ≤ m') :
    MeasurableSpace.comap R (sp_past sys h c α q D) ≤ m' := by
  unfold sp_past
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine sup_le h1 (iSup_le fun n => ?_)
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun g => ?_
  rw [MeasurableSpace.comap_comp]
  exact h2 n g

private lemma sp_rebase_past {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ)
    (q : ℕ) {D : ℕ → Finset (Lat k)}
    (p : ℕ) (ξ η : SPDigitSpace D) (d : Lat k)
    (he : sp_prefix η p = sp_prefix ξ p + (q : ℤ) • d)
    (hd : sp_height α d < 0)
    (F : SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ)
    (hadapt : Measurable[sp_past sys h c α q D ⊔
      MeasurableSpace.comap (sp_origin sys h c D)
        (inferInstance : MeasurableSpace ℝ)] F) :
    Measurable[MeasurableSpace.comap (sp_patch_lift sys p ξ)
      (sp_past sys h c α q D)] (F ∘ sp_rebase sys p η d) := by
  have hR : MeasurableSpace.comap (sp_rebase sys p η d)
      (sp_past sys h c α q D ⊔
        MeasurableSpace.comap (sp_origin sys h c D)
          (inferInstance : MeasurableSpace ℝ)) ≤
      MeasurableSpace.comap (sp_patch_lift sys p ξ)
        (sp_past sys h c α q D) := by
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
    refine sup_le (sp_past_comap_le sys h c α q D (sp_rebase sys p η d)
      (sp_rebase_patch sys h c α q p ξ η d).comap_le ?_)
      (sp_rebase_origin sys h c α q p ξ η d he hd).comap_le
    intro n g
    exact le_trans
      (MeasurableSpace.comap_mono (fun _ _ => MeasurableSet.of_discrete))
      (sp_rebase_MR sys h c α q p ξ η d he hd n g).comap_le
  exact measurable_iff_comap_le.mpr
    (by
      rw [← MeasurableSpace.comap_comp]
      exact (MeasurableSpace.comap_mono hadapt.comap_le).trans hR)

private lemma sp_patch_centered {k : ℕ} (hk : 1 ≤ k)
    (sys : CommSystem k) (h : sys.X → ℝ) (hh : Measurable h)
    (c : ℝ) (α : Fin k → ℝ) (q : ℕ)
    {D : ℕ → Finset (Lat k)} (hD : AdmissibleDigits k D)
    (F : SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ)
    (hF : Measurable F) (hb : ∀ z, |F z| ≤ 2)
    (hcenter : ∀ V : SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ,
      Measurable[sp_past sys h c α q D] V →
      (∃ B : ℝ, ∀ z, |V z| ≤ B) →
      (∫ z, F z * V z ∂sp_extended sys D) = 0)
    (p : ℕ) (ξ : SPDigitSpace D)
    (V : SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ)
    (hV : Measurable[MeasurableSpace.comap (sp_patch_lift sys p ξ)
      (sp_past sys h c α q D)] V)
    {B : ℝ} (hB : 0 ≤ B) (hVb : ∀ z, |V z| ≤ B) :
    (∫ z, F (sp_patch_lift sys p ξ z) * V (sp_patch_lift sys p ξ z)
      ∂sp_extended sys D) = 0 := by
  classical
  letI := sp_noise_probability k
  let Z := SPDigitSpace D × (sys.X × NoiseSpace k)
  let A := sp_patch_lift sys p ξ
  let C : Set Z := Prod.fst ⁻¹' sp_cell p ξ
  let G := C.indicator V
  have hA : Measurable A :=
    ((sp_patch_measurable p ξ).comp measurable_fst).prodMk measurable_snd
  have hm := sp_past_le sys h hh c α q D
  have hVm : Measurable V := by
    intro s hs
    obtain ⟨t, ht, he⟩ := hV hs
    rw [← he]
    exact hA (hm _ ht)
  have hC : MeasurableSet[sp_past sys h c α q D] C := by
    have hl : MeasurableSpace.comap Prod.fst
        (inferInstance : MeasurableSpace (SPDigitSpace D)) ≤
        sp_past sys h c α q D := le_sup_left
    exact hl _ ⟨sp_cell p ξ, sp_cell_measurable p ξ, rfl⟩
  have hfix : ∀ z ∈ C, A z = z := by
    intro z hz
    exact Prod.ext (sp_patch_cell p ξ z.1 hz) rfl
  have hG : Measurable[sp_past sys h c α q D] G := by
    intro s hs
    obtain ⟨t, ht, he⟩ := hV hs
    change A ⁻¹' t = V ⁻¹' s at he
    have he' : G ⁻¹' s =
        (C ∩ t) ∪ (Cᶜ ∩ (fun _ : Z => (0 : ℝ)) ⁻¹' s) := by
      ext z
      by_cases hz : z ∈ C
      · have hz' : z ∈ t ↔ V z ∈ s := by
          change z ∈ t ↔ z ∈ V ⁻¹' s
          rw [← he]
          change z ∈ t ↔ A z ∈ t
          rw [hfix z hz]
        simp [G, hz, hz']
      · simp [G, hz]
    rw [he']
    exact (hC.inter ht).union (hC.compl.inter (measurable_const hs))
  have hGb : ∀ z, |G z| ≤ B := by
    intro z
    by_cases hz : z ∈ C
    · simpa [G, hz] using hVb z
    · simpa [G, hz] using hB
  have hz := hcenter G hG ⟨B, hGb⟩
  let H : Z → ℝ := fun z => F z * V z
  have hH : Measurable H := hF.mul hVm
  have hHb : ∀ z, |H z| ≤ 2 * B := by
    intro z
    unfold H
    rw [abs_mul]
    exact mul_le_mul (hb z) (hVb z) (abs_nonneg _) (by norm_num)
  have he : (fun z => F z * G z) = C.indicator H := by
    funext z
    by_cases hzc : z ∈ C <;> simp [G, H, hzc]
  rw [he] at hz
  have ht := sp_patch_integral_prod hk hD (sys.μ.prod (noiseMeasure k))
    p ξ H hH hHb
  have he' : (sp_digit_measure D).real (sp_cell p ξ) *
      (∫ z, F (A z) * V (A z) ∂sp_extended sys D) = 0 :=
    ht.symm.trans hz
  exact (mul_eq_zero.mp he').resolve_left (sp_cell_mass_ne_zero hk hD p ξ)

private def SPTopOrtho {k : ℕ} (sys : CommSystem k)
    (α : Fin k → ℝ) (q : ℕ) (D : ℕ → Finset (Lat k))
    (F : SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ) : Prop :=
  ∀ (p : ℕ) (ξ : SPDigitSpace D)
    (ι : Type) (s : Finset ι) (η : ι → SPDigitSpace D) (d : ι → Lat k),
    (∀ j ∈ s, sp_prefix (η j) p = sp_prefix ξ p + (q : ℤ) • d j) →
    (∀ j ∈ s, sp_height α (d j) < 0) →
    (∫ z, F (sp_patch_lift sys p ξ z) *
      (∏ j ∈ s, F (sp_rebase sys p (η j) (d j) z))
      ∂sp_extended sys D) = 0

private lemma sp_top_ortho {k : ℕ} (hk : 1 ≤ k)
    (sys : CommSystem k) (h : sys.X → ℝ) (hh : Measurable h)
    (c : ℝ) (α : Fin k → ℝ) (q : ℕ)
    {D : ℕ → Finset (Lat k)} (hD : AdmissibleDigits k D)
    (F : SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ)
    (hF : Measurable F) (hb : ∀ z, |F z| ≤ 2)
    (hadapt : Measurable[sp_past sys h c α q D ⊔
      MeasurableSpace.comap (sp_origin sys h c D)
        (inferInstance : MeasurableSpace ℝ)] F)
    (hcenter : ∀ V : SPDigitSpace D × (sys.X × NoiseSpace k) → ℝ,
      Measurable[sp_past sys h c α q D] V →
      (∃ B : ℝ, ∀ z, |V z| ≤ B) →
      (∫ z, F z * V z ∂sp_extended sys D) = 0) :
    SPTopOrtho sys α q D F := by
  classical
  intro p ξ ι s η d he hd
  let A := sp_patch_lift sys p ξ
  let R := fun j => sp_rebase sys p (η j) (d j)
  let V := fun z => ∏ j ∈ s, F (R j z)
  have hV : Measurable[MeasurableSpace.comap A (sp_past sys h c α q D)] V := by
    apply Finset.measurable_fun_prod
    intro j hj
    exact sp_rebase_past sys h c α q p ξ (η j) (d j)
      (he j hj) (hd j hj) F hadapt
  have hVb : ∀ z, |V z| ≤ (2 : ℝ) ^ s.card := by
    intro z
    have aux : ∀ t : Finset ι,
        |∏ j ∈ t, F (R j z)| ≤ (2 : ℝ) ^ t.card := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert j t hj ih =>
        rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj,
          pow_succ', abs_mul]
        exact mul_le_mul (hb _) ih (abs_nonneg _) (by norm_num)
    exact aux s
  have hzero := sp_patch_centered hk sys h hh c α q hD F hF hb hcenter
    p ξ V hV (by positivity) hVb
  have hVA : ∀ z, V (A z) = V z := by
    intro z
    apply Finset.prod_congr rfl
    intro j _
    have hr : R j (A z) = R j z := by
      simp only [R, A, sp_rebase, sp_patch_lift, sp_patch_twice]
    rw [hr]
  change (∫ z, F (A z) * V (A z) ∂sp_extended sys D) = 0 at hzero
  simp_rw [hVA] at hzero
  exact hzero

private lemma sp_past_eq_impl {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ) (q : ℕ)
    (D : ℕ → Finset (Lat k)) :
    sp_past sys h c α q D = SparseEstImpl.sp_past sys h c α q D := by
  unfold sp_past SparseEstImpl.sp_past sp_masked
  congr 1
  refine iSup_congr fun p => iSup_congr fun g => ?_
  congr 1
  funext z
  have hiff : (sp_offset q z.1 p g ∧ sp_height α g < 0) ↔
      (SparseEstImpl.sp_offset q z.1 p g ∧ SparseEstImpl.sp_height α g < 0) := Iff.rfl
  by_cases hcond : sp_offset q z.1 p g ∧ sp_height α g < 0
  · have hcond' := hiff.mp hcond
    simp [hcond, hcond']
  · have hcond' : ¬ (SparseEstImpl.sp_offset q z.1 p g ∧ SparseEstImpl.sp_height α g < 0) :=
      fun hc => hcond (hiff.mpr hc)
    simp [hcond, hcond']

private lemma sp_residual_eq_impl {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ) (q : ℕ)
    (D : ℕ → Finset (Lat k)) :
    sp_residual sys h c α q D = SparseEstImpl.sp_residual sys h c α q D := by
  funext x
  unfold sp_residual SparseEstImpl.sp_residual
  rw [sp_past_eq_impl]
  rfl

private lemma sp_residual_estimate {k : ℕ} (hk : 1 ≤ k)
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
  rw [sp_residual_eq_impl]
  exact SparseEstImpl.sp_residual_estimate hk sys f hfm hfbd i h hh hc₀ hc₁ α hα hli q hq D hD

private lemma sp_residual_cancellation {k : ℕ} (hk : 1 ≤ k)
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
      ∀ᵐ z ∂sys.μ.prod (noiseMeasure k),
        Tendsto (fun N => multiAvg (prodEquiv sys.S R)
          (Function.update (fun j (x : sys.X × NoiseSpace k) => f j x.1)
            i (sp_residual sys h c α q D)) N z) atTop (𝓝 0) := by
  obtain ⟨hprob, R, hR, hcomm, hb, C, a, hC, ha, hest⟩ :=
    sp_residual_estimate hk sys f hfm hfbd i h hh hc₀ hc₁ α hα hli q hq D hD
  letI : IsProbabilityMeasure (noiseMeasure k) := hprob
  refine ⟨hprob, R, hR, hcomm, hb, ?_⟩
  let T := prodEquiv sys.S R
  let Z := sp_residual sys h c α q D
  let g := Function.update (fun j (x : sys.X × NoiseSpace k) => f j x.1) i Z
  let μ := sys.μ.prod (noiseMeasure k)
  let v : ℕ → sys.X × NoiseSpace k → ℝ :=
    fun n z => ∏ j : Fin k, g j ((T j)^[n] z)
  obtain ⟨hZ, M, hM⟩ := hb
  let B := max (1 : ℝ) M
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have hgm : ∀ j, Measurable (g j) := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa [g, Z] using hZ
    · simpa [g, Function.update_of_ne hj, Function.comp_def] using
        (hfm j).comp (measurable_fst :
          Measurable (Prod.fst : sys.X × NoiseSpace k → sys.X))
  have hgb : ∀ j z, |g j z| ≤ B := by
    intro j z
    by_cases hj : j = i
    · subst j
      simp only [g, Function.update_self]
      exact (hM z).trans (le_max_right _ _)
    · simp only [g, Function.update_of_ne hj]
      exact (hfbd j z.1).trans (le_max_left _ _)
  have hvm : ∀ n, Measurable (v n) := by
    intro n
    apply Finset.measurable_fun_prod
    intro j _
    exact (hgm j).comp ((T j).measurable.iterate n)
  have hvb : ∀ n z, |v n z| ≤ ∏ _j : Fin k, B := by
    intro n z
    have aux : ∀ s : Finset (Fin k),
        |∏ j ∈ s, g j ((T j)^[n] z)| ≤ ∏ _j ∈ s, B := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.prod_insert hj, abs_mul]
        exact mul_le_mul (hgb j _) ih (abs_nonneg _) hB
    exact aux Finset.univ
  obtain ⟨N, hNpos, hNmono, hNratio, hN⟩ := sp_length_schedule
  let F : ℕ → ℝ := fun n => ∫ z, |multiAvg T g n z| ∂μ
  have hF : ∀ n, 0 ≤ F n := by
    intro n
    exact integral_nonneg (fun z => abs_nonneg _)
  have hr : ∀ p, 2 ≤ digitRadius D p := by
    intro p
    exact Nat.le_add_right _ _
  have hs : Summable (fun l => F (N l)) :=
    sp_exp_summable F hF (digitRadius D) hr hD.2.2.2 C a hC ha hest N hN
  have hprod : 0 ≤ ∏ _j : Fin k, B :=
    Finset.prod_nonneg (fun _ _ => hB)
  exact ae_tendsto_zero_of_subseq_l1_summable (μ := μ)
    v hvm hprod hvb N hNpos hNmono hNratio hs

private lemma sp_unit_sign_mean {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (x : ℝ) :
    (∫ u, bitSign (if u.val ≤ (1 + c * realTanh x) / 2 then 0 else 1)
      ∂unitProb) = c * realTanh x := by
  letI := sp_unit_probability
  let t := (1 + c * realTanh x) / 2
  have hb := abs_lt.mp (abs_realTanh_lt_one x)
  have ht₀ : 0 ≤ t := by
    unfold t
    nlinarith [mul_lt_mul_of_pos_left hb.1 hc₀]
  have ht₁ : t ≤ 1 := by
    unfold t
    nlinarith [mul_lt_mul_of_pos_left hb.2 hc₀]
  let A : Set (Set.Icc (0 : ℝ) 1) := {u | u.val ≤ t}
  have hA : MeasurableSet A :=
    measurableSet_le measurable_subtype_coe measurable_const
  have hmass : unitProb.real A = t := by
    unfold Measure.real
    rw [sp_unit_cut t ht₀ ht₁, ENNReal.toReal_ofReal ht₀]
  have he :
      (fun u : Set.Icc (0 : ℝ) 1 =>
        bitSign (if u.val ≤ t then 0 else 1)) =
      (fun u => A.indicator (fun _ => (2 : ℝ)) u - 1) := by
    funext u
    by_cases hu : u.val ≤ t
    · have hu' : u ∈ A := hu
      rw [if_pos hu, Set.indicator_of_mem hu']
      norm_num [bitSign]
    · have hu' : u ∉ A := hu
      rw [if_neg hu, Set.indicator_of_notMem hu']
      simp [bitSign, show (1 : Bit) ≠ 0 by decide]
  change (∫ u, bitSign (if u.val ≤ t then 0 else 1) ∂unitProb) = _
  rw [he, integral_sub ((integrable_const _).indicator hA) (integrable_const _),
    integral_indicator hA, setIntegral_const, integral_const, hmass]
  simp [t, smul_eq_mul] <;> ring

private def sp_refresh {k : ℕ} {Ω X : Type}
    (z : Ω × (X × NoiseSpace k)) (t : Set.Icc (0 : ℝ) 1) :
    Ω × (X × NoiseSpace k) :=
  (z.1, z.2.1, Function.update z.2.2 0 t)

private lemma sp_refresh_noise {k : ℕ} :
    MeasurePreserving
      (fun p : NoiseSpace k × Set.Icc (0 : ℝ) 1 =>
        Function.update p.1 0 p.2)
      ((noiseMeasure k).prod unitProb) (noiseMeasure k) := by
  classical
  letI := sp_unit_probability
  letI := sp_noise_probability k
  let R : NoiseSpace k × Set.Icc (0 : ℝ) 1 → NoiseSpace k :=
    fun p => Function.update p.1 0 p.2
  have hR : Measurable R := by
    apply measurable_pi_lambda
    intro g
    by_cases hg : g = 0
    · subst g
      simp only [R, Function.update_self]
      exact measurable_snd
    · simp only [R, Function.update_of_ne hg]
      exact (measurable_pi_apply g).comp measurable_fst
  refine ⟨hR, ?_⟩
  change ((noiseMeasure k).prod unitProb).map R =
    Measure.infinitePi (fun _ : Lat k => unitProb)
  apply Measure.eq_infinitePi
  intro s t ht
  have hbox : MeasurableSet ((s : Set (Lat k)).pi t) :=
    MeasurableSet.pi s.countable_toSet (fun i hi => ht i hi)
  rw [Measure.map_apply hR hbox]
  have he : R ⁻¹' ((s : Set (Lat k)).pi t) =
      ((↑(s.erase 0) : Set (Lat k)).pi t) ×ˢ
        (if (0 : Lat k) ∈ s then t 0 else Set.univ) := by
    ext z
    change (∀ i ∈ s, Function.update z.1 0 z.2 i ∈ t i) ↔
      (∀ i ∈ s.erase 0, z.1 i ∈ t i) ∧
        z.2 ∈ (if (0 : Lat k) ∈ s then t 0 else Set.univ)
    constructor
    · intro h
      constructor
      · intro i hi
        obtain ⟨hne, his⟩ := Finset.mem_erase.mp hi
        simpa only [Function.update_of_ne hne] using h i his
      · by_cases h0 : (0 : Lat k) ∈ s
        · rw [if_pos h0]
          simpa only [Function.update_self] using h 0 h0
        · rw [if_neg h0]
          exact Set.mem_univ _
    · rintro ⟨h, h0⟩ i hi
      by_cases he : i = 0
      · subst i
        rw [if_pos hi] at h0
        simpa only [Function.update_self] using h0
      · rw [Function.update_of_ne he]
        exact h i (Finset.mem_erase.mpr ⟨he, hi⟩)
  rw [he, Measure.prod_prod]
  unfold noiseMeasure
  have ht' : ∀ i ∈ s.erase (0 : Lat k), MeasurableSet (t i) :=
    fun i hi => ht i (Finset.mem_erase.mp hi).2
  rw [Measure.infinitePi_pi _ ht']
  by_cases h0 : (0 : Lat k) ∈ s
  · rw [if_pos h0]
    exact Finset.prod_erase_mul _ _ h0
  · rw [if_neg h0, measure_univ, mul_one, Finset.erase_eq_of_notMem h0]

private lemma sp_refresh_lift {X Y T : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace T]
    (μ : Measure X) (ν : Measure Y) (τ : Measure T)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    (R : Y × T → Y) (hR : MeasurePreserving R (ν.prod τ) ν) :
    MeasurePreserving
      (fun z : (X × Y) × T => (z.1.1, R (z.1.2, z.2)))
      ((μ.prod ν).prod τ) (μ.prod ν) := by
  let F : (X × Y) × T → X × Y :=
    fun z => (z.1.1, R (z.1.2, z.2))
  have hF : Measurable F :=
    (measurable_fst.comp measurable_fst).prodMk
      (hR.measurable.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  refine ⟨hF, ?_⟩
  ext E hE
  change (((μ.prod ν).prod τ).map F) E = (μ.prod ν) E
  rw [Measure.map_apply hF hE]
  rw [Measure.prod_apply (hF hE), Measure.prod_apply hE]
  have hinner : Measurable (fun z : X × Y =>
      τ (Prod.mk z ⁻¹' (F ⁻¹' E))) := by
    first
    | exact measurable_measure_prodMk_left (hF hE)
    | exact Measure.measurable_measure_prodMk_left (hF hE)
  rw [lintegral_prod _ hinner.aemeasurable]
  apply lintegral_congr
  intro x
  have hx : MeasurableSet (Prod.mk x ⁻¹' E) :=
    measurable_prodMk_left hE
  have hp := hR.measure_preimage hx.nullMeasurableSet
  rw [Measure.prod_apply (hR.measurable hx)] at hp
  exact hp

private lemma sp_refresh_preserving {k : ℕ} {Ω X : Type}
    [MeasurableSpace Ω] [MeasurableSpace X]
    (ρ : Measure Ω) (μ : Measure X)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] :
    MeasurePreserving
      (fun p : (Ω × (X × NoiseSpace k)) × Set.Icc (0 : ℝ) 1 =>
        sp_refresh p.1 p.2)
      ((ρ.prod (μ.prod (noiseMeasure k))).prod unitProb)
      (ρ.prod (μ.prod (noiseMeasure k))) := by
  letI := sp_unit_probability
  letI := sp_noise_probability k
  have h₁ := sp_refresh_lift μ (noiseMeasure k) unitProb
    (fun p => Function.update p.1 0 p.2) (sp_refresh_noise (k := k))
  exact sp_refresh_lift ρ (μ.prod (noiseMeasure k)) unitProb
    (fun z => (z.1.1, Function.update z.1.2 0 z.2)) h₁

private lemma sp_past_refresh {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ) (q : ℕ)
    (D : ℕ → Finset (Lat k)) (t : Set.Icc (0 : ℝ) 1) :
    sp_past sys h c α q D ≤
      MeasurableSpace.comap
        (fun z : SPDigitSpace D × (sys.X × NoiseSpace k) => sp_refresh z t) ⊤ := by
  classical
  unfold sp_past
  refine sup_le ?_ (iSup_le fun p => iSup_le fun g => ?_)
  · rintro _ ⟨s, _, rfl⟩
    exact ⟨Prod.fst ⁻¹' s, trivial, rfl⟩
  · let F := sp_masked sys h c α q D p g
    have he : ∀ z, F (sp_refresh z t) = F z := by
      intro z
      by_cases hg : g = 0
      · subst g
        simp [F, sp_masked, sp_height, sp_refresh]
      · simp [F, sp_masked, sp_refresh, noisyBit, Function.update_of_ne hg]
    rintro _ ⟨s, _, rfl⟩
    refine ⟨F ⁻¹' s, trivial, ?_⟩
    ext z
    change F (sp_refresh z t) ∈ s ↔ F z ∈ s
    rw [he]

private lemma sp_predictor_refresh {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ) (q : ℕ)
    (D : ℕ → Finset (Lat k))
    (z : SPDigitSpace D × (sys.X × NoiseSpace k))
    (t : Set.Icc (0 : ℝ) 1) :
    sp_predictor sys h c α q D (sp_refresh z t) =
      sp_predictor sys h c α q D z := by
  let P := sp_predictor sys h c α q D
  let R := fun w : SPDigitSpace D × (sys.X × NoiseSpace k) =>
    sp_refresh w t
  have hP : Measurable[sp_past sys h c α q D] P :=
    stronglyMeasurable_condExp.measurable
  have hle := sp_past_refresh sys h c α q D t
  obtain ⟨s, _, hs⟩ := hle _ (hP (measurableSet_singleton (P z)))
  change R ⁻¹' s = P ⁻¹' {P z} at hs
  have hz : R z ∈ s := by
    change z ∈ R ⁻¹' s
    rw [hs]
    exact rfl
  have hid : R (R z) = R z := by
    simp [R, sp_refresh, Function.update_idem]
  change R z ∈ P ⁻¹' {P z}
  rw [← hs]
  change R (R z) ∈ s
  rwa [hid]

private lemma sp_center_origin {X : Type*} {m₀ : MeasurableSpace X}
    {μ : Measure X} [IsProbabilityMeasure μ]
    {m : MeasurableSpace X} (hm : m ≤ m₀)
    (H Y : X → ℝ) (hH : Integrable H μ)
    (hY : Measurable[m₀] Y) (hb : ∀ x, |Y x| ≤ 1) :
    (∫ x, H x * (Y x - sp_clip (μ[Y | m] x)) ∂μ) =
      ∫ x, (H x - μ[H | m] x) * Y x ∂μ := by
  letI : MeasurableSpace X := m₀
  let P := μ[H | m]
  let Q := μ[Y | m]
  let C := fun x => sp_clip (Q x)
  have hP : Measurable[m] P := stronglyMeasurable_condExp.measurable
  have hQ : Measurable[m] Q := stronglyMeasurable_condExp.measurable
  have hC : Measurable[m] C := sp_clip_measurable.comp hQ
  have hPi : Integrable P μ := integrable_condExp
  have hYi : Integrable Y μ := sp_integrable_bound hY hb
  have hHY := sp_mul_integrable hH hY hb
  have hHC : Integrable (fun x => H x * C x) μ :=
    sp_mul_integrable hH (hC.mono hm le_rfl) (fun x => sp_clip_bound (Q x))
  have hPY : Integrable (fun x => P x * Y x) μ :=
    sp_mul_integrable hPi hY hb
  have hYP : Integrable (fun x => Y x * P x) μ := by
    simpa only [mul_comm] using hPY
  have hclip : C =ᵐ[μ] Q := sp_condExp_clip hm Y hY hb
  have he : (∫ x, H x * C x ∂μ) = ∫ x, P x * Y x ∂μ := by
    calc
      _ = ∫ x, P x * C x ∂μ :=
        sp_pull_integral hm H C hH hC hHC
      _ = ∫ x, Q x * P x ∂μ := by
        apply integral_congr_ae
        filter_upwards [hclip] with x hx
        rw [hx, mul_comm]
      _ = ∫ x, Y x * P x ∂μ :=
        (sp_pull_integral hm Y P hYi hP hYP).symm
      _ = ∫ x, P x * Y x ∂μ := by
        simp only [mul_comm]
  change (∫ x, H x * (Y x - C x) ∂μ) =
    ∫ x, (H x - P x) * Y x ∂μ
  simp_rw [mul_sub, sub_mul]
  rw [integral_sub hHY hHC, integral_sub hHY hPY, he]

private lemma sp_center_tanh {X : Type*} {m₀ : MeasurableSpace X}
    {μ : Measure X} [IsProbabilityMeasure μ]
    {m : MeasurableSpace X} (hm : m ≤ m₀)
    (H : X → ℝ) (hH : Measurable[m₀] H) (hHi : Integrable H μ) (c : ℝ) :
    let P := μ[H | m]
    Integrable (fun x =>
      (H x - P x) * (realTanh (H x) - realTanh (P x))) μ ∧
    (∫ x, (H x - P x) * (c * realTanh (H x)) ∂μ) =
      ∫ x, c * ((H x - P x) * (realTanh (H x) - realTanh (P x))) ∂μ := by
  letI : MeasurableSpace X := m₀
  let P := μ[H | m]
  have hP : Measurable[m] P := stronglyMeasurable_condExp.measurable
  have hPi : Integrable P μ := integrable_condExp
  let T := fun x => realTanh (P x)
  have hT : Measurable[m] T := sp_realTanh_measurable.comp hP
  have hTm : Measurable[m₀] T := hT.mono hm le_rfl
  have hTb : ∀ x, |T x| ≤ 1 := fun x => (abs_realTanh_lt_one _).le
  have hHT := sp_mul_integrable hHi hTm hTb
  have hPT := sp_mul_integrable hPi hTm hTb
  have hz : (∫ x, (H x - P x) * T x ∂μ) = 0 := by
    simp_rw [sub_mul]
    rw [integral_sub hHT hPT]
    exact sub_eq_zero.mpr (sp_pull_integral hm H T hHi hT hHT)
  have hd : Integrable (fun x => H x - P x) μ := hHi.sub hPi
  have hu : Integrable (fun x => (H x - P x) * realTanh (H x)) μ :=
    sp_mul_integrable hd (sp_realTanh_measurable.comp hH)
      (fun x => (abs_realTanh_lt_one (H x)).le)
  have hv : Integrable (fun x => (H x - P x) * T x) μ :=
    sp_mul_integrable hd hTm hTb
  have he : (fun x => (H x - P x) * (realTanh (H x) - realTanh (P x))) =
      (fun x => (H x - P x) * realTanh (H x) - (H x - P x) * T x) := by
    funext x
    exact mul_sub _ _ _
  constructor
  · rw [he]
    exact hu.sub hv
  · have he' : ∀ x, (H x - P x) * (c * realTanh (H x)) =
        c * ((H x - P x) * realTanh (H x)) := by
      intro x
      ring
    change (∫ x, (H x - P x) * (c * realTanh (H x)) ∂μ) =
      ∫ x, c * ((H x - P x) * (realTanh (H x) - realTanh (P x))) ∂μ
    simp_rw [he']
    rw [integral_const_mul, integral_const_mul, he, integral_sub hu hv, hz,
      sub_zero]

private lemma sp_lift_integrable {k : ℕ} (hk : 1 ≤ k)
    (sys : CommSystem k) (h : sys.X → ℝ) (hi : Integrable h sys.μ)
    (D : ℕ → Finset (Lat k)) (hD : AdmissibleDigits k D) :
    Integrable (sp_lift sys D h) (sp_extended sys D) := by
  letI := sp_digit_probability hk hD
  letI := sp_noise_probability k
  have hf : MeasurePreserving Prod.fst
      (sys.μ.prod (noiseMeasure k)) sys.μ := by
    refine ⟨measurable_fst, ?_⟩
    ext E hE
    have he : (Prod.fst : sys.X × NoiseSpace k → sys.X) ⁻¹' E =
        E ×ˢ Set.univ := by
      ext x
      simp
    rw [Measure.map_apply measurable_fst hE, he, Measure.prod_prod,
      measure_univ, mul_one]
  have hs : MeasurePreserving Prod.snd (sp_extended sys D)
      (sys.μ.prod (noiseMeasure k)) := by
    refine ⟨measurable_snd, ?_⟩
    ext E hE
    have he : (Prod.snd : SPDigitSpace D × (sys.X × NoiseSpace k) →
        sys.X × NoiseSpace k) ⁻¹' E = Set.univ ×ˢ E := by
      ext x
      simp
    unfold sp_extended
    rw [Measure.map_apply measurable_snd hE, he, Measure.prod_prod,
      measure_univ, one_mul]
  exact sp_integrable_comp_mp (hf.comp hs) hi

private lemma sp_origin_response {k : ℕ} (hk : 1 ≤ k)
    (sys : CommSystem k) (h : sys.X → ℝ) (hh : Measurable h)
    {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (α : Fin k → ℝ) (q : ℕ) (D : ℕ → Finset (Lat k))
    (hD : AdmissibleDigits k D)
    (hi : Integrable (sp_lift sys D h) (sp_extended sys D)) :
    let H := sp_lift sys D h
    let P := sp_predictor sys h c α q D
    (∫ z, (H z - P z) * sp_origin sys h c D z ∂sp_extended sys D) =
      ∫ z, (H z - P z) * (c * realTanh (H z)) ∂sp_extended sys D := by
  classical
  letI := sp_unit_probability
  letI := sp_digit_probability hk hD
  letI := sp_noise_probability k
  let μ := sp_extended sys D
  letI : IsProbabilityMeasure μ := sp_extended_probability hk sys hD
  let H := sp_lift sys D h
  let P := sp_predictor sys h c α q D
  let Y := sp_origin sys h c D
  let G := fun z => (H z - P z) * Y z
  let R := fun p : (SPDigitSpace D × (sys.X × NoiseSpace k)) ×
      Set.Icc (0 : ℝ) 1 => sp_refresh p.1 p.2
  have hR : MeasurePreserving R (μ.prod unitProb) μ :=
    sp_refresh_preserving (sp_digit_measure D) sys.μ
  have hm := sp_past_le sys h hh c α q D
  have hH : Measurable H := hh.comp (measurable_fst.comp measurable_snd)
  have hP : Measurable P :=
    (stronglyMeasurable_condExp.measurable).mono hm le_rfl
  have hPi : Integrable P μ := integrable_condExp
  have hY : Measurable Y := sp_origin_measurable sys h hh c D
  have hG : Measurable G := (hH.sub hP).mul hY
  have hGi : Integrable G μ :=
    sp_mul_integrable (hi.sub hPi) hY (fun _ => sp_bitSign_bound _)
  change (∫ z, G z ∂μ) = ∫ z, (H z - P z) * (c * realTanh (H z)) ∂μ
  calc
    _ = ∫ z, G z ∂(μ.prod unitProb).map R := by rw [hR.map_eq]
    _ = ∫ p, G (R p) ∂μ.prod unitProb :=
      integral_map hR.measurable.aemeasurable hG.aestronglyMeasurable
    _ = ∫ z, ∫ t, G (R (z, t)) ∂unitProb ∂μ :=
      sp_integral_prod (hG.comp hR.measurable)
        (sp_integrable_comp_mp hR hGi)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with z
      have hz : actZ sys.S 0 z.2.1 = z.2.1 := by
        unfold actZ
        simp only [Pi.zero_apply, zpow_zero]
        generalize List.finRange k = L
        induction L with
        | nil => rfl
        | cons j L ih => exact ih
      have he : ∀ t : Set.Icc (0 : ℝ) 1,
          G (R (z, t)) = (H z - P z) *
            bitSign (if t.val ≤ (1 + c * realTanh (H z)) / 2 then 0 else 1) := by
        intro t
        have hp : P (sp_refresh z t) = P z :=
          sp_predictor_refresh sys h c α q D z t
        change (H (sp_refresh z t) - P (sp_refresh z t)) *
          Y (sp_refresh z t) = _
        rw [hp]
        simp [H, Y, sp_lift, sp_origin, sp_refresh, noisyBit, hz]
      simp_rw [he]
      rw [integral_const_mul, sp_unit_sign_mean hc₀ hc₁]

private lemma sp_residual_correlation {k : ℕ} (hk : 1 ≤ k)
    (sys : CommSystem k) (h : sys.X → ℝ) (hh : Measurable h)
    (hhL2 : Integrable (fun x => (h x) ^ 2) sys.μ)
    {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (α : Fin k → ℝ) (q : ℕ) (hq : 1 ≤ q)
    (D : ℕ → Finset (Lat k)) (hD : AdmissibleDigits k D) :
    let H := sp_lift sys D h
    let P := sp_predictor sys h c α q D
    Measurable P ∧
    Integrable (fun z =>
      (H z - P z) * (realTanh (H z) - realTanh (P z))) (sp_extended sys D) ∧
    (∫ z, h z.1 * sp_residual sys h c α q D z
      ∂sys.μ.prod (noiseMeasure k)) =
    ∫ z, c * ((H z - P z) * (realTanh (H z) - realTanh (P z)))
      ∂sp_extended sys D := by
  letI := sp_digit_probability hk hD
  letI := sp_noise_probability k
  let μ := sp_extended sys D
  letI : IsProbabilityMeasure μ := sp_extended_probability hk sys hD
  let H := sp_lift sys D h
  let P := sp_predictor sys h c α q D
  let Y := sp_origin sys h c D
  let Q := μ[Y | sp_past sys h c α q D]
  let C := fun z => sp_clip (Q z)
  have hm := sp_past_le sys h hh c α q D
  have hH : Measurable H := hh.comp (measurable_fst.comp measurable_snd)
  have hHi : Integrable H μ :=
    sp_lift_integrable hk sys h (sp_integrable_of_square hh hhL2) D hD
  have hP : Measurable P :=
    (stronglyMeasurable_condExp.measurable).mono hm le_rfl
  have hY : Measurable Y := sp_origin_measurable sys h hh c D
  have hYb : ∀ z, |Y z| ≤ 1 := fun _ => sp_bitSign_bound _
  have hQ : Measurable Q :=
    (stronglyMeasurable_condExp.measurable).mono hm le_rfl
  have hC : Measurable C := sp_clip_measurable.comp hQ
  have hF : Integrable (fun z => H z * (Y z - C z)) μ := by
    apply sp_mul_integrable hHi (hY.sub hC) (B := 2)
    intro z
    apply (abs_sub _ _).trans
    have hc : |C z| ≤ 1 := sp_clip_bound _
    linarith [hYb z]
  have he :
      (∫ z, h z.1 * sp_residual sys h c α q D z
        ∂sys.μ.prod (noiseMeasure k)) =
      ∫ z, H z * (Y z - C z) ∂μ := by
    have hf : Integrable (fun z => H z * (Y z - C z))
        ((sp_digit_measure D).prod (sys.μ.prod (noiseMeasure k))) := hF
    have hmeas : Measurable (fun z => H z * (Y z - C z)) :=
      hH.mul (hY.sub hC)
    have hi := sp_integral_prod_symm hmeas hf
    refine Eq.trans ?_ hi.symm
    apply integral_congr_ae
    filter_upwards with z
    change h z.1 * (∫ ω, Y (ω, z) - C (ω, z) ∂sp_digit_measure D) =
      ∫ ω, h z.1 * (Y (ω, z) - C (ω, z)) ∂sp_digit_measure D
    exact (integral_const_mul _ _).symm
  obtain ⟨hint, ht⟩ := sp_center_tanh (μ := μ) hm H hH hHi c
  refine ⟨hP, hint, ?_⟩
  calc
    _ = ∫ z, H z * (Y z - C z) ∂μ := he
    _ = ∫ z, (H z - P z) * Y z ∂μ :=
      sp_center_origin (μ := μ) hm H Y hHi hY hYb
    _ = ∫ z, (H z - P z) * (c * realTanh (H z)) ∂μ :=
      sp_origin_response hk sys h hh hc₀ hc₁ α q D hD hHi
    _ = _ := ht

private lemma sp_exact_prediction {k : ℕ} (hk : 1 ≤ k)
    (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (hfm : ∀ j, Measurable (f j))
    (hfbd : ∀ j x, |f j x| ≤ 1)
    (i : Fin k) (h : sys.X → ℝ) (hh : Measurable h)
    (hhL2 : Integrable (fun x => (h x) ^ 2) sys.μ)
    (hortho : OrthoToZeroAvg sys f i h)
    {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (α : Fin k → ℝ) (hα : ∀ j, 0 < α j)
    (hli : LinearIndependent ℚ α)
    (q : ℕ) (hq : 1 ≤ q) (D : ℕ → Finset (Lat k))
    (hD : AdmissibleDigits k D) :
    sp_lift sys D h =ᵐ[sp_extended sys D] sp_predictor sys h c α q D := by
  obtain ⟨hprob, R, hR, hcomm, hb, ht⟩ :=
    sp_residual_cancellation hk sys f hfm hfbd i h hh hc₀ hc₁ α hα hli q hq D hD
  have hz := hortho (NoiseSpace k) inferInstance (noiseMeasure k) hprob R
    hR hcomm (sp_residual sys h c α q D) hb ht
  obtain ⟨hP, hint, he⟩ :=
    sp_residual_correlation hk sys h hh hhL2 hc₀ hc₁ α q hq D hD
  have hH : Measurable (sp_lift sys D h) :=
    hh.comp (measurable_fst.comp measurable_snd)
  exact ae_eq_of_integral_tanh_mul_eq_zero hc₀ hH hP hint (he.symm.trans hz)

private def sp_conditional_cost {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (q : ℕ) (r : Lat k)
    (D : ℕ → Finset (Lat k)) (p : ℕ) : ℝ :=
  let B := floorDigitSet q r D p
  let a : sys.X → Bit := fun x => if 0 ≤ h x then 0 else 1
  condShannonEntropy (sys.μ.prod (noiseMeasure k))
    (joinObs sys.S B a ∘ Prod.fst)
    (fun z (g : B) => noisyBit sys.S c h g.1 z)

private def sp_error_law {X I J K : Type*} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) (A : X → J → Bit) (Y : X → K)
    (π : I → J) (G : I → K → Bit) (b : Bit) : ℝ :=
  ∑ i : I, (Fintype.card I : ℝ)⁻¹ *
    (μ ((fun x => A x (π i) + G i (Y x)) ⁻¹' {b})).toReal

private lemma sp_conditional_error_bound {X I J K : Type*}
    [MeasurableSpace X] [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] [Fintype K] [Nonempty K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (A : X → J → Bit) (Y : X → K)
    (hA : ∀ j, Measurable (fun x => A x j)) (hY : Measurable Y)
    (π : I → J) (hπ : Function.Surjective π) (G : I → K → Bit) :
    0 ≤ condShannonEntropy μ A Y ∧
    condShannonEntropy μ A Y / (Fintype.card I : ℝ) ≤
      weightEntropy (sp_error_law μ A Y π G) := by
  classical
  let E : I → X → Bit := fun i x => A x (π i) + G i (Y x)
  have hm : ∀ i, Measurable (E i) := by
    intro i
    exact (hA (π i)).add ((measurable_of_countable (G i)).comp hY)
  have hE : ∀ i b, MeasurableSet ((E i) ⁻¹' {b}) :=
    fun i b => hm i (measurableSet_singleton b)
  have hAf : ∀ a, MeasurableSet (A ⁻¹' {a}) :=
    sp_pi_fibers (fun j x => A x j)
      (fun j b => hA j (measurableSet_singleton b))
  have hYf : ∀ y, MeasurableSet (Y ⁻¹' {y}) :=
    fun y => hY (measurableSet_singleton y)
  let U : X → I → Bit := fun x i => E i x
  have hU : ∀ u, MeasurableSet (U ⁻¹' {u}) := sp_pi_fibers E hE
  have hdet : ∀ x y, (U x, Y x) = (U y, Y y) →
      (A x, Y x) = (A y, Y y) := by
    intro x y hxy
    have hu : U x = U y := congrArg Prod.fst hxy
    have hy : Y x = Y y := congrArg Prod.snd hxy
    apply Prod.ext
    · change A x = A y
      funext j
      obtain ⟨i, rfl⟩ := hπ j
      have hi := congrFun hu i
      change A x (π i) + G i (Y x) = A y (π i) + G i (Y y) at hi
      rw [hy] at hi
      exact add_right_cancel hi
    · exact hy
  have hle : condShannonEntropy μ A Y ≤
      ∑ i : I, shannonEntropy μ (E i) := by
    have h₁ := sp_entropy_factor μ (fun x => (U x, Y x))
      (fun x => (A x, Y x)) (sp_pair_fibers U Y hU hYf) hdet
    have h₂ := shannonEntropy_pair_le_add μ U Y hU hYf
    have h₃ : shannonEntropy μ U ≤ ∑ i : I, shannonEntropy μ (E i) :=
      sp_pi_entropy_le μ E (fun _ => 0) hE
    unfold condShannonEntropy
    linarith
  constructor
  · unfold condShannonEntropy
    apply sub_nonneg.mpr
    exact sp_entropy_factor μ (fun x => (A x, Y x)) Y
      (sp_pair_fibers A Y hAf hYf)
      (fun _ _ he => congrArg Prod.snd he)
  · let w : I → ℝ := fun _ => (Fintype.card I : ℝ)⁻¹
    let p : I → Bit → ℝ := fun i b => (μ ((E i) ⁻¹' {b})).toReal
    have hc : (Fintype.card I : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have hw₀ : ∀ i ∈ (Finset.univ : Finset I), 0 ≤ w i := by
      intro i _
      unfold w
      positivity
    have hw₁ : ∑ i : I, w i = 1 := by
      unfold w
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc]
    have hp : ∀ i ∈ (Finset.univ : Finset I), ∀ b, 0 ≤ p i b :=
      fun _ _ _ => ENNReal.toReal_nonneg
    calc
      condShannonEntropy μ A Y / (Fintype.card I : ℝ) ≤
          (∑ i : I, shannonEntropy μ (E i)) / (Fintype.card I : ℝ) :=
        div_le_div_of_nonneg_right hle (by positivity)
      _ = ∑ i : I, w i * weightEntropy (p i) := by
        rw [div_eq_inv_mul, Finset.mul_sum]
        rfl
      _ ≤ weightEntropy (sp_error_law μ A Y π G) :=
        weightEntropy_convex_comb_ge hw₀ hw₁ hp

private lemma sp_error_entropy_tendsto (P : ℕ → Bit → ℝ)
    (hP : ∀ b : Bit,
      Tendsto (fun n => P n b) atTop (𝓝 (if b = 0 then (1 : ℝ) else 0))) :
    Tendsto (fun n => weightEntropy (P n)) atTop (𝓝 0) := by
  have ht : ∀ b : Bit,
      Tendsto (fun n => Real.negMulLog (P n b)) atTop (𝓝 0) := by
    intro b
    have h := Real.continuous_negMulLog.continuousAt.tendsto.comp (hP b)
    by_cases hb : b = 0
    · simpa [Function.comp_def, hb] using h
    · simpa [Function.comp_def, hb] using h
  unfold weightEntropy
  simpa using tendsto_finsetSum Finset.univ (fun b _ => ht b)

private def sp_floor_site {k : ℕ} (q : ℕ) (r : Lat k)
    (D : ℕ → Finset (Lat k)) (p : ℕ) :
    digitSumSet D p → floorDigitSet q r D p :=
  fun s => ⟨fun j => (s.val j + r j) / (q : ℤ),
    Finset.mem_image.mpr ⟨s.val, s.property, rfl⟩⟩

private lemma sp_floor_site_surjective {k : ℕ} (q : ℕ) (r : Lat k)
    (D : ℕ → Finset (Lat k)) (p : ℕ) :
    Function.Surjective (sp_floor_site q r D p) := by
  rintro ⟨v, hv⟩
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
  exact ⟨⟨s, hs⟩, rfl⟩

private def sp_floor_sign_vector {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (B : Finset (Lat k)) :
    sys.X × NoiseSpace k → B → Bit :=
  joinObs sys.S B (fun x => if 0 ≤ h x then (0 : Bit) else 1) ∘ Prod.fst

private def sp_floor_noise_vector {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (B : Finset (Lat k)) :
    sys.X × NoiseSpace k → B → Bit :=
  fun z g => noisyBit sys.S c h g.val z

private lemma sp_prefix_unique {k : ℕ} {D : ℕ → Finset (Lat k)}
    (hD : AdmissibleDigits k D) (p : ℕ) (ω ω' : SPDigitSpace D)
    (he : sp_prefix ω p = sp_prefix ω' p) :
    ∀ j : ℕ, j < p → ω j = ω' j := by
  let u : Fin p → Lat k := fun j => (ω j.val).val
  let v : Fin p → Lat k := fun j => (ω' j.val).val
  have hu : u ∈ Fintype.piFinset (fun j : Fin p => D j.val) :=
    Fintype.mem_piFinset.mpr fun j => (ω j.val).property
  have hv : v ∈ Fintype.piFinset (fun j : Fin p => D j.val) :=
    Fintype.mem_piFinset.mpr fun j => (ω' j.val).property
  have huv : u = v := hD.2.2.1 p hu hv he
  intro j hj
  exact Subtype.ext (congrFun huv ⟨j, hj⟩)

private lemma sp_comap_of_fibers {X A B : Type*}
    (U : X → A) (V : X → B) (m : MeasurableSpace B)
    (h : ∀ x y, U x = U y → V x = V y) :
    MeasurableSpace.comap V m ≤ MeasurableSpace.comap U ⊤ := by
  rintro _ ⟨s, _, rfl⟩
  refine ⟨U '' (V ⁻¹' s), trivial, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    change V x ∈ s
    rw [← h y x he]
    exact hy
  · intro hx
    exact ⟨x, hx, rfl⟩

private def sp_stage {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ) (q : ℕ)
    (D : ℕ → Finset (Lat k)) (p : ℕ) :
    MeasurableSpace (SPDigitSpace D × (sys.X × NoiseSpace k)) :=
  ⨆ n : ℕ, ⨆ _ : n < p,
    MeasurableSpace.comap
      (fun z : SPDigitSpace D × (sys.X × NoiseSpace k) => z.1 n)
      (inferInstance : MeasurableSpace (D n)) ⊔
    ⨆ g : Lat k, MeasurableSpace.comap (sp_masked sys h c α q D n g) ⊤

private lemma sp_stage_mono {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ) (q : ℕ)
    (D : ℕ → Finset (Lat k)) :
    Monotone (sp_stage sys h c α q D) := by
  intro p p' hp
  unfold sp_stage
  exact iSup_le fun n => iSup_le fun hn =>
    le_iSup_of_le n (le_iSup_of_le (lt_of_lt_of_le hn hp) le_rfl)

private lemma sp_stage_le_past {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ) (q : ℕ)
    (D : ℕ → Finset (Lat k)) (p : ℕ) :
    sp_stage sys h c α q D p ≤ sp_past sys h c α q D := by
  classical
  unfold sp_stage sp_past
  refine iSup_le fun n => iSup_le fun _ => sup_le ?_ ?_
  · apply le_sup_of_le_left
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨(fun ω : SPDigitSpace D => ω n) ⁻¹' s,
      measurable_pi_apply n hs, rfl⟩
  · apply le_sup_of_le_right
    exact le_iSup_of_le n le_rfl

private lemma sp_past_le_stages {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ) (q : ℕ)
    (D : ℕ → Finset (Lat k)) :
    sp_past sys h c α q D ≤ ⨆ p, sp_stage sys h c α q D p := by
  classical
  let Z := SPDigitSpace D × (sys.X × NoiseSpace k)
  have hcoord : ∀ n : ℕ,
      MeasurableSpace.comap (fun z : Z => z.1 n)
        (inferInstance : MeasurableSpace (D n)) ≤
        ⨆ p, sp_stage sys h c α q D p := by
    intro n
    refine le_iSup_of_le (n + 1) ?_
    unfold sp_stage
    exact le_iSup_of_le n
      (le_iSup_of_le (Nat.lt_succ_self n) le_sup_left)
  have hfst : Measurable[⨆ p, sp_stage sys h c α q D p]
      (Prod.fst : Z → SPDigitSpace D) := by
    letI : MeasurableSpace Z := ⨆ p, sp_stage sys h c α q D p
    apply measurable_pi_lambda
    intro n s hs
    exact hcoord n _ ⟨s, hs, rfl⟩
  unfold sp_past
  refine sup_le hfst.comap_le (iSup_le fun n => ?_)
  refine le_iSup_of_le (n + 1) ?_
  unfold sp_stage
  exact le_iSup_of_le n
    (le_iSup_of_le (Nat.lt_succ_self n) le_sup_right)

private def sp_record {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (q : ℕ) (r : Lat k)
    (D : ℕ → Finset (Lat k)) (p : ℕ)
    (z : SPDigitSpace D × (sys.X × NoiseSpace k)) :
    digitSumSet D p × (floorDigitSet q r D p → Bit) :=
  let s : digitSumSet D p := ⟨sp_prefix z.1 p, sp_prefix_mem z.1 p⟩
  let v := (sp_floor_site q r D p s).val
  (s, fun j => noisyBit sys.S c h (j.val - v) z.2)

private lemma sp_stage_record {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (c : ℝ) (α : Fin k → ℝ)
    (q : ℕ) (hq : 1 ≤ q) (r : Lat k)
    (D : ℕ → Finset (Lat k)) (hD : AdmissibleDigits k D) (p : ℕ) :
    sp_stage sys h c α q D p ≤
      MeasurableSpace.comap (sp_record sys h c q r D p) ⊤ := by
  classical
  let Z := SPDigitSpace D × (sys.X × NoiseSpace k)
  let R := sp_record sys h c q r D p
  have hpref : ∀ z z' : Z, R z = R z' →
      sp_prefix z.1 p = sp_prefix z'.1 p := by
    intro z z' he
    exact congrArg (fun t : digitSumSet D p × (floorDigitSet q r D p → Bit) =>
      t.1.val) he
  have hdigit : ∀ z z' : Z, R z = R z' →
      ∀ n : ℕ, n < p → z.1 n = z'.1 n := by
    intro z z' he
    exact sp_prefix_unique hD p z.1 z'.1 (hpref z z' he)
  unfold sp_stage
  refine iSup_le fun n => iSup_le fun hn => sup_le ?_ (iSup_le fun g => ?_)
  · apply sp_comap_of_fibers
    intro z z' he
    exact hdigit z z' he n hn
  · apply sp_comap_of_fibers
    intro z z' he
    have hsmall : sp_prefix z.1 n = sp_prefix z'.1 n := by
      unfold sp_prefix
      apply Finset.sum_congr rfl
      intro j _
      rw [hdigit z z' he j.val (j.isLt.trans hn)]
    have hoff : sp_offset q z.1 n g ↔ sp_offset q z'.1 n g := by
      unfold sp_offset
      rw [hsmall]
    unfold sp_masked
    by_cases hg : sp_offset q z.1 n g ∧ sp_height α g < 0
    · have hg' : sp_offset q z'.1 n g ∧ sp_height α g < 0 :=
        ⟨hoff.mp hg.1, hg.2⟩
      rw [if_pos hg, if_pos hg']
      let v : Lat k := fun j => (sp_prefix z.1 p j + r j) / (q : ℤ)
      let v' : Lat k := fun j => (sp_prefix z'.1 p j + r j) / (q : ℤ)
      have hv : v = v' := by
        unfold v v'
        rw [hpref z z' he]
      have hsite : v + g ∈ floorDigitSet q r D p :=
        sp_offset_site hq r z.1 p g
          (sp_offset_mono q z.1 hn.le g hg.1)
      let j : floorDigitSet q r D p := ⟨v + g, hsite⟩
      have he' := congrFun (congrArg Prod.snd he) j
      change noisyBit sys.S c h (v + g - v) z.2 =
        noisyBit sys.S c h (v + g - v') z'.2 at he'
      rw [← hv, add_sub_cancel_left] at he'
      exact he'
    · have hg' : ¬ (sp_offset q z'.1 n g ∧ sp_height α g < 0) :=
        fun h' => hg ⟨hoff.mpr h'.1, h'.2⟩
      rw [if_neg hg, if_neg hg']

private lemma sp_levy_forecasts {X : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (F : ℕ → MeasurableSpace X) (hmono : Monotone F)
    (hle : ∀ n, F n ≤ m₀)
    (P : X → ℝ) (hP : Measurable[⨆ n, F n] P)
    (H : X → ℝ) (he : H =ᵐ[μ] P)
    (K : ℕ → Type*) (R : ∀ n, X → K n)
    (hR : ∀ n, F n ≤ MeasurableSpace.comap (R n) ⊤) :
    ∃ G : ∀ n, K n → Bit, ∀ᵐ x ∂μ,
      ∀ᶠ n in atTop,
        G n (R n x) = (if 0 ≤ H x then (0 : Bit) else 1) := by
  classical
  let ℱ : Filtration ℕ m₀ := ⟨F, hmono, hle⟩
  let U : X → ℝ := fun x => if 0 ≤ P x then 1 else -1
  have hU : Measurable[⨆ n, F n] U :=
    Measurable.ite (measurableSet_le measurable_const hP)
      measurable_const measurable_const
  have hUm : Measurable[m₀] U :=
    hU.mono (iSup_le hle) le_rfl
  have hUi : Integrable U μ := by
    apply sp_integrable_bound hUm (B := 1)
    intro x
    unfold U
    split <;> simp
  have hlim : ∀ᵐ x ∂μ,
      Tendsto (fun n => μ[U | F n] x) atTop (𝓝 (U x)) := by
    exact hUi.tendsto_ae_condExp (ℱ := ℱ) hU.stronglyMeasurable
  have hfac : ∀ n, ∃ G : K n → Bit, ∀ x,
      G (R n x) = (if 0 ≤ μ[U | F n] x then (0 : Bit) else 1) := by
    intro n
    have hm : Measurable[F n] (μ[U | F n]) :=
      stronglyMeasurable_condExp.measurable
    have hs : MeasurableSet[F n] {x | 0 ≤ μ[U | F n] x} :=
      measurableSet_le measurable_const hm
    obtain ⟨s, _, hs'⟩ := hR n _ hs
    refine ⟨fun y => if y ∈ s then 0 else 1, ?_⟩
    intro x
    have hx : R n x ∈ s ↔ 0 ≤ μ[U | F n] x := by
      change x ∈ R n ⁻¹' s ↔ _
      rw [hs']
      rfl
    simp only [hx]
  choose G hG using hfac
  refine ⟨G, ?_⟩
  filter_upwards [hlim, he] with x hx hex
  rw [hex]
  by_cases hp : 0 ≤ P x
  · have hux : U x = 1 := if_pos hp
    rw [hux] at hx
    filter_upwards [hx.eventually (lt_mem_nhds
      (zero_lt_one : (0 : ℝ) < 1))] with n hn
    rw [hG, if_pos (le_of_lt hn), if_pos hp]
  · have hux : U x = -1 := if_neg hp
    rw [hux] at hx
    filter_upwards [hx.eventually (gt_mem_nhds
      (by norm_num : (-1 : ℝ) < 0))] with n hn
    rw [hG, if_neg (not_le.mpr hn), if_neg hp]

private lemma sp_record_forecasts {k : ℕ} (hk : 1 ≤ k)
    (sys : CommSystem k) (h : sys.X → ℝ) (hh : Measurable h)
    (c : ℝ) (α : Fin k → ℝ) (q : ℕ) (hq : 1 ≤ q) (r : Lat k)
    (D : ℕ → Finset (Lat k)) (hD : AdmissibleDigits k D)
    (hpred : sp_lift sys D h =ᵐ[sp_extended sys D] sp_predictor sys h c α q D) :
    ∃ G : (p : ℕ) → digitSumSet D p → (floorDigitSet q r D p → Bit) → Bit,
      ∀ᵐ z ∂sp_extended sys D, ∀ᶠ p in atTop,
        G p (sp_record sys h c q r D p z).1
          (sp_record sys h c q r D p z).2 =
          (if 0 ≤ h z.2.1 then (0 : Bit) else 1) := by
  letI := sp_extended_probability hk sys hD
  let F := sp_stage sys h c α q D
  have hle : ∀ p, F p ≤ (inferInstance :
      MeasurableSpace (SPDigitSpace D × (sys.X × NoiseSpace k))) :=
    fun p => (sp_stage_le_past sys h c α q D p).trans
      (sp_past_le sys h hh c α q D)
  have hP : Measurable[sp_past sys h c α q D]
      (sp_predictor sys h c α q D) :=
    stronglyMeasurable_condExp.measurable
  have hP' : Measurable[⨆ p, F p] (sp_predictor sys h c α q D) :=
    hP.mono (sp_past_le_stages sys h c α q D) le_rfl
  obtain ⟨G, hG⟩ := sp_levy_forecasts (sp_extended sys D) F
    (sp_stage_mono sys h c α q D) hle
    (sp_predictor sys h c α q D) hP' (sp_lift sys D h) hpred
    (fun p => digitSumSet D p × (floorDigitSet q r D p → Bit))
    (sp_record sys h c q r D)
    (sp_stage_record sys h c α q hq r D hD)
  exact ⟨fun p s y => G p (s, y), hG⟩

private lemma sp_eventual_error_law {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (E : ℕ → X → Bit) (hE : ∀ n, Measurable (E n))
    (he : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, E n x = 0) (b : Bit) :
    Tendsto (fun n => (μ ((E n) ⁻¹' {b})).toReal)
      atTop (𝓝 (if b = 0 then (1 : ℝ) else 0)) := by
  let A : ℕ → Set X := fun n => (E n) ⁻¹' {b}
  let V : ℕ → X → ℝ := fun n => (A n).indicator (fun _ => 1)
  let c : ℝ := if b = 0 then 1 else 0
  have hA : ∀ n, MeasurableSet (A n) :=
    fun n => hE n (measurableSet_singleton b)
  have hV : ∀ n, Measurable (V n) :=
    fun n => measurable_const.indicator (hA n)
  have hb : ∀ n x, ‖V n x‖ ≤ 1 := by
    intro n x
    by_cases hx : x ∈ A n
    · simp [V, hx]
    · simp [V, hx]
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => V n x) atTop (𝓝 c) := by
    filter_upwards [he] with x hx
    apply (tendsto_const_nhds (x := c)).congr'
    filter_upwards [hx] with n hn
    by_cases h : b = 0
    · simp [c, V, A, Set.indicator, hn, h]
    · simp [c, V, A, Set.indicator, hn, h, Ne.symm h]
  have hi : Tendsto (fun n => ∫ x, V n x ∂μ)
      atTop (𝓝 (∫ _x, c ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · exact fun n => (hV n).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => Eventually.of_forall (hb n)
    · exact ht
  have hval : ∀ n, (∫ x, V n x ∂μ) = (μ (A n)).toReal := by
    intro n
    unfold V
    rw [integral_indicator (hA n), setIntegral_const]
    simp [Measure.real]
  simp_rw [hval] at hi
  simpa [A, c] using hi

private def sp_prefix_key {k : ℕ} (D : ℕ → Finset (Lat k)) (p : ℕ)
    (ω : SPDigitSpace D) : digitSumSet D p :=
  ⟨sp_prefix ω p, sp_prefix_mem ω p⟩

private lemma sp_prefix_key_measurable {k : ℕ}
    (D : ℕ → Finset (Lat k)) (p : ℕ) :
    Measurable (sp_prefix_key D p) := by
  rintro _ ⟨s, hs, rfl⟩
  exact sp_prefix_measurable D p hs

private lemma sp_prefix_uniform {k : ℕ} (hk : 1 ≤ k)
    {D : ℕ → Finset (Lat k)} (hD : AdmissibleDigits k D)
    (p : ℕ) (s : digitSumSet D p) :
    (sp_digit_measure D ((sp_prefix_key D p) ⁻¹' {s})).toReal =
      (Fintype.card (digitSumSet D p) : ℝ)⁻¹ := by
  classical
  let ρ : (j : ℕ) → Measure (D j) := fun j =>
    ((Fintype.card (D j) : ENNReal)⁻¹) • Measure.count
  have hρ : ∀ j, IsProbabilityMeasure (ρ j) := by
    intro j
    have hc : 0 < Fintype.card (D j) := by
      rw [Fintype.card_coe]
      exact lt_of_lt_of_le (by decide) (sp_digits_two hk hD j)
    have hc' : (Fintype.card (D j) : ENNReal) ≠ 0 := by
      exact_mod_cast hc.ne'
    constructor
    unfold ρ
    rw [Measure.smul_apply, smul_eq_mul]
    simpa using ENNReal.inv_mul_cancel hc' (ENNReal.natCast_ne_top _)
  letI : ∀ j, IsProbabilityMeasure (ρ j) := hρ
  obtain ⟨u, hu, he⟩ := Finset.mem_image.mp s.property
  have hum : ∀ j : Fin p, u j ∈ D j.val := Fintype.mem_piFinset.mp hu
  let t : (j : ℕ) → Set (D j) := fun j =>
    if hj : j < p then {⟨u ⟨j, hj⟩, hum ⟨j, hj⟩⟩} else Set.univ
  have ht : ∀ j, MeasurableSet (t j) :=
    fun j => (Set.to_countable (t j)).measurableSet
  have hbox : (sp_prefix_key D p) ⁻¹' {s} =
      (↑(Finset.range p) : Set ℕ).pi t := by
    ext ω
    change sp_prefix_key D p ω = s ↔ ∀ j ∈ Finset.range p, ω j ∈ t j
    constructor
    · intro hω j hj
      have hj' := Finset.mem_range.mp hj
      have hw : (fun i : Fin p => (ω i.val).val) ∈
          Fintype.piFinset (fun i : Fin p => D i.val) :=
        Fintype.mem_piFinset.mpr fun i => (ω i.val).property
      have hsum : sp_prefix ω p = s.val := congrArg Subtype.val hω
      have huniq : (fun i : Fin p => (ω i.val).val) = u :=
        hD.2.2.1 p hw hu (hsum.trans he.symm)
      simp only [t, dif_pos hj', Set.mem_singleton_iff]
      exact Subtype.ext (congrFun huniq ⟨j, hj'⟩)
    · intro hω
      apply Subtype.ext
      change sp_prefix ω p = s.val
      rw [← he]
      unfold sp_prefix
      apply Finset.sum_congr rfl
      intro i _
      have hi := hω i.val (Finset.mem_range.mpr i.isLt)
      simp only [t, dif_pos i.isLt, Set.mem_singleton_iff] at hi
      exact congrArg Subtype.val hi
  rw [hbox]
  change ((Measure.infinitePi ρ) ((↑(Finset.range p) : Set ℕ).pi t)).toReal = _
  rw [Measure.infinitePi_pi _ (fun j _ => ht j),
    ENNReal.toReal_prod, ← Fin.prod_univ_eq_prod_range]
  have hterm : ∀ i : Fin p, (ρ i.val (t i.val)).toReal =
      ((D i.val).card : ℝ)⁻¹ := by
    intro i
    simp [ρ, t, i.isLt, Measure.smul_apply, Fintype.card_coe]
  simp_rw [hterm]
  rw [Finset.prod_inv_distrib, Fintype.card_coe]
  unfold digitSumSet
  rw [Finset.card_image_of_injOn (hD.2.2.1 p), Fintype.card_piFinset,
    Nat.cast_prod]

private lemma sp_mixture_law {Ω X I : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Fintype I]
    (ρ : Measure Ω) (μ : Measure X)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (S : Ω → I) (hS : Measurable S)
    (hu : ∀ i, (ρ (S ⁻¹' {i})).toReal = (Fintype.card I : ℝ)⁻¹)
    (E : I → X → Bit) (hE : ∀ i, Measurable (E i)) (b : Bit) :
    ((ρ.prod μ) ((fun z : Ω × X => E (S z.1) z.2) ⁻¹' {b})).toReal =
      ∑ i : I, (Fintype.card I : ℝ)⁻¹ * (μ ((E i) ⁻¹' {b})).toReal := by
  classical
  let A : I → Set (Ω × X) := fun i => (S ⁻¹' {i}) ×ˢ ((E i) ⁻¹' {b})
  have hA : ∀ i, MeasurableSet (A i) := fun i =>
    (hS (measurableSet_singleton i)).prod (hE i (measurableSet_singleton b))
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    have hi' : S z.1 = i := hi.1
    have hj' : S z.1 = j := hj.1
    exact hij (hi'.symm.trans hj')
  have he : (fun z : Ω × X => E (S z.1) z.2) ⁻¹' {b} = ⋃ i, A i := by
    ext z
    simp [A]
  rw [he, measure_iUnion hd hA, tsum_fintype,
    ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
  apply Finset.sum_congr rfl
  intro i _
  unfold A
  rw [Measure.prod_prod, ENNReal.toReal_mul, hu]

private lemma sp_translated_observation_law {k : ℕ} (sys : CommSystem k)
    (h : sys.X → ℝ) (hh : Measurable h) (c : ℝ)
    (B : Finset (Lat k)) (v : B) (G : (B → Bit) → Bit) (b : Bit) :
    let μ := sys.μ.prod (noiseMeasure k)
    let A := sp_floor_sign_vector sys h B
    let Y := sp_floor_noise_vector sys h c B
    (μ ((fun z => A z v + G (Y z)) ⁻¹' {b})).toReal =
      (μ ((fun z : sys.X × NoiseSpace k =>
        (if 0 ≤ h z.1 then (0 : Bit) else 1) +
          G (fun j : B => noisyBit sys.S c h (j.val - v.val) z)) ⁻¹' {b})).toReal := by
  classical
  letI := sp_noise_probability k
  let μ := sys.μ.prod (noiseMeasure k)
  let T : sys.X × NoiseSpace k → sys.X × NoiseSpace k :=
    fun z => (actZ sys.S v.val z.1, sp_noise_equiv v.val z.2)
  have hT : MeasurePreserving T μ μ :=
    sp_prod_preserving (sp_act_preserving sys v.val)
      (sp_noise_shift_preserving v.val)
  let U : sys.X × NoiseSpace k → B → Bit :=
    fun z j => noisyBit sys.S c h (j.val - v.val) z
  let E : sys.X × NoiseSpace k → Bit := fun z =>
    (if 0 ≤ h z.1 then (0 : Bit) else 1) + G (U z)
  have hU : Measurable U := by
    apply measurable_pi_lambda
    intro j
    exact sp_noisy_measurable sys h hh c _
  have hE : Measurable E :=
    ((sp_sign_measurable hh).comp measurable_fst).add
      ((measurable_of_countable G).comp hU)
  have hshift : ∀ z, U (T z) = sp_floor_noise_vector sys h c B z := by
    intro z
    funext j
    change noisyBit sys.S c h (j.val - v.val)
        (actZ sys.S v.val z.1, sp_noise_equiv v.val z.2) =
      noisyBit sys.S c h j.val z
    rw [sp_noisy_translate, sub_add_cancel]
  have he :
      (fun z => sp_floor_sign_vector sys h B z v +
        G (sp_floor_noise_vector sys h c B z)) = E ∘ T := by
    funext z
    change sp_floor_sign_vector sys h B z v +
        G (sp_floor_noise_vector sys h c B z) =
      (if 0 ≤ h (actZ sys.S v.val z.1) then (0 : Bit) else 1) + G (U (T z))
    rw [hshift]
    rfl
  change (μ ((fun z => sp_floor_sign_vector sys h B z v +
      G (sp_floor_noise_vector sys h c B z)) ⁻¹' {b})).toReal =
    (μ (E ⁻¹' {b})).toReal
  rw [he, Set.preimage_comp]
  exact congrArg ENNReal.toReal
    (hT.measure_preimage (hE (measurableSet_singleton b)).nullMeasurableSet)

private lemma sp_record_law {k : ℕ} (hk : 1 ≤ k)
    (sys : CommSystem k) (h : sys.X → ℝ) (hh : Measurable h)
    (c : ℝ) (q : ℕ) (r : Lat k)
    (D : ℕ → Finset (Lat k)) (hD : AdmissibleDigits k D)
    (p : ℕ) (G : digitSumSet D p → (floorDigitSet q r D p → Bit) → Bit) :
    let R := sp_record sys h c q r D p
    let E := fun z : SPDigitSpace D × (sys.X × NoiseSpace k) =>
      (if 0 ≤ h z.2.1 then (0 : Bit) else 1) + G (R z).1 (R z).2
    Measurable E ∧
    ∀ b, (sp_extended sys D (E ⁻¹' {b})).toReal =
      sp_error_law (sys.μ.prod (noiseMeasure k))
        (sp_floor_sign_vector sys h (floorDigitSet q r D p))
        (sp_floor_noise_vector sys h c (floorDigitSet q r D p))
        (sp_floor_site q r D p) G b := by
  classical
  letI := sp_noise_probability k
  letI := sp_digit_probability hk hD
  let B := floorDigitSet q r D p
  let S := sp_prefix_key D p
  let π := sp_floor_site q r D p
  let U : digitSumSet D p → sys.X × NoiseSpace k → Bit := fun s z =>
    (if 0 ≤ h z.1 then (0 : Bit) else 1) +
      G s (fun j : B => noisyBit sys.S c h (j.val - (π s).val) z)
  have hU : ∀ s, Measurable (U s) := by
    intro s
    have hm : Measurable (fun z : sys.X × NoiseSpace k =>
        fun j : B => noisyBit sys.S c h (j.val - (π s).val) z) := by
      apply measurable_pi_lambda
      intro j
      exact sp_noisy_measurable sys h hh c _
    exact ((sp_sign_measurable hh).comp measurable_fst).add
      ((measurable_of_countable (G s)).comp hm)
  have hS : Measurable S := sp_prefix_key_measurable D p
  constructor
  · change Measurable (fun z : SPDigitSpace D × (sys.X × NoiseSpace k) =>
      U (S z.1) z.2)
    intro t ht
    have he :
        (fun z : SPDigitSpace D × (sys.X × NoiseSpace k) => U (S z.1) z.2) ⁻¹' t =
        ⋃ s : digitSumSet D p, (S ⁻¹' {s}) ×ˢ ((U s) ⁻¹' t) := by
      ext z
      simp
    rw [he]
    exact MeasurableSet.iUnion fun s =>
      (hS (measurableSet_singleton s)).prod (hU s ht)
  · intro b
    have hmix := sp_mixture_law (sp_digit_measure D)
      (sys.μ.prod (noiseMeasure k)) S hS (sp_prefix_uniform hk hD p)
      U hU b
    refine hmix.trans ?_
    unfold sp_error_law
    apply Finset.sum_congr rfl
    intro s _
    exact congrArg (fun y : ℝ => (Fintype.card (digitSumSet D p) : ℝ)⁻¹ * y)
      (sp_translated_observation_law sys h hh c B (π s) (G s) b).symm

private lemma sp_finite_forecast {k : ℕ} (hk : 1 ≤ k)
    (sys : CommSystem k) (h : sys.X → ℝ) (hh : Measurable h)
    {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (α : Fin k → ℝ) (q : ℕ) (hq : 1 ≤ q) (r : Lat k)
    (D : ℕ → Finset (Lat k)) (hD : AdmissibleDigits k D)
    (hpred : sp_lift sys D h =ᵐ[sp_extended sys D] sp_predictor sys h c α q D) :
    IsProbabilityMeasure (noiseMeasure k) ∧
    ∃ G : (p : ℕ) → digitSumSet D p → (floorDigitSet q r D p → Bit) → Bit,
      ∀ b : Bit, Tendsto (fun p =>
        sp_error_law (sys.μ.prod (noiseMeasure k))
          (sp_floor_sign_vector sys h (floorDigitSet q r D p))
          (sp_floor_noise_vector sys h c (floorDigitSet q r D p))
          (sp_floor_site q r D p) (G p) b)
        atTop (𝓝 (if b = 0 then (1 : ℝ) else 0)) := by
  classical
  letI := sp_extended_probability hk sys hD
  obtain ⟨G, hG⟩ := sp_record_forecasts hk sys h hh c α q hq r D hD hpred
  let R := sp_record sys h c q r D
  let E : ℕ → SPDigitSpace D × (sys.X × NoiseSpace k) → Bit :=
    fun p z => (if 0 ≤ h z.2.1 then (0 : Bit) else 1) +
      G p (R p z).1 (R p z).2
  have hE : ∀ p, Measurable (E p) :=
    fun p => (sp_record_law hk sys h hh c q r D hD p (G p)).1
  have he : ∀ᵐ z ∂sp_extended sys D, ∀ᶠ p in atTop, E p z = 0 := by
    filter_upwards [hG] with z hz
    filter_upwards [hz] with p hp
    change G p (R p z).1 (R p z).2 =
      (if 0 ≤ h z.2.1 then (0 : Bit) else 1) at hp
    unfold E
    rw [hp, Bit.add_self]
  refine ⟨sp_noise_probability k, G, ?_⟩
  intro b
  apply (sp_eventual_error_law (sp_extended sys D) E hE he b).congr'
  exact Eventually.of_forall fun p =>
    (sp_record_law hk sys h hh c q r D hD p (G p)).2 b

private lemma sp_conditional_cost_tendsto {k : ℕ} (hk : 1 ≤ k)
    (sys : CommSystem k) (h : sys.X → ℝ) (hh : Measurable h)
    {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (α : Fin k → ℝ) (q : ℕ) (hq : 1 ≤ q) (r : Lat k)
    (D : ℕ → Finset (Lat k)) (hD : AdmissibleDigits k D)
    (hpred : sp_lift sys D h =ᵐ[sp_extended sys D] sp_predictor sys h c α q D) :
    Tendsto (fun p =>
      sp_conditional_cost sys h c q r D p / ((digitSumSet D p).card : ℝ))
      atTop (𝓝 0) := by
  classical
  obtain ⟨hprob, G, hG⟩ :=
    sp_finite_forecast hk sys h hh hc₀ hc₁ α q hq r D hD hpred
  letI : IsProbabilityMeasure (noiseMeasure k) := hprob
  let μ := sys.μ.prod (noiseMeasure k)
  let B := fun p => floorDigitSet q r D p
  let A := fun p => sp_floor_sign_vector sys h (B p)
  let Y := fun p => sp_floor_noise_vector sys h c (B p)
  let P : ℕ → Bit → ℝ := fun p =>
    sp_error_law μ (A p) (Y p) (sp_floor_site q r D p) (G p)
  have ht : Tendsto (fun p => weightEntropy (P p)) atTop (𝓝 0) :=
    sp_error_entropy_tendsto P hG
  have hbound : ∀ p,
      0 ≤ sp_conditional_cost sys h c q r D p ∧
      sp_conditional_cost sys h c q r D p / ((digitSumSet D p).card : ℝ) ≤
        weightEntropy (P p) := by
    intro p
    have hcard : 0 < (digitSumSet D p).card :=
      lt_of_lt_of_le (by positivity) (sp_digits_card_lower hk hD p)
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hcard
    letI : Nonempty (digitSumSet D p) := ⟨⟨s, hs⟩⟩
    have hA : ∀ j : B p, Measurable (fun z => A p z j) := by
      intro j
      exact (sp_sign_measurable hh).comp
        ((sp_act_measurable sys j.val).comp measurable_fst)
    have hY : Measurable (Y p) := by
      apply measurable_pi_lambda
      intro j
      exact sp_noisy_measurable sys h hh c j.val
    have he := sp_conditional_error_bound μ (A p) (Y p) hA hY
      (sp_floor_site q r D p) (sp_floor_site_surjective q r D p) (G p)
    rw [Fintype.card_coe] at he
    exact he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := (0 : ℝ))) ht
  · intro p
    exact div_nonneg (hbound p).1 (by positivity)
  · intro p
    exact (hbound p).2

private lemma sp_entropy_ratio_bound' {H C b d t : ℝ}
    (hd : 0 < d) (hb : 0 ≤ b) (hbd : b ≤ d)
    (h : H - C ≤ b * t) :
    H / d ≤ C / d + |t| := by
  have hbt : b * t ≤ d * |t| :=
    (mul_le_mul_of_nonneg_left (le_abs_self t) hb).trans
      (mul_le_mul_of_nonneg_right hbd (abs_nonneg t))
  have h' : H ≤ C + |t| * d := by
    linarith [h.trans hbt, mul_comm d |t|]
  calc
    H / d ≤ (C + |t| * d) / d :=
      div_le_div_of_nonneg_right h' hd.le
    _ = C / d + |t| := by
      rw [add_div, mul_div_cancel_right₀ _ hd.ne']

private lemma sp_small_noise {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      |Real.log 2 - binEntropy ((1 + c) / 2)| < ε := by
  have ht := tendsto_log_two_sub_binEntropy.abs
  have ht' :
      Tendsto (fun c : ℝ => |Real.log 2 - binEntropy ((1 + c) / 2)|)
        (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hsmall := ht'.eventually (gt_mem_nhds hε)
  have hpos : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c :=
    self_mem_nhdsWithin
  have hlt : ∀ᶠ c : ℝ in 𝓝[>] 0, c < 1 :=
    (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨c, hc, hc', hs⟩ := (hpos.and (hlt.and hsmall)).exists
  exact ⟨c, hc, hc', hs⟩

/-- Core Section 4 sparse prediction theorem:
if `h ∈ L²(sys.μ)` satisfies `OrthoToZeroAvg sys f i h` (with `|f_j| ≤ 1`), then the
binary sign observation `a x := if 0 ≤ h x then 0 else 1` has `o(|F_p|)` Shannon entropy
on every floor set `B_p(r)` (for every `q ≥ 1`, `r ∈ ℤ^k`, and every admissible `D`). -/
theorem sparse_floor_zero_entropy_of_ortho {k : ℕ} (hk : 1 ≤ k) (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (hfm : ∀ j, Measurable (f j)) (hfbd : ∀ j x, |f j x| ≤ 1)
    (i : Fin k) (h : sys.X → ℝ) (hh : Measurable h) (hhL2 : Integrable (fun x => (h x) ^ 2) sys.μ)
    (hortho : OrthoToZeroAvg sys f i h)
    (q : ℕ) (hq : 1 ≤ q) (r : Lat k)
    (D : ℕ → Finset (Lat k)) (hD : AdmissibleDigits k D) :
    let a : sys.X → Bit := fun x => if 0 ≤ h x then 0 else 1
    Tendsto (fun p : ℕ =>
      shannonEntropy sys.μ (joinObs sys.S (floorDigitSet q r D p) a) /
        ((digitSumSet D p).card : ℝ))
      atTop (𝓝 0) := by
  let a : sys.X → Bit := fun x => if 0 ≤ h x then 0 else 1
  have ha : Measurable a := sp_sign_measurable hh
  have haf : ∀ b, MeasurableSet (a ⁻¹' {b}) :=
    fun b => ha (measurableSet_singleton b)
  obtain ⟨α, hα, hli⟩ := exists_pos_rat_linearIndependent k
  change Tendsto (fun p : ℕ =>
    shannonEntropy sys.μ (joinObs sys.S (floorDigitSet q r D p) a) /
      ((digitSumSet D p).card : ℝ)) atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨c, hc₀, hc₁, hsmall⟩ := sp_small_noise (half_pos hε)
  have hp := sp_exact_prediction hk sys f hfm hfbd i h hh hhL2 hortho
    hc₀ hc₁ α hα hli q hq D hD
  have ht := sp_conditional_cost_tendsto hk sys h hh hc₀ hc₁ α q hq r D hD hp
  have he := ht.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [he] with p hp'
  let B := floorDigitSet q r D p
  let A := joinObs sys.S B a
  have hi := noisyBit_mutual_info_bound sys hc₀ hc₁ h hh B A
    (sp_join_fibers sys a haf B)
  have hd : 0 < ((digitSumSet D p).card : ℝ) := by
    have hpos : 0 < (digitSumSet D p).card :=
      lt_of_lt_of_le (by positivity) (sp_digits_card_lower hk hD p)
    exact_mod_cast hpos
  have hbd : (B.card : ℝ) ≤ ((digitSumSet D p).card : ℝ) := by
    exact_mod_cast sp_floor_card_le q r D p
  have hbound :
      shannonEntropy sys.μ A / ((digitSumSet D p).card : ℝ) ≤
        sp_conditional_cost sys h c q r D p / ((digitSumSet D p).card : ℝ) +
          |Real.log 2 - binEntropy ((1 + c) / 2)| :=
    sp_entropy_ratio_bound' hd (by positivity) hbd hi
  have hnonneg : 0 ≤ shannonEntropy sys.μ A / ((digitSumSet D p).card : ℝ) :=
    div_nonneg (shannonEntropy_nonneg sys.μ A) hd.le
  change dist (shannonEntropy sys.μ A / ((digitSumSet D p).card : ℝ)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact lt_of_le_of_lt hbound (by linarith)

private def SPSystemErgodic {k : ℕ} (sys : CommSystem k) : Prop :=
  ∀ E : Set sys.X, MeasurableSet E →
    (∀ g : Lat k, actZ sys.S g ⁻¹' E = E) → sys.μ E = 0 ∨ sys.μ E = 1

private def SPFloorZero {k : ℕ} (sys : CommSystem k)
    {A : Type*} [Fintype A] (a : sys.X → A) : Prop :=
  ∀ (q : ℕ), 1 ≤ q → ∀ (r : Lat k) (D : ℕ → Finset (Lat k)),
    AdmissibleDigits k D →
    Tendsto (fun p : ℕ =>
      shannonEntropy sys.μ (joinObs sys.S (floorDigitSet q r D p) a) /
        ((digitSumSet D p).card : ℝ)) atTop (𝓝 0)

private lemma sp_multiAvg_measurable {k : ℕ} (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (hfm : ∀ j, Measurable (f j)) (N : ℕ) :
    Measurable (multiAvg sys.S f N) := by
  have hm : ∀ n j, Measurable (fun x => f j ((sys.S j)^[n] x)) :=
    fun n j => (hfm j).comp ((sys.S j).measurable.iterate n)
  unfold multiAvg
  apply measurable_const.mul
  apply Finset.measurable_fun_sum
  intro n _
  apply Finset.measurable_fun_prod
  exact fun j _ => hm n j

private lemma sp_multiAvg_bound {k : ℕ} (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (hfbd : ∀ j x, |f j x| ≤ 1)
    (N : ℕ) (x : sys.X) :
    |multiAvg sys.S f N x| ≤ 1 := by
  have hprod : ∀ n : ℕ,
      |∏ j : Fin k, f j ((sys.S j)^[n] x)| ≤ 1 := by
    intro n
    have aux : ∀ s : Finset (Fin k),
        |∏ j ∈ s, f j ((sys.S j)^[n] x)| ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.prod_insert hj, abs_mul]
        exact (mul_le_mul (hfbd j _) ih (abs_nonneg _) zero_le_one).trans
          (by simp)
    exact aux Finset.univ
  unfold multiAvg
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ))]
  calc
    _ ≤ 1 / (N : ℝ) * (∑ n ∈ Finset.Icc 1 N,
          |∏ j : Fin k, f j ((sys.S j)^[n] x)|) :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ 1 / (N : ℝ) * (∑ _n ∈ Finset.Icc 1 N, (1 : ℝ)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hprod n) (by positivity)
    _ = 1 / (N : ℝ) * N := by simp
    _ ≤ 1 := by
      by_cases hN : N = 0
      · simp [hN]
      · have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN
        rw [one_div, inv_mul_cancel₀ hn]

private lemma sp_stopped_measurable {X : Type*} [MeasurableSpace X]
    (F : ℕ → X → ℝ) (hF : ∀ n, Measurable (F n))
    (a : X → ℕ) (ha : Measurable a) :
    Measurable (fun x => F (a x) x) := by
  intro s hs
  have he :
      (fun x => F (a x) x) ⁻¹' s =
        ⋃ n : ℕ, a ⁻¹' {n} ∩ (F n) ⁻¹' s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨a x, rfl, hx⟩
    · rintro ⟨n, hn, hx⟩
      rw [hn]
      exact hx
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    (ha (measurableSet_singleton n)).inter (hF n hs)

private lemma sp_failure_of_witness {k : ℕ} (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (hfm : ∀ j, Measurable (f j))
    (hfbd : ∀ j x, |f j x| ≤ 1)
    (η : ℝ) (hη : 0 < η)
    (a b : ℕ → sys.X → ℕ) (σ : ℕ → sys.X → ℝ)
    (ha : ∀ l, Measurable (a l)) (hb : ∀ l, Measurable (b l))
    (hσ : ∀ l, Measurable (σ l))
    (hage : ∀ l x, l ≤ a l x) (hbge : ∀ l x, l ≤ b l x)
    (hσbd : ∀ l x, |σ l x| ≤ 1)
    (hlow : ∀ l, η ≤ ∫ x, σ l x *
      (multiAvg sys.S f (b l x) x - multiAvg sys.S f (a l x) x) ∂sys.μ) :
    ¬ ConvergesAE sys.μ (multiAvg sys.S f) := by
  intro hconv
  let F := multiAvg sys.S f
  let G : ℕ → sys.X → ℝ := fun l x =>
    σ l x * (F (b l x) x - F (a l x) x)
  have hF : ∀ n, Measurable (F n) := sp_multiAvg_measurable sys f hfm
  have hG : ∀ l, Measurable (G l) := by
    intro l
    exact (hσ l).mul
      ((sp_stopped_measurable F hF (b l) (hb l)).sub
        (sp_stopped_measurable F hF (a l) (ha l)))
  have hGb : ∀ l x, ‖G l x‖ ≤ 2 := by
    intro l x
    rw [Real.norm_eq_abs]
    unfold G
    rw [abs_mul]
    calc
      _ ≤ 1 * |F (b l x) x - F (a l x) x| :=
        mul_le_mul_of_nonneg_right (hσbd l x) (abs_nonneg _)
      _ ≤ 1 * (|F (b l x) x| + |F (a l x) x|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) zero_le_one
      _ ≤ 2 := by
        have hb' : |F (b l x) x| ≤ 1 := sp_multiAvg_bound sys f hfbd _ _
        have ha' : |F (a l x) x| ≤ 1 := sp_multiAvg_bound sys f hfbd _ _
        linarith
  have hGt : ∀ᵐ x ∂sys.μ, Tendsto (fun l => G l x) atTop (𝓝 0) := by
    filter_upwards [hconv] with x hx
    obtain ⟨L, hL⟩ := hx
    have hat : Tendsto (fun l => a l x) atTop atTop :=
      tendsto_atTop_mono (fun l => hage l x) tendsto_id
    have hbt : Tendsto (fun l => b l x) atTop atTop :=
      tendsto_atTop_mono (fun l => hbge l x) tendsto_id
    have hd : Tendsto (fun l => F (b l x) x - F (a l x) x)
        atTop (𝓝 0) := by
      simpa [F, Function.comp_def] using
        (hL.comp hbt).sub (hL.comp hat)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hd ε hε] with l hl
    rw [Real.dist_eq, sub_zero] at hl ⊢
    unfold G
    rw [abs_mul]
    exact lt_of_le_of_lt
      ((mul_le_mul_of_nonneg_right (hσbd l x) (abs_nonneg _)).trans
        (le_of_eq (one_mul _))) hl
  have hi : Tendsto (fun l => ∫ x, G l x ∂sys.μ) atTop
      (𝓝 (∫ _x, (0 : ℝ) ∂sys.μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
    · exact fun l => (hG l).aestronglyMeasurable
    · exact integrable_const _
    · exact fun l => Eventually.of_forall (hGb l)
    · exact hGt
  have hi' : Tendsto (fun l => ∫ x, G l x ∂sys.μ) atTop (𝓝 0) := by
    simpa using hi
  obtain ⟨l, hl⟩ := (hi'.eventually (gt_mem_nhds hη)).exists
  exact (not_lt_of_ge (hlow l)) hl

private lemma sp_replace_one {k : ℕ} (hk : 1 ≤ k)
    (hmax : MaximalInequalityL2) (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (hfm : ∀ j, Measurable (f j))
    (hfbd : ∀ j x, |f j x| ≤ 1)
    (hfail : ¬ ConvergesAE sys.μ (multiAvg sys.S f)) (i : Fin k) :
    ∃ a : sys.X → Bit, Measurable a ∧ SPFloorZero sys a ∧
      ¬ ConvergesAE sys.μ
        (multiAvg sys.S (Function.update f i (fun x => bitSign (a x)))) := by
  obtain ⟨η, u, v, σ, hη, hu, hv, hσ, huge, hvge, hσbd, hlow⟩ :=
    exists_witness_lengths_signs sys f hfm hfbd hfail
  obtain ⟨φ, h, η', hφ, hh, hhL2, hη', hr⟩ :=
    exists_weak_limit_sign_replacement hmax sys f hfm hfbd i η hη
      u v σ hu hv hσ huge hvge hσbd hlow
  let a : sys.X → Bit := fun x => if 0 ≤ h x then 0 else 1
  let g := Function.update f i (fun x => bitSign (a x))
  have ha : Measurable a := sp_sign_measurable hh
  have hgm : ∀ j, Measurable (g j) := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa [g, Function.comp_def] using sp_bitSign_measurable.comp ha
    · simpa [g, Function.update_of_ne hj] using hfm j
  have hgb : ∀ j x, |g j x| ≤ 1 := by
    intro j x
    by_cases hj : j = i
    · subst j
      simpa [g] using sp_bitSign_bound (a x)
    · simpa [g, Function.update_of_ne hj] using hfbd j x
  have hr' :
      (∀ l, η' ≤ ∫ x, σ (φ l) x *
        (multiAvg sys.S g (v (φ l) x) x -
         multiAvg sys.S g (u (φ l) x) x) ∂sys.μ) ∧
      OrthoToZeroAvg sys f i h := hr
  refine ⟨a, ha, ?_, ?_⟩
  · intro q hq r D hD
    exact sparse_floor_zero_entropy_of_ortho hk sys f hfm hfbd i h hh hhL2
      hr'.2 q hq r D hD
  · exact sp_failure_of_witness sys g hgm hgb η' hη'
      (fun l => u (φ l)) (fun l => v (φ l)) (fun l => σ (φ l))
      (fun l => hu (φ l)) (fun l => hv (φ l)) (fun l => hσ (φ l))
      (fun l x => (hφ.id_le l).trans (huge (φ l) x).2)
      (fun l x => (hφ.id_le l).trans (hvge (φ l) x).2)
      (fun l => hσbd (φ l)) hr'.1

private lemma sp_replace_many {k : ℕ} (hk : 1 ≤ k)
    (hmax : MaximalInequalityL2) (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (hfm : ∀ j, Measurable (f j))
    (hfbd : ∀ j x, |f j x| ≤ 1)
    (hfail : ¬ ConvergesAE sys.μ (multiAvg sys.S f))
    (s : Finset (Fin k)) :
    ∃ g : Fin k → sys.X → ℝ,
      (∀ j, Measurable (g j)) ∧ (∀ j x, |g j x| ≤ 1) ∧
      ¬ ConvergesAE sys.μ (multiAvg sys.S g) ∧
      ∀ j ∈ s, ∃ a : sys.X → Bit,
        Measurable a ∧ SPFloorZero sys a ∧ g j = fun x => bitSign (a x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨f, hfm, hfbd, hfail, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g, hgm, hgb, hgf, hgs⟩ := ih
    obtain ⟨a, ha, hzero, hnew⟩ := sp_replace_one hk hmax sys g hgm hgb hgf i
    refine ⟨Function.update g i (fun x => bitSign (a x)), ?_, ?_, hnew, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        simpa [Function.comp_def] using sp_bitSign_measurable.comp ha
      · simpa [Function.update_of_ne hj] using hgm j
    · intro j x
      by_cases hj : j = i
      · subst j
        simpa using sp_bitSign_bound (a x)
      · simpa [Function.update_of_ne hj] using hgb j x
    · intro j hj
      rcases Finset.mem_insert.mp hj with hji | hjs
      · subst j
        exact ⟨a, ha, hzero, by simp⟩
      · have hji : j ≠ i := by
          intro he
          subst j
          exact hi hjs
        obtain ⟨b, hb, hbzero, he⟩ := hgs j hjs
        exact ⟨b, hb, hbzero, by rw [Function.update_of_ne hji, he]⟩

private lemma sp_all_signs {k : ℕ} (hk : 1 ≤ k)
    (hmax : MaximalInequalityL2) (sys : CommSystem k)
    (f : Fin k → sys.X → ℝ) (hfm : ∀ j, Measurable (f j))
    (hfbd : ∀ j x, |f j x| ≤ 1)
    (hfail : ¬ ConvergesAE sys.μ (multiAvg sys.S f)) :
    ∃ a : Fin k → sys.X → Bit,
      (∀ j, Measurable (a j)) ∧ (∀ j, SPFloorZero sys (a j)) ∧
      ¬ ConvergesAE sys.μ (multiAvg sys.S (fun j x => bitSign (a j x))) := by
  obtain ⟨g, _, _, hgf, hgs⟩ :=
    sp_replace_many hk hmax sys f hfm hfbd hfail Finset.univ
  have h : ∀ j, ∃ a : sys.X → Bit,
      Measurable a ∧ SPFloorZero sys a ∧ g j = fun x => bitSign (a x) :=
    fun j => hgs j (Finset.mem_univ j)
  choose a ha hzero he using h
  have hg : g = fun j x => bitSign (a j x) := funext he
  rw [hg] at hgf
  exact ⟨a, ha, hzero, hgf⟩

private lemma sp_joint_entropy_le {k : ℕ} (sys : CommSystem k)
    (a : Fin k → sys.X → Bit) (ha : ∀ j, Measurable (a j))
    (B : Finset (Lat k)) :
    shannonEntropy sys.μ (joinObs sys.S B (fun x j => a j x)) ≤
      ∑ j, shannonEntropy sys.μ (joinObs sys.S B (a j)) := by
  let Y : Fin k → sys.X → B → Bit := fun j => joinObs sys.S B (a j)
  have hY : ∀ j b, MeasurableSet ((Y j) ⁻¹' {b}) :=
    fun j => sp_join_fibers sys (a j)
      (fun b => ha j (measurableSet_singleton b)) B
  let U : sys.X → Fin k → B → Bit := fun x j => Y j x
  have hU : ∀ u, MeasurableSet (U ⁻¹' {u}) := sp_pi_fibers Y hY
  have hf : ∀ x y, U x = U y →
      joinObs sys.S B (fun x j => a j x) x =
        joinObs sys.S B (fun x j => a j x) y := by
    intro x y hxy
    funext v j
    exact congrFun (congrFun hxy j) v
  exact (sp_entropy_factor sys.μ U _ hU hf).trans
    (sp_pi_entropy_le sys.μ Y (fun _ _ => 0) hY)

private lemma sp_joint_floor_zero {k : ℕ} (sys : CommSystem k)
    (a : Fin k → sys.X → Bit) (ha : ∀ j, Measurable (a j))
    (hz : ∀ j, SPFloorZero sys (a j)) :
    SPFloorZero sys (fun x j => a j x) := by
  intro q hq r D hD
  have hs : Tendsto (fun p : ℕ =>
      ∑ j : Fin k, shannonEntropy sys.μ (joinObs sys.S (floorDigitSet q r D p) (a j)) /
        ((digitSumSet D p).card : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ
      (fun j _ => hz j q hq r D hD)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := (0 : ℝ))) hs
  · intro p
    exact div_nonneg (shannonEntropy_nonneg _ _) (by positivity)
  · intro p
    dsimp only
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right
      (sp_joint_entropy_le sys a ha (floorDigitSet q r D p)) (by positivity)

private lemma sp_normalized_failure {k : ℕ} (hfail : ¬ Pk k) :
    ∃ (sys : CommSystem k) (f : Fin k → sys.X → ℝ),
      (∀ j, Measurable (f j)) ∧ (∀ j x, |f j x| ≤ 1) ∧
      ¬ ConvergesAE sys.μ (multiAvg sys.S f) := by
  classical
  unfold Pk at hfail
  push_neg at hfail
  obtain ⟨sys, f, hf, hfail⟩ := hfail
  have hm : ∀ j, Measurable (f j) := fun j => (hf j).1
  choose M hM using fun j => (hf j).2
  let C : Fin k → ℝ := fun j => max 1 (M j)
  have hC : ∀ j, 0 < C j :=
    fun j => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let g : Fin k → sys.X → ℝ := fun j x => f j x / C j
  have hgm : ∀ j, Measurable (g j) :=
    fun j => (hm j).div_const _
  have hgb : ∀ j x, |g j x| ≤ 1 := by
    intro j x
    unfold g
    rw [abs_div, abs_of_pos (hC j)]
    exact (div_le_one (hC j)).mpr ((hM j x).trans (le_max_right _ _))
  have he : ∀ N x,
      multiAvg sys.S f N x = (∏ j, C j) * multiAvg sys.S g N x := by
    intro N x
    have hf' : ∀ j y, f j y = C j * g j y := by
      intro j y
      exact (mul_div_cancel₀ (f j y) (hC j).ne').symm
    unfold multiAvg
    have hp : ∀ n : ℕ,
        (∏ j, f j ((sys.S j)^[n] x)) =
        (∏ j, C j) * ∏ j, g j ((sys.S j)^[n] x) := by
      intro n
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => hf' j _
    simp_rw [hp]
    rw [← Finset.mul_sum]
    ring
  refine ⟨sys, g, hgm, hgb, ?_⟩
  intro hconv
  apply hfail
  filter_upwards [hconv] with x hx
  obtain ⟨L, hL⟩ := hx
  refine ⟨(∏ j, C j) * L, ?_⟩
  simp_rw [he]
  exact tendsto_const_nhds.mul hL

private lemma sp_act_zero {k : ℕ} (sys : CommSystem k) (x : sys.X) :
    actZ sys.S 0 x = x := by
  have aux : ∀ (L : List (Fin k)) (y : sys.X),
      sp_walk sys 0 L y = y := by
    intro L
    induction L with
    | nil => intro y; rfl
    | cons j L ih =>
      intro y
      change sp_walk sys 0 L
        (((sys.S j : Equiv.Perm sys.X) ^ (0 : ℤ)) y) = y
      rw [ih, zpow_zero]
      rfl
  exact aux (List.finRange k) x

private lemma sp_perm_nat_apply {X : Type*} (e : Equiv.Perm X)
    (n : ℕ) (x : X) :
    (e ^ n) x = e^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    exact ih (e x)

private lemma sp_finRange_nodup (k : ℕ) : (List.finRange k).Nodup := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.finRange_succ, List.nodup_cons]
    constructor
    · simp
    · exact ih.map (by
        intro i j hij
        simpa using hij)

private lemma sp_act_axis {k : ℕ} (sys : CommSystem k) (j : Fin k)
    (n : ℤ) (x : sys.X) :
    actZ sys.S (n • basisVec j) x =
      ((sys.S j : Equiv.Perm sys.X) ^ n) x := by
  have aux : ∀ (L : List (Fin k)), L.Nodup → ∀ y : sys.X,
      sp_walk sys (n • basisVec j) L y =
        if j ∈ L then ((sys.S j : Equiv.Perm sys.X) ^ n) y else y := by
    intro L
    induction L with
    | nil =>
      intro _ y
      simp [sp_walk]
    | cons i L ih =>
      intro hL y
      obtain ⟨hi, hL'⟩ := List.nodup_cons.mp hL
      change sp_walk sys (n • basisVec j) L
        (((sys.S i : Equiv.Perm sys.X) ^ ((n • basisVec j) i)) y) = _
      rw [ih hL']
      by_cases hij : i = j
      · subst i
        simp [basisVec, hi]
      · simp [basisVec, hij, Ne.symm hij]
  simpa [sp_walk, actZ] using aux (List.finRange k) (sp_finRange_nodup k) x

private lemma sp_act_axis_nat {k : ℕ} (sys : CommSystem k) (j : Fin k)
    (n : ℕ) (x : sys.X) :
    actZ sys.S ((n : ℤ) • basisVec j) x = (sys.S j)^[n] x := by
  rw [sp_act_axis, zpow_natCast]
  exact sp_perm_nat_apply (sys.S j : Equiv.Perm sys.X) n x

private lemma sp_zpow_intertwine {X Y : Type*}
    (e : Equiv.Perm X) (u : Equiv.Perm Y) (F : X → Y)
    (h : ∀ x, F (e x) = u (F x)) (n : ℤ) (x : X) :
    F ((e ^ n) x) = (u ^ n) (F x) := by
  have aux : ∀ (a : Equiv.Perm X) (b : Equiv.Perm Y),
      (∀ y, F (a y) = b (F y)) →
      ∀ (m : ℕ) (y : X), F ((a ^ m) y) = (b ^ m) (F y) := by
    intro a b hab m
    induction m with
    | zero =>
      intro y
      simp
    | succ m ih =>
      intro y
      rw [pow_succ, pow_succ]
      change F ((a ^ m) (a y)) = (b ^ m) (b (F y))
      rw [ih, hab]
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_coe, zpow_natCast, zpow_natCast]
    exact aux e u h m x
  | negSucc m =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
    apply aux e⁻¹ u⁻¹ _ (m + 1) x
    intro y
    have he := h (e.symm y)
    rw [e.apply_symm_apply] at he
    change F (e.symm y) = u.symm (F y)
    rw [he, u.symm_apply_apply]

private lemma sp_mod_cancel {d : ℕ} (hd : 1 ≤ d)
    (a b : Fin d) (t : ℤ)
    (h : ((a.val : ℤ) + t) % (d : ℤ) =
      ((b.val : ℤ) + t) % (d : ℤ)) : a = b := by
  have ha : (a.val : ℤ) % (d : ℤ) = a.val :=
    Int.emod_eq_of_lt (by omega) (by omega)
  have hb : (b.val : ℤ) % (d : ℤ) = b.val :=
    Int.emod_eq_of_lt (by omega) (by omega)
  have he : (a.val : ℤ) % (d : ℤ) = (b.val : ℤ) % (d : ℤ) := by
    calc
      (a.val : ℤ) % (d : ℤ) =
          ((a.val : ℤ) + t + -t) % (d : ℤ) := by
            rw [add_neg_cancel_right]
      _ = (((a.val : ℤ) + t) % (d : ℤ) +
          (-t) % (d : ℤ)) % (d : ℤ) := by rw [← Int.add_emod]
      _ = (((b.val : ℤ) + t) % (d : ℤ) +
          (-t) % (d : ℤ)) % (d : ℤ) := by rw [h]
      _ = (b.val : ℤ) % (d : ℤ) := by
        rw [← Int.add_emod, add_neg_cancel_right]
  rw [ha, hb] at he
  exact Fin.ext (by exact_mod_cast he)

private lemma sp_phase_measure {k d : ℕ} (hd : 1 ≤ d)
    (sys : CommSystem k) (W : sys.X → BinField k)
    (hW : Measurable W)
    (heq : ∀ g x, W (actZ sys.S g x) = shift ((d : ℤ) • g) (W x))
    (V : (Fin k → Fin d) × sys.X → BinField k)
    (hV : Measurable V)
    (hval : ∀ r x, V (r, x) = shift (fun j => ((r j).val : ℤ)) (W x)) :
    ∃ μ : Measure ((Fin k → Fin d) × sys.X),
      IsProbabilityMeasure μ ∧
      MeasurePreserving Prod.snd μ sys.μ ∧
      (∀ P : (Fin k → Fin d) × sys.X → Prop,
        (∀ᵐ z ∂μ, P z) → ∀ᵐ x ∂sys.μ, P (fun _ => ⟨0, hd⟩, x)) ∧
      IsStationary k (μ.map V) := by
  classical
  let I := Fin k → Fin d
  let r₀ : I := fun _ => ⟨0, hd⟩
  letI : Nonempty I := ⟨r₀⟩
  let a : ENNReal := (Fintype.card I : ENNReal)⁻¹
  let ρ : Measure I := a • Measure.count
  have hc : (Fintype.card I : ENNReal) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have ha : a * (Fintype.card I : ENNReal) = 1 :=
    ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _)
  have hρ : IsProbabilityMeasure ρ := by
    constructor
    change (a • (Measure.count : Measure I)) Set.univ = 1
    rw [Measure.smul_apply, smul_eq_mul]
    simpa using ha
  letI : IsProbabilityMeasure ρ := hρ
  let μ := ρ.prod sys.μ
  have hm : ∀ E : Set (I × sys.X), MeasurableSet E →
      μ E = a * ∑ r : I, sys.μ ((fun x => (r, x)) ⁻¹' E) := by
    intro E hE
    unfold μ
    rw [Measure.prod_apply hE]
    unfold ρ
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_count, tsum_fintype]
  have hμ : MeasurePreserving Prod.snd μ sys.μ := by
    refine ⟨measurable_snd, ?_⟩
    ext E hE
    rw [Measure.map_apply measurable_snd hE, hm _ (measurable_snd hE)]
    change a * (∑ _r : I, sys.μ E) = sys.μ E
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ha, one_mul]
  have hzero : ∀ P : I × sys.X → Prop,
      (∀ᵐ z ∂μ, P z) → ∀ᵐ x ∂sys.μ, P (r₀, x) := by
    intro P hp
    have hsec : ∀ᵐ r ∂ρ, ∀ᵐ x ∂sys.μ, P (r, x) :=
      Measure.ae_ae_of_ae_prod hp
    by_contra hno
    have hnull : ρ {r₀} = 0 := by
      apply measure_mono_null _ (ae_iff.mp hsec)
      intro r hr
      have hr' : r = r₀ := hr
      subst r
      exact hno
    have ha' : a ≠ 0 := by
      intro haz
      rw [haz, zero_mul] at ha
      exact zero_ne_one ha
    apply ha'
    simpa [ρ, Measure.smul_apply] using hnull
  refine ⟨μ, inferInstance, hμ, hzero, ?_, ?_⟩
  · constructor
    rw [Measure.map_apply hV MeasurableSet.univ, Set.preimage_univ]
    exact measure_univ
  · intro g
    have hshift : Measurable (shift g) := by
      apply measurable_pi_lambda
      intro i
      exact measurable_pi_apply (i + g)
    refine ⟨hshift, ?_⟩
    ext E hE
    rw [Measure.map_apply hshift hE, Measure.map_apply hV (hshift hE),
      Measure.map_apply hV hE, hm _ (hV (hshift hE)), hm _ (hV hE)]
    let R : I → I := fun r j =>
      ⟨(((r j).val : ℤ) + g j) % (d : ℤ) |>.toNat, by
        have h₁ := Int.emod_nonneg (((r j).val : ℤ) + g j)
          (by omega : (d : ℤ) ≠ 0)
        have h₂ := Int.emod_lt_of_pos (((r j).val : ℤ) + g j)
          (by omega : 0 < (d : ℤ))
        omega⟩
    have hR : ∀ (r : I) (j : Fin k),
        ((R r j).val : ℤ) = (((r j).val : ℤ) + g j) % (d : ℤ) := by
      intro r j
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hinj : Function.Injective R := by
      intro r s hrs
      funext j
      apply sp_mod_cancel hd (r j) (s j) (g j)
      rw [← hR, ← hR, hrs]
    let e := Equiv.ofBijective R (Finite.injective_iff_bijective.mp hinj)
    let Q : I → Lat k := fun r j =>
      (((r j).val : ℤ) + g j) / (d : ℤ)
    have hv : ∀ (r : I) (x : sys.X),
        shift g (V (r, x)) = V (R r, actZ sys.S (Q r) x) := by
      intro r x
      rw [hval, hval, heq]
      funext i
      unfold shift
      apply congrArg (W x)
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hR, Q]
      have h := Int.emod_add_mul_ediv (((r j).val : ℤ) + g j) (d : ℤ)
      linarith
    congr 1
    have hsum : ∀ r : I,
        sys.μ ((fun x => (r, x)) ⁻¹' (V ⁻¹' (shift g ⁻¹' E))) =
        sys.μ ((fun x => (R r, x)) ⁻¹' (V ⁻¹' E)) := by
      intro r
      have he :
          (fun x => (r, x)) ⁻¹' (V ⁻¹' (shift g ⁻¹' E)) =
          actZ sys.S (Q r) ⁻¹' ((fun x => (R r, x)) ⁻¹' (V ⁻¹' E)) := by
        ext x
        simp only [Set.mem_preimage, hv]
      rw [he]
      exact (sp_act_preserving sys (Q r)).measure_preimage
        (measurable_prodMk_left (hV hE)).nullMeasurableSet
    calc
      _ = ∑ r : I, sys.μ ((fun x => (R r, x)) ⁻¹' (V ⁻¹' E)) :=
        Finset.sum_congr rfl fun r _ => hsum r
      _ = _ := Equiv.sum_comp e
        (fun r => sys.μ ((fun x => (r, x)) ⁻¹' (V ⁻¹' E)))

private lemma sp_convergence_measurable {X : Type*} [MeasurableSpace X]
    (F : ℕ → X → ℝ) (hF : ∀ n, Measurable (F n)) :
    MeasurableSet {x | ∃ L : ℝ, Tendsto (fun n => F n x) atTop (𝓝 L)} := by
  have he : {x | ∃ L : ℝ, Tendsto (fun n => F n x) atTop (𝓝 L)} =
      ⋂ i : ℕ, ⋃ N : ℕ, ⋂ m : ℕ, ⋂ n : ℕ,
        {x | N ≤ m → N ≤ n →
          dist (F m x) (F n x) < 1 / ((i : ℝ) + 1)} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · rintro ⟨L, hL⟩ i
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hL.cauchySeq
        _ (by positivity : 0 < 1 / ((i : ℝ) + 1))
      exact ⟨N, fun m n hm hn => hN m hm n hn⟩
    · intro h
      apply cauchySeq_tendsto_of_complete
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨i, hi⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h i
      exact ⟨N, fun m hm n hn => (hN m n hm hn).trans hi⟩
  rw [he]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iUnion
  intro N
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iInter
  intro n
  by_cases hm : N ≤ m
  · by_cases hn : N ≤ n
    · simp only [hm, hn, true_implies]
      exact measurableSet_lt ((hF m).dist (hF n)) measurable_const
    · simp [hn]
  · simp [hm]

private def sp_shift_equiv {k : ℕ} (g : Lat k) :
    BinField k ≃ᵐ BinField k where
  toFun := shift g
  invFun := shift (-g)
  left_inv w := by
    funext i
    simp [shift, add_assoc]
  right_inv w := by
    funext i
    simp [shift, add_assoc]
  measurable_toFun := by
    apply measurable_pi_lambda
    intro i
    exact measurable_pi_apply (i + g)
  measurable_invFun := by
    apply measurable_pi_lambda
    intro i
    exact measurable_pi_apply (i + -g)

private def sp_shift_system {k : ℕ} (ν : Measure (BinField k))
    (hν : IsStationary k ν) : CommSystem k where
  X := BinField k
  instMeas := inferInstance
  μ := ν
  instProb := hν.1
  S := fun j => sp_shift_equiv (basisVec j)
  hmp := fun j => hν.2 (basisVec j)
  hcomm := by
    intro i j w
    change shift (basisVec i) (shift (basisVec j) w) =
      shift (basisVec j) (shift (basisVec i) w)
    funext v
    unfold shift
    rw [add_right_comm]

private lemma sp_shift_system_act {k : ℕ} (ν : Measure (BinField k))
    (hν : IsStationary k ν) (g : Lat k) (w : BinField k) :
    actZ (sp_shift_system ν hν).S g w = shift g w := by
  let T := sp_shift_system ν hν
  have hpow : ∀ (j : Fin k) (n : ℤ) (u : BinField k),
      ((T.S j : Equiv.Perm T.X) ^ n) u = shift (n • basisVec j) u := by
    intro j n
    have aux : ∀ (e : Equiv.Perm (BinField k)) (v : Lat k),
        (∀ u, e u = shift v u) →
        ∀ (m : ℕ) (u : BinField k), (e ^ m) u = shift ((m : ℤ) • v) u := by
      intro e v he m
      induction m with
      | zero =>
        intro u
        funext i
        simp [shift]
      | succ m ih =>
        intro u
        rw [pow_succ]
        change (e ^ m) (e u) = _
        rw [ih, he]
        funext i
        simp [shift, add_smul, add_assoc]
    cases n with
    | ofNat m =>
      intro u
      rw [Int.ofNat_eq_coe, zpow_natCast]
      exact aux _ (basisVec j) (fun _ => rfl) m u
    | negSucc m =>
      intro u
      rw [zpow_negSucc, ← inv_pow]
      have h := aux ((T.S j : Equiv.Perm T.X)⁻¹) (-basisVec j)
        (fun _ => rfl) (m + 1) u
      have he : ((m + 1 : ℕ) : ℤ) • (-basisVec j) =
          Int.negSucc m • basisVec j := by
        rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) by omega,
          neg_smul, smul_neg]
      exact h.trans (congrArg (fun v : Lat k => shift v u) he)
  have hsum : (∑ j : Fin k, g j • basisVec j) = g := by
    funext i
    simp [Finset.sum_apply, basisVec]
  have aux : ∀ (s : Finset (Fin k)) (u : BinField k),
      actZ T.S (∑ j ∈ s, g j • basisVec j) u =
        shift (∑ j ∈ s, g j • basisVec j) u := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro u
      rw [Finset.sum_empty]
      exact (sp_act_zero T u).trans (show u = shift (0 : Lat k) u by
        funext i
        simp [shift])
    | @insert j s hj ih =>
      intro u
      rw [Finset.sum_insert hj]
      let b := ∑ i ∈ s, g i • basisVec i
      have haxis : ∀ w : BinField k,
          actZ T.S (g j • basisVec j) w = shift (g j • basisVec j) w := by
        intro w
        exact (sp_act_axis T j (g j) w).trans (hpow j (g j) w)
      have hb : actZ T.S b u = shift b u := ih u
      change actZ T.S (g j • basisVec j + b) u =
        shift (g j • basisVec j + b) u
      have he : shift (g j • basisVec j) (shift b u) =
          shift (g j • basisVec j + b) u := by
        funext i
        simp [shift, add_assoc]
      exact (sp_act_add T (g j • basisVec j) b u).trans
        ((haxis (actZ T.S b u)).trans
          ((congrArg (shift (g j • basisVec j)) hb).trans he))
  simpa only [hsum] using aux Finset.univ w

private lemma sp_shift_system_ergodic {k : ℕ} (ν : Measure (BinField k))
    (hν : IsErgodicShift k ν) :
    SPSystemErgodic (sp_shift_system ν hν.1) := by
  intro E hE h
  apply hν.2 E hE
  intro g
  have he : actZ (sp_shift_system ν hν.1).S g = shift g :=
    funext (sp_shift_system_act ν hν.1 g)
  rw [← he]
  exact h g

private lemma sp_decimated_limit {d : ℕ} (hd : 1 ≤ d)
    (u v : ℕ → ℝ)
    (hm : ∀ n, v (d * n) = u n)
    (hz : ∀ n, ¬ d ∣ n → v n = 0)
    (h : ∃ L : ℝ, Tendsto (fun N : ℕ =>
      (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, v n) atTop (𝓝 L)) :
    ∃ A : ℝ, Tendsto (fun N : ℕ =>
      (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, u n) atTop (𝓝 A) := by
  have hsum : ∀ N : ℕ,
      (∑ n ∈ Finset.Icc 1 (d * N), v n) =
        ∑ n ∈ Finset.Icc 1 N, u n := by
    intro N
    let s := (Finset.Icc 1 (d * N)).filter (fun n => d ∣ n)
    have he : (∑ n ∈ Finset.Icc 1 N, u n) = ∑ n ∈ s, v n := by
      apply Finset.sum_bij (fun n _ => d * n)
      · intro n hn
        obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hn
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr
            ⟨Nat.mul_pos hd hn₁, Nat.mul_le_mul_left d hn₂⟩,
            ⟨n, rfl⟩⟩
      · intro n hn m hm' hnm
        exact le_antisymm
          (Nat.le_of_mul_le_mul_left hnm.le hd)
          (Nat.le_of_mul_le_mul_left hnm.ge hd)
      · intro n hn
        obtain ⟨hI, m, rfl⟩ := Finset.mem_filter.mp hn
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
        have hm₁ : 1 ≤ m := by
          by_contra hbad
          have : m = 0 := by omega
          simp [this] at hlo
        exact ⟨m, Finset.mem_Icc.mpr
          ⟨hm₁, Nat.le_of_mul_le_mul_left hhi hd⟩, rfl⟩
      · intro n _
        exact (hm n).symm
    rw [he]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hns
    exact hz n (fun hdiv => hns (Finset.mem_filter.mpr ⟨hn, hdiv⟩))
  obtain ⟨L, hL⟩ := h
  have ht : Tendsto (fun N : ℕ => d * N) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left N hd) tendsto_id
  have hl : Tendsto (fun N : ℕ =>
      (d : ℝ) * ((1 / ((d * N : ℕ) : ℝ)) *
        ∑ n ∈ Finset.Icc 1 (d * N), v n)) atTop (𝓝 ((d : ℝ) * L)) :=
    tendsto_const_nhds.mul (hL.comp ht)
  refine ⟨(d : ℝ) * L, hl.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [hsum, Nat.cast_mul]
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hn' : (N : ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

private def sp_data_address {k : ℕ} (i j : Fin k) : Lat k :=
  ((j.val : ℤ) + 1) • basisVec i

private def sp_marker {k : ℕ} (i : Fin k) (w : BinField k) : Prop :=
  w 0 = 1 ∧ ∀ j : Fin k, w (-sp_data_address i j) = 0

private lemma sp_marker_measurable {k : ℕ} (i : Fin k) :
    MeasurableSet {w : BinField k | sp_marker i w} := by
  have he : {w : BinField k | sp_marker i w} =
      (fun w : BinField k => w 0) ⁻¹' {1} ∩
        ⋂ j : Fin k, (fun w : BinField k => w (-sp_data_address i j)) ⁻¹' {0} := by
    ext w
    simp [sp_marker]
  rw [he]
  exact ((measurable_pi_apply (0 : Lat k)) (measurableSet_singleton (1 : Bit))).inter
    (MeasurableSet.iInter fun j =>
      (measurable_pi_apply (-sp_data_address i j)) (measurableSet_singleton (0 : Bit)))

private lemma sp_marker_encoding {k : ℕ} (sys : CommSystem k)
    (a : Fin k → sys.X → Bit) (ha : ∀ j, Measurable (a j)) (i : Fin k) :
    ∃ (d : ℕ) (W : sys.X → BinField k),
      1 ≤ d ∧ Measurable W ∧
      (∀ g x, W (actZ sys.S g x) = shift ((d : ℤ) • g) (W x)) ∧
      (∀ x, sp_marker i (W x)) ∧
      (∀ x j, W x (sp_data_address i j) = a j x) ∧
      (∀ (x : sys.X) (n : ℕ), ¬ d ∣ n →
        ¬ sp_marker i (shift ((n : ℤ) • basisVec i) (W x))) := by
  let d := 2 * k + 1
  have hd : 1 ≤ d := by unfold d; omega
  have hd' : (d : ℤ) ≠ 0 := by omega
  have hdval : (d : ℤ) = 2 * (k : ℤ) + 1 := by simp [d]
  let C : ℤ → sys.X → Bit := fun u y =>
    if u = 0 then 1
    else if hu : 1 ≤ u ∧ u ≤ (k : ℤ) then
      a ⟨(u - 1).toNat, by omega⟩ y
    else 0
  let b : Lat k → Lat k := fun v j => v j / (d : ℤ)
  let W : sys.X → BinField k := fun x v =>
    C (v i % (d : ℤ)) (actZ sys.S (b v) x)
  have hC : ∀ u, Measurable (C u) := by
    intro u
    unfold C
    by_cases hu : u = 0
    · simp only [if_pos hu]
      exact measurable_const
    · simp only [if_neg hu]
      by_cases h : 1 ≤ u ∧ u ≤ (k : ℤ)
      · simp only [dif_pos h]
        exact ha _
      · simp only [dif_neg h]
        exact measurable_const
  have haddr : ∀ j : Fin k, sp_data_address i j i = (j.val : ℤ) + 1 := by
    intro j
    simp [sp_data_address, basisVec]
  have hW : Measurable W := by
    apply measurable_pi_lambda
    intro v
    exact (hC _).comp (sp_act_measurable sys (b v))
  have heq : ∀ g x, W (actZ sys.S g x) =
      shift ((d : ℤ) • g) (W x) := by
    intro g x
    funext v
    have hb : b (v + (d : ℤ) • g) = b v + g := by
      funext j
      simp only [b, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact Int.add_mul_ediv_left _ _ hd'
    have hmod : (v + (d : ℤ) • g) i % (d : ℤ) = v i % (d : ℤ) := by
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.add_mul_emod_self_left]
    change C (v i % (d : ℤ)) (actZ sys.S (b v) (actZ sys.S g x)) =
      C ((v + (d : ℤ) • g) i % (d : ℤ))
        (actZ sys.S (b (v + (d : ℤ) • g)) x)
    rw [hmod, hb, sp_act_add]
  refine ⟨d, W, hd, hW, heq, ?_, ?_, ?_⟩
  · intro x
    constructor
    · simp [W, C]
    · intro j
      have hneg : (-sp_data_address i j) i % (d : ℤ) =
          -((j.val : ℤ) + 1) + (d : ℤ) := by
        rw [Pi.neg_apply, haddr]
        calc
          _ = (-((j.val : ℤ) + 1) + (d : ℤ) * 1) % (d : ℤ) := by
            rw [Int.add_mul_emod_self_left]
          _ = _ := by
            rw [mul_one]
            exact Int.emod_eq_of_lt (by omega) (by omega)
      have hne : -((j.val : ℤ) + 1) + (d : ℤ) ≠ 0 := by omega
      have hout : ¬ (1 ≤ -((j.val : ℤ) + 1) + (d : ℤ) ∧
          -((j.val : ℤ) + 1) + (d : ℤ) ≤ (k : ℤ)) := by omega
      simp only [W, hneg, C, if_neg hne, dif_neg hout]
  · intro x j
    have hb : b (sp_data_address i j) = 0 := by
      funext t
      by_cases ht : t = i
      · subst t
        change sp_data_address i j i / (d : ℤ) = 0
        rw [haddr]
        exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
      · simp [b, sp_data_address, basisVec, ht]
    have hm : sp_data_address i j i % (d : ℤ) = (j.val : ℤ) + 1 := by
      rw [haddr]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hne : (j.val : ℤ) + 1 ≠ 0 := by omega
    have hin : 1 ≤ (j.val : ℤ) + 1 ∧ (j.val : ℤ) + 1 ≤ (k : ℤ) := by omega
    have hj : (⟨((j.val : ℤ) + 1 - 1).toNat, by omega⟩ : Fin k) = j := by
      apply Fin.ext
      simp
    change C (sp_data_address i j i % (d : ℤ))
      (actZ sys.S (b (sp_data_address i j)) x) = a j x
    rw [hm, hb, sp_act_zero]
    simp only [C, if_neg hne, dif_pos hin, hj]
  · intro x n hn htag
    let t : Lat k := (n : ℤ) • basisVec i
    let u := t i % (d : ℤ)
    have hu : u ≠ 0 := by
      intro hu
      have he : (n : ℤ) % (d : ℤ) = 0 := by
        simpa [u, t, basisVec] using hu
      have hdiv : (d : ℤ) ∣ (n : ℤ) := Int.dvd_of_emod_eq_zero he
      apply hn
      exact_mod_cast hdiv
    have h₀ : W x t = 1 := by
      have h := htag.1
      change W x (0 + t) = 1 at h
      rwa [zero_add] at h
    have hin : 1 ≤ u ∧ u ≤ (k : ℤ) := by
      by_contra hout
      change C u (actZ sys.S (b t) x) = 1 at h₀
      simp only [C, if_neg hu, dif_neg hout] at h₀
      exact (by decide : (0 : Bit) ≠ 1) h₀
    let j : Fin k := ⟨(u - 1).toNat, by omega⟩
    have hj : (j.val : ℤ) + 1 = u := by
      change (((u - 1).toNat : ℕ) : ℤ) + 1 = u
      omega
    have hmod : (-sp_data_address i j + t) i % (d : ℤ) = 0 := by
      have he : (-sp_data_address i j + t) i =
          0 + (d : ℤ) * (t i / (d : ℤ)) := by
        rw [Pi.add_apply, Pi.neg_apply, haddr, hj]
        unfold u
        linarith [Int.emod_add_mul_ediv (t i) (d : ℤ)]
      rw [he, Int.add_mul_emod_self_left, Int.zero_emod]
    have h₁ : W x (-sp_data_address i j + t) = 1 := by
      change C ((-sp_data_address i j + t) i % (d : ℤ))
        (actZ sys.S (b (-sp_data_address i j + t)) x) = 1
      rw [hmod]
      simp [C]
    have h₂ : W x (-sp_data_address i j + t) = 0 := htag.2 j
    exact (by decide : (1 : Bit) ≠ 0) (h₁.symm.trans h₂)

private def sp_field_avg {k : ℕ} (G : Fin k → BinField k → ℝ)
    (N : ℕ) (w : BinField k) : ℝ :=
  (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
    ∏ j : Fin k, G j (shift ((n : ℤ) • basisVec j) w)

private lemma sp_field_avg_measurable {k : ℕ}
    (G : Fin k → BinField k → ℝ) (hG : ∀ j, Measurable (G j))
    (N : ℕ) : Measurable (sp_field_avg G N) := by
  unfold sp_field_avg
  apply measurable_const.mul
  apply Finset.measurable_fun_sum
  intro n _
  apply Finset.measurable_fun_prod
  intro j _
  exact (hG j).comp (sp_shift_equiv ((n : ℤ) • basisVec j)).measurable

private lemma sp_ergodic_field_transfer {k d : ℕ} (hd : 1 ≤ d)
    (hdec : ErgodicDecomposition k)
    (sys : CommSystem k) (W : sys.X → BinField k) (hW : Measurable W)
    (heq : ∀ g x, W (actZ sys.S g x) = shift ((d : ℤ) • g) (W x))
    (G : Fin k → BinField k → ℝ)
    (hG : ∀ j, Measurable (G j)) (hGb : ∀ j w, |G j w| ≤ 1)
    (hfail : ¬ ConvergesAE sys.μ (fun N x => sp_field_avg G N (W x))) :
    ∃ (T : CommSystem k) (f : Fin k → T.X → ℝ),
      SPSystemErgodic T ∧
      (∀ j, Measurable (f j)) ∧ (∀ j x, |f j x| ≤ 1) ∧
      ¬ ConvergesAE T.μ (multiAvg T.S f) := by
  let V : (Fin k → Fin d) × sys.X → BinField k := fun z =>
    shift (fun j => ((z.1 j).val : ℤ)) (W z.2)
  have hV : Measurable V := by
    intro E hE
    have he : V ⁻¹' E =
        ⋃ r : Fin k → Fin d, Prod.fst ⁻¹' {r} ∩
          (fun z : (Fin k → Fin d) × sys.X =>
            shift (fun j => ((r j).val : ℤ)) (W z.2)) ⁻¹' E := by
      ext z
      simp [V]
    rw [he]
    apply MeasurableSet.iUnion
    intro r
    exact (measurable_fst (measurableSet_singleton r)).inter
      (((sp_shift_equiv (fun j => ((r j).val : ℤ))).measurable.comp
        (hW.comp measurable_snd)) hE)
  obtain ⟨μ, _, _, hzero, hstat⟩ :=
    sp_phase_measure hd sys W hW heq V hV (fun _ _ => rfl)
  have hbad : ¬ ConvergesAE (μ.map V) (sp_field_avg G) := by
    intro hc
    have hp : ∀ᵐ z ∂μ, ∃ L : ℝ,
        Tendsto (fun N => sp_field_avg G N (V z)) atTop (𝓝 L) :=
      ae_of_ae_map hV.aemeasurable hc
    have hp' := hzero _ hp
    apply hfail
    filter_upwards [hp'] with x hx
    have he : V (fun _ => ⟨0, hd⟩, x) = W x := by
      funext t
      change W x (t + 0) = W x t
      rw [add_zero]
    rw [he] at hx
    exact hx
  let E : Set (BinField k) :=
    {w | ∃ L : ℝ, Tendsto (fun N => sp_field_avg G N w) atTop (𝓝 L)}
  have hE : MeasurableSet E :=
    sp_convergence_measurable _ (sp_field_avg_measurable G hG)
  have hex : ∃ ν : Measure (BinField k),
      IsErgodicShift k ν ∧ ¬ ConvergesAE ν (sp_field_avg G) := by
    by_contra hno
    have hgood : ∀ ν : Measure (BinField k), IsErgodicShift k ν → ν Eᶜ = 0 := by
      intro ν hν
      have hc : ConvergesAE ν (sp_field_avg G) := by
        by_contra hnc
        exact hno ⟨ν, hν, hnc⟩
      exact ae_iff.mp hc
    exact hbad (ae_iff.mpr (hdec E hE hgood (μ.map V) hstat))
  obtain ⟨ν, hν, hnc⟩ := hex
  let T := sp_shift_system ν hν.1
  have hiter : ∀ (j : Fin k) (n : ℕ) (w : BinField k),
      (T.S j)^[n] w = shift ((n : ℤ) • basisVec j) w := by
    intro j n w
    exact (sp_act_axis_nat T j n w).symm.trans
      (sp_shift_system_act ν hν.1 _ w)
  have he : multiAvg T.S G = sp_field_avg G := by
    funext N w
    unfold multiAvg sp_field_avg
    apply congrArg (fun z : ℝ => (1 / (N : ℝ)) * z)
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.prod_congr rfl
    intro j _
    exact congrArg (G j) (hiter j n w)
  refine ⟨T, G, sp_shift_system_ergodic ν hν, hG, hGb, ?_⟩
  intro hc
  apply hnc
  rw [← he]
  exact hc

private lemma sp_ergodic_binary_reduction {k : ℕ} (hk : 1 ≤ k)
    (hdec : ErgodicDecomposition k)
    (sys : CommSystem k) (a : Fin k → sys.X → Bit)
    (ha : ∀ j, Measurable (a j))
    (hfail : ¬ ConvergesAE sys.μ (multiAvg sys.S (fun j x => bitSign (a j x)))) :
    ∃ (T : CommSystem k) (f : Fin k → T.X → ℝ),
      SPSystemErgodic T ∧
      (∀ j, Measurable (f j)) ∧ (∀ j x, |f j x| ≤ 1) ∧
      ¬ ConvergesAE T.μ (multiAvg T.S f) := by
  classical
  let i : Fin k := ⟨0, hk⟩
  obtain ⟨d, W, hd, hW, heq, hmark, hread, hoff⟩ :=
    sp_marker_encoding sys a ha i
  let G : Fin k → BinField k → ℝ := fun j w =>
    if sp_marker i w then bitSign (w (sp_data_address i j)) else 0
  have hG : ∀ j, Measurable (G j) := by
    intro j
    exact Measurable.ite (sp_marker_measurable i)
      (sp_bitSign_measurable.comp (measurable_pi_apply (sp_data_address i j)))
      measurable_const
  have hGb : ∀ j w, |G j w| ≤ 1 := by
    intro j w
    unfold G
    split
    · exact sp_bitSign_bound _
    · simp
  apply sp_ergodic_field_transfer hd hdec sys W hW heq G hG hGb
  intro hc
  apply hfail
  filter_upwards [hc] with x hx
  let u : ℕ → ℝ := fun n =>
    ∏ j : Fin k, bitSign (a j ((sys.S j)^[n] x))
  let v : ℕ → ℝ := fun n =>
    ∏ j : Fin k, G j (shift ((n : ℤ) • basisVec j) (W x))
  have hm : ∀ n, v (d * n) = u n := by
    intro n
    apply Finset.prod_congr rfl
    intro j _
    have hs : shift (((d * n : ℕ) : ℤ) • basisVec j) (W x) =
        W ((sys.S j)^[n] x) := by
      rw [Nat.cast_mul, mul_smul, ← heq, sp_act_axis_nat]
    rw [hs]
    simp only [G, if_pos (hmark _), hread]
  have hz : ∀ n, ¬ d ∣ n → v n = 0 := by
    intro n hn
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact if_neg (hoff x n hn)
  exact sp_decimated_limit hd u v hm hz hx

/-- Joint sign witness of failure with simultaneous floor-set zero entropy (Sections 3.1 & 4):
assuming `¬ Pk k`, `MaximalInequalityL2`, and `ErgodicDecomposition k`, there exists an ergodic
stationary law `μ_joint` on `(Fin k → Bit)^{ℤ^k}` (represented as a `CommSystem k` with binary
observations `a : Fin k → X → Bit`) whose `multiAvg` fails `ConvergesAE`, while for every
`q ≥ 1`, `r : Lat k`, and admissible `D`, the joint symbol on `B_p(r)` has entropy `o(|F_p|)`. -/
theorem exists_sparse_sign_witness {k : ℕ} (hk : 1 ≤ k)
    (hmax : MaximalInequalityL2) (hdec : ErgodicDecomposition k)
    (hfail : ¬ Pk k) :
    ∃ (sys : CommSystem k) (a : Fin k → sys.X → Bit),
      (∀ j, Measurable (a j)) ∧
      (∀ E : Set sys.X, MeasurableSet E →
        (∀ g : Lat k, actZ sys.S g ⁻¹' E = E) → sys.μ E = 0 ∨ sys.μ E = 1) ∧
      ¬ ConvergesAE sys.μ (multiAvg sys.S (fun j x => bitSign (a j x))) ∧
      ∀ (q : ℕ), 1 ≤ q → ∀ (r : Lat k) (D : ℕ → Finset (Lat k)), AdmissibleDigits k D →
        Tendsto (fun p : ℕ =>
          shannonEntropy sys.μ (joinObs sys.S (floorDigitSet q r D p) (fun x j => a j x)) /
            ((digitSumSet D p).card : ℝ))
          atTop (𝓝 0) := by
  obtain ⟨sys₀, f₀, hfm, hfbd, hf₀⟩ := sp_normalized_failure hfail
  obtain ⟨a₀, ha₀, _, hfa₀⟩ :=
    sp_all_signs hk hmax sys₀ f₀ hfm hfbd hf₀
  obtain ⟨sys, f, herg, hfm', hfbd', hf⟩ :=
    sp_ergodic_binary_reduction hk hdec sys₀ a₀ ha₀ hfa₀
  obtain ⟨a, ha, hz, hfa⟩ := sp_all_signs hk hmax sys f hfm' hfbd' hf
  exact ⟨sys, a, ha, herg, hfa, sp_joint_floor_zero sys a ha hz⟩

private lemma sp_bitSign_zero : bitSign 0 = 1 := by
  simp [bitSign]

private lemma sp_bitSign_add (a b : Bit) :
    bitSign (a + b) = bitSign a * bitSign b := by
  rcases Bit.eq_zero_or_one a with rfl | rfl <;>
    rcases Bit.eq_zero_or_one b with rfl | rfl
  · simp [bitSign]
  · simp [bitSign]
  · simp [bitSign]
  · rw [Bit.add_self]
    have hone : (1 : Bit) ≠ 0 := by decide
    simp [bitSign, hone]

private lemma sp_bitSign_sum {ι : Type*} (s : Finset ι) (f : ι → Bit) :
    bitSign (∑ j ∈ s, f j) = ∏ j ∈ s, bitSign (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sp_bitSign_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, sp_bitSign_add, ih]

private lemma sp_sparse_sum {k : ℕ} (hk : 1 ≤ k)
    (u : ℕ → ℝ) (N : ℕ) :
    (∑ l ∈ Finset.Icc 1 ((k + 1) * N + k),
      if l % (k + 1) = k then u (l / (k + 1)) else 1) =
      (((k + 1) * N + k : ℕ) : ℝ) +
        ((u 0 - 1) + ((∑ n ∈ Finset.Icc 1 N, u n) - (N : ℝ))) := by
  classical
  let M := (k + 1) * N + k
  let s := (Finset.Icc 1 M).filter (fun l => l % (k + 1) = k)
  have hdiv : ∀ n : ℕ, (k + (k + 1) * n) / (k + 1) = n := by
    intro n
    rw [Nat.add_mul_div_left _ _ (Nat.succ_pos k),
      Nat.div_eq_of_lt (Nat.lt_succ_self k), zero_add]
  have hmod : ∀ n : ℕ, (k + (k + 1) * n) % (k + 1) = k := by
    intro n
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_succ_self k)]
  have hsum :
      (∑ n ∈ Finset.Icc 0 N, (u n - 1)) =
      ∑ l ∈ s, (u (l / (k + 1)) - 1) := by
    apply Finset.sum_bij (fun n _ => k + (k + 1) * n)
    · intro n hn
      have hn' := (Finset.mem_Icc.mp hn).2
      have hmul := Nat.mul_le_mul_left (k + 1) hn'
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by unfold M; omega⟩, hmod n⟩
    · intro n hn n' hn' he
      have he' := congrArg (fun l : ℕ => l / (k + 1)) he
      simpa only [hdiv] using he'
    · intro l hl
      obtain ⟨hl', hr⟩ := Finset.mem_filter.mp hl
      have hle := (Finset.mem_Icc.mp hl').2
      have he := Nat.mod_add_div l (k + 1)
      rw [hr] at he
      have hmul : (k + 1) * (l / (k + 1)) ≤ (k + 1) * N := by
        unfold M at hle
        omega
      have hq : l / (k + 1) ≤ N :=
        Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)
      exact ⟨l / (k + 1), Finset.mem_Icc.mpr ⟨Nat.zero_le _, hq⟩, he⟩
    · intro n hn
      rw [hdiv]
  have hsplit : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hzero : 0 ∉ Finset.Icc 1 N := by simp
  have hsum' :
      (∑ l ∈ s, (u (l / (k + 1)) - 1)) =
      (u 0 - 1) + ((∑ n ∈ Finset.Icc 1 N, u n) - (N : ℝ)) := by
    rw [← hsum, hsplit, Finset.sum_insert hzero, Finset.sum_sub_distrib]
    simp
  have hterm : ∀ l : ℕ,
      (if l % (k + 1) = k then u (l / (k + 1)) else 1) =
        1 + if l % (k + 1) = k then u (l / (k + 1)) - 1 else 0 := by
    intro l
    split <;> ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  change (∑ _l ∈ Finset.Icc 1 M, (1 : ℝ)) +
      (∑ l ∈ s, (u (l / (k + 1)) - 1)) = _
  rw [hsum']
  simp [M]

private lemma sp_sparse_limit {k : ℕ} (hk : 1 ≤ k)
    (u : ℕ → ℝ) (L : ℝ)
    (hL : Tendsto (fun M : ℕ =>
      (1 / (M : ℝ)) * ∑ l ∈ Finset.Icc 1 M,
        if l % (k + 1) = k then u (l / (k + 1)) else 1) atTop (𝓝 L)) :
    ∃ A : ℝ, Tendsto (fun N : ℕ =>
      (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, u n) atTop (𝓝 A) := by
  let M : ℕ → ℕ := fun N => (k + 1) * N + k
  let V : ℕ → ℝ := fun N =>
    (1 / (M N : ℝ)) * ∑ l ∈ Finset.Icc 1 (M N),
      if l % (k + 1) = k then u (l / (k + 1)) else 1
  have hM : Tendsto M atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro N
    change N ≤ (k + 1) * N + k
    exact (Nat.le_mul_of_pos_left N (Nat.succ_pos k)).trans (Nat.le_add_right _ _)
  have hV : Tendsto V atTop (𝓝 L) := hL.comp hM
  have hconst : ∀ c : ℝ, Tendsto (fun N : ℕ => c / (N : ℝ)) atTop (𝓝 0) :=
    fun c => tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun N : ℕ =>
      (((k : ℝ) + 1) + (k : ℝ) / N) * (V N - 1) + 1 - (u 0 - 1) / N)
      atTop (𝓝 (((k : ℝ) + 1) * (L - 1) + 1)) := by
    simpa using
      (((tendsto_const_nhds.add (hconst k)).mul
        (hV.sub tendsto_const_nhds)).add tendsto_const_nhds).sub (hconst (u 0 - 1))
  refine ⟨((k : ℝ) + 1) * (L - 1) + 1, ht.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (N : ℝ) ≠ 0 := by positivity
  have hm : (M N : ℝ) ≠ 0 := by
    have hp : 0 < M N := by
      unfold M
      omega
    positivity
  have hcast : (M N : ℝ) = ((k : ℝ) + 1) * N + k := by
    simp [M]
  have hsum :
      (∑ l ∈ Finset.Icc 1 (M N),
        if l % (k + 1) = k then u (l / (k + 1)) else 1) =
      (M N : ℝ) + ((u 0 - 1) + ((∑ n ∈ Finset.Icc 1 N, u n) - (N : ℝ))) :=
    sp_sparse_sum hk u N
  have hratio : ((k : ℝ) + 1) + (k : ℝ) / N = (M N : ℝ) / N := by
    rw [hcast]
    field_simp
    <;> ring
  unfold V
  rw [hsum, hratio]
  field_simp
  <;> ring

private lemma sp_decode {k : ℕ} (hk : 1 ≤ k) (sys : CommSystem k)
    (a : Fin k → sys.X → Bit) (x : sys.X)
    (h : ∃ L : ℝ, Tendsto (fun N =>
      simplexAvg k N (orbitArray (carryEquiv sys.S) (carryObs sys.S a) (x, 0)))
        atTop (𝓝 L)) :
    ∃ A : ℝ, Tendsto (fun N =>
      multiAvg sys.S (fun j y => bitSign (a j y)) N x) atTop (𝓝 A) := by
  let u : ℕ → ℝ := fun n => ∏ j : Fin k, bitSign (a j ((sys.S j)^[n] x))
  obtain ⟨L, hL⟩ := h
  have he : ∀ l : ℕ,
      bitSign (simplexParity k l
        (orbitArray (carryEquiv sys.S) (carryObs sys.S a) (x, 0))) =
      if l % (k + 1) = k then u (l / (k + 1)) else 1 := by
    intro l
    rw [carry_simplexParity hk sys a x l]
    split
    · exact sp_bitSign_sum _ _
    · exact sp_bitSign_zero
  unfold simplexAvg at hL
  simp_rw [he] at hL
  exact sp_sparse_limit hk u L hL

private abbrev SPResidue (k d : ℕ) := Fin k → Fin d

private def sp_residue_vec {k d : ℕ} (r : SPResidue k d) : Lat k :=
  fun j => ((r j).val : ℤ)

private def sp_zero_residue {k d : ℕ} (hd : 1 ≤ d) : SPResidue k d :=
  fun _ => ⟨0, hd⟩

private lemma sp_residue_zero {k d : ℕ} (hd : 1 ≤ d) :
    sp_residue_vec (sp_zero_residue (k := k) hd) = 0 := by
  funext j
  rfl

private def sp_sample {k d : ℕ} (sys : CommSystem k)
    (W : sys.X → BinField k) (z : SPResidue k d × sys.X) : BinField k :=
  shift (sp_residue_vec z.1) (W z.2)

private lemma sp_shift_add {k : ℕ} (g h : Lat k) (w : BinField k) :
    shift g (shift h w) = shift (g + h) w := by
  funext i
  simp [shift, add_assoc]

private lemma sp_shift_zero {k : ℕ} (w : BinField k) :
    shift 0 w = w := by
  funext i
  simp [shift]

private lemma sp_sample_measurable {k d : ℕ} (sys : CommSystem k)
    (W : sys.X → BinField k) (hW : Measurable W) :
    Measurable (sp_sample (d := d) sys W) := by
  apply measurable_pi_lambda
  intro g
  intro s hs
  have he :
      (fun z : SPResidue k d × sys.X => sp_sample sys W z g) ⁻¹' s =
      ⋃ r : SPResidue k d,
        Prod.fst ⁻¹' {r} ∩
          (fun z : SPResidue k d × sys.X =>
            W z.2 (g + sp_residue_vec r)) ⁻¹' s := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_singleton_iff]
    constructor
    · intro hz
      exact ⟨z.1, rfl, hz⟩
    · rintro ⟨r, hr, hz⟩
      subst r
      exact hz
  rw [he]
  apply MeasurableSet.iUnion
  intro r
  exact (measurable_fst (measurableSet_singleton r)).inter
    (((measurable_pi_apply (g + sp_residue_vec r)).comp
      (hW.comp measurable_snd)) hs)

private lemma sp_tower_measure {k d : ℕ} (hd : 1 ≤ d)
    (sys : CommSystem k) (W : sys.X → BinField k) (hW : Measurable W)
    (heq : ∀ g x, W (actZ sys.S g x) = shift ((d : ℤ) • g) (W x)) :
    ∃ μ : Measure (SPResidue k d × sys.X),
      IsProbabilityMeasure μ ∧
      MeasurePreserving Prod.snd μ sys.μ ∧
      (∀ P : SPResidue k d × sys.X → Prop,
        (∀ᵐ z ∂μ, P z) → ∀ᵐ x ∂sys.μ, P (sp_zero_residue hd, x)) ∧
      IsStationary k (μ.map (sp_sample sys W)) := by
  exact sp_phase_measure hd sys W hW heq (sp_sample sys W)
    (sp_sample_measurable sys W hW) (fun _ _ => rfl)

private lemma sp_tower_ergodic {k d : ℕ} (sys : CommSystem k)
    (W : sys.X → BinField k) (hW : Measurable W)
    (heq : ∀ g x, W (actZ sys.S g x) = shift ((d : ℤ) • g) (W x))
    (herg : SPSystemErgodic sys)
    (μ : Measure (SPResidue k d × sys.X))
    (hμ : MeasurePreserving Prod.snd μ sys.μ)
    (hstat : IsStationary k (μ.map (sp_sample sys W))) :
    IsErgodicShift k (μ.map (sp_sample sys W)) := by
  refine ⟨hstat, ?_⟩
  intro E hE hinv
  have hmem : ∀ g w, shift g w ∈ E ↔ w ∈ E := by
    intro g w
    change w ∈ shift g ⁻¹' E ↔ w ∈ E
    rw [hinv]
  have hbase : ∀ g : Lat k, actZ sys.S g ⁻¹' (W ⁻¹' E) = W ⁻¹' E := by
    intro g
    ext x
    simp only [Set.mem_preimage]
    rw [heq]
    exact hmem _ _
  have he :
      (sp_sample (d := d) sys W) ⁻¹' E = Prod.snd ⁻¹' (W ⁻¹' E) := by
    ext z
    exact hmem _ _
  rw [Measure.map_apply (sp_sample_measurable sys W hW) hE, he,
    hμ.measure_preimage (hW hE).nullMeasurableSet]
  exact herg (W ⁻¹' E) (hW hE) hbase

private def sp_packed_base {k m : ℕ} (hm : 1 ≤ m)
    (sys : CommSystem k) (a : Fin k → sys.X → Bit) (x : sys.X) : BinField k :=
  packField hm (sp_zero_residue hm)
    (orbitArray (carryEquiv sys.S) (carryObs sys.S a) (x, 0))

private lemma sp_packed_base_failure {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (sys : CommSystem k) (a : Fin k → sys.X → Bit)
    (hfail : ¬ ConvergesAE sys.μ (multiAvg sys.S (fun j x => bitSign (a j x)))) :
    ¬ ConvergesAE sys.μ (fun N x => simplexAvg k N (sp_packed_base hm sys a x)) := by
  intro hconv
  apply hfail
  filter_upwards [hconv] with x hx
  apply sp_decode hk sys a x
  exact (packField_simplexAvg_converges_iff hm (sp_zero_residue hm)
    (orbitArray (carryEquiv sys.S) (carryObs sys.S a) (x, 0))).mp hx

private lemma sp_tower_failure {k d : ℕ} (hd : 1 ≤ d)
    (sys : CommSystem k) (W : sys.X → BinField k) (hW : Measurable W)
    (μ : Measure (SPResidue k d × sys.X))
    (hzero : ∀ P : SPResidue k d × sys.X → Prop,
      (∀ᵐ z ∂μ, P z) → ∀ᵐ x ∂sys.μ, P (sp_zero_residue hd, x))
    (hfail : ¬ ConvergesAE sys.μ (fun N x => simplexAvg k N (W x))) :
    ¬ ConvergesAE (μ.map (sp_sample sys W)) (simplexAvg k) := by
  intro hconv
  have hm := sp_sample_measurable (d := d) sys W hW
  have hp : ∀ᵐ z ∂μ, ∃ L : ℝ,
      Tendsto (fun N => simplexAvg k N (sp_sample sys W z)) atTop (𝓝 L) :=
    ae_of_ae_map hm.aemeasurable hconv
  have hz := hzero _ hp
  apply hfail
  filter_upwards [hz] with x hx
  simpa [sp_sample, sp_residue_zero, sp_shift_zero] using hx

private lemma sp_packed_support_point {k m d : ℕ} (hm : 1 ≤ m)
    (r : SPResidue k d) (w : BinField k) :
    ∃ u : Fin k → Fin m, ∀ g : Lat k,
      shift (sp_residue_vec r) (packField hm (sp_zero_residue hm) w) g ≠ 0 →
      ∀ j : Fin k, g j % (m : ℤ) = (u j : ℤ) := by
  have hm' : 0 < (m : ℤ) := by omega
  let u : Fin k → Fin m := fun j =>
    ⟨((-sp_residue_vec r j) % (m : ℤ)).toNat, by
      have h₁ := Int.emod_nonneg (-sp_residue_vec r j) hm'.ne'
      have h₂ := Int.emod_lt_of_pos (-sp_residue_vec r j) hm'
      omega⟩
  refine ⟨u, ?_⟩
  intro g hg j
  have hr : ∀ i : Fin k, (g + sp_residue_vec r) i % (m : ℤ) = 0 := by
    by_contra h
    have h' : ¬ ∀ i : Fin k,
        (g + sp_residue_vec r) i % (m : ℤ) =
          ((sp_zero_residue (k := k) hm i).val : ℤ) := by
      simpa [sp_zero_residue] using h
    apply hg
    unfold shift packField
    rw [if_neg h']
  have hj := hr j
  simp only [Pi.add_apply] at hj
  have he : g j % (m : ℤ) = (-sp_residue_vec r j) % (m : ℤ) := by
    calc
      g j % (m : ℤ) =
          (g j + sp_residue_vec r j + -sp_residue_vec r j) % (m : ℤ) := by
            rw [add_neg_cancel_right]
      _ = ((g j + sp_residue_vec r j) % (m : ℤ) +
            (-sp_residue_vec r j) % (m : ℤ)) % (m : ℤ) := by
            rw [← Int.add_emod]
      _ = (-sp_residue_vec r j) % (m : ℤ) := by
            rw [hj, zero_add, Int.emod_emod]
  rw [he]
  exact (Int.toNat_of_nonneg
    (Int.emod_nonneg (-sp_residue_vec r j) hm'.ne')).symm

private lemma sp_packed_support {k m d : ℕ} (hm : 1 ≤ m)
    (sys : CommSystem k) (a : Fin k → sys.X → Bit)
    (hW : Measurable (sp_packed_base hm sys a))
    (μ : Measure (SPResidue k d × sys.X)) :
    SupportedOnSublattice k m (μ.map (sp_sample sys (sp_packed_base hm sys a))) := by
  let W := sp_packed_base hm sys a
  let P : BinField k → Prop := fun w =>
    ∃ r : Fin k → Fin m, ∀ g : Lat k, w g ≠ 0 →
      ∀ j : Fin k, g j % (m : ℤ) = (r j : ℤ)
  have hmP : MeasurableSet {w | P w} := by
    have he : {w : BinField k | P w} =
        ⋃ r : Fin k → Fin m, ⋂ g : Lat k,
          {w : BinField k | w g = 0 ∨
            ∀ j : Fin k, g j % (m : ℤ) = (r j : ℤ)} := by
      ext w
      simp only [P, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter]
      simp [imp_iff_not_or]
    rw [he]
    apply MeasurableSet.iUnion
    intro r
    apply MeasurableSet.iInter
    intro g
    by_cases hg : ∀ j : Fin k, g j % (m : ℤ) = (r j : ℤ)
    · simp [hg]
    · simp only [hg, or_false]
      exact (measurable_pi_apply g) (measurableSet_singleton 0)
  have hpoint : ∀ z : SPResidue k d × sys.X, P (sp_sample sys W z) := by
    intro z
    exact sp_packed_support_point hm z.1
      (orbitArray (carryEquiv sys.S) (carryObs sys.S a) (z.2, 0))
  change ∀ᵐ w ∂μ.map (sp_sample sys W), P w
  rw [ae_iff]
  have hc : MeasurableSet {w | ¬ P w} := hmP.compl
  rw [Measure.map_apply (sp_sample_measurable sys W hW) hc]
  have he : (sp_sample (d := d) sys W) ⁻¹' {w | ¬ P w} = ∅ := by
    ext z
    simp [hpoint z]
  rw [he, measure_empty]

private def sp_read_offset {k d : ℕ} (r : SPResidue k d)
    (T : Finset (Fin k)) : Lat k :=
  fun j => sp_residue_vec r j + (d : ℤ) * (if j ∈ T then 1 else 0)

private def SPReadsFloors {k : ℕ} (d : ℕ) (sys : CommSystem k)
    (a : Fin k → sys.X → Bit) (W : sys.X → BinField k) : Prop :=
  ∀ (r : SPResidue k d) (s : Lat k) (x y : sys.X),
    (∀ (T : Finset (Fin k)) (j : Fin k),
      a j (actZ sys.S (fun i => (s i + sp_read_offset r T i) / (d : ℤ)) x) =
      a j (actZ sys.S (fun i => (s i + sp_read_offset r T i) / (d : ℤ)) y)) →
    W x (s + sp_residue_vec r) = W y (s + sp_residue_vec r)

private lemma sp_carry_partial {k : ℕ} (sys : CommSystem k)
    (j : Fin k) (x : sys.X) (r : Counter k) (hr : r j = 0)
    (n : ℕ) (hn : n ≤ k) :
    (carryEquiv sys.S j)^[n] (x, r) =
      (x, Function.update r j ⟨n, Nat.lt_succ_of_le hn⟩) := by
  induction n with
  | zero =>
    have he : Function.update r j (0 : Fin (k + 1)) = r := by
      funext i
      by_cases hi : i = j
      · subst i
        simp [hr]
      · simp [Function.update_of_ne hi]
    change (x, r) = (x, Function.update r j (0 : Fin (k + 1)))
    rw [he]
  | succ n ih =>
    have hn' : n ≤ k := by omega
    rw [Function.iterate_succ_apply', ih hn']
    change carryFun sys.S j
      (x, Function.update r j ⟨n, Nat.lt_succ_of_le hn'⟩) = _
    simp [carryFun, show n + 1 < k + 1 by omega, Function.update_idem]

private lemma sp_carry_cycle {k : ℕ} (sys : CommSystem k)
    (j : Fin k) (x : sys.X) (r : Counter k) (hr : r j = 0) :
    (carryEquiv sys.S j)^[k + 1] (x, r) = (sys.S j x, r) := by
  rw [Function.iterate_succ_apply', sp_carry_partial sys j x r hr k le_rfl]
  have he : Function.update r j (0 : Fin (k + 1)) = r := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [hr]
    · simp [Function.update_of_ne hi]
  change carryFun sys.S j
    (x, Function.update r j ⟨k, Nat.lt_succ_self k⟩) = _
  simp [carryFun, Function.update_idem, he]

private lemma sp_carry_multiple {k : ℕ} (sys : CommSystem k)
    (j : Fin k) (n : ℤ) (x : sys.X) :
    ((carryEquiv sys.S j : Equiv.Perm (sys.X × Counter k)) ^
      (((k + 1 : ℕ) : ℤ) * n)) (x, 0) =
      (((sys.S j : Equiv.Perm sys.X) ^ n) x, 0) := by
  let e := (sys.S j : Equiv.Perm sys.X)
  let b := (carryEquiv sys.S j : Equiv.Perm (sys.X × Counter k))
  let F : sys.X → sys.X × Counter k := fun y => (y, 0)
  have he : ∀ y, F (e y) = (b ^ (k + 1)) (F y) := by
    intro y
    rw [sp_perm_nat_apply]
    exact (sp_carry_cycle sys j y 0 rfl).symm
  rw [zpow_mul, zpow_natCast]
  exact (sp_zpow_intertwine e (b ^ (k + 1)) F he n x).symm

private lemma sp_carry_act_multiple {k : ℕ} (sys : CommSystem k)
    (g : Lat k) (x : sys.X) :
    actZ (carryEquiv sys.S) (((k + 1 : ℕ) : ℤ) • g) (x, 0) =
      (actZ sys.S g x, 0) := by
  have aux : ∀ (L : List (Fin k)) (y : sys.X),
      sp_walk (carrySystem sys) (((k + 1 : ℕ) : ℤ) • g) L (y, 0) =
        (sp_walk sys g L y, 0) := by
    intro L
    induction L with
    | nil => intro y; rfl
    | cons j L ih =>
      intro y
      change sp_walk (carrySystem sys) (((k + 1 : ℕ) : ℤ) • g) L
        (((carryEquiv sys.S j : Equiv.Perm (sys.X × Counter k)) ^
          ((((k + 1 : ℕ) : ℤ) • g) j)) (y, 0)) =
        (sp_walk sys g L (((sys.S j : Equiv.Perm sys.X) ^ (g j)) y), 0)
      rw [Pi.smul_apply, smul_eq_mul, sp_carry_multiple, ih]
  exact aux (List.finRange k) x

private lemma sp_carry_small {k : ℕ} (sys : CommSystem k)
    (v : Lat k) (hv : ∀ j, 0 ≤ v j ∧ v j < ((k + 1 : ℕ) : ℤ)) :
    ∃ r : Counter k, ∀ x : sys.X,
      actZ (carryEquiv sys.S) v (x, 0) = (x, r) := by
  have aux : ∀ (L : List (Fin k)), L.Nodup →
      ∀ r : Counter k, (∀ i ∈ L, r i = 0) →
        ∃ u : Counter k, ∀ x : sys.X,
          sp_walk (carrySystem sys) v L (x, r) = (x, u) := by
    intro L
    induction L with
    | nil =>
      intro _ r _
      exact ⟨r, fun _ => rfl⟩
    | cons j L ih =>
      intro hL r hr
      obtain ⟨hj, hL'⟩ := List.nodup_cons.mp hL
      have hrj : r j = 0 := hr j (by simp)
      let n := (v j).toNat
      have hn : n ≤ k := by
        have := hv j
        unfold n
        omega
      let r' := Function.update r j (⟨n, Nat.lt_succ_of_le hn⟩ : Fin (k + 1))
      have hr' : ∀ i ∈ L, r' i = 0 := by
        intro i hi
        have hij : i ≠ j := by
          intro he
          subst i
          exact hj hi
        rw [show r' i = r i from Function.update_of_ne hij _ _]
        exact hr i (by simp [hi])
      obtain ⟨u, hu⟩ := ih hL' r' hr'
      refine ⟨u, ?_⟩
      intro x
      have hn' : v j = (n : ℤ) :=
        (Int.toNat_of_nonneg (hv j).1).symm
      change sp_walk (carrySystem sys) v L
        (((carryEquiv sys.S j : Equiv.Perm (sys.X × Counter k)) ^
          (v j)) (x, r)) = (x, u)
      rw [hn', zpow_natCast, sp_perm_nat_apply]
      have hp := sp_carry_partial sys j x r hrj n hn
      change (carryEquiv sys.S j)^[n] (x, r) = (x, r') at hp
      exact (congrArg (fun z : sys.X × Counter k =>
        sp_walk (carrySystem sys) v L z) hp).trans (hu x)
  exact aux (List.finRange k) (sp_finRange_nodup k) 0 (by simp)

private lemma sp_packed_equivariant {k m : ℕ} (hm : 1 ≤ m)
    (sys : CommSystem k) (a : Fin k → sys.X → Bit)
    (g : Lat k) (x : sys.X) :
    sp_packed_base hm sys a (actZ sys.S g x) =
      shift (((m * (k + 1) : ℕ) : ℤ) • g) (sp_packed_base hm sys a x) := by
  let d := m * (k + 1)
  let b : Lat k := ((k + 1 : ℕ) : ℤ) • g
  have hd : (d : ℤ) • g = (m : ℤ) • b := by
    unfold d b
    rw [Nat.cast_mul, mul_smul]
  have hm' : (m : ℤ) ≠ 0 := by omega
  funext v
  have hmod : ∀ j : Fin k,
      (v + (d : ℤ) • g) j % (m : ℤ) = v j % (m : ℤ) := by
    intro j
    rw [hd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Int.add_mul_emod_self_left]
  have hdiv :
      (fun j => (v + (d : ℤ) • g) j / (m : ℤ)) =
      (fun j => v j / (m : ℤ)) + b := by
    funext j
    rw [hd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    exact Int.add_mul_ediv_left _ _ hm'
  change packField hm (sp_zero_residue hm)
      (orbitArray (carryEquiv sys.S) (carryObs sys.S a)
        (actZ sys.S g x, 0)) v =
    packField hm (sp_zero_residue hm)
      (orbitArray (carryEquiv sys.S) (carryObs sys.S a) (x, 0))
        (v + (d : ℤ) • g)
  unfold packField
  simp only [hmod, hdiv]
  split
  · unfold orbitArray
    have he : actZ (carryEquiv sys.S) b (x, 0) =
        (actZ sys.S g x, 0) := sp_carry_act_multiple sys g x
    have hadd :
        actZ (carryEquiv sys.S) ((fun j => v j / (m : ℤ)) + b) (x, 0) =
        actZ (carryEquiv sys.S) (fun j => v j / (m : ℤ))
          (actZ (carryEquiv sys.S) b (x, 0)) :=
      sp_act_add (carrySystem sys) _ _ (x, 0)
    rw [hadd, he]
  · rfl

private lemma sp_carry_coeff_measurable {k : ℕ} (sys : CommSystem k)
    (a : Fin k → sys.X → Bit) (ha : ∀ j, Measurable (a j)) (s : ℕ) :
    Measurable (carryCoeff sys.S a s) := by
  unfold carryCoeff
  apply Finset.measurable_fun_sum
  intro j _
  apply Finset.measurable_fun_sum
  intro T _
  by_cases ht : s = (k + 1) * T.card ∨ s = (k + 1) * T.card + 1
  · simp only [if_pos ht]
    exact (ha j).comp (sp_act_measurable sys _)
  · simp only [if_neg ht]
    exact measurable_const

private lemma sp_packed_small {k m : ℕ} (hm : 1 ≤ m)
    (sys : CommSystem k) (a : Fin k → sys.X → Bit)
    (ha : ∀ j, Measurable (a j))
    (v : Lat k)
    (hv : ∀ j, 0 ≤ v j ∧ v j < ((m * (k + 1) : ℕ) : ℤ)) :
    Measurable (fun x => sp_packed_base hm sys a x v) ∧
      ∀ x y : sys.X,
        (∀ (T : Finset (Fin k)) (j : Fin k),
          a j (actZ sys.S (fun i => if i ∈ T then 1 else 0) x) =
          a j (actZ sys.S (fun i => if i ∈ T then 1 else 0) y)) →
        sp_packed_base hm sys a x v = sp_packed_base hm sys a y v := by
  let u : Lat k := fun j => v j / (m : ℤ)
  have hm' : 0 < (m : ℤ) := by omega
  have hu : ∀ j, 0 ≤ u j ∧ u j < ((k + 1 : ℕ) : ℤ) := by
    intro j
    refine ⟨Int.ediv_nonneg (hv j).1 hm'.le, ?_⟩
    apply (Int.ediv_lt_iff_lt_mul hm').mpr
    rw [mul_comm, ← Nat.cast_mul]
    exact (hv j).2
  obtain ⟨r, hr⟩ := sp_carry_small sys u hu
  let s := ∑ j : Fin k, (r j).val
  let P := ∀ j : Fin k, v j % (m : ℤ) =
    ((sp_zero_residue (k := k) hm j).val : ℤ)
  have he : ∀ x : sys.X, sp_packed_base hm sys a x v =
      if P then
        (if r = resVec k s then carryCoeff sys.S a s x else 0)
      else 0 := by
    intro x
    change (if P then
        carryObs sys.S a (actZ (carryEquiv sys.S) u (x, 0)) else 0) = _
    rw [hr]
    rfl
  constructor
  · simp_rw [he]
    by_cases hp : P
    · simp only [if_pos hp]
      by_cases hres : r = resVec k s
      · simp only [if_pos hres]
        exact sp_carry_coeff_measurable sys a ha s
      · simp only [if_neg hres]
        exact measurable_const
    · simp only [if_neg hp]
      exact measurable_const
  · intro x y hxy
    have hc : carryCoeff sys.S a s x = carryCoeff sys.S a s y := by
      unfold carryCoeff
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro T _
      rw [hxy T j]
    rw [he, he, hc]

private lemma sp_packed_reduce {k m : ℕ} (hm : 1 ≤ m)
    (sys : CommSystem k) (a : Fin k → sys.X → Bit)
    (v : Lat k) :
    let d := m * (k + 1)
    let u : Lat k := fun j => v j % (d : ℤ)
    let b : Lat k := fun j => v j / (d : ℤ)
    (∀ j, 0 ≤ u j ∧ u j < (d : ℤ)) ∧
    ∀ x : sys.X, sp_packed_base hm sys a x v =
      sp_packed_base hm sys a (actZ sys.S b x) u := by
  let d := m * (k + 1)
  let u : Lat k := fun j => v j % (d : ℤ)
  let b : Lat k := fun j => v j / (d : ℤ)
  have hd : 0 < d := Nat.mul_pos hm (Nat.succ_pos k)
  have hd' : 0 < (d : ℤ) := by omega
  have he : u + (d : ℤ) • b = v := by
    funext j
    simp only [u, b, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Int.emod_add_mul_ediv _ _
  refine ⟨fun j => ⟨Int.emod_nonneg _ hd'.ne', Int.emod_lt_of_pos _ hd'⟩, ?_⟩
  intro x
  have h := congrFun (sp_packed_equivariant hm sys a b x) u
  change sp_packed_base hm sys a (actZ sys.S b x) u =
    sp_packed_base hm sys a x (u + (d : ℤ) • b) at h
  rw [he] at h
  exact h.symm

private lemma sp_packed_model {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (sys : CommSystem k) (a : Fin k → sys.X → Bit)
    (ha : ∀ j, Measurable (a j)) :
    Measurable (sp_packed_base hm sys a) ∧
    (∀ g x, sp_packed_base hm sys a (actZ sys.S g x) =
      shift (((m * (k + 1) : ℕ) : ℤ) • g) (sp_packed_base hm sys a x)) ∧
    SPReadsFloors (m * (k + 1)) sys a (sp_packed_base hm sys a) := by
  let d := m * (k + 1)
  have hd : 0 < d := Nat.mul_pos hm (Nat.succ_pos k)
  have hd' : (d : ℤ) ≠ 0 := by omega
  refine ⟨?_, sp_packed_equivariant hm sys a, ?_⟩
  · apply measurable_pi_lambda
    intro v
    let u : Lat k := fun j => v j % (d : ℤ)
    let b : Lat k := fun j => v j / (d : ℤ)
    obtain ⟨hu, he⟩ := sp_packed_reduce hm sys a v
    have hsmall := (sp_packed_small hm sys a ha u hu).1
    have he' : (fun x => sp_packed_base hm sys a x v) =
        (fun x => sp_packed_base hm sys a x u) ∘ actZ sys.S b :=
      funext he
    rw [he']
    exact hsmall.comp (sp_act_measurable sys b)
  · intro r s x y hxy
    let v := s + sp_residue_vec r
    let u : Lat k := fun j => v j % (d : ℤ)
    let b : Lat k := fun j => v j / (d : ℤ)
    obtain ⟨hu, he⟩ := sp_packed_reduce hm sys a v
    change sp_packed_base hm sys a x v = sp_packed_base hm sys a y v
    rw [he x, he y]
    apply (sp_packed_small hm sys a ha u hu).2
    intro T j
    let δ : Lat k := fun i => if i ∈ T then 1 else 0
    have he' : (fun i => (s i + sp_read_offset r T i) / (d : ℤ)) =
        δ + b := by
      funext i
      change (s i + (sp_residue_vec r i + (d : ℤ) * δ i)) / (d : ℤ) =
        δ i + (s i + sp_residue_vec r i) / (d : ℤ)
      rw [← add_assoc, Int.add_mul_ediv_left _ _ hd', add_comm]
    have hh := hxy T j
    change a j (actZ sys.S
        (fun i => (s i + sp_read_offset r T i) / (d : ℤ)) x) =
      a j (actZ sys.S
        (fun i => (s i + sp_read_offset r T i) / (d : ℤ)) y) at hh
    rw [he', sp_act_add, sp_act_add] at hh
    exact hh

private abbrev SPTableIndex (k d : ℕ) :=
  SPResidue k d × Finset (Fin k)

private def sp_table_set {k d : ℕ}
    (D : ℕ → Finset (Lat k)) (p : ℕ) (i : SPTableIndex k d) :
    Finset (Lat k) :=
  floorDigitSet d (sp_read_offset i.1 i.2) D p

private def sp_table_entry {k d : ℕ} (sys : CommSystem k)
    (a : Fin k → sys.X → Bit) (D : ℕ → Finset (Lat k)) (p : ℕ)
    (i : SPTableIndex k d) :
    sys.X → sp_table_set D p i → Fin k → Bit :=
  joinObs sys.S (sp_table_set D p i) (fun x j => a j x)

private lemma sp_table_fibers {k d : ℕ} (sys : CommSystem k)
    (a : Fin k → sys.X → Bit) (ha : ∀ j, Measurable (a j))
    (D : ℕ → Finset (Lat k)) (p : ℕ) (i : SPTableIndex k d) :
    ∀ b, MeasurableSet ((sp_table_entry sys a D p i) ⁻¹' {b}) := by
  apply sp_join_fibers sys (fun x j => a j x)
  exact sp_pi_fibers a (fun j b => ha j (measurableSet_singleton b))

private lemma sp_table_determines {k d : ℕ} (sys : CommSystem k)
    (a : Fin k → sys.X → Bit) (W : sys.X → BinField k)
    (hread : SPReadsFloors d sys a W)
    (D : ℕ → Finset (Lat k)) (p : ℕ)
    (z z' : SPResidue k d × sys.X)
    (h :
      (z.1, fun i : SPTableIndex k d => sp_table_entry sys a D p i z.2) =
      (z'.1, fun i : SPTableIndex k d => sp_table_entry sys a D p i z'.2)) :
    restrictField (digitSumSet D p) (sp_sample sys W z) =
      restrictField (digitSumSet D p) (sp_sample sys W z') := by
  rcases z with ⟨r, x⟩
  rcases z' with ⟨r', y⟩
  have hr := congrArg Prod.fst h
  change r = r' at hr
  subst r'
  have ht := congrArg Prod.snd h
  change (fun i : SPTableIndex k d => sp_table_entry sys a D p i x) =
    (fun i : SPTableIndex k d => sp_table_entry sys a D p i y) at ht
  funext s
  apply hread r s.val x y
  intro T j
  let i : SPTableIndex k d := (r, T)
  let v : Lat k := fun l => (s.val l + sp_read_offset r T l) / (d : ℤ)
  have hv : v ∈ sp_table_set D p i := by
    exact Finset.mem_image.mpr ⟨s.val, s.property, rfl⟩
  exact congrFun (congrFun (congrFun ht i) ⟨v, hv⟩) j

private lemma sp_restrict_fibers {k : ℕ} (F : Finset (Lat k)) :
    ∀ b, MeasurableSet ((restrictField F) ⁻¹' {b}) := by
  apply sp_pi_fibers (fun g : F => fun w : BinField k => w g.val)
  intro g b
  exact (measurable_pi_apply g.val) (measurableSet_singleton b)

private lemma sp_tower_entropy_bound {k d : ℕ} (sys : CommSystem k)
    (a : Fin k → sys.X → Bit) (ha : ∀ j, Measurable (a j))
    (W : sys.X → BinField k) (hW : Measurable W)
    (hread : SPReadsFloors d sys a W)
    (μ : Measure (SPResidue k d × sys.X)) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving Prod.snd μ sys.μ)
    (D : ℕ → Finset (Lat k)) (p : ℕ) :
    shannonEntropy (μ.map (sp_sample sys W)) (restrictField (digitSumSet D p)) ≤
      shannonEntropy μ Prod.fst +
        ∑ i : SPTableIndex k d, shannonEntropy sys.μ (sp_table_entry sys a D p i) := by
  classical
  let Y := fun i : SPTableIndex k d => sp_table_entry sys a D p i
  let U := fun x : sys.X => fun i : SPTableIndex k d => Y i x
  let V := fun z : SPResidue k d × sys.X => (z.1, U z.2)
  have hY : ∀ i b, MeasurableSet ((Y i) ⁻¹' {b}) :=
    fun i => sp_table_fibers sys a ha D p i
  have hU : ∀ b, MeasurableSet (U ⁻¹' {b}) := sp_pi_fibers Y hY
  have hU' : ∀ b, MeasurableSet ((U ∘ Prod.snd :
      SPResidue k d × sys.X → _) ⁻¹' {b}) :=
    fun b => measurable_snd (hU b)
  have hfst : ∀ r, MeasurableSet
      ((Prod.fst : SPResidue k d × sys.X → SPResidue k d) ⁻¹' {r}) :=
    fun r => measurable_fst (measurableSet_singleton r)
  have hV : ∀ b, MeasurableSet (V ⁻¹' {b}) :=
    sp_pair_fibers _ _ hfst hU'
  have hmp : MeasurePreserving (sp_sample sys W) μ (μ.map (sp_sample sys W)) :=
    ⟨sp_sample_measurable sys W hW, rfl⟩
  rw [← shannonEntropy_comp_measurePreserving hmp _
    (sp_restrict_fibers (digitSumSet D p))]
  calc
    _ ≤ shannonEntropy μ V :=
      sp_entropy_factor μ V _ hV (sp_table_determines sys a W hread D p)
    _ ≤ shannonEntropy μ Prod.fst + shannonEntropy μ (U ∘ Prod.snd) :=
      shannonEntropy_pair_le_add μ _ _ hfst hU'
    _ = shannonEntropy μ Prod.fst + shannonEntropy sys.μ U := by
      rw [shannonEntropy_comp_measurePreserving hμ U hU]
    _ ≤ _ := by
      apply add_le_add_right
      exact sp_pi_entropy_le sys.μ Y (fun _ _ _ => 0) hY

private lemma sp_tower_sparse {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (sys : CommSystem k)
    (a : Fin k → sys.X → Bit) (ha : ∀ j, Measurable (a j))
    (hz : SPFloorZero sys (fun x j => a j x))
    (W : sys.X → BinField k) (hW : Measurable W)
    (hread : SPReadsFloors d sys a W)
    (μ : Measure (SPResidue k d × sys.X)) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving Prod.snd μ sys.μ)
    (hstat : IsStationary k (μ.map (sp_sample sys W))) :
    SparseDigitZeroEntropy k (μ.map (sp_sample sys W)) := by
  letI : IsProbabilityMeasure (μ.map (sp_sample sys W)) := hstat.1
  intro D hD
  have ht : ∀ i : SPTableIndex k d,
      Tendsto (fun p : ℕ =>
        shannonEntropy sys.μ (sp_table_entry sys a D p i) /
          ((digitSumSet D p).card : ℝ)) atTop (𝓝 0) := by
    intro i
    exact hz d hd (sp_read_offset i.1 i.2) D hD
  have hs : Tendsto (fun p : ℕ =>
      ∑ i : SPTableIndex k d,
        shannonEntropy sys.μ (sp_table_entry sys a D p i) /
          ((digitSumSet D p).card : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => ht i)
  have hc : Tendsto (fun p : ℕ =>
      shannonEntropy μ Prod.fst / ((digitSumSet D p).card : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (sp_digits_card_tendsto hk hD)
  have hu : Tendsto (fun p : ℕ =>
      shannonEntropy μ Prod.fst / ((digitSumSet D p).card : ℝ) +
        ∑ i : SPTableIndex k d,
          shannonEntropy sys.μ (sp_table_entry sys a D p i) /
            ((digitSumSet D p).card : ℝ)) atTop (𝓝 0) := by
    simpa using hc.add hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := (0 : ℝ))) hu
  · intro p
    exact div_nonneg (shannonEntropy_nonneg _ _) (by positivity)
  · intro p
    dsimp only
    rw [← Finset.sum_div, ← add_div]
    exact div_le_div_of_nonneg_right
      (sp_tower_entropy_bound sys a ha W hW hread μ hμ D p) (by positivity)

/-- Encoding a sparse zero-entropy joint sign witness into a single ergodic binary field
(optionally supported on a single random translate of `m ℤ^k`, Section 3.2 & Theorem 4.1). -/
theorem exists_sparse_binary_field_witness {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hmax : MaximalInequalityL2) (hdec : ErgodicDecomposition k)
    (hfail : ¬ Pk k) :
    ∃ ν : Measure (BinField k),
      IsErgodicShift k ν ∧
      ZeroLatticeEntropy k ν ∧
      SparseDigitZeroEntropy k ν ∧
      SupportedOnSublattice k m ν ∧
      ¬ ConvergesAE ν (simplexAvg k) := by
  obtain ⟨sys, a, ha, herg, hfa, hz⟩ :=
    exists_sparse_sign_witness hk hmax hdec hfail
  let d := m * (k + 1)
  have hd : 1 ≤ d := Nat.mul_pos hm (Nat.succ_pos k)
  let W := sp_packed_base hm sys a
  obtain ⟨hW, heq, hread⟩ := sp_packed_model hk hm sys a ha
  obtain ⟨μ, hprob, hμ, hzero, hstat⟩ :=
    sp_tower_measure hd sys W hW heq
  letI : IsProbabilityMeasure μ := hprob
  have he : IsErgodicShift k (μ.map (sp_sample sys W)) :=
    sp_tower_ergodic sys W hW heq herg μ hμ hstat
  have hs : SparseDigitZeroEntropy k (μ.map (sp_sample sys W)) :=
    sp_tower_sparse hk hd sys a ha hz W hW hread μ hμ hstat
  have hl : ZeroLatticeEntropy k (μ.map (sp_sample sys W)) :=
    zeroLatticeEntropy_of_sparseDigitZeroEntropy hk hstat hs
  have hsup : SupportedOnSublattice k m (μ.map (sp_sample sys W)) :=
    sp_packed_support hm sys a hW μ
  have hf : ¬ ConvergesAE (μ.map (sp_sample sys W)) (simplexAvg k) :=
    sp_tower_failure hd sys W hW μ hzero (sp_packed_base_failure hk hm sys a hfa)
  exact ⟨μ.map (sp_sample sys W), he, hl, hs, hsup, hf⟩

end SimplexParity
end
