-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.PoissonTorus
public import Simplex.ThinProj
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory Finset BigOperators
namespace SimplexParity

private abbrev Tor := AddCircle (1 : ℝ)

private def circleMap : ℝ →+ Tor :=
  QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))

private theorem circleMap_continuous : Continuous circleMap := by
  exact continuous_quot_mk

private theorem circleMap_rep (z : Tor) :
    ∃ x : ℝ, (0 ≤ x ∧ x < 1) ∧ circleMap x = z := by
  have hsurj : Function.Surjective circleMap := by
    intro w
    exact Quotient.exists_rep w
  obtain ⟨x, rfl⟩ := hsurj z
  have hp : circleMap 1 = 0 := by
    change ((1 : ℝ) : AddCircle (1 : ℝ)) = 0
    exact AddCircle.coe_period _
  have hi : circleMap (⌊x⌋ : ℝ) = 0 := by
    simpa only [zsmul_eq_mul, mul_one, hp, smul_zero] using
      (map_zsmul circleMap ⌊x⌋ (1 : ℝ))
  refine ⟨Int.fract x, ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, ?_⟩
  rw [Int.fract, map_sub, hi, sub_zero]

private def circleLift (z : Tor) : ℝ :=
  Classical.choose (circleMap_rep z)

private theorem circleLift_bounds (z : Tor) :
    0 ≤ circleLift z ∧ circleLift z < 1 :=
  (Classical.choose_spec (circleMap_rep z)).1

private theorem circleMap_circleLift (z : Tor) :
    circleMap (circleLift z) = z :=
  (Classical.choose_spec (circleMap_rep z)).2

private theorem circleMap_pow_mul (n : ℤ) (s : ℕ) (x : ℝ) :
    circleMap ((n : ℝ) ^ s * x) = (n ^ s : ℤ) • circleMap x := by
  rw [← map_zsmul, zsmul_eq_mul, Int.cast_pow]

private theorem circle_character_flip (m : ℤ) (hm : m ≠ 0) :
    ∃ u : Tor, ∀ z : Tor,
      AddCircle.fourier (T := (1 : ℝ)) (1 : ℤ) (z + m • u) =
        -AddCircle.fourier (T := (1 : ℝ)) (1 : ℤ) z := by
  have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  refine ⟨circleMap ((1 / 2 : ℝ) / (m : ℝ)), ?_⟩
  intro z
  rw [← map_zsmul, zsmul_eq_mul, mul_comm (m : ℝ), div_mul_cancel₀ _ hm']
  obtain ⟨x, _, rfl⟩ := circleMap_rep z
  rw [← map_add]
  change AddCircle.fourier (T := (1 : ℝ)) (1 : ℤ)
      ((↑(x + 1 / 2 : ℝ)) : Tor) =
    -AddCircle.fourier (T := (1 : ℝ)) (1 : ℤ) ((↑x) : Tor)
  rw [AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply]
  rw [← neg_one_mul, ← Complex.exp_pi_mul_I, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem dropCoord_add {k : ℕ} (i : Fin k) (g h : Lat k) :
    dropCoord i (g + h) = dropCoord i g + dropCoord i h := by
  funext j
  by_cases hj : j = i <;> simp [dropCoord, hj]

private theorem dropCoord_zero {k : ℕ} (i : Fin k) :
    dropCoord i 0 = 0 := by
  funext j
  simp [dropCoord]

private theorem dropCoord_injective_on_column {k : ℕ} (i : Fin k)
    {g h : Lat k} (hcol : dropCoord i g = dropCoord i h)
    (hi : g i = h i) : g = h := by
  funext j
  by_cases hj : j = i
  · subst j
    exact hi
  · simpa [dropCoord, hj] using congrFun hcol j

private abbrev Table (k d : ℕ) := Lat k → Fin d → Tor

private def lowerEval {k d : ℕ} (i : Fin k) (t : Table k d) (g : Lat k) : Tor :=
  ∑ s : Fin d, ((g i) ^ s.1 : ℤ) • t (dropCoord i g) s

private theorem tor_zsmul_continuous {Y : Type} [TopologicalSpace Y]
    (n : ℤ) {f : Y → Tor} (hf : Continuous f) :
    Continuous (fun x => n • f x) := by
  induction n using Int.induction_on with
  | zero =>
      simp only [zero_smul]
      exact continuous_const
  | succ n ih =>
      simp only [add_smul, one_smul]
      exact ih.add hf
  | pred n ih =>
      simp only [sub_smul, one_smul]
      exact ih.sub hf

private theorem lowerEval_continuous {k d : ℕ} (i : Fin k) :
    Continuous (lowerEval (d := d) i) := by
  apply continuous_pi
  intro g
  unfold lowerEval
  apply continuous_finsetSum
  intro s _
  exact tor_zsmul_continuous _
    ((continuous_apply s).comp (continuous_apply (dropCoord i g)))

private def lowerGroup {k : ℕ} (d : ℕ) (i : Fin k) :
    AddSubgroup (Lat k → Tor) where
  carrier := Set.range (lowerEval (d := d) i)
  zero_mem' := by
    refine ⟨0, ?_⟩
    funext g
    simp [lowerEval]
  add_mem' := by
    rintro _ _ ⟨t, rfl⟩ ⟨v, rfl⟩
    refine ⟨t + v, ?_⟩
    funext g
    simp [lowerEval, smul_add, Finset.sum_add_distrib]
  neg_mem' := by
    rintro _ ⟨t, rfl⟩
    refine ⟨-t, ?_⟩
    funext g
    simp [lowerEval, Finset.sum_neg_distrib]

private abbrev Fibre {k : ℕ} (d : ℕ) (i : Fin k) :=
  ↥(lowerGroup d i)

private instance latCountable (k : ℕ) : Countable (Lat k) := by
  first
  | infer_instance
  | apply Function.Injective.countable (f := fun g : Lat k => List.ofFn g)
    intro g h he
    funext j
    simpa [j.isLt] using congrArg (fun l : List ℤ => l[j.1]?) he

private instance fibreSecondCountable {k d : ℕ} {i : Fin k} :
    SecondCountableTopology (Fibre d i) := by
  have hsub {J : Type} [Countable J] (s : Set (J → Tor)) :
      SecondCountableTopology ↥s := by
    infer_instance
  exact hsub (J := Lat k) (lowerGroup d i : Set (Lat k → Tor))

private instance fibreCompact {k d : ℕ} {i : Fin k} :
    CompactSpace (Fibre d i) := by
  apply isCompact_iff_compactSpace.mp
  exact isCompact_range (lowerEval_continuous (d := d) i)

private def fibreCoeffs {k d : ℕ} {i : Fin k} (p : Fibre d i) :
    Table k d :=
  Classical.choose (show ∃ t : Table k d,
    lowerEval i t = (p : Lat k → Tor) from p.property)

private theorem fibreCoeffs_spec {k d : ℕ} {i : Fin k} (p : Fibre d i) :
    lowerEval i (fibreCoeffs p) = (p : Lat k → Tor) :=
  Classical.choose_spec (show ∃ t : Table k d,
    lowerEval i t = (p : Lat k → Tor) from p.property)

private theorem short_column_translation {k d : ℕ} (i : Fin k)
    (F : Finset (Lat k)) (y : Lat k)
    (hcard : (F.filter (fun g => dropCoord i g = y)).card ≤ d)
    (g₀ : Lat k) (hg₀ : g₀ ∈ F) (hy₀ : dropCoord i g₀ = y)
    (u : Tor) :
    ∃ p : Fibre d i, ∀ g ∈ F,
      (p : Lat k → Tor) g = if g = g₀ then u else 0 := by
  classical
  let A := F.filter (fun g => dropCoord i g = y)
  let e : Fin A.card ≃ ↥A :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let n : Fin A.card → ℤ := fun r => (e r).1 i
  have hn : Function.Injective n := by
    intro r s hrs
    apply e.injective
    apply Subtype.ext
    have hr : dropCoord i (e r).1 = y :=
      (Finset.mem_filter.mp (e r).2).2
    have hs : dropCoord i (e s).1 = y :=
      (Finset.mem_filter.mp (e s).2).2
    exact dropCoord_injective_on_column i (hr.trans hs.symm) hrs
  let w : Fin A.card → Tor :=
    fun r => if (e r).1 = g₀ then u else 0
  obtain ⟨v, hv⟩ := vandermonde_torus_surjective
    (d := d) (l := A.card) hcard n hn w
  let t : Table k d := fun z => if z = y then v else 0
  refine ⟨⟨lowerEval i t, ⟨t, rfl⟩⟩, ?_⟩
  intro g hg
  change lowerEval i t g = _
  by_cases hgy : dropCoord i g = y
  · have hA : g ∈ A := Finset.mem_filter.mpr ⟨hg, hgy⟩
    obtain ⟨r, hr⟩ := e.surjective ⟨g, hA⟩
    have h := congrFun hv r
    simpa [lowerEval, t, hgy, n, w, hr] using h
  · have hne : g ≠ g₀ := by
      intro he
      exact hgy (he.symm ▸ hy₀)
    simp [lowerEval, t, hgy, hne]

private theorem short_column_sum {k d : ℕ} (i : Fin k)
    (F : Finset (Lat k)) (c : Lat k → ℤ)
    (y : Lat k)
    (hcard : (F.filter (fun g => dropCoord i g = y)).card ≤ d)
    (g₀ : Lat k) (hg₀ : g₀ ∈ F) (hy₀ : dropCoord i g₀ = y)
    (u : Tor) :
    ∃ p : Fibre d i,
      (∑ g ∈ F, c g • (p : Lat k → Tor) g) = c g₀ • u := by
  classical
  obtain ⟨p, hp⟩ :=
    short_column_translation (d := d) i F y hcard g₀ hg₀ hy₀ u
  refine ⟨p, ?_⟩
  rw [Finset.sum_eq_single_of_mem g₀ hg₀]
  · rw [hp g₀ hg₀, if_pos rfl]
  · intro g hg hne
    rw [hp g hg, if_neg hne, smul_zero]

private def binTerm (m : ℤ) (a : ℕ) (z : Tor) (s : ℕ) : Tor :=
  (m ^ (a - s) * (a.choose s : ℤ)) • z

private theorem binTerm_sum {d : ℕ} (n m : ℤ) (a : ℕ) (ha : a ≤ d)
    (z : Tor) :
    (∑ s : Fin d, (n ^ s.1 : ℤ) • binTerm m a z s.1) +
      (if a = d then (n ^ d : ℤ) • z else 0) =
    ((n + m) ^ a : ℤ) • z := by
  let f : ℕ → Tor := fun s => (n ^ s : ℤ) • binTerm m a z s
  have h₁ : ((n + m) ^ a : ℤ) • z =
      ∑ s ∈ Finset.range (a + 1), f s := by
    rw [add_pow, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro s _
    simp only [f, binTerm, mul_smul, mul_assoc]
  have h₂ : (∑ s ∈ Finset.range (a + 1), f s) =
      ∑ s ∈ Finset.range (d + 1), f s := by
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ ha))
    intro s _ hs
    have hlt : a < s := by
      have h := mt Finset.mem_range.mpr hs
      omega
    simp [f, binTerm, Nat.choose_eq_zero_of_lt hlt]
  have h₃ : f d = if a = d then (n ^ d : ℤ) • z else 0 := by
    by_cases he : a = d
    · subst a
      simp [f, binTerm]
    · have hlt : a < d := lt_of_le_of_ne ha he
      simp [f, binTerm, he, Nat.choose_eq_zero_of_lt hlt]
  rw [h₁, h₂, Finset.sum_range_succ, h₃]
  rw [← Fin.sum_univ_eq_sum_range]

private theorem translated_polynomial {d : ℕ} (n m : ℤ)
    (v : Fin d → Tor) (z : Tor) :
    (∑ s : Fin d, (n ^ s.1 : ℤ) •
      ((∑ r : Fin d, binTerm m r.1 (v r) s.1) + binTerm m d z s.1)) =
      (∑ r : Fin d, ((n + m) ^ r.1 : ℤ) • v r) +
        ((n + m) ^ d : ℤ) • z - (n ^ d : ℤ) • z := by
  simp only [smul_add, Finset.smul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  have hlower :
      (∑ r : Fin d, ∑ s : Fin d,
        (n ^ s.1 : ℤ) • binTerm m r.1 (v r) s.1) =
      ∑ r : Fin d, ((n + m) ^ r.1 : ℤ) • v r := by
    apply Finset.sum_congr rfl
    intro r _
    have h := binTerm_sum (d := d) n m r.1 r.isLt.le (v r)
    rw [if_neg r.isLt.ne, add_zero] at h
    exact h
  have htop := binTerm_sum (d := d) n m d le_rfl z
  rw [if_pos rfl] at htop
  rw [hlower]
  apply eq_sub_iff_add_eq.mpr
  rw [add_assoc, htop]

private def kernel (z : Tor) : ℝ :=
  1 / (5 - 4 * (AddCircle.fourier (T := (1 : ℝ)) (1 : ℤ) z).re)

private theorem kernel_denom (z : Tor) :
    1 ≤ 5 - 4 * (AddCircle.fourier (T := (1 : ℝ)) (1 : ℤ) z).re := by
  have hn : ‖AddCircle.fourier (T := (1 : ℝ)) (1 : ℤ) z‖ = 1 := by
    obtain ⟨x, _, rfl⟩ := circleMap_rep z
    change ‖AddCircle.fourier (T := (1 : ℝ)) (1 : ℤ) ((↑x) : Tor)‖ = 1
    rw [AddCircle.fourier_coe_apply, Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]
  have h := Complex.re_le_norm
    (AddCircle.fourier (T := (1 : ℝ)) (1 : ℤ) z)
  rw [hn] at h
  linarith

private theorem kernel_continuous : Continuous kernel := by
  unfold kernel
  apply Continuous.div continuous_const
  · exact continuous_const.sub
      (continuous_const.mul
        (Complex.continuous_re.comp
          (AddCircle.fourier (T := (1 : ℝ)) (1 : ℤ)).continuous))
  · intro z
    have h := kernel_denom z
    linarith

private theorem kernel_bound (z : Tor) : |kernel z| ≤ 1 := by
  have h := kernel_denom z
  have hp : 0 < 5 - 4 *
      (AddCircle.fourier (T := (1 : ℝ)) (1 : ℤ) z).re := by
    linarith
  unfold kernel
  rw [abs_of_pos (div_pos one_pos hp)]
  exact (div_le_iff₀ hp).mpr (by simpa using h)

private abbrev SkewSpace (X : Type) {k : ℕ} (d : ℕ) (i : Fin k) :=
  (X × Tor) × Fibre d i

private def leading {k : ℕ} (d : ℕ) (i : Fin k)
    (b : Lat k →+ Tor) (θ : Tor) (g : Lat k) : Tor :=
  ((g i) ^ d : ℤ) • circleMap (kernel (θ + b (dropCoord i g)))

private def fieldValue {X : Type} {k d : ℕ} {i : Fin k}
    (b : Lat k →+ Tor) (z : SkewSpace X d i) (g : Lat k) : Tor :=
  (z.2 : Lat k → Tor) g + leading d i b z.1.2 g

private theorem leading_continuous {k : ℕ} (d : ℕ) (i : Fin k)
    (b : Lat k →+ Tor) (g : Lat k) :
    Continuous (fun θ : Tor => leading d i b θ g) := by
  unfold leading
  exact tor_zsmul_continuous _ (circleMap_continuous.comp
    (kernel_continuous.comp (continuous_id.add continuous_const)))

private theorem fieldValue_continuous {X : Type} [TopologicalSpace X]
    {k d : ℕ} {i : Fin k} (b : Lat k →+ Tor) (g : Lat k) :
    Continuous (fun z : SkewSpace X d i => fieldValue b z g) := by
  unfold fieldValue
  exact ((continuous_apply g).comp
    (continuous_subtype_val.comp continuous_snd)).add
      ((leading_continuous d i b g).comp
        (continuous_snd.comp continuous_fst))

private theorem fieldValue_ext {X : Type} {k d : ℕ} {i : Fin k}
    (b : Lat k →+ Tor) {z w : SkewSpace X d i}
    (hx : z.1.1 = w.1.1) (hθ : z.1.2 = w.1.2)
    (hf : ∀ g, fieldValue b z g = fieldValue b w g) :
    z = w := by
  refine Prod.ext (Prod.ext hx hθ) (Subtype.ext ?_)
  funext g
  have h := hf g
  unfold fieldValue at h
  rw [hθ] at h
  exact add_right_cancel h

private theorem translated_mem {X : Type} {k d : ℕ} {i : Fin k}
    (b : Lat k →+ Tor) (a : Lat k) (z : SkewSpace X d i) :
    (fun g => fieldValue b z (g + a) -
      leading d i b (z.1.2 + b (dropCoord i a)) g) ∈ lowerGroup d i := by
  let t := fibreCoeffs z.2
  let v : Table k d := fun y s =>
    (∑ r : Fin d, binTerm (a i) r.1
      (t (y + dropCoord i a) r) s.1) +
    binTerm (a i) d
      (circleMap (kernel (z.1.2 + b (y + dropCoord i a)))) s.1
  refine ⟨v, ?_⟩
  funext g
  have hθ : z.1.2 + b (dropCoord i a) + b (dropCoord i g) =
      z.1.2 + b (dropCoord i g + dropCoord i a) := by
    rw [map_add]
    ac_rfl
  have ht : lowerEval i t = (z.2 : Lat k → Tor) := fibreCoeffs_spec z.2
  unfold fieldValue leading
  rw [← ht]
  unfold lowerEval
  rw [dropCoord_add, Pi.add_apply, hθ]
  exact translated_polynomial (g i) (a i)
    (t (dropCoord i g + dropCoord i a))
    (circleMap (kernel (z.1.2 + b (dropCoord i g + dropCoord i a))))

private def transport {X : Type} [TopologicalSpace X]
    {k d : ℕ} {i : Fin k} (b : Lat k →+ Tor)
    (a : Lat k) (A : X ≃ₜ X) (z : SkewSpace X d i) :
    SkewSpace X d i :=
  ((A z.1.1, z.1.2 + b (dropCoord i a)),
    ⟨fun g => fieldValue b z (g + a) -
      leading d i b (z.1.2 + b (dropCoord i a)) g,
      translated_mem b a z⟩)

private theorem transport_field {X : Type} [TopologicalSpace X]
    {k d : ℕ} {i : Fin k} (b : Lat k →+ Tor)
    (a : Lat k) (A : X ≃ₜ X) (z : SkewSpace X d i) (g : Lat k) :
    fieldValue b (transport b a A z) g = fieldValue b z (g + a) := by
  change fieldValue b z (g + a) -
      leading d i b (z.1.2 + b (dropCoord i a)) g +
      leading d i b (z.1.2 + b (dropCoord i a)) g = _
  exact sub_add_cancel _ _

private theorem transport_continuous {X : Type} [TopologicalSpace X]
    {k d : ℕ} {i : Fin k} (b : Lat k →+ Tor)
    (a : Lat k) (A : X ≃ₜ X) :
    Continuous (transport (d := d) (i := i) b a A) := by
  have hθ : Continuous (fun z : SkewSpace X d i =>
      z.1.2 + b (dropCoord i a)) :=
    (continuous_snd.comp continuous_fst).add continuous_const
  unfold transport
  refine Continuous.prodMk
    (Continuous.prodMk
      (A.continuous.comp (continuous_fst.comp continuous_fst)) hθ)
    (Continuous.subtype_mk ?_ _)
  apply continuous_pi
  intro g
  exact (fieldValue_continuous b (g + a)).sub
    ((leading_continuous d i b g).comp hθ)

private theorem transport_left {X : Type} [TopologicalSpace X]
    {k d : ℕ} {i : Fin k} (b : Lat k →+ Tor)
    (a : Lat k) (A : X ≃ₜ X) (z : SkewSpace X d i) :
    transport b (-a) A.symm (transport b a A z) = z := by
  apply fieldValue_ext b
  · exact A.symm_apply_apply _
  · change z.1.2 + b (dropCoord i a) + b (dropCoord i (-a)) = _
    rw [add_assoc, ← map_add, ← dropCoord_add, add_neg_cancel,
      dropCoord_zero, map_zero, add_zero]
  · intro g
    rw [transport_field, transport_field, add_assoc, neg_add_cancel, add_zero]

private def skewHomeo {X : Type} [TopologicalSpace X]
    {k : ℕ} (d : ℕ) (i : Fin k) (b : Lat k →+ Tor)
    (a : Lat k) (A : X ≃ₜ X) :
    SkewSpace X d i ≃ₜ SkewSpace X d i where
  toFun := transport b a A
  invFun := transport b (-a) A.symm
  left_inv := transport_left b a A
  right_inv := by
    intro z
    simpa using transport_left b (-a) A.symm z
  continuous_toFun := transport_continuous b a A
  continuous_invFun := transport_continuous b (-a) A.symm

private def skewGenerators {X : Type} [TopologicalSpace X]
    {k : ℕ} (d : ℕ) (i : Fin k) (b : Lat k →+ Tor)
    (S : Fin k → X ≃ₜ X) (j : Fin k) :
    SkewSpace X d i ≃ₜ SkewSpace X d i :=
  skewHomeo d i b (basisVec j) (S j)

private theorem skewGenerators_field {X : Type} [TopologicalSpace X]
    {k d : ℕ} {i : Fin k} (b : Lat k →+ Tor)
    (S : Fin k → X ≃ₜ X) (j : Fin k) (z : SkewSpace X d i) (g : Lat k) :
    fieldValue b (skewGenerators d i b S j z) g =
      fieldValue b z (g + basisVec j) :=
  transport_field b (basisVec j) (S j) z g

private theorem skewGenerators_comm {X : Type} [TopologicalSpace X]
    {k d : ℕ} {i : Fin k} (b : Lat k →+ Tor)
    (S : Fin k → X ≃ₜ X)
    (hcomm : ∀ j₁ j₂ x, S j₁ (S j₂ x) = S j₂ (S j₁ x))
    (j₁ j₂ : Fin k) (z : SkewSpace X d i) :
    skewGenerators d i b S j₁ (skewGenerators d i b S j₂ z) =
      skewGenerators d i b S j₂ (skewGenerators d i b S j₁ z) := by
  apply fieldValue_ext b
  · exact hcomm j₁ j₂ z.1.1
  · change z.1.2 + b (dropCoord i (basisVec j₂)) +
        b (dropCoord i (basisVec j₁)) =
      z.1.2 + b (dropCoord i (basisVec j₁)) +
        b (dropCoord i (basisVec j₂))
    ac_rfl
  · intro g
    rw [skewGenerators_field, skewGenerators_field,
      skewGenerators_field, skewGenerators_field]
    rw [add_right_comm g (basisVec j₁) (basisVec j₂)]

private theorem actZ_field {Y : Type} [MeasurableSpace Y] {k : ℕ}
    (S : Fin k → Y ≃ᵐ Y) (v : Y → Lat k → Tor)
    (hv : ∀ j z g, v (S j z) g = v z (g + basisVec j))
    (g : Lat k) (z : Y) :
    v (actZ S g z) 0 = v z g := by
  have powers (j : Fin k) (n : ℤ) :
      ∀ (x : Y) (u : Lat k),
        v (((S j : Equiv.Perm Y) ^ n) x) u =
          v x (u + n • basisVec j) := by
    let a : Equiv.Perm Y := S j
    let e := basisVec j
    have step (m : ℤ) (x : Y) (u : Lat k) :
        v ((a ^ (m + 1)) x) u = v ((a ^ m) x) (u + e) := by
      rw [add_comm m 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact hv j _ _
    change ∀ x u, v ((a ^ n) x) u = v x (u + n • e)
    induction n using Int.induction_on with
    | zero =>
        intro x u
        simp
    | succ n ih =>
        intro x u
        rw [step, ih, add_smul, one_smul]
        rw [add_right_comm u e, add_assoc]
    | pred n ih =>
        intro x u
        have h := step (-(n : ℤ) - 1) x (u - e)
        rw [sub_add_cancel, sub_add_cancel, ih] at h
        rw [← h, sub_smul, one_smul]
        simp only [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have aux (l : List (Fin k)) (hl : l.Nodup) (x : Y) (u : Lat k) :
      v (l.foldl (fun y j => (S j : Equiv.Perm Y) ^ (g j) <| y) x) u =
        v x (fun r => u r + if r ∈ l then g r else 0) := by
    induction l generalizing x u with
    | nil =>
        simp
    | cons j l ih =>
        obtain ⟨hj, hl⟩ := List.nodup_cons.mp hl
        rw [List.foldl_cons, ih hl, powers]
        congr 1
        funext r
        by_cases hr : r = j
        · subst r
          simp [basisVec, hj]
        · simp [basisVec, hr]
  unfold actZ
  rw [aux (List.finRange k) (List.nodup_finRange k)]
  simp

private theorem field_orbit {X : Type} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {k d : ℕ} {i : Fin k}
    (b : Lat k →+ Tor) (S : Fin k → X ≃ₜ X)
    (z : SkewSpace X d i) (g : Lat k) :
    fieldValue b
      (actZ (fun j => (skewGenerators d i b S j).toMeasurableEquiv) g z) 0 =
    fieldValue b z g := by
  apply actZ_field
  intro j x u
  exact skewGenerators_field b S j x u

private theorem field_polynomial {X : Type} {k d : ℕ} {i : Fin k}
    (b : Lat k →+ Tor) (z : SkewSpace X d i) (g : Lat k) :
    fieldValue b z g =
      (((g i : ℝ) ^ d * kernel (z.1.2 + b (dropCoord i g)) +
        ∑ s : Fin d, (g i : ℝ) ^ s.1 *
          circleLift (fibreCoeffs z.2 (dropCoord i g) s) : ℝ) : Tor) := by
  change fieldValue b z g = circleMap _
  unfold fieldValue
  rw [← fibreCoeffs_spec z.2]
  simp only [lowerEval, leading, map_add, map_sum, circleMap_pow_mul,
    circleMap_circleLift]
  exact add_comm _ _

private theorem field_translate {X : Type} {k d : ℕ} {i : Fin k}
    (b : Lat k →+ Tor) (z : SkewSpace X d i)
    (p : Fibre d i) (g : Lat k) :
    fieldValue b (z.1, z.2 + p) g =
      fieldValue b z g + (p : Lat k → Tor) g := by
  change (z.2 : Lat k → Tor) g + (p : Lat k → Tor) g +
      leading d i b z.1.2 g =
    (z.2 : Lat k → Tor) g + leading d i b z.1.2 g +
      (p : Lat k → Tor) g
  exact add_right_comm _ _ _

private theorem column_integral_zero {X : Type} [MeasurableSpace X]
    {k d : ℕ} {i : Fin k} (b : Lat k →+ Tor)
    (μ : Measure (SkewSpace X d i))
    (htrans : ∀ (p : Fibre d i) (H : SkewSpace X d i → ℂ),
      (∫ z, H (z.1, z.2 + p) ∂μ) = ∫ z, H z ∂μ)
    (F : Finset (Lat k)) (c : Lat k → ℤ) (φ : X → ℂ)
    (hF : ∃ y : Lat k,
      1 ≤ (F.filter (fun g => dropCoord i g = y)).card ∧
      (F.filter (fun g => dropCoord i g = y)).card ≤ d ∧
      ∃ g ∈ F, dropCoord i g = y ∧ c g ≠ 0) :
    (∫ z, φ z.1.1 *
      AddCircle.fourier (T := (1 : ℝ)) (1 : ℤ)
        (∑ g ∈ F, c g • fieldValue b z g) ∂μ) = 0 := by
  classical
  obtain ⟨y, _, hcard, g₀, hg₀, hy₀, hc₀⟩ := hF
  obtain ⟨u, hu⟩ := circle_character_flip (c g₀) hc₀
  obtain ⟨p, hp⟩ :=
    short_column_sum (d := d) i F c y hcard g₀ hg₀ hy₀ u
  let H : SkewSpace X d i → ℂ := fun z =>
    φ z.1.1 * AddCircle.fourier (T := (1 : ℝ)) (1 : ℤ)
      (∑ g ∈ F, c g • fieldValue b z g)
  have hH (z : SkewSpace X d i) : H (z.1, z.2 + p) = -H z := by
    have hsum :
        (∑ g ∈ F, c g • fieldValue b (z.1, z.2 + p) g) =
        (∑ g ∈ F, c g • fieldValue b z g) + c g₀ • u := by
      simp only [field_translate, smul_add, Finset.sum_add_distrib, hp]
    dsimp only [H]
    rw [hsum, hu, mul_neg]
  have hinv := htrans p H
  rw [show (fun z : SkewSpace X d i => H (z.1, z.2 + p)) =
      (fun z => -H z) from funext hH, integral_neg] at hinv
  change (∫ z, H z ∂μ) = 0
  have hzero : (2 : ℂ) * (∫ z, H z ∂μ) = 0 := by
    rw [two_mul]
    calc
      _ = (∫ z, H z ∂μ) + -(∫ z, H z ∂μ) :=
        congrArg (fun x : ℂ => (∫ z, H z ∂μ) + x) hinv.symm
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)

open MeasureTheory.Measure in
private theorem compact_affine_law (G : Type)
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] :
    ∃ ρ : Measure G, IsProbabilityMeasure ρ ∧
      (∀ U : Set G, IsOpen U → U.Nonempty → 0 < ρ U) ∧
      (∀ f : G → G, Continuous f → Function.Surjective f →
        (∀ p q, f (p + q) + f 0 = f p + f q) →
        MeasurePreserving f ρ ρ) := by
  let K : TopologicalSpace.PositiveCompacts G :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let ρ : Measure G := Measure.addHaarMeasure K
  haveI hρ : IsProbabilityMeasure ρ := by
    constructor
    change Measure.addHaarMeasure K (K : Set G) = 1
    exact Measure.addHaarMeasure_self
  have hshift (a : G) : MeasurePreserving (fun x : G => a + x) ρ ρ := by
    exact measurePreserving_add_left ρ a
  refine ⟨ρ, hρ, ?_, ?_⟩
  · intro U hU hne
    exact hU.measure_pos ρ hne
  · intro f hf hsurj haff
    refine ⟨hf.measurable, ?_⟩
    ext E hE
    rw [Measure.map_apply hf.measurable hE]
    let D : Set (G × G) := (fun z => z.1 + f z.2) ⁻¹' E
    have hD : MeasurableSet D :=
      (continuous_fst.add (hf.comp continuous_snd)).measurable hE
    have hleft (a : G) :
        ρ (Prod.mk a ⁻¹' D) = ρ (f ⁻¹' E) := by
      obtain ⟨b, hb⟩ := hsurj (a + f 0)
      have hfb (x : G) : f (b + x) = a + f x := by
        have h := haff b x
        rw [hb] at h
        apply add_right_cancel (b := f 0)
        rw [h]
        ac_rfl
      have he : Prod.mk a ⁻¹' D =
          (fun x : G => b + x) ⁻¹' (f ⁻¹' E) := by
        ext x
        change a + f x ∈ E ↔ f (b + x) ∈ E
        rw [hfb]
      rw [he]
      exact (hshift b).measure_preimage
        (hf.measurable hE).nullMeasurableSet
    have hright (b : G) :
        ρ ((fun a : G => (a, b)) ⁻¹' D) = ρ E := by
      have he : (fun a : G => (a, b)) ⁻¹' D =
          (fun a : G => f b + a) ⁻¹' E := by
        ext a
        change a + f b ∈ E ↔ f b + a ∈ E
        rw [add_comm]
      rw [he]
      exact (hshift (f b)).measure_preimage hE.nullMeasurableSet
    calc
      ρ (f ⁻¹' E) = (ρ.prod ρ) D := by
        rw [Measure.prod_apply hD]
        simp only [hleft, lintegral_const, measure_univ, mul_one]
      _ = ρ E := by
        rw [Measure.prod_apply_symm hD]
        simp only [hright, lintegral_const, measure_univ, mul_one]

private theorem triangular_measure_preserving
    {B G : Type} [MeasurableSpace B] [MeasurableSpace G]
    {μ : Measure B} {ρ : Measure G}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (R : B → B) (hR : MeasurePreserving R μ μ)
    (V : B × G → B × G) (hV : Measurable V)
    (hfst : ∀ x p, (V (x, p)).1 = R x)
    (hfib : ∀ x, MeasurePreserving (fun p => (V (x, p)).2) ρ ρ) :
    MeasurePreserving V (μ.prod ρ) (μ.prod ρ) := by
  refine ⟨hV, ?_⟩
  ext E hE
  rw [Measure.map_apply hV hE, Measure.prod_apply (hV hE),
    Measure.prod_apply hE]
  have hm : Measurable (fun x : B => ρ (Prod.mk x ⁻¹' E)) :=
    measurable_measure_prodMk_left hE
  calc
    _ = ∫⁻ x, ρ (Prod.mk (R x) ⁻¹' E) ∂μ := by
      apply lintegral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      have he : Prod.mk x ⁻¹' (V ⁻¹' E) =
          (fun p => (V (x, p)).2) ⁻¹' (Prod.mk (R x) ⁻¹' E) := by
        ext p
        change V (x, p) ∈ E ↔ (R x, (V (x, p)).2) ∈ E
        rw [← hfst x p, Prod.mk.eta]
      change ρ (Prod.mk x ⁻¹' (V ⁻¹' E)) = ρ (Prod.mk (R x) ⁻¹' E)
      rw [he]
      have hc : Measurable (Prod.mk (R x) : G → B × G) :=
        measurable_const.prodMk measurable_id
      exact (hfib x).measure_preimage (hc hE).nullMeasurableSet
    _ = _ := by
      rw [← lintegral_map hm hR.measurable, hR.map_eq]

private theorem affine_lift {k : ℕ} {B G : Type}
    [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (R : Fin k → B ≃ₜ B) (μ : Measure B) [IsProbabilityMeasure μ]
    (hR : ∀ j, MeasurePreserving (R j) μ μ)
    (hsupp : ∀ U : Set B, IsOpen U → U.Nonempty → 0 < μ U)
    (V : Fin k → (B × G) ≃ₜ (B × G))
    (hfst : ∀ j x p, (V j (x, p)).1 = R j x)
    (haff : ∀ j x p q, (V j (x, p + q)).2 + (V j (x, 0)).2 =
      (V j (x, p)).2 + (V j (x, q)).2) :
    ∃ ν : Measure (B × G), IsProbabilityMeasure ν ∧
      (∀ j, MeasurePreserving (V j) ν ν) ∧
      (∀ U : Set (B × G), IsOpen U → U.Nonempty → 0 < ν U) ∧
      MeasurePreserving Prod.fst ν μ ∧
      (∀ (p : G) (H : B × G → ℂ),
        (∫ z, H (z.1, z.2 + p) ∂ν) = ∫ z, H z ∂ν) := by
  obtain ⟨ρ, hρ, hsρ, haρ⟩ := compact_affine_law G
  letI : IsProbabilityMeasure ρ := hρ
  refine ⟨μ.prod ρ, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro j
    apply triangular_measure_preserving (R j) (hR j) (V j)
      (V j).continuous.measurable (hfst j)
    intro x
    refine haρ (fun p => (V j (x, p)).2)
      ((V j).continuous.comp (continuous_const.prodMk continuous_id)).snd
      ?_ (haff j x)
    intro q
    obtain ⟨⟨y, p⟩, he⟩ := (V j).surjective (R j x, q)
    have hy : y = x := by
      apply (R j).injective
      exact (hfst j y p).symm.trans (congrArg Prod.fst he)
    subst y
    exact ⟨p, congrArg Prod.snd he⟩
  · intro U hU hne
    obtain ⟨⟨x, p⟩, hxp⟩ := hne
    have hn := hU.mem_nhds hxp
    rw [nhds_prod_eq] at hn
    obtain ⟨s, hs, t, ht, hst⟩ := Filter.mem_prod_iff.mp hn
    obtain ⟨s', hs's, hos, hxs⟩ := mem_nhds_iff.mp hs
    obtain ⟨t', ht't, hot, hpt⟩ := mem_nhds_iff.mp ht
    have hsub : s' ×ˢ t' ⊆ U := by
      intro z hz
      exact hst ⟨hs's hz.1, ht't hz.2⟩
    apply lt_of_lt_of_le _ (measure_mono hsub)
    rw [Measure.prod_prod]
    exact pos_iff_ne_zero.mpr (mul_ne_zero
      (hsupp s' hos ⟨x, hxs⟩).ne' (hsρ t' hot ⟨p, hpt⟩).ne')
  · refine ⟨measurable_fst, ?_⟩
    ext E hE
    rw [Measure.map_apply measurable_fst hE]
    have he : (Prod.fst : B × G → B) ⁻¹' E =
        E ×ˢ (Set.univ : Set G) := by
      ext z
      simp
    rw [he, Measure.prod_prod, measure_univ, mul_one]
  · intro p H
    let A : (B × G) ≃ₜ (B × G) :=
      (Homeomorph.refl B).prodCongr (Homeomorph.addRight p)
    have hA : MeasurePreserving A.toMeasurableEquiv (μ.prod ρ) (μ.prod ρ) := by
      apply triangular_measure_preserving (id : B → B)
        (show MeasurePreserving (id : B → B) μ μ from
          ⟨measurable_id, Measure.map_id⟩)
        A A.continuous.measurable
      · intro x q
        rfl
      · intro x
        change MeasurePreserving (fun q : G => q + p) ρ ρ
        apply haρ _ (continuous_id.add continuous_const)
        · intro q
          exact ⟨q - p, sub_add_cancel _ _⟩
        · intro q r
          change q + r + p + (0 + p) = q + p + (r + p)
          rw [zero_add]
          ac_rfl
    exact hA.integral_comp' H

private def baseGenerators {X : Type} [TopologicalSpace X] {k : ℕ}
    (i : Fin k) (b : Lat k →+ Tor) (S : Fin k → X ≃ₜ X)
    (j : Fin k) : (X × Tor) ≃ₜ (X × Tor) :=
  (S j).prodCongr (Homeomorph.addRight (b (dropCoord i (basisVec j))))

private theorem skew_affine {X : Type} [TopologicalSpace X] {k d : ℕ}
    {i : Fin k} (b : Lat k →+ Tor) (S : Fin k → X ≃ₜ X)
    (j : Fin k) (x : X × Tor) (p q : Fibre d i) :
    (skewGenerators d i b S j (x, p + q)).2 +
        (skewGenerators d i b S j (x, 0)).2 =
      (skewGenerators d i b S j (x, p)).2 +
        (skewGenerators d i b S j (x, q)).2 := by
  apply Subtype.ext
  funext g
  let a := basisVec j
  let c := leading d i b x.2 (g + a)
  let e := leading d i b (x.2 + b (dropCoord i a)) g
  change ((p : Lat k → Tor) (g + a) + (q : Lat k → Tor) (g + a) + c - e) +
      (0 + c - e) =
    ((p : Lat k → Tor) (g + a) + c - e) +
      ((q : Lat k → Tor) (g + a) + c - e)
  simp only [zero_add, sub_eq_add_neg]
  ac_rfl

private theorem skew_stationary_law {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    {k : ℕ} (d : ℕ) (i : Fin k) (b : Lat k →+ Tor)
    (S : Fin k → X ≃ₜ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : ∀ j, MeasurePreserving (S j) μ μ)
    (hsupp : ∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U) :
    ∃ ν : Measure (SkewSpace X d i), IsProbabilityMeasure ν ∧
      (∀ j, MeasurePreserving (skewGenerators d i b S j) ν ν) ∧
      (∀ U : Set (SkewSpace X d i), IsOpen U → U.Nonempty → 0 < ν U) ∧
      MeasurePreserving (fun z : SkewSpace X d i => z.1.1) ν μ ∧
      (∀ (p : Fibre d i) (H : SkewSpace X d i → ℂ),
        (∫ z, H (z.1, z.2 + p) ∂ν) = ∫ z, H z ∂ν) := by
  obtain ⟨η, hη, hηmp, hηsupp, hηproj, _⟩ :=
    affine_lift S μ hmp hsupp (baseGenerators i b S)
      (by intro j x p; rfl)
      (by
        intro j x p q
        change p + q + b (dropCoord i (basisVec j)) +
            (0 + b (dropCoord i (basisVec j))) =
          (p + b (dropCoord i (basisVec j))) +
            (q + b (dropCoord i (basisVec j)))
        rw [zero_add]
        ac_rfl)
  letI : IsProbabilityMeasure η := hη
  obtain ⟨ν, hν, hνmp, hνsupp, hνproj, hνtrans⟩ :=
    affine_lift (baseGenerators i b S) η hηmp hηsupp
      (skewGenerators d i b S)
      (by intro j x p; rfl)
      (skew_affine b S)
  exact ⟨ν, hν, hνmp, hνsupp, hηproj.comp hνproj, hνtrans⟩

private theorem invariant_projection {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    {k d : ℕ} {i : Fin k} (b : Lat k →+ Tor)
    (S : Fin k → X ≃ₜ X) (μ : Measure X)
    (huniq : ∀ ν : Measure X, IsProbabilityMeasure ν →
      (∀ j, MeasurePreserving (S j) ν ν) → ν = μ)
    (ν : Measure (SkewSpace X d i)) (hν : IsProbabilityMeasure ν)
    (hmp : ∀ j, MeasurePreserving (skewGenerators d i b S j) ν ν) :
    MeasurePreserving (fun z : SkewSpace X d i => z.1.1) ν μ := by
  letI : IsProbabilityMeasure ν := hν
  let p : SkewSpace X d i → X := fun z => z.1.1
  have hp : Measurable p := measurable_fst.comp measurable_fst
  refine ⟨hp, ?_⟩
  apply huniq
  · constructor
    rw [Measure.map_apply hp MeasurableSet.univ, Set.preimage_univ, measure_univ]
  · intro j
    refine ⟨(S j).continuous.measurable, ?_⟩
    rw [Measure.map_map (S j).continuous.measurable hp]
    change ν.map (p ∘ skewGenerators d i b S j) = ν.map p
    rw [← Measure.map_map hp (hmp j).measurable, (hmp j).map_eq]

private theorem circle_avoid {ι : Type} [Countable ι]
    (m : ι → ℤ) (c : ι → Tor) :
    ∃ z : Tor, ∀ a : ι, m a ≠ 0 → m a • z ≠ c a := by
  let F : ι × ℤ → ℝ := fun p =>
    ((p.2 : ℝ) + circleLift (c p.1)) / (m p.1 : ℝ)
  have hex : ∃ x : ℝ, x ∉ Set.range F := by
    by_contra hn
    have hu : Set.range F = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      by_contra hx
      exact hn ⟨x, hx⟩
    have hz := (Set.countable_range F).measure_zero (volume : Measure ℝ)
    rw [hu] at hz
    exact ((isOpen_univ : IsOpen (Set.univ : Set ℝ)).measure_pos
      volume Set.univ_nonempty).ne' hz
  obtain ⟨x, hx⟩ := hex
  refine ⟨circleMap x, ?_⟩
  intro a ha he
  have hzero : circleMap ((m a : ℝ) * x - circleLift (c a)) = 0 := by
    rw [map_sub, circleMap_circleLift, ← zsmul_eq_mul, map_zsmul,
      he, sub_self]
  have hmem : (m a : ℝ) * x - circleLift (c a) ∈
      AddSubgroup.zmultiples (1 : ℝ) := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    exact hzero
  obtain ⟨n, hn⟩ := hmem
  have hn' : (n : ℝ) = (m a : ℝ) * x - circleLift (c a) := by
    simpa only [zsmul_eq_mul, mul_one] using hn
  apply hx
  refine ⟨(a, n), ?_⟩
  change ((n : ℝ) + circleLift (c a)) / (m a : ℝ) = x
  rw [hn', sub_add_cancel, mul_comm, mul_div_cancel_right₀ _
    (Int.cast_ne_zero.mpr ha)]

private theorem lattice_avoid (k : ℕ) (E : Set Tor) (hE : E.Countable) :
    ∃ b : Lat k →+ Tor, Function.Injective b ∧
      ∀ g : Lat k, g ≠ 0 → b g ∉ E := by
  classical
  let D := insert (0 : Tor) E
  have hD : D.Countable := hE.insert 0
  letI : Countable ↥D := hD.to_subtype
  have aux (s : Finset (Fin k)) :
      ∃ b : Lat k →+ Tor, ∀ g : Lat k,
        (∃ j ∈ s, g j ≠ 0) → b g ∉ D := by
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨0, ?_⟩
        intro g hg
        simp at hg
    | insert j s _ ih =>
        obtain ⟨b, hb⟩ := ih
        obtain ⟨z, hz⟩ := circle_avoid
          (fun p : Lat k × ↥D => p.1 j)
          (fun p => p.2.1 - b p.1)
        let a : Lat k →+ Tor :=
          { toFun := fun g => b g + g j • z
            map_zero' := by simp
            map_add' := by
              intro g h
              simp only [map_add, Pi.add_apply, add_smul]
              ac_rfl }
        refine ⟨a, ?_⟩
        intro g hg
        by_cases hj : g j = 0
        · have hag : a g = b g := by
            change b g + g j • z = b g
            rw [hj, zero_smul, add_zero]
          rw [hag]
          apply hb g
          obtain ⟨r, hr, hgr⟩ := hg
          rcases Finset.mem_insert.mp hr with hr | hr
          · subst r
            exact (hgr hj).elim
          · exact ⟨r, hr, hgr⟩
        · intro hbad
          apply hz (g, ⟨a g, hbad⟩) hj
          change g j • z = b g + g j • z - b g
          rw [add_comm, add_sub_cancel_right]
  obtain ⟨b, hb⟩ := aux Finset.univ
  have havoid (g : Lat k) (hg : g ≠ 0) : b g ∉ D := by
    apply hb g
    by_contra hn
    apply hg
    funext j
    by_contra hj
    exact hn ⟨j, Finset.mem_univ _, hj⟩
  refine ⟨b, ?_, ?_⟩
  · intro g h he
    by_contra hne
    apply havoid (g - h) (sub_ne_zero.mpr hne)
    simp [D, map_sub, he]
  · intro g hg hbad
    exact havoid g hg (Set.mem_insert_of_mem _ hbad)

open scoped ComplexConjugate

private abbrev torLaw : Measure Tor :=
  AddCircle.haarAddCircle (T := (1 : ℝ))

private def wave : Tor → ℂ :=
  AddCircle.fourier (T := (1 : ℝ)) (1 : ℤ)

private theorem wave_continuous : Continuous wave :=
  (AddCircle.fourier (T := (1 : ℝ)) (1 : ℤ)).continuous

private theorem wave_norm (z : Tor) : ‖wave z‖ = 1 := by
  obtain ⟨x, _, rfl⟩ := circleMap_rep z
  change ‖AddCircle.fourier (T := (1 : ℝ)) (1 : ℤ) ((↑x) : Tor)‖ = 1
  rw [AddCircle.fourier_coe_apply, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

private theorem wave_zero : wave 0 = 1 :=
  AddCircle.fourier_eval_zero _

private theorem wave_add (x y : Tor) :
    wave (x + y) = wave x * wave y := by
  unfold wave
  simp only [AddCircle.fourier_one, AddCircle.toCircle_add, Circle.coe_mul]

private theorem wave_neg (x : Tor) : wave (-x) = conj (wave x) := by
  have h := AddCircle.fourier_neg (T := (1 : ℝ)) (n := (1 : ℤ)) (x := x)
  simpa only [wave, AddCircle.fourier_apply, neg_smul, one_smul] using h

private theorem wave_sub (x y : Tor) :
    wave (x - y) = wave x * conj (wave y) := by
  rw [sub_eq_add_neg, wave_add, wave_neg]

private theorem wave_injective : Function.Injective wave := by
  intro x y h
  unfold wave at h
  rw [AddCircle.fourier_one, AddCircle.fourier_one] at h
  apply AddCircle.injective_toCircle (by norm_num : (1 : ℝ) ≠ 0)
  exact Subtype.ext h

private theorem compact_integrable {Z E : Type}
    [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [NormedAddCommGroup E] [SecondCountableTopology E]
    {ν : Measure Z} [IsFiniteMeasure ν]
    {f : Z → E} (hf : Continuous f) : Integrable f ν := by
  let F : C(Z, E) := ⟨f, hf⟩
  exact (integrable_const ‖F‖).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => F.norm_coe_le_norm z)

private abbrev ClosedPair (X : Type) [TopologicalSpace X] :=
  {p : Set X × Set X // IsClosed p.1 ∧ IsClosed p.2 ∧ Disjoint p.1 p.2}

private theorem closedPair_split {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (p : ClosedPair X) :
    ∃ l r : ClosedPair X,
      (p.1.1 ⊆ l.1.1 ∧ p.1.1 ⊆ r.1.1) ∧
      (p.1.2 ⊆ l.1.2 ∧ p.1.2 ⊆ r.1.2) ∧
      ∀ x : X, ∀ᶠ y in 𝓝 x,
        (x ∈ l.1.2 ∧ y ∈ l.1.2) ∨ (x ∈ r.1.1 ∧ y ∈ r.1.1) := by
  obtain ⟨U, V, hU, hV, ha, hb, hd⟩ :=
    normal_separation p.2.1 p.2.2.1 p.2.2.2
  have hdis : Disjoint p.1.1 Uᶜ := by
    apply Set.disjoint_left.mpr
    intro x hx hn
    exact hn (ha hx)
  obtain ⟨W, Z, hW, hZ, hw, hz, hd'⟩ :=
    normal_separation p.2.1 hU.isClosed_compl hdis
  have huv : U ⊆ Vᶜ := by
    intro x hx hv
    exact Set.disjoint_left.mp hd hx hv
  have hzw : Z ⊆ Wᶜ := by
    intro x hx hwx
    exact Set.disjoint_left.mp hd' hwx hx
  have hvw : V ⊆ Wᶜ := by
    intro x hx hwx
    by_cases hu : x ∈ U
    · exact huv hu hx
    · exact hzw (hz hu) hwx
  have hl : Disjoint p.1.1 Wᶜ := by
    apply Set.disjoint_left.mpr
    intro x hx hn
    exact hn (hw hx)
  have hr : Disjoint Vᶜ p.1.2 := by
    apply Set.disjoint_left.mpr
    intro x hn hx
    exact hn (hb hx)
  let l : ClosedPair X :=
    ⟨(p.1.1, Wᶜ), p.2.1, hW.isClosed_compl, hl⟩
  let r : ClosedPair X :=
    ⟨(Vᶜ, p.1.2), hV.isClosed_compl, p.2.2.1, hr⟩
  refine ⟨l, r, ⟨Set.Subset.rfl, ha.trans huv⟩,
    ⟨hb.trans hvw, Set.Subset.rfl⟩, ?_⟩
  intro x
  by_cases hx : x ∈ U
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact Or.inr ⟨huv hx, huv hy⟩
  · filter_upwards [hZ.mem_nhds (hz hx)] with y hy
    exact Or.inl ⟨hzw (hz hx), hzw hy⟩

private theorem closedPair_values {X : Type} [TopologicalSpace X]
    (l r : ClosedPair X → ClosedPair X)
    (ha : ∀ p, p.1.1 ⊆ (l p).1.1 ∧ p.1.1 ⊆ (r p).1.1)
    (hb : ∀ p, p.1.2 ⊆ (l p).1.2 ∧ p.1.2 ⊆ (r p).1.2) :
    ∃ F : ClosedPair X → X → ℝ,
      (∀ p x, 0 ≤ F p x ∧ F p x ≤ 1) ∧
      (∀ p x, x ∈ p.1.1 → F p x = 0) ∧
      (∀ p x, x ∈ p.1.2 → F p x = 1) ∧
      (∀ p x, F p x = (F (l p) x + F (r p) x) / 2) := by
  classical
  let u : ℕ → ClosedPair X → X → ℝ :=
    Nat.rec (motive := fun _ => ClosedPair X → X → ℝ)
      (fun p x => if x ∈ p.1.2 then 1 else 0)
      (fun _ v p x => (v (l p) x + v (r p) x) / 2)
  have uzero (p : ClosedPair X) (x : X) :
      u 0 p x = if x ∈ p.1.2 then 1 else 0 := rfl
  have ustep (n : ℕ) (p : ClosedPair X) (x : X) :
      u (n + 1) p x = (u n (l p) x + u n (r p) x) / 2 := rfl
  have hu (n : ℕ) (p : ClosedPair X) (x : X) :
      0 ≤ u n p x ∧ u n p x ≤ 1 ∧
      (x ∈ p.1.1 → u n p x = 0) ∧
      (x ∈ p.1.2 → u n p x = 1) := by
    induction n generalizing p with
    | zero =>
        rw [uzero]
        by_cases hx : x ∈ p.1.2
        · have hn : x ∉ p.1.1 := fun h => Set.disjoint_left.mp p.2.2.2 h hx
          simp [hx, hn]
        · simp [hx]
    | succ n ih =>
        rw [ustep]
        obtain ⟨hl₀, hl₁, hla, hlb⟩ := ih (l p)
        obtain ⟨hr₀, hr₁, hra, hrb⟩ := ih (r p)
        refine ⟨by linarith, by linarith, ?_, ?_⟩
        · intro hx
          rw [hla ((ha p).1 hx), hra ((ha p).2 hx)]
          norm_num
        · intro hx
          rw [hlb ((hb p).1 hx), hrb ((hb p).2 hx)]
          norm_num
  have hmono (p : ClosedPair X) (x : X) :
      Monotone (fun n => u n p x) := by
    apply monotone_nat_of_le_succ
    intro n
    change u n p x ≤ u (n + 1) p x
    induction n generalizing p with
    | zero =>
        rw [uzero]
        by_cases hx : x ∈ p.1.2
        · rw [if_pos hx]
          exact le_of_eq ((hu (0 + 1) p x).2.2.2 hx).symm
        · rw [if_neg hx]
          exact (hu 1 p x).1
    | succ n ih =>
        rw [ustep (n + 1) p x, ustep n p x]
        linarith only [ih (l p), ih (r p)]
  let F : ClosedPair X → X → ℝ := fun p x => ⨆ n, u n p x
  have hlim (p : ClosedPair X) (x : X) :
      Tendsto (fun n => u n p x) atTop (𝓝 (F p x)) := by
    apply tendsto_atTop_ciSup (hmono p x)
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hu n p x).2.1
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro p x
    constructor
    · exact le_of_tendsto_of_tendsto tendsto_const_nhds (hlim p x)
        (Filter.Eventually.of_forall fun n => (hu n p x).1)
    · exact le_of_tendsto_of_tendsto (hlim p x) tendsto_const_nhds
        (Filter.Eventually.of_forall fun n => (hu n p x).2.1)
  · intro p x hx
    have he (n : ℕ) : u n p x = 0 := (hu n p x).2.2.1 hx
    have ht := hlim p x
    simp only [he] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · intro p x hx
    have he (n : ℕ) : u n p x = 1 := (hu n p x).2.2.2 hx
    have ht := hlim p x
    simp only [he] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · intro p x
    have ht : Tendsto (fun n : ℕ => u (n + 1) p x) atTop (𝓝 (F p x)) :=
      (hlim p x).comp (tendsto_add_atTop_nat 1)
    simp only [ustep] at ht
    exact tendsto_nhds_unique ht
      (((hlim (l p) x).add (hlim (r p) x)).div_const 2)

private theorem compact_separate_real {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {x y : X} (hxy : x ≠ y) :
    ∃ f : C(X, ℝ), f x ≠ f y := by
  classical
  choose l r ha hb hloc using (closedPair_split (X := X))
  obtain ⟨F, hbound, hzero, hone, hstep⟩ :=
    closedPair_values l r ha hb
  have hosc (n : ℕ) (p : ClosedPair X) (z : X) :
      ∀ᶠ w in 𝓝 z, dist (F p w) (F p z) ≤ (1 / 2 : ℝ) ^ n := by
    induction n generalizing p with
    | zero =>
        rw [pow_zero]
        apply Filter.Eventually.of_forall
        intro w
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [(hbound p w).1, (hbound p w).2,
          (hbound p z).1, (hbound p z).2]
    | succ n ih =>
        filter_upwards [ih (l p), ih (r p), hloc p z] with w hl hr hw
        have he : F (l p) w = F (l p) z ∨ F (r p) w = F (r p) z := by
          rcases hw with hw | hw
          · exact Or.inl ((hone _ _ hw.2).trans (hone _ _ hw.1).symm)
          · exact Or.inr ((hzero _ _ hw.2).trans (hzero _ _ hw.1).symm)
        rw [Real.dist_eq, abs_le] at hl hr
        rw [hstep p w, hstep p z, Real.dist_eq, abs_le, pow_succ]
        rcases he with he | he <;> constructor <;>
          linarith only [he, hl.1, hl.2, hr.1, hr.2]
  have hcont (p : ClosedPair X) : Continuous (F p) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε
      (by norm_num : (1 / 2 : ℝ) < 1)
    filter_upwards [hosc n p z] with w hw
    exact lt_of_le_of_lt hw hn
  have hd : Disjoint ({x} : Set X) {y} := by simp [hxy]
  let p : ClosedPair X :=
    ⟨({x}, {y}), isClosed_singleton, isClosed_singleton, hd⟩
  refine ⟨⟨F p, hcont p⟩, ?_⟩
  change F p x ≠ F p y
  rw [hzero p x (Set.mem_singleton x), hone p y (Set.mem_singleton y)]
  exact zero_ne_one

private theorem compact_second_metrizable (X : Type)
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] :
    TopologicalSpace.MetrizableSpace X := by
  classical
  obtain ⟨B, hB, _, hb⟩ := TopologicalSpace.exists_countable_basis (X × X)
  letI : Countable ↥B := hB.to_subtype
  let P (U : ↥B) (f : C(X, ℝ)) : Prop :=
    ∀ p ∈ U.1, f p.1 ≠ f p.2
  have aux (U : ↥B) :
      ∃ f : C(X, ℝ), (∃ g, P U g) → P U f := by
    by_cases h : ∃ g, P U g
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun he => (h he).elim⟩
  choose f hf using aux
  let F : X → ↥B → ℝ := fun x U => f U x
  have hc : Continuous F := continuous_pi (fun U => (f U).continuous)
  have hi : Function.Injective F := by
    intro x y he
    by_contra hxy
    obtain ⟨g, hg⟩ := compact_separate_real hxy
    have ho : IsOpen {p : X × X | g p.1 ≠ g p.2} :=
      (isClosed_eq (g.continuous.comp continuous_fst)
        (g.continuous.comp continuous_snd)).isOpen_compl
    obtain ⟨U, hU, hmem, hsub⟩ := hb.exists_subset_of_mem_open
      (show (x, y) ∈ {p : X × X | g p.1 ≠ g p.2} from hg) ho
    let V : ↥B := ⟨U, hU⟩
    have hp : P V g := fun _ h => hsub h
    exact hf V ⟨g, hp⟩ (x, y) hmem (congrFun he V)
  have he : Topology.IsEmbedding F := (hc.isClosedEmbedding hi).isEmbedding
  first
  | exact he.metrizableSpace
  | letI : TopologicalSpace.PseudoMetrizableSpace X :=
      he.isInducing.pseudoMetrizableSpace
    infer_instance
  | letI : TopologicalSpace.PseudoMetrizableSpace X :=
      he.toIsInducing.pseudoMetrizableSpace
    infer_instance
  | letI := TopologicalSpace.metrizableSpaceMetric (↥B → ℝ)
    exact ⟨⟨MetricSpace.induced F hi inferInstance, he.eq_induced.symm⟩⟩

private theorem compact_complex_separable (X : Type)
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] :
    TopologicalSpace.SeparableSpace C(X, ℂ) := by
  classical
  obtain ⟨B, hB, _, hb⟩ := TopologicalSpace.exists_countable_basis X
  obtain ⟨D, hD, hdense⟩ := TopologicalSpace.exists_countable_dense ℂ
  letI : Countable ↥B := hB.to_subtype
  letI : Countable ↥D := hD.to_subtype
  let J := ↥B × ↥D
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let Fits (n : ℕ) (s : Finset J) (f : C(X, ℂ)) : Prop :=
    ∀ a ∈ s, ∀ x ∈ a.1.1, dist (f x) a.2.1 < r n
  have aux (p : ℕ × Finset J) :
      ∃ g : C(X, ℂ), (∃ f, Fits p.1 p.2 f) → Fits p.1 p.2 g := by
    by_cases h : ∃ f, Fits p.1 p.2 f
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun he => (h he).elim⟩
  choose g hg using aux
  apply TopologicalSpace.SeparableSpace.of_denseRange g
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
  have hr : 0 < r n := by
    unfold r
    positivity
  have hsmall : 2 * r n < ε := by
    unfold r
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity)]
    nlinarith [(div_lt_iff₀ hε).mp hn]
  have hloc (x : X) :
      ∃ a : J, x ∈ a.1.1 ∧
        ∀ y ∈ a.1.1, dist (f y) a.2.1 < r n := by
    obtain ⟨z, hz, hxz⟩ :=
      Metric.mem_closure_iff.mp (hdense (f x)) (r n) hr
    have ho : IsOpen (f ⁻¹' Metric.ball z (r n)) :=
      Metric.isOpen_ball.preimage f.continuous
    obtain ⟨U, hU, hxU, hsub⟩ := hb.exists_subset_of_mem_open
      (show x ∈ f ⁻¹' Metric.ball z (r n) from hxz) ho
    exact ⟨(⟨U, hU⟩, ⟨z, hz⟩), hxU, fun _ hy => hsub hy⟩
  choose j hj hdist using hloc
  let U : X → Set X := fun x => (j x).1.1
  have hcover : Set.univ ⊆ ⋃ x, U x := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, hj x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun x => hb.isOpen (j x).1.2) hcover
  let p : ℕ × Finset J := (n, s.image j)
  have hf : Fits n (s.image j) f := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact hdist x
  have hgp : Fits n (s.image j) (g p) := hg p ⟨f, hf⟩
  refine ⟨g p, ⟨p, rfl⟩, lt_of_le_of_lt ?_ hsmall⟩
  rw [dist_eq_norm]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨hys, hxy⟩ := Set.mem_iUnion.mp hy
  change ‖f x - g p x‖ ≤ 2 * r n
  rw [← dist_eq_norm, two_mul]
  apply le_trans (dist_triangle (f x) (j y).2.1 (g p x))
  apply add_le_add (hdist y x hxy).le
  rw [dist_comm]
  exact (hgp (j y) (Finset.mem_image_of_mem j hys) x hxy).le

private theorem torus_tests_ext {Y B ι : Type}
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [SecondCountableTopology B] [DecidableEq ι]
    (q : Y → B) (hq : Continuous q)
    (t : Y → ι → Tor) (ht : ∀ j, Continuous (fun z => t z j))
    (hsep : ∀ z w, q z = q w → (∀ j, t z j = t w j) → z = w)
    (ν₁ ν₂ : Measure Y)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (heq : ∀ (F : Finset ι) (c : ι → ℤ) (f : B → ℂ), Continuous f →
      (∫ z, f (q z) * wave (∑ j ∈ F, c j • t z j) ∂ν₁) =
        ∫ z, f (q z) * wave (∑ j ∈ F, c j • t z j) ∂ν₂) :
    ν₁ = ν₂ := by
  classical
  let P : Set C(Y, ℂ) := {H | ∃ (F : Finset ι) (c : ι → ℤ) (f : B → ℂ),
    Continuous f ∧ ∀ z, H z = f (q z) * wave (∑ j ∈ F, c j • t z j)}
  have hone : (1 : C(Y, ℂ)) ∈ P := by
    refine ⟨∅, 0, fun _ => 1, continuous_const, ?_⟩
    intro z
    simp [wave_zero]
  have hmul {H K : C(Y, ℂ)} (hH : H ∈ P) (hK : K ∈ P) :
      H * K ∈ P := by
    obtain ⟨F, c, f, hf, hF⟩ := hH
    obtain ⟨G, a, g, hg, hG⟩ := hK
    let e : ι → ℤ := fun j =>
      (if j ∈ F then c j else 0) + (if j ∈ G then a j else 0)
    refine ⟨F ∪ G, e, fun x => f x * g x, hf.mul hg, ?_⟩
    intro z
    have h₁ :
        (∑ j ∈ F ∪ G, (if j ∈ F then c j else 0) • t z j) =
          ∑ j ∈ F, c j • t z j := by
      calc
        _ = ∑ j ∈ F, (if j ∈ F then c j else 0) • t z j := by
          symm
          apply Finset.sum_subset Finset.subset_union_left
          intro j _ hj
          simp [hj]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [if_pos hj]
    have h₂ :
        (∑ j ∈ F ∪ G, (if j ∈ G then a j else 0) • t z j) =
          ∑ j ∈ G, a j • t z j := by
      calc
        _ = ∑ j ∈ G, (if j ∈ G then a j else 0) • t z j := by
          symm
          apply Finset.sum_subset Finset.subset_union_right
          intro j _ hj
          simp [hj]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [if_pos hj]
    change H z * K z = _
    rw [hF, hG]
    simp only [e, add_smul, Finset.sum_add_distrib, h₁, h₂, wave_add]
    ring
  have hstar {H : C(Y, ℂ)} (hH : H ∈ P) : star H ∈ P := by
    obtain ⟨F, c, f, hf, hF⟩ := hH
    refine ⟨F, fun j => -c j, fun x => conj (f x),
      Complex.continuous_conj.comp hf, ?_⟩
    intro z
    change conj (H z) = _
    rw [hF, map_mul]
    simp only [neg_smul, Finset.sum_neg_distrib, wave_neg]
  let A : StarSubalgebra ℂ C(Y, ℂ) :=
    { toSubalgebra := Algebra.adjoin ℂ P
      star_mem' := by
        change Algebra.adjoin ℂ P ≤ star (Algebra.adjoin ℂ P)
        apply Algebra.adjoin_le
        intro H hH
        exact Algebra.subset_adjoin (hstar hH) }
  have hspan : A.toSubalgebra.toSubmodule = Submodule.span ℂ P := by
    apply Algebra.adjoin_eq_span_of_subset
    refine Set.Subset.trans ?_ Submodule.subset_span
    intro H hH
    refine Submonoid.closure_induction (fun _ => id) hone ?_ hH
    intro x y _ _ hx hy
    exact hmul hx hy
  have hsepA : A.SeparatesPoints := by
    intro z w hzw
    suffices ∃ H : C(Y, ℂ), H ∈ P ∧ H z ≠ H w by
      obtain ⟨H, hH, hn⟩ := this
      exact ⟨_, ⟨H, Algebra.subset_adjoin hH, rfl⟩, hn⟩
    by_cases hqzw : q z = q w
    · obtain ⟨j, hj⟩ : ∃ j, t z j ≠ t w j := by
        by_contra hn
        apply hzw
        apply hsep z w hqzw
        intro j
        by_contra hj
        exact hn ⟨j, hj⟩
      let H : C(Y, ℂ) := ⟨fun x => wave (t x j), wave_continuous.comp (ht j)⟩
      refine ⟨H, ⟨{j}, fun _ => 1, fun _ => 1, continuous_const, ?_⟩,
        fun he => hj (wave_injective he)⟩
      intro x
      simp [H]
    · obtain ⟨g, hg⟩ := compact_separate_real hqzw
      let f : B → ℂ := fun x => (g x : ℂ)
      have hf : Continuous f :=
        Complex.continuous_ofReal.comp g.continuous
      let H : C(Y, ℂ) := ⟨fun x => f (q x), hf.comp hq⟩
      refine ⟨H, ⟨∅, 0, f, hf, ?_⟩, ?_⟩
      · intro x
        simp [H, wave_zero]
      · intro he
        change (g (q z) : ℂ) = (g (q w) : ℂ) at he
        exact hg (Complex.ofReal_injective he)
  have hclosure : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      A hsepA
  let I : Measure Y → C(Y, ℂ) → ℂ := fun ν H => ∫ z, H z ∂ν
  have hI (ν : Measure Y) [IsProbabilityMeasure ν] :
      Continuous (I ν) := by
    have hl : LipschitzWith 1 (I ν) := by
      apply LipschitzWith.of_dist_le_mul
      intro H K
      simp only [I, dist_eq_norm, NNReal.coe_one, one_mul]
      rw [← integral_sub (compact_integrable H.continuous)
        (compact_integrable K.continuous)]
      apply le_trans (norm_integral_le_integral_norm _)
      calc
        _ ≤ ∫ _ : Y, ‖H - K‖ ∂ν := by
          apply integral_mono
          · exact compact_integrable (H.continuous.sub K.continuous).norm
          · exact integrable_const _
          · intro z
            exact (H - K).norm_coe_le_norm z
        _ = _ := by simp
    exact hl.continuous
  have hAeq (H : C(Y, ℂ)) (hH : H ∈ A) : I ν₁ H = I ν₂ H := by
    have hs : H ∈ Submodule.span ℂ P := by
      rw [← hspan]
      exact hH
    clear hH
    induction hs using Submodule.span_induction with
    | mem H hH =>
        obtain ⟨F, c, f, hf, hF⟩ := hH
        unfold I
        simp_rw [hF]
        exact heq F c f hf
    | zero => simp [I]
    | add H K _ _ ihH ihK =>
        unfold I at *
        change (∫ z, H z + K z ∂ν₁) = ∫ z, H z + K z ∂ν₂
        rw [integral_add (compact_integrable H.continuous)
          (compact_integrable K.continuous),
          integral_add (compact_integrable H.continuous)
          (compact_integrable K.continuous), ihH, ihK]
    | smul a H _ ih =>
        unfold I at *
        change (∫ z, a * H z ∂ν₁) = ∫ z, a * H z ∂ν₂
        rw [integral_const_mul, integral_const_mul, ih]
  have hall (H : C(Y, ℂ)) : I ν₁ H = I ν₂ H := by
    have hh : H ∈ A.topologicalClosure := by
      rw [hclosure]
      trivial
    exact closure_minimal
      (show (A : Set C(Y, ℂ)) ⊆ {K | I ν₁ K = I ν₂ K} from
        fun K hK => hAeq K hK)
      (isClosed_eq (hI ν₁) (hI ν₂)) hh
  letI : TopologicalSpace.MetrizableSpace Y := compact_second_metrizable Y
  first
  | apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  | letI := TopologicalSpace.metrizableSpaceMetric Y
    apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let H : C(Y, ℂ) :=
    ⟨fun z => (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have he := hall H
  change (∫ z, (f z : ℂ) ∂ν₁) = ∫ z, (f z : ℂ) ∂ν₂ at he
  rw [integral_complex_ofReal, integral_complex_ofReal] at he
  exact Complex.ofReal_injective he

private theorem integral_range_sum {Z : Type}
    [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (F : ℕ → Z → ℂ) (hF : ∀ n, Continuous (F n)) (N : ℕ) :
    (∫ z, ∑ n ∈ Finset.range N, F n z ∂ν) =
      ∑ n ∈ Finset.range N, ∫ z, F n z ∂ν := by
  induction N with
  | zero => simp
  | succ N ih =>
      simp only [Finset.sum_range_succ]
      have hc : Continuous (fun z => ∑ n ∈ Finset.range N, F n z) :=
        continuous_finsetSum _ (fun n _ => hF n)
      rw [integral_add (compact_integrable hc)
        (compact_integrable (hF N)), ih]

private theorem integral_invariant_iterate {Z E : Type}
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ν : Measure Z) (V : Z ≃ₜ Z) (hV : MeasurePreserving V ν ν)
    (H : Z → E) (n : ℕ) :
    (∫ z, H (V^[n] z) ∂ν) = ∫ z, H z ∂ν := by
  have hV' : MeasurePreserving V.toMeasurableEquiv ν ν := hV
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Function.iterate_succ_apply]
      exact (hV'.integral_comp' (fun z => H (V^[n] z))).trans ih

private theorem integral_norm_sq_bound {Z : Type}
    [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (W : Z → ℂ) (hW : Continuous W) :
    ‖∫ z, W z ∂ν‖ ^ 2 ≤ ∫ z, ‖W z‖ ^ 2 ∂ν := by
  let m := ∫ z, ‖W z‖ ∂ν
  have hle : ‖∫ z, W z ∂ν‖ ≤ m := norm_integral_le_integral_norm _
  have hm : 0 ≤ m := le_trans (norm_nonneg _) hle
  have h₁ : Integrable (fun z => ‖W z‖ ^ 2) ν :=
    compact_integrable (hW.norm.pow 2)
  have h₂ : Integrable (fun z => 2 * m * ‖W z‖) ν :=
    compact_integrable (continuous_const.mul hW.norm)
  have h₃ : Integrable (fun z => ‖W z‖ ^ 2 - 2 * m * ‖W z‖) ν :=
    h₁.sub h₂
  have hv : 0 ≤ ∫ z, (‖W z‖ ^ 2 - 2 * m * ‖W z‖ + m ^ 2) ∂ν := by
    apply integral_nonneg
    intro z
    change 0 ≤ ‖W z‖ ^ 2 - 2 * m * ‖W z‖ + m ^ 2
    nlinarith [sq_nonneg (‖W z‖ - m)]
  rw [integral_add h₃ (integrable_const (m ^ 2)),
    integral_sub h₁ h₂, integral_const_mul] at hv
  have hc : (∫ _z : Z, m ^ 2 ∂ν) = m ^ 2 := by simp
  rw [hc] at hv
  change 0 ≤ (∫ z, ‖W z‖ ^ 2 ∂ν) - 2 * m * m + m ^ 2 at hv
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hle 2) (by nlinarith)

private theorem decorrelated_integral_zero {Z : Type}
    [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (V : Z ≃ₜ Z) (hV : MeasurePreserving V ν ν)
    (H : Z → ℂ) (hH : Continuous H)
    (hcorr : ∀ n : ℕ, 0 < n →
      (∫ z, H (V^[n] z) * conj (H z) ∂ν) = 0) :
    (∫ z, H z ∂ν) = 0 := by
  let W : ℕ → Z → ℂ := fun N z =>
    ∑ n ∈ Finset.range N, H (V^[n] z)
  have hW (N : ℕ) : Continuous (W N) := by
    apply continuous_finsetSum
    intro n _
    exact hH.comp (V.continuous.iterate n)
  have hmean (N : ℕ) :
      (∫ z, W N z ∂ν) = (N : ℂ) * ∫ z, H z ∂ν := by
    unfold W
    rw [integral_range_sum ν (fun n z => H (V^[n] z))
      (fun n => hH.comp (V.continuous.iterate n))]
    simp only [integral_invariant_iterate ν V hV H,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcross (N : ℕ) :
      (∫ z, W N (V z) * conj (H z) ∂ν) = 0 := by
    let C : ℕ → Z → ℂ := fun n z =>
      H (V^[n + 1] z) * conj (H z)
    have hC (n : ℕ) : Continuous (C n) :=
      (hH.comp (V.continuous.iterate (n + 1))).mul
        (Complex.continuous_conj.comp hH)
    have he : (fun z => W N (V z) * conj (H z)) =
        (fun z => ∑ n ∈ Finset.range N, C n z) := by
      funext z
      simp only [W, C, Finset.sum_mul, Function.iterate_succ_apply]
    rw [he, integral_range_sum ν C hC]
    apply Finset.sum_eq_zero
    intro n _
    exact hcorr (n + 1) (Nat.succ_pos n)
  let Q := ∫ z, ‖H z‖ ^ 2 ∂ν
  have hsecond (N : ℕ) :
      (∫ z, ‖W N z‖ ^ 2 ∂ν) = (N : ℝ) * Q := by
    induction N with
    | zero => simp [W]
    | succ N ih =>
        have hrec (z : Z) : W (N + 1) z = W N (V z) + H z := by
          simp only [W, Finset.sum_range_succ', Function.iterate_succ_apply,
            Function.iterate_zero_apply]
        have hsq (z : Z) : ‖W (N + 1) z‖ ^ 2 =
            ‖W N (V z)‖ ^ 2 + ‖H z‖ ^ 2 +
              2 * (W N (V z) * conj (H z)).re := by
          rw [hrec]
          simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
            Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
          ring
        have h₁ : Integrable (fun z => ‖W N (V z)‖ ^ 2) ν :=
          compact_integrable (((hW N).comp V.continuous).norm.pow 2)
        have h₂ : Integrable (fun z => ‖H z‖ ^ 2) ν :=
          compact_integrable (hH.norm.pow 2)
        have h₃ : Continuous (fun z => W N (V z) * conj (H z)) :=
          ((hW N).comp V.continuous).mul (Complex.continuous_conj.comp hH)
        have h₄ : Integrable
            (fun z => 2 * (W N (V z) * conj (H z)).re) ν :=
          compact_integrable (continuous_const.mul (Complex.continuous_re.comp h₃))
        have h₅ : Integrable
            (fun z => ‖W N (V z)‖ ^ 2 + ‖H z‖ ^ 2) ν :=
          h₁.add h₂
        have hre :
            (∫ z, (W N (V z) * conj (H z)).re ∂ν) =
              (∫ z, W N (V z) * conj (H z) ∂ν).re :=
          integral_re (compact_integrable (ν := ν) h₃)
        simp_rw [hsq]
        rw [integral_add h₅ h₄, integral_add h₁ h₂,
          integral_const_mul, hre, hcross N]
        have hinv :
            (∫ z, ‖W N (V z)‖ ^ 2 ∂ν) =
              ∫ z, ‖W N z‖ ^ 2 ∂ν :=
          integral_invariant_iterate ν V hV (fun z => ‖W N z‖ ^ 2) 1
        rw [hinv, ih]
        change (N : ℝ) * Q + Q + 2 * (0 : ℂ).re = _
        simp [add_mul]
  by_contra hne
  let a := ‖∫ z, H z ∂ν‖ ^ 2
  have ha : 0 < a := pow_pos (norm_pos_iff.mpr hne) 2
  obtain ⟨n, hn⟩ := exists_nat_gt (Q / a)
  let N := n + 1
  have hN : 0 < (N : ℝ) := by
    unfold N
    positivity
  have hlt : Q < (N : ℝ) * a := by
    apply (div_lt_iff₀ ha).mp
    exact lt_trans hn (by unfold N; push_cast; linarith)
  have hbound := integral_norm_sq_bound ν (W N) (hW N)
  rw [hmean, hsecond, norm_mul, Complex.norm_natCast, mul_pow] at hbound
  change (N : ℝ) ^ 2 * a ≤ (N : ℝ) * Q at hbound
  have hcontra := mul_lt_mul_of_pos_left hlt hN
  nlinarith

private def twistedAverage {X : Type} (A : X → X)
    (u : Tor → Tor) (f : X × Tor → ℂ) (N : ℕ) (x : X × Tor) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
    f (A^[n] x.1, x.2) * wave (u x.2) ^ n

private theorem twistedAverage_continuous {X : Type} [TopologicalSpace X]
    (A : X ≃ₜ X) (u : Tor → Tor) (hu : Continuous u)
    (f : X × Tor → ℂ) (hf : Continuous f) (N : ℕ) :
    Continuous (twistedAverage A u f N) := by
  unfold twistedAverage
  apply Continuous.mul continuous_const
  apply continuous_finsetSum
  intro n _
  exact (hf.comp (((A.continuous.iterate n).comp continuous_fst).prodMk
    continuous_snd)).mul
    ((wave_continuous.comp (hu.comp continuous_snd)).pow n)

private theorem nonneg_section_measurable {X Y : Type}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X × Y → ℝ) (hf : Continuous f) (hp : ∀ z, 0 ≤ f z) :
    Measurable (fun y => ∫ x, f (x, y) ∂μ) := by
  have he (y : Y) :
      (∫ x, f (x, y) ∂μ) = (∫⁻ x, ENNReal.ofReal (f (x, y)) ∂μ).toReal := by
    apply integral_eq_lintegral_of_nonneg_ae
    · exact Filter.Eventually.of_forall (fun x => hp (x, y))
    · exact (hf.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  simp_rw [he]
  apply Measurable.ennreal_toReal
  first
  | exact hf.measurable.ennreal_ofReal.lintegral_prod_left'
  | exact (hf.measurable.ennreal_ofReal.comp measurable_swap).lintegral_prod_right'
  | exact hf.measurable.ennreal_ofReal.lintegral_prod_left
  | fun_prop

private theorem continuous_integral_prod_swap {X Y : Type}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (f : X × Y → ℝ) (hf : Continuous f) :
    (∫ z, f z ∂μ.prod ρ) = ∫ y, ∫ x, f (x, y) ∂μ ∂ρ := by
  have hpos (g : X × Y → ℝ) (hg : Continuous g) (hp : ∀ z, 0 ≤ g z) :
      (∫ z, g z ∂μ.prod ρ) = ∫ y, ∫ x, g (x, y) ∂μ ∂ρ := by
    have hs := nonneg_section_measurable μ g hg hp
    have hn (y : Y) : 0 ≤ ∫ x, g (x, y) ∂μ := by
      apply integral_nonneg
      exact fun x => hp (x, y)
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall hp) hg.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall hn) hs.aestronglyMeasurable]
    have he (y : Y) :
        ENNReal.ofReal (∫ x, g (x, y) ∂μ) =
          ∫⁻ x, ENNReal.ofReal (g (x, y)) ∂μ := by
      apply ofReal_integral_eq_lintegral_ofReal
      · exact compact_integrable (hg.comp (continuous_id.prodMk continuous_const))
      · exact Filter.Eventually.of_forall (fun x => hp (x, y))
    simp_rw [he]
    rw [lintegral_prod_symm _ hg.measurable.ennreal_ofReal.aemeasurable]
  let M := ‖(⟨f, hf⟩ : C(X × Y, ℝ))‖
  let g : X × Y → ℝ := fun z => f z + M
  have hg : Continuous g := hf.add continuous_const
  have hb (z : X × Y) : |f z| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (⟨f, hf⟩ : C(X × Y, ℝ)).norm_coe_le_norm z
  have hp (z : X × Y) : 0 ≤ g z := by
    unfold g
    linarith [(abs_le.mp (hb z)).1]
  have hsec : Integrable (fun y => ∫ x, g (x, y) ∂μ) ρ := by
    apply (integrable_const (2 * M)).mono'
      (nonneg_section_measurable μ g hg hp).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro y
    apply le_trans (norm_integral_le_integral_norm _)
    calc
      _ ≤ ∫ _ : X, 2 * M ∂μ := by
        apply integral_mono
        · exact compact_integrable
            (hg.comp (continuous_id.prodMk continuous_const)).norm
        · exact integrable_const _
        · intro x
          change ‖g (x, y)‖ ≤ 2 * M
          rw [Real.norm_eq_abs, abs_of_nonneg (hp _)]
          unfold g
          linarith [(abs_le.mp (hb (x, y))).2]
      _ = _ := by simp
  have he : f = fun z => g z - M := by
    funext z
    simp [g]
  have hs (y : Y) :
      (∫ x, g (x, y) - M ∂μ) = (∫ x, g (x, y) ∂μ) - M := by
    have hi : Integrable (fun x => g (x, y)) μ :=
      compact_integrable (hg.comp (continuous_id.prodMk continuous_const))
    rw [integral_sub hi (integrable_const M)]
    simp
  rw [he]
  simp_rw [hs]
  rw [integral_sub (compact_integrable hg) (integrable_const M),
    integral_sub hsec (integrable_const M), hpos g hg hp]
  simp

open scoped InnerProductSpace

private theorem complex_inner_norm_sq {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x : H) :
    ‖⟪x, x⟫_ℂ‖ = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, norm_pow]
  simp

private theorem twisted_isometry_exceptions {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (U : H →ₗᵢ[ℂ] H) :
    ∃ E : Set Tor, E.Countable ∧
      ∀ z ∉ E, ∀ v : H,
        Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
          ‖∑ n ∈ Finset.range N,
            (fun x : H => wave z • U x)^[n] v‖) atTop (𝓝 0) := by
  classical
  let E : Set Tor := {z | ∃ v : H, v ≠ 0 ∧ wave z • U v = v}
  have hcount : E.Countable := by
    choose v hv he using (fun z : ↥E => z.property)
    have hortho (z w : ↥E) (hne : z ≠ w) :
        ⟪v z, v w⟫_ℂ = 0 := by
      have hfactor : conj (wave z.1) * wave w.1 ≠ 1 := by
        intro h
        apply hne
        apply Subtype.ext
        have hw : wave (w.1 - z.1) = wave 0 := by
          rw [wave_sub, wave_zero, mul_comm]
          exact h
        exact (sub_eq_zero.mp (wave_injective hw)).symm
      have hinner :
          ⟪v z, v w⟫_ℂ =
            (conj (wave z.1) * wave w.1) * ⟪v z, v w⟫_ℂ := by
        calc
          _ = ⟪wave z.1 • U (v z), wave w.1 • U (v w)⟫_ℂ := by
            rw [he z, he w]
          _ = _ := by
            rw [inner_smul_left, inner_smul_right, U.inner_map_map, mul_assoc]
      have hz : (conj (wave z.1) * wave w.1 - 1) * ⟪v z, v w⟫_ℂ = 0 := by
        rw [sub_mul, one_mul, ← hinner, sub_self]
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hfactor)
    have hdist (z w : ↥E) (hne : z ≠ w) :
        ‖v z‖ ≤ dist (v z) (v w) := by
      have h : ‖⟪v z, v z - v w⟫_ℂ‖ ≤ ‖v z‖ * ‖v z - v w‖ :=
        norm_inner_le_norm _ _
      rw [inner_sub_right, hortho z w hne, sub_zero,
        complex_inner_norm_sq, sq] at h
      rw [dist_eq_norm]
      exact le_of_mul_le_mul_left h (norm_pos_iff.mpr (hv z))
    obtain ⟨D, hD, hdense⟩ := TopologicalSpace.exists_countable_dense H
    letI : Countable ↥D := hD.to_subtype
    have hnear (z : ↥E) : ∃ p : ↥D, dist (v z) p.1 < ‖v z‖ / 3 := by
      obtain ⟨x, hx, hdist⟩ := Metric.mem_closure_iff.mp (hdense (v z))
        (‖v z‖ / 3) (div_pos (norm_pos_iff.mpr (hv z)) (by norm_num))
      exact ⟨⟨x, hx⟩, hdist⟩
    choose p hp using hnear
    have hinj : Function.Injective p := by
      intro z w heq
      by_contra hne
      have h₁ := hdist z w hne
      have h₂ := hdist w z (Ne.symm hne)
      rw [dist_comm (v w) (v z)] at h₂
      have h₃ := dist_triangle (v z) (p z).1 (v w)
      rw [dist_comm (p z).1 (v w), heq] at h₃
      have h₄ := hp z
      rw [heq] at h₄
      have h₅ : 0 ≤ dist (v z) (v w) := dist_nonneg
      linarith [hp w]
    exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)
  refine ⟨E, hcount, ?_⟩
  intro z hz v
  let T : H →ₗ[ℂ] H := wave z • U.toLinearMap
  have hT (x : H) : ‖T x‖ = ‖x‖ := by
    change ‖wave z • U x‖ = _
    rw [norm_smul, wave_norm, one_mul, U.norm_map]
  let D : H →ₗ[ℂ] H := T - LinearMap.id
  have hdense : (LinearMap.range D).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff]
    apply eq_bot_iff.mpr
    intro y hy
    have horth : ⟪T y - y, y⟫_ℂ = 0 :=
      hy (D y) ⟨y, rfl⟩
    have he₁ : ⟪T y, y⟫_ℂ = ⟪y, y⟫_ℂ := by
      rw [inner_sub_left] at horth
      exact sub_eq_zero.mp horth
    have he₂ : ⟪y, T y⟫_ℂ = ⟪y, y⟫_ℂ := by
      have h := congrArg (starRingEnd ℂ) he₁
      simpa only [inner_conj_symm] using h
    let V : H →ₗᵢ[ℂ] H := { toLinearMap := T, norm_map' := hT }
    have he₃ : ⟪T y, T y⟫_ℂ = ⟪y, y⟫_ℂ := V.inner_map_map y y
    have hfix : T y = y := by
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      rw [inner_sub_left, inner_sub_right, inner_sub_right, he₁, he₂, he₃]
      simp
    change y = 0
    by_contra hne
    exact hz ⟨y, hne, hfix⟩
  have hnorm (n : ℕ) (x : H) : ‖T^[n] x‖ = ‖x‖ := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply', hT, ih]
  have hsub (n : ℕ) (x y : H) :
      T^[n] (x - y) = T^[n] x - T^[n] y := by
    induction n with
    | zero => rfl
    | succ n ih =>
        simp only [Function.iterate_succ_apply', ih, map_sub]
  have htel (N : ℕ) (x : H) :
      (∑ n ∈ Finset.range N, T^[n] (D x)) = T^[N] x - x := by
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        change T^[N] x - x + T^[N] (T x - x) = _
        rw [hsub, Function.iterate_succ_apply]
        abel
  change Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
    ‖∑ n ∈ Finset.range N, T^[n] v‖) atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hv : v ∈ closure (LinearMap.range D : Set H) := by
    change v ∈ (LinearMap.range D).topologicalClosure
    rw [hdense]
    trivial
  obtain ⟨y, ⟨x, rfl⟩, hx⟩ :=
    Metric.mem_closure_iff.mp hv (ε / 2) (by positivity)
  rw [dist_eq_norm] at hx
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * ‖x‖ / ε)
  filter_upwards [eventually_gt_atTop M] with N hN
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hlarge : 4 * ‖x‖ < (N : ℝ) * ε := by
    apply (div_lt_iff₀ hε).mp
    exact lt_trans hM (by exact_mod_cast hN)
  have hsum :
      ‖∑ n ∈ Finset.range N, T^[n] v‖ ≤
        (N : ℝ) * ‖v - D x‖ + 2 * ‖x‖ := by
    have he :
        (∑ n ∈ Finset.range N, T^[n] v) =
          (∑ n ∈ Finset.range N, T^[n] (v - D x)) +
            (∑ n ∈ Finset.range N, T^[n] (D x)) := by
      simp only [hsub, Finset.sum_sub_distrib, sub_add_cancel]
    rw [he, htel]
    apply le_trans (norm_add_le _ _)
    apply add_le_add
    · apply le_trans (norm_sum_le _ _)
      simp only [hnorm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        le_refl]
    · apply le_trans (norm_sub_le _ _)
      rw [hnorm, two_mul]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  rw [inv_mul_lt_iff₀ hN']
  nlinarith [mul_lt_mul_of_pos_left hx hN']

private theorem twisted_L2_to_L1_maps {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (A : X ≃ₜ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hA : MeasurePreserving A μ μ)
    (z : Tor)
    (hlim : ∀ g : C(X, ℂ),
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
        ‖∑ n ∈ Finset.range N,
          (fun x : Lp ℂ 2 μ =>
            wave z • Lp.compMeasurePreserving A hA x)^[n]
              (ContinuousMap.toLp (E := ℂ) 2 μ ℂ g)‖)
        atTop (𝓝 0))
    (f : X → ℂ) (hf : Continuous f) :
    Tendsto (fun N : ℕ => ∫ x, ‖(N : ℂ)⁻¹ *
      ∑ n ∈ Finset.range N, f (A^[n] x) * wave z ^ n‖ ∂μ)
      atTop (𝓝 0) := by
  let M := ContinuousMap.toLp (E := ℂ) 2 μ ℂ
  let T : Lp ℂ 2 μ → Lp ℂ 2 μ :=
    fun x => wave z • Lp.compMeasurePreserving A hA x
  let G : ℕ → C(X, ℂ) := fun n =>
    ⟨fun x => f (A^[n] x) * wave z ^ n,
      (hf.comp (A.continuous.iterate n)).mul continuous_const⟩
  have hcomp (g : C(X, ℂ)) :
      M (g.comp ⟨A, A.continuous⟩) =
        Lp.compMeasurePreserving A hA (M g) := by
    apply Lp.ext
    refine (ContinuousMap.coeFn_toLp μ
      (g.comp ⟨A, A.continuous⟩)).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving (M g) hA).symm
    exact (hA.quasiMeasurePreserving.ae
      (ContinuousMap.coeFn_toLp μ g)).mono (fun x hx => hx.symm)
  have hG (n : ℕ) : M (G n) = T^[n] (M (G 0)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
        have he : G (n + 1) =
            wave z • (G n).comp ⟨A, A.continuous⟩ := by
          ext x
          change f (A^[n + 1] x) * wave z ^ (n + 1) =
            wave z * (f (A^[n] (A x)) * wave z ^ n)
          rw [Function.iterate_succ_apply, pow_succ]
          ring
        rw [he, map_smul, hcomp, ih, Function.iterate_succ_apply']
  have hbound (g : C(X, ℂ)) : (∫ x, ‖g x‖ ∂μ) ≤ ‖M g‖ := by
    have hsq := integral_norm_sq_bound μ
      (fun x => (‖g x‖ : ℂ))
      (Complex.continuous_ofReal.comp g.continuous.norm)
    simp only [integral_complex_ofReal, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, abs_norm] at hsq
    have he : ⟪M g, M g⟫_ℂ = ((∫ x, ‖g x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      unfold M
      rw [ContinuousMap.inner_toLp]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      change g x * conj (g x) = ((‖g x‖ ^ 2 : ℝ) : ℂ)
      rw [Complex.sq_norm]
      exact Complex.mul_conj _
    have hn := complex_inner_norm_sq (M g)
    rw [he, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg (fun x => sq_nonneg ‖g x‖))] at hn
    nlinarith [norm_nonneg (M g)]
  refine squeeze_zero ?_ ?_ (hlim (G 0))
  · intro N
    exact integral_nonneg (fun _ => norm_nonneg _)
  · intro N
    let W : C(X, ℂ) := (N : ℂ)⁻¹ • ∑ n ∈ Finset.range N, G n
    have he (x : X) :
        W x = (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
          f (A^[n] x) * wave z ^ n := by
      simp [W, G, ContinuousMap.sum_apply]
    have h := hbound W
    simp_rw [he] at h
    unfold W at h
    rw [map_smul, map_sum, norm_smul, norm_inv, Complex.norm_natCast] at h
    have hsum : (∑ n ∈ Finset.range N, M (G n)) =
        ∑ n ∈ Finset.range N, T^[n] (M (G 0)) :=
      Finset.sum_congr rfl (fun n _ => hG n)
    rw [hsum] at h
    exact h

private theorem twisted_L2_to_L1 {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (A : X ≃ₜ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hA : MeasurePreserving A μ μ)
    (z : Tor)
    (hlim : ∀ v : Lp ℂ 2 μ,
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
        ‖∑ n ∈ Finset.range N,
          (fun x : Lp ℂ 2 μ =>
            wave z • Lp.compMeasurePreserving A hA x)^[n] v‖)
        atTop (𝓝 0))
    (f : X → ℂ) (hf : Continuous f) :
    Tendsto (fun N : ℕ => ∫ x, ‖(N : ℂ)⁻¹ *
      ∑ n ∈ Finset.range N, f (A^[n] x) * wave z ^ n‖ ∂μ)
      atTop (𝓝 0) := by
  exact twisted_L2_to_L1_maps A μ hA z
    (fun g => hlim (ContinuousMap.toLp (E := ℂ) 2 μ ℂ g)) f hf

private theorem twisted_range_exceptions {H B : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace.SeparableSpace B]
    (U : H →ₗᵢ[ℂ] H) (M : B →L[ℂ] H)
    (hU : ∀ g : B, ∃ g' : B, M g' = U (M g)) :
    ∃ E : Set Tor, E.Countable ∧
      ∀ z ∉ E, ∀ g : B,
        Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
          ‖∑ n ∈ Finset.range N,
            (fun x : H => wave z • U x)^[n] (M g)‖) atTop (𝓝 0) := by
  let D := LinearMap.range M.toLinearMap
  let K := D.topologicalClosure
  have hclosed : IsClosed (K : Set H) := by
    change IsClosed (closure (D : Set H))
    exact isClosed_closure
  letI : CompleteSpace K := hclosed.completeSpace_coe
  let m : B → K := fun g => ⟨M g, D.le_topologicalClosure ⟨g, rfl⟩⟩
  have hm : DenseRange m := by
    intro x
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hx : x.1 ∈ closure (D : Set H) := x.2
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hx ε hε
    obtain ⟨g, rfl⟩ := hy
    exact ⟨m g, ⟨g, rfl⟩, hdist⟩
  have hmc : Continuous m := M.continuous.subtype_mk _
  letI : TopologicalSpace.SeparableSpace K := hm.separableSpace hmc
  have hstable (x : K) : U x.1 ∈ K := by
    have hsub : (D : Set H) ⊆ U ⁻¹' (K : Set H) := by
      rintro _ ⟨g, rfl⟩
      exact D.le_topologicalClosure (hU g)
    have hx : x.1 ∈ closure (D : Set H) := x.2
    exact closure_minimal hsub (hclosed.preimage U.continuous) hx
  let V : K →ₗᵢ[ℂ] K :=
    { toLinearMap := (U.toLinearMap.comp K.subtype).codRestrict K hstable
      norm_map' := fun x => U.norm_map x.1 }
  obtain ⟨E, hE, hlim⟩ := twisted_isometry_exceptions V
  refine ⟨E, hE, ?_⟩
  intro z hz g
  let T : K → K := fun x => wave z • V x
  let W : H → H := fun x => wave z • U x
  have he (n : ℕ) :
      K.subtype (T^[n] (m g)) = W^[n] (M g) := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change wave z • U (K.subtype (T^[n] (m g))) =
          wave z • U (W^[n] (M g))
        rw [ih]
  have hnorm (N : ℕ) :
      ‖∑ n ∈ Finset.range N, T^[n] (m g)‖ =
        ‖∑ n ∈ Finset.range N, W^[n] (M g)‖ := by
    change ‖K.subtype (∑ n ∈ Finset.range N, T^[n] (m g))‖ = _
    rw [map_sum]
    simp only [he]
  have ht := hlim z hz (m g)
  change Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
    ‖∑ n ∈ Finset.range N, T^[n] (m g)‖) atTop (𝓝 0) at ht
  simp_rw [hnorm] at ht
  exact ht

private theorem twisted_average_exceptions {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (A : X ≃ₜ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hA : MeasurePreserving A μ μ) :
    ∃ E : Set Tor, E.Countable ∧
      ∀ (ρ : Measure Tor), IsProbabilityMeasure ρ →
      ∀ u : Tor → Tor, Continuous u → (∀ᵐ θ ∂ρ, u θ ∉ E) →
      ∀ f : X × Tor → ℂ, Continuous f →
        Tendsto (fun N : ℕ =>
          ∫ θ, ∫ x, ‖twistedAverage A u f N (x, θ)‖ ∂μ ∂ρ)
          atTop (𝓝 0) := by
  classical
  let U : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    Lp.compMeasurePreservingₗᵢ ℂ A hA
  let M := ContinuousMap.toLp (E := ℂ) 2 μ ℂ
  have hU (g : C(X, ℂ)) : ∃ g' : C(X, ℂ), M g' = U (M g) := by
    refine ⟨g.comp ⟨A, A.continuous⟩, ?_⟩
    apply Lp.ext
    refine (ContinuousMap.coeFn_toLp μ
      (g.comp ⟨A, A.continuous⟩)).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving (M g) hA).symm
    exact (hA.quasiMeasurePreserving.ae
      (ContinuousMap.coeFn_toLp μ g)).mono (fun x hx => hx.symm)
  letI : TopologicalSpace.SeparableSpace C(X, ℂ) :=
    compact_complex_separable X
  obtain ⟨E, hE, hlim⟩ := twisted_range_exceptions U M hU
  refine ⟨E, hE, ?_⟩
  intro ρ hρ u hu hue f hf
  letI : IsProbabilityMeasure ρ := hρ
  let M := ‖(⟨f, hf⟩ : C(X × Tor, ℂ))‖
  let G : ℕ → Tor → ℝ := fun N θ =>
    ∫ x, ‖twistedAverage A u f N (x, θ)‖ ∂μ
  have hmeas (N : ℕ) : Measurable (G N) :=
    nonneg_section_measurable μ _
      (twistedAverage_continuous A u hu f hf N).norm (fun _ => norm_nonneg _)
  have hbound (N : ℕ) (x : X × Tor) :
      ‖twistedAverage A u f N x‖ ≤ M := by
    by_cases hN : N = 0
    · subst N
      simp [twistedAverage, M]
    have hp : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    unfold twistedAverage
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hp]
    apply le_trans (norm_sum_le _ _)
    calc
      _ ≤ ∑ _n ∈ Finset.range N, M := by
        apply Finset.sum_le_sum
        intro n _
        rw [norm_mul, norm_pow, wave_norm, one_pow, mul_one]
        exact (⟨f, hf⟩ : C(X × Tor, ℂ)).norm_coe_le_norm _
      _ = _ := by simp
  have hdom (N : ℕ) : ∀ᵐ θ ∂ρ, ‖G N θ‖ ≤ M := by
    apply Filter.Eventually.of_forall
    intro θ
    unfold G
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    calc
      _ ≤ ∫ _ : X, M ∂μ := by
        apply integral_mono
        · exact compact_integrable
            ((twistedAverage_continuous A u hu f hf N).comp
              (continuous_id.prodMk continuous_const)).norm
        · exact integrable_const _
        · exact fun x => hbound N (x, θ)
      _ = _ := by simp
  have hae : ∀ᵐ θ ∂ρ, Tendsto (fun N => G N θ) atTop (𝓝 0) := by
    filter_upwards [hue] with θ hθ
    exact twisted_L2_to_L1_maps A μ hA (u θ) (hlim (u θ) hθ)
      (fun x => f (x, θ)) (hf.comp (continuous_id.prodMk continuous_const))
  have ht := tendsto_integral_of_dominated_convergence
    (μ := ρ) (F := G) (f := fun _ => (0 : ℝ))
    (fun _ => M) (fun N => (hmeas N).aestronglyMeasurable)
    (integrable_const M) hdom hae
  simpa only [integral_zero, G] using ht

private theorem eigen_test_zero {X Z : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    (A : X ≃ₜ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (ρ : Measure Tor) [IsProbabilityMeasure ρ]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (V : Z ≃ₜ Z) (hV : MeasurePreserving V ν ν)
    (q : Z → X × Tor)
    (hq : ∀ H : X × Tor → ℝ, Continuous H →
      (∫ z, H (q z) ∂ν) = ∫ θ, ∫ x, H (x, θ) ∂μ ∂ρ)
    (hstep : ∀ z, q (V z) = (A (q z).1, (q z).2))
    (u : Tor → Tor) (hu : Continuous u)
    (Y : Z → ℂ) (hY : Continuous Y) (hnorm : ∀ z, ‖Y z‖ = 1)
    (heigen : ∀ z, Y (V z) = wave (u (q z).2) * Y z)
    (f : X × Tor → ℂ) (hf : Continuous f)
    (hcont : Continuous q)
    (hlim : Tendsto (fun N : ℕ =>
      ∫ θ, ∫ x, ‖twistedAverage A u f N (x, θ)‖ ∂μ ∂ρ)
      atTop (𝓝 0)) :
    (∫ z, f (q z) * Y z ∂ν) = 0 := by
  let H : Z → ℂ := fun z => f (q z) * Y z
  have hH : Continuous H := (hf.comp hcont).mul hY
  have hiter (n : ℕ) (z : Z) :
      q (V^[n] z) = (A^[n] (q z).1, (q z).2) ∧
      Y (V^[n] z) = wave (u (q z).2) ^ n * Y z := by
    induction n with
    | zero => simp
    | succ n ih =>
        constructor
        · rw [Function.iterate_succ_apply', hstep, ih.1,
            Function.iterate_succ_apply']
        · rw [Function.iterate_succ_apply', heigen, ih.1, ih.2, pow_succ]
          dsimp only
          ac_rfl
  have hsum (N : ℕ) (z : Z) :
      (N : ℂ)⁻¹ * (∑ n ∈ Finset.range N, H (V^[n] z)) =
        twistedAverage A u f N (q z) * Y z := by
    unfold twistedAverage
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    unfold H
    rw [(hiter n z).1, (hiter n z).2, mul_assoc]
  have hbound (N : ℕ) (hN : 0 < N) :
      ‖∫ z, H z ∂ν‖ ≤
        ∫ θ, ∫ x, ‖twistedAverage A u f N (x, θ)‖ ∂μ ∂ρ := by
    let G : Z → ℂ := fun z =>
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, H (V^[n] z)
    have he : (∫ z, G z ∂ν) = ∫ z, H z ∂ν := by
      unfold G
      rw [integral_const_mul,
        integral_range_sum ν (fun n z => H (V^[n] z))
          (fun n => hH.comp (V.continuous.iterate n))]
      simp only [integral_invariant_iterate ν V hV H,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact inv_mul_cancel_left₀ (by exact_mod_cast hN.ne') _
    have hg (z : Z) : ‖G z‖ = ‖twistedAverage A u f N (q z)‖ := by
      unfold G
      rw [hsum, norm_mul, hnorm, mul_one]
    rw [← he]
    apply le_trans (norm_integral_le_integral_norm G)
    simp_rw [hg]
    exact le_of_eq (hq _ (twistedAverage_continuous A u hu f hf N).norm)
  have hle : ‖∫ z, H z ∂ν‖ ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact hbound N hN
  exact norm_le_zero_iff.mp hle

private theorem base_rotation_exceptions {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (A : X ≃ₜ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hA : MeasurePreserving A μ μ) :
    ∃ E : Set Tor, E.Countable ∧
      ∀ u : Tor, (∀ m : ℤ, m ≠ 0 → m • u ∉ E) →
      ∀ η : Measure (X × Tor), IsProbabilityMeasure η →
        MeasurePreserving Prod.fst η μ →
        MeasurePreserving (A.prodCongr (Homeomorph.addRight u)) η η →
        η = μ.prod (AddCircle.haarAddCircle (T := (1 : ℝ))) := by
  classical
  obtain ⟨E, hE, havg⟩ := twisted_average_exceptions A μ hA
  refine ⟨E, hE, ?_⟩
  intro u hu η hη hp hV
  letI : IsProbabilityMeasure η := hη
  let V := A.prodCongr (Homeomorph.addRight u)
  have hrot : MeasurePreserving (fun θ : Tor => θ + u) torLaw torLaw := by
    simpa only [add_comm u] using
      (MeasureTheory.measurePreserving_add_left torLaw u)
  have hprod : MeasurePreserving V (μ.prod torLaw) (μ.prod torLaw) := by
    apply triangular_measure_preserving A hA V V.continuous.measurable
    · intro x θ
      rfl
    · intro x
      exact hrot
  have hfst : MeasurePreserving Prod.fst (μ.prod torLaw) μ := by
    refine ⟨measurable_fst, ?_⟩
    ext D hD
    rw [Measure.map_apply measurable_fst hD]
    have he : (Prod.fst : X × Tor → X) ⁻¹' D =
        D ×ˢ (Set.univ : Set Tor) := by
      ext z
      simp
    rw [he, Measure.prod_prod, measure_univ, mul_one]
  have htest (ν : Measure (X × Tor)) [IsProbabilityMeasure ν]
      (hpν : MeasurePreserving Prod.fst ν μ)
      (hVν : MeasurePreserving V ν ν)
      (m : ℤ) (hm : m ≠ 0) (f : X → ℂ) (hf : Continuous f) :
      (∫ z, f z.1 * wave (m • z.2) ∂ν) = 0 := by
    let q : X × Tor → X × Tor := fun z => (z.1, 0)
    let Y : X × Tor → ℂ := fun z => wave (m • z.2)
    let w : Tor → Tor := fun _ => m • u
    let F : X × Tor → ℂ := fun z => f z.1
    have hq (H : X × Tor → ℝ) (hH : Continuous H) :
        (∫ z, H (q z) ∂ν) =
          ∫ θ, ∫ x, H (x, θ) ∂μ ∂(Measure.dirac (0 : Tor)) := by
      rw [integral_dirac]
      have hc : Continuous (fun x : X => H (x, 0)) :=
        hH.comp (continuous_id.prodMk continuous_const)
      rw [← hpν.map_eq]
      exact (integral_map hpν.measurable.aemeasurable
        hc.aestronglyMeasurable).symm
    have hw : ∀ᵐ θ ∂(Measure.dirac (0 : Tor)), w θ ∉ E :=
      Filter.Eventually.of_forall (fun _ => hu m hm)
    have hF : Continuous F := hf.comp continuous_fst
    refine eigen_test_zero A μ (Measure.dirac (0 : Tor)) ν V hVν q hq
      (by intro z; rfl) w continuous_const Y
      (wave_continuous.comp (tor_zsmul_continuous m continuous_snd))
      (fun _ => wave_norm _) ?_ F hF
      (continuous_fst.prodMk continuous_const)
      (havg _ inferInstance w continuous_const hw F hF)
    intro z
    change wave (m • (z.2 + u)) = wave (m • u) * wave (m • z.2)
    rw [smul_add, wave_add, mul_comm]
  apply torus_tests_ext (ι := Unit) Prod.fst continuous_fst
    (fun z _ => z.2) (fun _ => continuous_snd)
    (fun z w hx ht => Prod.ext hx (ht ())) η (μ.prod torLaw)
  intro F c f hf
  let m := ∑ j ∈ F, c j
  have he (z : X × Tor) :
      (∑ j ∈ F, c j • z.2) = m • z.2 := by
    unfold m
    rw [Finset.sum_smul]
  simp only [he]
  by_cases hm : m = 0
  · simp only [hm, zero_smul, wave_zero, mul_one]
    have h₁ : (∫ z, f z.1 ∂η) = ∫ x, f x ∂μ := by
      rw [← hp.map_eq]
      exact (integral_map hp.measurable.aemeasurable
        hf.aestronglyMeasurable).symm
    have h₂ : (∫ z, f z.1 ∂μ.prod torLaw) = ∫ x, f x ∂μ := by
      conv =>
        rhs
        rw [← hfst.map_eq]
      exact (integral_map hfst.measurable.aemeasurable
        hf.aestronglyMeasurable).symm
    exact h₁.trans h₂.symm
  · exact (htest η hp hV m hm f hf).trans
      (htest (μ.prod torLaw) hfst hprod m hm f hf).symm

private def axisMono {k : ℕ} (i : Fin k) (r : ℕ)
    (t : Lat k → Tor) (g : Lat k) : Tor :=
  ((g i) ^ r : ℤ) • t (dropCoord i g)

private def axisKernel {k : ℕ} (b : Lat k →+ Tor)
    (θ : Tor) (y : Lat k) : Tor :=
  circleMap (kernel (θ + b y))

private theorem axisMono_kernel_continuous {k : ℕ}
    (i : Fin k) (r : ℕ) (b : Lat k →+ Tor) :
    Continuous (fun θ => axisMono i r (axisKernel b θ)) := by
  apply continuous_pi
  intro g
  exact tor_zsmul_continuous _ (circleMap_continuous.comp
    (kernel_continuous.comp (continuous_id.add continuous_const)))

private def axisDelta {k : ℕ} (i : Fin k) (n : ℕ)
    (L : (Lat k → Tor) →+ Tor) : (Lat k → Tor) →+ Tor where
  toFun p := L (fun g => p (g + (n : ℤ) • basisVec i) - p g)
  map_zero' := by
    simp only [Pi.zero_apply, sub_self]
    exact map_zero L
  map_add' := by
    intro p q
    rw [← map_add]
    congr 1
    funext g
    simp only [Pi.add_apply, sub_eq_add_neg, neg_add]
    ac_rfl

private theorem axisDelta_continuous {k : ℕ}
    (i : Fin k) (n : ℕ) (L : (Lat k → Tor) →+ Tor)
    (hL : Continuous L) :
    Continuous (axisDelta i n L) := by
  apply hL.comp
  apply continuous_pi
  intro g
  exact (continuous_apply _).sub (continuous_apply _)

private theorem axis_drop {k : ℕ} (i : Fin k) (n : ℤ) :
    dropCoord i (n • basisVec i) = 0 := by
  funext j
  by_cases hj : j = i <;> simp [dropCoord, basisVec, hj]

private theorem axisDelta_mono {k : ℕ}
    (i : Fin k) (n r : ℕ) (L : (Lat k → Tor) →+ Tor)
    (t : Lat k → Tor) :
    axisDelta i n L (axisMono i r t) =
      ∑ s : Fin r, ((n : ℤ) ^ (r - s.1) * (r.choose s.1 : ℤ)) •
        L (axisMono i s.1 t) := by
  have he :
      (fun g => axisMono i r t (g + (n : ℤ) • basisVec i) -
        axisMono i r t g) =
      ∑ s : Fin r, ((n : ℤ) ^ (r - s.1) * (r.choose s.1 : ℤ)) •
        axisMono i s.1 t := by
    funext g
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, axisMono, Pi.add_apply, dropCoord_add,
      axis_drop, add_zero]
    have hcoord : ((n : ℤ) • basisVec i) i = (n : ℤ) := by
      simp [basisVec, zsmul_eq_mul]
    simp only [Pi.smul_apply] at hcoord
    rw [hcoord]
    apply sub_eq_iff_eq_add.mpr
    have h := binTerm_sum (d := r) (g i) (n : ℤ) r le_rfl
      (t (dropCoord i g))
    rw [if_pos rfl] at h
    rw [← h]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    unfold binTerm
    exact smul_comm _ _ _
  change L (fun g => axisMono i r t (g + (n : ℤ) • basisVec i) -
    axisMono i r t g) = _
  rw [he, map_sum]
  simp only [map_zsmul]

private def axisGood {k : ℕ} (i : Fin k) (b : Lat k →+ Tor)
    (E : Set Tor) (s : ℕ) (L : (Lat k → Tor) →+ Tor) : Prop :=
  (∀ r : ℕ, r < s → ∀ t : Lat k → Tor, L (axisMono i r t) = 0) ∧
  (∀ m : ℤ, m ≠ 0 → ∀ᵐ θ ∂torLaw,
    m • L (axisMono i s (axisKernel b θ)) ∉ E)

private theorem axisGood_delta {k : ℕ}
    (i : Fin k) (b : Lat k →+ Tor) (E : Set Tor)
    (s : ℕ) (L : (Lat k → Tor) →+ Tor)
    (h : axisGood i b E s L) (n : ℕ) (hn : 0 < n) :
    axisGood i b E (s + 1) (axisDelta i n L) := by
  constructor
  · intro r hr t
    rw [axisDelta_mono]
    apply Finset.sum_eq_zero
    intro j _
    rw [h.1 j.1 (by omega) t, smul_zero]
  · intro m hm
    let a : ℤ := (n : ℤ) ^ (s + 1 - s) *
      ((s + 1).choose s : ℤ)
    have ha : a ≠ 0 := by
      apply mul_ne_zero
      · exact pow_ne_zero _ (by exact_mod_cast hn.ne')
      · exact Int.ofNat_ne_zero.mpr
          (Nat.choose_pos (Nat.le_succ s)).ne'
    have he (t : Lat k → Tor) :
        axisDelta i n L (axisMono i (s + 1) t) =
          a • L (axisMono i s t) := by
      rw [axisDelta_mono, Finset.sum_eq_single_of_mem (Fin.last s)
        (Finset.mem_univ _)]
      · rfl
      · intro j _ hj
        have hne : j.1 ≠ s := fun hjs => hj (Fin.ext hjs)
        rw [h.1 j.1 (by omega) t, smul_zero]
    filter_upwards [h.2 (m * a) (mul_ne_zero hm ha)] with θ hθ
    rw [he, ← mul_smul]
    exact hθ

private theorem axis_fibre_zero {k d : ℕ} (i : Fin k)
    (L : (Lat k → Tor) →+ Tor)
    (hlow : ∀ r : ℕ, r < d → ∀ t : Lat k → Tor, L (axisMono i r t) = 0)
    (p : Fibre d i) :
    L (p : Lat k → Tor) = 0 := by
  have he : (p : Lat k → Tor) =
      ∑ r : Fin d, axisMono i r.1 (fun y => fibreCoeffs p y r) := by
    funext g
    rw [Finset.sum_apply]
    exact (congrFun (fibreCoeffs_spec p) g).symm
  rw [he, map_sum]
  exact Finset.sum_eq_zero (fun r _ => hlow r.1 r.isLt _)

private theorem axis_field_zero {X : Type} {k d : ℕ} {i : Fin k}
    (b : Lat k →+ Tor) (L : (Lat k → Tor) →+ Tor)
    (hlow : ∀ r : ℕ, r < d → ∀ t : Lat k → Tor, L (axisMono i r t) = 0)
    (z : SkewSpace X d i) :
    L (fieldValue b z) = L (axisMono i d (axisKernel b z.1.2)) := by
  change L ((z.2 : Lat k → Tor) + axisMono i d (axisKernel b z.1.2)) = _
  rw [map_add, axis_fibre_zero i L hlow z.2, zero_add]

private theorem axis_base_step {X : Type} [TopologicalSpace X]
    {k d : ℕ} {i : Fin k} (b : Lat k →+ Tor)
    (S : Fin k → X ≃ₜ X) (z : SkewSpace X d i) :
    (skewGenerators d i b S i z).1 = (S i z.1.1, z.1.2) := by
  change (S i z.1.1, z.1.2 + b (dropCoord i (basisVec i))) = _
  have h : dropCoord i (basisVec i) = 0 := by
    simpa using axis_drop i 1
  rw [h, map_zero, add_zero]

private theorem axis_base_iterate {X : Type} [TopologicalSpace X]
    {k d : ℕ} {i : Fin k} (b : Lat k →+ Tor)
    (S : Fin k → X ≃ₜ X) (z : SkewSpace X d i) (n : ℕ) :
    ((skewGenerators d i b S i)^[n] z).1 =
      ((S i)^[n] z.1.1, z.1.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', axis_base_step, ih,
        Function.iterate_succ_apply']

private theorem axis_field_iterate {X : Type} [TopologicalSpace X]
    {k d : ℕ} {i : Fin k} (b : Lat k →+ Tor)
    (S : Fin k → X ≃ₜ X) (z : SkewSpace X d i) (n : ℕ) (g : Lat k) :
    fieldValue b ((skewGenerators d i b S i)^[n] z) g =
      fieldValue b z (g + (n : ℤ) • basisVec i) := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', skewGenerators_field, ih]
      push_cast
      rw [add_smul, one_smul, add_right_comm g (basisVec i), add_assoc]

private theorem axis_delta_field {X : Type} [TopologicalSpace X]
    {k d : ℕ} {i : Fin k} (b : Lat k →+ Tor)
    (S : Fin k → X ≃ₜ X) (z : SkewSpace X d i)
    (n : ℕ) (L : (Lat k → Tor) →+ Tor) :
    axisDelta i n L (fieldValue b z) =
      L (fieldValue b ((skewGenerators d i b S i)^[n] z)) -
        L (fieldValue b z) := by
  rw [← map_sub]
  change L (fun g => fieldValue b z (g + (n : ℤ) • basisVec i) -
    fieldValue b z g) = _
  congr 1
  funext g
  rw [Pi.sub_apply, axis_field_iterate]

private def siteForm {k : ℕ} (F : Finset (Lat k)) (c : Lat k → ℤ) :
    (Lat k → Tor) →+ Tor where
  toFun p := ∑ g ∈ F, c g • p g
  map_zero' := by simp
  map_add' := by
    intro p q
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]

private theorem siteForm_continuous {k : ℕ}
    (F : Finset (Lat k)) (c : Lat k → ℤ) :
    Continuous (siteForm F c) := by
  change Continuous (fun p : Lat k → Tor => ∑ g ∈ F, c g • p g)
  apply continuous_finsetSum
  intro g _
  exact tor_zsmul_continuous _ (continuous_apply g)

private theorem wave_ne_zero (x : Tor) : wave x ≠ 0 :=
  norm_pos_iff.mp (by rw [wave_norm]; exact one_pos)

private def kernelDen (a z : ℂ) : ℂ :=
  (2 * (z * a) - 1) * (2 - z * a)

private theorem kernelDen_identity (θ x : Tor) :
    (kernel (θ + x) : ℂ) * kernelDen (wave x) (wave θ) =
      wave θ * wave x := by
  let w := wave (θ + x)
  have hw : w * conj w = 1 := by
    change wave (θ + x) * conj (wave (θ + x)) = 1
    rw [← wave_sub, sub_self, wave_zero]
  have hre : (w.re : ℂ) * 2 = w + conj w := by
    apply Complex.ext <;> simp <;> ring
  have hden : (5 : ℂ) - 4 * (w.re : ℂ) ≠ 0 := by
    have hr : (5 : ℝ) - 4 * w.re ≠ 0 := by
      have h : 1 ≤ 5 - 4 * w.re := kernel_denom (θ + x)
      linarith
    exact_mod_cast hr
  have he : kernelDen (wave x) (wave θ) =
      ((5 : ℂ) - 4 * (w.re : ℂ)) * w := by
    unfold kernelDen
    rw [← wave_add]
    change (2 * w - 1) * (2 - w) = _
    linear_combination 2 * w * hre + 2 * hw
  rw [he, ← wave_add]
  change ((1 / (5 - 4 * w.re) : ℝ) : ℂ) *
    ((5 - 4 * (w.re : ℂ)) * w) = w
  push_cast
  rw [← mul_assoc, div_mul_cancel₀ _ hden, one_mul]

open Polynomial in
private theorem kernel_level_finite {ι : Type} [DecidableEq ι]
    (S : Finset ι) (a : ι → Tor) (ha : Function.Injective a)
    (c : ι → ℤ) (hc : ∃ j ∈ S, c j ≠ 0) (r : ℝ) :
    {θ : Tor | (∑ j ∈ S, (c j : ℝ) * kernel (θ + a j)) = r}.Finite := by
  classical
  let D : ι → Polynomial ℂ := fun j =>
    (C 2 * (X * C (wave (a j))) - 1) * (C 2 - X * C (wave (a j)))
  let P : Polynomial ℂ :=
    (∑ j ∈ S, C (c j : ℂ) * (X * C (wave (a j))) *
      ∏ l ∈ S.erase j, D l) - C (r : ℂ) * ∏ j ∈ S, D j
  have hD (z : ℂ) (j : ι) :
      eval z (D j) = kernelDen (wave (a j)) z := by
    simp [D, kernelDen] <;> ring
  have heval (z : ℂ) :
      eval z P =
        (∑ j ∈ S, (c j : ℂ) * (z * wave (a j)) *
          ∏ l ∈ S.erase j, kernelDen (wave (a l)) z) -
          (r : ℂ) * ∏ j ∈ S, kernelDen (wave (a j)) z := by
    change evalRingHom z P = _
    have hd (j : ι) : evalRingHom z (D j) = kernelDen (wave (a j)) z :=
      hD z j
    simp only [P, map_sub, map_sum, map_mul, map_prod, hd]
    simp only [coe_evalRingHom, eval_C, eval_X]
  obtain ⟨j, hj, hcj⟩ := hc
  let z₀ : ℂ := (1 / 2 : ℂ) / wave (a j)
  have hz₀ : z₀ * wave (a j) = 1 / 2 :=
    div_mul_cancel₀ _ (wave_ne_zero _)
  have hd₀ : kernelDen (wave (a j)) z₀ = 0 := by
    unfold kernelDen
    rw [hz₀]
    norm_num
  have hother (l : ι) (hl : l ≠ j) :
      kernelDen (wave (a l)) z₀ ≠ 0 := by
    unfold kernelDen
    apply mul_ne_zero
    · intro he
      have he' : z₀ * wave (a l) = 1 / 2 := by
        linear_combination he / 2
      have hz : z₀ ≠ 0 := by
        intro h
        rw [h, zero_mul] at hz₀
        norm_num at hz₀
      exact hl (ha (wave_injective (mul_left_cancel₀ hz (he'.trans hz₀.symm))))
    · intro he
      have hnorm := congrArg (fun w : ℂ => ‖w‖) (sub_eq_zero.mp he)
      have hz : ‖z₀‖ = 1 / 2 := by
        unfold z₀
        rw [norm_div, norm_div, wave_norm, norm_one]
        norm_num
      rw [norm_mul, hz, wave_norm] at hnorm
      norm_num at hnorm
  have hP : P ≠ 0 := by
    intro hzero
    have he := heval z₀
    have hprod : (∏ l ∈ S, kernelDen (wave (a l)) z₀) = 0 :=
      Finset.prod_eq_zero hj hd₀
    rw [hzero, eval_zero, hprod, mul_zero, sub_zero,
      Finset.sum_eq_single_of_mem j hj] at he
    · apply (mul_ne_zero
        (mul_ne_zero (Int.cast_ne_zero.mpr hcj : (c j : ℂ) ≠ 0)
          (show z₀ * wave (a j) ≠ 0 by rw [hz₀]; norm_num))
        (Finset.prod_ne_zero_iff.mpr
          (fun l hl => hother l (Finset.mem_erase.mp hl).1)))
      exact he.symm
    · intro l hl hlj
      have hj' : j ∈ S.erase l := Finset.mem_erase.mpr ⟨Ne.symm hlj, hj⟩
      rw [Finset.prod_eq_zero hj' hd₀, mul_zero]
  have hroot (θ : Tor)
      (hθ : (∑ j ∈ S, (c j : ℝ) * kernel (θ + a j)) = r) :
      eval (wave θ) P = 0 := by
    have hθ' :
        (∑ j ∈ S, (c j : ℂ) * (kernel (θ + a j) : ℂ)) = (r : ℂ) := by
      exact_mod_cast hθ
    rw [heval, sub_eq_zero, ← hθ', Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l hl
    rw [← Finset.mul_prod_erase S
      (fun u => kernelDen (wave (a u)) (wave θ)) hl]
    rw [← kernelDen_identity θ (a l)]
    ring
  have hfin : (↑P.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
  apply (hfin.preimage wave_injective.injOn).subset
  intro θ hθ
  change wave θ ∈ P.roots.toFinset
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
  exact hroot θ hθ

private theorem kernel_sum_avoid {ι : Type} [DecidableEq ι]
    (S : Finset ι) (a : ι → Tor) (ha : Function.Injective a)
    (c : ι → ℤ) (hc : ∃ j ∈ S, c j ≠ 0)
    (E : Set Tor) (hE : E.Countable) :
    ∀ᵐ θ ∂torLaw, circleMap
      (∑ j ∈ S, (c j : ℝ) * kernel (θ + a j)) ∉ E := by
  classical
  letI : Countable ↥E := hE.to_subtype
  let f : Tor → ℝ := fun θ => ∑ j ∈ S, (c j : ℝ) * kernel (θ + a j)
  let D : ↥E × ℤ → Set Tor := fun p =>
    {θ | f θ = (p.2 : ℝ) + circleLift p.1.1}
  have hD : (⋃ p, D p).Countable := by
    apply Set.countable_iUnion
    intro p
    exact (kernel_level_finite S a ha c hc
      ((p.2 : ℝ) + circleLift p.1.1)).countable
  have hbad : {θ | circleMap (f θ) ∈ E} ⊆ ⋃ p, D p := by
    intro θ hθ
    let z : ↥E := ⟨circleMap (f θ), hθ⟩
    have hz : circleMap (f θ - circleLift z.1) = 0 := by
      rw [map_sub, circleMap_circleLift]
      exact sub_self _
    have hmem : f θ - circleLift z.1 ∈
        AddSubgroup.zmultiples (1 : ℝ) := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      exact hz
    obtain ⟨n, hn⟩ := hmem
    have hn' : (n : ℝ) = f θ - circleLift z.1 := by
      simpa only [zsmul_eq_mul, mul_one] using hn
    apply Set.mem_iUnion.mpr
    refine ⟨(z, n), ?_⟩
    change f θ = (n : ℝ) + circleLift z.1
    rw [hn', sub_add_cancel]
  have hnull := (hD.mono hbad).measure_zero torLaw
  rw [ae_iff]
  simpa only [not_not, f] using hnull

private theorem kernel_moment_avoid {k : ℕ} (i : Fin k)
    (b : Lat k →+ Tor) (hb : Function.Injective b)
    (F : Finset (Lat k)) (c : Lat k → ℤ) (s : ℕ)
    (hnt : ∃ t : Lat k → Tor, siteForm F c (axisMono i s t) ≠ 0)
    (E : Set Tor) (hE : E.Countable)
    (m : ℤ) (hm : m ≠ 0) :
    ∀ᵐ θ ∂torLaw,
      m • siteForm F c (axisMono i s (axisKernel b θ)) ∉ E := by
  classical
  let S := F.image (dropCoord i)
  let a : Lat k → ℤ := fun y =>
    ∑ g ∈ F, if dropCoord i g = y then c g * (g i) ^ s else 0
  have he (t : Lat k → Tor) :
      siteForm F c (axisMono i s t) = ∑ y ∈ S, a y • t y := by
    change (∑ g ∈ F, c g • ((g i) ^ s : ℤ) • t (dropCoord i g)) = _
    simp only [a, Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g hg
    have hy : dropCoord i g ∈ S := Finset.mem_image_of_mem _ hg
    rw [Finset.sum_eq_single_of_mem (dropCoord i g) hy]
    · rw [if_pos rfl, mul_smul]
    · intro y _ hne
      rw [if_neg (Ne.symm hne), zero_smul]
  have ha : ∃ y ∈ S, a y ≠ 0 := by
    by_contra hn
    obtain ⟨t, ht⟩ := hnt
    apply ht
    rw [he]
    apply Finset.sum_eq_zero
    intro y hy
    have hz : a y = 0 := by
      by_contra hne
      exact hn ⟨y, hy, hne⟩
    rw [hz, zero_smul]
  obtain ⟨y, hy, hay⟩ := ha
  let w : Lat k → ℤ := fun v => m * a v
  have hw : ∃ v ∈ S, w v ≠ 0 := ⟨y, hy, mul_ne_zero hm hay⟩
  have hav := kernel_sum_avoid S b hb w hw E hE
  filter_upwards [hav] with θ hθ
  have heq :
      m • siteForm F c (axisMono i s (axisKernel b θ)) =
        circleMap (∑ v ∈ S, (w v : ℝ) * kernel (θ + b v)) := by
    rw [he, Finset.smul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [← mul_smul, ← zsmul_eq_mul, map_zsmul]
    rfl
  rw [heq]
  exact hθ

private theorem axis_character_cancel {k d : ℕ}
    (i : Fin k) {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (b : Lat k →+ Tor) (S : Fin k → X ≃ₜ X)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure (SkewSpace X d i)) [IsProbabilityMeasure ν]
    (hp : MeasurePreserving Prod.fst ν (μ.prod torLaw))
    (hi : MeasurePreserving (skewGenerators d i b S i) ν ν)
    (E : Set Tor)
    (havg : ∀ u : Tor → Tor, Continuous u → (∀ᵐ θ ∂torLaw, u θ ∉ E) →
      ∀ f : X × Tor → ℂ, Continuous f →
        Tendsto (fun N : ℕ =>
          ∫ θ, ∫ x, ‖twistedAverage (S i) u f N (x, θ)‖ ∂μ ∂torLaw)
          atTop (𝓝 0))
    (s : ℕ) (hs : s < d)
    (L : (Lat k → Tor) →+ Tor) (hL : Continuous L)
    (hgood : axisGood i b E s L)
    (f : X × Tor → ℂ) (hf : Continuous f) :
    (∫ z, f z.1 * wave (L (fieldValue b z)) ∂ν) = 0 := by
  let V := skewGenerators d i b S i
  have hfield : Continuous (fieldValue (X := X) (d := d) (i := i) b) :=
    continuous_pi (fun g => fieldValue_continuous b g)
  have hq (H : X × Tor → ℝ) (hH : Continuous H) :
      (∫ z, H z.1 ∂ν) = ∫ θ, ∫ x, H (x, θ) ∂μ ∂torLaw := by
    have he : (∫ z, H z.1 ∂ν) = ∫ x, H x ∂μ.prod torLaw := by
      rw [← hp.map_eq]
      exact (integral_map hp.measurable.aemeasurable
        hH.aestronglyMeasurable).symm
    rw [he]
    exact continuous_integral_prod_swap μ torLaw H hH
  have go (r s : ℕ) (hs : s < d) (hr : d - s = r)
      (L : (Lat k → Tor) →+ Tor) (hL : Continuous L)
      (hgood : axisGood i b E s L)
      (f : X × Tor → ℂ) (hf : Continuous f) :
      (∫ z, f z.1 * wave (L (fieldValue b z)) ∂ν) = 0 := by
    induction r generalizing s L f with
    | zero => omega
    | succ r ih =>
        let Y : SkewSpace X d i → ℂ := fun z => wave (L (fieldValue b z))
        have hY : Continuous Y := wave_continuous.comp (hL.comp hfield)
        by_cases htop : s + 1 = d
        · let D := axisDelta i 1 L
          have hD : Continuous D := axisDelta_continuous i 1 L hL
          have hg : axisGood i b E d D := by
            rw [← htop]
            exact axisGood_delta i b E s L hgood 1 (by decide)
          let u : Tor → Tor := fun θ => D (axisMono i d (axisKernel b θ))
          have hu : Continuous u :=
            hD.comp (axisMono_kernel_continuous i d b)
          have hue : ∀ᵐ θ ∂torLaw, u θ ∉ E := by
            simpa only [u, one_smul] using hg.2 1 (by decide)
          have heigen (z : SkewSpace X d i) :
              Y (V z) = wave (u z.1.2) * Y z := by
            have he : u z.1.2 =
                L (fieldValue b (V z)) - L (fieldValue b z) := by
              unfold u
              rw [← axis_field_zero b D hg.1 z]
              exact axis_delta_field b S z 1 L
            unfold Y
            rw [he, ← wave_add, sub_add_cancel]
          exact eigen_test_zero (S i) μ torLaw ν V hi Prod.fst hq
            (axis_base_step b S) u hu Y hY (fun _ => wave_norm _)
            heigen f hf continuous_fst (havg u hu hue f hf)
        · let H : SkewSpace X d i → ℂ := fun z => f z.1 * Y z
          have hH : Continuous H := (hf.comp continuous_fst).mul hY
          apply decorrelated_integral_zero ν V hi H hH
          intro n hn
          let f' : X × Tor → ℂ := fun x =>
            f ((S i)^[n] x.1, x.2) * conj (f x)
          have hf' : Continuous f' :=
            (hf.comp ((((S i).continuous.iterate n).comp continuous_fst).prodMk
              continuous_snd)).mul (Complex.continuous_conj.comp hf)
          have hnext : axisGood i b E (s + 1) (axisDelta i n L) :=
            axisGood_delta i b E s L hgood n hn
          have hzero := ih (s + 1) (by omega) (by omega)
            (axisDelta i n L) (axisDelta_continuous i n L hL)
            hnext f' hf'
          have he (z : SkewSpace X d i) :
              H (V^[n] z) * conj (H z) =
                f' z.1 * wave (axisDelta i n L (fieldValue b z)) := by
            unfold H Y f' V
            rw [axis_base_iterate, axis_delta_field, wave_sub, map_mul]
            ac_rfl
          simp_rw [he]
          exact hzero
  exact go (d - s) s hs rfl L hL hgood f hf

private theorem fibre_axis_unique {k d : ℕ} (hd : 1 ≤ d)
    (i : Fin k) {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (b : Lat k →+ Tor) (hb : Function.Injective b)
    (S : Fin k → X ≃ₜ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving (S i) μ μ)
    (ν₁ ν₂ : Measure (SkewSpace X d i))
    (hν₁ : IsProbabilityMeasure ν₁) (hν₂ : IsProbabilityMeasure ν₂)
    (hp₁ : MeasurePreserving Prod.fst ν₁
      (μ.prod (AddCircle.haarAddCircle (T := (1 : ℝ)))))
    (hp₂ : MeasurePreserving Prod.fst ν₂
      (μ.prod (AddCircle.haarAddCircle (T := (1 : ℝ)))))
    (hi₁ : MeasurePreserving (skewGenerators d i b S i) ν₁ ν₁)
    (hi₂ : MeasurePreserving (skewGenerators d i b S i) ν₂ ν₂) :
    ν₁ = ν₂ := by
  classical
  letI : IsProbabilityMeasure ν₁ := hν₁
  letI : IsProbabilityMeasure ν₂ := hν₂
  obtain ⟨E, hE, havg⟩ := twisted_average_exceptions (S i) μ hmp
  apply torus_tests_ext Prod.fst continuous_fst
    (fieldValue (X := X) (d := d) (i := i) b)
    (fun g => fieldValue_continuous b g)
    (fun z w he hfield =>
      fieldValue_ext b (congrArg Prod.fst he) (congrArg Prod.snd he) hfield)
    ν₁ ν₂
  intro F c f hf
  let L := siteForm F c
  have hL : Continuous L := siteForm_continuous F c
  change (∫ z, f z.1 * wave (L (fieldValue b z)) ∂ν₁) =
    ∫ z, f z.1 * wave (L (fieldValue b z)) ∂ν₂
  by_cases h : ∃ s : ℕ, s < d ∧
      ∃ t : Lat k → Tor, L (axisMono i s t) ≠ 0
  · let s := Nat.find h
    have hs : s < d ∧ ∃ t : Lat k → Tor, L (axisMono i s t) ≠ 0 :=
      Nat.find_spec h
    have hg : axisGood i b E s L := by
      constructor
      · intro r hr t
        by_contra hne
        exact Nat.find_min h hr ⟨lt_trans hr hs.1, t, hne⟩
      · exact kernel_moment_avoid i b hb F c s hs.2 E hE
    have h₁ := axis_character_cancel i b S μ ν₁ hp₁ hi₁ E
      (havg torLaw inferInstance) s hs.1 L hL hg f hf
    have h₂ := axis_character_cancel i b S μ ν₂ hp₂ hi₂ E
      (havg torLaw inferInstance) s hs.1 L hL hg f hf
    exact h₁.trans h₂.symm
  · have hlow (r : ℕ) (hr : r < d) (t : Lat k → Tor) :
        L (axisMono i r t) = 0 := by
      by_contra hne
      exact h ⟨r, hr, t, hne⟩
    let H : X × Tor → ℂ := fun x =>
      f x * wave (L (axisMono i d (axisKernel b x.2)))
    have hH : Continuous H :=
      hf.mul (wave_continuous.comp (hL.comp
        ((axisMono_kernel_continuous i d b).comp continuous_snd)))
    have he (z : SkewSpace X d i) :
        f z.1 * wave (L (fieldValue b z)) = H z.1 := by
      unfold H
      rw [axis_field_zero b L hlow z]
    simp_rw [he]
    have h₁ : (∫ z, H z.1 ∂ν₁) = ∫ x, H x ∂μ.prod torLaw := by
      rw [← hp₁.map_eq]
      exact (integral_map hp₁.measurable.aemeasurable
        hH.aestronglyMeasurable).symm
    have h₂ : (∫ z, H z.1 ∂ν₂) = ∫ x, H x ∂μ.prod torLaw := by
      rw [← hp₂.map_eq]
      exact (integral_map hp₂.measurable.aemeasurable
        hH.aestronglyMeasurable).symm
    exact h₁.trans h₂.symm

private theorem exists_unique_rotation {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    (i : Fin k) {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (S : Fin k → X ≃ₜ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hcomm : ∀ j₁ j₂ x, S j₁ (S j₂ x) = S j₂ (S j₁ x))
    (hmp : ∀ j, MeasurePreserving (S j) μ μ) :
    ∃ b : Lat k →+ Tor,
      ∀ ν₁ ν₂ : Measure (SkewSpace X d i),
        IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
        MeasurePreserving (fun z : SkewSpace X d i => z.1.1) ν₁ μ →
        MeasurePreserving (fun z : SkewSpace X d i => z.1.1) ν₂ μ →
        (∀ j, MeasurePreserving (skewGenerators d i b S j) ν₁ ν₁) →
        (∀ j, MeasurePreserving (skewGenerators d i b S j) ν₂ ν₂) →
        ν₁ = ν₂ := by
  classical
  obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ i := by
    by_cases hi : i.1 = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro he
      have he' := congrArg Fin.val he
      simp [hi] at he'
    · refine ⟨⟨0, by omega⟩, ?_⟩
      intro he
      exact hi (congrArg Fin.val he.symm)
  obtain ⟨E, hE, hrot⟩ :=
    base_rotation_exceptions (S j) μ (hmp j)
  obtain ⟨b, hbinj, hb⟩ := lattice_avoid k E hE
  let u := b (dropCoord i (basisVec j))
  have hu (m : ℤ) (hm : m ≠ 0) : m • u ∉ E := by
    unfold u
    rw [← map_zsmul]
    apply hb
    intro he
    apply hm
    simpa [Pi.smul_apply, dropCoord, basisVec, hj, zsmul_eq_mul]
      using congrFun he j
  have hbase (ν : Measure (SkewSpace X d i))
      (hν : IsProbabilityMeasure ν)
      (hp : MeasurePreserving (fun z : SkewSpace X d i => z.1.1) ν μ)
      (hv : MeasurePreserving (skewGenerators d i b S j) ν ν) :
      MeasurePreserving Prod.fst ν
        (μ.prod (AddCircle.haarAddCircle (T := (1 : ℝ)))) := by
    letI : IsProbabilityMeasure ν := hν
    have hf : Measurable (Prod.fst : SkewSpace X d i → X × Tor) :=
      measurable_fst
    refine ⟨hf, hrot u hu (ν.map Prod.fst) ?_ ?_ ?_⟩
    · constructor
      rw [Measure.map_apply hf MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
    · refine ⟨measurable_fst, ?_⟩
      rw [Measure.map_map measurable_fst hf]
      exact hp.map_eq
    · let R := baseGenerators i b S j
      change MeasurePreserving R (ν.map Prod.fst) (ν.map Prod.fst)
      refine ⟨R.continuous.measurable, ?_⟩
      rw [Measure.map_map R.continuous.measurable hf]
      change ν.map (Prod.fst ∘ skewGenerators d i b S j) = ν.map Prod.fst
      rw [← Measure.map_map hf hv.measurable, hv.map_eq]
  refine ⟨b, ?_⟩
  intro ν₁ ν₂ hν₁ hν₂ hp₁ hp₂ hv₁ hv₂
  exact fibre_axis_unique hd i b hbinj S μ (hmp i) ν₁ ν₂ hν₁ hν₂
    (hbase ν₁ hν₁ hp₁ (hv₁ j))
    (hbase ν₂ hν₂ hp₂ (hv₂ j))
    (hv₁ i) (hv₂ i)

/-- One-axis polynomial skew-product supply step (Section 5.1, Theorem 5.2):
given `k ≥ 2`, `d ≥ 1`, an axis `i : Fin k`, and a strictly ergodic compact metrizable
`ℤ^k`-system `(X, S_X, μ_X)`, there exists a strictly ergodic compact metrizable extension
`(X', S', μ')` with a continuous equivariant measure-preserving projection `proj : X' → X`,
transverse frequency `β : Lat (k - 1) → ℝ` (as `Fin k → ℝ` zero at `i`), and a continuous
observable `obs : X' → AddCircle (1 : ℝ)` together with the fiber coordinates
`(θ : X' → AddCircle 1, t : X' → (Fin k → ℤ) → Fin d → AddCircle 1)` satisfying:
1. `obs (actZ S' g x') = ((g i : ℝ) ^ d * c0 x' (dropCoord i g) + ∑_{s < d} (g i : ℝ) ^ s * t x' (dropCoord i g) s : AddCircle 1)`
   (explicit affine form in the bounded leading Poisson-kernel term `c0` and column parameters `t`,
   independent of other columns);
2. For any finite `F : Finset (Lat k)`, any `c : Lat k → ℤ`, and any bounded continuous
   `φ : X → ℂ`, if there exists a column `y : Lat k` (with `y i = 0`) such that
   `1 ≤ (F.filter (fun g => dropCoord i g = y)).card ≤ d` and `∃ g ∈ F, dropCoord i g = y ∧ c g ≠ 0`,
   then `∫ x', φ (proj x') * AddCircle.fourier (1 : ℤ) (∑ g ∈ F, c g • obs (actZ S' g x')) ∂μ' = 0`! -/
theorem exists_poly_skew_axis_extension {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) (i : Fin k)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (S_X : Fin k → X ≃ₜ X) (μ_X : Measure X) [IsProbabilityMeasure μ_X]
    (hcomm : ∀ j₁ j₂ x, S_X j₁ (S_X j₂ x) = S_X j₂ (S_X j₁ x))
    (hmp : ∀ j, MeasurePreserving (S_X j) μ_X μ_X)
    (hsupp : ∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ_X U)
    (huniq : ∀ ν : Measure X, IsProbabilityMeasure ν →
      (∀ j, MeasurePreserving (S_X j) ν ν) → ν = μ_X) :
    ∃ (X' : Type) (_ : TopologicalSpace X') (_ : CompactSpace X') (_ : T2Space X')
      (_ : SecondCountableTopology X') (_ : MeasurableSpace X') (_ : BorelSpace X')
      (S' : Fin k → X' ≃ₜ X') (μ' : Measure X') (_ : IsProbabilityMeasure μ')
      (proj : X' → X) (obs : X' → AddCircle (1 : ℝ))
      (c0 : X' → Lat k → ℝ) (t : X' → Lat k → Fin d → ℝ),
      (∀ j₁ j₂ x, S' j₁ (S' j₂ x) = S' j₂ (S' j₁ x)) ∧
      (∀ j, MeasurePreserving (S' j) μ' μ') ∧
      (∀ U : Set X', IsOpen U → U.Nonempty → 0 < μ' U) ∧
      (∀ ν : Measure X', IsProbabilityMeasure ν →
        (∀ j, MeasurePreserving (S' j) ν ν) → ν = μ') ∧
      Continuous proj ∧ MeasurePreserving proj μ' μ_X ∧
      (∀ j x, proj (S' j x) = S_X j (proj x)) ∧
      Continuous obs ∧
      (∀ x g, obs (actZ (fun j => (S' j).toMeasurableEquiv) g x) =
        (((g i : ℝ) ^ d * c0 x (dropCoord i g) +
          ∑ s : Fin d, (g i : ℝ) ^ s.1 * t x (dropCoord i g) s : ℝ) : AddCircle (1 : ℝ))) ∧
      (∀ x y, |c0 x y| ≤ 1) ∧
      (∀ x y s, 0 ≤ t x y s ∧ t x y s < 1) ∧
      (∀ (F : Finset (Lat k)) (c : Lat k → ℤ) (φ : X → ℂ), Continuous φ →
        (∃ y : Lat k,
          1 ≤ (F.filter (fun g => dropCoord i g = y)).card ∧
          (F.filter (fun g => dropCoord i g = y)).card ≤ d ∧
          ∃ g ∈ F, dropCoord i g = y ∧ c g ≠ 0) →
        ∫ x', φ (proj x') *
          AddCircle.fourier (T := (1 : ℝ)) (1 : ℤ)
            (∑ g ∈ F, c g • obs (actZ (fun j => (S' j).toMeasurableEquiv) g x')) ∂μ' = 0) := by
  classical
  obtain ⟨b, hb⟩ := exists_unique_rotation hk hd i S_X μ_X hcomm hmp
  obtain ⟨μ', hμ', hmp', hsupp', hproj, htrans⟩ :=
    skew_stationary_law d i b S_X μ_X hmp hsupp
  letI : IsProbabilityMeasure μ' := hμ'
  refine ⟨SkewSpace X d i, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    skewGenerators d i b S_X, μ', hμ',
    (fun z => z.1.1), (fun z => fieldValue b z 0),
    (fun z y => kernel (z.1.2 + b y)),
    (fun z y s => circleLift (fibreCoeffs z.2 y s)),
    skewGenerators_comm b S_X hcomm, hmp', hsupp', ?_,
    continuous_fst.comp continuous_fst, hproj, ?_,
    fieldValue_continuous b 0, ?_, ?_, ?_, ?_⟩
  · intro ν hν hνmp
    exact hb ν μ' hν hμ'
      (invariant_projection b S_X μ_X huniq ν hν hνmp)
      hproj hνmp hmp'
  · intro j z
    rfl
  · intro z g
    exact (field_orbit b S_X z g).trans (field_polynomial b z g)
  · intro z y
    exact kernel_bound _
  · intro z y s
    exact circleLift_bounds _
  · intro F c φ _ hF
    simp only [field_orbit]
    exact column_integral_zero b μ' htrans F c φ hF

/-- Product-form companion to `exists_poly_skew_axis_extension`: exposes the exact
independent fiber `(Y, S_Y, μ_Y)` such that the product system `(X × Y, S_X × S_Y, μ_X × μ_Y)`
is strictly ergodic (unique invariant probability measure with full support), while `obs`, `c0`, `t`
depend only on `Y` and satisfy the polynomial formula and Fourier column vanishing purely on `μ_Y`. -/
theorem exists_poly_skew_axis_product {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) (i : Fin k)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (S_X : Fin k → X ≃ₜ X) (μ_X : Measure X) [IsProbabilityMeasure μ_X]
    (hcomm : ∀ j₁ j₂ x, S_X j₁ (S_X j₂ x) = S_X j₂ (S_X j₁ x))
    (hmp : ∀ j, MeasurePreserving (S_X j) μ_X μ_X)
    (hsupp : ∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ_X U)
    (huniq : ∀ ν : Measure X, IsProbabilityMeasure ν →
      (∀ j, MeasurePreserving (S_X j) ν ν) → ν = μ_X) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (_ : SecondCountableTopology Y) (_ : MeasurableSpace Y) (_ : BorelSpace Y)
      (S_Y : Fin k → Y ≃ₜ Y) (μ_Y : Measure Y) (_ : IsProbabilityMeasure μ_Y)
      (obs : Y → AddCircle (1 : ℝ))
      (c0 : Y → Lat k → ℝ) (t : Y → Lat k → Fin d → ℝ),
      (∀ j₁ j₂ y, S_Y j₁ (S_Y j₂ y) = S_Y j₂ (S_Y j₁ y)) ∧
      (∀ j, MeasurePreserving (S_Y j) μ_Y μ_Y) ∧
      (∀ U : Set Y, IsOpen U → U.Nonempty → 0 < μ_Y U) ∧
      (∀ ν : Measure (X × Y), IsProbabilityMeasure ν →
        (∀ j, MeasurePreserving ((S_X j).prodCongr (S_Y j)) ν ν) → ν = μ_X.prod μ_Y) ∧
      Continuous obs ∧
      (∀ y g, obs (actZ (fun j => (S_Y j).toMeasurableEquiv) g y) =
        (((g i : ℝ) ^ d * c0 y (dropCoord i g) +
          ∑ s : Fin d, (g i : ℝ) ^ s.1 * t y (dropCoord i g) s : ℝ) : AddCircle (1 : ℝ))) ∧
      (∀ y u, |c0 y u| ≤ 1) ∧
      (∀ y u s, 0 ≤ t y u s ∧ t y u s < 1) ∧
      (∀ (F : Finset (Lat k)) (c : Lat k → ℤ),
        (∃ u : Lat k,
          1 ≤ (F.filter (fun g => dropCoord i g = u)).card ∧
          (F.filter (fun g => dropCoord i g = u)).card ≤ d ∧
          ∃ g ∈ F, dropCoord i g = u ∧ c g ≠ 0) →
        ∫ y, AddCircle.fourier (T := (1 : ℝ)) (1 : ℤ)
            (∑ g ∈ F, c g • obs (actZ (fun j => (S_Y j).toMeasurableEquiv) g y)) ∂μ_Y = 0) := by
  classical
  obtain ⟨b, hb⟩ := exists_unique_rotation hk hd i S_X μ_X hcomm hmp
  let S₀ : Fin k → PUnit ≃ₜ PUnit := fun _ => Homeomorph.refl PUnit
  let μ₀ : Measure PUnit := Measure.dirac PUnit.unit
  have hmp₀ : ∀ j, MeasurePreserving (S₀ j) μ₀ μ₀ := fun _ => MeasurePreserving.id μ₀
  have hsupp₀ : ∀ U : Set PUnit, IsOpen U → U.Nonempty → 0 < μ₀ U := by
    intro U _ ⟨u, hu⟩
    have hu' : PUnit.unit ∈ U := by simpa using hu
    simp [μ₀, hu']
  obtain ⟨μ_Y, hμY, hmpY, hsuppY, _, htransY⟩ :=
    skew_stationary_law d i b S₀ μ₀ hmp₀ hsupp₀
  letI : IsProbabilityMeasure μ_Y := hμY
  let S_Y : Fin k → SkewSpace PUnit d i ≃ₜ SkewSpace PUnit d i := skewGenerators d i b S₀
  let e : SkewSpace X d i ≃ₜ X × SkewSpace PUnit d i :=
    { toFun := fun z => (z.1.1, ((PUnit.unit, z.1.2), z.2))
      invFun := fun p => ((p.1, p.2.1.2), p.2.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨⟨PUnit.unit, _⟩, _⟩⟩ => rfl
      continuous_toFun :=
        (continuous_fst.comp continuous_fst).prodMk
          ((continuous_const.prodMk (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
      continuous_invFun :=
        (continuous_fst.prodMk (continuous_snd.comp (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd) }
  have hconj : ∀ j p,
      skewGenerators d i b S_X j (e.symm p) = e.symm (((S_X j).prodCongr (S_Y j)) p) := by
    intro j ⟨x, ⟨⟨_, θ⟩, f⟩⟩
    rfl
  have hprod_mp : ∀ j, MeasurePreserving ((S_X j).prodCongr (S_Y j)) (μ_X.prod μ_Y) (μ_X.prod μ_Y) :=
    fun j => (hmp j).prod (hmpY j)
  have hmap_mp : ∀ (ν : Measure (X × SkewSpace PUnit d i)), IsProbabilityMeasure ν →
      (∀ j, MeasurePreserving ((S_X j).prodCongr (S_Y j)) ν ν) →
      ∀ j, MeasurePreserving (skewGenerators d i b S_X j) (ν.map e.symm) (ν.map e.symm) := by
    intro ν hν hνmp j
    refine ⟨(skewGenerators d i b S_X j).continuous.measurable, ?_⟩
    rw [Measure.map_map (skewGenerators d i b S_X j).continuous.measurable e.symm.continuous.measurable]
    have hcomp : skewGenerators d i b S_X j ∘ e.symm =
        e.symm ∘ ((S_X j).prodCongr (S_Y j)) := funext (hconj j)
    rw [hcomp, ← Measure.map_map e.symm.continuous.measurable ((S_X j).prodCongr (S_Y j)).continuous.measurable,
      (hνmp j).map_eq]
  have hmap_prob : ∀ (ν : Measure (X × SkewSpace PUnit d i)), IsProbabilityMeasure ν →
      IsProbabilityMeasure (ν.map e.symm) := by
    intro ν hν
    letI : IsProbabilityMeasure ν := hν
    exact ⟨by rw [Measure.map_apply e.symm.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  refine ⟨SkewSpace PUnit d i, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    S_Y, μ_Y, hμY,
    (fun y => fieldValue b y 0),
    (fun y u => kernel (y.1.2 + b u)),
    (fun y u s => circleLift (fibreCoeffs y.2 u s)),
    skewGenerators_comm b S₀ (fun _ _ _ => rfl), hmpY, hsuppY, ?_,
    fieldValue_continuous b 0, ?_, ?_, ?_, ?_⟩
  · intro ν hν hνmp
    have h1 := hmap_prob ν hν
    have h2 := hmap_prob (μ_X.prod μ_Y) inferInstance
    have h1mp := hmap_mp ν hν hνmp
    have h2mp := hmap_mp (μ_X.prod μ_Y) inferInstance hprod_mp
    have heq : ν.map e.symm = (μ_X.prod μ_Y).map e.symm :=
      hb (ν.map e.symm) ((μ_X.prod μ_Y).map e.symm) h1 h2
        (invariant_projection b S_X μ_X huniq _ h1 h1mp)
        (invariant_projection b S_X μ_X huniq _ h2 h2mp)
        h1mp h2mp
    have hback := congrArg (Measure.map e) heq
    simp only [Measure.map_map e.continuous.measurable e.symm.continuous.measurable,
      show (e : SkewSpace X d i → _) ∘ (e.symm : _ → SkewSpace X d i) = id from funext e.apply_symm_apply,
      Measure.map_id] at hback
    exact hback
  · intro y g
    exact (field_orbit b S₀ y g).trans (field_polynomial b y g)
  · intro y u
    exact kernel_bound _
  · intro y u s
    exact circleLift_bounds _
  · intro F c hF
    simp only [S_Y, field_orbit]
    have h0 := column_integral_zero b μ_Y htransY F c (fun _ => (1 : ℂ)) hF
    simpa only [one_mul] using h0

end SimplexParity
end
