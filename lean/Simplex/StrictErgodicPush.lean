-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.EntropyCore
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory Finset BigOperators
namespace SimplexParity

private lemma cube_mem {k L : ℕ} (v : Lat k) :
    v ∈ latticeCube k L ↔ ∀ i, 0 ≤ v i ∧ v i < (L : ℤ) := by
  classical
  simp only [latticeCube, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨u, hu, rfl⟩ i
    change 0 ≤ (u i : ℤ) ∧ (u i : ℤ) < (L : ℤ)
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast hu i⟩
  · intro hv
    refine ⟨fun i => (v i).toNat, ?_, ?_⟩
    · intro i
      change (v i).toNat < L
      have := hv i
      omega
    · funext i
      exact Int.toNat_of_nonneg (hv i).1

private lemma cube_card (k L : ℕ) :
    (latticeCube k L).card = L ^ k := by
  classical
  have hi : Function.Injective (fun u : Fin k → ℕ => fun i => (u i : ℤ)) := by
    intro u v h
    funext i
    have hi : (u i : ℤ) = (v i : ℤ) := congrFun h i
    exact_mod_cast hi
  rw [latticeCube, Finset.card_image_of_injective _ hi]
  simp [Fintype.card_piFinset]

private def cubeMean {k : ℕ} (L : ℕ) (a : Lat k → ℝ) : ℝ :=
  ((L : ℝ) ^ k)⁻¹ * ∑ v ∈ latticeCube k L, a v

private def cubeRatio (k b L : ℕ) : ℝ :=
  ((L - b + 1 : ℕ) : ℝ) ^ k / (L : ℝ) ^ k

private lemma cubeRatio_tendsto (k b : ℕ) :
    Tendsto (cubeRatio k b) atTop (𝓝 1) := by
  have hd : Tendsto (fun L : ℕ => ((b : ℝ) - 1) / (L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun L : ℕ => (1 - ((b : ℝ) - 1) / (L : ℝ)) ^ k)
      atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hd).pow k
  apply ht.congr'
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop 1] with L hb hL
  have hL' : (L : ℝ) ≠ 0 := by positivity
  unfold cubeRatio
  rw [← div_pow, Nat.cast_add, Nat.cast_sub hb, Nat.cast_one]
  congr 1
  field_simp
  <;> ring

private lemma sum_remainder_bound {ι : Type*} [DecidableEq ι]
    (s t : Finset ι) (h : t ⊆ s) (a : ι → ℝ) (M : ℝ)
    (ha : ∀ i, |a i| ≤ M) :
    |(∑ i ∈ s, a i) - ∑ i ∈ t, a i| ≤
      ((s.card : ℝ) - (t.card : ℝ)) * M := by
  have he : (∑ i ∈ s, a i) - (∑ i ∈ t, a i) = ∑ i ∈ s \ t, a i :=
    (eq_sub_of_add_eq (Finset.sum_sdiff h)).symm
  rw [he]
  calc
    _ ≤ ∑ i ∈ s \ t, |a i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s \ t, M := Finset.sum_le_sum fun i _ => ha i
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset h,
        Nat.cast_sub (Finset.card_le_card h)]

private lemma cube_shift_bound {k L : ℕ} (hL : 2 ≤ L) (j : Fin k)
    (a : Lat k → ℝ) (M : ℝ) (ha : ∀ v, |a v| ≤ M) :
    |cubeMean L (fun v => a (v + Pi.single j (1 : ℤ))) - cubeMean L a| ≤
      (1 - cubeRatio k 2 L) * (2 * M) := by
  classical
  let e : Lat k := Pi.single j (1 : ℤ)
  let Q := latticeCube k L
  let R := latticeCube k (L - 2 + 1)
  have hr : R ⊆ Q := by
    intro v hv
    apply (cube_mem v).2
    intro i
    have hi := (cube_mem v).1 hv i
    omega
  have ht : R.image (fun v => v + e) ⊆ Q := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    apply (cube_mem _).2
    intro i
    have hi := (cube_mem u).1 hu i
    by_cases hij : i = j
    · simp only [Pi.add_apply, e, Pi.single_apply, if_pos hij]
      omega
    · simp only [Pi.add_apply, e, Pi.single_apply, if_neg hij]
      omega
  have hinj : Function.Injective (fun v : Lat k => v + e) :=
    fun _ _ h => add_right_cancel h
  have h₁ := sum_remainder_bound Q R hr (fun v => a (v + e)) M
    (fun v => ha (v + e))
  have h₂ := sum_remainder_bound Q (R.image (fun v => v + e)) ht a M ha
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h),
    Finset.card_image_of_injective _ hinj] at h₂
  have h₃ :
      |(∑ v ∈ Q, a (v + e)) - ∑ v ∈ Q, a v| ≤
        ((Q.card : ℝ) - (R.card : ℝ)) * M +
        ((Q.card : ℝ) - (R.card : ℝ)) * M := by
    apply (abs_sub_le _ (∑ v ∈ R, a (v + e)) _).trans
    rw [abs_sub_comm (∑ v ∈ R, a (v + e)) (∑ v ∈ Q, a v)]
    exact add_le_add h₁ h₂
  have hL' : (L : ℝ) ≠ 0 := by positivity
  change |((L : ℝ) ^ k)⁻¹ * (∑ v ∈ Q, a (v + e)) -
    ((L : ℝ) ^ k)⁻¹ * (∑ v ∈ Q, a v)| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((L : ℝ) ^ k)⁻¹)]
  apply (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ ((L : ℝ) ^ k)⁻¹)).trans
  dsimp [Q, R, cubeRatio]
  rw [cube_card, cube_card, Nat.cast_pow, Nat.cast_pow]
  apply le_of_eq
  field_simp
  <;> ring

private lemma lattice_induction {k : ℕ} (P : Lat k → Prop)
    (hzero : P 0)
    (hstep : ∀ (j : Fin k) (v : Lat k),
      P (v + Pi.single j (1 : ℤ)) ↔ P v) :
    ∀ v, P v := by
  classical
  have hs (w : Lat k) (j : Fin k) (a : ℤ) :
      P (w + a • Pi.single j (1 : ℤ)) ↔ P w := by
    have hn (u : Lat k) (n : ℕ) :
        P (u + (n : ℤ) • Pi.single j (1 : ℤ)) ↔ P u := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc]
        exact (hstep j _).trans ih
    cases a with
    | ofNat n => exact hn w n
    | negSucc n =>
      change P (w + (-((n + 1 : ℕ) : ℤ)) • Pi.single j (1 : ℤ)) ↔ P w
      rw [neg_smul]
      let t : Lat k := ((n + 1 : ℕ) : ℤ) • Pi.single j (1 : ℤ)
      have hh : P (w + -t) ↔ P (w + -t + t) :=
        (hn (w + -t) (n + 1)).symm
      have he : w + -t + t = w := by
        rw [add_assoc, neg_add_cancel, add_zero]
      rw [he] at hh
      exact hh
  intro v
  have hsum (s : Finset (Fin k)) :
      P (∑ j ∈ s, v j • Pi.single j (1 : ℤ)) := by
    induction s using Finset.induction_on with
    | empty => simpa using hzero
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, add_comm]
      exact (hs _ j (v j)).2 ih
  have he : (∑ j : Fin k, v j • Pi.single j (1 : ℤ)) = v := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp [Pi.smul_apply, zsmul_eq_mul]
    · intro j _ hji
      simp [Pi.smul_apply, Pi.single_apply, Ne.symm hji]
    · simp
  rw [← he]
  exact hsum Finset.univ

section Orbit

variable {k : ℕ} {X : Type} [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X]

private def cubeOrbit (S : Fin k → X ≃ₜ X) (v : Lat k) (x : X) : X :=
  actZ (fun j => (S j).toMeasurableEquiv) v x

private lemma cubeOrbit_zero (S : Fin k → X ≃ₜ X) :
    cubeOrbit S 0 = id := by
  let p : Fin k → Equiv.Perm X := fun j => (S j).toMeasurableEquiv
  have h (l : List (Fin k)) (x : X) :
      l.foldl (fun y j => (p j ^ (0 : ℤ)) y) x = x := by
    induction l generalizing x with
    | nil => rfl
    | cons i l ih => simp [List.foldl, ih]
  funext x
  exact h (List.finRange k) x

private lemma cubeOrbit_succ (S : Fin k → X ≃ₜ X)
    (hcomm : ∀ i j x, S i (S j x) = S j (S i x))
    (v : Lat k) (j : Fin k) (x : X) :
    cubeOrbit S (v + Pi.single j (1 : ℤ)) x = S j (cubeOrbit S v x) := by
  classical
  let p : Fin k → Equiv.Perm X := fun i => (S i).toMeasurableEquiv
  let e : Lat k := Pi.single j (1 : ℤ)
  let A (u : Lat k) := fun (y : X) (i : Fin k) => (p i ^ u i) y
  have hc (i : Fin k) : Commute (p j) (p i) := by
    change p j * p i = p i * p j
    apply Equiv.ext
    intro y
    exact hcomm j i y
  have hmove (l : List (Fin k)) (y : X) :
      l.foldl (A v) (p j y) = p j (l.foldl (A v) y) := by
    induction l generalizing y with
    | nil => rfl
    | cons i l ih =>
      simp only [List.foldl_cons]
      have he : A v (p j y) i = p j (A v y i) := by
        exact congrArg (fun q : Equiv.Perm X => q y)
          ((hc i).zpow_right (v i)).eq.symm
      rw [he, ih]
  have hfold (l : List (Fin k)) (hl : l.Nodup) (y : X) :
      l.foldl (A (v + e)) y =
        if j ∈ l then p j (l.foldl (A v) y) else l.foldl (A v) y := by
    induction l generalizing y with
    | nil => simp
    | cons i l ih =>
      obtain ⟨hi, htail⟩ := List.nodup_cons.mp hl
      simp only [List.foldl_cons]
      by_cases hij : j = i
      · subst i
        rw [ih htail, if_neg hi, if_pos (by simp)]
        have he : A (v + e) y j = p j (A v y j) := by
          have hv : (v + e) j = 1 + v j := by
            simp [e, add_comm]
          dsimp only [A]
          rw [hv, zpow_add, zpow_one]
          rfl
        rw [he, hmove]
      · have he : A (v + e) y i = A v y i := by
          simp [A, e, Pi.single_apply, Ne.symm hij]
        rw [he, ih htail]
        simp [hij]
  have h := hfold (List.finRange k) (List.nodup_finRange k) x
  rw [if_pos (by simp)] at h
  exact h

private lemma shift_addition (g h : Lat k) (w : BinField k) :
    shift g (shift h w) = shift (g + h) w := by
  funext i
  simp [shift, add_assoc]

private lemma shift_zero (w : BinField k) :
    shift 0 w = w := by
  funext i
  simp [shift]

private lemma shift_continuous (g : Lat k) : Continuous (shift g) := by
  exact continuous_pi fun i => continuous_apply (i + g)

private lemma orbit_properties (S : Fin k → X ≃ₜ X)
    (μ : Measure X)
    (hcomm : ∀ i j x, S i (S j x) = S j (S i x))
    (hmp : ∀ j, MeasurePreserving (S j) μ μ)
    (π : X → BinField k)
    (heq : ∀ j : Fin k, ∀ x : X, π (S j x) = shift (Pi.single j (1 : ℤ)) (π x)) :
    ∀ v : Lat k, Continuous (cubeOrbit S v) ∧
      MeasurePreserving (cubeOrbit S v) μ μ ∧
      ∀ x, π (cubeOrbit S v x) = shift v (π x) := by
  apply lattice_induction
  · rw [cubeOrbit_zero]
    exact ⟨continuous_id, MeasurePreserving.id μ, fun x => (shift_zero (π x)).symm⟩
  · intro j v
    let e : Lat k := Pi.single j (1 : ℤ)
    have hs : cubeOrbit S (v + e) = (S j) ∘ cubeOrbit S v :=
      funext (cubeOrbit_succ S hcomm v j)
    have hi : cubeOrbit S v = (S j).symm ∘ cubeOrbit S (v + e) := by
      funext x
      simp [hs]
    have hinv : MeasurePreserving (S j).symm μ μ := by
      refine ⟨(S j).symm.continuous.measurable, ?_⟩
      calc
        μ.map (S j).symm = (μ.map (S j)).map (S j).symm :=
          congrArg (Measure.map (S j).symm) (hmp j).map_eq.symm
        _ = μ := by
          rw [Measure.map_map (S j).symm.continuous.measurable
            (S j).continuous.measurable]
          have hh : (S j).symm ∘ (S j) = id := by
            funext x
            simp
          rw [hh, Measure.map_id]
    constructor
    · rintro ⟨hc, hm, hp⟩
      refine ⟨by rw [hi]; exact (S j).symm.continuous.comp hc,
        by rw [hi]; exact hinv.comp hm, ?_⟩
      intro x
      have hh : shift e (π (cubeOrbit S v x)) = shift e (shift v (π x)) := by
        rw [← heq j, ← cubeOrbit_succ S hcomm v j, hp,
          shift_addition, add_comm e v]
      have hh' := congrArg (shift (-e)) hh
      simpa only [shift_addition (-e) e, neg_add_cancel, shift_zero] using hh'
    · rintro ⟨hc, hm, hp⟩
      refine ⟨by rw [hs]; exact (S j).continuous.comp hc,
        by rw [hs]; exact (hmp j).comp hm, ?_⟩
      intro x
      rw [cubeOrbit_succ S hcomm, heq, hp, shift_addition, add_comm]

end Orbit

private lemma continuous_bound {X : Type} [TopologicalSpace X] [CompactSpace X]
    (g : X → ℝ) (hg : Continuous g) :
    ∃ M : ℝ, ∀ x, |g x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨M, fun x => ?_⟩
  simpa only [Real.norm_eq_abs] using hM x (Set.mem_univ x)

private lemma closed_finite_union {X ι : Type} [TopologicalSpace X]
    (s : Finset ι) (A : ι → Set X) (hA : ∀ i ∈ s, IsClosed (A i)) :
    IsClosed (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have he : (⋃ j ∈ insert i s, A j) = A i ∪ ⋃ j ∈ s, A j := by
      ext x
      simp
    rw [he]
    exact (hA i (Finset.mem_insert_self _ _)).union
      (ih fun j hj => hA j (Finset.mem_insert_of_mem hj))

private lemma nested_open_levels {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (F O : Set X) (hF : IsClosed F) (hO : IsOpen O) (hFO : F ⊆ O)
    (a : ℕ → ℝ) :
    ∃ U : ℕ → Set X,
      (∀ i, IsOpen (U i) ∧ F ⊆ U i ∧ closure (U i) ⊆ O) ∧
      ∀ i j, a i < a j → closure (U j) ⊆ U i := by
  classical
  let ok (n : ℕ) (U : ℕ → Set X) : Prop :=
    (∀ i, i < n → IsOpen (U i) ∧ F ⊆ U i ∧ closure (U i) ⊆ O) ∧
    ∀ i, i < n → ∀ j, j < n → a i < a j → closure (U j) ⊆ U i
  let D (n : ℕ) := {U : ℕ → Set X // ok n U}
  have step (n : ℕ) (u : D n) :
      ∃ v : D (n + 1), ∀ i, i < n → v.1 i = u.1 i := by
    let U := u.1
    have hu : ok n U := u.2
    let s := (Finset.range n).filter fun i => a n < a i
    let t := (Finset.range n).filter fun i => a i < a n
    let C := ⋃ i ∈ s, closure (U i)
    let E := ⋃ i ∈ t, (U i)ᶜ
    have hs (i : ℕ) (hi : i ∈ s) : i < n ∧ a n < a i := by
      simpa only [s, Finset.mem_filter, Finset.mem_range] using hi
    have ht (i : ℕ) (hi : i ∈ t) : i < n ∧ a i < a n := by
      simpa only [t, Finset.mem_filter, Finset.mem_range] using hi
    have hC : IsClosed C :=
      closed_finite_union s (fun i => closure (U i)) (fun _ _ => isClosed_closure)
    have hE : IsClosed E :=
      closed_finite_union t (fun i => (U i)ᶜ)
        (fun i hi => (hu.1 i (ht i hi).1).1.isClosed_compl)
    have hsub : F ∪ C ⊆ O \ E := by
      intro x hx
      constructor
      · rcases hx with hx | hx
        · exact hFO hx
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
          obtain ⟨his, hi⟩ := Set.mem_iUnion.mp hi
          exact (hu.1 i (hs i his).1).2.2 hi
      · intro hxE
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxE
        obtain ⟨hjt, hj⟩ := Set.mem_iUnion.mp hj
        apply hj
        rcases hx with hx | hx
        · exact (hu.1 j (ht j hjt).1).2.1 hx
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
          obtain ⟨his, hi⟩ := Set.mem_iUnion.mp hi
          exact hu.2 j (ht j hjt).1 i (hs i his).1
            ((ht j hjt).2.trans (hs i his).2) hi
    obtain ⟨W, hW, hFW, hWO⟩ :=
      normal_exists_closure_subset (hF.union hC) (hO.inter hE.isOpen_compl) hsub
    have hleft (i : ℕ) (hi : i < n) (hai : a n < a i) :
        closure (U i) ⊆ W := by
      intro x hx
      apply hFW
      right
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hai⟩, hx⟩⟩
    have hright (i : ℕ) (hi : i < n) (hai : a i < a n) :
        closure W ⊆ U i := by
      intro x hx
      by_contra hn
      exact (hWO hx).2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hai⟩, hn⟩⟩)
    let V : ℕ → Set X := fun i => if i = n then W else U i
    have hnew : V n = W := if_pos rfl
    have hold (i : ℕ) (hi : i < n) : V i = U i := if_neg hi.ne
    have hv : ok (n + 1) V := by
      constructor
      · intro i hi
        by_cases hin : i = n
        · subst i
          rw [hnew]
          exact ⟨hW, fun _ hx => hFW (Or.inl hx), fun _ hx => (hWO hx).1⟩
        · have hi' : i < n := by omega
          rw [hold i hi']
          exact hu.1 i hi'
      · intro i hi j hj hij
        by_cases hin : i = n
        · subst i
          have hj' : j < n := by
            have : j ≠ n := by
              intro he
              subst j
              exact lt_irrefl _ hij
            omega
          rw [hnew, hold j hj']
          exact hleft j hj' hij
        · have hi' : i < n := by omega
          rw [hold i hi']
          by_cases hjn : j = n
          · subst j
            rw [hnew]
            exact hright i hi' hij
          · have hj' : j < n := by omega
            rw [hold j hj']
            exact hu.2 i hi' j hj' hij
    exact ⟨⟨V, hv⟩, hold⟩
  let init : D 0 := ⟨fun _ => ∅, by simp [ok]⟩
  let seq : ∀ n, D n :=
    Nat.rec (motive := D) init (fun n u => (step n u).choose)
  have hstep (n i : ℕ) (hi : i < n) :
      (seq (n + 1)).1 i = (seq n).1 i :=
    (step n (seq n)).choose_spec i hi
  let U : ℕ → Set X := fun i => (seq (i + 1)).1 i
  have hstable (i n : ℕ) (hi : i < n) : (seq n).1 i = U i := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hin : i = n
      · subst n
        rfl
      · have hi' : i < n := by omega
        exact (hstep n i hi').trans (ih hi')
  refine ⟨U, ?_, ?_⟩
  · intro i
    have h : ok (i + 1) (seq (i + 1)).1 := (seq (i + 1)).2
    exact h.1 i (by omega)
  · intro i j hij
    let n := i + j + 1
    have hi : i < n := by dsimp [n]; omega
    have hj : j < n := by dsimp [n]; omega
    have h : ok n (seq n).1 := (seq n).2
    rw [← hstable i n hi, ← hstable j n hj]
    exact h.2 i hi j hj hij

private lemma continuous_separator {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (F O : Set X) (hF : IsClosed F) (hO : IsOpen O) (hFO : F ⊆ O) :
    ∃ f : X → ℝ, Continuous f ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x ∈ F, f x = 1) ∧ (∀ x ∉ O, f x = 0) := by
  classical
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  let a : ℕ → ℝ := fun n =>
    if 0 < (q n : ℝ) ∧ (q n : ℝ) < 1 then (q n : ℝ) else 1 / 2
  have ha (n : ℕ) : 0 < a n ∧ a n < 1 := by
    unfold a
    split
    · assumption
    · norm_num
  have hd (u v : ℝ) (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u < v) :
      ∃ i, u < a i ∧ a i < v := by
    obtain ⟨r, hr, hr'⟩ := exists_rat_btwn huv
    obtain ⟨i, rfl⟩ := hq r
    have hh : 0 < (q i : ℝ) ∧ (q i : ℝ) < 1 :=
      ⟨hu.trans_lt hr, hr'.trans_le hv⟩
    refine ⟨i, ?_⟩
    simpa only [a, if_pos hh] using And.intro hr hr'
  obtain ⟨U, hU, hnest⟩ := nested_open_levels F O hF hO hFO a
  let A (x : X) : Set ℝ := insert 0 {r | ∃ i, x ∈ U i ∧ a i = r}
  let f (x : X) := sSup (A x)
  have hzero (x : X) : (0 : ℝ) ∈ A x := Set.mem_insert _ _
  have hne (x : X) : (A x).Nonempty := ⟨0, hzero x⟩
  have hbd (x : X) : BddAbove (A x) := by
    refine ⟨1, ?_⟩
    intro r hr
    rcases Set.mem_insert_iff.mp hr with rfl | hr
    · exact zero_le_one
    · obtain ⟨i, _, rfl⟩ := hr
      exact (ha i).2.le
  have hlo (x : X) : 0 ≤ f x := le_csSup (hbd x) (hzero x)
  have hmem (x : X) (i : ℕ) (hi : x ∈ U i) : a i ≤ f x := by
    apply le_csSup (hbd x)
    exact Set.mem_insert_iff.mpr (Or.inr ⟨i, hi, rfl⟩)
  have hle (x : X) (b : ℝ) (hb : 0 ≤ b)
      (h : ∀ i, x ∈ U i → a i ≤ b) : f x ≤ b := by
    apply csSup_le (hne x)
    intro r hr
    rcases Set.mem_insert_iff.mp hr with rfl | hr
    · exact hb
    · obtain ⟨i, hi, rfl⟩ := hr
      exact h i hi
  have hhi (x : X) : f x ≤ 1 :=
    hle x 1 zero_le_one fun i _ => (ha i).2.le
  refine ⟨f, ?_, fun x => ⟨hlo x, hhi x⟩, ?_, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_order.mpr
    constructor
    · intro b hb
      by_cases hb0 : b < 0
      · exact Filter.Eventually.of_forall fun y => hb0.trans_le (hlo y)
      have hex : ∃ i, x ∈ U i ∧ b < a i := by
        by_contra hn
        apply (not_le_of_gt hb)
        apply hle x b (le_of_not_gt hb0)
        intro i hi
        exact le_of_not_gt fun h => hn ⟨i, hi, h⟩
      obtain ⟨i, hi, hbi⟩ := hex
      filter_upwards [(hU i).1.mem_nhds hi] with y hy
      exact hbi.trans_le (hmem y i hy)
    · intro b hb
      by_cases hb1 : 1 < b
      · exact Filter.Eventually.of_forall fun y => (hhi y).trans_lt hb1
      obtain ⟨i, hi, hib⟩ := hd (f x) b (hlo x) (le_of_not_gt hb1) hb
      obtain ⟨j, hj, hji⟩ := hd (f x) (a i) (hlo x) (ha i).2.le hi
      have hx : x ∈ (closure (U i))ᶜ := by
        intro hx
        exact (not_le_of_gt hj) (hmem x j (hnest j i hji hx))
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      apply lt_of_le_of_lt _ hib
      apply hle y (a i) (ha i).1.le
      intro j hj
      by_contra hn
      exact hy (subset_closure (hnest i j (lt_of_not_ge hn) (subset_closure hj)))
  · intro x hx
    apply le_antisymm (hhi x)
    by_contra hn
    obtain ⟨i, hi, _⟩ := hd (f x) 1 (hlo x) le_rfl (lt_of_not_ge hn)
    exact (not_le_of_gt hi) (hmem x i ((hU i).2.1 hx))
  · intro x hx
    apply le_antisymm _ (hlo x)
    apply hle x 0 le_rfl
    intro i hi
    exact False.elim (hx ((hU i).2.2 (subset_closure hi)))

private lemma compact_probability_t2 {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] :
    T2Space (ProbabilityMeasure X) := by
  classical
  letI : HasOuterApproxClosed X := by
    refine ⟨fun F hF => ?_⟩
    obtain ⟨B, hBc, _, hB⟩ := TopologicalSpace.exists_countable_basis X
    let D := {V : Set X | V ∈ B ∧ closure V ⊆ Fᶜ}
    have hD : D.Countable := hBc.mono fun _ h => h.1
    letI : Countable D := hD.to_subtype
    obtain ⟨s, hs⟩ := exists_surjective_nat (Finset D)
    let T (n : ℕ) := (Finset.range n).biUnion s
    let C (n : ℕ) := ⋃ V ∈ T n, closure (V : Set X)
    have hC (n : ℕ) : IsClosed (C n) :=
      closed_finite_union (T n) (fun V => closure (V : Set X))
        (fun _ _ => isClosed_closure)
    have hsub (n : ℕ) : F ⊆ (C n)ᶜ := by
      intro x hx hxC
      obtain ⟨V, hV⟩ := Set.mem_iUnion.mp hxC
      obtain ⟨_, hV⟩ := Set.mem_iUnion.mp hV
      exact V.property.2 hV hx
    have hcov (x : X) (hx : x ∉ F) :
        ∀ᶠ n in atTop, x ∈ C n := by
      have hx' : ({x} : Set X) ⊆ Fᶜ := Set.singleton_subset_iff.mpr hx
      obtain ⟨O, hO, hxO, hOF⟩ :=
        normal_exists_closure_subset isClosed_singleton hF.isOpen_compl hx'
      obtain ⟨V, hV, hxV, hVO⟩ :=
        hB.exists_subset_of_mem_open (hxO (Set.mem_singleton x)) hO
      let d : D := ⟨V, hV, (closure_mono hVO).trans hOF⟩
      obtain ⟨i, hi⟩ := hs {d}
      filter_upwards [eventually_ge_atTop (i + 1)] with n hn
      have hd : d ∈ T n := by
        apply Finset.mem_biUnion.mpr
        refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
        rw [hi]
        exact Finset.mem_singleton_self _
      exact Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨hd, subset_closure hxV⟩⟩
    choose f hf using fun n =>
      continuous_separator F (C n)ᶜ hF (hC n).isOpen_compl (hsub n)
    let u (n : ℕ) (x : X) : NNReal := ⟨f n x, ((hf n).2.1 x).1⟩
    have hu (n : ℕ) : Continuous (u n) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      change ∀ᶠ y in 𝓝 x, dist (f n y) (f n x) < ε
      exact Metric.tendsto_nhds.mp ((hf n).1.tendsto x) ε hε
    let g (n : ℕ) : BoundedContinuousFunction X NNReal :=
      ⟨⟨u n, hu n⟩, by
        refine ⟨2, ?_⟩
        intro x y
        change dist (f n x) (f n y) ≤ (2 : ℝ)
        rw [Real.dist_eq]
        obtain ⟨hx, hx'⟩ := (hf n).2.1 x
        obtain ⟨hy, hy'⟩ := (hf n).2.1 y
        exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
    refine ⟨g, ?_, ?_, ?_⟩
    · intro n x
      change f n x ≤ (1 : ℝ)
      exact ((hf n).2.1 x).2
    · intro n x hx
      change (1 : ℝ) ≤ f n x
      exact ((hf n).2.2.1 x hx).ge
    · apply tendsto_pi_nhds.mpr
      intro x
      apply (tendsto_const_nhds
        (x := F.indicator (fun _ => (1 : NNReal)) x)).congr'
      by_cases hx : x ∈ F
      · apply Filter.Eventually.of_forall
        intro n
        rw [Set.indicator_of_mem hx]
        apply dist_eq_zero.mp
        change dist (1 : ℝ) (f n x) = 0
        rw [(hf n).2.2.1 x hx, dist_self]
      · filter_upwards [hcov x hx] with n hn
        rw [Set.indicator_of_notMem hx]
        apply dist_eq_zero.mp
        change dist (0 : ℝ) (f n x) = 0
        rw [(hf n).2.2.2 x (fun h => h hn), dist_self]
  infer_instance

private lemma probability_test_ext {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ g : X → ℝ, Continuous g → (∫ x, g x ∂μ) = ∫ x, g x ∂ν) :
    μ = ν := by
  let a : ProbabilityMeasure X := ⟨μ, inferInstance⟩
  let b : ProbabilityMeasure X := ⟨ν, inferInstance⟩
  have hab : Tendsto (fun _ : ℕ => a) atTop (𝓝 b) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    change Tendsto (fun _ : ℕ => ∫ x, g x ∂μ) atTop (𝓝 (∫ x, g x ∂ν))
    rw [← h g g.continuous]
    exact tendsto_const_nhds
  letI : T2Space (ProbabilityMeasure X) := compact_probability_t2
  have he : a = b := tendsto_nhds_unique tendsto_const_nhds hab
  exact congrArg (fun p : ProbabilityMeasure X => (p : Measure X)) he

private lemma sample_probability {k L : ℕ} (hL : 1 ≤ L)
    {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (y : Lat k → X) :
    ∃ σ : Measure X, IsProbabilityMeasure σ ∧
      ∀ g : X → ℝ, Measurable g →
        (∫ x, g x ∂σ) = cubeMean L (fun v => g (y v)) := by
  classical
  let Q := latticeCube k L
  let D : Lat k → Measure X := fun v => Measure.dirac (y v)
  have hmass (s : Finset (Lat k)) :
      (∑ v ∈ s, D v) Set.univ = (s.card : ENNReal) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert v s hv ih =>
      rw [Finset.sum_insert hv, Measure.add_apply, ih,
        Finset.card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
      simp [D, add_comm]
  have hcard : Q.card = L ^ k := cube_card k L
  have hpos : 0 < Q.card := by
    rw [hcard]
    positivity
  have hn : (Q.card : ENNReal) ≠ 0 := by
    exact_mod_cast hpos.ne'
  refine ⟨(Q.card : ENNReal)⁻¹ • ∑ v ∈ Q, D v, ⟨?_⟩, ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul, hmass]
    exact ENNReal.inv_mul_cancel hn (by simp)
  · intro g hg
    rw [integral_smul_measure, integral_finsetSum_measure]
    · simp [D, cubeMean, Q, cube_card, ENNReal.toReal_inv]
    · intro v _
      change Integrable g (Measure.dirac (y v))
      exact integrable_dirac (by simp)

private lemma ennreal_add_le_from_below {a b c : ENNReal}
    (hbc : b ≤ c) (h : ∀ d : ENNReal, d < a → d + b ≤ c) :
    a + b ≤ c := by
  by_cases ha : a = 0
  · simpa [ha] using hbc
  have ha' : 0 < a := pos_iff_ne_zero.mpr ha
  letI : Nonempty (Set.Iio a) := ⟨⟨0, ha'⟩⟩
  have he : a ≤ ⨆ d : Set.Iio a, (d : ENNReal) := by
    by_contra hn
    obtain ⟨d, hd, hd'⟩ := exists_between (lt_of_not_ge hn)
    exact (not_le_of_gt hd)
      (le_iSup (fun z : Set.Iio a => (z : ENNReal)) ⟨d, hd'⟩)
  refine (add_le_add he (le_refl b)).trans ?_
  rw [ENNReal.iSup_add]
  exact iSup_le fun d => h d d.property

private lemma regular_open_measure {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (m : Set X → ENNReal)
    (hzero : m ∅ = 0) (hone : m Set.univ = 1)
    (hmono : Monotone m)
    (hcount : ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) →
      m (⋃ n, U n) ≤ ∑' n, m (U n))
    (hdisj : ∀ U V : Set X, IsOpen U → IsOpen V → Disjoint U V →
      m U + m V ≤ m (U ∪ V))
    (hinner : ∀ U : Set X, IsOpen U →
      m U ≤ ⨆ (V : Set X) (_ : IsOpen V) (_ : closure V ⊆ U), m V) :
    ∃ ρ : Measure X, IsProbabilityMeasure ρ ∧
      ∀ U : Set X, IsOpen U → ρ U = m U := by
  classical
  let cost (A : Set X) : ENNReal := if IsOpen A then m A else ⊤
  have hc0 : cost ∅ = 0 := by simp [cost, hzero]
  have htop (A : Set X) (hA : ¬ IsOpen A) : cost A = ⊤ := by
    simp [cost, hA]
  let r := OuterMeasure.ofFunction cost hc0
  have hupper (U : Set X) (hU : IsOpen U) : r U ≤ m U := by
    have h : r U ≤ cost U := OuterMeasure.ofFunction_le U
    simpa only [cost, if_pos hU] using h
  have hlower (A : Set X) (d : ENNReal)
      (hd : ∀ O : Set X, IsOpen O → A ⊆ O → d ≤ m O) :
      d ≤ r A := by
    dsimp only [r]
    rw [OuterMeasure.ofFunction_eq_iInf_mem cost hc0 (P := IsOpen) htop A]
    refine le_iInf fun t => le_iInf fun ht => le_iInf fun hAt => ?_
    refine (hd _ (isOpen_iUnion ht) hAt).trans ((hcount t ht).trans ?_)
    apply ENNReal.tsum_le_tsum
    intro i
    simp only [cost, if_pos (ht i), le_refl]
  have heq (U : Set X) (hU : IsOpen U) : r U = m U := by
    refine le_antisymm (hupper U hU) (hlower U (m U) ?_)
    exact fun _ _ h => hmono h
  have hcar : ‹MeasurableSpace X› ≤ r.caratheodory := by
    have hb : ‹MeasurableSpace X› = borel X := BorelSpace.measurable_eq
    rw [hb]
    apply MeasurableSpace.generateFrom_le
    intro U hU
    change IsOpen U at hU
    change ∀ A : Set X, r A = r (A ∩ U) + r (A \ U)
    intro A
    apply le_antisymm
    · have hsub : A ⊆ (A ∩ U) ∪ (A \ U) := by
        intro x hx
        by_cases hxU : x ∈ U
        · exact Or.inl ⟨hx, hxU⟩
        · exact Or.inr ⟨hx, hxU⟩
      exact (measure_mono hsub).trans (measure_union_le _ _)
    · apply hlower
      intro O hO hAO
      have hAU : A ∩ U ⊆ O ∩ U := fun _ hx => ⟨hAO hx.1, hx.2⟩
      have hleft : r (A ∩ U) ≤ m (O ∩ U) :=
        (measure_mono hAU).trans (hupper _ (hO.inter hU))
      have hright : r (A \ U) ≤ m O :=
        (measure_mono (Set.diff_subset.trans hAO)).trans (hupper O hO)
      apply ennreal_add_le_from_below hright
      intro d hd
      have hlt := lt_of_lt_of_le hd
        (hleft.trans (hinner (O ∩ U) (hO.inter hU)))
      obtain ⟨V, hv⟩ := lt_iSup_iff.mp hlt
      obtain ⟨hV, hv⟩ := lt_iSup_iff.mp hv
      obtain ⟨hcl, hv⟩ := lt_iSup_iff.mp hv
      have hsub : A \ U ⊆ O \ closure V := by
        intro x hx
        exact ⟨hAO hx.1, fun h => hx.2 (hcl h).2⟩
      have ho : IsOpen (O \ closure V) :=
        hO.inter isClosed_closure.isOpen_compl
      have hr : r (A \ U) ≤ m (O \ closure V) :=
        (measure_mono hsub).trans (hupper _ ho)
      have hd' : Disjoint V (O \ closure V) := by
        apply Set.disjoint_left.mpr
        intro x hx hx'
        exact hx'.2 (subset_closure hx)
      have hcov : V ∪ (O \ closure V) ⊆ O := by
        intro x hx
        rcases hx with hx | hx
        · exact (hcl (subset_closure hx)).1
        · exact hx.1
      exact (add_le_add hv.le hr).trans
        ((hdisj V _ hV ho hd').trans (hmono hcov))
  let ρ : Measure X := r.toMeasure hcar
  have hρ (U : Set X) (hU : IsOpen U) : ρ U = m U := by
    have ht : ρ U = r U := by
      exact toMeasure_apply r hcar hU.measurableSet
    exact ht.trans (heq U hU)
  refine ⟨ρ, ⟨?_⟩, hρ⟩
  exact (hρ Set.univ isOpen_univ).trans hone

private lemma open_mass_of_basis_limit {X ι : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    (W : ι → Set X) (hW : ∀ i, IsOpen (W i))
    (hsep : ∀ C U : Set X, IsClosed C → IsOpen U → C ⊆ U →
      ∃ i, C ⊆ W i ∧ closure (W i) ⊆ U)
    (σ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (σ n)]
    (p : ι → ENNReal)
    (hp : ∀ i, Tendsto (fun n => σ n (W i)) atTop (𝓝 (p i))) :
    ∃ ρ : Measure X, IsProbabilityMeasure ρ ∧
      ∀ U : Set X, IsOpen U → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, (ρ U).toReal ≤ (σ n U).toReal + ε := by
  classical
  let m (U : Set X) : ENNReal := ⨆ (i : ι) (_ : closure (W i) ⊆ U), p i
  have hle (i : ι) (U : Set X) (hi : closure (W i) ⊆ U) :
      p i ≤ m U :=
    le_iSup_of_le i (le_iSup_of_le hi le_rfl)
  have hmono : Monotone m := by
    intro U V hUV
    exact iSup_le fun i => iSup_le fun hi => hle i V (hi.trans hUV)
  have hzero : m ∅ = 0 := by
    apply le_antisymm _ bot_le
    apply iSup_le
    intro i
    apply iSup_le
    intro hi
    have he : W i = ∅ := Set.eq_empty_of_subset_empty (subset_closure.trans hi)
    have ht : Tendsto (fun n => σ n (W i)) atTop (𝓝 0) := by
      simp [he, tendsto_const_nhds]
    exact (tendsto_nhds_unique (hp i) ht).le
  have hone : m Set.univ = 1 := by
    apply le_antisymm
    · apply iSup_le
      intro i
      apply iSup_le
      intro _
      apply le_of_tendsto (hp i)
      apply Filter.Eventually.of_forall
      intro n
      change σ n (W i) ≤ 1
      exact (measure_mono (Set.subset_univ (W i))).trans
        (le_of_eq (by simp))
    · obtain ⟨i, hi, hi'⟩ :=
        hsep Set.univ Set.univ isClosed_univ isOpen_univ (Set.Subset.refl _)
      have he : W i = Set.univ := Set.univ_subset_iff.mp hi
      have ht : Tendsto (fun n => σ n (W i)) atTop (𝓝 1) := by
        simp [he, tendsto_const_nhds]
      exact (tendsto_nhds_unique ht (hp i)).le.trans (hle i _ hi')
  have htwo (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) :
      m (U ∪ V) ≤ m U + m V := by
    apply iSup_le
    intro i
    apply iSup_le
    intro hi
    have hsub : closure (W i) \ V ⊆ U := by
      intro x hx
      exact (hi hx.1).resolve_right hx.2
    obtain ⟨j, hj, hj'⟩ := hsep (closure (W i) \ V) U
      (isClosed_closure.inter hV.isClosed_compl) hU hsub
    have hsub' : closure (W i) \ W j ⊆ V := by
      intro x hx
      by_contra hn
      exact hx.2 (hj ⟨hx.1, hn⟩)
    obtain ⟨l, hl, hl'⟩ := hsep (closure (W i) \ W j) V
      (isClosed_closure.inter (hW j).isClosed_compl) hV hsub'
    have hcov : W i ⊆ W j ∪ W l := by
      intro x hx
      by_cases h : x ∈ W j
      · exact Or.inl h
      · exact Or.inr (hl ⟨subset_closure hx, h⟩)
    apply le_trans _ (add_le_add (hle j U hj') (hle l V hl'))
    apply le_of_tendsto_of_tendsto (hp i) ((hp j).add (hp l))
    apply Filter.Eventually.of_forall
    intro n
    exact (measure_mono hcov).trans (measure_union_le _ _)
  have hcount (U : ℕ → Set X) (hU : ∀ n, IsOpen (U n)) :
      m (⋃ n, U n) ≤ ∑' n, m (U n) := by
    have hfin (s : Finset ℕ) :
        m (⋃ n ∈ s, U n) ≤ ∑ n ∈ s, m (U n) := by
      induction s using Finset.induction_on with
      | empty => simp [hzero]
      | @insert n s hn ih =>
        have ho : IsOpen (⋃ j ∈ s, U j) :=
          isOpen_iUnion fun j => isOpen_iUnion fun _ => hU j
        have he : (⋃ j ∈ insert n s, U j) = U n ∪ ⋃ j ∈ s, U j := by
          ext x
          simp
        rw [he, Finset.sum_insert hn]
        exact (htwo _ _ (hU n) ho).trans (add_le_add le_rfl ih)
    apply iSup_le
    intro i
    apply iSup_le
    intro hi
    obtain ⟨s, hs⟩ :=
      isClosed_closure.isCompact.elim_finite_subcover U hU hi
    exact (hle i _ hs).trans ((hfin s).trans (ENNReal.sum_le_tsum s))
  have hdisj (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
      (hd : Disjoint U V) :
      m U + m V ≤ m (U ∪ V) := by
    apply ennreal_add_le_from_below (hmono Set.subset_union_right)
    intro a ha
    obtain ⟨i, hi⟩ := lt_iSup_iff.mp ha
    obtain ⟨hi, hai⟩ := lt_iSup_iff.mp hi
    refine (add_le_add hai.le (le_refl (m V))).trans ?_
    rw [add_comm]
    apply ennreal_add_le_from_below
      ((hle i U hi).trans (hmono Set.subset_union_left))
    intro b hb
    obtain ⟨j, hj⟩ := lt_iSup_iff.mp hb
    obtain ⟨hj, hbj⟩ := lt_iSup_iff.mp hj
    rw [add_comm]
    refine (add_le_add (le_refl (p i)) hbj.le).trans ?_
    have hd' : Disjoint (W i) (W j) :=
      hd.mono (subset_closure.trans hi) (subset_closure.trans hj)
    have hsub : closure (W i) ∪ closure (W j) ⊆ U ∪ V :=
      Set.union_subset_union hi hj
    obtain ⟨l, hl, hl'⟩ := hsep _ _
      (isClosed_closure.union isClosed_closure) (hU.union hV) hsub
    have hcov : W i ∪ W j ⊆ W l :=
      (Set.union_subset_union subset_closure subset_closure).trans hl
    apply le_trans _ (hle l _ hl')
    apply le_of_tendsto_of_tendsto ((hp i).add (hp j)) (hp l)
    apply Filter.Eventually.of_forall
    intro n
    change σ n (W i) + σ n (W j) ≤ σ n (W l)
    rw [← measure_union hd' (hW j).measurableSet]
    exact measure_mono hcov
  have hinner (U : Set X) (hU : IsOpen U) :
      m U ≤ ⨆ (V : Set X) (_ : IsOpen V) (_ : closure V ⊆ U), m V := by
    apply iSup_le
    intro i
    apply iSup_le
    intro hi
    obtain ⟨j, hj, hj'⟩ := hsep _ _ isClosed_closure hU hi
    exact le_iSup_of_le (W j) (le_iSup_of_le (hW j)
      (le_iSup_of_le hj' (hle i _ hj)))
  obtain ⟨ρ, hρ, hρopen⟩ :=
    regular_open_measure m hzero hone hmono hcount hdisj hinner
  refine ⟨ρ, hρ, ?_⟩
  intro U hU ε hε
  by_cases hsmall : (ρ U).toReal ≤ ε
  · exact Filter.Eventually.of_forall fun n =>
      hsmall.trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)
  have hd : 0 ≤ (ρ U).toReal - ε := sub_nonneg.mpr (le_of_not_ge hsmall)
  have hlt : ENNReal.ofReal ((ρ U).toReal - ε) < m U := by
    rw [← hρopen U hU]
    by_contra hn
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_of_not_gt hn)
    rw [ENNReal.toReal_ofReal hd] at hh
    linarith
  obtain ⟨i, hi⟩ := lt_iSup_iff.mp hlt
  obtain ⟨hsub, hi'⟩ := lt_iSup_iff.mp hi
  filter_upwards [(hp i).eventually (Ioi_mem_nhds hi')] with n hn
  have hh : ENNReal.ofReal ((ρ U).toReal - ε) ≤ σ n U :=
    (le_of_lt hn).trans (measure_mono (subset_closure.trans hsub))
  have hr := ENNReal.toReal_mono (measure_ne_top (σ n) U) hh
  rw [ENNReal.toReal_ofReal hd] at hr
  linarith

private lemma open_mass_subseq {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (σ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (σ n)] :
    ∃ (ρ : Measure X) (_ : IsProbabilityMeasure ρ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ∀ U : Set X, IsOpen U → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, (ρ U).toReal ≤ (σ (φ n) U).toReal + ε := by
  classical
  obtain ⟨B, hBc, _, hB⟩ := TopologicalSpace.exists_countable_basis X
  letI : Countable B := hBc.to_subtype
  let W (s : Finset B) : Set X := ⋃ V ∈ s, (V : Set X)
  have hW (s : Finset B) : IsOpen (W s) :=
    isOpen_iUnion fun V => isOpen_iUnion fun _ => hB.isOpen V.property
  have hsep (C U : Set X) (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U) :
      ∃ s, C ⊆ W s ∧ closure (W s) ⊆ U := by
    obtain ⟨O, hO, hCO, hOU⟩ := normal_exists_closure_subset hC hU hCU
    let D := {V : B // (V : Set X) ⊆ O}
    let A : D → Set X := fun V => (V.1 : Set X)
    have hA (V : D) : IsOpen (A V) := hB.isOpen V.1.property
    have hcov : C ⊆ ⋃ V : D, A V := by
      intro x hx
      obtain ⟨V, hV, hxV, hVO⟩ := hB.exists_subset_of_mem_open (hCO hx) hO
      exact Set.mem_iUnion.mpr ⟨⟨⟨V, hV⟩, hVO⟩, hxV⟩
    obtain ⟨s, hs⟩ := hC.isCompact.elim_finite_subcover A hA hcov
    refine ⟨s.image (fun V : D => V.1), ?_, ?_⟩
    · intro x hx
      obtain ⟨V, hxV⟩ := Set.mem_iUnion.mp (hs hx)
      obtain ⟨hVs, hxV⟩ := Set.mem_iUnion.mp hxV
      exact Set.mem_iUnion.mpr ⟨V.1, Set.mem_iUnion.mpr
        ⟨Finset.mem_image.mpr ⟨V, hVs, rfl⟩, hxV⟩⟩
    · apply le_trans _ hOU
      apply closure_mono
      intro x hx
      obtain ⟨V, hxV⟩ := Set.mem_iUnion.mp hx
      obtain ⟨hVs, hxV⟩ := Set.mem_iUnion.mp hxV
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hVs
      exact T.property hxV
  let a (n : ℕ) (s : Finset B) := σ n (W s)
  have ha : ∀ n, a n ∈ (Set.univ : Set (Finset B → ENNReal)) :=
    fun _ => Set.mem_univ _
  obtain ⟨p, _, φ, hφ, ht⟩ := isCompact_univ.tendsto_subseq ha
  have hp (s : Finset B) :
      Tendsto (fun n => σ (φ n) (W s)) atTop (𝓝 (p s)) :=
    tendsto_pi_nhds.mp ht s
  letI : ∀ n, IsProbabilityMeasure (σ (φ n)) := fun n => inferInstance
  obtain ⟨ρ, hρ, ho⟩ :=
    open_mass_of_basis_limit W hW hsep (fun n => σ (φ n)) p hp
  exact ⟨ρ, hρ, φ, hφ, ho⟩

private lemma lower_integral_of_open_mass {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (σ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (σ n)]
    (ρ : Measure X) [IsProbabilityMeasure ρ]
    (ho : ∀ U : Set X, IsOpen U → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, (ρ U).toReal ≤ (σ n U).toReal + ε)
    (g : X → ℝ) (hg : Measurable g) (M : ℝ) (hb : ∀ x, |g x| ≤ M)
    (hc : ∀ᵐ x ∂ρ, ContinuousAt g x) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∫ x, g x ∂ρ) ≤ (∫ x, g x ∂σ n) + ε := by
  classical
  let d := ε / 2
  have hd : 0 < d := half_pos hε
  have hgi (τ : Measure X) [IsProbabilityMeasure τ] : Integrable g τ := by
    apply (integrable_const M).mono' hg.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using hb x
  have happ (n : ℕ) :
      ∃ f : X → ℝ,
        (∀ τ : Measure X, IsProbabilityMeasure τ → Integrable f τ) ∧
        (∀ x, f x ≤ g x ∧ f x ≤ -M + (n : ℝ) * d) ∧
        (∀ x, ContinuousAt g x → min (-M + (n : ℝ) * d) (g x - d) ≤ f x) ∧
        ∀ η : ℝ, 0 < η →
          ∀ᶠ j in atTop, (∫ x, f x ∂ρ) ≤ (∫ x, f x ∂σ j) + η := by
    induction n with
    | zero =>
      refine ⟨fun _ => -M, fun τ hτ => integrable_const _, ?_, ?_, ?_⟩
      · intro x
        exact ⟨(abs_le.mp (hb x)).1, by simp⟩
      · intro x _
        simpa using (min_le_left (-M) (g x - d))
      · intro η hη
        apply Filter.Eventually.of_forall
        intro j
        simpa using hη.le
    | succ n ih =>
      obtain ⟨f, hfi, hfb, hfa, hfl⟩ := ih
      let c := -M + ((n : ℝ) + 1) * d
      let U := interior {x : X | c < g x}
      let u := U.indicator (fun _ : X => d)
      have hU : IsOpen U := isOpen_interior
      have hui (τ : Measure X) [IsProbabilityMeasure τ] : Integrable u τ :=
        (integrable_const d).indicator hU.measurableSet
      have hu (τ : Measure X) : (∫ x, u x ∂τ) = (τ U).toReal * d := by
        dsimp only [u]
        rw [integral_indicator hU.measurableSet, setIntegral_const]
        simp [Measure.real]
      have he : c = -M + (n : ℝ) * d + d := by
        dsimp [c]
        ring
      refine ⟨fun x => f x + u x, ?_, ?_, ?_, ?_⟩
      · intro τ hτ
        exact (hfi τ hτ).add (hui τ)
      · intro x
        rw [Nat.cast_succ]
        change f x + u x ≤ g x ∧ f x + u x ≤ c
        obtain ⟨hf₁, hf₂⟩ := hfb x
        by_cases hx : x ∈ U
        · have hx' : c < g x := interior_subset hx
          have huv : u x = d := Set.indicator_of_mem hx _
          rw [huv]
          constructor <;> linarith
        · have huv : u x = 0 := Set.indicator_of_notMem hx _
          rw [huv]
          constructor <;> linarith
      · intro x hx
        rw [Nat.cast_succ]
        change min c (g x - d) ≤ f x + u x
        have h := hfa x hx
        by_cases hcg : c < g x
        · have hxU : x ∈ U :=
            mem_interior_iff_mem_nhds.mpr (hx (Ioi_mem_nhds hcg))
          have huv : u x = d := Set.indicator_of_mem hxU _
          rw [huv]
          rw [min_eq_left (by linarith : -M + (n : ℝ) * d ≤ g x - d)] at h
          exact (min_le_left _ _).trans (by linarith)
        · have hxU : x ∉ U := fun h => hcg (interior_subset h)
          have huv : u x = 0 := Set.indicator_of_notMem hxU _
          rw [huv, add_zero]
          rw [min_eq_right (by linarith : g x - d ≤ -M + (n : ℝ) * d)] at h
          exact (min_le_right _ _).trans h
      · intro η hη
        filter_upwards [hfl (η / 2) (half_pos hη),
          ho U hU (η / 2 / d) (div_pos (half_pos hη) hd)] with j hj hj'
        rw [integral_add (hfi ρ inferInstance) (hui ρ),
          integral_add (hfi (σ j) inferInstance) (hui (σ j)), hu, hu]
        have hmul := mul_le_mul_of_nonneg_right hj' hd.le
        rw [add_mul, div_mul_cancel₀ _ hd.ne'] at hmul
        linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((M + M) / d)
  have hcap : M < -M + (n : ℝ) * d := by
    linarith [(div_lt_iff₀ hd).mp hn]
  obtain ⟨f, hfi, hfb, hfa, hfl⟩ := happ n
  have hcmp : g ≤ᵐ[ρ] (fun x => f x + d) := by
    filter_upwards [hc] with x hx
    have h := hfa x hx
    have hgm := (abs_le.mp (hb x)).2
    rw [min_eq_right (by linarith : g x - d ≤ -M + (n : ℝ) * d)] at h
    linarith
  have hlow : (∫ x, g x ∂ρ) ≤ (∫ x, f x ∂ρ) + d := by
    have h := integral_mono_ae (hgi ρ)
      ((hfi ρ inferInstance).add (integrable_const d)) hcmp
    change (∫ x, g x ∂ρ) ≤ ∫ x, f x + d ∂ρ at h
    rw [integral_add (hfi ρ inferInstance) (integrable_const d)] at h
    simpa using h
  filter_upwards [hfl d hd] with j hj
  have hupper : (∫ x, f x ∂σ j) ≤ ∫ x, g x ∂σ j :=
    integral_mono (hfi (σ j) inferInstance) (hgi (σ j)) (fun x => (hfb x).1)
  have he : d + d = ε := by
    dsimp [d]
    ring
  linarith

private lemma integral_limit_of_open_mass {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (σ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (σ n)]
    (ρ : Measure X) [IsProbabilityMeasure ρ]
    (ho : ∀ U : Set X, IsOpen U → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, (ρ U).toReal ≤ (σ n U).toReal + ε)
    (g : X → ℝ) (hg : Measurable g) (M : ℝ) (hb : ∀ x, |g x| ≤ M)
    (hc : ∀ᵐ x ∂ρ, ContinuousAt g x) :
    Tendsto (fun n => ∫ x, g x ∂σ n) atTop (𝓝 (∫ x, g x ∂ρ)) := by
  have hbn (x : X) : |-g x| ≤ M := by
    rw [abs_neg]
    exact hb x
  have hcn : ∀ᵐ x ∂ρ, ContinuousAt (fun y => -g y) x := by
    filter_upwards [hc] with x hx
    exact hx.neg
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [
    lower_integral_of_open_mass σ ρ ho g hg M hb hc (ε / 2) (half_pos hε),
    lower_integral_of_open_mass σ ρ ho (fun x => -g x) hg.neg M hbn hcn
      (ε / 2) (half_pos hε)] with n hn hn'
  rw [integral_neg, integral_neg] at hn'
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma cube_sample_limit {k : ℕ}
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (y : ℕ → Lat k → X) :
    ∃ (ρ : Measure X) (_ : IsProbabilityMeasure ρ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ∀ g : X → ℝ, Measurable g → (∃ M : ℝ, ∀ x, |g x| ≤ M) →
        (∀ᵐ x ∂ρ, ContinuousAt g x) →
        Tendsto (fun n => cubeMean (N (φ n)) (fun v => g (y (φ n) v)))
          atTop (𝓝 (∫ x, g x ∂ρ)) := by
  classical
  choose σ hσ using fun n => sample_probability (le_max_right (N n) 1) (y n)
  letI : ∀ n, IsProbabilityMeasure (σ n) := fun n => (hσ n).1
  obtain ⟨ρ, hρ, φ, hφ, ho⟩ := open_mass_subseq σ
  letI : IsProbabilityMeasure ρ := hρ
  letI : ∀ n, IsProbabilityMeasure (σ (φ n)) := fun n => (hσ (φ n)).1
  refine ⟨ρ, hρ, φ, hφ, ?_⟩
  intro g hg hb hc
  obtain ⟨M, hM⟩ := hb
  have ht := integral_limit_of_open_mass (fun n => σ (φ n)) ρ ho g hg M hM hc
  apply ht.congr'
  have hNφ : Tendsto (fun n => N (φ n)) atTop atTop :=
    hN.comp hφ.tendsto_atTop
  filter_upwards [hNφ.eventually (eventually_ge_atTop 1)] with n hn
  simpa only [max_eq_left hn] using (hσ (φ n)).2 g hg

private lemma uniform_cube_ae {k : ℕ}
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (S : Fin k → X ≃ₜ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hcomm : ∀ i j x, S i (S j x) = S j (S i x))
    (huniq : ∀ ν : Measure X, IsProbabilityMeasure ν →
      (∀ j, MeasurePreserving (S j) ν ν) → ν = μ)
    (f : X → ℝ) (hf : Measurable f) (hb : ∃ M : ℝ, ∀ x, |f x| ≤ M)
    (hc : ∀ᵐ x ∂μ, ContinuousAt f x) :
    ∀ ε : ℝ, 0 < ε →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ x : X,
        |cubeMean L (fun v => f (cubeOrbit S v x)) - ∫ y, f y ∂μ| < ε := by
  classical
  intro ε hε
  by_contra hfail
  have hbad : ∀ n : ℕ, ∃ L : ℕ, ∃ x : X, n ≤ L ∧
      ε ≤ |cubeMean L (fun v => f (cubeOrbit S v x)) - ∫ y, f y ∂μ| := by
    intro n
    obtain ⟨L, hL⟩ := not_forall.mp (not_exists.mp hfail n)
    obtain ⟨hn, hx⟩ := not_imp.mp hL
    obtain ⟨x, hx⟩ := not_forall.mp hx
    exact ⟨L, x, hn, le_of_not_gt hx⟩
  choose N x hNx using hbad
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun n => (hNx n).1) tendsto_id
  obtain ⟨ρ, hρ, φ, hφ, hlim⟩ :=
    cube_sample_limit N hN (fun n v => cubeOrbit S v (x n))
  letI : IsProbabilityMeasure ρ := hρ
  have hNφ : Tendsto (fun n => N (φ n)) atTop atTop :=
    hN.comp hφ.tendsto_atTop
  have hcont (g : X → ℝ) (hg : Continuous g) :
      Tendsto (fun n => cubeMean (N (φ n))
        (fun v => g (cubeOrbit S v (x (φ n)))))
        atTop (𝓝 (∫ z, g z ∂ρ)) :=
    hlim g hg.measurable (continuous_bound g hg)
      (Filter.Eventually.of_forall fun _ => hg.continuousAt)
  have hinv (j : Fin k) : MeasurePreserving (S j) ρ ρ := by
    refine ⟨(S j).continuous.measurable, ?_⟩
    letI : IsProbabilityMeasure (ρ.map (S j)) := by
      refine ⟨?_⟩
      rw [Measure.map_apply (S j).continuous.measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
    apply probability_test_ext
    intro g hg
    rw [integral_map (S j).continuous.measurable.aemeasurable
      hg.measurable.aestronglyMeasurable]
    obtain ⟨M, hM⟩ := continuous_bound g hg
    have ht := ((hcont (g ∘ (S j)) (hg.comp (S j).continuous)).sub
      (hcont g hg)).abs
    have hr : Tendsto (fun n => (1 - cubeRatio k 2 (N (φ n))) * (2 * M))
        atTop (𝓝 0) := by
      have h := (cubeRatio_tendsto k 2).comp hNφ
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h).mul_const (2 * M)
    have hle : |(∫ z, g (S j z) ∂ρ) - ∫ z, g z ∂ρ| ≤ 0 := by
      apply le_of_tendsto_of_tendsto ht hr
      filter_upwards [hNφ.eventually (eventually_ge_atTop 2)] with n hn
      have hh := cube_shift_bound hn j
        (fun v => g (cubeOrbit S v (x (φ n)))) M
        (fun v => hM (cubeOrbit S v (x (φ n))))
      simpa only [Function.comp_apply, cubeOrbit_succ S hcomm] using hh
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  have he := huniq ρ hρ hinv
  subst ρ
  have ht := ((hlim f hf hb hc).sub_const (∫ y, f y ∂μ)).abs
  rw [sub_self, abs_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (Iio_mem_nhds hε)).exists
  exact (not_lt_of_ge (hNx (φ n)).2) hn

/-- Uniform convergence of `ℤ^k`-cube Cesàro averages for continuous observables on a
uniquely ergodic compact metrizable `ℤ^k`-system `(X, S, μ)` (Section 5 & Section 5.1). -/
theorem uniform_cube_avg_of_unique_ergodic {k : ℕ} (hk : 1 ≤ k)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (S : Fin k → X ≃ₜ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hcomm : ∀ i j x, S i (S j x) = S j (S i x))
    (hmp : ∀ j, MeasurePreserving (S j) μ μ)
    (huniq : ∀ ν : Measure X, IsProbabilityMeasure ν →
      (∀ j, MeasurePreserving (S j) ν ν) → ν = μ)
    (f : X → ℝ) (hf : Continuous f) :
    ∀ ε : ℝ, 0 < ε →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ x : X,
        |((L : ℝ) ^ k)⁻¹ *
            ∑ v ∈ latticeCube k L, f (actZ (fun j => (S j).toMeasurableEquiv) v x) -
          ∫ y, f y ∂μ| < ε := by
  exact uniform_cube_ae S μ hcomm huniq f hf.measurable (continuous_bound f hf)
    (Filter.Eventually.of_forall fun _ => hf.continuousAt)

private def positiveSupport {k : ℕ} (ν : Measure (BinField k)) : Set (BinField k) :=
  {w | ∀ U : Set (BinField k), IsOpen U → w ∈ U → 0 < ν U}

private lemma support_bad_open {k : ℕ} (ν : Measure (BinField k))
    (w : BinField k) (hw : w ∈ (positiveSupport ν)ᶜ) :
    ∃ U : Set (BinField k), IsOpen U ∧ w ∈ U ∧ ν U = 0 := by
  change ¬ (∀ U : Set (BinField k), IsOpen U → w ∈ U → 0 < ν U) at hw
  obtain ⟨U, hU⟩ := not_forall.mp hw
  obtain ⟨ho, hU⟩ := not_imp.mp hU
  obtain ⟨hm, hn⟩ := not_imp.mp hU
  exact ⟨U, ho, hm, bot_unique (le_of_not_gt hn)⟩

private lemma support_full {k : ℕ} (ν : Measure (BinField k)) :
    ν (positiveSupport ν)ᶜ = 0 := by
  classical
  obtain ⟨B, hBc, hBo, hB⟩ := TopologicalSpace.exists_countable_basis (BinField k)
  let D := {U : Set (BinField k) | U ∈ B ∧ ν U = 0}
  have hD : D.Countable := hBc.mono fun _ h => h.1
  letI : Countable D := hD.to_subtype
  have hsub : (positiveSupport ν)ᶜ ⊆ ⋃ U : D, (U : Set (BinField k)) := by
    intro w hw
    obtain ⟨U, ho, hm, hz⟩ := support_bad_open ν w hw
    obtain ⟨V, hV, hwV, hVU⟩ := hB.exists_subset_of_mem_open hm ho
    exact Set.mem_iUnion.mpr ⟨⟨V, hV, measure_mono_null hVU hz⟩, hwV⟩
  exact measure_mono_null hsub (measure_iUnion_null fun U => U.property.2)

private lemma support_subshift {k : ℕ} (ν : Measure (BinField k))
    (hν : IsStationary k ν) :
    IsSubshift k (positiveSupport ν) := by
  letI : IsProbabilityMeasure ν := hν.1
  have hclosed : IsClosed (positiveSupport ν) := by
    rw [← isOpen_compl_iff]
    apply isOpen_iff_forall_mem_open.mpr
    intro w hw
    obtain ⟨U, ho, hm, hz⟩ := support_bad_open ν w hw
    refine ⟨U, ?_, ho, hm⟩
    intro z hzU hzK
    exact (ne_of_gt (hzK U ho hzU)) hz
  have hfull : ∀ᵐ w ∂ν, w ∈ positiveSupport ν :=
    ae_iff.mpr (support_full ν)
  have hmaps (g : Lat k) (w : BinField k) (hw : w ∈ positiveSupport ν) :
      shift g w ∈ positiveSupport ν := by
    intro U ho hm
    have hh := hw (shift g ⁻¹' U) (ho.preimage (shift_continuous g)) hm
    rw [← Measure.map_apply (hν.2 g).measurable ho.measurableSet,
      (hν.2 g).map_eq] at hh
    exact hh
  refine ⟨hclosed, hfull.exists, ?_⟩
  intro g
  apply Set.Subset.antisymm
  · rintro _ ⟨w, hw, rfl⟩
    exact hmaps g w hw
  · intro w hw
    refine ⟨shift (-g) w, hmaps (-g) w hw, ?_⟩
    rw [shift_addition, add_neg_cancel, shift_zero]

private lemma stationary_push {k : ℕ}
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (S : Fin k → X ≃ₜ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (π : X → BinField k) (hπ : Measurable π)
    (hact : ∀ v : Lat k, Continuous (cubeOrbit S v) ∧
      MeasurePreserving (cubeOrbit S v) μ μ ∧
      ∀ x, π (cubeOrbit S v x) = shift v (π x)) :
    IsStationary k (μ.map π) := by
  have hp : IsProbabilityMeasure (μ.map π) := by
    refine ⟨?_⟩
    rw [Measure.map_apply hπ MeasurableSet.univ, Set.preimage_univ, measure_univ]
  refine ⟨hp, ?_⟩
  intro v
  have hs := (shift_continuous v).measurable
  refine ⟨hs, ?_⟩
  have he : shift v ∘ π = π ∘ cubeOrbit S v :=
    funext fun x => ((hact v).2.2 x).symm
  rw [Measure.map_map hs hπ, he,
    ← Measure.map_map hπ (hact v).2.1.measurable, (hact v).2.1.map_eq]

private lemma ae_continuous_field {k : ℕ}
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (S : Fin k → X ≃ₜ X) (μ : Measure X) (π : X → BinField k)
    (hact : ∀ v : Lat k, Continuous (cubeOrbit S v) ∧
      MeasurePreserving (cubeOrbit S v) μ μ ∧
      ∀ x, π (cubeOrbit S v x) = shift v (π x))
    (hzero : μ {x : X | ¬ ContinuousAt (fun y => π y 0) x} = 0) :
    ∀ᵐ x ∂μ, ContinuousAt π x := by
  have h₀ : ∀ᵐ x ∂μ, ContinuousAt (fun y => π y 0) x :=
    ae_iff.mpr hzero
  have hall : ∀ᵐ x ∂μ, ∀ v : Lat k, ContinuousAt (fun y => π y v) x := by
    apply ae_all_iff.mpr
    intro v
    have he : (fun y => π y v) = (fun y => π y 0) ∘ cubeOrbit S v := by
      funext y
      simp [(hact v).2.2, shift]
    rw [he]
    filter_upwards [(hact v).2.1.quasiMeasurePreserving.ae h₀] with x hx
    exact hx.comp (hact v).1.continuousAt
  filter_upwards [hall] with x hx
  exact continuousAt_pi.mpr hx

private def FieldUniform {k : ℕ} (K : Set (BinField k)) (ν : Measure (BinField k)) :
    Prop :=
  ∀ g : BinField k → ℝ, Continuous g → ∀ ε : ℝ, 0 < ε →
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ w ∈ K,
      |cubeMean L (fun v => g (shift v w)) - ∫ z, g z ∂ν| < ε

private lemma continuous_cube_field {k : ℕ} (L : ℕ) (g : BinField k → ℝ)
    (hg : Continuous g) :
    Continuous (fun w => cubeMean L (fun v => g (shift v w))) := by
  unfold cubeMean
  apply continuous_const.mul
  exact continuous_finsetSum _ fun v _ => hg.comp (shift_continuous v)

private lemma field_uniform_of_push {k : ℕ}
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (S : Fin k → X ≃ₜ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hcomm : ∀ i j x, S i (S j x) = S j (S i x))
    (huniq : ∀ ν : Measure X, IsProbabilityMeasure ν →
      (∀ j, MeasurePreserving (S j) ν ν) → ν = μ)
    (π : X → BinField k) (hπ : Measurable π)
    (hact : ∀ v : Lat k, Continuous (cubeOrbit S v) ∧
      MeasurePreserving (cubeOrbit S v) μ μ ∧
      ∀ x, π (cubeOrbit S v x) = shift v (π x))
    (hcont : ∀ᵐ x ∂μ, ContinuousAt π x) :
    FieldUniform (positiveSupport (μ.map π)) (μ.map π) := by
  intro g hg ε hε
  obtain ⟨M, hM⟩ := continuous_bound g hg
  have hc : ∀ᵐ x ∂μ, ContinuousAt (g ∘ π) x := by
    filter_upwards [hcont] with x hx
    exact hg.continuousAt.comp hx
  obtain ⟨N, hN⟩ := uniform_cube_ae S μ hcomm huniq (g ∘ π)
    (hg.measurable.comp hπ) ⟨M, fun x => hM (π x)⟩ hc (ε / 2) (half_pos hε)
  refine ⟨N, ?_⟩
  intro L hL w hw
  let c := ∫ z, g z ∂(μ.map π)
  let A : BinField k → ℝ := fun z => cubeMean L (fun v => g (shift v z))
  have hA : Continuous A := continuous_cube_field L g hg
  have himage (x : X) : |A (π x) - c| < ε / 2 := by
    dsimp only [A, c]
    rw [integral_map hπ.aemeasurable hg.measurable.aestronglyMeasurable]
    simpa only [Function.comp_apply, (hact _).2.2] using hN L hL x
  change |A w - c| < ε
  by_contra hn
  let U := {z : BinField k | ε / 2 < |A z - c|}
  have ho : IsOpen U := isOpen_lt continuous_const (hA.sub continuous_const).abs
  have hm : w ∈ U := lt_of_lt_of_le (half_lt_self hε) (le_of_not_gt hn)
  have hp := hw U ho hm
  rw [Measure.map_apply hπ ho.measurableSet] at hp
  have he : π ⁻¹' U = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (not_lt_of_ge (himage x).le) hx
  rw [he, measure_empty] at hp
  exact (lt_irrefl _ hp)

private lemma integral_cube_stationary {k L : ℕ} (hL : 1 ≤ L)
    (ν : Measure (BinField k)) (hν : IsStationary k ν)
    (g : BinField k → ℝ) (hg : Continuous g) :
    (∫ w, cubeMean L (fun v => g (shift v w)) ∂ν) = ∫ w, g w ∂ν := by
  letI : IsProbabilityMeasure ν := hν.1
  have hi (v : Lat k) : Integrable (fun w => g (shift v w)) ν :=
    (hg.comp (shift_continuous v)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (v : Lat k) : (∫ w, g (shift v w) ∂ν) = ∫ w, g w ∂ν := by
    rw [← integral_map (hν.2 v).measurable.aemeasurable
      hg.measurable.aestronglyMeasurable, (hν.2 v).map_eq]
  unfold cubeMean
  rw [integral_const_mul, integral_finsetSum _ (fun v _ => hi v)]
  simp only [he, Finset.sum_const, nsmul_eq_mul, cube_card, Nat.cast_pow]
  have hp : (L : ℝ) ^ k ≠ 0 := by positivity
  rw [← mul_assoc, inv_mul_cancel₀ hp, one_mul]

private lemma field_unique {k : ℕ} (K : Set (BinField k))
    (ν : Measure (BinField k)) (hν : IsStationary k ν)
    (hu : FieldUniform K ν)
    (ν' : Measure (BinField k)) (hν' : IsStationary k ν') (hK : ν' Kᶜ = 0) :
    ν' = ν := by
  letI : IsProbabilityMeasure ν := hν.1
  letI : IsProbabilityMeasure ν' := hν'.1
  have hfull : ∀ᵐ w ∂ν', w ∈ K := ae_iff.mpr hK
  apply probability_test_ext
  intro g hg
  let c := ∫ w, g w ∂ν
  let d := ∫ w, g w ∂ν'
  change d = c
  by_contra hne
  have hp : 0 < |d - c| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let ε := |d - c| / 2
  obtain ⟨N, hN⟩ := hu g hg ε (half_pos hp)
  let L := max N 1
  let A : BinField k → ℝ := fun w => cubeMean L (fun v => g (shift v w))
  have hi : Integrable A ν' :=
    (continuous_cube_field L g hg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ha : (∫ w, A w ∂ν') = d :=
    integral_cube_stationary (le_max_right N 1) ν' hν' g hg
  have hlo : (fun _ : BinField k => c - ε) ≤ᵐ[ν'] A := by
    filter_upwards [hfull] with w hw
    have hh : |A w - c| < ε := hN L (le_max_left N 1) w hw
    have := (abs_lt.mp hh).1
    linarith
  have hhi : A ≤ᵐ[ν'] (fun _ : BinField k => c + ε) := by
    filter_upwards [hfull] with w hw
    have hh : |A w - c| < ε := hN L (le_max_left N 1) w hw
    have := (abs_lt.mp hh).2
    linarith
  have hl := integral_mono_ae (integrable_const (c - ε)) hi hlo
  have hh := integral_mono_ae hi (integrable_const (c + ε)) hhi
  rw [ha] at hl hh
  have hl' : c - ε ≤ d := by simpa using hl
  have hh' : d ≤ c + ε := by simpa using hh
  have hab : |d - c| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
  exact (not_lt_of_ge hab) (half_lt_self hp)

private def patternTest {k : ℕ} (F : Finset (Lat k)) (q : F → Bit)
    (w : BinField k) : ℝ :=
  if restrictField F w = q then 1 else 0

private lemma restrict_continuous {k : ℕ} (F : Finset (Lat k)) :
    Continuous (restrictField F) :=
  continuous_pi fun i => continuous_apply i.1

private lemma pattern_open {k : ℕ} (F : Finset (Lat k)) (q : F → Bit) :
    IsOpen ((restrictField F) ⁻¹' {q}) :=
  (isOpen_discrete ({q} : Set (F → Bit))).preimage (restrict_continuous F)

private lemma pattern_continuous {k : ℕ} (F : Finset (Lat k)) (q : F → Bit) :
    Continuous (patternTest F q) := by
  have hc : Continuous (fun p : F → Bit => if p = q then (1 : ℝ) else 0) :=
    continuous_of_discreteTopology
  exact hc.comp (restrict_continuous F)

private lemma pattern_integral {k : ℕ} (ν : Measure (BinField k))
    (F : Finset (Lat k)) (q : F → Bit) :
    (∫ w, patternTest F q w ∂ν) = (ν ((restrictField F) ⁻¹' {q})).toReal := by
  classical
  have he : patternTest F q =
      ((restrictField F) ⁻¹' {q}).indicator (fun _ => (1 : ℝ)) := by
    funext w
    simp [patternTest, Set.indicator]
  rw [he, integral_indicator (pattern_open F q).measurableSet, setIntegral_const]
  simp [Measure.real]

private lemma pattern_uniform {k : ℕ} {K : Set (BinField k)}
    {ν : Measure (BinField k)} (hu : FieldUniform K ν)
    (F : Finset (Lat k)) (q : F → Bit) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → ∀ w ∈ K,
      |((L : ℝ) ^ k)⁻¹ *
          (((latticeCube k L).filter (fun v => restrictField F (shift v w) = q)).card : ℝ) -
        (ν ((restrictField F) ⁻¹' {q})).toReal| < ε := by
  classical
  obtain ⟨N, hN⟩ := hu (patternTest F q) (pattern_continuous F q) ε hε
  refine ⟨N, ?_⟩
  intro L hL w hw
  have hh := hN L hL w hw
  rw [pattern_integral] at hh
  simpa only [cubeMean, patternTest, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one] using hh

private lemma field_minimal {k : ℕ} (ν : Measure (BinField k))
    (hν : IsStationary k ν)
    (hu : FieldUniform (positiveSupport ν) ν) :
    IsMinimalSubshift k (positiveSupport ν) := by
  classical
  letI : IsProbabilityMeasure ν := hν.1
  intro K hclosed hne hsub hinv
  obtain ⟨w, hw⟩ := hne
  apply Set.Subset.antisymm hsub
  intro z hz
  have hmatch (F : Finset (Lat k)) :
      ∃ u ∈ K, restrictField F u = restrictField F z := by
    let q := restrictField F z
    let C := (restrictField F) ⁻¹' {q}
    have hp : 0 < ν C := hz C (pattern_open F q) (by rfl)
    have hp' : 0 < (ν C).toReal :=
      ENNReal.toReal_pos hp.ne' (measure_ne_top ν C)
    obtain ⟨N, hN⟩ := pattern_uniform hu F q (ν C).toReal hp'
    have hh := hN N le_rfl w (hsub hw)
    by_contra hn
    have hempty :
        (latticeCube k N).filter (fun v => restrictField F (shift v w) = q) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have hmem : shift v w ∈ K := by
        rw [← hinv v]
        exact ⟨w, hw, rfl⟩
      exact hn ⟨shift v w, hmem, (Finset.mem_filter.mp hv).2⟩
    rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero, zero_sub,
      abs_neg, abs_of_nonneg ENNReal.toReal_nonneg] at hh
    exact (lt_irrefl _ hh)
  choose u hu he using hmatch
  have ht : Tendsto u atTop (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply (tendsto_const_nhds (x := z i)).congr'
    filter_upwards [eventually_ge_atTop ({i} : Finset (Lat k))] with F hF
    have hi : i ∈ F := hF (Finset.mem_singleton_self i)
    exact (congrFun (he F) ⟨i, hi⟩).symm
  exact hclosed.mem_of_tendsto ht (Filter.Eventually.of_forall hu)

private def realizedPatterns {k : ℕ} (K : Set (BinField k)) (L : ℕ) :
    Finset (latticeCube k L → Bit) := by
  classical
  exact (restrictField (latticeCube k L) '' K).toFinset

private lemma mem_realizedPatterns {k L : ℕ} (K : Set (BinField k))
    (p : latticeCube k L → Bit) :
    p ∈ realizedPatterns K L ↔ ∃ w ∈ K, restrictField (latticeCube k L) w = p := by
  classical
  simp [realizedPatterns]

private lemma realizedPatterns_nonempty {k : ℕ} {K : Set (BinField k)}
    (hK : K.Nonempty) (L : ℕ) :
    (realizedPatterns K L).Nonempty := by
  obtain ⟨w, hw⟩ := hK
  exact ⟨restrictField (latticeCube k L) w,
    (mem_realizedPatterns K _).2 ⟨w, hw, rfl⟩⟩

private lemma realizedPatterns_card {k : ℕ} (K : Set (BinField k)) (L : ℕ) :
    (realizedPatterns K L).card = cubePatternCount k L K := by
  classical
  have he : (↑(realizedPatterns K L) : Set (latticeCube k L → Bit)) =
      restrictField (latticeCube k L) '' K := by
    ext p
    exact mem_realizedPatterns K p
  unfold cubePatternCount
  rw [← he, Set.ncard_coe_finset]

private def readBlock {k L b : ℕ} (o : Lat k) (p : latticeCube k L → Bit)
    (g : latticeCube k b) : Bit :=
  if h : g.1 + o ∈ latticeCube k L then p ⟨g.1 + o, h⟩ else 0

private lemma readBlock_restrict {k L b : ℕ} (hbL : b ≤ L)
    (o : Lat k) (ho : o ∈ latticeCube k (L - b + 1)) (w : BinField k) :
    readBlock (b := b) o (restrictField (latticeCube k L) w) =
      restrictField (latticeCube k b) (shift o w) := by
  funext g
  have hmem : g.1 + o ∈ latticeCube k L := by
    apply (cube_mem _).2
    intro i
    have hg := (cube_mem g.1).1 g.2 i
    have hi := (cube_mem o).1 ho i
    rw [Pi.add_apply]
    omega
  simp [readBlock, hmem, restrictField, shift]

private def blockLaw {k : ℕ} (K : Set (BinField k)) (b L : ℕ)
    (q : latticeCube k b → Bit) : ℝ :=
  (((realizedPatterns K L).card * (latticeCube k (L - b + 1)).card : ℕ) : ℝ)⁻¹ *
    ∑ p ∈ realizedPatterns K L,
      (((latticeCube k (L - b + 1)).filter
        (fun o => readBlock (b := b) o p = q)).card : ℝ)

private lemma average_bound {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (c ε : ℝ) (hf : ∀ i ∈ s, |f i - c| ≤ ε) :
    |(s.card : ℝ)⁻¹ * (∑ i ∈ s, f i) - c| ≤ ε := by
  have hp : 0 < (s.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hs
  have he : (s.card : ℝ)⁻¹ * (∑ i ∈ s, f i) - c =
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, (f i - c) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
  rw [he, abs_mul, abs_of_pos (inv_pos.mpr hp)]
  calc
    _ ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, |f i - c| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (s.card : ℝ)⁻¹ * ∑ _i ∈ s, ε :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hf) (by positivity)
    _ = ε := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]

private lemma blockLaw_tendsto {k : ℕ} {K : Set (BinField k)}
    {ν : Measure (BinField k)} (hK : K.Nonempty) (hu : FieldUniform K ν)
    (b : ℕ) (q : latticeCube k b → Bit) :
    Tendsto (fun L => blockLaw K b L q) atTop
      (𝓝 (ν ((restrictField (latticeCube k b)) ⁻¹' {q})).toReal) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := pattern_uniform hu (latticeCube k b) q (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop (N + b)] with L hL
  have hbL : b ≤ L := by omega
  have hn : N ≤ L - b + 1 := by omega
  let R := latticeCube k (L - b + 1)
  let P := realizedPatterns K L
  let f : (latticeCube k L → Bit) → ℝ := fun p =>
    ((R.card : ℝ)⁻¹ *
      ((R.filter (fun o => readBlock (b := b) o p = q)).card : ℝ))
  let c := (ν ((restrictField (latticeCube k b)) ⁻¹' {q})).toReal
  have hf (p : latticeCube k L → Bit) (hp : p ∈ P) :
      |f p - c| ≤ ε / 2 := by
    obtain ⟨w, hw, rfl⟩ := (mem_realizedPatterns K p).1 hp
    have he :
        R.filter (fun o =>
          readBlock (b := b) o (restrictField (latticeCube k L) w) = q) =
        R.filter (fun o => restrictField (latticeCube k b) (shift o w) = q) := by
      apply Finset.filter_congr
      intro o ho
      rw [readBlock_restrict hbL o ho w]
    dsimp only [f]
    rw [he]
    dsimp only [R]
    rw [cube_card, Nat.cast_pow]
    exact (hN (L - b + 1) hn w hw).le
  have he : blockLaw K b L q = (P.card : ℝ)⁻¹ * ∑ p ∈ P, f p := by
    dsimp only [blockLaw, P, f, R]
    rw [← Finset.mul_sum, Nat.cast_mul, mul_inv_rev]
    ring
  rw [Real.dist_eq, he]
  exact lt_of_le_of_lt (average_bound P (realizedPatterns_nonempty hK L) f c
    (ε / 2) hf) (half_lt_self hε)

private lemma blockEntropy_tendsto {k : ℕ} {K : Set (BinField k)}
    {ν : Measure (BinField k)} (hK : K.Nonempty) (hu : FieldUniform K ν)
    (b : ℕ) :
    Tendsto (fun L => weightEntropy (blockLaw K b L)) atTop
      (𝓝 (shannonEntropy ν (restrictField (latticeCube k b)))) := by
  unfold weightEntropy shannonEntropy
  apply tendsto_finsetSum
  intro q _
  exact (Real.continuous_negMulLog.tendsto _).comp (blockLaw_tendsto hK hu b q)

private lemma normalized_tiling_bound {k L b : ℕ} (hk : 1 ≤ k)
    (hb : 1 ≤ b) (hbL : b ≤ L) (K : Set (BinField k)) (hK : K.Nonempty) :
    ((L : ℝ) ^ k)⁻¹ * Real.log (cubePatternCount k L K : ℝ) ≤
      cubeRatio k b L * (((b : ℝ) ^ k)⁻¹ * weightEntropy (blockLaw K b L)) +
        (1 - cubeRatio k b L) * Real.log 2 := by
  have h := topoEntropy_tiling_bound hk hb hbL (realizedPatterns K L)
    (realizedPatterns_nonempty hK L)
  have he :
      Real.log ((realizedPatterns K L).card : ℝ) ≤
        (((L - b + 1 : ℕ) : ℝ) ^ k / (b : ℝ) ^ k) *
          weightEntropy (blockLaw K b L) +
        ((L : ℝ) ^ k - ((L - b + 1 : ℕ) : ℝ) ^ k) * Real.log 2 := h
  rw [realizedPatterns_card] at he
  have hL : 0 < L := by omega
  have hL' : (L : ℝ) ≠ 0 := by positivity
  have hb' : (b : ℝ) ≠ 0 := by positivity
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ((L : ℝ) ^ k)⁻¹)).trans
  unfold cubeRatio
  apply le_of_eq
  field_simp
  <;> ring

private lemma field_zero_entropy {k : ℕ} (hk : 1 ≤ k)
    {K : Set (BinField k)} {ν : Measure (BinField k)}
    (hK : K.Nonempty) (hu : FieldUniform K ν)
    (hz : ZeroLatticeEntropy k ν) :
    ZeroTopoEntropy k K := by
  unfold ZeroTopoEntropy
  apply tendsto_order.mpr
  constructor
  · intro a ha
    apply Filter.Eventually.of_forall
    intro L
    have hp : 1 ≤ cubePatternCount k L K := by
      rw [← realizedPatterns_card]
      exact Finset.card_pos.mpr (realizedPatterns_nonempty hK L)
    have hp' : (1 : ℝ) ≤ (cubePatternCount k L K : ℝ) := by exact_mod_cast hp
    exact lt_of_lt_of_le ha
      (mul_nonneg (by positivity) (Real.log_nonneg hp'))
  · intro ε hε
    unfold ZeroLatticeEntropy at hz
    obtain ⟨b, hb, hsmall⟩ :=
      ((eventually_ge_atTop 1).and (hz.eventually (Iio_mem_nhds hε))).exists
    have hsmall' :
        ((b : ℝ) ^ k)⁻¹ * shannonEntropy ν (restrictField (latticeCube k b)) < ε :=
      hsmall
    have hr := cubeRatio_tendsto k b
    have hh := blockEntropy_tendsto hK hu b
    have ht : Tendsto (fun L =>
        cubeRatio k b L * (((b : ℝ) ^ k)⁻¹ * weightEntropy (blockLaw K b L)) +
          (1 - cubeRatio k b L) * Real.log 2) atTop
        (𝓝 (((b : ℝ) ^ k)⁻¹ * shannonEntropy ν (restrictField (latticeCube k b)))) := by
      simpa using
        (hr.mul (hh.const_mul (((b : ℝ) ^ k)⁻¹))).add
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hr).mul_const (Real.log 2))
    filter_upwards [eventually_ge_atTop b, ht.eventually (Iio_mem_nhds hsmall')]
      with L hL hlt
    exact lt_of_le_of_lt (normalized_tiling_bound hk hb hL K hK) hlt

/-- Pushing a strictly ergodic compact metrizable `ℤ^k`-system `(X, S, μ)` forward through a
strictly equivariant measurable map `π : X → BinField k` whose coordinate-0 map is continuous
`μ`-almost everywhere produces a strictly ergodic subshift `(K, ν)` (`K = support ν`), and
upgrades `ZeroLatticeEntropy k ν` to `ZeroTopoEntropy k K` (Sections 5 & Section 5.1). -/
theorem strictlyErgodic_push_of_ae_continuous {k : ℕ} (hk : 1 ≤ k)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (S : Fin k → X ≃ₜ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hcomm : ∀ i j x, S i (S j x) = S j (S i x))
    (hmp : ∀ j, MeasurePreserving (S j) μ μ)
    (hsupp : ∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U)
    (huniq : ∀ ν : Measure X, IsProbabilityMeasure ν →
      (∀ j, MeasurePreserving (S j) ν ν) → ν = μ)
    (π : X → BinField k) (hπ_meas : Measurable π)
    (hπ_equiv : ∀ j : Fin k, ∀ x : X, π (S j x) = shift (Pi.single j (1 : ℤ)) (π x))
    (hπ_ae_cont : μ {x : X | ¬ ContinuousAt (fun y => π y 0) x} = 0) :
    let ν : Measure (BinField k) := μ.map π
    let K : Set (BinField k) := {w | ∀ U : Set (BinField k), IsOpen U → w ∈ U → 0 < ν U}
    IsStrictlyErgodicSubshift k K ν ∧
    (ZeroLatticeEntropy k ν → ZeroTopoEntropy k K) := by
  let ν := μ.map π
  let K := positiveSupport ν
  have hact := orbit_properties S μ hcomm hmp π hπ_equiv
  have hν : IsStationary k ν := stationary_push S μ π hπ_meas hact
  have hcont := ae_continuous_field S μ π hact hπ_ae_cont
  have hu : FieldUniform K ν :=
    field_uniform_of_push S μ hcomm huniq π hπ_meas hact hcont
  have hK : IsSubshift k K := support_subshift ν hν
  change IsStrictlyErgodicSubshift k K ν ∧
    (ZeroLatticeEntropy k ν → ZeroTopoEntropy k K)
  refine ⟨⟨hK, field_minimal ν hν hu, hν, support_full ν, ?_⟩, ?_⟩
  · intro ν' hν' hfull
    exact field_unique K ν hν hu ν' hν' hfull
  · exact field_zero_entropy hk hK.2.1 hu

end SimplexParity
end
