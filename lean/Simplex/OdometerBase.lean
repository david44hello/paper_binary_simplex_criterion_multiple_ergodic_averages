-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.Defs
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory Finset BigOperators
namespace SimplexParity

/-- The 1D dyadic odometer as the Cantor space `ℕ → Bit` of 2-adic binary digits
(compact, metrizable, totally disconnected, Borel space automatically from `Bit`). -/
abbrev Odom1 : Type := ℕ → Bit

/-- Adding `1` with carry on the 2-adic odometer `ℕ → Bit`. -/
def odomAddOneFun (x : Odom1) (n : ℕ) : Bit :=
  if ∀ m < n, x m = 1 then x n + 1 else x n

/-- Subtracting `1` with borrow on the 2-adic odometer `ℕ → Bit`. -/
def odomSubOneFun (x : Odom1) (n : ℕ) : Bit :=
  if ∀ m < n, x m = 0 then x n + 1 else x n

lemma odomSubOneFun_odomAddOneFun (x : Odom1) : odomSubOneFun (odomAddOneFun x) = x := by
  funext n
  unfold odomSubOneFun odomAddOneFun
  have hiff : (∀ m < n, (if ∀ r < m, x r = 1 then x m + 1 else x m) = 0) ↔ (∀ m < n, x m = 1) := by
    constructor
    · intro h m hm
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        have hlt : ∀ r < m, x r = 1 := fun r hr => ih r hr (lt_trans hr hm)
        have hm0 := h m hm
        rw [ite_cond_eq_true _ _ (eq_true hlt)] at hm0
        cases hxm : x m with
        | mk v =>
          fin_cases v
          · rw [hxm] at hm0; exact absurd hm0 (by decide)
          · rfl
    · intro h m hm
      have hlt : ∀ r < m, x r = 1 := fun r hr => h r (lt_trans hr hm)
      rw [ite_cond_eq_true _ _ (eq_true hlt), h m hm]; decide
  by_cases h : ∀ m < n, x m = 1
  · rw [ite_cond_eq_true _ _ (eq_true (hiff.mpr h)), ite_cond_eq_true _ _ (eq_true h)]
    cases x n with | mk v => fin_cases v <;> decide
  · rw [ite_cond_eq_false _ _ (eq_false (mt hiff.mp h)), ite_cond_eq_false _ _ (eq_false h)]

lemma odomAddOneFun_odomSubOneFun (x : Odom1) : odomAddOneFun (odomSubOneFun x) = x := by
  funext n
  unfold odomAddOneFun odomSubOneFun
  have hiff : (∀ m < n, (if ∀ r < m, x r = 0 then x m + 1 else x m) = 1) ↔ (∀ m < n, x m = 0) := by
    constructor
    · intro h m hm
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        have hlt : ∀ r < m, x r = 0 := fun r hr => ih r hr (lt_trans hr hm)
        have hm1 := h m hm
        rw [ite_cond_eq_true _ _ (eq_true hlt)] at hm1
        cases hxm : x m with
        | mk v =>
          fin_cases v
          · rfl
          · rw [hxm] at hm1; exact absurd hm1 (by decide)
    · intro h m hm
      have hlt : ∀ r < m, x r = 0 := fun r hr => h r (lt_trans hr hm)
      rw [ite_cond_eq_true _ _ (eq_true hlt), h m hm]; decide
  by_cases h : ∀ m < n, x m = 0
  · rw [ite_cond_eq_true _ _ (eq_true (hiff.mpr h)), ite_cond_eq_true _ _ (eq_true h)]
    cases x n with | mk v => fin_cases v <;> decide
  · rw [ite_cond_eq_false _ _ (eq_false (mt hiff.mp h)), ite_cond_eq_false _ _ (eq_false h)]

/-- The `+1` homeomorphism on the 1D dyadic odometer `Odom1 = ℕ → Bit`. -/
def odomAddOne : Odom1 ≃ₜ Odom1 :=
  { toFun := odomAddOneFun
    invFun := odomSubOneFun
    left_inv := odomSubOneFun_odomAddOneFun
    right_inv := odomAddOneFun_odomSubOneFun
    continuous_toFun := by
      refine continuous_pi fun n => ?_
      let restrictN : Odom1 → (Fin (n + 1) → Bit) := fun x m => x m.1
      have hcont : Continuous restrictN :=
        continuous_pi fun m => continuous_apply m.1
      let f : (Fin (n + 1) → Bit) → Bit := fun v =>
        if ∀ m : Fin (n + 1), m.1 < n → v m = 1 then v ⟨n, Nat.lt_succ_self n⟩ + 1
        else v ⟨n, Nat.lt_succ_self n⟩
      have heq : (fun x : Odom1 => odomAddOneFun x n) = f ∘ restrictN := by
        funext x; simp only [Function.comp, odomAddOneFun, f, restrictN]
        congr 1; apply propext
        exact ⟨fun h m hm => h m.1 hm, fun h m hm => h ⟨m, Nat.lt_succ_of_lt hm⟩ hm⟩
      rw [heq]
      exact continuous_of_discreteTopology.comp hcont
    continuous_invFun := by
      refine continuous_pi fun n => ?_
      let restrictN : Odom1 → (Fin (n + 1) → Bit) := fun x m => x m.1
      have hcont : Continuous restrictN :=
        continuous_pi fun m => continuous_apply m.1
      let f : (Fin (n + 1) → Bit) → Bit := fun v =>
        if ∀ m : Fin (n + 1), m.1 < n → v m = 0 then v ⟨n, Nat.lt_succ_self n⟩ + 1
        else v ⟨n, Nat.lt_succ_self n⟩
      have heq : (fun x : Odom1 => odomSubOneFun x n) = f ∘ restrictN := by
        funext x; simp only [Function.comp, odomSubOneFun, f, restrictN]
        congr 1; apply propext
        exact ⟨fun h m hm => h m.1 hm, fun h m hm => h ⟨m, Nat.lt_succ_of_lt hm⟩ hm⟩
      rw [heq]
      exact continuous_of_discreteTopology.comp hcont }

/-- Coordinatewise `ℤ^k`-shift on `Fin k → Odom1` applying `odomAddOne` on coordinate `j`. -/
def odomShift (k : ℕ) (j : Fin k) : (Fin k → Odom1) ≃ₜ (Fin k → Odom1) :=
  Homeomorph.piCongrRight fun i => if i = j then odomAddOne else Homeomorph.refl Odom1

/-- The coordinatewise odometer shifts commute. -/
theorem odomShift_comm (k : ℕ) (i j : Fin k) (z : Fin k → Odom1) :
    odomShift k i (odomShift k j z) = odomShift k j (odomShift k i z) := by
  funext r
  simp only [odomShift, Homeomorph.piCongrRight_apply]
  split_ifs <;> rfl

private def odomLow (x : Odom1) : ℕ → ℤ
  | 0 => 0
  | n + 1 => odomLow x n + if x n = 1 then (2 : ℤ) ^ n else 0

private lemma odomLow_add (x : Odom1) (n : ℕ) :
    odomLow (odomAddOneFun x) n +
      (if ∀ i < n, x i = 1 then (2 : ℤ) ^ n else 0) =
    odomLow x n + 1 := by
  induction n with
  | zero => simp [odomLow]
  | succ n ih =>
    have hc : (∀ i < n + 1, x i = 1) ↔ (∀ i < n, x i = 1) ∧ x n = 1 := by
      constructor
      · intro h
        exact ⟨fun i hi => h i (by omega), h n (by omega)⟩
      · rintro ⟨h, hn⟩ i hi
        by_cases e : i = n
        · simpa [e] using hn
        · exact h i (by omega)
    have h01 : (0 : Bit) ≠ 1 := by decide
    by_cases h : ∀ i < n, x i = 1
    · rw [if_pos h] at ih
      have hadd : odomAddOneFun x n = x n + 1 := if_pos h
      have hn : (∀ i < n + 1, x i = 1) ↔ x n = 1 :=
        hc.trans (and_iff_right h)
      simp only [odomLow, hadd, hn, pow_succ]
      rcases Bit.eq_zero_or_one (x n) with hx | hx <;>
        simp [hx, h01, Bit.add_self] <;> omega
    · rw [if_neg h, add_zero] at ih
      have hadd : odomAddOneFun x n = x n := if_neg h
      have hn : ¬∀ i < n + 1, x i = 1 := fun hh => h (hc.mp hh).1
      simp only [odomLow, hadd, if_neg hn, add_zero, ih]
      omega

private lemma odomLow_iterate (x : Odom1) (N m : ℕ) :
    ∃ a : ℤ, odomLow ((odomAddOne.toEquiv ^ m) x) N + (2 : ℤ) ^ N * a =
      odomLow x N + (m : ℤ) := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨a, ha⟩ := ih
    let y := (odomAddOne.toEquiv ^ m) x
    have hc := odomLow_add y N
    change odomLow y N + (2 : ℤ) ^ N * a = odomLow x N + (m : ℤ) at ha
    rw [pow_succ', Equiv.Perm.mul_apply, Nat.cast_succ]
    change ∃ b : ℤ, odomLow (odomAddOneFun y) N + (2 : ℤ) ^ N * b =
      odomLow x N + ((m : ℤ) + 1)
    by_cases h : ∀ i < N, y i = 1
    · rw [if_pos h] at hc
      refine ⟨a + 1, ?_⟩
      rw [mul_add, mul_one]
      omega
    · rw [if_neg h] at hc
      exact ⟨a, by omega⟩

private lemma odom_no_nat_period (x : Odom1) (n : ℕ)
    (h : (odomAddOne.toEquiv ^ n) x = x) : n = 0 := by
  obtain ⟨a, ha⟩ := odomLow_iterate x n n
  rw [h] at ha
  have hd : (2 : ℤ) ^ n ∣ (n : ℤ) := ⟨a, by omega⟩
  have hd' : (2 : ℕ) ^ n ∣ n := by exact_mod_cast hd
  have hlt : ∀ m : ℕ, m < 2 ^ m := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [pow_succ]
      omega
  by_contra hn
  exact (not_le_of_gt (hlt n)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd')

private lemma perm_apply_inverse {X : Type} (p : Equiv.Perm X) (x : X) :
    p (p⁻¹ x) = x :=
  p.apply_symm_apply x

private lemma odom_no_int_period (x : Odom1) (g : ℤ)
    (h : (odomAddOne.toEquiv ^ g) x = x) : g = 0 := by
  cases g with
  | ofNat n =>
    change (odomAddOne.toEquiv ^ (n : ℤ)) x = x at h
    rw [zpow_natCast] at h
    have hn := odom_no_nat_period x n h
    simp [hn]
  | negSucc n =>
    change (odomAddOne.toEquiv ^ (-((n + 1 : ℕ) : ℤ))) x = x at h
    rw [zpow_neg, zpow_natCast] at h
    have he := congrArg (fun y => (odomAddOne.toEquiv ^ (n + 1)) y) h
    change (odomAddOne.toEquiv ^ (n + 1))
        ((odomAddOne.toEquiv ^ (n + 1))⁻¹ x) =
      (odomAddOne.toEquiv ^ (n + 1)) x at he
    rw [perm_apply_inverse] at he
    have hn := odom_no_nat_period x (n + 1) he.symm
    omega

private lemma perm_intertwine {X Y : Type}
    (p : Equiv.Perm X) (q : Equiv.Perm Y) (f : X → Y)
    (h : ∀ x, f (p x) = q (f x)) (g : ℤ) (x : X) :
    f ((p ^ g) x) = (q ^ g) (f x) := by
  have hn : ∀ (n : ℕ) (y : X), f ((p ^ n) y) = (q ^ n) (f y) := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h, ih]
  cases g with
  | ofNat n =>
    change f ((p ^ (n : ℤ)) x) = (q ^ (n : ℤ)) (f x)
    rw [zpow_natCast, zpow_natCast]
    exact hn n x
  | negSucc n =>
    change f ((p ^ (-((n + 1 : ℕ) : ℤ))) x) =
      (q ^ (-((n + 1 : ℕ) : ℤ))) (f x)
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    apply (q ^ (n + 1)).injective
    rw [← hn, perm_apply_inverse, perm_apply_inverse]

private lemma fold_single_coordinate {X Y : Type} {k : ℕ}
    (F : Fin k → X → X) (i : Fin k) (f : X → Y) (G : Y → Y)
    (h : ∀ j x, f (F j x) = if j = i then G (f x) else f x)
    (l : List (Fin k)) (hl : l.Nodup) (x : X) :
    f (l.foldl (fun y j => F j y) x) =
      if i ∈ l then G (f x) else f x := by
  induction l generalizing x with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hj, hnd⟩ := List.nodup_cons.mp hl
    rw [List.foldl_cons, ih hnd, h]
    by_cases e : j = i
    · subst j
      simp [hj]
    · simp [e, Ne.symm e]

private lemma odom_act_coordinate {k : ℕ} (g : Lat k)
    (z : Fin k → Odom1) (i : Fin k) :
    actZ (fun j => (odomShift k j).toMeasurableEquiv) g z i =
      (odomAddOne.toEquiv ^ (g i)) (z i) := by
  let F : Fin k → (Fin k → Odom1) → (Fin k → Odom1) :=
    fun j x => ((odomShift k j).toEquiv ^ (g j)) x
  have hf : ∀ j x, F j x i =
      if j = i then (odomAddOne.toEquiv ^ (g i)) (x i) else x i := by
    intro j x
    by_cases e : j = i
    · subst j
      rw [if_pos rfl]
      exact perm_intertwine (odomShift k i).toEquiv odomAddOne.toEquiv
        (fun y => y i) (by
          intro y
          change odomShift k i y i = odomAddOne (y i)
          simp [odomShift, Homeomorph.piCongrRight_apply]) (g i) x
    · rw [if_neg e]
      have he := perm_intertwine (odomShift k j).toEquiv
        (1 : Equiv.Perm Odom1) (fun y => y i) (by
          intro y
          change odomShift k j y i = y i
          simp [odomShift, Homeomorph.piCongrRight_apply, Ne.symm e]) (g j) x
      rw [one_zpow] at he
      exact he
  have ha := fold_single_coordinate F i (fun y => y i)
    (fun y => (odomAddOne.toEquiv ^ (g i)) y) hf
    (List.finRange k) (List.nodup_finRange k) z
  rw [if_pos (List.mem_finRange i)] at ha
  exact ha

/-- The `ℤ^k`-action `odomShift k` on `Fin k → Odom1` is completely free:
no point has a nonzero period. -/
theorem odomShift_free (k : ℕ) (z : Fin k → Odom1) (g : Lat k)
    (h : actZ (fun j => (odomShift k j).toMeasurableEquiv) g z = z) : g = 0 := by
  funext i
  apply odom_no_int_period (z i)
  exact (odom_act_coordinate g z i).symm.trans (congrFun h i)

private lemma actZ_basis_apply {X : Type} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (i : Fin k) (x : X) :
    actZ S (basisVec i) x = S i x := by
  let F : Fin k → X → X := fun j y =>
    ((S j : Equiv.Perm X) ^ (basisVec i j)) y
  have hf : ∀ j y, id (F j y) = if j = i then S i (id y) else id y := by
    intro j y
    by_cases h : j = i
    · subst j
      simp [F, basisVec]
    · simp [F, basisVec, h]
  have he := fold_single_coordinate F i id (S i) hf
    (List.finRange k) (List.nodup_finRange k) x
  rw [if_pos (List.mem_finRange i)] at he
  exact he

private lemma actZ_preimage_of_generators {X : Type} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (E : Set X)
    (h : ∀ j, S j ⁻¹' E = E) (g : Lat k) :
    actZ S g ⁻¹' E = E := by
  have hp (j : Fin k) (x : X) :
      ((S j : Equiv.Perm X) ^ (g j)) x ∈ E ↔ x ∈ E := by
    have he := perm_intertwine (S j : Equiv.Perm X)
      (1 : Equiv.Perm Prop) (fun y => y ∈ E)
      (fun y => congrArg (fun A : Set X => y ∈ A) (h j)) (g j) x
    rw [one_zpow] at he
    exact Iff.of_eq he
  have hl (l : List (Fin k)) (x : X) :
      l.foldl (fun y j => ((S j : Equiv.Perm X) ^ (g j)) y) x ∈ E ↔ x ∈ E := by
    induction l generalizing x with
    | nil => exact Iff.rfl
    | cons j l ih =>
      rw [List.foldl_cons]
      exact (ih _).trans (hp j x)
  ext x
  exact hl (List.finRange k) x

private lemma generators_preimage_of_actZ {X : Type} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (E : Set X)
    (h : ∀ g : Lat k, actZ S g ⁻¹' E = E) (j : Fin k) :
    S j ⁻¹' E = E := by
  have he : actZ S (basisVec j) = S j := funext (actZ_basis_apply S j)
  rw [← he]
  exact h _

private def lowerOn {X : Type} [MeasurableSpace X]
    (μ ν : Measure X) (A : Set X) : Prop :=
  ∀ B : Set X, MeasurableSet B → B ⊆ A → μ B ≤ ν B

private lemma lowerOn_union {X : Type} [MeasurableSpace X]
    {μ ν : Measure X} {A B : Set X} (ha : MeasurableSet A)
    (hA : lowerOn μ ν A) (hB : lowerOn μ ν B) :
    lowerOn μ ν (A ∪ B) := by
  intro C hc hs
  have ha' := hA (C ∩ A) (hc.inter ha) Set.inter_subset_right
  have hb' := hB (C \ A) (hc.diff ha) (by
    intro x hx
    exact (hs hx.1).resolve_left hx.2)
  calc
    μ C = μ (C ∩ A) + μ (C \ A) := (measure_inter_add_diff C ha).symm
    _ ≤ ν (C ∩ A) + ν (C \ A) := add_le_add ha' hb'
    _ = ν C := measure_inter_add_diff C ha

private lemma lowerOn_finite_union {X J : Type} [MeasurableSpace X] [Fintype J]
    {μ ν : Measure X} (A : J → Set X)
    (hm : ∀ j, MeasurableSet (A j)) (hl : ∀ j, lowerOn μ ν (A j)) :
    lowerOn μ ν (⋃ j, A j) := by
  classical
  have aux (s : Finset J) : lowerOn μ ν (⋃ j ∈ s, A j) := by
    induction s using Finset.induction_on with
    | empty =>
      intro B _ hb
      have he : B = ∅ := by
        apply Set.eq_empty_of_subset_empty
        simpa using hb
      simp [he]
    | @insert j s hj ih =>
      have he : (⋃ i ∈ insert j s, A i) = A j ∪ ⋃ i ∈ s, A i := by
        ext x
        simp
      rw [he]
      exact lowerOn_union (hm j) (hl j) ih
  simpa using aux Finset.univ

private lemma lowerOn_increasing_union {X : Type} [MeasurableSpace X]
    {μ ν : Measure X} (A : ℕ → Set X) (hm : ∀ n, MeasurableSet (A n))
    (hmono : Monotone A) (hl : ∀ n, lowerOn μ ν (A n)) :
    lowerOn μ ν (⋃ n, A n) := by
  intro B hb hs
  have hmono' : Monotone (fun n => B ∩ A n) := by
    intro n m hnm
    exact fun _ hx => ⟨hx.1, hmono hnm hx.2⟩
  have he : B = ⋃ n, B ∩ A n := by
    rw [← Set.inter_iUnion, Set.inter_eq_self_of_subset_left hs]
  calc
    μ B = μ (⋃ n, B ∩ A n) := congrArg μ he
    _ = ⨆ n, μ (B ∩ A n) := hmono'.measure_iUnion
    _ ≤ ⨆ n, ν (B ∩ A n) := by
      exact iSup_mono fun n => hl n _ (hb.inter (hm n)) Set.inter_subset_right
    _ = ν (⋃ n, B ∩ A n) := hmono'.measure_iUnion.symm
    _ = ν B := congrArg ν he.symm

private lemma lowerOn_preimage {X : Type} [MeasurableSpace X]
    {μ ν : Measure X} (T : X ≃ᵐ X)
    (hμ : ∀ B : Set X, MeasurableSet B → μ (T ⁻¹' B) = μ B)
    (hν : ∀ B : Set X, MeasurableSet B → ν (T ⁻¹' B) = ν B)
    {A : Set X} (hA : lowerOn μ ν A) :
    lowerOn μ ν (T ⁻¹' A) := by
  intro B hb hs
  let C := T.symm ⁻¹' B
  have hc : MeasurableSet C := T.symm.measurable hb
  have he : T ⁻¹' C = B := by
    ext x
    simp [C]
  have hs' : C ⊆ A := by
    intro x hx
    have hh := hs (show T.symm x ∈ B from hx)
    change T (T.symm x) ∈ A at hh
    simpa using hh
  have hm := hμ C hc
  have hn := hν C hc
  rw [he] at hm hn
  rw [hm, hn]
  exact hA C hc hs'

private lemma invariant_lower_superset {X : Type} [MeasurableSpace X] {k : ℕ}
    (μ ν : Measure X) (T : Fin k → X ≃ᵐ X)
    (hμ : ∀ j, MeasurePreserving (T j) μ μ)
    (hν : ∀ j, MeasurePreserving (T j) ν ν)
    {A : Set X} (ha : MeasurableSet A) (hl : lowerOn μ ν A) :
    ∃ U : Set X, MeasurableSet U ∧ A ⊆ U ∧ lowerOn μ ν U ∧
      ∀ j, T j ⁻¹' U = U := by
  let D : Set X → Set X := fun B =>
    B ∪ ⋃ j, ((T j) ⁻¹' B ∪ (T j).symm ⁻¹' B)
  have hpre (ρ : Measure X) (hρ : ∀ j, MeasurePreserving (T j) ρ ρ)
      (j : Fin k) (B : Set X) (hb : MeasurableSet B) :
      ρ ((T j) ⁻¹' B) = ρ B :=
    (hρ j).measure_preimage hb.nullMeasurableSet
  have hinv (ρ : Measure X) (hρ : ∀ j, MeasurePreserving (T j) ρ ρ)
      (j : Fin k) (B : Set X) (hb : MeasurableSet B) :
      ρ ((T j).symm ⁻¹' B) = ρ B := by
    have he := hpre ρ hρ j _ ((T j).symm.measurable hb)
    have hh : (T j) ⁻¹' ((T j).symm ⁻¹' B) = B := by
      ext x
      simp
    rw [hh] at he
    exact he.symm
  have hstep (B : Set X) (hb : MeasurableSet B) (hB : lowerOn μ ν B) :
      MeasurableSet (D B) ∧ lowerOn μ ν (D B) := by
    have hm (j : Fin k) :
        MeasurableSet ((T j) ⁻¹' B ∪ (T j).symm ⁻¹' B) :=
      ((T j).measurable hb).union ((T j).symm.measurable hb)
    refine ⟨hb.union (MeasurableSet.iUnion hm), lowerOn_union hb hB ?_⟩
    apply lowerOn_finite_union _ hm
    intro j
    apply lowerOn_union ((T j).measurable hb)
    · exact lowerOn_preimage (T j) (hpre μ hμ j) (hpre ν hν j) hB
    · exact lowerOn_preimage (T j).symm (hinv μ hμ j) (hinv ν hν j) hB
  let V : ℕ → Set X := fun n => D^[n] A
  have hv (n : ℕ) : V (n + 1) = D (V n) := by
    exact Function.iterate_succ_apply' D n A
  have hV (n : ℕ) : MeasurableSet (V n) ∧ lowerOn μ ν (V n) := by
    induction n with
    | zero => exact ⟨ha, hl⟩
    | succ n ih =>
      rw [hv]
      exact hstep _ ih.1 ih.2
  have hmono : Monotone V := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hv]
    exact Set.subset_union_left
  let U := ⋃ n, V n
  refine ⟨U, MeasurableSet.iUnion fun n => (hV n).1,
    Set.subset_iUnion V 0, lowerOn_increasing_union V
      (fun n => (hV n).1) hmono (fun n => (hV n).2), ?_⟩
  have hclosed (j : Fin k) (x : X) (hx : x ∈ U) :
      T j x ∈ U ∧ (T j).symm x ∈ U := by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    constructor
    · apply Set.mem_iUnion.mpr
      refine ⟨n + 1, ?_⟩
      rw [hv]
      exact Or.inr (Set.mem_iUnion.mpr ⟨j, Or.inr (by
        change (T j).symm (T j x) ∈ V n
        simpa using hn)⟩)
    · apply Set.mem_iUnion.mpr
      refine ⟨n + 1, ?_⟩
      rw [hv]
      exact Or.inr (Set.mem_iUnion.mpr ⟨j, Or.inl (by
        change T j ((T j).symm x) ∈ V n
        simpa using hn)⟩)
  intro j
  ext x
  change T j x ∈ U ↔ x ∈ U
  constructor
  · intro hx
    simpa using (hclosed j (T j x) hx).2
  · intro hx
    exact (hclosed j x hx).1

private lemma prob_eq_of_lowerOn {X : Type} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set X} (ha : MeasurableSet A) (hfull : μ Aᶜ = 0)
    (hl : lowerOn μ ν A) : μ = ν := by
  have hle (B : Set X) (hb : MeasurableSet B) : μ B ≤ ν B := by
    have hz : μ (B \ A) = 0 :=
      measure_mono_null (fun _ hx => hx.2) hfull
    calc
      μ B = μ (B ∩ A) + μ (B \ A) := (measure_inter_add_diff B ha).symm
      _ = μ (B ∩ A) := by rw [hz, add_zero]
      _ ≤ ν (B ∩ A) := hl _ (hb.inter ha) Set.inter_subset_right
      _ ≤ ν B := measure_mono Set.inter_subset_left
  apply Measure.ext
  intro B hb
  have hsum (ρ : Measure X) [IsProbabilityMeasure ρ] :
      (ρ B).toReal + (ρ Bᶜ).toReal = 1 := by
    have he : ρ B + ρ Bᶜ = 1 := by
      have hd : (Set.univ : Set X) \ B = Bᶜ := by
        ext x
        simp
      simpa [hd] using (measure_inter_add_diff (μ := ρ) Set.univ hb)
    rw [← ENNReal.toReal_add (measure_ne_top ρ B) (measure_ne_top ρ Bᶜ), he]
    simp
  have h1 := ENNReal.toReal_mono (measure_ne_top ν B) (hle B hb)
  have h2 := ENNReal.toReal_mono (measure_ne_top ν Bᶜ) (hle Bᶜ hb.compl)
  have he : (μ B).toReal = (ν B).toReal := by
    linarith [hsum μ, hsum ν]
  have he' := congrArg ENNReal.ofReal he
  rwa [ENNReal.ofReal_toReal (measure_ne_top μ B),
    ENNReal.ofReal_toReal (measure_ne_top ν B)] at he'

private lemma rn_lower_partition {X : Type} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hac : ν ≪ μ) :
    ∃ A : Set X, MeasurableSet A ∧ lowerOn μ ν A ∧ lowerOn ν μ Aᶜ := by
  let f := ν.rnDeriv μ
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hd : μ.withDensity f = ν := by
    exact Measure.withDensity_rnDeriv_eq ν μ hac
  have hval (B : Set X) (hb : MeasurableSet B) :
      ν B = ∫⁻ x in B, f x ∂μ := by
    calc
      ν B = (μ.withDensity f) B := congrArg (fun ρ : Measure X => ρ B) hd.symm
      _ = _ := withDensity_apply f hb
  let A := {x | (1 : ENNReal) ≤ f x}
  refine ⟨A, measurableSet_le measurable_const hf, ?_, ?_⟩
  · intro B hb hs
    rw [hval B hb]
    calc
      μ B = ∫⁻ _x in B, (1 : ENNReal) ∂μ := by simp
      _ ≤ ∫⁻ x in B, f x ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hb] with x hx
        exact hs hx
  · intro B hb hs
    rw [hval B hb]
    calc
      (∫⁻ x in B, f x ∂μ) ≤ ∫⁻ _x in B, (1 : ENNReal) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hb] with x hx
        exact le_of_not_ge (hs hx)
      _ = μ B := by simp

private lemma ergodic_ac_unique {X : Type} [MeasurableSpace X] {k : ℕ}
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T : Fin k → X ≃ᵐ X)
    (hμ : ∀ j, MeasurePreserving (T j) μ μ)
    (hν : ∀ j, MeasurePreserving (T j) ν ν)
    (herg : ∀ E : Set X, MeasurableSet E →
      (∀ j, T j ⁻¹' E = E) → μ E = 0 ∨ μ E = 1)
    (hac : ν ≪ μ) : ν = μ := by
  obtain ⟨A, ha, hpos, hneg⟩ := rn_lower_partition μ ν hac
  by_cases hz : μ A = 0
  · have hfull : ν (Aᶜ)ᶜ = 0 := by
      rw [compl_compl]
      exact hac hz
    exact prob_eq_of_lowerOn ν μ ha.compl hfull hneg
  · obtain ⟨U, hu, hsub, hl, hi⟩ :=
      invariant_lower_superset μ ν T hμ hν ha hpos
    have hone : μ U = 1 := (herg U hu hi).resolve_left
      (fun he => hz (measure_mono_null hsub he))
    have hfull : μ Uᶜ = 0 := by
      rw [measure_compl hu (measure_ne_top μ U), measure_univ, hone, tsub_self]
    exact (prob_eq_of_lowerOn μ ν hu hfull hl).symm

private def normalizedPart {X : Type} [MeasurableSpace X]
    (μ : Measure X) (E : Set X) : Measure X :=
  (μ E)⁻¹ • μ.restrict E

private lemma normalizedPart_apply {X : Type} [MeasurableSpace X]
    (μ : Measure X) (E B : Set X) (hb : MeasurableSet B) :
    normalizedPart μ E B = (μ E)⁻¹ * μ (B ∩ E) := by
  rw [normalizedPart, Measure.smul_apply, Measure.restrict_apply hb, smul_eq_mul]

private lemma normalizedPart_prob {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (E : Set X) (he : μ E ≠ 0) :
    IsProbabilityMeasure (normalizedPart μ E) := by
  constructor
  rw [normalizedPart_apply μ E _ MeasurableSet.univ, Set.univ_inter]
  exact ENNReal.inv_mul_cancel he (measure_ne_top μ E)

private lemma normalizedPart_mp_meas {X : Type} [MeasurableSpace X]
    (μ : Measure X) (E : Set X) (he : MeasurableSet E) (T : X → X)
    (hT : MeasurePreserving T μ μ) (hi : T ⁻¹' E = E) :
    MeasurePreserving T (normalizedPart μ E) (normalizedPart μ E) := by
  refine ⟨hT.measurable, ?_⟩
  apply Measure.ext
  intro B hb
  rw [Measure.map_apply hT.measurable hb,
    normalizedPart_apply μ E _ (hT.measurable hb),
    normalizedPart_apply μ E _ hb]
  have heq : T ⁻¹' B ∩ E = T ⁻¹' (B ∩ E) := by
    rw [Set.preimage_inter, hi]
  rw [heq, hT.measure_preimage (hb.inter he).nullMeasurableSet]

private lemma normalizedPart_projection {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y] {k : ℕ}
    (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (T : Fin k → X ≃ᵐ X) (S : Fin k → Y ≃ᵐ Y)
    (p : Y → X) (hp : Measurable p)
    (heq : ∀ j y, p (S j y) = T j (p y))
    (hμ : ∀ j, MeasurePreserving (T j) μ μ)
    (hν : ∀ j, MeasurePreserving (S j) ν ν)
    (herg : ∀ A : Set X, MeasurableSet A →
      (∀ j, T j ⁻¹' A = A) → μ A = 0 ∨ μ A = 1)
    (hproj : ν.map p = μ)
    (E : Set Y) (he : MeasurableSet E) (hpos : ν E ≠ 0)
    (hi : ∀ j, S j ⁻¹' E = E) :
    (normalizedPart ν E).map p = μ := by
  let ρ := normalizedPart ν E
  letI : IsProbabilityMeasure ρ := normalizedPart_prob ν E hpos
  letI : IsProbabilityMeasure (ρ.map p) := by
    constructor
    rw [Measure.map_apply hp MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hρ (j : Fin k) : MeasurePreserving (S j) ρ ρ :=
    normalizedPart_mp_meas ν E he (S j) (hν j) (hi j)
  have hmap (j : Fin k) : MeasurePreserving (T j) (ρ.map p) (ρ.map p) := by
    refine ⟨(T j).measurable, ?_⟩
    have hc : (T j) ∘ p = p ∘ (S j) := funext fun y => (heq j y).symm
    rw [Measure.map_map (T j).measurable hp, hc,
      ← Measure.map_map hp (S j).measurable, (hρ j).map_eq]
  have hac : ρ.map p ≪ μ := by
    intro B hB
    obtain ⟨C, hbc, hc, hzero⟩ := exists_measurable_superset_of_null hB
    apply measure_mono_null hbc
    have hz : ν (p ⁻¹' C) = 0 := by
      rw [← Measure.map_apply hp hc, hproj, hzero]
    rw [Measure.map_apply hp hc]
    change normalizedPart ν E (p ⁻¹' C) = 0
    rw [normalizedPart_apply ν E _ (hp hc),
      measure_mono_null Set.inter_subset_left hz, mul_zero]
  exact ergodic_ac_unique μ (ρ.map p) T hμ hmap herg hac

private abbrev OdomLevel (k N : ℕ) := Fin k → Fin N → Bit

private def odomLevelProj (k N : ℕ) (z : Fin k → Odom1) : OdomLevel k N :=
  fun j i => z j i.val

private def odomLevelPad (k N : ℕ) (b : OdomLevel k N) : Fin k → Odom1 :=
  fun j m => if h : m < N then b j ⟨m, h⟩ else 0

private lemma odomLevelProj_pad (k N : ℕ) (b : OdomLevel k N) :
    odomLevelProj k N (odomLevelPad k N b) = b := by
  funext j i
  simp [odomLevelProj, odomLevelPad, i.isLt]

private lemma odomLevelProj_continuous (k N : ℕ) :
    Continuous (odomLevelProj k N) := by
  exact continuous_pi fun j => continuous_pi fun i =>
    (continuous_apply i.val).comp (continuous_apply j)

private lemma odomLevelPad_continuous (k N : ℕ) :
    Continuous (odomLevelPad k N) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro m
  by_cases h : m < N
  · simp only [odomLevelPad, dif_pos h]
    exact (continuous_apply (⟨m, h⟩ : Fin N)).comp (continuous_apply j)
  · simp only [odomLevelPad, dif_neg h]
    exact continuous_const

private lemma odomAddOne_prefix {x y : Odom1} {N : ℕ}
    (h : ∀ m < N, x m = y m) (n : ℕ) (hn : n < N) :
    odomAddOne x n = odomAddOne y n := by
  have hc : (∀ m < n, x m = 1) ↔ (∀ m < n, y m = 1) := by
    constructor
    · intro hx m hm
      rw [← h m (lt_trans hm hn)]
      exact hx m hm
    · intro hy m hm
      rw [h m (lt_trans hm hn)]
      exact hy m hm
  change odomAddOneFun x n = odomAddOneFun y n
  simp only [odomAddOneFun, hc, h n hn]

private lemma odomSubOne_prefix {x y : Odom1} {N : ℕ}
    (h : ∀ m < N, x m = y m) (n : ℕ) (hn : n < N) :
    odomAddOne.symm x n = odomAddOne.symm y n := by
  have hc : (∀ m < n, x m = 0) ↔ (∀ m < n, y m = 0) := by
    constructor
    · intro hx m hm
      rw [← h m (lt_trans hm hn)]
      exact hx m hm
    · intro hy m hm
      rw [h m (lt_trans hm hn)]
      exact hy m hm
  change odomSubOneFun x n = odomSubOneFun y n
  simp only [odomSubOneFun, hc, h n hn]

private lemma odomShift_prefix {k N : ℕ} (j : Fin k)
    {z w : Fin k → Odom1} (h : odomLevelProj k N z = odomLevelProj k N w) :
    odomLevelProj k N (odomShift k j z) =
      odomLevelProj k N (odomShift k j w) := by
  have he (r : Fin k) (m : ℕ) (hm : m < N) : z r m = w r m :=
    congrFun (congrFun h r) ⟨m, hm⟩
  funext r i
  simp only [odomLevelProj, odomShift, Homeomorph.piCongrRight_apply]
  by_cases hr : r = j
  · rw [if_pos hr]
    exact odomAddOne_prefix (he r) i.val i.isLt
  · rw [if_neg hr]
    exact he r i.val i.isLt

private def odomLevelShift (k N : ℕ) (j : Fin k)
    (b : OdomLevel k N) : OdomLevel k N :=
  odomLevelProj k N (odomShift k j (odomLevelPad k N b))

private lemma odomLevelShift_proj (k N : ℕ) (j : Fin k) (z : Fin k → Odom1) :
    odomLevelShift k N j (odomLevelProj k N z) =
      odomLevelProj k N (odomShift k j z) := by
  exact odomShift_prefix j (odomLevelProj_pad k N (odomLevelProj k N z))

private lemma odomLevelShift_surjective (k N : ℕ) (j : Fin k) :
    Function.Surjective (odomLevelShift k N j) := by
  intro b
  refine ⟨odomLevelProj k N ((odomShift k j).symm (odomLevelPad k N b)), ?_⟩
  rw [odomLevelShift_proj, Homeomorph.apply_symm_apply, odomLevelProj_pad]

private lemma odomLevelShift_bijective (k N : ℕ) (j : Fin k) :
    Function.Bijective (odomLevelShift k N j) :=
  Finite.surjective_iff_bijective.mp (odomLevelShift_surjective k N j)

private lemma odomLevelShift_comm (k N : ℕ) (i j : Fin k) (b : OdomLevel k N) :
    odomLevelShift k N i (odomLevelShift k N j b) =
      odomLevelShift k N j (odomLevelShift k N i b) := by
  have h (r : Fin k) :
      odomLevelShift k N r b = odomLevelProj k N (odomShift k r (odomLevelPad k N b)) :=
    rfl
  rw [h j, odomLevelShift_proj, h i, odomLevelShift_proj, odomShift_comm]

private def odomDrop (k N : ℕ) (b : OdomLevel k (N + 1)) : OdomLevel k N :=
  fun j i => b j i.castSucc

private def odomExtend (k N : ℕ) (b : OdomLevel k N) (d : Fin k → Bit) :
    OdomLevel k (N + 1) :=
  fun j i => if h : i.val < N then b j ⟨i.val, h⟩ else d j

private def odomTop (k N : ℕ) (b : OdomLevel k (N + 1)) : Fin k → Bit :=
  fun j => b j (Fin.last N)

private lemma odomDrop_extend (k N : ℕ) (b : OdomLevel k N) (d : Fin k → Bit) :
    odomDrop k N (odomExtend k N b d) = b := by
  funext j i
  simp [odomDrop, odomExtend, i.isLt]

private lemma odomTop_extend (k N : ℕ) (b : OdomLevel k N) (d : Fin k → Bit) :
    odomTop k N (odomExtend k N b d) = d := by
  funext j
  simp [odomTop, odomExtend]

private lemma odomExtend_drop_top (k N : ℕ) (b : OdomLevel k (N + 1)) :
    odomExtend k N (odomDrop k N b) (odomTop k N b) = b := by
  funext j i
  by_cases h : i.val < N
  · simp only [odomExtend, dif_pos h, odomDrop]
    rfl
  · have he : i = Fin.last N := by
      apply Fin.ext
      simp
      omega
    subst i
    simp [odomExtend, odomTop]

private lemma odomDrop_proj (k N : ℕ) (z : Fin k → Odom1) :
    odomDrop k N (odomLevelProj k (N + 1) z) = odomLevelProj k N z :=
  rfl

private lemma odomDrop_shift (k N : ℕ) (j : Fin k) (b : OdomLevel k (N + 1)) :
    odomDrop k N (odomLevelShift k (N + 1) j b) =
      odomLevelShift k N j (odomDrop k N b) := by
  let z := odomLevelPad k (N + 1) b
  have he : odomLevelProj k (N + 1) z = b := odomLevelProj_pad k (N + 1) b
  rw [← he, odomLevelShift_proj, odomDrop_proj, odomDrop_proj, odomLevelShift_proj]

private def odomFiberShift (k N : ℕ) (j : Fin k) (b : OdomLevel k N)
    (d : Fin k → Bit) : Fin k → Bit :=
  odomTop k N (odomLevelShift k (N + 1) j (odomExtend k N b d))

private lemma odomFiberShift_eq (k N : ℕ) (j : Fin k) (b : OdomLevel k N)
    (d : Fin k → Bit) :
    odomLevelShift k (N + 1) j (odomExtend k N b d) =
      odomExtend k N (odomLevelShift k N j b) (odomFiberShift k N j b d) := by
  have he := odomExtend_drop_top k N
    (odomLevelShift k (N + 1) j (odomExtend k N b d))
  rw [odomDrop_shift, odomDrop_extend] at he
  exact he.symm

private lemma odomFiberShift_bijective (k N : ℕ) (j : Fin k) (b : OdomLevel k N) :
    Function.Bijective (odomFiberShift k N j b) := by
  apply Finite.injective_iff_bijective.mp
  intro d e h
  have he : odomLevelShift k (N + 1) j (odomExtend k N b d) =
      odomLevelShift k (N + 1) j (odomExtend k N b e) := by
    rw [odomFiberShift_eq, odomFiberShift_eq, h]
  have hd := (odomLevelShift_bijective k (N + 1) j).1 he
  have ht := congrArg (odomTop k N) hd
  rwa [odomTop_extend, odomTop_extend] at ht

private def levelAction {X : Type} {k : ℕ}
    (T : Fin k → X → X) (N : ℕ) (j : Fin k)
    (x : X × OdomLevel k N) : X × OdomLevel k N :=
  (T j x.1, odomLevelShift k N j x.2)

private def levelProjection {X : Type} (k N : ℕ)
    (x : X × (Fin k → Odom1)) : X × OdomLevel k N :=
  (x.1, odomLevelProj k N x.2)

private def levelTransition {X : Type} (k N : ℕ)
    (x : X × OdomLevel k (N + 1)) : X × OdomLevel k N :=
  (x.1, odomDrop k N x.2)

private def levelLift {X : Type} (k N : ℕ) (d : Fin k → Bit)
    (x : X × OdomLevel k N) : X × OdomLevel k (N + 1) :=
  (x.1, odomExtend k N x.2 d)

private lemma levelProjection_equivariant {X : Type} {k : ℕ}
    (T : Fin k → X → X) (N : ℕ) (j : Fin k)
    (x : X × (Fin k → Odom1)) :
    levelProjection k N (T j x.1, odomShift k j x.2) =
      levelAction T N j (levelProjection k N x) := by
  simp only [levelProjection, levelAction, odomLevelShift_proj]

private lemma levelTransition_equivariant {X : Type} {k : ℕ}
    (T : Fin k → X → X) (N : ℕ) (j : Fin k)
    (x : X × OdomLevel k (N + 1)) :
    levelTransition k N (levelAction T (N + 1) j x) =
      levelAction T N j (levelTransition k N x) := by
  simp only [levelTransition, levelAction, odomDrop_shift]

private lemma levelLift_equivariant {X : Type} {k : ℕ}
    (T : Fin k → X → X) (N : ℕ) (j : Fin k)
    (d : Fin k → Bit) (x : X × OdomLevel k N) :
    levelAction T (N + 1) j (levelLift k N d x) =
      levelLift k N (odomFiberShift k N j x.2 d) (levelAction T N j x) := by
  simp only [levelAction, levelLift, odomFiberShift_eq]

private lemma levelProjection_continuous {X : Type} [TopologicalSpace X]
    (k N : ℕ) :
    Continuous (levelProjection (X := X) k N) :=
  continuous_fst.prodMk ((odomLevelProj_continuous k N).comp continuous_snd)

private lemma levelLift_measurable {X : Type} [MeasurableSpace X]
    (k N : ℕ) (d : Fin k → Bit) :
    Measurable (levelLift (X := X) k N d) := by
  have hm : Measurable (fun b : OdomLevel k N => odomExtend k N b d) :=
    measurable_of_countable _
  exact measurable_fst.prodMk (hm.comp measurable_snd)

private lemma levelAction_measurable {X : Type} [MeasurableSpace X] {k : ℕ}
    (T : Fin k → X → X) (hT : ∀ j, Measurable (T j)) (N : ℕ) (j : Fin k) :
    Measurable (levelAction T N j) := by
  have hm : Measurable (odomLevelShift k N j) := measurable_of_countable _
  exact ((hT j).comp measurable_fst).prodMk (hm.comp measurable_snd)

private lemma levelTransition_measurable {X : Type} [MeasurableSpace X]
    (k N : ℕ) :
    Measurable (levelTransition (X := X) k N) := by
  have hm : Measurable (odomDrop k N) := measurable_of_countable _
  exact measurable_fst.prodMk (hm.comp measurable_snd)

private def levelCount {X : Type} {k N : ℕ}
    (E : Set (X × OdomLevel k (N + 1))) (x : X × OdomLevel k N) : ℕ := by
  classical
  exact ∑ d : Fin k → Bit, if levelLift k N d x ∈ E then 1 else 0

private lemma levelCount_invariant {X : Type} {k N : ℕ}
    (T : Fin k → X → X) (E : Set (X × OdomLevel k (N + 1)))
    (hi : ∀ j, levelAction T (N + 1) j ⁻¹' E = E)
    (j : Fin k) (x : X × OdomLevel k N) :
    levelCount E (levelAction T N j x) = levelCount E x := by
  classical
  let e := Equiv.ofBijective (odomFiberShift k N j x.2)
    (odomFiberShift_bijective k N j x.2)
  let f : (Fin k → Bit) → ℕ :=
    fun d => if levelLift k N d (levelAction T N j x) ∈ E then 1 else 0
  change (∑ d, f d) = _
  rw [← Equiv.sum_comp e f]
  unfold levelCount
  apply Finset.sum_congr rfl
  intro d _
  have he : levelLift k N (e d) (levelAction T N j x) ∈ E ↔
      levelLift k N d x ∈ E := by
    change levelLift k N (odomFiberShift k N j x.2 d)
      (levelAction T N j x) ∈ E ↔ _
    rw [← levelLift_equivariant]
    exact Set.ext_iff.mp (hi j) (levelLift k N d x)
  simp only [f, he]

private lemma levelCount_measurable {X : Type} [MeasurableSpace X] {k N : ℕ}
    (E : Set (X × OdomLevel k (N + 1))) (he : MeasurableSet E) :
    Measurable (levelCount E) := by
  classical
  unfold levelCount
  apply Finset.measurable_sum
  intro d _
  exact Measurable.ite ((levelLift_measurable k N d) he)
    measurable_const measurable_const

private def levelErgodic {X : Type} [MeasurableSpace X] {k : ℕ}
    (T : Fin k → X → X) (N : ℕ) (μ : Measure (X × OdomLevel k N)) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ j, MeasurePreserving (levelAction T N j) μ μ) ∧
  ∀ E : Set (X × OdomLevel k N), MeasurableSet E →
    (∀ j, levelAction T N j ⁻¹' E = E) → μ E = 0 ∨ μ E = 1

private lemma levelCount_ae_constant {X : Type} [MeasurableSpace X] {k N : ℕ}
    (T : Fin k → X → X) (μ : Measure (X × OdomLevel k N))
    (hμ : levelErgodic T N μ)
    (E : Set (X × OdomLevel k (N + 1))) (he : MeasurableSet E)
    (hi : ∀ j, levelAction T (N + 1) j ⁻¹' E = E) :
    ∃ c : ℕ, ∀ᵐ x ∂μ, levelCount E x = c := by
  letI : IsProbabilityMeasure μ := hμ.1
  let A : ℕ → Set (X × OdomLevel k N) := fun c => {x | levelCount E x = c}
  have hm (c : ℕ) : MeasurableSet (A c) :=
    (levelCount_measurable E he) (measurableSet_singleton c)
  have hinv (c : ℕ) (j : Fin k) : levelAction T N j ⁻¹' A c = A c := by
    ext x
    change levelCount E (levelAction T N j x) = c ↔ levelCount E x = c
    rw [levelCount_invariant T E hi]
  have hex : ∃ c, μ (A c) ≠ 0 := by
    by_contra h
    push_neg at h
    have hz : μ (⋃ c, A c) = 0 := measure_iUnion_null h
    have hu : (⋃ c, A c) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      exact Set.mem_iUnion.mpr ⟨levelCount E x, rfl⟩
    rw [hu, measure_univ] at hz
    exact one_ne_zero hz
  obtain ⟨c, hc⟩ := hex
  have hone := (hμ.2.2 (A c) (hm c) (hinv c)).resolve_left hc
  refine ⟨c, ?_⟩
  apply ae_iff.mpr
  change μ (A c)ᶜ = 0
  rw [measure_compl (hm c) (measure_ne_top μ _), measure_univ, hone, tsub_self]

private lemma level_zero {X : Type} [MeasurableSpace X] {k : ℕ}
    (T : Fin k → X → X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : ∀ j, MeasurePreserving (T j) μ μ)
    (herg : ∀ E : Set X, MeasurableSet E →
      (∀ j, T j ⁻¹' E = E) → μ E = 0 ∨ μ E = 1) :
    ∃ ν : Measure (X × OdomLevel k 0),
      levelErgodic T 0 ν ∧ ν.map Prod.fst = μ := by
  let b : OdomLevel k 0 := fun _ i => Fin.elim0 i
  let f : X → X × OdomLevel k 0 := fun x => (x, b)
  have hf : Measurable f := measurable_id.prodMk measurable_const
  have heq (j : Fin k) : levelAction T 0 j ∘ f = f ∘ T j := by
    funext x
    apply Prod.ext
    · rfl
    · funext r i
      exact Fin.elim0 i
  have hm (j : Fin k) : Measurable (levelAction T 0 j) :=
    levelAction_measurable T (fun r => (hmp r).measurable) 0 j
  refine ⟨μ.map f, ⟨?_, ?_, ?_⟩, ?_⟩
  · constructor
    rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]
  · intro j
    refine ⟨hm j, ?_⟩
    rw [Measure.map_map (hm j) hf, heq,
      ← Measure.map_map hf (hmp j).measurable, (hmp j).map_eq]
  · intro E he hi
    rw [Measure.map_apply hf he]
    apply herg _ (hf he)
    intro j
    rw [← Set.preimage_comp, ← heq, Set.preimage_comp, hi]
  · rw [Measure.map_map measurable_fst hf]
    change μ.map id = μ
    exact Measure.map_id

private def levelLiftSum {X : Type} [MeasurableSpace X] {k N : ℕ}
    (μ : Measure (X × OdomLevel k N)) :
    Measure (X × OdomLevel k (N + 1)) :=
  Measure.sum fun d : Fin k → Bit => μ.map (levelLift k N d)

private lemma levelLiftSum_apply {X : Type} [MeasurableSpace X] {k N : ℕ}
    (μ : Measure (X × OdomLevel k N))
    (E : Set (X × OdomLevel k (N + 1))) (he : MeasurableSet E) :
    levelLiftSum μ E = ∫⁻ x, (levelCount E x : ENNReal) ∂μ := by
  classical
  let A : (Fin k → Bit) → Set (X × OdomLevel k N) :=
    fun d => levelLift k N d ⁻¹' E
  let f : (Fin k → Bit) → (X × OdomLevel k N) → ENNReal :=
    fun d => (A d).indicator (fun _ => 1)
  have ha (d : Fin k → Bit) : MeasurableSet (A d) :=
    (levelLift_measurable k N d) he
  have hf (d : Fin k → Bit) : Measurable (f d) :=
    measurable_const.indicator (ha d)
  have hcount : (fun x => (levelCount E x : ENNReal)) =
      fun x => ∑ d : Fin k → Bit, f d x := by
    funext x
    unfold levelCount
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : levelLift k N d x ∈ E
    · simp [f, A, Set.indicator, hd]
    · simp [f, A, Set.indicator, hd]
  rw [hcount, lintegral_finsetSum Finset.univ (f := f) (fun d _ => hf d)]
  simp only [levelLiftSum, Measure.sum_apply, he, tsum_fintype]
  apply Finset.sum_congr rfl
  intro d _
  rw [Measure.map_apply (levelLift_measurable k N d) he]
  change μ (A d) = ∫⁻ x, (A d).indicator (fun _ => (1 : ENNReal)) x ∂μ
  rw [lintegral_indicator (ha d)]
  simp

private lemma levelCount_preimage {X : Type} {k N : ℕ}
    (T : Fin k → X → X) (j : Fin k)
    (E : Set (X × OdomLevel k (N + 1))) (x : X × OdomLevel k N) :
    levelCount (levelAction T (N + 1) j ⁻¹' E) x =
      levelCount E (levelAction T N j x) := by
  classical
  let e := Equiv.ofBijective (odomFiberShift k N j x.2)
    (odomFiberShift_bijective k N j x.2)
  let f : (Fin k → Bit) → ℕ :=
    fun d => if levelLift k N d (levelAction T N j x) ∈ E then 1 else 0
  change _ = ∑ d, f d
  rw [← Equiv.sum_comp e f]
  unfold levelCount
  apply Finset.sum_congr rfl
  intro d _
  simp only [Set.mem_preimage, levelLift_equivariant]
  rfl

private lemma levelLiftSum_mp {X : Type} [MeasurableSpace X] {k N : ℕ}
    (T : Fin k → X → X) (hT : ∀ j, Measurable (T j))
    (μ : Measure (X × OdomLevel k N)) (hμ : levelErgodic T N μ)
    (j : Fin k) :
    MeasurePreserving (levelAction T (N + 1) j) (levelLiftSum μ) (levelLiftSum μ) := by
  have hm := levelAction_measurable T hT (N + 1) j
  refine ⟨hm, ?_⟩
  apply Measure.ext
  intro E he
  rw [Measure.map_apply hm he, levelLiftSum_apply μ _ (hm he),
    levelLiftSum_apply μ E he]
  have hf : Measurable (fun x => (levelCount E x : ENNReal)) :=
    (measurable_of_countable (fun n : ℕ => (n : ENNReal))).comp
      (levelCount_measurable E he)
  calc
    _ = ∫⁻ x, (levelCount E (levelAction T N j x) : ENNReal) ∂μ := by
      simp only [levelCount_preimage]
    _ = ∫⁻ x, (levelCount E x : ENNReal) ∂(μ.map (levelAction T N j)) := by
      rw [lintegral_map] <;> first | exact hf | exact (hμ.2.1 j).measurable
    _ = _ := by rw [(hμ.2.1 j).map_eq]

private lemma levelLiftSum_mass {X : Type} [MeasurableSpace X] {k N : ℕ}
    (μ : Measure (X × OdomLevel k N)) [IsProbabilityMeasure μ]
    (E : Set (X × OdomLevel k (N + 1))) (he : MeasurableSet E)
    (c : ℕ) (hc : ∀ᵐ x ∂μ, levelCount E x = c) :
    levelLiftSum μ E = (c : ENNReal) := by
  rw [levelLiftSum_apply μ E he]
  calc
    _ = ∫⁻ _x, (c : ENNReal) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hc] with x hx
      rw [hx]
    _ = _ := by simp

private lemma levelLiftSum_inter {X : Type} [MeasurableSpace X] {k N : ℕ}
    (μ : Measure (X × OdomLevel k N))
    (E : Set (X × OdomLevel k (N + 1))) (he : MeasurableSet E)
    (c : ℕ) (hc : ∀ᵐ x ∂μ, levelCount E x = c)
    (B : Set (X × OdomLevel k N)) (hb : MeasurableSet B) :
    levelLiftSum μ (levelTransition k N ⁻¹' B ∩ E) =
      (c : ENNReal) * μ B := by
  classical
  rw [levelLiftSum_apply μ _ (((levelTransition_measurable k N) hb).inter he)]
  calc
    _ = ∫⁻ x, B.indicator (fun _ => (c : ENNReal)) x ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hc] with x hx
      have hl (d : Fin k → Bit) :
          levelTransition k N (levelLift k N d x) = x := by
        simp [levelTransition, levelLift, odomDrop_extend]
      by_cases h : x ∈ B
      · rw [Set.indicator_of_mem h, ← hx]
        simp only [levelCount, Set.mem_inter_iff, Set.mem_preimage, hl, h, true_and]
      · rw [Set.indicator_of_notMem h]
        simp [levelCount, hl, h]
    _ = _ := by
      rw [lintegral_indicator hb]
      simp

private lemma level_successor {X : Type} [MeasurableSpace X] {k N : ℕ}
    (T : Fin k → X → X) (hT : ∀ j, Measurable (T j))
    (μ : Measure (X × OdomLevel k N)) (hμ : levelErgodic T N μ) :
    ∃ ν : Measure (X × OdomLevel k (N + 1)),
      levelErgodic T (N + 1) ν ∧ ν.map (levelTransition k N) = μ := by
  classical
  letI : IsProbabilityMeasure μ := hμ.1
  let σ := levelLiftSum μ
  let P : ℕ → Prop := fun c =>
    c ≠ 0 ∧ ∃ E : Set (X × OdomLevel k (N + 1)), MeasurableSet E ∧
      (∀ j, levelAction T (N + 1) j ⁻¹' E = E) ∧
      ∀ᵐ x ∂μ, levelCount E x = c
  have hex : ∃ c, P c := by
    refine ⟨Fintype.card (Fin k → Bit), Fintype.card_ne_zero,
      Set.univ, MeasurableSet.univ, fun j => Set.preimage_univ, ?_⟩
    exact Eventually.of_forall fun x => by simp [levelCount]
  let c := Nat.find hex
  have hmin : P c := Nat.find_spec hex
  obtain ⟨hc, E, he, hi, hae⟩ := hmin
  have hmass : σ E = (c : ENNReal) := levelLiftSum_mass μ E he c hae
  have hpos : (c : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hc
  have hfin : (c : ENNReal) ≠ ⊤ := by simp
  have hcancel : (c : ENNReal)⁻¹ * (c : ENNReal) = 1 :=
    ENNReal.inv_mul_cancel hpos hfin
  refine ⟨normalizedPart σ E, ⟨?_, ?_, ?_⟩, ?_⟩
  · constructor
    rw [normalizedPart_apply σ E _ MeasurableSet.univ, Set.univ_inter,
      hmass, hcancel]
  · intro j
    exact normalizedPart_mp_meas σ E he _ (levelLiftSum_mp T hT μ hμ j) (hi j)
  · intro F hf hfi
    have hme := hf.inter he
    have hinv (j : Fin k) :
        levelAction T (N + 1) j ⁻¹' (F ∩ E) = F ∩ E := by
      rw [Set.preimage_inter, hfi j, hi j]
    obtain ⟨d, hd⟩ := levelCount_ae_constant T μ hμ (F ∩ E) hme hinv
    have hmass' : σ (F ∩ E) = (d : ENNReal) :=
      levelLiftSum_mass μ _ hme d hd
    rw [normalizedPart_apply σ E F hf]
    by_cases hz : d = 0
    · left
      rw [hmass', hz, Nat.cast_zero, mul_zero]
    · right
      have hcd : c ≤ d :=
        Nat.find_min' hex (show P d from ⟨hz, F ∩ E, hme, hinv, hd⟩)
      have heq : σ (F ∩ E) = σ E := by
        apply le_antisymm (measure_mono Set.inter_subset_right)
        rw [hmass, hmass']
        exact Nat.cast_le.mpr hcd
      rw [heq, hmass, hcancel]
  · apply Measure.ext
    intro B hb
    have hp := levelTransition_measurable (X := X) k N
    have hint : σ (levelTransition k N ⁻¹' B ∩ E) =
        (c : ENNReal) * μ B :=
      levelLiftSum_inter μ E he c hae B hb
    rw [Measure.map_apply hp hb, normalizedPart_apply σ E _ (hp hb),
      hmass, hint, ← mul_assoc, hcancel, one_mul]

private lemma compatible_levels {X : Type} [MeasurableSpace X] {k : ℕ}
    (T : Fin k → X → X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : ∀ j, MeasurePreserving (T j) μ μ)
    (herg : ∀ E : Set X, MeasurableSet E →
      (∀ j, T j ⁻¹' E = E) → μ E = 0 ∨ μ E = 1) :
    ∃ ν : (N : ℕ) → Measure (X × OdomLevel k N),
      (∀ N, levelErgodic T N (ν N)) ∧
      (∀ N, (ν (N + 1)).map (levelTransition k N) = ν N) ∧
      (ν 0).map Prod.fst = μ := by
  classical
  obtain ⟨ν₀, hν₀, hproj⟩ := level_zero T μ hmp herg
  let L := fun N : ℕ => {ρ : Measure (X × OdomLevel k N) // levelErgodic T N ρ}
  have hnext (N : ℕ) (ρ : L N) :
      ∃ σ : L (N + 1), σ.val.map (levelTransition k N) = ρ.val := by
    obtain ⟨σ, hσ, he⟩ := level_successor T
      (fun j => (hmp j).measurable) ρ.val ρ.property
    exact ⟨⟨σ, hσ⟩, he⟩
  let next : (N : ℕ) → L N → L (N + 1) :=
    fun N ρ => Classical.choose (hnext N ρ)
  let v : (N : ℕ) → L N := Nat.rec (motive := L) ⟨ν₀, hν₀⟩ next
  refine ⟨fun N => (v N).val, fun N => (v N).property, ?_, hproj⟩
  intro N
  exact Classical.choose_spec (hnext N (v N))

private def levelCyl (X : Type) [MeasurableSpace X] (k : ℕ) :
    Set (Set (X × (Fin k → Odom1))) :=
  {A | ∃ (N : ℕ) (B : Set (X × OdomLevel k N)),
    MeasurableSet B ∧ levelProjection k N ⁻¹' B = A}

private lemma levelCyl_inter {X : Type} [MeasurableSpace X] {k : ℕ}
    {A D : Set (X × (Fin k → Odom1))}
    (ha : A ∈ levelCyl X k) (hd : D ∈ levelCyl X k) :
    A ∩ D ∈ levelCyl X k := by
  have up (N M : ℕ) (h : N ≤ M) (B : Set (X × OdomLevel k N))
      (hb : MeasurableSet B) :
      ∃ B' : Set (X × OdomLevel k M), MeasurableSet B' ∧
        levelProjection k M ⁻¹' B' = levelProjection k N ⁻¹' B := by
    let q : OdomLevel k M → OdomLevel k N :=
      fun b j i => b j (Fin.castLE h i)
    let p : X × OdomLevel k M → X × OdomLevel k N :=
      fun x => (x.1, q x.2)
    have hp : Measurable p :=
      measurable_fst.prodMk ((measurable_of_countable q).comp measurable_snd)
    exact ⟨p ⁻¹' B, hp hb, rfl⟩
  obtain ⟨N, B, hb, rfl⟩ := ha
  obtain ⟨M, F, hf, rfl⟩ := hd
  obtain ⟨B', hb', he⟩ := up N (max N M) (le_max_left _ _) B hb
  obtain ⟨F', hf', he'⟩ := up M (max N M) (le_max_right _ _) F hf
  refine ⟨max N M, B' ∩ F', hb'.inter hf', ?_⟩
  rw [Set.preimage_inter, he, he']

private lemma levelCyl_generate {X : Type}
    [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (k : ℕ) :
    (inferInstance : MeasurableSpace (X × (Fin k → Odom1))) =
      MeasurableSpace.generateFrom (levelCyl X k) := by
  apply le_antisymm
  · let m := MeasurableSpace.generateFrom (levelCyl X k)
    have hp (N : ℕ) :
        @Measurable (X × (Fin k → Odom1)) (X × OdomLevel k N)
          m _ (levelProjection k N) := by
      intro B hb
      exact MeasurableSpace.measurableSet_generateFrom
        (show levelProjection k N ⁻¹' B ∈ levelCyl X k from ⟨N, B, hb, rfl⟩)
    have hfst : @Measurable (X × (Fin k → Odom1)) X m _ Prod.fst := by
      have hf := measurable_fst.comp (hp 0)
      exact hf
    have hsnd : @Measurable (X × (Fin k → Odom1)) (Fin k → Odom1)
        m _ Prod.snd := by
      apply measurable_pi_iff.mpr
      intro j
      apply measurable_pi_iff.mpr
      intro n
      exact (measurable_pi_apply (Fin.last n)).comp
        ((measurable_pi_apply j).comp (measurable_snd.comp (hp (n + 1))))
    have hid := hfst.prodMk hsnd
    intro A ha
    exact hid ha
  · apply MeasurableSpace.generateFrom_le
    rintro A ⟨N, B, hb, rfl⟩
    exact (levelProjection_continuous k N).measurable hb

private lemma extend_cylinder_content {Y : Type} [MeasurableSpace Y]
    (C : Set (Set Y))
    (hgen : (inferInstance : MeasurableSpace Y) = MeasurableSpace.generateFrom C)
    (w : Set Y → ENNReal) (h0 : w ∅ = 0)
    (hsplit : ∀ s ∈ C, ∀ t : Set Y, w (t ∩ s) + w (t \ s) ≤ w t)
    (hcover : ∀ s ∈ C, ∀ f : ℕ → Set Y, s ⊆ ⋃ n, f n →
      w s ≤ ∑' n, w (f n)) :
    ∃ ρ : Measure Y, ∀ s ∈ C, ρ s = w s := by
  let a := OuterMeasure.ofFunction w h0
  have ha (s : Set Y) :
      a s = ⨅ (f : ℕ → Set Y) (_ : s ⊆ ⋃ i, f i), ∑' i, w (f i) := by
    rfl
  have hu (s : Set Y) : a s ≤ w s := by
    let f : ℕ → Set Y := fun n => if n = 0 then s else ∅
    have hs : s ⊆ ⋃ n, f n := by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨0, by simpa [f] using hx⟩
    rw [ha]
    refine iInf_le_of_le f (iInf_le_of_le hs ?_)
    rw [tsum_eq_single 0]
    · simp [f]
    · intro n hn
      simp [f, hn, h0]
  have hcar : (inferInstance : MeasurableSpace Y) ≤ a.caratheodory := by
    rw [hgen]
    apply MeasurableSpace.generateFrom_le
    intro s hs
    have hle (t : Set Y) : a (t ∩ s) + a (t \ s) ≤ a t := by
      rw [ha t]
      apply le_iInf
      intro f
      apply le_iInf
      intro hf
      have h₁ : t ∩ s ⊆ ⋃ n, f n ∩ s := by
        intro x hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hf hx.1)
        exact Set.mem_iUnion.mpr ⟨n, hn, hx.2⟩
      have h₂ : t \ s ⊆ ⋃ n, f n \ s := by
        intro x hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hf hx.1)
        exact Set.mem_iUnion.mpr ⟨n, hn, hx.2⟩
      calc
        _ ≤ a (⋃ n, f n ∩ s) + a (⋃ n, f n \ s) :=
          add_le_add (measure_mono h₁) (measure_mono h₂)
        _ ≤ (∑' n, a (f n ∩ s)) + ∑' n, a (f n \ s) :=
          add_le_add (measure_iUnion_le _) (measure_iUnion_le _)
        _ = ∑' n, (a (f n ∩ s) + a (f n \ s)) := ENNReal.tsum_add.symm
        _ ≤ ∑' n, w (f n) := by
          apply ENNReal.tsum_le_tsum
          intro n
          exact (add_le_add (hu _) (hu _)).trans (hsplit s hs _)
    have hge (t : Set Y) : a t ≤ a (t ∩ s) + a (t \ s) := by
      calc
        a t ≤ a ((t ∩ s) ∪ (t \ s)) := by
          apply measure_mono
          intro x hx
          by_cases h : x ∈ s
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, h⟩
        _ ≤ _ := measure_union_le _ _
    first
    | exact fun t => le_antisymm (hge t) (hle t)
    | exact hle
    | exact fun t => le_antisymm (hle t) (hge t)
  refine ⟨a.toMeasure hcar, ?_⟩
  intro s hs
  have hms : MeasurableSet s := by
    have hh := MeasurableSpace.measurableSet_generateFrom hs
    rw [← hgen] at hh
    exact hh
  have he : a s = w s := by
    apply le_antisymm (hu s)
    rw [ha]
    exact le_iInf fun f => le_iInf fun hf => hcover s hs f hf
  exact (toMeasure_apply a hcar hms).trans he

private lemma stable_cylinder_limit {Y : Type} [MeasurableSpace Y]
    (C : Set (Set Y))
    (hgen : (inferInstance : MeasurableSpace Y) = MeasurableSpace.generateFrom C)
    (huniv : Set.univ ∈ C)
    (hcompl : ∀ s ∈ C, sᶜ ∈ C)
    (hinter : ∀ s ∈ C, ∀ t ∈ C, s ∩ t ∈ C)
    (σ : ℕ → Measure Y) (hprob : ∀ n, IsProbabilityMeasure (σ n))
    (hstable : ∀ s ∈ C, ∃ b : ENNReal, ∀ᶠ n in atTop, σ n s = b)
    (hfull : ∀ A : ℕ → Set Y, (∀ n, A n ∈ C) → Monotone A →
      (⋃ n, A n) = Set.univ → ∀ b : ENNReal,
      (∀ n, ∀ᶠ m in atTop, σ m (A n) ≤ b) → 1 ≤ b) :
    ∃ ρ : Measure Y, IsProbabilityMeasure ρ ∧
      ∀ s ∈ C, ∀ᶠ n in atTop, σ n s = ρ s := by
  classical
  let w : Set Y → ENNReal := fun s =>
    if h : s ∈ C then Classical.choose (hstable s h) else ⊤
  have hw (s : Set Y) (hs : s ∈ C) : ∀ᶠ n in atTop, σ n s = w s := by
    simp only [w, dif_pos hs]
    exact Classical.choose_spec (hstable s hs)
  have hm (s : Set Y) (hs : s ∈ C) : MeasurableSet s := by
    have hh := MeasurableSpace.measurableSet_generateFrom hs
    rw [← hgen] at hh
    exact hh
  have hempty : ∅ ∈ C := by simpa using hcompl _ huniv
  have h0 : w ∅ = 0 := by
    obtain ⟨n, hn⟩ := (hw _ hempty).exists
    rw [← hn, measure_empty]
  have h1 : w Set.univ = 1 := by
    obtain ⟨n, hn⟩ := (hw _ huniv).exists
    letI := hprob n
    rw [← hn, measure_univ]
  have hu (s : Set Y) (hs : s ∈ C) (t : Set Y) (ht : t ∈ C) :
      s ∪ t ∈ C := by
    simpa only [Set.compl_inter, compl_compl] using
      hcompl _ (hinter _ (hcompl s hs) _ (hcompl t ht))
  have hsplit (s : Set Y) (hs : s ∈ C) (t : Set Y) :
      w (t ∩ s) + w (t \ s) ≤ w t := by
    by_cases ht : t ∈ C
    · have hd : t \ s ∈ C := hinter t ht _ (hcompl s hs)
      obtain ⟨n, hn, hn', hn''⟩ :=
        ((hw t ht).and ((hw _ (hinter t ht s hs)).and (hw _ hd))).exists
      rw [← hn, ← hn', ← hn'', measure_inter_add_diff t (hm s hs)]
    · simp [w, ht]
  have hcover (s : Set Y) (hs : s ∈ C) (f : ℕ → Set Y)
      (hf : s ⊆ ⋃ n, f n) : w s ≤ ∑' n, w (f n) := by
    by_cases hall : ∀ i, f i ∈ C
    · let U : ℕ → Set Y :=
        Nat.rec (motive := fun _ => Set Y) sᶜ (fun n u => u ∪ f n)
      have hstep (n : ℕ) : U (n + 1) = U n ∪ f n := rfl
      have hsc := hcompl s hs
      have hc (n : ℕ) : U n ∈ C := by
        induction n with
        | zero => exact hsc
        | succ n ih => exact hu _ ih _ (hall n)
      have hmono : Monotone U := by
        apply monotone_nat_of_le_succ
        intro n
        rw [hstep]
        exact Set.subset_union_left
      have hU : (⋃ n, U n) = Set.univ := by
        apply Set.eq_univ_of_forall
        intro x
        by_cases hx : x ∈ s
        · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hf hx)
          exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr hn⟩
        · exact Set.mem_iUnion.mpr ⟨0, hx⟩
      have hbound (n : ℕ) :
          ∀ᶠ m in atTop, σ m (U n) ≤
            w sᶜ + ∑ i ∈ Finset.range n, w (f i) := by
        induction n with
        | zero =>
          filter_upwards [hw _ hsc] with m hm'
          change σ m sᶜ ≤ _
          simp [hm']
        | succ n ih =>
          filter_upwards [ih, hw _ (hall n)] with m hm' hf'
          rw [hstep, Finset.sum_range_succ, ← add_assoc]
          exact (measure_union_le _ _).trans (add_le_add hm' hf'.le)
      have htotal : 1 ≤ w sᶜ + ∑' i, w (f i) := by
        apply hfull U hc hmono hU
        intro n
        filter_upwards [hbound n] with m hm'
        exact hm'.trans (add_le_add le_rfl
          (ENNReal.summable.sum_le_tsum (Finset.range n) (fun _ _ => bot_le)))
      have he : w s = 1 - w sᶜ := by
        obtain ⟨n, hn, hn'⟩ := ((hw _ hs).and (hw _ hsc)).exists
        letI := hprob n
        have hh := measure_compl (μ := σ n) (hm _ hsc) (measure_ne_top (σ n) _)
        rw [compl_compl, measure_univ, hn, hn'] at hh
        exact hh
      rw [he]
      apply tsub_le_iff_right.mpr
      rw [add_comm]
      exact htotal
    · push_neg at hall
      obtain ⟨i, hi⟩ := hall
      calc
        w s ≤ w (f i) := by simp [w, hi]
        _ ≤ ∑' n, w (f n) := by
          have hsum : Summable (fun n => w (f n)) := ENNReal.summable
          exact hsum.le_tsum i (fun _ _ => bot_le)
  obtain ⟨ρ, hρ⟩ := extend_cylinder_content C hgen w h0 hsplit hcover
  refine ⟨ρ, ⟨(hρ _ huniv).trans h1⟩, ?_⟩
  intro s hs
  rw [hρ s hs]
  exact hw s hs

private lemma levelCyl_full {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {k : ℕ}
    (σ : ℕ → Measure (X × (Fin k → Odom1)))
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hp : ∀ n, (σ n).map Prod.fst = μ)
    (A : ℕ → Set (X × (Fin k → Odom1)))
    (hc : ∀ n, A n ∈ levelCyl X k) (hmono : Monotone A)
    (hU : (⋃ n, A n) = Set.univ) (b : ENNReal)
    (hb : ∀ n, ∀ᶠ m in atTop, σ m (A n) ≤ b) :
    1 ≤ b := by
  classical
  let F : ℕ → Set X := fun n => {x | ∀ z : Fin k → Odom1, (x, z) ∈ A n}
  have hm (n : ℕ) : MeasurableSet (F n) := by
    obtain ⟨N, B, hB, he⟩ := hc n
    have heq : F n = ⋂ d : OdomLevel k N, (fun x : X => (x, d)) ⁻¹' B := by
      ext x
      change (∀ z : Fin k → Odom1, (x, z) ∈ A n) ↔ _
      rw [← he, Set.mem_iInter]
      constructor
      · intro h d
        have hh := h (odomLevelPad k N d)
        change (x, odomLevelProj k N (odomLevelPad k N d)) ∈ B at hh
        rw [odomLevelProj_pad] at hh
        exact hh
      · intro h z
        exact h (odomLevelProj k N z)
    rw [heq]
    exact MeasurableSet.iInter fun d =>
      (measurable_id.prodMk measurable_const) hB
  have hmonoF : Monotone F := by
    intro n m hnm x hx z
    exact hmono hnm (hx z)
  have hfull : (⋃ n, F n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    let V : ℕ → Set (Fin k → Odom1) := fun n => {z | (x, z) ∈ A n}
    have hopen (n : ℕ) : IsOpen (V n) := by
      obtain ⟨N, B, _, he⟩ := hc n
      change IsOpen {z : Fin k → Odom1 | (x, z) ∈ A n}
      rw [← he]
      exact (isOpen_discrete {d : OdomLevel k N | (x, d) ∈ B}).preimage
        (odomLevelProj_continuous k N)
    have hcov : Set.univ ⊆ ⋃ n, V n := by
      intro z _
      have hz : (x, z) ∈ ⋃ n, A n := by rw [hU]; trivial
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hopen hcov
    refine Set.mem_iUnion.mpr ⟨s.sup id, ?_⟩
    intro z
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ z))
    obtain ⟨his, hz⟩ := Set.mem_iUnion.mp hi
    have hle : i ≤ s.sup id := Finset.le_sup (f := id) his
    exact hmono hle (show (x, z) ∈ A i from hz)
  calc
    1 = μ (⋃ n, F n) := by rw [hfull, measure_univ]
    _ = ⨆ n, μ (F n) := hmonoF.measure_iUnion
    _ ≤ b := by
      apply iSup_le
      intro n
      obtain ⟨m, hm'⟩ := (hb n).exists
      rw [← hp m, Measure.map_apply measurable_fst (hm n)]
      apply le_trans _ hm'
      apply measure_mono
      intro y hy
      exact (show y.1 ∈ F n from hy) y.2

private lemma levels_limit {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [TotallyDisconnectedSpace X]
    [MeasurableSpace X] [BorelSpace X] {k : ℕ}
    (ν : (N : ℕ) → Measure (X × OdomLevel k N))
    (hprob : ∀ N, IsProbabilityMeasure (ν N))
    (hcompat : ∀ N, (ν (N + 1)).map (levelTransition k N) = ν N) :
    ∃ ρ : Measure (X × (Fin k → Odom1)), IsProbabilityMeasure ρ ∧
      ∀ N, ρ.map (levelProjection k N) = ν N := by
  classical
  let pad (N : ℕ) : X × OdomLevel k N → X × (Fin k → Odom1) :=
    fun x => (x.1, odomLevelPad k N x.2)
  have hpad (N : ℕ) : Measurable (pad N) :=
    measurable_fst.prodMk ((odomLevelPad_continuous k N).measurable.comp measurable_snd)
  let σ : ℕ → Measure (X × (Fin k → Odom1)) :=
    fun N => (ν N).map (pad N)
  have hσ (N : ℕ) : IsProbabilityMeasure (σ N) := by
    letI := hprob N
    constructor
    change (ν N).map (pad N) Set.univ = 1
    rw [Measure.map_apply (hpad N) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hp (N : ℕ) : Measurable (levelProjection (X := X) k N) :=
    (levelProjection_continuous k N).measurable
  have hproj (n N : ℕ) :
      (σ (N + n)).map (levelProjection k N) = ν N := by
    induction n generalizing N with
    | zero =>
      change ((ν N).map (pad N)).map (levelProjection k N) = ν N
      have he : levelProjection k N ∘ pad N = id := by
        funext x
        simp [levelProjection, pad, odomLevelProj_pad]
      rw [Measure.map_map (hp N) (hpad N), he, Measure.map_id]
    | succ n ih =>
      rw [show N + n.succ = N + 1 + n by omega]
      calc
        _ = ((σ (N + 1 + n)).map (levelProjection k (N + 1))).map
            (levelTransition k N) := by
              rw [Measure.map_map (levelTransition_measurable k N) (hp (N + 1))]
              rfl
        _ = ν N := by rw [ih (N + 1), hcompat N]
  have hevent (N : ℕ) :
      ∀ᶠ m in atTop, (σ m).map (levelProjection k N) = ν N := by
    filter_upwards [eventually_ge_atTop N] with m hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact hproj n N
  have hstable (s : Set (X × (Fin k → Odom1))) (hs : s ∈ levelCyl X k) :
      ∃ b : ENNReal, ∀ᶠ n in atTop, σ n s = b := by
    obtain ⟨N, B, hb, rfl⟩ := hs
    refine ⟨ν N B, ?_⟩
    filter_upwards [hevent N] with n hn
    rw [← Measure.map_apply (hp N) hb, hn]
  let μ := (ν 0).map Prod.fst
  letI : IsProbabilityMeasure μ := by
    letI := hprob 0
    constructor
    change (ν 0).map Prod.fst Set.univ = 1
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  have hbase (n : ℕ) : (σ n).map Prod.fst = μ := by
    have he : (σ n).map (levelProjection k 0) = ν 0 := by
      simpa using hproj n 0
    calc
      _ = ((σ n).map (levelProjection k 0)).map Prod.fst := by
        rw [Measure.map_map measurable_fst (hp 0)]
        rfl
      _ = μ := by rw [he]
  have huniv : Set.univ ∈ levelCyl X k :=
    ⟨0, Set.univ, MeasurableSet.univ, Set.preimage_univ⟩
  have hcompl (s : Set (X × (Fin k → Odom1))) (hs : s ∈ levelCyl X k) :
      sᶜ ∈ levelCyl X k := by
    obtain ⟨N, B, hb, rfl⟩ := hs
    exact ⟨N, Bᶜ, hb.compl, rfl⟩
  obtain ⟨ρ, hρ, hlim⟩ := stable_cylinder_limit (levelCyl X k)
    (levelCyl_generate k) huniv hcompl (fun _ ha _ hd => levelCyl_inter ha hd)
    σ hσ hstable (levelCyl_full σ μ hbase)
  refine ⟨ρ, hρ, ?_⟩
  intro N
  apply Measure.ext
  intro B hb
  have hc : levelProjection k N ⁻¹' B ∈ levelCyl X k := ⟨N, B, hb, rfl⟩
  obtain ⟨m, hm, hm'⟩ := ((hlim _ hc).and (hevent N)).exists
  rw [Measure.map_apply (hp N) hb, ← hm, ← Measure.map_apply (hp N) hb, hm']

private lemma levels_ext {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [TotallyDisconnectedSpace X]
    [MeasurableSpace X] [BorelSpace X] {k : ℕ}
    (μ ν : Measure (X × (Fin k → Odom1)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ N, μ.map (levelProjection k N) = ν.map (levelProjection k N)) :
    μ = ν := by
  have hpi : IsPiSystem (levelCyl X k) := by
    intro s hs t ht _
    exact levelCyl_inter hs ht
  have he (s : Set (X × (Fin k → Odom1))) (hs : s ∈ levelCyl X k) :
      μ s = ν s := by
    obtain ⟨N, B, hb, rfl⟩ := hs
    have hp : Measurable (levelProjection (X := X) k N) :=
      (levelProjection_continuous k N).measurable
    rw [← Measure.map_apply hp hb, h N, Measure.map_apply hp hb]
  apply ext_of_generate_finite (levelCyl X k) (levelCyl_generate k) hpi
  all_goals first | exact he | simp

private def levelEquiv {X : Type} [MeasurableSpace X] {k : ℕ}
    (T : Fin k → X ≃ᵐ X) (N : ℕ) (j : Fin k) :
    (X × OdomLevel k N) ≃ᵐ (X × OdomLevel k N) :=
  (T j).prodCongr
    { toEquiv := Equiv.ofBijective (odomLevelShift k N j)
        (odomLevelShift_bijective k N j)
      measurable_toFun := measurable_of_countable _
      measurable_invFun := measurable_of_countable _ }

private lemma levels_limit_mp {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [TotallyDisconnectedSpace X]
    [MeasurableSpace X] [BorelSpace X] {k : ℕ}
    (T : Fin k → X ≃ₜ X)
    (ν : (N : ℕ) → Measure (X × OdomLevel k N))
    (hν : ∀ N, levelErgodic (fun j => T j) N (ν N))
    (ρ : Measure (X × (Fin k → Odom1))) [IsProbabilityMeasure ρ]
    (hproj : ∀ N, ρ.map (levelProjection k N) = ν N)
    (j : Fin k) :
    MeasurePreserving ((T j).prodCongr (odomShift k j)) ρ ρ := by
  let S := (T j).prodCongr (odomShift k j)
  have hs : Measurable S := S.continuous.measurable
  refine ⟨hs, ?_⟩
  letI : IsProbabilityMeasure (ρ.map S) := by
    constructor
    rw [Measure.map_apply hs MeasurableSet.univ, Set.preimage_univ, measure_univ]
  apply levels_ext (ρ.map S) ρ
  intro N
  have hp : Measurable (levelProjection (X := X) k N) :=
    (levelProjection_continuous k N).measurable
  have heq : levelProjection k N ∘ S =
      levelAction (fun r => T r) N j ∘ levelProjection k N :=
    funext (levelProjection_equivariant (fun r => T r) N j)
  have hm := (hν N).2.1 j
  rw [Measure.map_map hp hs, heq, ← Measure.map_map hm.measurable hp,
    hproj, hm.map_eq]

private lemma levels_limit_ergodic {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [TotallyDisconnectedSpace X]
    [MeasurableSpace X] [BorelSpace X] {k : ℕ}
    (T : Fin k → X ≃ₜ X)
    (ν : (N : ℕ) → Measure (X × OdomLevel k N))
    (hν : ∀ N, levelErgodic (fun j => T j) N (ν N))
    (ρ : Measure (X × (Fin k → Odom1))) [IsProbabilityMeasure ρ]
    (hproj : ∀ N, ρ.map (levelProjection k N) = ν N)
    (E : Set (X × (Fin k → Odom1))) (he : MeasurableSet E)
    (hi : ∀ j, ((T j).prodCongr (odomShift k j)) ⁻¹' E = E) :
    ρ E = 0 ∨ ρ E = 1 := by
  by_cases hz : ρ E = 0
  · exact Or.inl hz
  right
  let S : Fin k → (X × (Fin k → Odom1)) ≃ᵐ (X × (Fin k → Odom1)) :=
    fun j => ((T j).prodCongr (odomShift k j)).toMeasurableEquiv
  let R : Fin k → X ≃ᵐ X := fun j => (T j).toMeasurableEquiv
  letI : IsProbabilityMeasure (normalizedPart ρ E) := normalizedPart_prob ρ E hz
  have hmp : ∀ j, MeasurePreserving (S j) ρ ρ :=
    levels_limit_mp T ν hν ρ hproj
  have heq : normalizedPart ρ E = ρ := by
    apply levels_ext
    intro N
    letI : IsProbabilityMeasure (ν N) := (hν N).1
    have hp : Measurable (levelProjection (X := X) k N) :=
      (levelProjection_continuous k N).measurable
    rw [hproj N]
    exact normalizedPart_projection (ν N) ρ (levelEquiv R N) S
      (levelProjection k N) hp
      (fun j x => levelProjection_equivariant (fun r => T r) N j x)
      (hν N).2.1 hmp (hν N).2.2 (hproj N) E he hz hi
  calc
    ρ E = normalizedPart ρ E E := congrArg (fun μ : Measure _ => μ E) heq.symm
    _ = 1 := by
      rw [normalizedPart_apply ρ E E he, Set.inter_self]
      exact ENNReal.inv_mul_cancel hz (measure_ne_top ρ E)

/-- Existence of an ergodic joining of any compact metrizable zero-dimensional ergodic
`ℤ^k`-system `(Ω₀, S₀, μ₀)` with the free dyadic odometer `(Fin k → Odom1, odomShift k)`,
projecting onto `μ₀` (Section 5, Theorem 5.1). -/
theorem exists_ergodic_odom_joining {k : ℕ}
    {Ω₀ : Type} [TopologicalSpace Ω₀] [CompactSpace Ω₀] [T2Space Ω₀]
    [SecondCountableTopology Ω₀] [TotallyDisconnectedSpace Ω₀]
    [MeasurableSpace Ω₀] [BorelSpace Ω₀]
    (S₀ : Fin k → Ω₀ ≃ₜ Ω₀)
    (hS₀comm : ∀ i j ω, S₀ i (S₀ j ω) = S₀ j (S₀ i ω))
    (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (hμ₀mp : ∀ j, MeasurePreserving (S₀ j) μ₀ μ₀)
    (hμ₀erg : ∀ E : Set Ω₀, MeasurableSet E →
      (∀ g : Lat k, actZ (fun j => (S₀ j).toMeasurableEquiv) g ⁻¹' E = E) →
      μ₀ E = 0 ∨ μ₀ E = 1) :
    let S_Y : Fin k → (Ω₀ × (Fin k → Odom1)) ≃ₜ (Ω₀ × (Fin k → Odom1)) :=
      fun j => (S₀ j).prodCongr (odomShift k j)
    ∃ (μ_Y : Measure (Ω₀ × (Fin k → Odom1))) (_ : IsProbabilityMeasure μ_Y),
      (∀ j, MeasurePreserving (S_Y j) μ_Y μ_Y) ∧
      (∀ E : Set (Ω₀ × (Fin k → Odom1)), MeasurableSet E →
        (∀ g : Lat k, actZ (fun j => (S_Y j).toMeasurableEquiv) g ⁻¹' E = E) →
        μ_Y E = 0 ∨ μ_Y E = 1) ∧
      μ_Y.map Prod.fst = μ₀ := by
  let T : Fin k → Ω₀ → Ω₀ := fun j => S₀ j
  have herg : ∀ E : Set Ω₀, MeasurableSet E →
      (∀ j, T j ⁻¹' E = E) → μ₀ E = 0 ∨ μ₀ E = 1 := by
    intro E he hi
    exact hμ₀erg E he
      (actZ_preimage_of_generators (fun j => (S₀ j).toMeasurableEquiv) E hi)
  obtain ⟨ν, hν, hcompat, hzero⟩ := compatible_levels T μ₀ hμ₀mp herg
  obtain ⟨ρ, hρ, hproj⟩ := levels_limit ν (fun N => (hν N).1) hcompat
  letI : IsProbabilityMeasure ρ := hρ
  refine ⟨ρ, hρ, levels_limit_mp S₀ ν hν ρ hproj, ?_, ?_⟩
  · intro E he hi
    exact levels_limit_ergodic S₀ ν hν ρ hproj E he
      (generators_preimage_of_actZ
        (fun j => ((S₀ j).prodCongr (odomShift k j)).toMeasurableEquiv) E hi)
  · have hp : Measurable (levelProjection (X := Ω₀) k 0) :=
      (levelProjection_continuous k 0).measurable
    calc
      ρ.map Prod.fst = (ρ.map (levelProjection k 0)).map Prod.fst := by
        rw [Measure.map_map measurable_fst hp]
        rfl
      _ = μ₀ := by rw [hproj 0, hzero]

end SimplexParity
end
