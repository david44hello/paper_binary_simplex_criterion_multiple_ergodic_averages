-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.Vandermonde
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory Finset BigOperators
namespace SimplexParity

/-- Shift operator `w ↦ shift (vertexVec r) w - shift (vertexVec s) w` on `BinField k`. -/
def shiftDiff {k : ℕ} (r s : Fin (k + 1)) : BinField k →+ BinField k where
  toFun w := shift (vertexVec r) w - shift (vertexVec s) w
  map_zero' := by ext i; simp [shift]
  map_add' w₁ w₂ := by ext i; simp [shift, add_sub_add_comm]

/-- Vandermonde difference operator `D(U) = ∏_{0 ≤ r < s ≤ k} (U_r - U_s)` on `BinField k`. -/
def vandShiftOp (k : ℕ) : BinField k →+ BinField k :=
  (orderedPairs k).foldl
    (fun op p => (shiftDiff p.1 p.2).comp op)
    (AddMonoidHom.id (BinField k))

private lemma shift_zero_field {k : ℕ} (w : BinField k) :
    shift 0 w = w := by
  funext i
  simp [shift]

private lemma shift_shift_field {k : ℕ} (g h : Lat k) (w : BinField k) :
    shift g (shift h w) = shift (g + h) w := by
  funext i
  simp [shift, add_assoc]

private lemma shift_add_field {k : ℕ} (g : Lat k) (w z : BinField k) :
    shift g (w + z) = shift g w + shift g z := by
  rfl

private lemma shift_sub_field {k : ℕ} (g : Lat k) (w z : BinField k) :
    shift g (w - z) = shift g w - shift g z := by
  rfl

private lemma shift_continuous {k : ℕ} (g : Lat k) :
    Continuous (shift g) := by
  exact continuous_pi fun i => continuous_apply (i + g)

private lemma shift_measurable {k : ℕ} (g : Lat k) :
    Measurable (shift g) := by
  apply measurable_pi_lambda
  intro i
  exact measurable_pi_apply (i + g)

private lemma bit_sum_measurable {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (f : ι → X → Bit) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact measurable_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

private def intPrefix (f : ℤ → Bit) (n : ℤ) : Bit :=
  (∑ i ∈ Finset.range n.toNat, f (i : ℤ)) -
    ∑ i ∈ Finset.range (-n).toNat, f (-((i : ℤ) + 1))

private lemma intPrefix_step (f : ℤ → Bit) (n : ℤ) :
    intPrefix f (n + 1) - intPrefix f n = f n := by
  unfold intPrefix
  by_cases hn : 0 ≤ n
  · rw [show (n + 1).toNat = n.toNat + 1 by omega,
        Finset.sum_range_succ,
        show (-(n + 1)).toNat = 0 by omega,
        show (-n).toNat = 0 by omega,
        show (n.toNat : ℤ) = n by omega]
    simp
  · rw [show (n + 1).toNat = 0 by omega,
        show n.toNat = 0 by omega,
        show (-n).toNat = (-(n + 1)).toNat + 1 by omega,
        Finset.sum_range_succ,
        show -((((-(n + 1)).toNat : ℤ)) + 1) = n by omega]
    simp only [Finset.sum_range_zero, zero_sub, sub_neg_eq_add,
      neg_add_cancel_left]

private lemma intPrefix_measurable {X : Type*} [MeasurableSpace X]
    (f : X → ℤ → Bit) (hf : ∀ i, Measurable (fun x => f x i)) (n : ℤ) :
    Measurable (fun x => intPrefix (f x) n) := by
  unfold intPrefix
  exact (bit_sum_measurable (Finset.range n.toNat)
    (fun i x => f x (i : ℤ)) (fun i => hf _)).sub
      (bit_sum_measurable (Finset.range (-n).toNat)
        (fun i x => f x (-((i : ℤ) + 1))) (fun i => hf _))

/-- Explicit measurable right inverse of a single nonzero lattice difference `U_v - id`
on `BinField k` (Section 3, forward direction). -/
theorem exists_measurable_rightInverse_shiftDiff {k : ℕ} (v : Lat k) (hv : v ≠ 0) :
    ∃ R : BinField k → BinField k, Measurable R ∧
      ∀ w : BinField k, shift v (R w) - R w = w := by
  classical
  have hex : ∃ i : Fin k, v i ≠ 0 := by
    by_contra h
    apply hv
    funext i
    exact Classical.byContradiction fun hi => h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  let t : Lat k → ℤ := fun g => g i / v i
  let base : Lat k → Lat k := fun g => g - t g • v
  have ht (g : Lat k) : t (g + v) = t g + 1 := by
    change (g i + v i) / v i = g i / v i + 1
    simpa using Int.add_mul_ediv_right (g i) 1 hi
  have hb (g : Lat k) : base (g + v) = base g := by
    unfold base
    rw [ht, add_smul, one_smul, add_sub_add_right_eq_sub]
  let R : BinField k → BinField k :=
    fun w g => intPrefix (fun n => w (base g + n • v)) (t g)
  refine ⟨R, ?_, ?_⟩
  · apply measurable_pi_lambda
    intro g
    exact intPrefix_measurable (fun (w : BinField k) n => w (base g + n • v))
      (fun n => measurable_pi_apply _) (t g)
  · intro w
    funext g
    change intPrefix (fun n => w (base (g + v) + n • v)) (t (g + v)) -
      intPrefix (fun n => w (base g + n • v)) (t g) = w g
    rw [ht, hb, intPrefix_step]
    simp [base]

private lemma vertexVec_ne {k : ℕ} (r s : Fin (k + 1)) (hrs : r < s) :
    vertexVec r ≠ vertexVec s := by
  induction s using Fin.cases with
  | zero =>
    exact (Fin.not_lt_zero r hrs).elim
  | succ j =>
    induction r using Fin.cases with
    | zero =>
      intro h
      have he := congrFun h j
      simp [vertexVec, basisVec] at he
    | succ i =>
      have hji : j ≠ i := (ne_of_lt (Fin.succ_lt_succ_iff.mp hrs)).symm
      intro h
      have he := congrFun h j
      simp [vertexVec, basisVec, hji] at he

private lemma orderedPairs_lt {k : ℕ} {p : Fin (k + 1) × Fin (k + 1)}
    (hp : p ∈ orderedPairs k) : p.1 < p.2 := by
  unfold orderedPairs at hp
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  simpa using (List.mem_filter.mp hj).2

private lemma shiftDiff_rightInverse {k : ℕ} (r s : Fin (k + 1)) (hrs : r < s) :
    ∃ R : BinField k → BinField k, Measurable R ∧
      ∀ w, shiftDiff r s (R w) = w := by
  obtain ⟨R, hR, hright⟩ := exists_measurable_rightInverse_shiftDiff
    (vertexVec r - vertexVec s) (sub_ne_zero.mpr (vertexVec_ne r s hrs))
  refine ⟨fun w => shift (-vertexVec s) (R w),
    (shift_measurable _).comp hR, ?_⟩
  intro w
  change shift (vertexVec r) (shift (-vertexVec s) (R w)) -
    shift (vertexVec s) (shift (-vertexVec s) (R w)) = w
  rw [shift_shift_field, shift_shift_field, add_neg_cancel, shift_zero_field,
    ← sub_eq_add_neg]
  exact hright w

private lemma fold_shiftDiff_rightInverse {k : ℕ}
    (l : List (Fin (k + 1) × Fin (k + 1)))
    (hl : ∀ p ∈ l, p.1 < p.2)
    (B : BinField k →+ BinField k)
    (hB : ∃ R : BinField k → BinField k, Measurable R ∧ ∀ w, B (R w) = w) :
    ∃ R : BinField k → BinField k, Measurable R ∧
      ∀ w, (l.foldl (fun op p => (shiftDiff p.1 p.2).comp op) B) (R w) = w := by
  induction l generalizing B with
  | nil => exact hB
  | cons p l ih =>
    rw [List.foldl_cons]
    apply ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    obtain ⟨R, hR, hBR⟩ := hB
    obtain ⟨T, hT, hST⟩ :=
      shiftDiff_rightInverse p.1 p.2 (hl p (List.mem_cons_self ..))
    refine ⟨fun w => R (T w), hR.comp hT, ?_⟩
    intro w
    change shiftDiff p.1 p.2 (B (R (T w))) = w
    rw [hBR, hST]

/-- Explicit measurable right inverse of `vandShiftOp k` on `BinField k`. -/
theorem exists_measurable_rightInverse_vandShiftOp (k : ℕ) :
    ∃ R : BinField k → BinField k, Measurable R ∧
      ∀ w : BinField k, vandShiftOp k (R w) = w := by
  exact fold_shiftDiff_rightInverse (orderedPairs k)
    (fun _ hp => orderedPairs_lt hp) (AddMonoidHom.id (BinField k))
    ⟨id, measurable_id, fun _ => rfl⟩

private lemma shiftDiff_commutes {k : ℕ} (r s : Fin (k + 1))
    (g : Lat k) (w : BinField k) :
    shiftDiff r s (shift g w) = shift g (shiftDiff r s w) := by
  change shift (vertexVec r) (shift g w) - shift (vertexVec s) (shift g w) =
    shift g (shift (vertexVec r) w - shift (vertexVec s) w)
  rw [shift_sub_field, shift_shift_field, shift_shift_field,
    shift_shift_field, shift_shift_field,
    add_comm (vertexVec r) g, add_comm (vertexVec s) g]

private lemma fold_shiftDiff_properties {k : ℕ}
    (l : List (Fin (k + 1) × Fin (k + 1)))
    (B : BinField k →+ BinField k)
    (hc : Continuous B)
    (he : ∀ g w, B (shift g w) = shift g (B w)) :
    Continuous (fun w : BinField k =>
      (l.foldl (fun (op : BinField k →+ BinField k) p =>
        (shiftDiff p.1 p.2).comp op) B) w) ∧
    ∀ g w, (l.foldl (fun op p => (shiftDiff p.1 p.2).comp op) B) (shift g w) =
      shift g ((l.foldl (fun op p => (shiftDiff p.1 p.2).comp op) B) w) := by
  induction l generalizing B with
  | nil => exact ⟨hc, he⟩
  | cons p l ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact ((shift_continuous (vertexVec p.1)).sub
        (shift_continuous (vertexVec p.2))).comp hc
    · intro g w
      change shiftDiff p.1 p.2 (B (shift g w)) =
        shift g (shiftDiff p.1 p.2 (B w))
      rw [he, shiftDiff_commutes]

private lemma vandShiftOp_properties (k : ℕ) :
    Continuous (vandShiftOp k) ∧
    ∀ g w, vandShiftOp k (shift g w) = shift g (vandShiftOp k w) := by
  exact fold_shiftDiff_properties (orderedPairs k) (AddMonoidHom.id (BinField k))
    continuous_id (fun _ _ => rfl)

private def latticeWalk {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (l : List (Fin k)) (g : Lat k) (x : X) : X :=
  l.foldl (fun y j => (S j : Equiv.Perm X) ^ (g j) <| y) x

private lemma latticeWalk_cons {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (j : Fin k) (l : List (Fin k))
    (g : Lat k) (x : X) :
    latticeWalk S (j :: l) g x =
      latticeWalk S l g (((S j : Equiv.Perm X) ^ (g j)) x) := by
  rfl

private lemma measurable_perm_zpow {X : Type*} [MeasurableSpace X]
    (e : X ≃ᵐ X) (n : ℤ) :
    Measurable (fun x => ((e : Equiv.Perm X) ^ n) x) := by
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    exact measurable_id
  | succ n ih =>
    rw [zpow_add, zpow_one]
    exact ih.comp e.measurable
  | pred n ih =>
    rw [zpow_sub, zpow_one]
    exact ih.comp e.symm.measurable

private lemma latticeWalk_measurable {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (l : List (Fin k)) (g : Lat k) :
    Measurable (latticeWalk S l g) := by
  induction l with
  | nil => exact measurable_id
  | cons j l ih =>
    exact ih.comp (measurable_perm_zpow (S j) (g j))

private lemma orbitArray_measurable {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (c : X → Bit) (hc : Measurable c) :
    Measurable (orbitArray S c) := by
  apply measurable_pi_lambda
  intro g
  exact hc.comp (latticeWalk_measurable S (List.finRange k) g)

private lemma latticeWalk_zero {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (l : List (Fin k)) (x : X) :
    latticeWalk S l 0 x = x := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [latticeWalk_cons, Pi.zero_apply, zpow_zero]
    exact ih

private lemma orbitArray_zero {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (c : X → Bit) (x : X) :
    orbitArray S c x 0 = c x := by
  exact congrArg c (latticeWalk_zero S (List.finRange k) x)

private lemma latticeWalk_congr {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (l : List (Fin k)) (g h : Lat k)
    (he : ∀ j ∈ l, g j = h j) (x : X) :
    latticeWalk S l g x = latticeWalk S l h x := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    rw [latticeWalk_cons, latticeWalk_cons,
      he j (List.mem_cons_self ..)]
    exact ih (fun i hi => he i (List.mem_cons_of_mem _ hi)) _

private lemma perm_zpow_commutes {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X)
    (hcomm : ∀ i j x, S i (S j x) = S j (S i x))
    (i j : Fin k) (n : ℤ) (x : X) :
    S j (((S i : Equiv.Perm X) ^ n) x) =
      ((S i : Equiv.Perm X) ^ n) (S j x) := by
  have h : Commute (S j : Equiv.Perm X) (S i : Equiv.Perm X) := by
    apply Equiv.ext
    exact hcomm j i
  exact congrArg (fun e : Equiv.Perm X => e x) (h.zpow_right n).eq

private lemma latticeWalk_step {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X)
    (hcomm : ∀ i j x, S i (S j x) = S j (S i x))
    (l : List (Fin k)) (hl : l.Nodup) (j : Fin k) (hj : j ∈ l)
    (g : Lat k) (x : X) :
    latticeWalk S l (g + basisVec j) x = latticeWalk S l g (S j x) := by
  induction l generalizing x with
  | nil => simp at hj
  | cons i l ih =>
    obtain ⟨hi, hl'⟩ := List.nodup_cons.mp hl
    rw [latticeWalk_cons, latticeWalk_cons]
    by_cases hij : i = j
    · subst i
      rw [Pi.add_apply, show basisVec j j = 1 by simp [basisVec],
        zpow_add, zpow_one]
      apply latticeWalk_congr
      intro a ha
      have haj : a ≠ j := by
        intro h
        subst a
        exact hi ha
      simp [basisVec, haj]
    · have hj' : j ∈ l := (List.mem_cons.mp hj).resolve_left (Ne.symm hij)
      rw [Pi.add_apply, show basisVec j i = 0 by simp [basisVec, hij],
        add_zero, ih hl' hj', perm_zpow_commutes S hcomm]

private lemma orbitArray_step {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X)
    (hcomm : ∀ i j x, S i (S j x) = S j (S i x))
    (c : X → Bit) (j : Fin k) (x : X) :
    orbitArray S c (S j x) = shift (basisVec j) (orbitArray S c x) := by
  funext g
  apply congrArg c
  exact (latticeWalk_step S hcomm (List.finRange k) (List.nodup_finRange k)
    j (by simp) g x).symm

private lemma lattice_induction {k : ℕ} (P : Lat k → Prop)
    (hzero : P 0)
    (hstep : ∀ g j, P (g + basisVec j) ↔ P g) (g : Lat k) :
    P g := by
  have hz (a : Lat k) (j : Fin k) (n : ℤ) :
      P (a + n • basisVec j) ↔ P a := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [add_smul, one_smul, ← add_assoc, hstep, ih]
    | pred n ih =>
      rw [← hstep (a + (-↑n - 1 : ℤ) • basisVec j) j,
        add_assoc, sub_smul, one_smul, sub_add_cancel, ih]
  have hsum (s : Finset (Fin k)) :
      P (∑ j ∈ s, g j • basisVec j) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa using hzero
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, add_comm, hz]
      exact ih
  have he : (∑ j : Fin k, g j • basisVec j) = g := by
    funext i
    simp [Finset.sum_apply, basisVec, Pi.smul_apply, smul_ite]
  rw [← he]
  exact hsum Finset.univ

private lemma orbitArray_of_factor {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X)
    (hcomm : ∀ i j x, S i (S j x) = S j (S i x))
    (A : X → BinField k)
    (hA : ∀ j x, A (S j x) = shift (basisVec j) (A x))
    (x : X) :
    orbitArray S (fun y => A y 0) x = A x := by
  let c : X → Bit := fun y => A y 0
  let P : Lat k → Prop := fun g => ∀ y, orbitArray S c y g = A y g
  have hzero : P 0 := fun y => orbitArray_zero S c y
  have hstep (g : Lat k) (j : Fin k) :
      P (g + basisVec j) ↔ P g := by
    constructor
    · intro h y
      obtain ⟨z, rfl⟩ := (S j).surjective y
      rw [orbitArray_step S hcomm, hA]
      exact h z
    · intro h y
      have he := h (S j y)
      rw [orbitArray_step S hcomm, hA] at he
      exact he
  funext g
  exact lattice_induction P hzero hstep g x

private lemma vertexOp_measurable {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (r : Fin (k + 1)) (f : X → Bit)
    (hf : Measurable f) :
    Measurable (vertexOp S r f) := by
  induction r using Fin.cases with
  | zero =>
    simpa [vertexOp] using hf
  | succ i =>
    simpa [vertexOp, Function.comp_def] using hf.comp (S i).measurable

private lemma fold_vertex_measurable {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (l : List (Fin (k + 1) × Fin (k + 1)))
    (B : (X → Bit) →+ (X → Bit)) (f : X → Bit) (hB : Measurable (B f)) :
    Measurable ((l.foldl
      (fun op p => (vertexOp S p.1 - vertexOp S p.2).comp op) B) f) := by
  induction l generalizing B with
  | nil => exact hB
  | cons p l ih =>
    rw [List.foldl_cons]
    apply ih
    exact (vertexOp_measurable S p.1 (B f) hB).sub
      (vertexOp_measurable S p.2 (B f) hB)

private lemma diffOpOmit_measurable {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (m : Fin (k + 1)) (u : X → Bit)
    (hu : Measurable u) :
    Measurable (diffOpOmit S m u) := by
  exact fold_vertex_measurable S
    ((orderedPairs k).filter fun p => p.1 ≠ m ∧ p.2 ≠ m)
    (AddMonoidHom.id (X → Bit)) u hu

private lemma fold_diff_eval {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (A : X → BinField k)
    (hA : ∀ j x, A (S j x) = shift (basisVec j) (A x))
    (l : List (Fin (k + 1) × Fin (k + 1)))
    (P : (X → Bit) →+ (X → Bit)) (B : BinField k →+ BinField k)
    (f : X → Bit)
    (he : ∀ x, P f x = B (A x) 0)
    (hb : ∀ g w, B (shift g w) = shift g (B w)) :
    ∀ x, (l.foldl
      (fun op p => (vertexOp S p.1 - vertexOp S p.2).comp op) P) f x =
      (l.foldl (fun op p => (shiftDiff p.1 p.2).comp op) B) (A x) 0 := by
  induction l generalizing P B with
  | nil => exact he
  | cons p l ih =>
    simp only [List.foldl_cons]
    apply ih
    · have hv (r : Fin (k + 1)) (x : X) :
          vertexOp S r (P f) x = B (A x) (vertexVec r) := by
        induction r using Fin.cases with
        | zero =>
          simpa [vertexOp, vertexVec] using he x
        | succ j =>
          simp only [vertexOp, vertexVec, Fin.cases_succ]
          change P f (S j x) = B (A x) (basisVec j)
          rw [he, hA, hb]
          simp [shift]
      intro x
      change vertexOp S p.1 (P f) x - vertexOp S p.2 (P f) x =
        shift (vertexVec p.1) (B (A x)) 0 -
          shift (vertexVec p.2) (B (A x)) 0
      rw [hv, hv]
      simp [shift]
    · intro g w
      change shiftDiff p.1 p.2 (B (shift g w)) =
        shift g (shiftDiff p.1 p.2 (B w))
      rw [hb, shiftDiff_commutes]

private lemma diff_eval {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (A : X → BinField k)
    (hA : ∀ j x, A (S j x) = shift (basisVec j) (A x)) (x : X) :
    diffOp S (fun y => A y 0) x = vandShiftOp k (A x) 0 := by
  exact fold_diff_eval S A hA (orderedPairs k)
    (AddMonoidHom.id (X → Bit)) (AddMonoidHom.id (BinField k))
    (fun y => A y 0) (fun _ => rfl) (fun _ _ => rfl) x

private lemma compact_add_probability (G : Type)
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] :
    ∃ ρ : Measure G, IsProbabilityMeasure ρ ∧
      ∀ a : G, MeasurePreserving (fun x => a + x) ρ ρ := by
  let μ : Measure G := Measure.addHaar
  let ρ : Measure G := (μ Set.univ)⁻¹ • μ
  have hn : μ Set.univ ≠ 0 :=
    ne_of_gt (isOpen_univ.measure_pos μ Set.univ_nonempty)
  have ht : μ Set.univ ≠ ⊤ := measure_ne_top μ _
  have hprob : IsProbabilityMeasure ρ := by
    constructor
    change ((μ Set.univ)⁻¹ • μ) Set.univ = 1
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hn ht]
  refine ⟨ρ, hprob, ?_⟩
  intro a
  have h : MeasurePreserving (fun x => a + x) μ μ :=
    measurePreserving_add_left μ a
  refine ⟨h.measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply h.measurable hs]
  change ((μ Set.univ)⁻¹ • μ) ((fun x => a + x) ⁻¹' s) =
    ((μ Set.univ)⁻¹ • μ) s
  rw [Measure.smul_apply, Measure.smul_apply,
    ← Measure.map_apply h.measurable hs, h.map_eq]

private lemma mp_preimage {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (hf : MeasurePreserving f μ ν) {s : Set Y} (hs : MeasurableSet s) :
    μ (f ⁻¹' s) = ν s := by
  rw [← Measure.map_apply hf.measurable hs, hf.map_eq]

private lemma affine_probability_preserving {G : Type}
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (ρ : Measure G) [IsProbabilityMeasure ρ]
    (hρ : ∀ a : G, MeasurePreserving (fun x => a + x) ρ ρ)
    (f : G → G) (hf : Measurable f)
    (ha : ∀ a : G, ∃ b : G, ∀ z, a + f z = f (b + z)) :
    MeasurePreserving f ρ ρ := by
  refine ⟨hf, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hf hs]
  let E : Set (G × G) := (fun p => p.1 + f p.2) ⁻¹' s
  have hE : MeasurableSet E :=
    (measurable_fst.add (hf.comp measurable_snd)) hs
  have hleft (a : G) : ρ (Prod.mk a ⁻¹' E) = ρ (f ⁻¹' s) := by
    obtain ⟨b, hb⟩ := ha a
    have he : Prod.mk a ⁻¹' E = (fun z => b + z) ⁻¹' (f ⁻¹' s) := by
      ext z
      change a + f z ∈ s ↔ f (b + z) ∈ s
      rw [hb]
    rw [he]
    exact mp_preimage (hρ b) (hf hs)
  have hright (z : G) : ρ ((fun a => (a, z)) ⁻¹' E) = ρ s := by
    have he : (fun a => (a, z)) ⁻¹' E = (fun a => f z + a) ⁻¹' s := by
      ext a
      change a + f z ∈ s ↔ f z + a ∈ s
      rw [add_comm]
    rw [he]
    exact mp_preimage (hρ (f z)) hs
  calc
    ρ (f ⁻¹' s) = (ρ.prod ρ) E := by
      rw [Measure.prod_apply hE]
      simp only [hleft]
      simp
    _ = ρ s := by
      rw [Measure.prod_apply_symm hE]
      simp only [hright]
      simp

private lemma skew_measure_preserving {X G : Type}
    [MeasurableSpace X] [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (ρ : Measure G) [IsProbabilityMeasure ρ]
    (hρ : ∀ a : G, MeasurePreserving (fun x => a + x) ρ ρ)
    (s : X → X) (hs : MeasurePreserving s μ μ)
    (F : X × G → X × G) (hF : Measurable F)
    (hfst : ∀ p, (F p).1 = s p.1)
    (ha : ∀ x : X, ∀ a : G, ∃ b : G, ∀ z,
      a + (F (x, z)).2 = (F (x, b + z)).2) :
    MeasurePreserving F (μ.prod ρ) (μ.prod ρ) := by
  refine ⟨hF, ?_⟩
  apply Measure.ext
  intro E hE
  rw [Measure.map_apply hF hE, Measure.prod_apply (hF hE),
    Measure.prod_apply hE]
  have hsec (x : X) :
      ρ (Prod.mk x ⁻¹' (F ⁻¹' E)) = ρ (Prod.mk (s x) ⁻¹' E) := by
    let f : G → G := fun z => (F (x, z)).2
    have hf : Measurable f :=
      measurable_snd.comp (hF.comp (measurable_const.prodMk measurable_id))
    have hmp := affine_probability_preserving ρ hρ f hf (ha x)
    have he : Prod.mk x ⁻¹' (F ⁻¹' E) = f ⁻¹' (Prod.mk (s x) ⁻¹' E) := by
      ext z
      change F (x, z) ∈ E ↔ (s x, (F (x, z)).2) ∈ E
      have hp : F (x, z) = (s x, (F (x, z)).2) := by
        apply Prod.ext
        · exact hfst _
        · rfl
      exact iff_of_eq (congrArg (fun p => p ∈ E) hp)
    rw [he]
    exact mp_preimage hmp ((measurable_const.prodMk measurable_id) hE)
  have hm : Measurable (fun x => ρ (Prod.mk x ⁻¹' E)) :=
    measurable_measure_prodMk_left hE
  calc
    (∫⁻ x, ρ (Prod.mk x ⁻¹' (F ⁻¹' E)) ∂μ) =
        ∫⁻ x, ρ (Prod.mk (s x) ⁻¹' E) ∂μ :=
      lintegral_congr hsec
    _ = ∫⁻ x, ρ (Prod.mk x ⁻¹' E) ∂μ := by
      have h := lintegral_map (μ := μ) hm hs.measurable
      rw [hs.map_eq] at h
      exact h.symm

private def totalField {X : Type} {k : ℕ}
    (D : BinField k →+ BinField k) (W : X → BinField k)
    (p : X × D.ker) : BinField k :=
  W p.1 + p.2.val

private lemma totalField_measurable {X : Type} [MeasurableSpace X] {k : ℕ}
    (D : BinField k →+ BinField k) (W : X → BinField k)
    (hW : Measurable W) : Measurable (totalField D W) := by
  exact (hW.comp measurable_fst).add
    (measurable_subtype_coe.comp measurable_snd)

private lemma totalField_injective {X : Type} {k : ℕ}
    (D : BinField k →+ BinField k) (W : X → BinField k)
    {p q : X × D.ker} (hfst : p.1 = q.1)
    (ht : totalField D W p = totalField D W q) : p = q := by
  apply Prod.ext hfst
  apply Subtype.ext
  unfold totalField at ht
  rw [hfst] at ht
  exact add_left_cancel ht

private lemma totalField_image {X : Type} {k : ℕ}
    (D : BinField k →+ BinField k) (W : X → BinField k)
    (p : X × D.ker) :
    D (totalField D W p) = D (W p.1) := by
  have hp : D p.2.val = 0 := p.2.property
  unfold totalField
  rw [map_add, hp, add_zero]

private lemma exists_lift_map {X : Type} [MeasurableSpace X] {k : ℕ}
    (D : BinField k →+ BinField k)
    (hD : ∀ g w, D (shift g w) = shift g (D w))
    (W : X → BinField k) (hW : Measurable W)
    (s : X → X) (hs : Measurable s) (g : Lat k)
    (he : ∀ x, D (W (s x)) = shift g (D (W x))) :
    ∃ F : X × D.ker → X × D.ker, Measurable F ∧
      (∀ p, (F p).1 = s p.1) ∧
      ∀ p, totalField D W (F p) = shift g (totalField D W p) := by
  let v : X × D.ker → BinField k :=
    fun p => shift g (totalField D W p) - W (s p.1)
  have hv (p : X × D.ker) : v p ∈ D.ker := by
    change D (shift g (totalField D W p) - W (s p.1)) = 0
    rw [map_sub, hD, totalField_image, he, sub_self]
  let F : X × D.ker → X × D.ker :=
    fun p => (s p.1, ⟨v p, hv p⟩)
  refine ⟨F, ?_, fun _ => rfl, ?_⟩
  · have hm : Measurable v :=
      ((shift_measurable g).comp (totalField_measurable D W hW)).sub
        (hW.comp (hs.comp measurable_fst))
    apply Measurable.prodMk (hs.comp measurable_fst)
    apply Measurable.subtype_mk
    exact hm
  · intro p
    change W (s p.1) + (shift g (totalField D W p) - W (s p.1)) =
      shift g (totalField D W p)
    rw [add_comm, sub_add_cancel]

set_option maxHeartbeats 800000 in
private lemma exists_lift_equiv {X : Type} [MeasurableSpace X] {k : ℕ}
    (μ : Measure X) [IsProbabilityMeasure μ]
    (D : BinField k →+ BinField k)
    (hD : ∀ g w, D (shift g w) = shift g (D w))
    (W : X → BinField k) (hW : Measurable W)
    (ρ : Measure D.ker) [IsProbabilityMeasure ρ]
    (hρ : ∀ a : D.ker, MeasurePreserving (fun x => a + x) ρ ρ)
    (s : X ≃ᵐ X) (hs : MeasurePreserving s μ μ) (g : Lat k)
    (he : ∀ x, D (W (s x)) = shift g (D (W x))) :
    ∃ U : (X × D.ker) ≃ᵐ (X × D.ker),
      MeasurePreserving U (μ.prod ρ) (μ.prod ρ) ∧
      (∀ p, (U p).1 = s p.1) ∧
      ∀ p, totalField D W (U p) = shift g (totalField D W p) := by
  have he' (x : X) : D (W (s.symm x)) = shift (-g) (D (W x)) := by
    have h := he (s.symm x)
    rw [s.apply_symm_apply] at h
    rw [h, shift_shift_field, neg_add_cancel, shift_zero_field]
  obtain ⟨F, hF, hF₁, hF₂⟩ := exists_lift_map D hD W hW s s.measurable g he
  obtain ⟨B, hB, hB₁, hB₂⟩ :=
    exists_lift_map D hD W hW s.symm s.symm.measurable (-g) he'
  have hleft : Function.LeftInverse B F := by
    intro p
    apply totalField_injective D W
    · rw [hB₁, hF₁, s.symm_apply_apply]
    · rw [hB₂, hF₂, shift_shift_field, neg_add_cancel, shift_zero_field]
  have hright : Function.RightInverse B F := by
    intro p
    apply totalField_injective D W
    · rw [hF₁, hB₁, s.apply_symm_apply]
    · rw [hF₂, hB₂, shift_shift_field, add_neg_cancel, shift_zero_field]
  let U : (X × D.ker) ≃ᵐ (X × D.ker) :=
    { toFun := F
      invFun := B
      left_inv := hleft
      right_inv := hright
      measurable_toFun := hF
      measurable_invFun := hB }
  refine ⟨U, ?_, hF₁, hF₂⟩
  have hform (x : X) (z : D.ker) :
      (F (x, z)).2.val =
        shift g z.val + (shift g (W x) - W (s x)) := by
    have h := hF₂ (x, z)
    unfold totalField at h
    rw [hF₁, shift_add_field] at h
    rw [← add_sub_assoc]
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm (F (x, z)).2.val, add_comm (shift g z.val)]
    exact h
  letI : MeasurableAdd₂ D.ker := by
    have hm : Measurable (fun z : D.ker => z.val) := measurable_subtype_coe
    constructor
    change Measurable (fun p : D.ker × D.ker =>
      (⟨p.1.val + p.2.val, D.ker.add_mem p.1.property p.2.property⟩ : D.ker))
    apply Measurable.subtype_mk
    exact (hm.comp measurable_fst).add (hm.comp measurable_snd)
  apply skew_measure_preserving μ ρ hρ s hs F hF hF₁
  intro x a
  have hb : shift (-g) a.val ∈ D.ker := by
    change D (shift (-g) a.val) = 0
    rw [hD, show D a.val = 0 from a.property]
    rfl
  let b : D.ker := ⟨shift (-g) a.val, hb⟩
  refine ⟨b, ?_⟩
  intro z
  apply Subtype.ext
  change a.val + (F (x, z)).2.val = (F (x, b + z)).2.val
  rw [hform, hform]
  change a.val + (shift g z.val + (shift g (W x) - W (s x))) =
    shift g (shift (-g) a.val + z.val) + (shift g (W x) - W (s x))
  rw [shift_add_field, shift_shift_field, add_neg_cancel, shift_zero_field,
    add_assoc]

private lemma prod_fst_preserving {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ρ : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] :
    MeasurePreserving (Prod.fst : X × Y → X) (μ.prod ρ) μ := by
  refine ⟨measurable_fst, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_fst hs, Measure.prod_apply_symm
    (measurable_fst hs)]
  change (∫⁻ _ : Y, μ s ∂ρ) = μ s
  simp

private lemma lat_countable (k : ℕ) : Countable (Lat k) := by
  have hinj {a b c d : ℕ} (e : Nat.pair a b = Nat.pair c d) :
      a = c ∧ b = d := by
    have h := congrArg Nat.unpair e
    rw [Nat.unpair_pair, Nat.unpair_pair] at h
    exact Prod.mk.inj h
  induction k with
  | zero =>
    refine ⟨⟨fun _ : Lat 0 => (0 : ℕ), ?_⟩⟩
    intro g h _
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    obtain ⟨⟨f, hf⟩⟩ := ih
    refine ⟨⟨fun g : Lat (k + 1) =>
      Nat.pair (Nat.pair (g 0).toNat (-(g 0)).toNat)
        (f (fun i : Fin k => g i.succ)), ?_⟩⟩
    intro g h e
    obtain ⟨e₀, es⟩ := hinj e
    obtain ⟨ep, en⟩ := hinj e₀
    funext i
    induction i using Fin.cases with
    | zero => omega
    | succ j => exact congrFun (hf es) j

private lemma bit_second_countable : SecondCountableTopology Bit := by
  classical
  first
  | infer_instance
  | constructor
    refine ⟨Set.univ, Set.to_countable _, ?_⟩
    apply le_antisymm <;> intro s _
    all_goals
      first
      | exact isOpen_discrete s
      | exact TopologicalSpace.GenerateOpen.basic s (Set.mem_univ s)

set_option maxHeartbeats 1200000 in
/-- Commuting Haar-measure extension solving `D u = c` (Section 3, forward direction):
for any `CommSystem k` and measurable `c : sys.X → Bit`, there exists an extension
`CommSystem k` with a measure-preserving factor map `π` intertwining the actions and a
measurable `u` satisfying `diffOp ext.S u = c ∘ π`. -/
theorem exists_diffOp_extension {k : ℕ} (hk : 1 ≤ k) (sys : CommSystem k)
    (c : sys.X → Bit) (hc : Measurable c) :
    ∃ (ext : CommSystem k) (π : ext.X → sys.X) (u : ext.X → Bit),
      MeasurePreserving π ext.μ sys.μ ∧
      (∀ j : Fin k, ∀ y : ext.X, π (ext.S j y) = sys.S j (π y)) ∧
      Measurable u ∧
      diffOp ext.S u = c ∘ π := by
  classical
  let D := vandShiftOp k
  obtain ⟨hcont, hD⟩ := vandShiftOp_properties k
  have hclosed : IsClosed (D.ker : Set (BinField k)) := by
    change IsClosed {w : BinField k | D w = 0}
    exact isClosed_eq hcont continuous_const
  letI : CompactSpace D.ker := isCompact_iff_compactSpace.mp hclosed.isCompact
  letI : Countable (Lat k) := lat_countable k
  letI : SecondCountableTopology Bit := bit_second_countable
  letI : SecondCountableTopology (BinField k) := inferInstance
  letI : BorelSpace (BinField k) := inferInstance
  letI : SecondCountableTopology D.ker :=
    inferInstanceAs (SecondCountableTopology ↥(D.ker : Set (BinField k)))
  letI : BorelSpace D.ker :=
    inferInstanceAs (BorelSpace ↥(D.ker : Set (BinField k)))
  obtain ⟨ρ, hprob, hρ⟩ := compact_add_probability D.ker
  letI : IsProbabilityMeasure ρ := hprob
  obtain ⟨R, hR, hright⟩ := exists_measurable_rightInverse_vandShiftOp k
  let W : sys.X → BinField k := fun x => R (orbitArray sys.S c x)
  have hW : Measurable W := hR.comp (orbitArray_measurable sys.S c hc)
  have hDW (x : sys.X) : D (W x) = orbitArray sys.S c x :=
    hright _
  have he (j : Fin k) (x : sys.X) :
      D (W (sys.S j x)) = shift (basisVec j) (D (W x)) := by
    rw [hDW, hDW, orbitArray_step sys.S sys.hcomm]
  have hex (j : Fin k) :
      ∃ U : (sys.X × D.ker) ≃ᵐ (sys.X × D.ker),
        MeasurePreserving U (sys.μ.prod ρ) (sys.μ.prod ρ) ∧
        (∀ p, (U p).1 = sys.S j p.1) ∧
        ∀ p, totalField D W (U p) =
          shift (basisVec j) (totalField D W p) :=
    exists_lift_equiv sys.μ D hD W hW ρ hρ (sys.S j) (sys.hmp j)
      (basisVec j) (he j)
  let U : Fin k → (sys.X × D.ker) ≃ᵐ (sys.X × D.ker) :=
    fun j => Classical.choose (hex j)
  have hUmp (j : Fin k) :
      MeasurePreserving (U j) (sys.μ.prod ρ) (sys.μ.prod ρ) :=
    (Classical.choose_spec (hex j)).1
  have hU₁ (j : Fin k) (p : sys.X × D.ker) :
      (U j p).1 = sys.S j p.1 :=
    (Classical.choose_spec (hex j)).2.1 p
  have hU₂ (j : Fin k) (p : sys.X × D.ker) :
      totalField D W (U j p) =
        shift (basisVec j) (totalField D W p) :=
    (Classical.choose_spec (hex j)).2.2 p
  have hcomm (i j : Fin k) (p : sys.X × D.ker) :
      U i (U j p) = U j (U i p) := by
    apply totalField_injective D W
    · rw [hU₁, hU₁, hU₁, hU₁, sys.hcomm]
    · rw [hU₂, hU₂, hU₂, hU₂, shift_shift_field, shift_shift_field,
        add_comm (basisVec i) (basisVec j)]
  let ext : CommSystem k :=
    { X := sys.X × D.ker
      instMeas := inferInstance
      μ := sys.μ.prod ρ
      instProb := inferInstance
      S := U
      hmp := hUmp
      hcomm := hcomm }
  let u : sys.X × D.ker → Bit := fun p => totalField D W p 0
  refine ⟨ext, Prod.fst, u, prod_fst_preserving sys.μ ρ, hU₁, ?_, ?_⟩
  · exact (measurable_pi_apply 0).comp (totalField_measurable D W hW)
  · funext p
    change diffOp U (fun y => totalField D W y 0) p = c p.1
    rw [diff_eval U (totalField D W) hU₂]
    change D (totalField D W p) 0 = c p.1
    rw [totalField_image, hDW, orbitArray_zero]

private def fieldShiftEquiv {k : ℕ} (g : Lat k) :
    BinField k ≃ᵐ BinField k where
  toFun := shift g
  invFun := shift (-g)
  left_inv := by
    intro w
    rw [shift_shift_field, neg_add_cancel, shift_zero_field]
  right_inv := by
    intro w
    rw [shift_shift_field, add_neg_cancel, shift_zero_field]
  measurable_toFun := shift_measurable g
  measurable_invFun := shift_measurable (-g)

private def stationarySystem {k : ℕ} (ν : Measure (BinField k))
    (hν : IsStationary k ν) : CommSystem k where
  X := BinField k
  instMeas := inferInstance
  μ := ν
  instProb := hν.1
  S := fun j => fieldShiftEquiv (basisVec j)
  hmp := fun j => hν.2 (basisVec j)
  hcomm := by
    intro i j w
    change shift (basisVec i) (shift (basisVec j) w) =
      shift (basisVec j) (shift (basisVec i) w)
    rw [shift_shift_field, shift_shift_field, add_comm]

private lemma bitSign_measurable : Measurable bitSign := by
  exact measurable_of_countable bitSign

private lemma bitSign_bound (b : Bit) : |bitSign b| ≤ 1 := by
  by_cases h : b = 0 <;> simp [bitSign, h]

private lemma simplexParity_measurable (k n : ℕ) :
    Measurable (simplexParity k n) := by
  exact bit_sum_measurable (simplexSet k n)
    (fun i (w : BinField k) => w (fun j => (i j : ℤ)))
    (fun i => measurable_pi_apply _)

private lemma real_sum_measurable {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact measurable_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

private lemma simplexAvg_measurable (k N : ℕ) :
    Measurable (simplexAvg k N) := by
  exact measurable_const.mul
    (real_sum_measurable (Finset.Icc 1 N)
      (fun n w => bitSign (simplexParity k n w))
      (fun n => bitSign_measurable.comp (simplexParity_measurable k n)))

private lemma convergence_event_measurable {X : Type*} [MeasurableSpace X]
    (a : ℕ → X → ℝ) (ha : ∀ n, Measurable (a n)) :
    MeasurableSet {x : X | ∃ L : ℝ, Tendsto (fun n => a n x) atTop (𝓝 L)} := by
  have he :
      {x : X | ∃ L : ℝ, Tendsto (fun n => a n x) atTop (𝓝 L)} =
        ⋂ l : ℕ, ⋃ N : ℕ, ⋂ m : ℕ, ⋂ (_ : N ≤ m),
          ⋂ n : ℕ, ⋂ (_ : N ≤ n),
            {x : X | dist (a m x) (a n x) < 1 / ((l : ℝ) + 1)} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · rintro ⟨L, hL⟩ l
      have hp : 0 < 1 / ((l : ℝ) + 1) :=
        one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
      exact Metric.cauchySeq_iff.mp hL.cauchySeq _ hp
    · intro h
      apply cauchySeq_tendsto_of_complete
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨l, hl⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h l
      refine ⟨N, ?_⟩
      intro m hm n hn
      exact lt_trans (hN m hm n hn) hl
  rw [he]
  apply MeasurableSet.iInter
  intro l
  apply MeasurableSet.iUnion
  intro N
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iInter
  intro _
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_lt ((ha m).dist (ha n)) measurable_const

private lemma convergence_of_factor {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (π : X → Y)
    (hπ : MeasurePreserving π μ ν)
    (a : ℕ → Y → ℝ) (ha : ∀ n, Measurable (a n))
    (h : ∀ᵐ x ∂μ, ∃ L : ℝ, Tendsto (fun n => a n (π x)) atTop (𝓝 L)) :
    ConvergesAE ν a := by
  unfold ConvergesAE
  rw [← hπ.map_eq]
  exact (ae_map_iff hπ.measurable.aemeasurable
    (convergence_event_measurable a ha)).mpr h

private lemma simplexAvg_factorization {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X)
    (hcomm : ∀ i j x, S i (S j x) = S j (S i x))
    (u : X → Bit) (A : X → BinField k)
    (hA : ∀ j x, A (S j x) = shift (basisVec j) (A x))
    (hu : diffOp S u = fun x => A x 0) (N : ℕ) (x : X) :
    simplexAvg k N (A x) =
      bitSign (diffOpOmit S 0 u x) *
        multiAvg S (fun j z => bitSign (diffOpOmit S j.succ u z)) N x := by
  have hterm (n : ℕ) :
      bitSign (simplexParity k n (A x)) =
        bitSign (diffOpOmit S 0 u x) *
          ∏ j : Fin k, bitSign (diffOpOmit S j.succ u ((S j)^[n] x)) := by
    have h := bitSign_simplexParity_of_diffOp S hcomm u
      (fun y => A y 0) hu n x
    rw [orbitArray_of_factor S hcomm A hA] at h
    exact h
  unfold simplexAvg multiAvg
  rw [mul_left_comm (bitSign (diffOpOmit S 0 u x)) (1 / (N : ℝ))]
  apply congrArg (fun t : ℝ => (1 / (N : ℝ)) * t)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun n _ => hterm n)

set_option maxHeartbeats 800000 in
/-- Forward direction of Theorem 3.1 (from Lean's 3 standard axioms alone):
`P_k` implies almost sure convergence of `simplexAvg k` under every stationary law on `BinField k`. -/
theorem stationary_simplex_of_pk {k : ℕ} (hk : 1 ≤ k) (hpk : Pk k) :
    ∀ ν : Measure (BinField k), IsStationary k ν → ConvergesAE ν (simplexAvg k) := by
  intro ν hν
  let sys := stationarySystem ν hν
  let c : sys.X → Bit := fun w => w 0
  have hc : Measurable c := measurable_pi_apply 0
  obtain ⟨ext, π, u, hπ, haction, hu, hdu⟩ :=
    exists_diffOp_extension hk sys c hc
  let A : ext.X → BinField k := π
  have hA : ∀ j x, A (ext.S j x) = shift (basisVec j) (A x) :=
    haction
  have hD : diffOp ext.S u = fun x => A x 0 := hdu
  let f : Fin k → ext.X → ℝ :=
    fun j z => bitSign (diffOpOmit ext.S j.succ u z)
  have hf (j : Fin k) : BoundedMeasurable (f j) := by
    refine ⟨bitSign_measurable.comp
      (diffOpOmit_measurable ext.S j.succ u hu), 1, ?_⟩
    intro z
    exact bitSign_bound _
  have hconv := hpk ext f hf
  have hmp : MeasurePreserving A ext.μ ν := hπ
  apply convergence_of_factor A hmp (simplexAvg k) (simplexAvg_measurable k)
  unfold ConvergesAE at hconv
  apply hconv.mono
  intro y hy
  obtain ⟨L, hL⟩ := hy
  refine ⟨bitSign (diffOpOmit ext.S 0 u y) * L, ?_⟩
  have he :
      (fun N => simplexAvg k N (A y)) =
        (fun N => bitSign (diffOpOmit ext.S 0 u y) * multiAvg ext.S f N y) := by
    funext N
    exact simplexAvg_factorization ext.S ext.hcomm u A hA hD N y
  rw [he]
  exact tendsto_const_nhds.mul hL

end SimplexParity
end
