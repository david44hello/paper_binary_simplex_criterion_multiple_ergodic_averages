-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.ThinProj
public import Simplex.Vandermonde

@[expose] public section
noncomputable section
open Finset BigOperators Set
namespace SimplexParity

/-- Linear height `ℓ(g) = ∑_{i=1}^k i · g_i` on `ℤ^k` used to invert `D` in Section 5.1. -/
def coneHeight {k : ℕ} (g : Lat k) : ℤ :=
  ∑ i : Fin k, ((i.1 + 1 : ℕ) : ℤ) * g i

/-- Base shift `b_j = ∑_{l ≠ j} e_{min(j, l)}` for `j : Fin (k + 1)` (Section 5.1). -/
def coneBase {k : ℕ} (j : Fin (k + 1)) : Lat k :=
  ∑ l ∈ Finset.univ.erase j, vertexVec (min j l)

/-- Cone generator `v_{j, l} = e_{max(j, l)} - e_{min(j, l)}` for `l ≠ j` (Section 5.1). -/
def coneStep {k : ℕ} (j l : Fin (k + 1)) : Lat k :=
  vertexVec (max j l) - vertexVec (min j l)

/-- Support of `D` / `D_j` acting on finitely supported arrays `Lat k → Bit` via convolution:
`latDiffStep p f g = f (g - vertexVec p.1) + f (g - vertexVec p.2)` in characteristic 2. -/
def latDiffStep {k : ℕ} (p : Fin (k + 1) × Fin (k + 1)) (f : Lat k → Bit) : Lat k → Bit :=
  fun g => f (g - vertexVec p.1) + f (g - vertexVec p.2)

/-- Convolution operator `f ↦ D * f` on `Lat k → Bit` (polynomial multiplication by `D`). -/
def latConvD (k : ℕ) (f : Lat k → Bit) : Lat k → Bit :=
  (orderedPairs k).foldl (fun h p => latDiffStep p h) f

/-- Convolution operator `f ↦ D_j * f` on `Lat k → Bit` (polynomial multiplication by `D_j`). -/
def latConvDj (k : ℕ) (j : Fin (k + 1)) (f : Lat k → Bit) : Lat k → Bit :=
  ((orderedPairs k).filter fun p => p.1 ≠ j ∧ p.2 ≠ j).foldl (fun h p => latDiffStep p h) f

/-- Indicator function `1_F : Lat k → Bit` of a finite set `F ⊆ ℤ^k`. -/
def bitInd {k : ℕ} (F : Finset (Lat k)) : Lat k → Bit :=
  fun g => if g ∈ F then 1 else 0

private def latDot {k : ℕ} (w : Lat k) : Lat k →+ ℤ where
  toFun x := ∑ i : Fin k, w i * x i
  map_zero' := by simp
  map_add' x y := by
    simp [mul_add, Finset.sum_add_distrib]

private def heightHom (k : ℕ) : Lat k →+ ℤ :=
  latDot (fun i : Fin k => ((i.1 + 1 : ℕ) : ℤ))

private lemma height_add {k : ℕ} (x y : Lat k) :
    coneHeight (x + y) = coneHeight x + coneHeight y :=
  map_add (heightHom k) x y

private lemma height_sub {k : ℕ} (x y : Lat k) :
    coneHeight (x - y) = coneHeight x - coneHeight y :=
  map_sub (heightHom k) x y

private lemma height_vertex {k : ℕ} (v : Fin (k + 1)) :
    coneHeight (vertexVec v) = (v.1 : ℤ) := by
  induction v using Fin.cases with
  | zero => simp [coneHeight, vertexVec]
  | succ i =>
    simp [coneHeight, vertexVec, basisVec, mul_ite]

/-- Every cone generator `v_{j, l}` (`l ≠ j`) has positive height in `[1, k]`. -/
theorem coneHeight_coneStep {k : ℕ} {j l : Fin (k + 1)} (hjl : l ≠ j) :
    1 ≤ coneHeight (coneStep j l) ∧ coneHeight (coneStep j l) ≤ (k : ℤ) := by
  rw [coneStep, height_sub, height_vertex, height_vertex]
  rcases lt_or_gt_of_ne hjl with h | h
  · rw [max_eq_left h.le, min_eq_right h.le]
    omega
  · rw [max_eq_right h.le, min_eq_left h.le]
    omega

private abbrev ConeIx {k : ℕ} (j : Fin (k + 1)) :=
  {l : Fin (k + 1) // l ≠ j}

private def coneSum {k : ℕ} (j : Fin (k + 1)) (m : ConeIx j → ℤ) : Lat k :=
  ∑ l : ConeIx j, m l • coneStep j l.1

private def vertexReader {k : ℕ} (l : Fin (k + 1)) : Lat k →+ ℤ :=
  latDot (fun i : Fin k =>
    (if i.succ = l then (1 : ℤ) else 0) - (if 0 = l then 1 else 0))

private lemma reader_vertex {k : ℕ} (l v : Fin (k + 1)) :
    vertexReader l (vertexVec v) =
      (if v = l then (1 : ℤ) else 0) - (if 0 = l then 1 else 0) := by
  induction v using Fin.cases with
  | zero => simp [vertexVec]
  | succ i =>
    simp [vertexReader, latDot, vertexVec, basisVec, mul_ite]

private lemma reader_difference {k : ℕ} (l a b : Fin (k + 1)) :
    vertexReader l (vertexVec b - vertexVec a) =
      (if b = l then (1 : ℤ) else 0) - (if a = l then 1 else 0) := by
  rw [map_sub, reader_vertex, reader_vertex]
  omega

private lemma reader_coneSum {k : ℕ} (j : Fin (k + 1))
    (m : ConeIx j → ℤ) (l : ConeIx j) :
    vertexReader l.1 (coneSum j m) =
      if j < l.1 then m l else -m l := by
  unfold coneSum
  rw [map_sum, Finset.sum_eq_single l]
  · rw [map_zsmul, coneStep, reader_difference]
    rcases lt_or_gt_of_ne l.property with h | h
    · simp [max_eq_left h.le, min_eq_right h.le, h.not_gt,
        Ne.symm l.property, zsmul_eq_mul]
    · simp [max_eq_right h.le, min_eq_left h.le, h,
        Ne.symm l.property, zsmul_eq_mul]
  · intro b _ hbl
    have hne : b.1 ≠ l.1 := fun e => hbl (Subtype.ext e)
    rw [map_zsmul, coneStep, reader_difference]
    rcases lt_or_gt_of_ne b.property with h | h
    · simp [max_eq_left h.le, min_eq_right h.le, hne, Ne.symm l.property]
    · simp [max_eq_right h.le, min_eq_left h.le, hne, Ne.symm l.property]
  · simp

/-- For fixed `j : Fin (k + 1)`, the `k` cone generators `{v_{j, l} : l ≠ j}` are
`ℤ`-linearly independent (in fact a lattice basis of `ℤ^k`). -/
theorem coneStep_linear_indep {k : ℕ} (j : Fin (k + 1)) :
    Function.Injective (fun m : {l : Fin (k + 1) // l ≠ j} → ℤ =>
      ∑ l : {l : Fin (k + 1) // l ≠ j}, m l • coneStep j l.1) := by
  intro m n h
  change coneSum j m = coneSum j n at h
  funext l
  have he := congrArg (vertexReader l.1) h
  rw [reader_coneSum, reader_coneSum] at he
  by_cases hl : j < l.1
  · simpa [hl] using he
  · simpa [hl] using he

private lemma card_except {n : ℕ} (j : Fin n) :
    Fintype.card {l : Fin n // l ≠ j} = n - 1 := by
  classical
  calc
    _ = (Finset.univ.erase j).card := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i _
        exact Finset.mem_erase.mpr ⟨i.property, Finset.mem_univ _⟩
      · intro i _ l _ h
        exact Subtype.ext h
      · intro i hi
        exact ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩
    _ = n - 1 := by simp

private lemma card_coneIx {k : ℕ} (j : Fin (k + 1)) :
    Fintype.card (ConeIx j) = k := by
  simpa [ConeIx] using card_except j

private lemma vertex_bounds {k : ℕ} (v : Fin (k + 1)) (r : Fin k) :
    0 ≤ vertexVec v r ∧ vertexVec v r ≤ 1 := by
  induction v using Fin.cases with
  | zero => simp [vertexVec]
  | succ i =>
    simp only [vertexVec, Fin.cases_succ, basisVec]
    split <;> omega

private lemma step_bounds {k : ℕ} (j l : Fin (k + 1)) (r : Fin k) :
    |coneStep j l r| ≤ 1 := by
  have ha := vertex_bounds (min j l) r
  have hb := vertex_bounds (max j l) r
  rw [coneStep, Pi.sub_apply, abs_le]
  omega

private lemma base_bounds {k : ℕ} (j : Fin (k + 1)) (r : Fin k) :
    |coneBase j r| ≤ (k : ℤ) := by
  unfold coneBase
  rw [Finset.sum_apply]
  calc
    _ ≤ ∑ l ∈ Finset.univ.erase j, |vertexVec (min j l) r| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ Finset.univ.erase j, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro l _
      have h := vertex_bounds (min j l) r
      rw [abs_of_nonneg h.1]
      exact h.2
    _ = (k : ℤ) := by simp

private lemma height_coneSum {k : ℕ} (j : Fin (k + 1))
    (m : ConeIx j → ℤ) :
    coneHeight (coneSum j m) =
      ∑ i : ConeIx j, m i * coneHeight (coneStep j i.1) := by
  change heightHom k (∑ i : ConeIx j, m i • coneStep j i.1) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  change m i • coneHeight (coneStep j i.1) = _
  simp [zsmul_eq_mul]

private lemma cone_estimates {k : ℕ} (j : Fin (k + 1))
    (m : ConeIx j → ℤ) (hm : ∀ i, 0 ≤ m i) :
    (∑ i, m i) ≤ coneHeight (coneSum j m) ∧
    coneHeight (coneSum j m) ≤ (∑ i, m i) * (k : ℤ) ∧
    ∀ r : Fin k, |coneSum j m r| ≤ ∑ i, m i := by
  refine ⟨?_, ?_, ?_⟩
  · rw [height_coneSum]
    apply Finset.sum_le_sum
    intro i _
    have h := (coneHeight_coneStep i.property).1
    simpa using mul_le_mul_of_nonneg_left h (hm i)
  · rw [height_coneSum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (coneHeight_coneStep i.property).2 (hm i)
  · intro r
    unfold coneSum
    rw [Finset.sum_apply]
    calc
      _ ≤ ∑ i : ConeIx j, |(m i • coneStep j i.1) r| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, m i := by
        apply Finset.sum_le_sum
        intro i _
        rw [Pi.smul_apply, zsmul_eq_mul, Int.cast_id, abs_mul,
          abs_of_nonneg (hm i)]
        simpa using mul_le_mul_of_nonneg_left (step_bounds j i.1 r) (hm i)

private lemma cube_estimates {k M : ℕ} (j : Fin (k + 1))
    (m : ConeIx j → Fin (M + 1)) :
    coneHeight (coneSum j (fun i => ((m i).1 : ℤ))) ≤ ((k ^ 2 * M : ℕ) : ℤ) ∧
    ∀ r : Fin k, |coneSum j (fun i => ((m i).1 : ℤ)) r| ≤ ((k * M : ℕ) : ℤ) := by
  let u : ConeIx j → ℤ := fun i => (m i).1
  have hu : ∀ i, 0 ≤ u i := by
    intro i
    simp [u]
  have hs : (∑ i, u i) ≤ ((k * M : ℕ) : ℤ) := by
    calc
      _ ≤ ∑ _i : ConeIx j, (M : ℤ) := by
        apply Finset.sum_le_sum
        intro i _
        have hi := (m i).isLt
        change ((m i).1 : ℤ) ≤ (M : ℤ)
        omega
      _ = ((k * M : ℕ) : ℤ) := by
        simp [Finset.sum_const, card_coneIx, nsmul_eq_mul]
  obtain ⟨_, hh, hr⟩ := cone_estimates j u hu
  constructor
  · change coneHeight (coneSum j u) ≤ _
    calc
      _ ≤ (∑ i, u i) * (k : ℤ) := hh
      _ ≤ ((k * M : ℕ) : ℤ) * (k : ℤ) :=
        mul_le_mul_of_nonneg_right hs (by simp)
      _ = ((k ^ 2 * M : ℕ) : ℤ) := by
        simp only [Nat.cast_mul, Nat.cast_pow]
        ring
  · intro r
    exact (hr r).trans hs

private lemma coneSum_add {k : ℕ} (j : Fin (k + 1))
    (m n : ConeIx j → ℤ) :
    coneSum j (m + n) = coneSum j m + coneSum j n := by
  simp [coneSum, add_smul, Finset.sum_add_distrib]

private lemma coneSum_sub {k : ℕ} (j : Fin (k + 1))
    (m n : ConeIx j → ℤ) :
    coneSum j (m - n) = coneSum j m - coneSum j n := by
  simp [coneSum, sub_smul, Finset.sum_sub_distrib]

private def coneUnit {k : ℕ} {j : Fin (k + 1)} (i : ConeIx j) :
    ConeIx j → ℤ :=
  fun l => if l = i then 1 else 0

private lemma coneSum_unit {k : ℕ} (j : Fin (k + 1)) (i : ConeIx j) :
    coneSum j (coneUnit i) = coneStep j i.1 := by
  unfold coneSum
  rw [Finset.sum_eq_single i]
  · simp [coneUnit]
  · intro l _ h
    simp [coneUnit, h]
  · simp

private def coneGood {k : ℕ} (j : Fin (k + 1))
    (s : Finset (ConeIx j)) (x : Lat k) : Prop :=
  ∃ m : ConeIx j → ℤ, coneSum j m = x ∧
    ∀ i, 0 ≤ m i ∧ (i ∉ s → m i = 0)

private def coneField {k : ℕ} (j : Fin (k + 1))
    (s : Finset (ConeIx j)) (z : Lat k) : BinField k := by
  classical
  exact fun x => if coneGood j s (x - z) then 1 else 0

private lemma coneGood_mono {k : ℕ} {j : Fin (k + 1)}
    {s t : Finset (ConeIx j)} {x : Lat k} (hst : s ⊆ t)
    (hx : coneGood j s x) : coneGood j t x := by
  obtain ⟨m, hm, hb⟩ := hx
  refine ⟨m, hm, fun i => ⟨(hb i).1, ?_⟩⟩
  intro hi
  exact (hb i).2 (fun his => hi (hst his))

private lemma coneGood_empty {k : ℕ} (j : Fin (k + 1)) (x : Lat k) :
    coneGood j ∅ x ↔ x = 0 := by
  constructor
  · rintro ⟨m, hm, hb⟩
    have hz : m = 0 := by
      funext i
      exact (hb i).2 (by simp)
    rw [← hm, hz]
    simp [coneSum]
  · intro hx
    subst x
    exact ⟨0, by simp [coneSum], by simp⟩

private lemma coneField_empty {k : ℕ} (j : Fin (k + 1)) (g : Lat k) :
    coneField j ∅ g = bitInd {g} := by
  classical
  funext x
  simp [coneField, bitInd, coneGood_empty, sub_eq_zero]

private lemma coneGood_pred {k : ℕ} (j : Fin (k + 1))
    (s : Finset (ConeIx j)) (i : ConeIx j) (hi : i ∉ s) (y : Lat k) :
    coneGood j (insert i s) (y - coneStep j i.1) ↔
      coneGood j (insert i s) y ∧ ¬ coneGood j s y := by
  constructor
  · rintro ⟨m, hm, hb⟩
    let n := m + coneUnit i
    have hn : coneSum j n = y := by
      unfold n
      rw [coneSum_add, coneSum_unit, hm, sub_add_cancel]
    refine ⟨⟨n, hn, ?_⟩, ?_⟩
    · intro l
      by_cases hli : l = i
      · subst l
        have h := (hb i).1
        simp [n, coneUnit]
        omega
      · simpa [n, coneUnit, hli] using hb l
    · rintro ⟨r, hr, hbr⟩
      have he : n = r := coneStep_linear_indep j (hn.trans hr.symm)
      have hz := (hbr i).2 hi
      have hp := (hb i).1
      have he' := congrFun he i
      simp [n, coneUnit] at he'
      omega
  · rintro ⟨⟨m, hm, hb⟩, hn⟩
    have hmi : m i ≠ 0 := by
      intro hz
      apply hn
      refine ⟨m, hm, fun l => ⟨(hb l).1, ?_⟩⟩
      intro hl
      by_cases hli : l = i
      · simpa [hli] using hz
      · exact (hb l).2 (by simp [hli, hl])
    refine ⟨m - coneUnit i, ?_, ?_⟩
    · rw [coneSum_sub, coneSum_unit, hm]
    · intro l
      by_cases hli : l = i
      · subst l
        have hp := (hb i).1
        simp [coneUnit]
        omega
      · simpa [coneUnit, hli] using hb l

private abbrev LatEdge (k : ℕ) := Fin (k + 1) × Fin (k + 1)

private def coneEdge {k : ℕ} (j : Fin (k + 1)) (i : ConeIx j) : LatEdge k :=
  (min j i.1, max j i.1)

private lemma coneField_step {k : ℕ} (j : Fin (k + 1))
    (s : Finset (ConeIx j)) (i : ConeIx j) (hi : i ∉ s) (z : Lat k) :
    latDiffStep (coneEdge j i) (coneField j (insert i s) z) =
      coneField j s (z + vertexVec (min j i.1)) := by
  classical
  funext x
  let y := x - (z + vertexVec (min j i.1))
  have ha : x - vertexVec (min j i.1) - z = y := by
    unfold y
    funext r
    simp only [Pi.sub_apply, Pi.add_apply]
    omega
  have hb : x - vertexVec (max j i.1) - z = y - coneStep j i.1 := by
    unfold y coneStep
    funext r
    simp only [Pi.sub_apply, Pi.add_apply]
    omega
  change coneField j (insert i s) z (x - vertexVec (min j i.1)) +
      coneField j (insert i s) z (x - vertexVec (max j i.1)) =
    coneField j s (z + vertexVec (min j i.1)) x
  simp only [coneField, ha, hb, coneGood_pred j s i hi y]
  by_cases hs : coneGood j s y
  · have ht := coneGood_mono (Finset.subset_insert i s) hs
    simp [hs, ht, y] at *
  · by_cases ht : coneGood j (insert i s) y
    · have hs' : ¬coneGood j s (x - (z + vertexVec (min j i.1))) := hs
      simp [ht, hs, hs', Bit.add_self]
    · have hs' : ¬coneGood j s (x - (z + vertexVec (min j i.1))) := hs
      simp [ht, hs, hs']

private def runDiff {k : ℕ} (ps : List (LatEdge k)) (f : BinField k) :
    BinField k :=
  ps.foldl (fun h p => latDiffStep p h) f

private lemma runDiff_cons {k : ℕ} (p : LatEdge k)
    (ps : List (LatEdge k)) (f : BinField k) :
    runDiff (p :: ps) f = runDiff ps (latDiffStep p f) := rfl

private lemma diff_comm {k : ℕ} (p q : LatEdge k) (f : BinField k) :
    latDiffStep p (latDiffStep q f) = latDiffStep q (latDiffStep p f) := by
  funext x
  simp only [latDiffStep]
  rw [sub_right_comm x (vertexVec p.1) (vertexVec q.1),
      sub_right_comm x (vertexVec p.1) (vertexVec q.2),
      sub_right_comm x (vertexVec p.2) (vertexVec q.1),
      sub_right_comm x (vertexVec p.2) (vertexVec q.2)]
  exact add_add_add_comm _ _ _ _

private lemma runDiff_comm {k : ℕ} (ps : List (LatEdge k))
    (p : LatEdge k) (f : BinField k) :
    runDiff ps (latDiffStep p f) = latDiffStep p (runDiff ps f) := by
  induction ps generalizing f with
  | nil => rfl
  | cons q qs ih =>
    rw [runDiff_cons, runDiff_cons, diff_comm q p, ih]

private lemma runDiff_sum {k : ℕ} {α : Type}
    (ps : List (LatEdge k)) (s : Finset α) (f : α → BinField k) :
    runDiff ps (fun x => ∑ a ∈ s, f a x) =
      fun x => ∑ a ∈ s, runDiff ps (f a) x := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    have hs : latDiffStep p (fun x => ∑ a ∈ s, f a x) =
        fun x => ∑ a ∈ s, latDiffStep p (f a) x := by
      funext x
      simp [latDiffStep, Finset.sum_add_distrib]
    rw [runDiff_cons, hs]
    exact ih (fun a => latDiffStep p (f a))

private def heightBounded {k : ℕ} (f : BinField k) : Prop :=
  ∃ b : ℤ, ∀ x, coneHeight x < b → f x = 0

private lemma heightBounded_step {k : ℕ} (p : LatEdge k)
    {f : BinField k} (hf : heightBounded f) :
    heightBounded (latDiffStep p f) := by
  obtain ⟨b, hb⟩ := hf
  refine ⟨b, fun x hx => ?_⟩
  have h₁ : coneHeight (x - vertexVec p.1) < b := by
    rw [height_sub, height_vertex]
    omega
  have h₂ : coneHeight (x - vertexVec p.2) < b := by
    rw [height_sub, height_vertex]
    omega
  simp [latDiffStep, hb _ h₁, hb _ h₂]

private lemma diff_injective_bounded {k : ℕ} (p : LatEdge k)
    (hp : p.1 < p.2) {f g : BinField k}
    (hf : heightBounded f) (hg : heightBounded g)
    (he : latDiffStep p f = latDiffStep p g) : f = g := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  have h : ∀ n : ℕ, ∀ x : Lat k,
      coneHeight x < min a b + (n : ℤ) → f x = g x := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have hxa : coneHeight x < a := by omega
      have hxb : coneHeight x < b := by omega
      rw [ha _ hxa, hb _ hxb]
    | succ n ih =>
      intro x hx
      have hy : coneHeight (x + vertexVec p.1 - vertexVec p.2) <
          min a b + (n : ℤ) := by
        rw [height_sub, height_add, height_vertex, height_vertex]
        omega
      have e := congrFun he (x + vertexVec p.1)
      simp only [latDiffStep, add_sub_cancel_right] at e
      rw [ih _ hy] at e
      exact add_right_cancel e
  funext x
  exact h (coneHeight x - min a b + 1).toNat x (by omega)

private lemma runDiff_injective_bounded {k : ℕ} (ps : List (LatEdge k))
    (ho : ∀ p ∈ ps, p.1 < p.2)
    {f g : BinField k} (hf : heightBounded f) (hg : heightBounded g)
    (he : runDiff ps f = runDiff ps g) : f = g := by
  induction ps generalizing f g with
  | nil => exact he
  | cons p ps ih =>
    apply diff_injective_bounded p (ho p (by simp)) hf hg
    apply ih (fun q hq => ho q (by simp [hq]))
      (heightBounded_step p hf) (heightBounded_step p hg)
    exact he

private lemma ordered_mem {k : ℕ} (p : LatEdge k) :
    p ∈ orderedPairs k ↔ p.1 < p.2 := by
  rcases p with ⟨a, b⟩
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
    obtain ⟨l, hl, e⟩ := List.mem_map.mp hi
    have hlt : i < l := by
      simpa using (List.mem_filter.mp hl).2
    have ea : i = a := congrArg Prod.fst e
    have eb : l = b := congrArg Prod.snd e
    simpa [ea, eb] using hlt
  · intro h
    change a < b at h
    apply List.mem_flatMap.mpr
    refine ⟨a, by simp, ?_⟩
    apply List.mem_map.mpr
    exact ⟨b, by simp [h], rfl⟩

private lemma nodup_append_aux {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup)
    (hd : ∀ x ∈ xs, x ∉ ys) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => simpa using hy
  | cons x xs ih =>
    obtain ⟨hn, hx⟩ := List.nodup_cons.mp hx
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hx (fun y h => hd y (by simp [h]))⟩
    simpa [hn] using hd x (by simp)

private lemma ordered_nodup (k : ℕ) : (orderedPairs k).Nodup := by
  let row : Fin (k + 1) → List (LatEdge k) := fun i =>
    ((List.finRange (k + 1)).filter fun j => i < j).map fun j => (i, j)
  have hr : ∀ i, (row i).Nodup := by
    intro i
    unfold row
    apply List.Nodup.map
    · intro a b h
      exact congrArg Prod.snd h
    · exact (List.nodup_finRange _).filter _
  have hfst : ∀ i, ∀ p ∈ row i, p.1 = i := by
    intro i p hp
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hp
    rfl
  have aux : ∀ l : List (Fin (k + 1)), l.Nodup → (l.flatMap row).Nodup := by
    intro l hl
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
      rw [List.flatMap_cons]
      apply nodup_append_aux (hr i) (ih hl)
      intro p hp hpl
      obtain ⟨j, hj, hpj⟩ := List.mem_flatMap.mp hpl
      have e := (hfst i p hp).symm.trans (hfst j p hpj)
      exact hi (e.symm ▸ hj)
  exact aux (List.finRange (k + 1)) (List.nodup_finRange _)

private lemma coneEdge_lt {k : ℕ} (j : Fin (k + 1)) (i : ConeIx j) :
    (coneEdge j i).1 < (coneEdge j i).2 := by
  rcases lt_or_gt_of_ne i.property with h | h
  · simpa [coneEdge, min_eq_right h.le, max_eq_left h.le] using h
  · simpa [coneEdge, min_eq_left h.le, max_eq_right h.le] using h

private lemma coneEdge_touch {k : ℕ} (j : Fin (k + 1)) (i : ConeIx j) :
    (coneEdge j i).1 = j ∨ (coneEdge j i).2 = j := by
  rcases lt_or_gt_of_ne i.property with h | h
  · exact Or.inr (max_eq_left h.le)
  · exact Or.inl (min_eq_left h.le)

private lemma coneEdge_injective {k : ℕ} (j : Fin (k + 1)) :
    Function.Injective (coneEdge j) := by
  let other : LatEdge k → Fin (k + 1) :=
    fun p => if p.1 = j then p.2 else p.1
  have ho : ∀ i : ConeIx j, other (coneEdge j i) = i.1 := by
    intro i
    rcases lt_or_gt_of_ne i.property with h | h
    · simp [other, coneEdge, min_eq_right h.le, max_eq_left h.le, i.property]
    · simp [other, coneEdge, min_eq_left h.le, max_eq_right h.le]
  intro i l h
  apply Subtype.ext
  exact (ho i).symm.trans ((congrArg other h).trans (ho l))

private lemma exists_coneEdge {k : ℕ} (j : Fin (k + 1)) (p : LatEdge k)
    (hp : p.1 < p.2) (ht : ¬(p.1 ≠ j ∧ p.2 ≠ j)) :
    ∃ i : ConeIx j, coneEdge j i = p := by
  rcases p with ⟨a, b⟩
  change a < b at hp
  change ¬(a ≠ j ∧ b ≠ j) at ht
  by_cases ha : a = j
  · subst a
    exact ⟨⟨b, ne_of_gt hp⟩,
      by simp [coneEdge, min_eq_left hp.le, max_eq_right hp.le]⟩
  · have hb : b = j := by
      by_contra h
      exact ht ⟨ha, h⟩
    subst b
    exact ⟨⟨a, ha⟩,
      by simp [coneEdge, min_eq_right hp.le, max_eq_left hp.le]⟩

private def liveEdges {k : ℕ} (j : Fin (k + 1)) (ps : List (LatEdge k)) :
    Finset (ConeIx j) :=
  Finset.univ.filter fun i => coneEdge j i ∈ ps

private def partialBase {k : ℕ} (j : Fin (k + 1)) (s : Finset (ConeIx j)) :
    Lat k :=
  ∑ i ∈ s, vertexVec (min j i.1)

private lemma liveEdges_all {k : ℕ} (j : Fin (k + 1)) :
    liveEdges j (orderedPairs k) = Finset.univ := by
  ext i
  simp [liveEdges, ordered_mem, coneEdge_lt]

private lemma partialBase_all {k : ℕ} (j : Fin (k + 1)) :
    partialBase j Finset.univ = coneBase j := by
  unfold partialBase coneBase
  refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_erase.mpr ⟨i.property, Finset.mem_univ _⟩
  · intro i _ l _ h
    exact Subtype.ext h
  · intro l hl
    exact ⟨⟨l, (Finset.mem_erase.mp hl).1⟩, Finset.mem_univ _, rfl⟩
  · intro i _
    rfl

private lemma liveEdges_skip {k : ℕ} (j : Fin (k + 1))
    (p : LatEdge k) (ps : List (LatEdge k))
    (hp : p.1 ≠ j ∧ p.2 ≠ j) :
    liveEdges j (p :: ps) = liveEdges j ps := by
  ext i
  have hne : coneEdge j i ≠ p := by
    intro h
    have ht := coneEdge_touch j i
    rw [h] at ht
    exact ht.elim hp.1 hp.2
  simp [liveEdges, hne]

private lemma liveEdges_cons {k : ℕ} (j : Fin (k + 1))
    (i : ConeIx j) (ps : List (LatEdge k)) :
    liveEdges j (coneEdge j i :: ps) = insert i (liveEdges j ps) := by
  ext l
  simp [liveEdges, (coneEdge_injective j).eq_iff]

private lemma runDiff_cone_aux {k : ℕ} (j : Fin (k + 1)) (g : Lat k)
    (ps : List (LatEdge k)) (hnd : ps.Nodup)
    (ho : ∀ p ∈ ps, p.1 < p.2) :
    runDiff ps (coneField j (liveEdges j ps) (g - partialBase j (liveEdges j ps))) =
      runDiff (ps.filter fun p => p.1 ≠ j ∧ p.2 ≠ j) (bitInd {g}) := by
  induction ps with
  | nil =>
    have hs : liveEdges j [] = ∅ := by
      ext i
      simp [liveEdges]
    rw [hs]
    simp [partialBase, coneField_empty, runDiff]
  | cons p ps ih =>
    obtain ⟨hn, hnd⟩ := List.nodup_cons.mp hnd
    have htail := ih hnd (fun q hq => ho q (by simp [hq]))
    by_cases hp : p.1 ≠ j ∧ p.2 ≠ j
    · have hf : ((p :: ps).filter fun q => q.1 ≠ j ∧ q.2 ≠ j) =
          p :: (ps.filter fun q => q.1 ≠ j ∧ q.2 ≠ j) := by
        simp [hp.1, hp.2]
      rw [liveEdges_skip j p ps hp, hf, runDiff_cons, runDiff_cons,
        runDiff_comm, htail, runDiff_comm]
    · obtain ⟨i, rfl⟩ := exists_coneEdge j p (ho p (by simp)) hp
      have hi : i ∉ liveEdges j ps := by
        simpa [liveEdges] using hn
      have hf : ((coneEdge j i :: ps).filter fun q => q.1 ≠ j ∧ q.2 ≠ j) =
          (ps.filter fun q => q.1 ≠ j ∧ q.2 ≠ j) := by
        rcases coneEdge_touch j i with h | h <;> simp [h]
      have hb : g - partialBase j (insert i (liveEdges j ps)) +
          vertexVec (min j i.1) = g - partialBase j (liveEdges j ps) := by
        rw [partialBase, Finset.sum_insert hi]
        unfold partialBase
        funext r
        simp only [Pi.add_apply, Pi.sub_apply]
        omega
      rw [liveEdges_cons, hf, runDiff_cons, coneField_step j _ i hi, hb]
      exact htail

private lemma latConvD_cone {k : ℕ} (j : Fin (k + 1)) (g : Lat k) :
    latConvD k (coneField j Finset.univ (g - coneBase j)) =
      latConvDj k j (bitInd {g}) := by
  have h := runDiff_cone_aux j g (orderedPairs k) (ordered_nodup k)
    (fun p hp => (ordered_mem p).mp hp)
  rw [liveEdges_all, partialBase_all] at h
  exact h

private lemma coneGood_height {k : ℕ} {j : Fin (k + 1)}
    {s : Finset (ConeIx j)} {x : Lat k} (hx : coneGood j s x) :
    0 ≤ coneHeight x := by
  obtain ⟨m, hm, hb⟩ := hx
  rw [← hm]
  have hn : ∀ i, 0 ≤ m i := fun i => (hb i).1
  exact (Finset.sum_nonneg (fun i _ => hn i)).trans (cone_estimates j m hn).1

private lemma coneField_below {k : ℕ} (j : Fin (k + 1))
    (s : Finset (ConeIx j)) (z x : Lat k) (hx : coneHeight x < coneHeight z) :
    coneField j s z x = 0 := by
  classical
  have hn : ¬coneGood j s (x - z) := by
    intro h
    have hh := coneGood_height h
    rw [height_sub] at hh
    omega
  simp [coneField, hn]

private lemma bitInd_bounded {k : ℕ} (F : Finset (Lat k)) (hF : F.Nonempty) :
    heightBounded (bitInd F) := by
  obtain ⟨x, _, hx⟩ := Finset.exists_min_image F coneHeight hF
  refine ⟨coneHeight x, fun y hy => ?_⟩
  have hn : y ∉ F := fun h => (not_le_of_gt hy) (hx y h)
  simp [bitInd, hn]

private lemma coneFields_bounded {k : ℕ}
    (A : Finset (Lat k × Fin (k + 1))) :
    heightBounded (fun x =>
      ∑ a ∈ A, coneField a.2 Finset.univ (a.1 - coneBase a.2) x) := by
  by_cases hA : A.Nonempty
  · obtain ⟨a, _, ha⟩ := Finset.exists_min_image A
      (fun a => coneHeight (a.1 - coneBase a.2)) hA
    refine ⟨coneHeight (a.1 - coneBase a.2), fun x hx => ?_⟩
    apply Finset.sum_eq_zero
    intro b hb
    exact coneField_below _ _ _ _ (lt_of_lt_of_le hx (ha b hb))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    exact ⟨0, by simp⟩

private lemma invertD_expansion {k : ℕ}
    (F : Finset (Lat k)) (hFne : F.Nonempty)
    (A : Finset (Lat k × Fin (k + 1)))
    (heq : latConvD k (bitInd F) =
      fun x => ∑ a ∈ A, latConvDj k a.2 (bitInd {a.1}) x) :
    bitInd F = fun x =>
      ∑ a ∈ A, coneField a.2 Finset.univ (a.1 - coneBase a.2) x := by
  apply runDiff_injective_bounded (orderedPairs k)
    (fun p hp => (ordered_mem p).mp hp)
    (bitInd_bounded F hFne) (coneFields_bounded A)
  rw [runDiff_sum]
  change latConvD k (bitInd F) =
    fun x => ∑ a ∈ A,
      latConvD k (coneField a.2 Finset.univ (a.1 - coneBase a.2)) x
  rw [heq]
  funext x
  apply Finset.sum_congr rfl
  intro a _
  rw [latConvD_cone]

private lemma bit_one_ne_zero : (1 : Bit) ≠ 0 := by
  decide

private lemma coneField_cube {k M : ℕ} (j : Fin (k + 1)) (z : Lat k)
    (m : ConeIx j → Fin (M + 1)) :
    coneField j Finset.univ z
      (z + coneSum j (fun i => ((m i).1 : ℤ))) = 1 := by
  classical
  have hg : coneGood j Finset.univ
      (z + coneSum j (fun i => ((m i).1 : ℤ)) - z) := by
    rw [add_sub_cancel_left]
    refine ⟨fun i => ((m i).1 : ℤ), rfl, ?_⟩
    intro i
    simp
  exact if_pos hg

private lemma overlapping_cones_bound {k M : ℕ}
    (a b : Lat k × Fin (k + 1))
    (hmin : coneHeight (a.1 - coneBase a.2) ≤
      coneHeight (b.1 - coneBase b.2))
    (m : ConeIx a.2 → Fin (M + 1))
    (hgood : coneGood b.2 Finset.univ
      (a.1 - coneBase a.2 + coneSum a.2 (fun i => ((m i).1 : ℤ)) -
        (b.1 - coneBase b.2))) :
    latSupNorm (a.1 - b.1) ≤ 2 * k + (k ^ 2 + k) * M := by
  let d := coneSum a.2 (fun i => ((m i).1 : ℤ))
  obtain ⟨hd, hdr⟩ := cube_estimates a.2 m
  change coneHeight d ≤ ((k ^ 2 * M : ℕ) : ℤ) at hd
  change ∀ r : Fin k, |d r| ≤ ((k * M : ℕ) : ℤ) at hdr
  obtain ⟨n, hn, hnb⟩ := hgood
  change coneSum b.2 n = a.1 - coneBase a.2 + d - (b.1 - coneBase b.2) at hn
  have hn0 : ∀ i, 0 ≤ n i := fun i => (hnb i).1
  obtain ⟨hnl, _, hnr⟩ := cone_estimates b.2 n hn0
  have hs : (∑ i, n i) ≤ ((k ^ 2 * M : ℕ) : ℤ) := by
    rw [hn, height_sub, height_add] at hnl
    omega
  unfold latSupNorm
  apply Finset.sup_le
  intro r _
  have ha := abs_le.mp (base_bounds a.2 r)
  have hb := abs_le.mp (base_bounds b.2 r)
  have hc := abs_le.mp (hdr r)
  have he := abs_le.mp ((hnr r).trans hs)
  have hv := congrFun hn r
  simp only [Pi.sub_apply, Pi.add_apply] at hv
  rw [Pi.sub_apply, add_mul]
  omega

private lemma other_cone_zero {k M : ℕ}
    (a b : Lat k × Fin (k + 1))
    (hmin : coneHeight (a.1 - coneBase a.2) ≤
      coneHeight (b.1 - coneBase b.2))
    (hsep : 2 * k + (k ^ 2 + k) * M < latSupNorm (a.1 - b.1))
    (m : ConeIx a.2 → Fin (M + 1)) :
    coneField b.2 Finset.univ (b.1 - coneBase b.2)
      (a.1 - coneBase a.2 + coneSum a.2 (fun i => ((m i).1 : ℤ))) = 0 := by
  classical
  apply if_neg
  intro hg
  exact (not_le_of_gt hsep) (overlapping_cones_bound a b hmin m hg)

/-- Key formal-series inversion and cube-extraction lemma (Section 5.1, eq. (5.2)):
suppose `F ⊆ ℤ^k` is nonempty finite and `D * 1_F = ∑_{(g, j) ∈ A} δ_g * D_j` in `𝔽₂[ℤ^k]`,
where distinct centers `(g, j) ≠ (g', j')` in `A` satisfy `latSupNorm (g - g') > H`
with `H = 2k + (k^2 + k) * M`.
Then `A` is nonempty, and for a vertex `z = g₀ - b_{j₀}` of minimal `coneHeight` among `A`,
all `(M + 1)^k` lattice points `z + ∑_{l ≠ j₀} m_l • v_{j₀, l}` (`0 ≤ m_l ≤ M`) lie in `F`. -/
theorem invertD_cube_subset {k M : ℕ} (hk : 2 ≤ k)
    (F : Finset (Lat k)) (hFne : F.Nonempty)
    (A : Finset (Lat k × Fin (k + 1)))
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 2 * k + (k ^ 2 + k) * M < latSupNorm (a.1 - b.1))
    (heq : latConvD k (bitInd F) =
      fun x => ∑ a ∈ A, latConvDj k a.2 (bitInd {a.1}) x) :
    ∃ (j₀ : Fin (k + 1)) (z : Lat k),
      ∀ m : {l : Fin (k + 1) // l ≠ j₀} → Fin (M + 1),
        z + ∑ l : {l : Fin (k + 1) // l ≠ j₀}, ((m l).1 : ℤ) • coneStep j₀ l.1 ∈ F := by
  classical
  have hexp := invertD_expansion F hFne A heq
  have hA : A.Nonempty := by
    by_contra hn
    obtain ⟨x, hx⟩ := hFne
    have h := congrFun hexp x
    rw [Finset.not_nonempty_iff_eq_empty.mp hn] at h
    simp only [bitInd, if_pos hx, Finset.sum_empty] at h
    exact bit_one_ne_zero h
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image A
    (fun a => coneHeight (a.1 - coneBase a.2)) hA
  refine ⟨a.2, a.1 - coneBase a.2, ?_⟩
  intro m
  let x := a.1 - coneBase a.2 + coneSum a.2 (fun i => ((m i).1 : ℤ))
  change x ∈ F
  have hone : bitInd F x = 1 := by
    rw [hexp]
    change (∑ b ∈ A, coneField b.2 Finset.univ (b.1 - coneBase b.2) x) = 1
    rw [Finset.sum_eq_single a]
    · exact coneField_cube a.2 (a.1 - coneBase a.2) m
    · intro b hb hba
      exact other_cone_zero a b (hmin b hb) (hsep a ha b hb (Ne.symm hba)) m
    · exact fun h => (h ha).elim
  by_contra hn
  have hz : bitInd F x = 0 := by simp [bitInd, hn]
  exact bit_one_ne_zero (hone.symm.trans hz)

private lemma projection_card_bound {k B : ℕ}
    (C : Finset (Lat k)) (z : Lat k) (i : Fin k)
    (hc : ∀ x ∈ C, ∀ r : Fin k, |(x - z) r| ≤ (B : ℤ)) :
    (C.image (dropCoord i)).card ≤ (2 * B + 1) ^ (k - 1) := by
  classical
  let P := C.image (dropCoord i)
  have hzero : ∀ y : ↥P, y.1 i = 0 := by
    intro y
    obtain ⟨x, _, he⟩ := Finset.mem_image.mp y.property
    rw [← he]
    simp [dropCoord]
  have hb : ∀ y : ↥P, ∀ r : {r : Fin k // r ≠ i},
      -(B : ℤ) ≤ y.1 r.1 - z r.1 ∧ y.1 r.1 - z r.1 ≤ (B : ℤ) := by
    intro y r
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp y.property
    rw [← he]
    simpa only [dropCoord, if_neg r.property, Pi.sub_apply] using
      abs_le.mp (hc x hx r.1)
  let enc : ↥P → ({r : Fin k // r ≠ i} → Fin (2 * B + 1)) :=
    fun y r => ⟨(y.1 r.1 - z r.1 + (B : ℤ)).toNat, by
      have h := hb y r
      omega⟩
  have hinj : Function.Injective enc := by
    intro y w h
    apply Subtype.ext
    funext r
    by_cases hr : r = i
    · subst r
      rw [hzero y, hzero w]
    · have he := congrArg Fin.val (congrFun h ⟨r, hr⟩)
      change (y.1 r - z r + (B : ℤ)).toNat =
        (w.1 r - z r + (B : ℤ)).toNat at he
      have hy : -(B : ℤ) ≤ y.1 r - z r := (hb y ⟨r, hr⟩).1
      have hw : -(B : ℤ) ≤ w.1 r - z r := (hb w ⟨r, hr⟩).1
      omega
  calc
    _ = Fintype.card ↥P := (Fintype.card_coe P).symm
    _ ≤ Fintype.card ({r : Fin k // r ≠ i} → Fin (2 * B + 1)) :=
      Fintype.card_le_of_injective enc hinj
    _ = (2 * B + 1) ^ (k - 1) := by
      rw [Fintype.card_fun, Fintype.card_fin, card_except]

private lemma cube_map_injective {k M : ℕ} (j : Fin (k + 1)) (z : Lat k) :
    Function.Injective (fun m : ConeIx j → Fin (M + 1) =>
      z + coneSum j (fun i => ((m i).1 : ℤ))) := by
  intro m n h
  have he : coneSum j (fun i => ((m i).1 : ℤ)) =
      coneSum j (fun i => ((n i).1 : ℤ)) := add_left_cancel h
  have he' : (fun i => ((m i).1 : ℤ)) = (fun i => ((n i).1 : ℤ)) :=
    coneStep_linear_indep j he
  funext i
  apply Fin.ext
  have hi := congrFun he' i
  change ((m i).1 : ℤ) = ((n i).1 : ℤ) at hi
  omega

/-- No-active-union theorem for thin-projection sets (Section 5.1, Theorem 5.2):
if `S ⊆ ℤ^k` satisfies `ThinProj k R S` (`k ≥ 2`, `R ≥ 1`) and `F ⊆ S` is nonempty finite,
then `D * 1_F` cannot equal `∑_{(g, j) ∈ A} δ_g * D_j` for any `H`-separated active set `A`
with `M = 1 + k * R * (2 * k + 1)^(k - 1)` and `H = 2k + (k^2 + k) * M`. -/
theorem no_active_union_in_thinProj {k R : ℕ} (hk : 2 ≤ k) (hR : 1 ≤ R)
    {S : Set (Lat k)} (hS : ThinProj k R S)
    (F : Finset (Lat k)) (hFS : (↑F : Set (Lat k)) ⊆ S) (hFne : F.Nonempty)
    (A : Finset (Lat k × Fin (k + 1))) :
    let M := 1 + k * R * (2 * k + 1) ^ (k - 1)
    let H := 2 * k + (k ^ 2 + k) * M
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → H < latSupNorm (a.1 - b.1)) →
    latConvD k (bitInd F) ≠
      fun x => ∑ a ∈ A, latConvDj k a.2 (bitInd {a.1}) x := by
  classical
  intro M H hsep heq
  obtain ⟨j, z, hc⟩ := invertD_cube_subset (M := M) hk F hFne A hsep heq
  let c : (ConeIx j → Fin (M + 1)) → Lat k :=
    fun m => z + coneSum j (fun i => ((m i).1 : ℤ))
  let C : Finset (Lat k) := Finset.univ.image c
  have hinj : Function.Injective c := cube_map_injective j z
  have hcard : C.card = (M + 1) ^ k := by
    unfold C
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, card_coneIx]
  have hsub : (↑C : Set (Lat k)) ⊆ S := by
    intro x hx
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx
    exact hFS (hc m)
  have hbound : ∀ x ∈ C, ∀ r : Fin k, |(x - z) r| ≤ ((k * M : ℕ) : ℤ) := by
    intro x hx r
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx
    change |(z + coneSum j (fun i => ((m i).1 : ℤ)) - z) r| ≤ _
    rw [add_sub_cancel_left]
    exact (cube_estimates j m).2 r
  have hproj : ∀ i : Fin k,
      (C.image (dropCoord i)).card ≤ (2 * k * M + 1) ^ (k - 1) := by
    intro i
    rw [mul_assoc 2 k M]
    exact projection_card_bound C z i hbound
  have hthin := hS C hsub
  have hlarge : R * k * (2 * k * M + 1) ^ (k - 1) < (M + 1) ^ k :=
    cube_beats_thinProj hk hR
  apply (not_le_of_gt hlarge)
  calc
    (M + 1) ^ k = C.card := hcard.symm
    _ ≤ R * ∑ i : Fin k, (C.image (dropCoord i)).card := hthin
    _ ≤ R * ∑ _i : Fin k, (2 * k * M + 1) ^ (k - 1) := by
      apply Nat.mul_le_mul_left
      exact Finset.sum_le_sum (fun i _ => hproj i)
    _ = R * k * (2 * k * M + 1) ^ (k - 1) := by
      simp [Finset.sum_const, mul_assoc]

end SimplexParity
end
