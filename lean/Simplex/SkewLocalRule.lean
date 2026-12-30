-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.MaskLocalRule
public import Simplex.ThinProj
public import Simplex.InvertD
public import Simplex.Vandermonde
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory Finset BigOperators
namespace SimplexParity.SkewLocalRule

abbrev SSMark (k : ℕ) := Fin (4 * (k + 1))

def ssLocal {k : ℕ} (T : Finset (Lat k))
    (L : (T → SSMark k) → Bit)
    (m : Lat k → SSMark k) : BinField k :=
  fun g => L (fun t : T => m (g + t.1))

def ssTest {k : ℕ} (B : ℕ)
    (T : Finset (Lat k)) (L : (T → SSMark k) → Bit)
    (f : BinField k → ℝ) (r : ℝ) : Prop :=
  Measurable f ∧
  ∃ (S : Set (Lat k)) (F : Finset (Lat k))
    (H : (F → SSMark k) → ℝ),
    ThinProj k B S ∧ (↑F : Set (Lat k)) ⊆ S ∧
    (∀ m : Lat k → SSMark k,
      f (ssLocal T L m) = H (fun g : F => m g.1)) ∧
    (Fintype.card (F → SSMark k) : ℝ)⁻¹ *
      (∑ p : F → SSMark k, H p) = r

open scoped Classical

private abbrev slEdge (k : ℕ) := Fin (k + 1) × Fin (k + 1)

private abbrev slLabel (k : ℕ) := Bool × Fin (k + 1)

private def slHeight (k R : ℕ) : ℕ :=
  2 * k + (k ^ 2 + k) * (1 + k * R * (2 * k + 1) ^ (k - 1))

private def slOmit {k : ℕ} (j : Fin (k + 1)) : List (slEdge k) :=
  (orderedPairs k).filter fun p => p.1 ≠ j ∧ p.2 ≠ j

private def slStep {k : ℕ} (p : slEdge k) (f : BinField k) : BinField k :=
  fun x => f (x + vertexVec p.1) + f (x + vertexVec p.2)

private def slRun {k : ℕ} (ps : List (slEdge k)) (f : BinField k) : BinField k :=
  ps.foldl (fun h p => slStep p h) f

private def slBack {k : ℕ} (ps : List (slEdge k)) (f : BinField k) : BinField k :=
  ps.foldl (fun h p => latDiffStep p h) f

private def slFoot {k : ℕ} : List (slEdge k) → Finset (Lat k)
  | [] => {0}
  | p :: ps => (slFoot ps).biUnion fun t =>
      {t + vertexVec p.1, t + vertexVec p.2}

private lemma slRun_window {k : ℕ} (ps : List (slEdge k))
    (f b : BinField k) (x y : Lat k)
    (h : ∀ t ∈ slFoot ps, f (x + t) = b (y + t)) :
    slRun ps f x = slRun ps b y := by
  induction ps generalizing f b with
  | nil =>
    simpa [slRun] using h 0 (by simp [slFoot])
  | cons p ps ih =>
    change slRun ps (slStep p f) x = slRun ps (slStep p b) y
    apply ih
    intro t ht
    have h₁ := h (t + vertexVec p.1)
      (Finset.mem_biUnion.mpr ⟨t, ht, by simp⟩)
    have h₂ := h (t + vertexVec p.2)
      (Finset.mem_biUnion.mpr ⟨t, ht, by simp⟩)
    simp only [slStep, add_assoc, h₁, h₂]

private lemma slRun_add {k : ℕ} (ps : List (slEdge k))
    (f b : BinField k) (x : Lat k) :
    slRun ps (f + b) x = slRun ps f x + slRun ps b x := by
  induction ps generalizing f b with
  | nil => rfl
  | cons p ps ih =>
    change slRun ps (slStep p (f + b)) x =
      slRun ps (slStep p f) x + slRun ps (slStep p b) x
    have he : slStep p (f + b) = slStep p f + slStep p b := by
      funext z
      simp only [slStep, Pi.add_apply]
      abel
    rw [he, ih]

private lemma slRun_sum {k : ℕ} {α : Type}
    (ps : List (slEdge k)) (s : Finset α)
    (f : α → BinField k) (x : Lat k) :
    slRun ps (fun z => ∑ a ∈ s, f a z) x =
      ∑ a ∈ s, slRun ps (f a) x := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    change slRun ps (slStep p (fun z => ∑ a ∈ s, f a z)) x =
      ∑ a ∈ s, slRun ps (slStep p (f a)) x
    have he : slStep p (fun z => ∑ a ∈ s, f a z) =
        (fun z => ∑ a ∈ s, slStep p (f a) z) := by
      funext z
      simp only [slStep, Finset.sum_add_distrib]
    rw [he]
    exact ih (fun a => slStep p (f a))

private lemma slRun_zero {k : ℕ} (ps : List (slEdge k)) (x : Lat k) :
    slRun ps (fun _ => 0) x = 0 := by
  simpa using slRun_sum ps (∅ : Finset Unit) (fun _ _ => 0) x

private lemma slRun_mul {k : ℕ} (ps : List (slEdge k))
    (f : BinField k) (a : Bit) (x : Lat k) :
    slRun ps (fun z => f z * a) x = slRun ps f x * a := by
  rcases Bit.eq_zero_or_one a with rfl | rfl
  · simpa using slRun_zero ps x
  · simp

private lemma slBack_sum {k : ℕ} {α : Type}
    (ps : List (slEdge k)) (s : Finset α)
    (f : α → BinField k) :
    slBack ps (fun z => ∑ a ∈ s, f a z) =
      fun z => ∑ a ∈ s, slBack ps (f a) z := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    change slBack ps (latDiffStep p (fun z => ∑ a ∈ s, f a z)) =
      fun z => ∑ a ∈ s, slBack ps (latDiffStep p (f a)) z
    have he : latDiffStep p (fun z => ∑ a ∈ s, f a z) =
        (fun z => ∑ a ∈ s, latDiffStep p (f a) z) := by
      funext z
      simp only [latDiffStep, Finset.sum_add_distrib]
    rw [he]
    exact ih (fun a => latDiffStep p (f a))

private lemma slRun_reflect {k : ℕ} (ps : List (slEdge k))
    (f b : BinField k) (t : Lat k)
    (h : ∀ z, f z = b (t - z)) (x : Lat k) :
    slRun ps f x = slBack ps b (t - x) := by
  induction ps generalizing f b with
  | nil => exact h x
  | cons p ps ih =>
    change slRun ps (slStep p f) x =
      slBack ps (latDiffStep p b) (t - x)
    apply ih
    intro z
    simp only [slStep, latDiffStep, h, sub_add_eq_sub_sub]

private lemma slRun_delta {k : ℕ} (ps : List (slEdge k)) (g x : Lat k) :
    slRun ps (bitInd {x}) g = slBack ps (bitInd {g}) x := by
  have h : ∀ z : Lat k, bitInd {x} z = bitInd {g} (x + g - z) := by
    intro z
    have he : x + g - z = g ↔ z = x := by
      rw [sub_eq_iff_eq_add, add_comm g z, add_left_inj, eq_comm]
    simp only [bitInd, Finset.mem_singleton, he]
  simpa using slRun_reflect ps (bitInd {x}) (bitInd {g}) (x + g) h g

private def slEval {k : ℕ} (E : Finset (Lat k)) (f : BinField k) : Bit :=
  ∑ g ∈ E, slRun (orderedPairs k) f g

private lemma slEval_add {k : ℕ} (E : Finset (Lat k))
    (f b : BinField k) :
    slEval E (f + b) = slEval E f + slEval E b := by
  simp only [slEval, slRun_add, Finset.sum_add_distrib]

private lemma slEval_sum {k : ℕ} {α : Type} (E : Finset (Lat k))
    (s : Finset α) (f : α → BinField k) :
    slEval E (fun z => ∑ a ∈ s, f a z) = ∑ a ∈ s, slEval E (f a) := by
  simp only [slEval, slRun_sum]
  exact Finset.sum_comm

private lemma slEval_mul {k : ℕ} (E : Finset (Lat k))
    (f : BinField k) (a : Bit) :
    slEval E (fun z => f z * a) = slEval E f * a := by
  simp only [slEval, slRun_mul, Finset.sum_mul]

private lemma slEval_delta {k : ℕ} (E : Finset (Lat k)) (x : Lat k) :
    slEval E (bitInd {x}) = latConvD k (bitInd E) x := by
  have he : bitInd E = fun z => ∑ g ∈ E, bitInd {g} z := by
    funext z
    simp [bitInd]
  change (∑ g ∈ E, slRun (orderedPairs k) (bitInd {x}) g) =
    slBack (orderedPairs k) (bitInd E) x
  rw [he, slBack_sum]
  exact Finset.sum_congr rfl (fun g _ => slRun_delta _ g x)

private def slPivot {k : ℕ} (j : Fin (k + 1)) : Lat k :=
  if h : ∃ x : Lat k, slRun (slOmit j) (bitInd {x}) 0 = 1 then
    Classical.choose h
  else 0

private lemma slRun_of_no_delta {k : ℕ} (ps : List (slEdge k))
    (h : ¬ ∃ x : Lat k, slRun ps (bitInd {x}) 0 = 1)
    (f : BinField k) :
    slRun ps f 0 = 0 := by
  let s := slFoot ps
  have he : slRun ps f 0 =
      slRun ps (fun z => ∑ x ∈ s, bitInd {x} z * f x) 0 := by
    apply slRun_window
    intro t ht
    have ht' : t ∈ s := ht
    simp [bitInd, ht']
  rw [he, slRun_sum]
  apply Finset.sum_eq_zero
  intro x _
  rw [slRun_mul]
  rcases Bit.eq_zero_or_one (slRun ps (bitInd {x}) 0) with hx | hx
  · rw [hx, zero_mul]
  · exact (h ⟨x, hx⟩).elim

private lemma slReset {k : ℕ} (j : Fin (k + 1)) (f : BinField k) :
    slRun (slOmit j)
      (fun z => f z + bitInd {slPivot j} z * slRun (slOmit j) f 0) 0 = 0 := by
  change slRun (slOmit j)
    (f + (fun z => bitInd {slPivot j} z * slRun (slOmit j) f 0)) 0 = 0
  rw [slRun_add, slRun_mul]
  by_cases h : ∃ x : Lat k, slRun (slOmit j) (bitInd {x}) 0 = 1
  · have hp : slRun (slOmit j) (bitInd {slPivot j}) 0 = 1 := by
      unfold slPivot
      rw [dif_pos h]
      exact Classical.choose_spec h
    rw [hp, one_mul, Bit.add_self]
  · rw [slRun_of_no_delta _ h f, mul_zero, add_zero]

private def slBall (k H : ℕ) : Finset (Lat k) :=
  Fintype.piFinset fun _ : Fin k => Finset.Icc (-(H : ℤ)) (H : ℤ)

private lemma slBall_mem {k H : ℕ} (x : Lat k) (h : latSupNorm x ≤ H) :
    x ∈ slBall k H := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi : (x i).natAbs ≤ H :=
    le_trans (Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ i)) h
  rw [Finset.mem_Icc]
  omega

private def slConflict (k R : ℕ) : Finset (Lat k) :=
  Finset.univ.biUnion fun i : Fin (k + 1) =>
    Finset.univ.biUnion fun j : Fin (k + 1) =>
      (slBall k (slHeight k R)).image fun t => t + slPivot i - slPivot j

private def slCenter {k : ℕ} (d : Lat k → slLabel k) (x : Lat k) : Lat k :=
  x - slPivot (d x).2

private def slGood {k : ℕ} (R : ℕ) (d : Lat k → slLabel k) (x : Lat k) : Prop :=
  (d x).1 = true ∧
    ∀ t ∈ slConflict k R, t ≠ 0 → (d (x + t)).1 = false

private lemma slSeparated {k R : ℕ} {d : Lat k → slLabel k} {x y : Lat k}
    (hx : slGood R d x) (hy : slGood R d y) (hne : x ≠ y) :
    slHeight k R < latSupNorm (slCenter d x - slCenter d y) := by
  by_contra! h
  have ht : x - y ∈ slConflict k R := by
    refine Finset.mem_biUnion.mpr ⟨(d x).2, Finset.mem_univ _, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨(d y).2, Finset.mem_univ _, ?_⟩
    refine Finset.mem_image.mpr ⟨slCenter d x - slCenter d y,
      slBall_mem _ h, ?_⟩
    unfold slCenter
    abel
  have hh := hy.2 (x - y) ht (sub_ne_zero.mpr hne)
  rw [show y + (x - y) = x by abel, hx.1] at hh
  contradiction

private def slMask {k : ℕ} (R : ℕ) (d : Lat k → slLabel k)
    (b : BinField k) : BinField k :=
  fun x => b x +
    if slGood R d x then
      slRun (slOmit (d x).2) b (slCenter d x)
    else 0

private lemma slMask_add {k : ℕ} (R : ℕ) (d : Lat k → slLabel k)
    (b c : BinField k) :
    slMask R d (b + c) = slMask R d b + slMask R d c := by
  funext x
  by_cases h : slGood R d x
  · simp only [slMask, Pi.add_apply, if_pos h, slRun_add]
    abel
  · simp [slMask, h]

private def slSingle {k : ℕ} (j : Fin (k + 1)) : Lat k → slLabel k :=
  fun x => (decide (x = slPivot j), j)

private lemma slSingle_good {k : ℕ} (R : ℕ) (j : Fin (k + 1)) (x : Lat k) :
    slGood R (slSingle j) x ↔ x = slPivot j := by
  constructor
  · intro h
    simpa [slSingle] using h.1
  · intro hx
    subst x
    constructor
    · simp [slSingle]
    · intro t _ ht
      have hn : slPivot j + t ≠ slPivot j := by
        intro he
        exact ht (add_left_cancel (show slPivot j + t = slPivot j + 0 by
          simpa using he))
      simp [slSingle, hn]

private lemma slSingle_reset {k : ℕ} (R : ℕ) (j : Fin (k + 1)) (b : BinField k) :
    slRun (slOmit j) (slMask R (slSingle j) b) 0 = 0 := by
  have he : slMask R (slSingle j) b =
      (fun z => b z + bitInd {slPivot j} z * slRun (slOmit j) b 0) := by
    funext z
    by_cases hz : z = slPivot j
    · subst z
      simp [slMask, slSingle_good, slCenter, slSingle, bitInd]
    · simp [slMask, slSingle_good, hz, bitInd]
  rw [he]
  exact slReset j b

private def slInner (k R : ℕ) : Finset (Lat k) :=
  insert 0 (slConflict k R ∪
    Finset.univ.biUnion fun j : Fin (k + 1) =>
      (slFoot (slOmit j)).image fun t => t - slPivot j)

private def slOuter (k : ℕ) : Finset (Lat k) :=
  slFoot (orderedPairs k) ∪
    Finset.univ.biUnion fun j : Fin (k + 1) => slFoot (slOmit j)

private def slT (k R : ℕ) : Finset (Lat k) :=
  (slOuter k).biUnion fun t => (slInner k R).image fun s => t + s

private lemma slOuter_full (k : ℕ) :
    slFoot (orderedPairs k) ⊆ slOuter k := by
  intro t ht
  exact Finset.mem_union.mpr (Or.inl ht)

private lemma slOuter_omit {k : ℕ} (j : Fin (k + 1)) :
    slFoot (slOmit j) ⊆ slOuter k := by
  intro t ht
  exact Finset.mem_union.mpr (Or.inr
    (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ht⟩))

private lemma slMask_window {k R : ℕ}
    (d e : Lat k → slLabel k) (b c : BinField k) (x y : Lat k)
    (h : ∀ t ∈ slInner k R, d (x + t) = e (y + t) ∧ b (x + t) = c (y + t)) :
    slMask R d b x = slMask R e c y := by
  have h₀ := h 0 (by simp [slInner])
  simp only [add_zero] at h₀
  have hg : slGood R d x ↔ slGood R e y := by
    have hc : ∀ t ∈ slConflict k R, d (x + t) = e (y + t) := by
      intro t ht
      exact (h t (Finset.mem_insert.mpr (Or.inr
        (Finset.mem_union.mpr (Or.inl ht))))).1
    constructor
    · intro ha
      refine ⟨by rw [← h₀.1]; exact ha.1, ?_⟩
      intro t ht hn
      rw [← hc t ht]
      exact ha.2 t ht hn
    · intro ha
      refine ⟨by rw [h₀.1]; exact ha.1, ?_⟩
      intro t ht hn
      rw [hc t ht]
      exact ha.2 t ht hn
  have hr : slRun (slOmit (d x).2) b (slCenter d x) =
      slRun (slOmit (e y).2) c (slCenter e y) := by
    unfold slCenter
    rw [h₀.1]
    apply slRun_window
    intro t ht
    have hm : t - slPivot (e y).2 ∈ slInner k R := by
      refine Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr ?_)))
      refine Finset.mem_biUnion.mpr ⟨(e y).2, Finset.mem_univ _, ?_⟩
      exact Finset.mem_image.mpr ⟨t, ht, rfl⟩
    have hb := (h _ hm).2
    rw [show x - slPivot (e y).2 + t = x + (t - slPivot (e y).2) by abel,
      show y - slPivot (e y).2 + t = y + (t - slPivot (e y).2) by abel]
    exact hb
  unfold slMask
  rw [h₀.2, hr]
  by_cases ha : slGood R d x
  · rw [if_pos ha, if_pos (hg.mp ha)]
  · rw [if_neg ha, if_neg (mt hg.mpr ha)]

private lemma slWindow {k R : ℕ} (ps : List (slEdge k))
    (hp : slFoot ps ⊆ slOuter k)
    (d e : Lat k → slLabel k) (b c : BinField k) (x y : Lat k)
    (h : ∀ t ∈ slT k R, d (x + t) = e (y + t) ∧ b (x + t) = c (y + t)) :
    slRun ps (slMask R d b) x = slRun ps (slMask R e c) y := by
  apply slRun_window
  intro t ht
  apply slMask_window
  intro s hs
  have hm : t + s ∈ slT k R :=
    Finset.mem_biUnion.mpr ⟨t, hp ht, Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩
  simpa only [add_assoc] using h (t + s) hm

private lemma slBit_card : Fintype.card Bit = 2 := by
  let e : Bit ≃ ZMod 2 :=
    { toFun := Bit.val
      invFun := Bit.mk
      left_inv := by intro a; cases a; rfl
      right_inv := by intro a; rfl }
  rw [Fintype.card_congr e, ZMod.card]

private def slDecode (k : ℕ) : SSMark k ≃ slLabel k × Bit :=
  Fintype.equivOfCardEq (by
    simp only [SSMark, slLabel, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_bool, slBit_card]
    ring)

private def slPair {k : ℕ} (F : Finset (Lat k)) :
    (F → SSMark k) ≃ (F → slLabel k) × (F → Bit) where
  toFun p := (fun x => (slDecode k (p x)).1, fun x => (slDecode k (p x)).2)
  invFun q := fun x => (slDecode k).symm (q.1 x, q.2 x)
  left_inv p := by
    funext x
    simp
  right_inv q := by
    apply Prod.ext <;> funext x <;> simp

private def slExtend {k : ℕ} {α : Type} (a : α) (F : Finset (Lat k))
    (p : F → α) : Lat k → α :=
  fun x => if h : x ∈ F then p ⟨x, h⟩ else a

private def slLabels {k : ℕ} (F : Finset (Lat k))
    (p : F → slLabel k) : Lat k → slLabel k :=
  slExtend (false, 0) F p

private def slRaw {k : ℕ} (F : Finset (Lat k)) (p : F → Bit) : BinField k :=
  slExtend 0 F p

private lemma slRaw_add {k : ℕ} (F : Finset (Lat k)) (p q : F → Bit) :
    slRaw F (p + q) = slRaw F p + slRaw F q := by
  funext x
  by_cases h : x ∈ F <;> simp [slRaw, slExtend, h]

private def slOn {k : ℕ} (R : ℕ) (F : Finset (Lat k))
    (p : F → SSMark k) : BinField k :=
  slMask R (slLabels F ((slPair F) p).1) (slRaw F ((slPair F) p).2)

private def slGlobal {k : ℕ} (R : ℕ) (m : Lat k → SSMark k) : BinField k :=
  slMask R (fun x => (slDecode k (m x)).1) (fun x => (slDecode k (m x)).2)

private lemma slSplit {k : ℕ} (R : ℕ) (F : Finset (Lat k))
    (f : BinField k → ℝ) :
    (∑ p : F → SSMark k, f (slOn R F p)) =
      ∑ d : F → slLabel k, ∑ b : F → Bit,
        f (slMask R (slLabels F d) (slRaw F b)) := by
  calc
    _ = ∑ q : (F → slLabel k) × (F → Bit),
          f (slMask R (slLabels F q.1) (slRaw F q.2)) := by
      exact Fintype.sum_equiv (slPair F) _ _ (fun _ => rfl)
    _ = _ := Fintype.sum_prod_type _

private def slL (k R : ℕ) (p : slT k R → SSMark k) : Bit :=
  slRun (orderedPairs k) (slOn R (slT k R) p) 0

private def slVertexTest {k : ℕ} (R : ℕ) (j : Fin (k + 1))
    (p : slT k R → SSMark k) : ℝ :=
  bitSign (slRun (slOmit j) (slOn R (slT k R) p) 0)

private lemma slRead {k R : ℕ} (ps : List (slEdge k))
    (hp : slFoot ps ⊆ slOuter k)
    (m : Lat k → SSMark k) (g : Lat k) :
    slRun ps (slOn R (slT k R) (fun t => m (g + t.1))) 0 =
      slRun ps (slGlobal R m) g := by
  unfold slOn slGlobal
  apply slWindow ps hp
  intro t ht
  simp [slLabels, slRaw, slExtend, slPair, ht]

private lemma slLocal_eq {k R : ℕ} (m : Lat k → SSMark k) :
    ssLocal (slT k R) (slL k R) m =
      slRun (orderedPairs k) (slGlobal R m) := by
  funext g
  exact slRead (orderedPairs k) (slOuter_full k) m g

private lemma slRead_restrict {k R : ℕ} (ps : List (slEdge k))
    (hp : slFoot ps ⊆ slOuter k) (F : Finset (Lat k))
    (m : Lat k → SSMark k) (g : Lat k)
    (hF : ∀ t ∈ slT k R, g + t ∈ F) :
    slRun ps (slGlobal R m) g =
      slRun ps (slOn R F (fun x => m x.1)) g := by
  unfold slGlobal slOn
  apply slWindow ps hp
  intro t ht
  simp [slLabels, slRaw, slExtend, slPair, hF t ht]

private lemma slSign_flip (a : Bit) : bitSign (a + 1) = -bitSign a := by
  have h : (1 : Bit) ≠ 0 := by decide
  rcases Bit.eq_zero_or_one a with rfl | rfl
  · simp [bitSign, h]
  · rw [Bit.add_self]
    simp [bitSign, h]

private lemma slCancel {α : Type} [Fintype α] [AddCommGroup α]
    (f : α → Bit) (ha : ∀ x y, f (x + y) = f x + f y)
    (hn : ¬ ∀ x, f x = 0) :
    (∑ x, bitSign (f x)) = 0 := by
  obtain ⟨y, hy⟩ := not_forall.mp hn
  have hy' : f y = 1 := (Bit.eq_zero_or_one (f y)).resolve_left hy
  have he : (∑ x, -bitSign (f x)) = ∑ x, bitSign (f x) := by
    apply Fintype.sum_equiv (Equiv.addRight y)
    intro x
    change -bitSign (f x) = bitSign (f (x + y))
    rw [ha, hy', slSign_flip]
  rw [Finset.sum_neg_distrib] at he
  linarith

private lemma slNonneg {α : Type} [Fintype α] [AddCommGroup α]
    (f : α → Bit) (ha : ∀ x y, f (x + y) = f x + f y) :
    0 ≤ ∑ x, bitSign (f x) := by
  by_cases h : ∀ x, f x = 0
  · simp [h, bitSign]
  · rw [slCancel f ha h]

private lemma slMask_delta {k R : ℕ} (F : Finset (Lat k))
    (d : Lat k → slLabel k) (hd : ∀ z, slGood R d z → z ∈ F)
    (x : Lat k) :
    slMask R d (bitInd {x}) =
      bitInd {x} + (fun z =>
        ∑ y ∈ F.filter (slGood R d),
          bitInd {y} z * latConvDj k (d y).2 (bitInd {slCenter d y}) x) := by
  funext z
  simp only [slMask, Pi.add_apply]
  congr 1
  by_cases hz : slGood R d z
  · rw [if_pos hz, Finset.sum_eq_single_of_mem z
      (Finset.mem_filter.mpr ⟨hd z hz, hz⟩)]
    · rw [slRun_delta]
      simp only [bitInd, Finset.mem_singleton, if_true, one_mul]
      rfl
    · intro y _ hy
      simp [bitInd, Ne.symm hy]
  · rw [if_neg hz]
    symm
    apply Finset.sum_eq_zero
    intro y hy
    have hne : z ≠ y := by
      intro he
      subst y
      exact hz (Finset.mem_filter.mp hy).2
    simp [bitInd, hne]

private lemma slThin_nontrivial {k R : ℕ} (hk : 2 ≤ k) (hR : 1 ≤ R)
    {S : Set (Lat k)} (hS : ThinProj k R S)
    (E : Finset (Lat k)) (hES : (↑E : Set (Lat k)) ⊆ S) (hE : E.Nonempty)
    (F : Finset (Lat k)) (hF : ∀ g ∈ E, ∀ t ∈ slT k R, g + t ∈ F)
    (p : F → slLabel k) :
    ¬ ∀ b : F → Bit, slEval E (slMask R (slLabels F p) (slRaw F b)) = 0 := by
  intro hall
  let d := slLabels F p
  let G := F.filter (slGood R d)
  let I := G.filter fun y => latConvD k (bitInd E) y = 1
  let a : Lat k → Lat k × Fin (k + 1) := fun y => (slCenter d y, (d y).2)
  have hd : ∀ z, slGood R d z → z ∈ F := by
    intro z hz
    by_contra hn
    have hh := hz.1
    simp [d, slLabels, slExtend, hn] at hh
  have hgood : ∀ y ∈ I, slGood R d y := by
    intro y hy
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
  have hsep : ∀ y ∈ I, ∀ z ∈ I, y ≠ z →
      slHeight k R < latSupNorm ((a y).1 - (a z).1) := by
    intro y hy z hz hne
    exact slSeparated (hgood y hy) (hgood z hz) hne
  have hinj : Set.InjOn a (↑I : Set (Lat k)) := by
    intro y hy z hz he
    by_contra hn
    have hs := hsep y hy z hz hn
    rw [he, sub_self] at hs
    simp [latSupNorm] at hs
  refine no_active_union_in_thinProj hk hR hS E hES hE (I.image a) ?_ ?_
  · intro u hu v hv huv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
    exact hsep y hy z hz (fun he => huv (congrArg a he))
  · funext x
    let b : F → Bit := fun z => bitInd {x} z.1
    have hw : slEval E (slMask R d (bitInd {x})) = 0 := by
      calc
        _ = slEval E (slMask R d (slRaw F b)) := by
          apply Finset.sum_congr rfl
          intro g hg
          apply slWindow (orderedPairs k) (slOuter_full k)
          intro t ht
          exact ⟨rfl, by simp [slRaw, slExtend, hF g hg t ht, b]⟩
        _ = 0 := hall b
    rw [slMask_delta F d hd x, slEval_add, slEval_delta, slEval_sum] at hw
    let c : Lat k → Bit := fun y =>
      latConvDj k (d y).2 (bitInd {slCenter d y}) x
    have he : (∑ y ∈ G, slEval E (fun z => bitInd {y} z * c y)) =
        ∑ y ∈ I, c y := by
      unfold I
      conv_rhs => rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      rw [slEval_mul, slEval_delta]
      rcases Bit.eq_zero_or_one (latConvD k (bitInd E) y) with hy | hy
      · have hn : (0 : Bit) ≠ 1 := by decide
        simp [hy, hn]
      · simp [hy]
    change latConvD k (bitInd E) x +
      (∑ y ∈ G, slEval E (fun z => bitInd {y} z * c y)) = 0 at hw
    rw [he] at hw
    rw [Finset.sum_image hinj]
    change latConvD k (bitInd E) x = ∑ y ∈ I, c y
    calc
      _ = latConvD k (bitInd E) x +
          ((∑ y ∈ I, c y) + (∑ y ∈ I, c y)) := by
        rw [Bit.add_self, add_zero]
      _ = _ := by rw [← add_assoc, hw, zero_add]

private lemma slThin_sum {k R : ℕ} (hk : 2 ≤ k) (hR : 1 ≤ R)
    {S : Set (Lat k)} (hS : ThinProj k R S)
    (E : Finset (Lat k)) (hES : (↑E : Set (Lat k)) ⊆ S) (hE : E.Nonempty)
    (F : Finset (Lat k)) (hF : ∀ g ∈ E, ∀ t ∈ slT k R, g + t ∈ F) :
    (∑ p : F → SSMark k, bitSign (slEval E (slOn R F p))) = 0 := by
  rw [slSplit R F (fun u => bitSign (slEval E u))]
  apply Finset.sum_eq_zero
  intro d _
  apply slCancel (fun b : F → Bit =>
    slEval E (slMask R (slLabels F d) (slRaw F b)))
  · intro b c
    rw [slRaw_add, slMask_add, slEval_add]
  · exact slThin_nontrivial hk hR hS E hES hE F hF d

private def slMean {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x, f x

private lemma slVertex_sum_pos {k : ℕ} (R : ℕ) (j : Fin (k + 1)) :
    0 < ∑ p : slT k R → SSMark k, slVertexTest R j p := by
  let T := slT k R
  unfold slVertexTest
  rw [slSplit R T (fun u => bitSign (slRun (slOmit j) u 0))]
  apply Finset.sum_pos'
  · intro d _
    apply slNonneg (fun b : T → Bit =>
      slRun (slOmit j) (slMask R (slLabels T d) (slRaw T b)) 0)
    intro b c
    rw [slRaw_add, slMask_add, slRun_add]
  · let d : T → slLabel k := fun x => slSingle j x.1
    refine ⟨d, Finset.mem_univ _, ?_⟩
    have hz : ∀ b : T → Bit,
        slRun (slOmit j) (slMask R (slLabels T d) (slRaw T b)) 0 = 0 := by
      intro b
      calc
        _ = slRun (slOmit j) (slMask R (slSingle j) (slRaw T b)) 0 := by
          apply slWindow (slOmit j) (slOuter_omit j)
          intro t ht
          have ht' : t ∈ T := ht
          simp [slLabels, slExtend, d, ht']
        _ = 0 := slSingle_reset R j _
    simp only [hz, bitSign, if_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos

private lemma slVertex_mean_pos {k : ℕ} (R : ℕ) (j : Fin (k + 1)) :
    0 < slMean (slVertexTest R j) := by
  unfold slMean
  apply mul_pos
  · exact inv_pos.mpr (by exact_mod_cast
      (Fintype.card_pos : 0 < Fintype.card (slT k R → SSMark k)))
  · exact slVertex_sum_pos R j

private def slEta (k R : ℕ) : ℝ :=
  ∏ j : Fin (k + 1), slMean (slVertexTest R j)

private lemma slEta_pos (k R : ℕ) : 0 < slEta k R := by
  exact Finset.prod_pos (fun j _ => slVertex_mean_pos R j)

private def slTrans {k : ℕ} (i : Fin k) : Lat k ≃ᵐ Lat k where
  toEquiv := Equiv.addRight (basisVec i)
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

private lemma slTrans_apply {k : ℕ} (i : Fin k) (x : Lat k) :
    slTrans i x = x + basisVec i := rfl

private lemma slTrans_comm {k : ℕ} (i j : Fin k) (x : Lat k) :
    slTrans i (slTrans j x) = slTrans j (slTrans i x) := by
  simp only [slTrans_apply]
  abel

private lemma slTrans_iter {k : ℕ} (i : Fin k) (n : ℕ) (x : Lat k) :
    (slTrans i)^[n] x = x + n • basisVec i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, slTrans_apply, succ_nsmul, add_assoc]

private lemma slTrans_pow {k : ℕ} (i : Fin k) (n : ℕ) (x : Lat k) :
    ((slTrans i : Equiv.Perm (Lat k)) ^ n) x = x + n • basisVec i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change slTrans i (x + n • basisVec i) = _
    rw [slTrans_apply, succ_nsmul, add_assoc]

private lemma slAct_nonneg {k : ℕ} (a : Fin k → ℕ) :
    actZ (@slTrans k) (fun i => (a i : ℤ)) 0 = fun i => (a i : ℤ) := by
  funext r
  have hf (l : List (Fin k)) (hl : l.Nodup) (x : Lat k) :
      (l.foldl (fun y i => ((slTrans i : Equiv.Perm (Lat k)) ^ (a i : ℤ)) y) x) r =
        x r + (if r ∈ l then (a r : ℤ) else 0) := by
    induction l generalizing x with
    | nil => simp
    | cons i l ih =>
      obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
      rw [List.foldl_cons, ih hl, zpow_natCast, slTrans_pow]
      by_cases he : r = i
      · subst r
        simp [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, basisVec, hi]
      · simp [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, basisVec, he]
  unfold actZ
  simpa using hf (List.finRange k) (List.nodup_finRange k) 0

private lemma slVertexOp {k : ℕ} (j : Fin (k + 1)) (f : BinField k) (x : Lat k) :
    vertexOp (@slTrans k) j f x = f (x + vertexVec j) := by
  cases j using Fin.cases with
  | zero => simp [vertexOp, vertexVec]
  | succ i => simp [vertexOp, vertexVec, slTrans_apply]

private lemma slFold {k : ℕ} (ps : List (slEdge k))
    (op : BinField k →+ BinField k) (f : BinField k) :
    (ps.foldl (fun h p =>
      (vertexOp (@slTrans k) p.1 - vertexOp (@slTrans k) p.2).comp h) op) f =
      slRun ps (op f) := by
  induction ps generalizing op with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons, ih]
    change slRun ps _ = slRun ps (slStep p (op f))
    apply congrArg (slRun ps)
    funext x
    change vertexOp (@slTrans k) p.1 (op f) x -
      vertexOp (@slTrans k) p.2 (op f) x = _
    rw [slVertexOp, slVertexOp, sub_eq_add_neg, Bit.neg_eq_self]
    rfl

private lemma slDiff {k : ℕ} (f : BinField k) :
    diffOp (@slTrans k) f = slRun (orderedPairs k) f := by
  exact slFold (orderedPairs k) (AddMonoidHom.id _) f

private lemma slDiffOmit {k : ℕ} (j : Fin (k + 1)) (f : BinField k) :
    diffOpOmit (@slTrans k) j f = slRun (slOmit j) f := by
  exact slFold (slOmit j) (AddMonoidHom.id _) f

private lemma slOrbitParity {k : ℕ} (n : ℕ) (f : BinField k) :
    simplexParity k n (orbitArray (@slTrans k) f 0) = simplexParity k n f := by
  unfold simplexParity
  apply Finset.sum_congr rfl
  intro a _
  unfold orbitArray
  rw [slAct_nonneg]

private lemma slFactor {k : ℕ} (n : ℕ) (u : BinField k) :
    bitSign (simplexParity k n (slRun (orderedPairs k) u)) =
      ∏ j : Fin (k + 1),
        bitSign (slRun (slOmit j) u (n • vertexVec j)) := by
  rw [← slOrbitParity n (slRun (orderedPairs k) u)]
  rw [bitSign_simplexParity_of_diffOp (@slTrans k) slTrans_comm
    u (slRun (orderedPairs k) u) (slDiff u) n 0]
  rw [Fin.prod_univ_succ]
  simp only [slDiffOmit, slTrans_iter, zero_add, vertexVec,
    Fin.cases_zero, Fin.cases_succ, smul_zero]

private lemma slMeas {k : ℕ} {ι : Type} (s : Finset ι) (v : ι → Lat k) :
    Measurable (fun w : BinField k => bitSign (∑ i ∈ s, w (v i))) := by
  have hs : Measurable (fun w : BinField k => ∑ i ∈ s, w (v i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (measurable_pi_apply (v i)).add ih
  exact (measurable_of_countable bitSign).comp hs

private lemma slThin_mono {k A B : ℕ} {S : Set (Lat k)}
    (h : ThinProj k A S) (hab : A ≤ B) :
    ThinProj k B S := by
  intro F hF
  exact le_trans (h F hF) (Nat.mul_le_mul_right _ hab)

private lemma slThin_card {k B : ℕ} (hk : 2 ≤ k)
    (F : Finset (Lat k)) (hF : F.card ≤ B) :
    ThinProj k B (↑F : Set (Lat k)) := by
  intro G hG
  by_cases he : G.Nonempty
  · let i : Fin k := ⟨0, by omega⟩
    have hp : 0 < (G.image (dropCoord i)).card :=
      Finset.card_pos.mpr (he.image _)
    have hs : 0 < ∑ j : Fin k, (G.image (dropCoord j)).card := by
      exact lt_of_lt_of_le hp
        (Finset.single_le_sum
          (f := fun j : Fin k => (G.image (dropCoord j)).card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    have hsub : G ⊆ F := fun _ hx => hG hx
    exact le_trans (le_trans (Finset.card_le_card hsub) hF)
      (Nat.le_mul_of_pos_right B hs)
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    simp

private def slBound (k R : ℕ) : ℕ :=
  1 + (slT k R).card * R + (k + 1) * (slT k R).card

private lemma slThin_test {k R : ℕ} (hk : 2 ≤ k) (hR : 1 ≤ R)
    (S : Set (Lat k)) (hS : ThinProj k R S)
    (E : Finset (Lat k)) (hES : (↑E : Set (Lat k)) ⊆ S) (hE : E.Nonempty) :
    ssTest (slBound k R) (slT k R) (slL k R)
      (fun w => bitSign (∑ g ∈ E, w g)) 0 := by
  let T := slT k R
  let F := E.biUnion fun g => T.image fun t => g + t
  let S' : Set (Lat k) := ⋃ t ∈ T, (fun g => g + t) '' S
  have hF : ∀ g ∈ E, ∀ t ∈ slT k R, g + t ∈ F := by
    intro g hg t ht
    exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩
  refine ⟨slMeas E id, S', F, fun p => bitSign (slEval E (slOn R F p)),
    ?_, ?_, ?_, ?_⟩
  · apply slThin_mono (thinProj_translate_union hS T)
    unfold slBound T
    omega
  · intro x hx
    obtain ⟨g, hg, himage⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp himage
    exact Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht, ⟨g, hES hg, rfl⟩⟩⟩
  · intro m
    rw [slLocal_eq]
    apply congrArg bitSign
    apply Finset.sum_congr rfl
    intro g hg
    exact slRead_restrict (orderedPairs k) (slOuter_full k) F m g (hF g hg)
  · rw [slThin_sum hk hR hS E hES hE F hF, mul_zero]

private def slRadius {k : ℕ} (T : Finset (Lat k)) : ℕ :=
  T.sup latSupNorm

private lemma slRadius_le {k : ℕ} (T : Finset (Lat k)) (t : T) (i : Fin k) :
    (t.1 i).natAbs ≤ slRadius T := by
  exact le_trans
    (Finset.le_sup (f := fun j => (t.1 j).natAbs) (Finset.mem_univ i))
    (Finset.le_sup (f := latSupNorm) t.2)

private lemma slVertex_dist {k : ℕ} (i j : Fin (k + 1)) (h : i ≠ j) :
    ∃ r : Fin k,
      (vertexVec i r = 1 ∧ vertexVec j r = 0) ∨
      (vertexVec i r = 0 ∧ vertexVec j r = 1) := by
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (h rfl).elim
    | succ j =>
      exact ⟨j, Or.inr (by simp [vertexVec, basisVec])⟩
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      exact ⟨i, Or.inl (by simp [vertexVec, basisVec])⟩
    | succ j =>
      have hij : i ≠ j := fun he => h (congrArg Fin.succ he)
      exact ⟨i, Or.inl (by simp [vertexVec, basisVec, hij])⟩

private def slPoint {k : ℕ} (T : Finset (Lat k)) (n : ℕ)
    (q : Fin (k + 1) × ↥T) : Lat k :=
  n • vertexVec q.1 + q.2.1

private def slVertices {k : ℕ} (T : Finset (Lat k)) (n : ℕ) : Finset (Lat k) :=
  Finset.univ.image (slPoint T n)

private lemma slPoint_injective {k : ℕ} (T : Finset (Lat k)) (n : ℕ)
    (hn : 2 * slRadius T + 1 ≤ n) :
    Function.Injective (slPoint T n) := by
  rintro ⟨i, t⟩ ⟨j, s⟩ he
  change n • vertexVec i + t.1 = n • vertexVec j + s.1 at he
  have hij : i = j := by
    by_contra h
    obtain ⟨r, hr⟩ := slVertex_dist i j h
    have ht := slRadius_le T t r
    have hs := slRadius_le T s r
    have hc := congrFun he r
    change n • (vertexVec i r) + t.1 r =
      n • (vertexVec j r) + s.1 r at hc
    rcases hr with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · simp only [hi, hj, nsmul_eq_mul, mul_one, mul_zero, zero_add] at hc
      omega
    · simp only [hi, hj, nsmul_eq_mul, mul_one, mul_zero, zero_add] at hc
      omega
  subst j
  have hts : t = s := Subtype.ext (add_left_cancel he)
  subst s
  rfl

private def slIndex {k : ℕ} (T : Finset (Lat k)) (n : ℕ)
    (hn : 2 * slRadius T + 1 ≤ n) :
    (Fin (k + 1) × ↥T) ≃ ↥(slVertices T n) :=
  Equiv.ofBijective
    (fun q => ⟨slPoint T n q, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩⟩)
    (by
      constructor
      · intro a b he
        exact slPoint_injective T n hn (congrArg Subtype.val he)
      · intro x
        obtain ⟨q, _, hq⟩ := Finset.mem_image.mp x.2
        exact ⟨q, Subtype.ext hq⟩)

private def slBlocks {k : ℕ} (T : Finset (Lat k)) (n : ℕ)
    (hn : 2 * slRadius T + 1 ≤ n) :
    (slVertices T n → SSMark k) ≃ (Fin (k + 1) → T → SSMark k) where
  toFun p := fun j t => p (slIndex T n hn (j, t))
  invFun q := fun x =>
    q ((slIndex T n hn).symm x).1 ((slIndex T n hn).symm x).2
  left_inv p := by
    funext x
    simp
  right_inv q := by
    funext j t
    simp

private lemma slVertices_card {k : ℕ} (T : Finset (Lat k)) (n : ℕ)
    (hn : 2 * slRadius T + 1 ≤ n) :
    (slVertices T n).card = (k + 1) * T.card := by
  have he := Fintype.card_congr (slIndex T n hn)
  simpa using he.symm

private lemma slMean_equiv {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : α → ℝ) (g : β → ℝ)
    (h : ∀ a, f a = g (e a)) :
    slMean f = slMean g := by
  unfold slMean
  rw [Fintype.card_congr e, Fintype.sum_equiv e f g h]

private lemma slMean_product {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] (f : ι → α → ℝ) :
    slMean (fun p : ι → α => ∏ i, f i (p i)) =
      ∏ i, slMean (f i) := by
  unfold slMean
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fun, Nat.cast_pow, inv_pow, Fintype.prod_sum]

private lemma slVertex_product {k R : ℕ} (n : ℕ) (m : Lat k → SSMark k) :
    bitSign (simplexParity k n (ssLocal (slT k R) (slL k R) m)) =
      ∏ j : Fin (k + 1),
        slVertexTest R j (fun t => m (n • vertexVec j + t.1)) := by
  rw [slLocal_eq, slFactor]
  apply Finset.prod_congr rfl
  intro j _
  unfold slVertexTest
  rw [slRead (slOmit j) (slOuter_omit j) m (n • vertexVec j)]

private lemma slSimplex_test {k R : ℕ} (hk : 2 ≤ k)
    (n : ℕ) (hn : 2 * slRadius (slT k R) + 1 ≤ n) :
    ssTest (slBound k R) (slT k R) (slL k R)
      (fun w => bitSign (simplexParity k n w)) (slEta k R) := by
  let T := slT k R
  let F := slVertices T n
  let e := slBlocks T n hn
  let G : (Fin (k + 1) → T → SSMark k) → ℝ :=
    fun p => ∏ j, slVertexTest R j (p j)
  let H : (F → SSMark k) → ℝ := fun p => G (e p)
  refine ⟨?_, (↑F : Set (Lat k)), F, H, ?_, Set.Subset.rfl, ?_, ?_⟩
  · exact slMeas (simplexSet k n) (fun i j => (i j : ℤ))
  · apply slThin_card hk
    have hc : F.card = (k + 1) * T.card := slVertices_card T n hn
    rw [hc]
    unfold slBound T
    omega
  · intro m
    exact slVertex_product (R := R) n m
  · change slMean H = slEta k R
    calc
      _ = slMean G := slMean_equiv e H G (fun _ => rfl)
      _ = _ := slMean_product (fun j : Fin (k + 1) => slVertexTest R j)

theorem ss_finite_local_rule {k R : ℕ} (hk : 2 ≤ k) (hR : 1 ≤ R) :
    ∃ (B : ℕ) (T : Finset (Lat k)) (L : (T → SSMark k) → Bit)
      (N : ℕ) (η : ℝ),
      1 ≤ B ∧ 0 < η ∧
      (∀ S : Set (Lat k), ThinProj k R S →
        ∀ E : Finset (Lat k), (↑E : Set (Lat k)) ⊆ S → E.Nonempty →
          ssTest B T L (fun w => bitSign (∑ g ∈ E, w g)) 0) ∧
      (∀ n : ℕ, N ≤ n →
        ssTest B T L (fun w => bitSign (simplexParity k n w)) η) := by
  refine ⟨slBound k R, slT k R, slL k R,
    2 * slRadius (slT k R) + 1, slEta k R, ?_, slEta_pos k R, ?_, ?_⟩
  · unfold slBound
    omega
  · exact slThin_test hk hR
  · exact slSimplex_test hk

end SimplexParity.SkewLocalRule
end
