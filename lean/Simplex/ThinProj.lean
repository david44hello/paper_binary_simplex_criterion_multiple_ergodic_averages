-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.Defs
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section
noncomputable section
open Finset BigOperators Set
namespace SimplexParity

/-- A union of `l` translates of a `ThinProj k R` set satisfies `ThinProj k (l * R)`
(Section 5.1). -/
theorem thinProj_translate_union {k R : ℕ} {S : Set (Lat k)} (hS : ThinProj k R S)
    (T : Finset (Lat k)) :
    ThinProj k (T.card * R) (⋃ t ∈ T, (fun g => g + t) '' S) := by
  classical
  intro F hF
  let A : Lat k → Finset (Lat k) := fun t => F.filter (fun g => g - t ∈ S)
  have hcover : F ⊆ T.biUnion A := by
    intro g hg
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hF hg)
    obtain ⟨htT, x, hx, hxt⟩ := Set.mem_iUnion.mp ht
    refine Finset.mem_biUnion.mpr ⟨t, htT, Finset.mem_filter.mpr ⟨hg, ?_⟩⟩
    change g - t ∈ S
    rw [← hxt, add_sub_cancel_right]
    exact hx
  have hpiece (t : Lat k) :
      (A t).card ≤ R * ∑ i : Fin k, (F.image (dropCoord i)).card := by
    let G := (A t).image (fun g => g - t)
    have hGS : (↑G : Set (Lat k)) ⊆ S := by
      intro x hx
      change x ∈ (A t).image (fun g => g - t) at hx
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hg).2
    have hinj : Function.Injective (fun g : Lat k => g - t) := by
      intro x y h
      simpa only [sub_add_cancel] using congrArg (fun z : Lat k => z + t) h
    have hcard : G.card = (A t).card :=
      Finset.card_image_of_injective _ hinj
    have hproj (i : Fin k) :
        (G.image (dropCoord i)).card ≤ (F.image (dropCoord i)).card := by
      have hsub : G.image (dropCoord i) ⊆
          (F.image (dropCoord i)).image (fun z => z - dropCoord i t) := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        change x ∈ (A t).image (fun g => g - t) at hx
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
        refine Finset.mem_image.mpr ⟨dropCoord i g,
          Finset.mem_image_of_mem _ (Finset.mem_filter.mp hg).1, ?_⟩
        funext j
        by_cases hj : j = i <;> simp [dropCoord, hj]
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [← hcard]
    exact (hS G hGS).trans
      (Nat.mul_le_mul_left R (Finset.sum_le_sum (fun i _ => hproj i)))
  calc
    F.card ≤ (T.biUnion A).card := Finset.card_le_card hcover
    _ ≤ ∑ t ∈ T, (A t).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ T, R * ∑ i : Fin k, (F.image (dropCoord i)).card :=
      Finset.sum_le_sum (fun t _ => hpiece t)
    _ = T.card * R * ∑ i : Fin k, (F.image (dropCoord i)).card := by
      simp [mul_assoc]

private theorem sum_column_cards {k : ℕ} (F : Finset (Lat k)) (i : Fin k) :
    (∑ y ∈ F.image (dropCoord i),
      (F.filter fun g => dropCoord i g = y).card) = F.card := by
  classical
  calc
    _ = ∑ y ∈ F.image (dropCoord i),
        ∑ g ∈ F, if dropCoord i g = y then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ _g ∈ F, (1 : ℕ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g hg
      have hm : dropCoord i g ∈ F.image (dropCoord i) :=
        Finset.mem_image_of_mem _ hg
      simp [hm]
    _ = F.card := by simp

/-- Every nonempty finite subset of a `ThinProj k B` set has a nonempty coordinate line
meeting it in at most `k * B` points (Section 5.1). -/
theorem exists_short_column {k B : ℕ} (hk : 1 ≤ k) {S : Set (Lat k)}
    (hS : ThinProj k B S) (F : Finset (Lat k)) (hFS : (↑F : Set (Lat k)) ⊆ S)
    (hFne : F.Nonempty) :
    ∃ (i : Fin k) (y : Lat k),
      1 ≤ (F.filter fun g => dropCoord i g = y).card ∧
      (F.filter fun g => dropCoord i g = y).card ≤ k * B := by
  classical
  by_contra hn
  have hcol (i : Fin k) (y : Lat k) (hy : y ∈ F.image (dropCoord i)) :
      k * B + 1 ≤ (F.filter fun g => dropCoord i g = y).card := by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hy
    apply Nat.succ_le_of_lt
    apply lt_of_not_ge
    intro h
    exact hn ⟨i, dropCoord i g,
      Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, rfl⟩⟩, h⟩
  have hlower (i : Fin k) :
      (k * B + 1) * (F.image (dropCoord i)).card ≤ F.card := by
    calc
      _ = ∑ _y ∈ F.image (dropCoord i), (k * B + 1) := by
        simp [mul_comm]
      _ ≤ ∑ y ∈ F.image (dropCoord i),
          (F.filter fun g => dropCoord i g = y).card :=
        Finset.sum_le_sum (fun y hy => hcol i y hy)
      _ = F.card := sum_column_cards F i
  have hbig :
      (k * B + 1) * (∑ i : Fin k, (F.image (dropCoord i)).card) ≤
        k * F.card := by
    calc
      _ = ∑ i : Fin k, (k * B + 1) * (F.image (dropCoord i)).card := by
        rw [Finset.mul_sum]
      _ ≤ ∑ _i : Fin k, F.card := Finset.sum_le_sum (fun i _ => hlower i)
      _ = k * F.card := by simp
  have hs := hS F hFS
  have hle := hbig.trans (Nat.mul_le_mul_left k hs)
  rw [add_mul, one_mul, ← mul_assoc k B] at hle
  have hzero : (∑ i : Fin k, (F.image (dropCoord i)).card) = 0 := by
    omega
  rw [hzero, mul_zero] at hs
  have hpos := Finset.card_pos.mpr hFne
  omega

/-- Arithmetic contradiction for the cube `(M+1)^k` inside a `ThinProj k R` set
with `M = 1 + k * R * (2 * k + 1)^(k - 1)` (Section 5.1). -/
theorem cube_beats_thinProj {k R : ℕ} (hk : 2 ≤ k) (hR : 1 ≤ R) :
    let M := 1 + k * R * (2 * k + 1) ^ (k - 1)
    R * k * (2 * k * M + 1) ^ (k - 1) < (M + 1) ^ k := by
  intro M
  have hM : 0 < M := by
    dsimp [M]
    omega
  have hbase : 2 * k * M + 1 ≤ (2 * k + 1) * M := by
    rw [add_mul, one_mul]
    omega
  have hcoef : k * R * (2 * k + 1) ^ (k - 1) < M := by
    dsimp [M]
    omega
  calc
    R * k * (2 * k * M + 1) ^ (k - 1)
        ≤ R * k * ((2 * k + 1) * M) ^ (k - 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
    _ = (k * R * (2 * k + 1) ^ (k - 1)) * M ^ (k - 1) := by
      rw [mul_pow, mul_comm R k, ← mul_assoc]
    _ < M * M ^ (k - 1) :=
      Nat.mul_lt_mul_of_pos_right hcoef (pow_pos hM _)
    _ = M ^ k := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    _ ≤ (M + 1) ^ k := Nat.pow_le_pow_left (by omega) _

private theorem choose_partial_succ (h m : ℕ) :
    (∑ j ∈ Finset.range (m + 1 + 1), Nat.choose h j) +
      (∑ j ∈ Finset.range (m + 1), Nat.choose h j) =
    ∑ j ∈ Finset.range (m + 1 + 1), Nat.choose (h + 1) j := by
  rw [Finset.sum_range_succ' (fun j => Nat.choose (h + 1) j) (m + 1),
    Finset.sum_range_succ' (fun j => Nat.choose h j) (m + 1)]
  simp only [Nat.choose_succ_succ, Finset.sum_add_distrib, Nat.choose_zero_right]
  simp only [Nat.succ_eq_add_one]
  omega

/-- Elementary binomial sum bound `∑_{j=0}^m C(h, j) ≤ (h + 1)^m` (Section 5.1). -/
theorem sum_choose_le_add_one_pow (h m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), Nat.choose h j ≤ (h + 1) ^ m := by
  induction h generalizing m with
  | zero =>
      rw [Finset.sum_range_succ']
      simp [Nat.choose]
  | succ h ih =>
      cases m with
      | zero => simp
      | succ m =>
          rw [← choose_partial_succ]
          calc
            _ ≤ (h + 1) ^ (m + 1) + (h + 1) ^ m :=
              Nat.add_le_add (ih (m + 1)) (ih m)
            _ = (h + 1) ^ m * (h + 1 + 1) := by
              rw [pow_succ, mul_add _ (h + 1) 1, mul_one]
            _ ≤ (h + 1 + 1) ^ m * (h + 1 + 1) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
            _ = (h + 1 + 1) ^ (m + 1) := (pow_succ _ _).symm

private def prependSign {h : ℕ} (d : Bool) (p : Fin h → Bool) :
    Fin (h + 1) → Bool :=
  Fin.cases d p

private def signHalf {h : ℕ} (S : Set (Fin (h + 1) → Bool)) (d : Bool) :
    Set (Fin h → Bool) :=
  {p | prependSign d p ∈ S}

private theorem sign_card_split {h : ℕ} (S : Set (Fin (h + 1) → Bool)) :
    S.ncard ≤ (signHalf S true ∪ signHalf S false).ncard +
      (signHalf S true ∩ signHalf S false).ncard := by
  classical
  let F : Bool → Finset (Fin h → Bool) :=
    fun d => Finset.univ.filter (fun p => p ∈ signHalf S d)
  have hF (d : Bool) : (↑(F d) : Set (Fin h → Bool)) = signHalf S d := by
    ext p
    simp [F]
  let D := (F true).image (prependSign true) ∪
    (F false).image (prependSign false)
  have hcover : S ⊆ (↑D : Set (Fin (h + 1) → Bool)) := by
    intro q hq
    let p : Fin h → Bool := fun i => q i.succ
    have he : prependSign (q 0) p = q := by
      funext i
      cases i using Fin.cases <;> simp [prependSign, p]
    have hp : p ∈ F (q 0) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change prependSign (q 0) p ∈ S
      rw [he]
      exact hq
    change q ∈ D
    apply Finset.mem_union.mpr
    cases hd : q 0 with
    | false =>
        rw [hd] at he hp
        exact Or.inr (Finset.mem_image.mpr ⟨p, hp, he⟩)
    | true =>
        rw [hd] at he hp
        exact Or.inl (Finset.mem_image.mpr ⟨p, hp, he⟩)
  have hn (s : Finset (Fin h → Bool)) :
      (↑s : Set (Fin h → Bool)).ncard = s.card := by
    simp
  calc
    S.ncard ≤ (↑D : Set (Fin (h + 1) → Bool)).ncard :=
      Set.ncard_le_ncard hcover
    _ = D.card := by simp
    _ ≤ ((F true).image (prependSign true)).card +
        ((F false).image (prependSign false)).card :=
      Finset.card_union_le _ _
    _ ≤ (F true).card + (F false).card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = (F true ∪ F false).card + (F true ∩ F false).card :=
      (Finset.card_union_add_card_inter _ _).symm
    _ = (signHalf S true ∪ signHalf S false).ncard +
        (signHalf S true ∩ signHalf S false).ncard := by
      rw [← hF true, ← hF false, ← Finset.coe_union, ← Finset.coe_inter]
      rw [hn, hn]

private def hasSigns {h m : ℕ}
    (a : Fin h → (Fin m → ℝ) →ₗ[ℝ] ℝ) (b : Fin h → ℝ)
    (p : Fin h → Bool) (x : Fin m → ℝ) : Prop :=
  ∀ i, if p i = true then b i < a i x else a i x < b i

private def signSet {h m : ℕ}
    (a : Fin h → (Fin m → ℝ) →ₗ[ℝ] ℝ) (b : Fin h → ℝ) :
    Set (Fin h → Bool) :=
  {p | ∃ x, hasSigns a b p x}

private theorem sign_ite_congr {d e : Bool} {P Q : Prop}
    (he : d = e) (hx : if d = true then P else Q) :
    (if e = true then P else Q) := by
  subst e
  exact hx

private theorem signHalf_spec {h m : ℕ}
    (a : Fin (h + 1) → (Fin m → ℝ) →ₗ[ℝ] ℝ) (b : Fin (h + 1) → ℝ)
    {p : Fin h → Bool} {d : Bool}
    (hp : p ∈ signHalf (signSet a b) d) :
    ∃ x : Fin m → ℝ,
      (if d = true then b 0 < a 0 x else a 0 x < b 0) ∧
      hasSigns (fun i : Fin h => a i.succ) (fun i => b i.succ) p x := by
  change ∃ x, hasSigns a b (prependSign d p) x at hp
  obtain ⟨x, hx⟩ := hp
  refine ⟨x, ?_, ?_⟩
  · have he : prependSign d p 0 = d := by simp [prependSign]
    exact sign_ite_congr he (hx 0)
  · intro i
    have he : prependSign d p i.succ = p i := by simp [prependSign]
    exact sign_ite_congr he (hx i.succ)

private theorem signBoth_spec {h m : ℕ}
    (a : Fin (h + 1) → (Fin m → ℝ) →ₗ[ℝ] ℝ) (b : Fin (h + 1) → ℝ)
    {p : Fin h → Bool}
    (hp : p ∈ signHalf (signSet a b) true ∩ signHalf (signSet a b) false) :
    ∃ x y : Fin m → ℝ, b 0 < a 0 x ∧ a 0 y < b 0 ∧
      hasSigns (fun i : Fin h => a i.succ) (fun i => b i.succ) p x ∧
      hasSigns (fun i : Fin h => a i.succ) (fun i => b i.succ) p y := by
  obtain ⟨x, hx, hpx⟩ := signHalf_spec a b hp.1
  obtain ⟨y, hy, hpy⟩ := signHalf_spec a b hp.2
  exact ⟨x, y, by simpa using hx, by simpa using hy, hpx, hpy⟩

private theorem signs_interpolate {h m : ℕ}
    {a : Fin h → (Fin m → ℝ) →ₗ[ℝ] ℝ} {b : Fin h → ℝ}
    {p : Fin h → Bool} {x y : Fin m → ℝ}
    (hx : hasSigns a b p x) (hy : hasSigns a b p y)
    (f : (Fin m → ℝ) →ₗ[ℝ] ℝ) (c : ℝ)
    (hxc : c < f x) (hyc : f y < c) :
    ∃ z : Fin m → ℝ, f z = c ∧ hasSigns a b p z := by
  let u := (c - f y) / (f x - f y)
  let v := (f x - c) / (f x - f y)
  have hd : 0 < f x - f y := sub_pos.mpr (hyc.trans hxc)
  have hu : 0 < u := div_pos (sub_pos.mpr hyc) hd
  have hv : 0 < v := div_pos (sub_pos.mpr hxc) hd
  have huv : u + v = 1 := by
    dsimp only [u, v]
    rw [← add_div, div_eq_iff hd.ne']
    ring
  refine ⟨u • x + v • y, ?_, ?_⟩
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp only [u, v]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']
    ring
  · intro i
    have hxi := hx i
    have hyi := hy i
    have hbi : u * b i + v * b i = b i := by
      rw [← add_mul, huv, one_mul]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    by_cases hi : p i = true
    · rw [if_pos hi] at hxi hyi ⊢
      exact lt_of_eq_of_lt hbi.symm
        (add_lt_add (mul_lt_mul_of_pos_left hxi hu)
          (mul_lt_mul_of_pos_left hyi hv))
    · rw [if_neg hi] at hxi hyi ⊢
      exact lt_of_lt_of_eq
        (add_lt_add (mul_lt_mul_of_pos_left hxi hu)
          (mul_lt_mul_of_pos_left hyi hv)) hbi

private theorem zero_coordinate_embedding {m : ℕ} (j : Fin (m + 1)) :
    ∃ E : (Fin m → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ),
      ∀ w : Fin (m + 1) → ℝ, w j = 0 → ∃ y, E y = w := by
  classical
  let e : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j
  let ins : (Fin m → ℝ) → Fin (m + 1) → ℝ :=
    fun y => Fin.cases (0 : ℝ) y
  let E : (Fin m → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := fun y i => ins y (e i)
      map_add' := by
        intro x y
        funext i
        change ins (x + y) (e i) = ins x (e i) + ins y (e i)
        cases e i using Fin.cases <;> simp [ins]
      map_smul' := by
        intro r x
        funext i
        change ins (r • x) (e i) = r • ins x (e i)
        cases e i using Fin.cases <;> simp [ins] }
  refine ⟨E, ?_⟩
  intro w hw
  let y : Fin m → ℝ := fun i => w (e.symm i.succ)
  have h0 : e.symm 0 = j := by
    apply e.injective
    rw [e.apply_symm_apply]
    simp [e]
  have hh : ∀ i : Fin (m + 1), ins y i = w (e.symm i) := by
    intro i
    cases i using Fin.cases with
    | zero => simp [ins, h0, hw]
    | succ i => simp [ins, y]
  refine ⟨y, ?_⟩
  funext i
  change ins y (e i) = w i
  rw [hh, e.symm_apply_apply]

private theorem affine_level_param {m : ℕ}
    (f : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ) (b : ℝ)
    (z : Fin (m + 1) → ℝ) (hz : f z ≠ 0) :
    ∃ (L : (Fin m → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ))
      (c : Fin (m + 1) → ℝ),
      ∀ x, f x = b → ∃ y, L y + c = x := by
  classical
  let v := (f z)⁻¹ • z
  have hv : f v = 1 := by
    dsimp only [v]
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hz]
  have hvne : v ≠ 0 := by
    intro h
    rw [h, map_zero] at hv
    exact zero_ne_one hv
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hn
    apply hvne
    funext j
    by_contra hj
    exact hn ⟨j, hj⟩
  obtain ⟨E, hE⟩ := zero_coordinate_embedding j
  let P : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := fun w => w - f w • v
      map_add' := by
        intro x y
        rw [map_add, add_smul, add_sub_add_comm]
      map_smul' := by
        intro r w
        change r • w - f (r • w) • v = r • (w - f w • v)
        rw [map_smul, smul_eq_mul, smul_sub]
        exact congrArg (fun t : Fin (m + 1) → ℝ => r • w - t)
          (smul_smul r (f w) v).symm }
  have hpv : P v = 0 := by
    change v - f v • v = 0
    rw [hv, one_smul, sub_self]
  refine ⟨P.comp E, b • v, ?_⟩
  intro x hx
  have hw : (x - (x j / v j) • v) j = 0 := by
    change x j - (x j / v j) * v j = 0
    rw [div_mul_cancel₀ _ hj, sub_self]
  obtain ⟨y, hy⟩ := hE _ hw
  refine ⟨y, ?_⟩
  change P (E y) + b • v = x
  rw [hy, map_sub, map_smul, hpv, smul_zero, sub_zero]
  change x - f x • v + b • v = x
  rw [hx, sub_add_cancel]

private theorem signSet_bound (h m : ℕ)
    (a : Fin h → (Fin m → ℝ) →ₗ[ℝ] ℝ) (b : Fin h → ℝ) :
    (signSet a b).ncard ≤ ∑ j ∈ Finset.range (m + 1), Nat.choose h j := by
  classical
  induction h generalizing m with
  | zero =>
      have hsub : signSet a b ⊆ {fun _ : Fin 0 => true} := by
        intro p _
        apply Set.mem_singleton_iff.mpr
        funext i
        exact Fin.elim0 i
      calc
        _ ≤ ({fun _ : Fin 0 => true} : Set (Fin 0 → Bool)).ncard :=
          Set.ncard_le_ncard hsub
        _ = 1 := by simp
        _ ≤ ∑ j ∈ Finset.range (m + 1), Nat.choose 0 j := by
          rw [Finset.sum_range_succ']
          simp [Nat.choose]
  | succ h ih =>
      cases m with
      | zero =>
          let q : Fin (h + 1) → Bool := fun i => decide (b i < a i 0)
          have hsub : signSet a b ⊆ {q} := by
            rintro p ⟨x, hx⟩
            have hx0 : x = 0 := by
              funext i
              exact Fin.elim0 i
            subst x
            apply Set.mem_singleton_iff.mpr
            funext i
            have hi := hx i
            cases he : p i with
            | false =>
                have hi' : a i 0 < b i := by simpa [he] using hi
                change false = decide (b i < a i 0)
                exact (decide_eq_false (not_lt.mpr hi'.le)).symm
            | true =>
                have hi' : b i < a i 0 := by simpa [he] using hi
                change true = decide (b i < a i 0)
                exact (decide_eq_true hi').symm
          calc
            _ ≤ ({q} : Set (Fin (h + 1) → Bool)).ncard :=
              Set.ncard_le_ncard hsub
            _ = 1 := by simp
            _ ≤ ∑ j ∈ Finset.range (0 + 1), Nat.choose (h + 1) j := by simp
      | succ m =>
          let a' : Fin h → (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ :=
            fun i => a i.succ
          let b' : Fin h → ℝ := fun i => b i.succ
          let P := signHalf (signSet a b) true
          let N := signHalf (signSet a b) false
          have h₁ : (P ∪ N).ncard ≤
              ∑ j ∈ Finset.range (m + 1 + 1), Nat.choose h j := by
            refine le_trans ?_ (ih (m + 1) a' b')
            refine Set.ncard_le_ncard ?_ (Set.toFinite _)
            intro p hp
            rcases hp with hp | hp
            · obtain ⟨x, _, hx⟩ := signHalf_spec a b hp
              exact ⟨x, hx⟩
            · obtain ⟨x, _, hx⟩ := signHalf_spec a b hp
              exact ⟨x, hx⟩
          have h₂ : (P ∩ N).ncard ≤
              ∑ j ∈ Finset.range (m + 1), Nat.choose h j := by
            by_cases hs : (P ∩ N).Nonempty
            · obtain ⟨p₀, hp₀⟩ := hs
              obtain ⟨x₀, y₀, hx₀, hy₀, _, _⟩ := signBoth_spec a b hp₀
              have hne : a 0 (x₀ - y₀) ≠ 0 := by
                rw [map_sub]
                exact (sub_pos.mpr (hy₀.trans hx₀)).ne'
              obtain ⟨L, c, hparam⟩ :=
                affine_level_param (a 0) (b 0) (x₀ - y₀) hne
              let A : Fin h → (Fin m → ℝ) →ₗ[ℝ] ℝ :=
                fun i => (a' i).comp L
              let B : Fin h → ℝ := fun i => b' i - a' i c
              refine le_trans ?_ (ih m A B)
              refine Set.ncard_le_ncard ?_ (Set.toFinite _)
              intro p hp
              obtain ⟨x, y, hx, hy, hpx, hpy⟩ := signBoth_spec a b hp
              obtain ⟨z, hz, hpz⟩ :=
                signs_interpolate hpx hpy (a 0) (b 0) hx hy
              obtain ⟨u, hu⟩ := hparam z hz
              refine ⟨u, ?_⟩
              intro i
              have hi := hpz i
              rw [← hu, map_add] at hi
              change (if p i = true then b' i - a' i c < a' i (L u)
                else a' i (L u) < b' i - a' i c)
              rw [sub_lt_iff_lt_add, lt_sub_iff_add_lt]
              exact hi
            · rw [Set.not_nonempty_iff_eq_empty.mp hs, Set.ncard_empty]
              exact Nat.zero_le _
          rw [← choose_partial_succ h m]
          exact (sign_card_split (signSet a b)).trans (Nat.add_le_add h₁ h₂)

/-- Hyperplane cutting bound for open sign-pattern regions (Section 5.1):
`h` affine hyperplanes `a_r x = b_r` in `ℝ^m` realize at most `∑_{j=0}^m C(h, j)`
distinct strict sign patterns. -/
theorem card_affine_signPatterns_le {h m : ℕ}
    (a : Fin h → (Fin m → ℝ) →ₗ[ℝ] ℝ) (b : Fin h → ℝ) :
    let pat : (Fin m → ℝ) → (Fin h → Bool) := fun x r => decide (0 < a r x - b r)
    let U : Set (Fin m → ℝ) := {x | ∀ r : Fin h, a r x ≠ b r}
    (pat '' U).ncard ≤ ∑ j ∈ Finset.range (m + 1), Nat.choose h j := by
  classical
  intro pat U
  refine le_trans ?_ (signSet_bound h m a b)
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro p ⟨x, hx, rfl⟩
  refine ⟨x, ?_⟩
  intro i
  change (if decide (0 < a i x - b i) = true then b i < a i x
    else a i x < b i)
  simp only [decide_eq_true_eq, sub_pos]
  split
  · assumption
  · rename_i hn
    exact lt_of_le_of_ne (le_of_not_gt hn) (hx i)

end SimplexParity
end
