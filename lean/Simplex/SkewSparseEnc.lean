-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.ThinProj
public import Simplex.RankAndDigits
public import Simplex.EntropyCore
public import Simplex.PoissonTorus
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory Finset BigOperators
namespace SimplexParity.SkewSparseEnc

abbrev SSTor := AddCircle (1 : ℝ)
abbrev SSField (k : ℕ) := Lat k → SSTor
abbrev SSMark (k : ℕ) := Fin (4 * (k + 1))

def ssPoly {k : ℕ} (d : ℕ) (I : Finset (Fin k))
    (w : SSField k) : Prop :=
  ∃ (c : Fin k → Lat k → ℝ) (t : Fin k → Lat k → Fin d → ℝ),
    (∀ i u, |c i u| ≤ 1) ∧
    (∀ i u s, 0 ≤ t i u s ∧ t i u s < 1) ∧
    ∀ g : Lat k, w g =
      ∑ i ∈ I,
        (((g i : ℝ) ^ d * c i (dropCoord i g) +
          ∑ s : Fin d, (g i : ℝ) ^ s.1 *
            t i (dropCoord i g) s : ℝ) : SSTor)

def ssCutSpec {k : ℕ} (q : SSTor → SSMark k) : Prop :=
  ∀ r : ℝ, (q (r : SSTor)).val =
    ⌊((4 * (k + 1) : ℕ) : ℝ) * Int.fract r⌋₊

def ssLocal {k : ℕ} (T : Finset (Lat k))
    (L : (T → SSMark k) → Bit)
    (m : Lat k → SSMark k) : BinField k :=
  fun g => L (fun t : T => m (g + t.1))

def ssCode {k : ℕ} (T : Finset (Lat k))
    (L : (T → SSMark k) → Bit)
    (q : SSTor → SSMark k) (w : SSField k) : BinField k :=
  ssLocal T L (fun g => q (w g))

def ssSigns {h m : ℕ}
    (A : Fin h → (Fin m → ℝ) →ₗ[ℝ] ℝ) (b : Fin h → ℝ)
    (z : Fin m → ℝ) : Fin h → Bool :=
  fun r => decide (0 < A r z - b r)

def ssRegular {h m : ℕ}
    (A : Fin h → (Fin m → ℝ) →ₗ[ℝ] ℝ) (b : Fin h → ℝ) :
    Set (Fin m → ℝ) :=
  {z | ∀ r, A r z ≠ b r}

private def ssN (k : ℕ) : ℕ := 4 * (k + 1)

private lemma ss_floor_fract_eq {N : ℕ} (hN : 0 < N)
    {x y : ℝ} (he : ⌊(N : ℝ) * x⌋ = ⌊(N : ℝ) * y⌋) :
    ⌊(N : ℝ) * Int.fract x⌋₊ = ⌊(N : ℝ) * Int.fract y⌋₊ := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hc (a : ℤ) :
      (a : ℝ) ≤ (N : ℝ) * x ↔ (a : ℝ) ≤ (N : ℝ) * y := by
    rw [← Int.le_floor, ← Int.le_floor, he]
  have hf (a : ℤ) : a ≤ ⌊x⌋ ↔ a ≤ ⌊y⌋ := by
    rw [Int.le_floor, Int.le_floor]
    have ha := hc ((N : ℤ) * a)
    push_cast at ha
    constructor
    · intro h
      have h' := ha.mp (mul_le_mul_of_nonneg_left h hn.le)
      by_contra! hbad
      exact (not_lt_of_ge h') (mul_lt_mul_of_pos_left hbad hn)
    · intro h
      have h' := ha.mpr (mul_le_mul_of_nonneg_left h hn.le)
      by_contra! hbad
      exact (not_lt_of_ge h') (mul_lt_mul_of_pos_left hbad hn)
  have hxy : ⌊x⌋ = ⌊y⌋ :=
    le_antisymm ((hf _).mp le_rfl) ((hf _).mpr le_rfl)
  have hfrac (a : ℕ) :
      (a : ℝ) ≤ (N : ℝ) * Int.fract x ↔
        (a : ℝ) ≤ (N : ℝ) * Int.fract y := by
    change (a : ℝ) ≤ (N : ℝ) * (x - (⌊x⌋ : ℝ)) ↔
      (a : ℝ) ≤ (N : ℝ) * (y - (⌊y⌋ : ℝ))
    rw [hxy, mul_sub, mul_sub, le_sub_iff_add_le, le_sub_iff_add_le]
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using
      hc ((a : ℤ) + (N : ℤ) * ⌊y⌋)
  apply le_antisymm
  · apply Nat.le_floor
    exact (hfrac _).mp (Nat.floor_le (mul_nonneg hn.le (Int.fract_nonneg x)))
  · apply Nat.le_floor
    exact (hfrac _).mpr (Nat.floor_le (mul_nonneg hn.le (Int.fract_nonneg y)))

private def ssDecodeMark {k : ℕ} (q : SSTor → SSMark k) (a : ℤ) :
    SSMark k :=
  q (((a : ℝ) / (ssN k : ℝ) : ℝ) : SSTor)

private lemma ss_decode_mark {k : ℕ} (q : SSTor → SSMark k)
    (hq : ssCutSpec q) (x : ℝ) :
    q (x : SSTor) = ssDecodeMark q ⌊(ssN k : ℝ) * x⌋ := by
  have hn : 0 < ssN k := by unfold ssN; positivity
  have hn' : (0 : ℝ) < ssN k := by exact_mod_cast hn
  unfold ssDecodeMark
  apply Fin.ext
  rw [hq, hq]
  apply ss_floor_fract_eq (N := ssN k) hn
  rw [mul_comm (ssN k : ℝ) (_ / _), div_mul_cancel₀ _ hn'.ne',
    Int.floor_intCast]

private lemma ss_small_shift {X : Type} (x : X → ℝ) (S : Finset X) :
    ∃ e : ℝ, 0 < e ∧ ∀ i ∈ S, x i + e < (⌊x i⌋ : ℝ) + 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨1, one_pos, by simp⟩
  | @insert a S ha ih =>
      obtain ⟨e, he, hs⟩ := ih
      let u := ((⌊x a⌋ : ℝ) + 1 - x a) / 2
      have hu : 0 < u := by
        dsimp [u]
        linarith [Int.lt_floor_add_one (x a)]
      have hua : x a + u < (⌊x a⌋ : ℝ) + 1 := by
        dsimp [u]
        linarith [Int.lt_floor_add_one (x a)]
      refine ⟨min e u, lt_min he hu, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact lt_of_le_of_lt
          (add_le_add_right (min_le_right e u) _) hua
      · exact lt_of_le_of_lt
          (add_le_add_right (min_le_left e u) _) (hs i hi)

private lemma ss_integer_gap {x : ℝ} {n : ℤ}
    (h : (n : ℝ) < x ∧ x < (n : ℝ) + 1) (a : ℤ) :
    x ≠ (a : ℝ) ∧ ((a : ℝ) < x ↔ a ≤ n) := by
  rcases le_or_gt a n with ha | ha
  · have ha' : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast ha
    have hx := lt_of_le_of_lt ha' h.1
    exact ⟨ne_of_gt hx, iff_of_true hx ha⟩
  · have ha' : (n : ℝ) + 1 ≤ (a : ℝ) := by
      exact_mod_cast (show n + 1 ≤ a by omega)
    have hx := lt_of_lt_of_le h.2 ha'
    exact ⟨ne_of_lt hx, iff_of_false (not_lt_of_ge hx.le) (not_le_of_gt ha)⟩

private def ssTestCount (X : Type) [Fintype X] (M : ℕ) : ℕ :=
  Fintype.card (X × Fin (2 * M + 1))

private lemma ss_floor_tests {X : Type} [Fintype X] {m : ℕ}
    (a : X → (Fin m → ℝ) →ₗ[ℝ] ℝ) (M : ℕ) :
    ∃ (A : Fin (ssTestCount X M) → (Fin m → ℝ) →ₗ[ℝ] ℝ)
      (b : Fin (ssTestCount X M) → ℝ)
      (read : (Fin (ssTestCount X M) → Bool) → X → ℤ),
      ∀ x : X → ℝ, (∀ i, |x i| ≤ (M : ℝ)) →
        (∀ e : ℝ, ∃ z : Fin m → ℝ, ∀ i, a i z = x i + e) →
        ∃ z ∈ ssRegular A b, ∀ i, read (ssSigns A b z) i = ⌊x i⌋ := by
  classical
  let E : (X × Fin (2 * M + 1)) ≃ Fin (ssTestCount X M) :=
    Fintype.equivFin _
  let v : Fin (2 * M + 1) → ℤ := fun j => (j.val : ℤ) - (M : ℤ)
  let A : Fin (ssTestCount X M) → (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    fun r => a (E.symm r).1
  let b : Fin (ssTestCount X M) → ℝ :=
    fun r => (v (E.symm r).2 : ℝ)
  let good (p : Fin (ssTestCount X M) → Bool) (i : X) (n : ℤ) : Prop :=
    (-(M : ℤ) ≤ n ∧ n ≤ (M : ℤ)) ∧
      ∀ j : Fin (2 * M + 1), p (E (i, j)) = true ↔ v j ≤ n
  let read (p : Fin (ssTestCount X M) → Bool) (i : X) : ℤ :=
    if h : ∃ n, good p i n then Classical.choose h else 0
  have hv (n : ℤ) (hn : -(M : ℤ) ≤ n ∧ n ≤ (M : ℤ)) :
      ∃ j, v j = n := by
    refine ⟨⟨(n + (M : ℤ)).toNat, by omega⟩, ?_⟩
    dsimp [v]
    omega
  have unique (p : Fin (ssTestCount X M) → Bool) (i : X)
      (n n' : ℤ) (hn : good p i n) (hn' : good p i n') : n = n' := by
    obtain ⟨j, hj⟩ := hv n hn.1
    obtain ⟨j', hj'⟩ := hv n' hn'.1
    apply le_antisymm
    · have h := (hn'.2 j).mp ((hn.2 j).mpr (le_of_eq hj))
      rwa [hj] at h
    · have h := (hn.2 j').mp ((hn'.2 j').mpr (le_of_eq hj'))
      rwa [hj'] at h
  refine ⟨A, b, read, ?_⟩
  intro x hx hreal
  obtain ⟨e, he, he'⟩ := ss_small_shift x Finset.univ
  obtain ⟨z, hz⟩ := hreal e
  have gap (i : X) :
      (⌊x i⌋ : ℝ) < x i + e ∧ x i + e < (⌊x i⌋ : ℝ) + 1 := by
    refine ⟨?_, he' i (Finset.mem_univ _)⟩
    linarith [Int.floor_le (x i)]
  have bound (i : X) :
      -(M : ℤ) ≤ ⌊x i⌋ ∧ ⌊x i⌋ ≤ (M : ℤ) := by
    have hi := abs_le.mp (hx i)
    constructor
    · rw [Int.le_floor]
      push_cast
      exact hi.1
    · have h : (⌊x i⌋ : ℝ) ≤ (M : ℝ) :=
        (Int.floor_le (x i)).trans hi.2
      exact_mod_cast h
  refine ⟨z, ?_, ?_⟩
  · intro r
    obtain ⟨⟨i, j⟩, rfl⟩ := E.surjective r
    simp only [A, b, Equiv.symm_apply_apply, hz]
    exact (ss_integer_gap (gap i) (v j)).1
  · intro i
    have hg : good (ssSigns A b z) i ⌊x i⌋ := by
      refine ⟨bound i, ?_⟩
      intro j
      simp only [ssSigns, A, b, Equiv.symm_apply_apply, hz,
        decide_eq_true_eq, sub_pos]
      exact (ss_integer_gap (gap i) (v j)).2
    have hex : ∃ n, good (ssSigns A b z) i n := ⟨_, hg⟩
    dsimp only [read]
    rw [dif_pos hex]
    exact unique _ _ _ _ (Classical.choose_spec hex) hg

private lemma ss_drop_add {k : ℕ} (i : Fin k) (g u : Lat k) :
    dropCoord i (g + u) = dropCoord i g + dropCoord i u := by
  funext j
  by_cases h : j = i <;> simp [dropCoord, h]

private lemma ss_projection_nat {k M : ℕ} (hM : 1 ≤ M)
    (D : ℕ → Finset (Lat k)) (hD : AdmissibleDigits k D)
    (hc : ∀ j, (D j).card ≤ M) (p : ℕ) (i : Fin k) :
    ((digitSumSet D p).image (dropCoord i)).card * M ^ p ≤
      (M - 1) ^ p * (digitSumSet D p).card := by
  classical
  let A : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun r j => if j = r then (if r = i then 0 else 1) else 0
  let lin : Lat k → Fin k → ℝ :=
    fun g r => ∑ j : Fin k, A r j * (g j : ℝ)
  let castVec : Lat k → Fin k → ℝ := fun g j => (g j : ℝ)
  have hlin (g : Lat k) : lin g = castVec (dropCoord i g) := by
    funext r
    by_cases hr : r = i <;>
      simp [lin, A, castVec, dropCoord, hr, ite_mul]
  have hnot : ¬ SeparatesVertices A := by
    intro hsep
    have he : (0 : Fin (k + 1)) = i.succ := by
      apply hsep
      change lin (vertexVec 0) = lin (vertexVec i.succ)
      rw [hlin, hlin]
      funext r
      by_cases hr : r = i <;>
        simp [castVec, vertexVec, dropCoord, basisVec, hr]
    exact Fin.succ_ne_zero i he.symm
  have hinj : Function.Injective castVec := by
    intro g u h
    funext j
    have hj : (g j : ℝ) = (u j : ℝ) := congrFun h j
    exact_mod_cast hj
  have himage (F : Finset (Lat k)) :
      (F.image lin).card = (F.image (dropCoord i)).card := by
    have he : lin = castVec ∘ dropCoord i := funext hlin
    rw [he, ← Finset.image_image, Finset.card_image_of_injective _ hinj]
  have hbound := collision_image_card_bound hM A hnot D hc
    hD.2.1 hD.2.2.1 p
  change ((digitSumSet D p).image lin).card * M ^ p ≤
    (M - 1) ^ p * (digitSumSet D p).card at hbound
  rw [himage] at hbound
  exact hbound

private lemma ss_projection_real {k M : ℕ} (hM : 1 ≤ M)
    (D : ℕ → Finset (Lat k)) (hD : AdmissibleDigits k D)
    (hc : ∀ j, (D j).card ≤ M) (p : ℕ) (i : Fin k) :
    (((digitSumSet D p).image (dropCoord i)).card : ℝ) ≤
      (((M - 1 : ℕ) : ℝ) / (M : ℝ)) ^ p *
        ((digitSumSet D p).card : ℝ) := by
  have hm : (0 : ℝ) < M := by
    exact_mod_cast (show 0 < M by omega)
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hm p)]
  exact_mod_cast ss_projection_nat hM D hD hc p i

private lemma ss_coord_bound {k : ℕ} (S : Finset (Lat k))
    (g : Lat k) (hg : g ∈ S) (i : Fin k) :
    |g i| ≤ ((S.sup latSupNorm : ℕ) : ℤ) := by
  have h₁ : (g i).natAbs ≤ latSupNorm g :=
    Finset.le_sup (f := fun j : Fin k => (g j).natAbs) (Finset.mem_univ i)
  have h₂ : latSupNorm g ≤ S.sup latSupNorm :=
    Finset.le_sup (f := latSupNorm) hg
  have h := h₁.trans h₂
  rw [← Int.natCast_natAbs]
  exact_mod_cast h

private lemma ss_digit_bound {k : ℕ} (D : ℕ → Finset (Lat k))
    (p : ℕ) (g : Lat k) (hg : g ∈ digitSumSet D p) (i : Fin k) :
    |g i| ≤ (digitRadius D p : ℤ) := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hg
  have hu' := Fintype.mem_piFinset.mp hu
  rw [Finset.sum_apply]
  calc
    |∑ j : Fin p, u j i| ≤ ∑ j : Fin p, |u j i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin p, (((D j.1).sup latSupNorm : ℕ) : ℤ) := by
      apply Finset.sum_le_sum
      intro j _
      exact ss_coord_bound (D j.1) (u j) (hu' j) i
    _ ≤ (digitRadius D p : ℤ) := by
      unfold digitRadius
      rw [← Fin.sum_univ_eq_sum_range]
      push_cast
      omega

private lemma ss_box_card {k R : ℕ} (F : Finset (Lat k))
    (hb : ∀ g ∈ F, ∀ i : Fin k, |g i| ≤ (R : ℤ)) :
    F.card ≤ (2 * R + 1) ^ k := by
  let f : F → Fin k → Fin (2 * R + 1) :=
    fun g i => ⟨(g.1 i + (R : ℤ)).toNat, by
      have h := abs_le.mp (hb g.1 g.2 i)
      omega⟩
  have hinj : Function.Injective f := by
    intro g u he
    apply Subtype.ext
    funext i
    have h := congrArg Fin.val (congrFun he i)
    change (g.1 i + (R : ℤ)).toNat = (u.1 i + (R : ℤ)).toNat at h
    have hg := abs_le.mp (hb g.1 g.2 i)
    have hu := abs_le.mp (hb u.1 u.2 i)
    omega
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hinj

private def ssK {k : ℕ} (T : Finset (Lat k)) (d : ℕ) : ℕ :=
  ssN k * k * (d + 1) * (T.sup latSupNorm + 1) ^ d

private def ssEval {k d : ℕ}
    (c : Fin k → Lat k → ℝ) (t : Fin k → Lat k → Fin d → ℝ)
    (g : Lat k) : ℝ :=
  ∑ i : Fin k,
    ((g i : ℝ) ^ d * c i (dropCoord i g) +
      ∑ s : Fin d, (g i : ℝ) ^ s.1 * t i (dropCoord i g) s)

private lemma ss_eval_cast {k d : ℕ}
    (c : Fin k → Lat k → ℝ) (t : Fin k → Lat k → Fin d → ℝ)
    (g : Lat k) :
    (ssEval c t g : SSTor) =
      ∑ i : Fin k,
        (((g i : ℝ) ^ d * c i (dropCoord i g) +
          ∑ s : Fin d, (g i : ℝ) ^ s.1 *
            t i (dropCoord i g) s : ℝ) : SSTor) := by
  let f : ℝ →+ SSTor :=
    { toFun := fun x => (x : SSTor)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact map_sum f
    (fun i : Fin k =>
      (g i : ℝ) ^ d * c i (dropCoord i g) +
        ∑ s : Fin d, (g i : ℝ) ^ s.1 * t i (dropCoord i g) s)
    Finset.univ

private lemma ss_term_bound {x y B : ℝ} {n d : ℕ}
    (hx : |x| ≤ B) (hy : |y| ≤ 1) (hB : 1 ≤ B) (hn : n ≤ d) :
    |x ^ n * y| ≤ B ^ d := by
  rw [abs_mul, abs_pow]
  calc
    |x| ^ n * |y| ≤ B ^ n * 1 :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx n) hy
        (abs_nonneg _) (pow_nonneg (zero_le_one.trans hB) _)
    _ = B ^ n := mul_one _
    _ ≤ B ^ d := pow_le_pow_right₀ hB hn

private lemma ss_eval_bound {k d R : ℕ} (T : Finset (Lat k))
    (hR : 1 ≤ R) (g : Lat k) (hg : ∀ i : Fin k, |g i| ≤ (R : ℤ))
    (u : T) (c : Fin k → Lat k → ℝ) (t : Fin k → Lat k → Fin d → ℝ)
    (hc : ∀ i v, |c i v| ≤ 1)
    (ht : ∀ i v s, 0 ≤ t i v s ∧ t i v s < 1) :
    |(ssN k : ℝ) * ssEval c t (g + u.1)| ≤
      ((ssK T d * R ^ d : ℕ) : ℝ) := by
  let B : ℝ := (((T.sup latSupNorm : ℕ) : ℝ) + 1) * (R : ℝ)
  have hr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hT : (0 : ℝ) ≤ ((T.sup latSupNorm : ℕ) : ℝ) := by positivity
  have hB : 1 ≤ B := by
    dsimp [B]
    nlinarith
  have hgu (i : Fin k) : |((g + u.1) i : ℝ)| ≤ B := by
    have hg' : |(g i : ℝ)| ≤ (R : ℝ) := by exact_mod_cast hg i
    have hu' : |(u.1 i : ℝ)| ≤ ((T.sup latSupNorm : ℕ) : ℝ) := by
      exact_mod_cast ss_coord_bound T u.1 u.2 i
    rw [Pi.add_apply, Int.cast_add]
    calc
      |(g i : ℝ) + (u.1 i : ℝ)| ≤ |(g i : ℝ)| + |(u.1 i : ℝ)| :=
        abs_add_le _ _
      _ ≤ (R : ℝ) + ((T.sup latSupNorm : ℕ) : ℝ) := add_le_add hg' hu'
      _ ≤ B := by
        dsimp [B]
        nlinarith
  have ht' (i : Fin k) (v : Lat k) (s : Fin d) :
      |t i v s| ≤ 1 := by
    rw [abs_of_nonneg (ht i v s).1]
    exact (ht i v s).2.le
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (ssN k))]
  calc
    (ssN k : ℝ) * |ssEval c t (g + u.1)| ≤
        (ssN k : ℝ) * ∑ _i : Fin k, (B ^ d + ∑ _s : Fin d, B ^ d) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold ssEval
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro i _
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · exact ss_term_bound (hgu i) (hc i _) hB le_rfl
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro s _
        exact ss_term_bound (hgu i) (ht' i _ s) hB s.isLt.le
    _ = ((ssK T d * R ^ d : ℕ) : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ssK, B, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.cast_pow, mul_pow]
      ring

private abbrev ssParam {k : ℕ} (F T : Finset (Lat k)) (d : ℕ) :=
  (Σ i : Fin k, ↥(F.image (dropCoord i))) × ↥T × Option (Option (Fin d))

private def ssParamCount {k : ℕ} (F T : Finset (Lat k)) (d : ℕ) : ℕ :=
  Fintype.card (ssParam F T d)

private def ssKey {k d : ℕ} {F T : Finset (Lat k)}
    (g : F) (u : T) (i : Fin k) (s : Option (Option (Fin d))) :
    ssParam F T d :=
  (⟨i, ⟨dropCoord i g.1, Finset.mem_image.mpr ⟨g.1, g.2, rfl⟩⟩⟩, u, s)

private def ssPack {k d : ℕ} {F T : Finset (Lat k)}
    (c : Fin k → Lat k → ℝ) (t : Fin k → Lat k → Fin d → ℝ)
    (e : ℝ) (j : ssParam F T d) : ℝ :=
  let i := j.1.1
  let v := j.1.2.1 + dropCoord i j.2.1.1
  match j.2.2 with
  | none => e
  | some none => c i v
  | some (some s) => t i v s

private def ssForm {k d m : ℕ} {F T : Finset (Lat k)}
    (i₀ : Fin k) (E : ssParam F T d ≃ Fin m)
    (g : F) (u : T) : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
  let coord (i : Fin k) (s : Option (Option (Fin d))) :
      (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (E (ssKey g u i s))
  (ssN k : ℝ) •
      (∑ i : Fin k,
        ((((g.1 + u.1) i : ℝ) ^ d) • coord i (some none) +
          ∑ s : Fin d,
            (((g.1 + u.1) i : ℝ) ^ s.1) • coord i (some (some s)))) +
    coord i₀ none

private lemma ss_form_pack {k d m : ℕ} {F T : Finset (Lat k)}
    (i₀ : Fin k) (E : ssParam F T d ≃ Fin m)
    (g : F) (u : T)
    (c : Fin k → Lat k → ℝ) (t : Fin k → Lat k → Fin d → ℝ)
    (e : ℝ) :
    ssForm i₀ E g u (fun j => ssPack c t e (E.symm j)) =
      (ssN k : ℝ) * ssEval c t (g.1 + u.1) + e := by
  have hp (j : ssParam F T d) :
      ssPack c t e (E.symm (E j)) = ssPack c t e j := by
    rw [Equiv.symm_apply_apply]
  simp [ssForm, LinearMap.sum_apply, smul_eq_mul, hp]
  <;> simp [ssPack, ssKey, ssEval, ss_drop_add]

private def ssPlaneCount {k : ℕ} (F T : Finset (Lat k)) (d R : ℕ) : ℕ :=
  ssTestCount (↥F × ↥T) (ssK T d * R ^ d)

private lemma ss_encode_finite {k d R : ℕ} (hk : 2 ≤ k)
    (F T : Finset (Lat k)) (hR : 1 ≤ R)
    (hb : ∀ g ∈ F, ∀ i : Fin k, |g i| ≤ (R : ℤ))
    (L : (T → SSMark k) → Bit)
    (q : SSTor → SSMark k) (hq : ssCutSpec q) :
    ∃ (A : Fin (ssPlaneCount F T d R) →
          (Fin (ssParamCount F T d) → ℝ) →ₗ[ℝ] ℝ)
      (b : Fin (ssPlaneCount F T d R) → ℝ)
      (decode : (Fin (ssPlaneCount F T d R) → Bool) → (F → Bit)),
      ∀ w : SSField k, ssPoly d Finset.univ w →
        ∃ z ∈ ssRegular A b,
          restrictField F (ssCode T L q w) = decode (ssSigns A b z) := by
  classical
  let i₀ : Fin k := ⟨0, by omega⟩
  let E : ssParam F T d ≃ Fin (ssParamCount F T d) :=
    Fintype.equivFin _
  let a : (↥F × ↥T) →
      (Fin (ssParamCount F T d) → ℝ) →ₗ[ℝ] ℝ :=
    fun j => ssForm i₀ E j.1 j.2
  obtain ⟨A, b, read, hread⟩ :=
    ss_floor_tests a (ssK T d * R ^ d)
  let decode : (Fin (ssPlaneCount F T d R) → Bool) → (F → Bit) :=
    fun pat g => L (fun u : T => ssDecodeMark q (read pat (g, u)))
  refine ⟨A, b, decode, ?_⟩
  intro w hw
  obtain ⟨c, t, hc, ht, hw⟩ := hw
  let x : (↥F × ↥T) → ℝ :=
    fun j => (ssN k : ℝ) * ssEval c t (j.1.1 + j.2.1)
  have hx (j : ↥F × ↥T) : |x j| ≤ ((ssK T d * R ^ d : ℕ) : ℝ) :=
    ss_eval_bound T hR j.1.1 (hb j.1.1 j.1.2) j.2 c t hc ht
  have hreal (e : ℝ) :
      ∃ z : Fin (ssParamCount F T d) → ℝ, ∀ j, a j z = x j + e := by
    refine ⟨fun j => ssPack c t e (E.symm j), ?_⟩
    intro j
    exact ss_form_pack i₀ E j.1 j.2 c t e
  obtain ⟨z, hz, hr⟩ := hread x hx hreal
  refine ⟨z, hz, ?_⟩
  funext g
  change L (fun u : T => q (w (g.1 + u.1))) =
    L (fun u : T => ssDecodeMark q (read (ssSigns A b z) (g, u)))
  apply congrArg L
  funext u
  rw [hr, hw, ← ss_eval_cast]
  exact ss_decode_mark q hq (ssEval c t (g.1 + u.1))

private lemma ss_param_bound {k d M : ℕ} (hM : 1 ≤ M)
    (D : ℕ → Finset (Lat k)) (hD : AdmissibleDigits k D)
    (hc : ∀ j, (D j).card ≤ M)
    (T : Finset (Lat k)) (p : ℕ) :
    (ssParamCount (digitSumSet D p) T d : ℝ) ≤
      ((k * (T.card * (d + 1 + 1)) : ℕ) : ℝ) *
        (((M - 1 : ℕ) : ℝ) / (M : ℝ)) ^ p *
        ((digitSumSet D p).card : ℝ) := by
  classical
  let F := digitSumSet D p
  let r : ℝ := ((M - 1 : ℕ) : ℝ) / (M : ℝ)
  have he :
      (ssParamCount F T d : ℝ) =
        (∑ i : Fin k, ((F.image (dropCoord i)).card : ℝ)) *
          ((T.card : ℝ) * ((d : ℝ) + 1 + 1)) := by
    simp [ssParamCount, ssParam, Fintype.card_sigma]
  have hs :
      (∑ i : Fin k, ((F.image (dropCoord i)).card : ℝ)) ≤
        (k : ℝ) * (r ^ p * (F.card : ℝ)) := by
    calc
      _ ≤ ∑ _i : Fin k, r ^ p * (F.card : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        exact ss_projection_real hM D hD hc p i
      _ = _ := by simp [nsmul_eq_mul]
  change (ssParamCount F T d : ℝ) ≤
    ((k * (T.card * (d + 1 + 1)) : ℕ) : ℝ) * r ^ p * (F.card : ℝ)
  rw [he]
  calc
    _ ≤ ((k : ℝ) * (r ^ p * (F.card : ℝ))) *
        ((T.card : ℝ) * ((d : ℝ) + 1 + 1)) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by push_cast; ring

private def ssPlaneConstant {k : ℕ} (T : Finset (Lat k)) (d : ℕ) : ℕ :=
  3 ^ k * T.card * (2 * ssK T d + 1) + 1

private lemma ss_plane_bound {k d R : ℕ} (F T : Finset (Lat k))
    (hR : 1 ≤ R)
    (hb : ∀ g ∈ F, ∀ i : Fin k, |g i| ≤ (R : ℤ)) :
    ssPlaneCount F T d R + 1 ≤ ssPlaneConstant T d * R ^ (k + d) := by
  have hcard : F.card ≤ 3 ^ k * R ^ k := by
    calc
      F.card ≤ (2 * R + 1) ^ k := ss_box_card F hb
      _ ≤ (3 * R) ^ k := Nat.pow_le_pow_left (by omega) _
      _ = _ := mul_pow _ _ _
  have hrd : 1 ≤ R ^ d := one_le_pow₀ hR
  have hrkd : 1 ≤ R ^ (k + d) := one_le_pow₀ hR
  have hm : 2 * (ssK T d * R ^ d) + 1 ≤
      (2 * ssK T d + 1) * R ^ d := by
    rw [add_mul, one_mul, mul_assoc]
    exact Nat.add_le_add_left hrd _
  have he : ssPlaneCount F T d R =
      F.card * T.card * (2 * (ssK T d * R ^ d) + 1) := by
    simp [ssPlaneCount, ssTestCount]
  rw [he]
  calc
    _ ≤ (3 ^ k * R ^ k * T.card) * ((2 * ssK T d + 1) * R ^ d) +
          R ^ (k + d) :=
      Nat.add_le_add
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ hcard) hm) hrkd
    _ = ssPlaneConstant T d * R ^ (k + d) := by
      unfold ssPlaneConstant
      rw [pow_add]
      ring

private lemma ss_log_bound {h A R l : ℕ} (hA : 1 ≤ A) (hR : 1 ≤ R)
    (hh : h + 1 ≤ A * R ^ l) :
    Real.log ((h : ℝ) + 1) ≤ Real.log (A : ℝ) + (l : ℝ) * Real.log (R : ℝ) := by
  have ha : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hr : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  calc
    Real.log ((h : ℝ) + 1) ≤ Real.log ((A : ℝ) * (R : ℝ) ^ l) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast hh
    _ = _ := by
      rw [Real.log_mul ha.ne' (pow_pos hr l).ne', Real.log_pow]

private lemma ss_decay_log (r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (R : ℕ → ℕ) (hR : ∀ p, 2 ≤ R p)
    (ht : Tendsto (fun p : ℕ =>
      Real.log (Real.log (R p : ℝ)) / (p : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ => r ^ p * Real.log (R p : ℝ)) atTop (𝓝 0) := by
  let δ := -Real.log r / 2
  have hlogr : Real.log r < 0 := Real.log_neg hr hr'
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hbase : r * Real.exp δ < 1 := by
    calc
      r * Real.exp δ = Real.exp (Real.log r + δ) := by
        rw [Real.exp_add, Real.exp_log hr]
      _ < Real.exp 0 := by
        apply Real.exp_lt_exp.mpr
        dsimp [δ]
        linarith
      _ = 1 := Real.exp_zero
  have hpow : Tendsto (fun p : ℕ => (r * Real.exp δ) ^ p)
      atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hbase
  have hpos (p : ℕ) : 0 < Real.log (R p : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < R p from hR p)
  have hsmall : ∀ᶠ p : ℕ in atTop,
      Real.log (Real.log (R p : ℝ)) / (p : ℝ) < δ :=
    ht.eventually (gt_mem_nhds hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hpow ?_ ?_
  · exact Eventually.of_forall fun p =>
      mul_nonneg (pow_nonneg hr.le p) (hpos p).le
  · filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with p hp hp'
    have hp₀ : (0 : ℝ) < p := by
      exact_mod_cast (show 0 < p by omega)
    have h := (div_lt_iff₀ hp₀).mp hp
    have he : Real.log (R p : ℝ) ≤ Real.exp ((p : ℝ) * δ) := by
      calc
        Real.log (R p : ℝ) =
            Real.exp (Real.log (Real.log (R p : ℝ))) :=
          (Real.exp_log (hpos p)).symm
        _ ≤ Real.exp ((p : ℝ) * δ) := by
          apply Real.exp_le_exp.mpr
          linarith
    rw [mul_pow, ← Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_left he (pow_nonneg hr.le p)

private lemma ss_encoding_limit (m h f R : ℕ → ℕ) (C A l : ℕ)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hA : 1 ≤ A) (hR : ∀ p, 2 ≤ R p)
    (ht : Tendsto (fun p : ℕ =>
      Real.log (Real.log (R p : ℝ)) / (p : ℝ)) atTop (𝓝 0))
    (hm : ∀ p, (m p : ℝ) ≤ (C : ℝ) * r ^ p * (f p : ℝ))
    (hh : ∀ p, h p + 1 ≤ A * R p ^ l) :
    Tendsto (fun p : ℕ =>
      ((m p : ℝ) * Real.log ((h p : ℝ) + 1)) / (f p : ℝ))
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun p : ℕ => r ^ p) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr'
  have hdec := ss_decay_log r hr hr' R hR ht
  have hconst (a : ℝ) :
      Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
  have hu : Tendsto
      (fun p : ℕ => (C : ℝ) *
        (r ^ p * Real.log (A : ℝ) +
          (l : ℝ) * (r ^ p * Real.log (R p : ℝ)))) atTop (𝓝 0) := by
    have h₁ := hpow.mul (hconst (Real.log (A : ℝ)))
    have h₂ := (hconst (l : ℝ)).mul hdec
    simpa using (hconst (C : ℝ)).mul (h₁.add h₂)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hu ?_ ?_
  · refine Eventually.of_forall ?_
    intro p
    have hlog : 0 ≤ Real.log ((h p : ℝ) + 1) :=
      Real.log_nonneg (by simp)
    exact div_nonneg (mul_nonneg (by positivity) hlog) (by positivity)
  · refine Eventually.of_forall ?_
    intro p
    have hrp : 1 ≤ R p := by have := hR p; omega
    have hlog := ss_log_bound hA hrp (hh p)
    have hlog₀ : 0 ≤ Real.log ((h p : ℝ) + 1) :=
      Real.log_nonneg (by simp)
    have ha₀ : 0 ≤ Real.log (A : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hA)
    have hr₀ : 0 ≤ Real.log (R p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hrp)
    by_cases hf : f p = 0
    · simp only [hf, Nat.cast_zero, div_zero]
      positivity
    · have hf' : (f p : ℝ) ≠ 0 := by exact_mod_cast hf
      calc
        ((m p : ℝ) * Real.log ((h p : ℝ) + 1)) / (f p : ℝ) ≤
            ((C : ℝ) * r ^ p * (f p : ℝ)) *
              (Real.log (A : ℝ) + (l : ℝ) * Real.log (R p : ℝ)) /
                (f p : ℝ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul (hm p) hlog hlog₀ (by positivity)
        _ = (C : ℝ) *
            (r ^ p * Real.log (A : ℝ) +
              (l : ℝ) * (r ^ p * Real.log (R p : ℝ))) := by
          field_simp
          <;> ring

theorem ss_sparse_encoding {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    (T : Finset (Lat k)) (L : (T → SSMark k) → Bit)
    (q : SSTor → SSMark k) (hq : ssCutSpec q)
    (D : ℕ → Finset (Lat k)) (hD : AdmissibleDigits k D) :
    ∃ m h : ℕ → ℕ,
      Tendsto (fun p : ℕ =>
        ((m p : ℝ) * Real.log ((h p : ℝ) + 1)) /
          ((digitSumSet D p).card : ℝ)) atTop (𝓝 0) ∧
      ∀ p : ℕ,
        ∃ (A : Fin (h p) → (Fin (m p) → ℝ) →ₗ[ℝ] ℝ)
          (b : Fin (h p) → ℝ)
          (decode : (Fin (h p) → Bool) → (digitSumSet D p → Bit)),
          ∀ w : SSField k, ssPoly d Finset.univ w →
            ∃ z ∈ ssRegular A b,
              restrictField (digitSumSet D p) (ssCode T L q w) =
                decode (ssSigns A b z) := by
  classical
  obtain ⟨B, hB⟩ := hD.1
  let M := B + 2
  have hM : 2 ≤ M := by dsimp [M]; omega
  have hM' : 1 ≤ M := by omega
  have hc : ∀ j, (D j).card ≤ M := by
    intro j
    have := hB j
    dsimp [M]
    omega
  let r : ℝ := ((M - 1 : ℕ) : ℝ) / (M : ℝ)
  have hm₀ : (0 : ℝ) < M := by
    exact_mod_cast (show 0 < M by omega)
  have hr : 0 < r := by
    apply div_pos _ hm₀
    exact_mod_cast (show 0 < M - 1 by omega)
  have hr' : r < 1 := by
    apply (div_lt_one hm₀).mpr
    exact_mod_cast (show M - 1 < M by omega)
  let F := fun p => digitSumSet D p
  let R := fun p => digitRadius D p
  let m := fun p => ssParamCount (F p) T d
  let h := fun p => ssPlaneCount (F p) T d (R p)
  have hR : ∀ p, 2 ≤ R p := by
    intro p
    dsimp [R, digitRadius]
    omega
  have hb (p : ℕ) : ∀ g ∈ F p, ∀ i : Fin k, |g i| ≤ (R p : ℤ) :=
    ss_digit_bound D p
  refine ⟨m, h, ?_, ?_⟩
  · apply ss_encoding_limit m h (fun p => (F p).card) R
      (k * (T.card * (d + 1 + 1))) (ssPlaneConstant T d) (k + d)
      r hr hr'
    · unfold ssPlaneConstant
      omega
    · exact hR
    · exact hD.2.2.2
    · intro p
      exact ss_param_bound (d := d) hM' D hD hc T p
    · intro p
      exact ss_plane_bound (d := d) (F p) T
        (by have := hR p; omega) (hb p)
  · intro p
    exact ss_encode_finite (d := d) hk (F p) T
      (by have := hR p; omega) (hb p) L q hq

end SimplexParity.SkewSparseEnc
end
