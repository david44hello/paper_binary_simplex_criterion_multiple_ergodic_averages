-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card

@[expose] public section
noncomputable section
open Finset BigOperators
namespace SimplexParity

/-- Vandermonde product `D(A) = ∏_{0 ≤ i < j ≤ k} (A i - A j)` in a commutative ring `R`. -/
def vandProd {R : Type*} [CommRing R] (k : ℕ) (A : Fin (k + 1) → R) : R :=
  ∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (A i - A j)

/-- Omitted-factor Vandermonde product `D_m(A) = ∏_{0 ≤ i < j ≤ k, i ≠ m, j ≠ m} (A i - A j)`. -/
def vandOmit {R : Type*} [CommRing R] (k : ℕ) (A : Fin (k + 1) → R) (m : Fin (k + 1)) : R :=
  ∏ i ∈ Finset.univ.erase m, ∏ j ∈ (Finset.Ioi i).erase m, (A i - A j)

/-- Simplex sum `H_{n-k}(A) = ∑_{i ∈ simplexSet k n} ∏_{j : Fin k} (A j)^{i j}`.
Empty (equals `0`) when `n < k`. -/
def simplexPoly {R : Type*} [CommRing R] (k n : ℕ) (A : Fin k → R) : R :=
  ∑ i ∈ simplexSet k n, ∏ j : Fin k, (A j) ^ (i j)

private theorem simplex_mem_iff {k n : ℕ} (i : Fin k → ℕ) :
    i ∈ simplexSet k n ↔ (∑ j : Fin k, i j) + k ≤ n := by
  rw [simplexSet, Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [Fintype.mem_piFinset]
  intro j
  rw [Finset.mem_range]
  have hj : i j ≤ ∑ l : Fin k, i l :=
    Finset.single_le_sum (f := i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  omega

private theorem simplexPoly_lt {R : Type*} [CommRing R] {k n : ℕ}
    (A : Fin k → R) (h : n < k) :
    simplexPoly k n A = 0 := by
  have hs : simplexSet k n = ∅ := by
    ext i
    rw [simplex_mem_iff]
    exact iff_of_false (by omega) (by simp)
  simp [simplexPoly, hs]

private theorem simplexPoly_diag {R : Type*} [CommRing R] (k : ℕ)
    (A : Fin k → R) :
    simplexPoly k k A = 1 := by
  have hs : simplexSet k k = {(0 : Fin k → ℕ)} := by
    ext i
    rw [simplex_mem_iff, Finset.mem_singleton]
    constructor
    · intro h
      funext j
      have hj : i j ≤ ∑ l : Fin k, i l :=
        Finset.single_le_sum (f := i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      change i j = 0
      omega
    · intro h
      subst i
      simp
  simp [simplexPoly, hs]

private theorem simplexPoly_zero_dim {R : Type*} [CommRing R] (n : ℕ)
    (A : Fin 0 → R) :
    simplexPoly 0 n A = 1 := by
  have hs : simplexSet 0 n = {(0 : Fin 0 → ℕ)} := by
    ext i
    rw [simplex_mem_iff, Finset.mem_singleton]
    have hi : i = 0 := Subsingleton.elim _ _
    simp [hi]
  simp [simplexPoly, hs]

private def extendVec {k : ℕ} (i : Fin k → ℕ) (r : ℕ) : Fin (k + 1) → ℕ :=
  fun j => if h : j.val < k then i ⟨j.val, h⟩ else r

private theorem extendVec_cast {k : ℕ} (i : Fin k → ℕ) (r : ℕ) (j : Fin k) :
    extendVec i r j.castSucc = i j := by
  simp [extendVec, j.isLt]

private theorem extendVec_last {k : ℕ} (i : Fin k → ℕ) (r : ℕ) :
    extendVec i r (Fin.last k) = r := by
  simp [extendVec]

private theorem extendVec_recover {k : ℕ} (i : Fin (k + 1) → ℕ) :
    extendVec (fun j : Fin k => i j.castSucc) (i (Fin.last k)) = i := by
  funext j
  unfold extendVec
  split
  next h =>
    exact congrArg i (Fin.ext rfl)
  next h =>
    apply congrArg i
    apply Fin.ext
    simp only [Fin.val_last]
    omega

private theorem simplex_mem_succ {k n : ℕ} (i : Fin (k + 1) → ℕ) :
    i ∈ simplexSet (k + 1) (n + 1) ↔
      (∑ j : Fin k, i j.castSucc) + i (Fin.last k) + k ≤ n := by
  rw [simplex_mem_iff, Fin.sum_univ_castSucc]
  omega

private theorem simplexPoly_step {R : Type*} [CommRing R] (k n : ℕ)
    (A : Fin (k + 1) → R) :
    simplexPoly (k + 1) (n + 1) A =
      simplexPoly k n (fun j => A j.castSucc) +
        A (Fin.last k) * simplexPoly (k + 1) n A := by
  unfold simplexPoly
  rw [← Finset.sum_filter_add_sum_filter_not
    (simplexSet (k + 1) (n + 1))
    (fun i => i (Fin.last k) = 0)
    (fun i => ∏ j : Fin (k + 1), A j ^ i j)]
  apply congrArg₂ (· + ·)
  · symm
    refine Finset.sum_bij (fun i _ => extendVec i 0) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter, simplex_mem_succ]
      simpa only [extendVec_cast, extendVec_last, add_zero, and_true]
        using (simplex_mem_iff i).mp hi
    · intro i _ j _ hij
      funext l
      have h := congrFun hij l.castSucc
      simpa only [extendVec_cast] using h
    · intro i hi
      rw [Finset.mem_filter, simplex_mem_succ] at hi
      refine ⟨fun j : Fin k => i j.castSucc, ?_, ?_⟩
      · rw [simplex_mem_iff]
        have h := hi.1
        rw [hi.2, add_zero] at h
        exact h
      · rw [← hi.2]
        exact extendVec_recover i
    · intro i _
      rw [Fin.prod_univ_castSucc]
      simp only [extendVec_cast, extendVec_last, pow_zero, mul_one]
  · rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij
      (fun i _ => extendVec (fun j : Fin k => i j.castSucc) (i (Fin.last k) + 1))
      ?_ ?_ ?_ ?_
    · intro i hi
      rw [simplex_mem_iff, Fin.sum_univ_castSucc] at hi
      rw [Finset.mem_filter, simplex_mem_succ]
      simp only [extendVec_cast, extendVec_last]
      constructor <;> omega
    · intro i _ j _ hij
      have hl := congrFun hij (Fin.last k)
      simp only [extendVec_last] at hl
      have he : i (Fin.last k) = j (Fin.last k) := by omega
      have hc : (fun l : Fin k => i l.castSucc) =
          (fun l : Fin k => j l.castSucc) := by
        funext l
        have h := congrFun hij l.castSucc
        simpa only [extendVec_cast] using h
      calc
        i = extendVec (fun l : Fin k => i l.castSucc) (i (Fin.last k)) :=
          (extendVec_recover i).symm
        _ = extendVec (fun l : Fin k => j l.castSucc) (j (Fin.last k)) := by
          rw [hc, he]
        _ = j := extendVec_recover j
    · intro i hi
      rw [Finset.mem_filter, simplex_mem_succ] at hi
      refine ⟨extendVec (fun j : Fin k => i j.castSucc) (i (Fin.last k) - 1), ?_, ?_⟩
      · rw [simplex_mem_iff, Fin.sum_univ_castSucc]
        simp only [extendVec_cast, extendVec_last]
        omega
      · simp only [extendVec_cast, extendVec_last]
        rw [Nat.sub_add_cancel (by omega : 1 ≤ i (Fin.last k))]
        exact extendVec_recover i
    · intro i _
      simp only [Fin.prod_univ_castSucc, extendVec_cast, extendVec_last, pow_succ]
      ac_rfl

private def pairProd {R : Type*} [CommRing R] {m : ℕ}
    (A : Fin m → R) (p : Fin m → Prop) [DecidablePred p] : R :=
  ∏ i : Fin m, ∏ j : Fin m, if i < j ∧ p i ∧ p j then A i - A j else 1

private theorem masked_prod {ι R : Type*} [Fintype ι] [CommRing R]
    (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    (hs : ∀ i, i ∈ s ↔ p i) (f : ι → R) :
    (∏ i ∈ s, f i) = ∏ i, if p i then f i else 1 := by
  have he : s = Finset.univ.filter p := by
    ext i
    simp [hs]
  rw [he, Finset.prod_filter]

private theorem vandProd_pair {R : Type*} [CommRing R] (k : ℕ)
    (A : Fin (k + 1) → R) :
    vandProd k A = pairProd A (fun _ => True) := by
  unfold vandProd pairProd
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [masked_prod (Finset.Ioi i) (fun j => i < j) (by simp)]
  simp

private theorem vandOmit_pair {R : Type*} [CommRing R] (k : ℕ)
    (A : Fin (k + 1) → R) (m : Fin (k + 1)) :
    vandOmit k A m = pairProd A (fun i => i ≠ m) := by
  unfold vandOmit pairProd
  rw [masked_prod (Finset.univ.erase m) (fun i => i ≠ m) (by simp)]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ≠ m
  · rw [if_pos hi]
    rw [masked_prod ((Finset.Ioi i).erase m)
      (fun j => i < j ∧ j ≠ m) (by simp [and_comm])]
    have he : ∀ j : Fin (k + 1), (i ≠ m ∧ j ≠ m) ↔ j ≠ m :=
      fun _ => ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
    simp only [he]
  · simp [hi]

private theorem pairProd_step {R : Type*} [CommRing R] {m : ℕ}
    (A : Fin (m + 1) → R) (p : Fin (m + 1) → Prop) [DecidablePred p] :
    pairProd A p =
      pairProd (fun i : Fin m => A i.castSucc) (fun i => p i.castSucc) *
        ∏ i : Fin m, if p i.castSucc ∧ p (Fin.last m) then
          A i.castSucc - A (Fin.last m) else 1 := by
  unfold pairProd
  rw [Fin.prod_univ_castSucc]
  have hn : ∀ j : Fin (m + 1), ¬ Fin.last m < j :=
    fun j => not_lt.mpr (Fin.le_last j)
  simp only [hn, false_and, if_false, Finset.prod_const_one, mul_one]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_castSucc]
  have hc : ∀ a b : Fin m, a.castSucc < b.castSucc ↔ a < b :=
    fun _ _ => Iff.rfl
  simp only [hc, Fin.castSucc_lt_last, true_and]

private theorem vandProd_step {R : Type*} [CommRing R] (k : ℕ)
    (A : Fin (k + 2) → R) :
    vandProd (k + 1) A =
      vandProd k (fun i => A i.castSucc) *
        ∏ i : Fin (k + 1), (A i.castSucc - A (Fin.last (k + 1))) := by
  rw [vandProd_pair, pairProd_step, vandProd_pair]
  simp

private theorem vandOmit_last {R : Type*} [CommRing R] (k : ℕ)
    (A : Fin (k + 2) → R) :
    vandOmit (k + 1) A (Fin.last (k + 1)) =
      vandProd k (fun i => A i.castSucc) := by
  rw [vandOmit_pair, pairProd_step, vandProd_pair]
  have hn : ∀ i : Fin (k + 1), i.castSucc ≠ Fin.last (k + 1) :=
    fun i => (Fin.castSucc_lt_last i).ne
  simp [pairProd, hn]

private theorem vandOmit_cast {R : Type*} [CommRing R] (k : ℕ)
    (A : Fin (k + 2) → R) (m : Fin (k + 1)) :
    vandOmit (k + 1) A m.castSucc =
      vandOmit k (fun i => A i.castSucc) m *
        ∏ i ∈ Finset.univ.erase m, (A i.castSucc - A (Fin.last (k + 1))) := by
  rw [vandOmit_pair, pairProd_step, vandOmit_pair]
  rw [masked_prod (Finset.univ.erase m) (fun i => i ≠ m) (by simp)]
  have hn : Fin.last (k + 1) ≠ m.castSucc := (Fin.castSucc_lt_last m).ne'
  have hc : ∀ i : Fin (k + 1), i.castSucc ≠ m.castSucc ↔ i ≠ m := by
    intro i
    simp
  have he : ∀ i : Fin (k + 1),
      (i ≠ m ∧ Fin.last (k + 1) ≠ m.castSucc) ↔ i ≠ m :=
    fun _ => ⟨fun h => h.1, fun h => ⟨h, hn⟩⟩
  simp only [pairProd, hc, he]

private theorem interpolation_aux {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (B w : ι → R) (x D : R) (k : ℕ)
    (hz : ∀ r : ℕ, r < k → (∑ i, w i * B i ^ r) = 0)
    (hd : (∑ i, w i * B i ^ k) = D) (s : Finset ι) :
    ∃ Q : ι → R,
      (∀ i ∈ s, Q i = ∏ j ∈ s.erase i, (B j - x)) ∧
      ∀ r : ℕ, r + s.card ≤ k + 1 →
        (∑ i, w i * B i ^ r * Q i) =
          if r + s.card = k + 1 ∧ 0 < s.card then
            (-1 : R) ^ (s.card - 1) * D else 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, ?_, ?_⟩
    · simp
    · intro r _
      simp
  | @insert a s ha ih =>
    obtain ⟨Q, hQ, hsum⟩ := ih
    refine ⟨fun i => (B a - B i) * Q i + ∏ j ∈ s, (B j - x), ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with he | hi
      · subst i
        simp [ha]
      · have hne : a ≠ i := by
          intro he
          subst i
          exact ha hi
        have he : (insert a s).erase i = insert a (s.erase i) := by
          ext j
          by_cases hj : j = a
          · subst j
            simp [hne]
          · simp [hj]
        change (B a - B i) * Q i + (∏ j ∈ s, (B j - x)) = _
        rw [he, Finset.prod_insert (by simp [ha]), hQ i hi]
        rw [← Finset.mul_prod_erase s (fun j => B j - x) hi]
        rw [← add_mul, sub_add_sub_cancel]
    · intro r hr
      rw [Finset.card_insert_of_notMem ha] at hr ⊢
      have h1 := hsum r (by omega)
      have h2 := hsum (r + 1) (by omega)
      rw [if_neg (by omega)] at h1
      calc
        (∑ i, w i * B i ^ r *
            ((B a - B i) * Q i + ∏ j ∈ s, (B j - x))) =
            B a * (∑ i, w i * B i ^ r * Q i) -
              (∑ i, w i * B i ^ (r + 1) * Q i) +
              (∏ j ∈ s, (B j - x)) * (∑ i, w i * B i ^ r) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_add, sub_mul, mul_sub, pow_succ]
          apply congrArg₂ (· + ·)
          · apply congrArg₂ (· - ·) <;> ac_rfl
          · ac_rfl
        _ = _ := by
          rw [h1, h2, mul_zero, zero_sub]
          by_cases hlt : r < k
          · rw [hz r hlt, mul_zero, add_zero]
            by_cases he : r + (s.card + 1) = k + 1
            · rw [if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel]
              have hp : (-1 : R) ^ s.card =
                  (-1 : R) ^ (s.card - 1) * (-1) := by
                rw [← pow_succ, Nat.sub_add_cancel (by omega)]
              rw [hp, mul_neg_one, neg_mul]
            · rw [if_neg (by omega), if_neg (by omega), neg_zero]
          · have he : r = k := by omega
            have hs : s = ∅ := Finset.card_eq_zero.mp (by omega)
            subst r
            subst s
            simp [hd]

private def alternant {R : Type*} [CommRing R] (k n : ℕ)
    (A : Fin (k + 1) → R) : R :=
  ∑ j : Fin (k + 1), ((-1 : R) ^ j.val * vandOmit k A j) * A j ^ n

private theorem alternant_split {R : Type*} [CommRing R] (k n : ℕ)
    (A : Fin (k + 2) → R) :
    alternant (k + 1) n A =
      (∑ j : Fin (k + 1),
        ((-1 : R) ^ j.val * vandOmit k (fun i => A i.castSucc) j) *
          A j.castSucc ^ n *
          ∏ i ∈ Finset.univ.erase j, (A i.castSucc - A (Fin.last (k + 1)))) +
      ((-1 : R) ^ (k + 1) * vandProd k (fun i => A i.castSucc)) *
        A (Fin.last (k + 1)) ^ n := by
  unfold alternant
  rw [Fin.sum_univ_castSucc, vandOmit_last]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [vandOmit_cast]
    simp only [Fin.val_castSucc]
    ac_rfl
  · rfl

private theorem alternant_zero {R : Type*} [CommRing R] (k : ℕ)
    (A : Fin (k + 2) → R)
    (ih : ∀ r : ℕ,
      vandProd k (fun i => A i.castSucc) *
        simplexPoly k r (fun j => A j.succ.castSucc) =
          alternant k r (fun i => A i.castSucc)) :
    alternant (k + 1) 0 A = 0 := by
  let B : Fin (k + 1) → R := fun i => A i.castSucc
  let x := A (Fin.last (k + 1))
  let w : Fin (k + 1) → R := fun j => (-1 : R) ^ j.val * vandOmit k B j
  have hz : ∀ r : ℕ, r < k → (∑ i, w i * B i ^ r) = 0 := by
    intro r hr
    change alternant k r B = 0
    rw [← ih r, simplexPoly_lt _ hr, mul_zero]
  have hd : (∑ i, w i * B i ^ k) = vandProd k B := by
    change alternant k k B = vandProd k B
    rw [← ih k, simplexPoly_diag, mul_one]
  obtain ⟨Q, hQ, hsum⟩ :=
    interpolation_aux B w x (vandProd k B) k hz hd Finset.univ
  have ht := hsum 0 (by simp)
  have hmain :
      (∑ j : Fin (k + 1), w j * B j ^ 0 *
        ∏ i ∈ Finset.univ.erase j, (B i - x)) =
        (-1 : R) ^ k * vandProd k B := by
    calc
      _ = ∑ j : Fin (k + 1), w j * B j ^ 0 * Q j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hQ j hj]
      _ = _ := by simpa using ht
  rw [alternant_split]
  change (∑ j : Fin (k + 1), w j * B j ^ 0 *
      ∏ i ∈ Finset.univ.erase j, (B i - x)) +
    ((-1 : R) ^ (k + 1) * vandProd k B) * x ^ 0 = 0
  rw [hmain, pow_zero, mul_one, pow_succ, mul_neg_one, neg_mul, add_neg_cancel]

private theorem weighted_step {R : Type*} [CommRing R] (w b x p : R) (n : ℕ) :
    w * b ^ (n + 1) * p =
      w * b ^ n * ((b - x) * p) + x * (w * b ^ n * p) := by
  rw [sub_mul, mul_sub]
  have he : x * (w * b ^ n * p) = w * b ^ n * (x * p) := by ac_rfl
  rw [he, sub_add_cancel, pow_succ]
  ac_rfl

private theorem alternant_step {R : Type*} [CommRing R] (k n : ℕ)
    (A : Fin (k + 2) → R) :
    alternant (k + 1) (n + 1) A =
      alternant k n (fun i => A i.castSucc) *
        (∏ i : Fin (k + 1), (A i.castSucc - A (Fin.last (k + 1)))) +
      A (Fin.last (k + 1)) * alternant (k + 1) n A := by
  rw [alternant_split k (n + 1), alternant_split k n, mul_add, ← add_assoc]
  apply congrArg₂ (· + ·)
  · unfold alternant
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i : Fin (k + 1) => A i.castSucc - A (Fin.last (k + 1)))
      (Finset.mem_univ j)]
    exact weighted_step _ _ _ _ _
  · rw [pow_succ (A (Fin.last (k + 1))) n]
    ac_rfl

private theorem vandermonde_aux {R : Type*} [CommRing R]
    (k n : ℕ) (A : Fin (k + 1) → R) (hA0 : A 0 = 1) :
    vandProd k A * simplexPoly k n (fun j => A j.succ) = alternant k n A := by
  induction k generalizing n with
  | zero =>
    rw [simplexPoly_zero_dim, mul_one, vandProd_pair]
    unfold alternant
    simp [vandOmit_pair, pairProd, Fin.sum_univ_succ, Fin.prod_univ_succ, hA0]
  | succ k ih =>
    have hb : (fun i : Fin (k + 1) => A i.castSucc) 0 = 1 := hA0
    have hsmall := fun r => ih r (fun i => A i.castSucc) hb
    induction n with
    | zero =>
      rw [simplexPoly_lt _ (Nat.zero_lt_succ k), mul_zero]
      exact (alternant_zero k A hsmall).symm
    | succ n ihn =>
      rw [simplexPoly_step, alternant_step, ← ihn, ← hsmall n, vandProd_step,
        mul_add]
      apply congrArg₂ (· + ·)
      · have he : (fun j : Fin k => A j.castSucc.succ) =
            (fun j : Fin k => A j.succ.castSucc) := by
          funext j
          rfl
        rw [he]
        ac_rfl
      · have he : (Fin.last k).succ = Fin.last (k + 1) := by
          apply Fin.ext
          rfl
        rw [he]
        ac_rfl

/-- Exact integer Vandermonde simplex identity (equation (3.1) of the paper):
in any commutative ring `R`, for `A : Fin (k + 1) → R` with `A 0 = 1`,
`D(A) * H_{n-k}(A_1, ..., A_k) = ∑_{j=0}^k (-1)^j A_j^n D_j(A)` for every `n : ℕ`. -/
theorem vandermonde_simplex_identity {R : Type*} [CommRing R]
    (k n : ℕ) (A : Fin (k + 1) → R) (hA0 : A 0 = 1) :
    vandProd k A * simplexPoly k n (fun j => A j.succ) =
      ∑ j : Fin (k + 1), (-1 : R) ^ (j : ℕ) * (A j) ^ n * vandOmit k A j := by
  rw [vandermonde_aux k n A hA0]
  unfold alternant
  refine Finset.sum_congr rfl fun j _ => ?_
  ac_rfl

/-- Shift operator `A_j f = f ∘ S_j` for `j : Fin k`, and `A_0 = id` on `X → Bit`. -/
def vertexOp {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (j : Fin (k + 1)) : (X → Bit) →+ (X → Bit) :=
  Fin.cases (AddMonoidHom.id (X → Bit))
    (fun i =>
      { toFun := fun f x => f (S i x)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }) j

/-- List of ordered pairs `(i, j)` with `i < j` in `Fin (k + 1)`. -/
def orderedPairs (k : ℕ) : List (Fin (k + 1) × Fin (k + 1)) :=
  (List.finRange (k + 1)).flatMap fun i =>
    ((List.finRange (k + 1)).filter fun j => i < j).map fun j => (i, j)

/-- Difference operator `D(A) = ∏_{0 ≤ i < j ≤ k} (A_i - A_j)` acting on `X → Bit`. -/
def diffOp {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) : (X → Bit) →+ (X → Bit) :=
  (orderedPairs k).foldl
    (fun op p => (vertexOp S p.1 - vertexOp S p.2).comp op)
    (AddMonoidHom.id (X → Bit))

/-- Omitted-factor difference operator `D_m(A)` acting on `X → Bit`. -/
def diffOpOmit {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (m : Fin (k + 1)) : (X → Bit) →+ (X → Bit) :=
  ((orderedPairs k).filter fun p => p.1 ≠ m ∧ p.2 ≠ m).foldl
    (fun op p => (vertexOp S p.1 - vertexOp S p.2).comp op)
    (AddMonoidHom.id (X → Bit))

private theorem finRange_prod {R : Type*} [CommMonoid R] (m : ℕ)
    (f : Fin m → R) :
    ((List.finRange m).map f).prod = ∏ i : Fin m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map,
      Fin.prod_univ_succ]
    exact congrArg (fun z => f 0 * z) (ih (fun i => f i.succ))

private theorem list_filter_prod {α R : Type*} [CommMonoid R]
    (l : List α) (p : α → Prop) [DecidablePred p] (f : α → R) :
    ((l.filter fun a => decide (p a)).map f).prod =
      (l.map fun a => if p a then f a else 1).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a <;> simp [h, ih]

private theorem list_flat_prod {α β R : Type*} [CommMonoid R]
    (l : List α) (g : α → List β) (f : β → R) :
    ((l.flatMap g).map f).prod =
      (l.map fun a => ((g a).map f).prod).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [List.flatMap_cons, ih]

private theorem orderedPairs_prod {R : Type*} [CommRing R] (k : ℕ)
    (A : Fin (k + 1) → R) (p : Fin (k + 1) → Prop) [DecidablePred p] :
    ((orderedPairs k).map (fun e =>
      if p e.1 ∧ p e.2 then A e.1 - A e.2 else 1)).prod = pairProd A p := by
  unfold orderedPairs pairProd
  rw [list_flat_prod, finRange_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [List.map_map, list_filter_prod _ (fun j => i < j), finRange_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : i < j <;> simp [h]

private abbrev BitEnd (X : Type*) := AddMonoid.End (X → Bit)

private def vertexEnd {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (i : Fin (k + 1)) : BitEnd X :=
  vertexOp S i

private theorem vertexEnd_comm {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (hcomm : ∀ i j x, S i (S j x) = S j (S i x))
    (i j : Fin (k + 1)) :
    vertexEnd S i * vertexEnd S j = vertexEnd S j * vertexEnd S i := by
  induction i using Fin.cases with
  | zero =>
    change (1 : BitEnd X) * vertexEnd S j = vertexEnd S j * 1
    rw [one_mul, mul_one]
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      change vertexEnd S i.succ * 1 = (1 : BitEnd X) * vertexEnd S i.succ
      rw [one_mul, mul_one]
    | succ j =>
      apply AddMonoidHom.ext
      intro f
      funext x
      change f (S j (S i x)) = f (S i (S j x))
      rw [hcomm j i x]

private def centralSubring {ι T : Type*} [Ring T] (v : ι → T) : Subring T where
  carrier := {a |
    (∀ i, a * v i = v i * a) ∧
    ∀ b : T, (∀ i, b * v i = v i * b) → a * b = b * a}
  zero_mem' := by
    constructor
    · intro i
      rw [zero_mul, mul_zero]
    · intro b _
      rw [zero_mul, mul_zero]
  one_mem' := by
    constructor
    · intro i
      rw [one_mul, mul_one]
    · intro b _
      rw [one_mul, mul_one]
  add_mem' := by
    intro a b ha hb
    constructor
    · intro i
      rw [add_mul, mul_add, ha.1 i, hb.1 i]
    · intro c hc
      rw [add_mul, mul_add, ha.2 c hc, hb.2 c hc]
  neg_mem' := by
    intro a ha
    constructor
    · intro i
      rw [neg_mul, mul_neg, ha.1 i]
    · intro b hb
      rw [neg_mul, mul_neg, ha.2 b hb]
  mul_mem' := by
    intro a b ha hb
    constructor
    · intro i
      rw [mul_assoc, hb.1 i, ← mul_assoc, ha.1 i, mul_assoc]
    · intro c hc
      rw [mul_assoc, hb.2 c hc, ← mul_assoc, ha.2 c hc, mul_assoc]

private instance centralSubringCommRing {ι T : Type*} [Ring T] (v : ι → T) :
    CommRing ↥(centralSubring v) :=
  { (inferInstance : Ring ↥(centralSubring v)) with
    mul_comm := fun a b => Subtype.ext (a.property.2 b.val b.property.1) }

private abbrev OpRing {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) :=
  ↥(centralSubring (vertexEnd S))

private def opVertex {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (hcomm : ∀ i j x, S i (S j x) = S j (S i x))
    (j : Fin (k + 1)) : OpRing S :=
  ⟨vertexEnd S j, vertexEnd_comm S hcomm j, fun b hb => (hb j).symm⟩

private def opHom {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (a : OpRing S) : (X → Bit) →+ (X → Bit) :=
  a.val

private def opEval {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (f : X → Bit) (x : X) : OpRing S →+ Bit where
  toFun a := opHom S a f x
  map_zero' := rfl
  map_add' := fun _ _ => rfl

private theorem opVertex_zero {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (hcomm : ∀ i j x, S i (S j x) = S j (S i x)) :
    opVertex S hcomm 0 = 1 := by
  apply Subtype.ext
  rfl

private theorem op_neg_one {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) :
    (-1 : OpRing S) = 1 := by
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro f
  funext x
  exact Bit.neg_eq_self (f x)

private theorem op_fold_pairs {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (hcomm : ∀ i j x, S i (S j x) = S j (S i x))
    (l : List (Fin (k + 1) × Fin (k + 1))) (d : OpRing S) :
    l.foldl (fun op p => (vertexOp S p.1 - vertexOp S p.2).comp op) (opHom S d) =
      opHom S (d * (l.map fun p =>
        opVertex S hcomm p.1 - opVertex S hcomm p.2).prod) := by
  induction l generalizing d with
  | nil => simp
  | cons p l ih =>
    rw [List.foldl_cons, List.map_cons, List.prod_cons]
    let a := opVertex S hcomm p.1 - opVertex S hcomm p.2
    calc
      _ = opHom S ((a * d) * (l.map fun q =>
          opVertex S hcomm q.1 - opVertex S hcomm q.2).prod) :=
        ih (a * d)
      _ = _ := by
        unfold a
        rw [mul_comm _ d, mul_assoc]

private theorem op_vandProd {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (hcomm : ∀ i j x, S i (S j x) = S j (S i x)) :
    opHom S (vandProd k (opVertex S hcomm)) = diffOp S := by
  rw [vandProd_pair, ← orderedPairs_prod]
  have h := op_fold_pairs S hcomm (orderedPairs k) 1
  rw [one_mul] at h
  simp only [and_self, if_true]
  exact h.symm

private theorem op_vandOmit {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (hcomm : ∀ i j x, S i (S j x) = S j (S i x))
    (m : Fin (k + 1)) :
    opHom S (vandOmit k (opVertex S hcomm) m) = diffOpOmit S m := by
  rw [vandOmit_pair, ← orderedPairs_prod]
  have h := op_fold_pairs S hcomm
    ((orderedPairs k).filter fun p => p.1 ≠ m ∧ p.2 ≠ m) 1
  rw [one_mul, list_filter_prod (orderedPairs k)
    (fun p => p.1 ≠ m ∧ p.2 ≠ m)] at h
  exact h.symm

private theorem op_pow_apply {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (hcomm : ∀ i j x, S i (S j x) = S j (S i x))
    (j : Fin k) (n : ℕ) (f : X → Bit) (x : X) :
    opHom S (opVertex S hcomm j.succ ^ n) f x = f ((S j)^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Function.iterate_succ_apply]
    exact ih (S j x)

private theorem perm_pow_apply {X : Type*} [MeasurableSpace X]
    (T : X ≃ᵐ X) (n : ℕ) (x : X) :
    ((T : Equiv.Perm X) ^ n) x = T^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Function.iterate_succ_apply]
    exact ih (T x)

private theorem op_list_apply {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (hcomm : ∀ i j x, S i (S j x) = S j (S i x))
    (i : Fin k → ℕ) (l : List (Fin k)) (f : X → Bit) (x : X) :
    opHom S (l.map fun j => opVertex S hcomm j.succ ^ i j).prod f x =
      f (l.foldl (fun y j => ((S j : Equiv.Perm X) ^ (i j : ℤ)) y) x) := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, List.foldl_cons]
    change opHom S (opVertex S hcomm j.succ ^ i j)
      (opHom S (l.map fun a => opVertex S hcomm a.succ ^ i a).prod f) x = _
    rw [op_pow_apply, ih, zpow_natCast, perm_pow_apply]

private theorem op_monomial_apply {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (hcomm : ∀ i j x, S i (S j x) = S j (S i x))
    (i : Fin k → ℕ) (f : X → Bit) (x : X) :
    opHom S (∏ j : Fin k, opVertex S hcomm j.succ ^ i j) f x =
      f (actZ S (fun j => (i j : ℤ)) x) := by
  rw [← finRange_prod]
  exact op_list_apply S hcomm i (List.finRange k) f x

/-- Pointwise evaluation of (3.1) on commuting automorphisms `S`:
if `diffOp S u = c`, then the simplex parity `L_n` of the orbit array of `c`
decomposes into an initial factor and `k` endpoint factors. -/
theorem simplexParity_of_diffOp {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (hcomm : ∀ i j x, S i (S j x) = S j (S i x))
    (u c : X → Bit) (huc : diffOp S u = c) (n : ℕ) (x : X) :
    simplexParity k n (orbitArray S c x) =
      diffOpOmit S 0 u x + ∑ j : Fin k, diffOpOmit S j.succ u ((S j)^[n] x) := by
  trans opEval S u x
    (simplexPoly k n (fun j => opVertex S hcomm j.succ) *
      vandProd k (opVertex S hcomm))
  · unfold simplexParity simplexPoly
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change c (actZ S (fun j => (i j : ℤ)) x) =
      opHom S (∏ j : Fin k, opVertex S hcomm j.succ ^ i j)
        (opHom S (vandProd k (opVertex S hcomm)) u) x
    rw [op_monomial_apply, op_vandProd, huc]
  · rw [mul_comm, vandermonde_simplex_identity k n (opVertex S hcomm)
      (opVertex_zero S hcomm), map_sum]
    simp only [op_neg_one S, one_pow, one_mul]
    rw [Fin.sum_univ_succ, opVertex_zero S hcomm, one_pow, one_mul]
    apply congrArg₂ (· + ·)
    · change opHom S (vandOmit k (opVertex S hcomm) 0) u x = _
      rw [op_vandOmit]
    · refine Finset.sum_congr rfl fun j _ => ?_
      change opHom S (opVertex S hcomm j.succ ^ n)
        (opHom S (vandOmit k (opVertex S hcomm) j.succ) u) x = _
      rw [op_pow_apply, op_vandOmit]

private theorem bitSign_add_aux (a b : Bit) :
    bitSign (a + b) = bitSign a * bitSign b := by
  have h : (1 : Bit) ≠ 0 := by decide
  rcases Bit.eq_zero_or_one a with ha | ha <;>
    rcases Bit.eq_zero_or_one b with hb | hb <;>
    subst a <;> subst b <;> simp [bitSign, Bit.add_self, h]

private theorem bitSign_sum_aux {ι : Type*} (s : Finset ι) (f : ι → Bit) :
    bitSign (∑ i ∈ s, f i) = ∏ i ∈ s, bitSign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bitSign]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, bitSign_add_aux, ih]

/-- Multiplicative sign factorization from `simplexParity_of_diffOp`:
`(-1)^{L_n(orbitArray S c x)} = (-1)^{D_0 u (x)} * ∏_{j=1}^k (-1)^{D_j u (S_j^n x)}`. -/
theorem bitSign_simplexParity_of_diffOp {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (hcomm : ∀ i j x, S i (S j x) = S j (S i x))
    (u c : X → Bit) (huc : diffOp S u = c) (n : ℕ) (x : X) :
    bitSign (simplexParity k n (orbitArray S c x)) =
      bitSign (diffOpOmit S 0 u x) *
        ∏ j : Fin k, bitSign (diffOpOmit S j.succ u ((S j)^[n] x)) := by
  rw [simplexParity_of_diffOp S hcomm u c huc n x, bitSign_add_aux,
    bitSign_sum_aux]

end SimplexParity
end
