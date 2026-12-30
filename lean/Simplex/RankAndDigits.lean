-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Int.ModEq

@[expose] public section
noncomputable section
open Finset BigOperators Filter Topology Set
namespace SimplexParity

/-- Pigeonhole block-sum divisibility (Section 4):
among any `q ≥ 1` integers, some nonempty consecutive sum is divisible by `q`. -/
theorem exists_subarray_sum_dvd {q : ℕ} (hq : 1 ≤ q) (a : Fin q → ℤ) :
    ∃ l r : ℕ, l < r ∧ r ≤ q ∧
      (q : ℤ) ∣ ∑ i ∈ Finset.univ.filter (fun i : Fin q => l ≤ i.1 ∧ i.1 < r), a i := by
  let I (t : Fin (q + 1)) :=
    Finset.univ.filter (fun i : Fin q => i.1 < t.1)
  let S (t : Fin (q + 1)) : ℤ := ∑ i ∈ I t, a i
  have hq' : (0 : ℤ) < q := by omega
  have hnonneg (t : Fin (q + 1)) : 0 ≤ S t % (q : ℤ) :=
    Int.emod_nonneg _ hq'.ne'
  have hlt (t : Fin (q + 1)) : S t % (q : ℤ) < q :=
    Int.emod_lt_of_pos _ hq'
  let f : Fin (q + 1) → Fin q := fun t =>
    ⟨(S t % (q : ℤ)).toNat, by
      have := hlt t
      omega⟩
  obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (show Fintype.card (Fin q) < Fintype.card (Fin (q + 1)) by simp)
  obtain ⟨l, r, hlr, heq⟩ :
      ∃ l r : Fin (q + 1), l < r ∧ f l = f r := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y, h, he⟩
    · exact ⟨y, x, h, he.symm⟩
  have hlr' : l.1 < r.1 := hlr
  refine ⟨l.1, r.1, hlr', by omega, ?_⟩
  have hval := congrArg Fin.val heq
  change (S l % (q : ℤ)).toNat = (S r % (q : ℤ)).toNat at hval
  have hmod : S l % (q : ℤ) = S r % (q : ℤ) := by
    have := hnonneg l
    have := hnonneg r
    omega
  have hsub : I l ⊆ I r := by
    intro i hi
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  have hdiff :
      I r \ I l =
        Finset.univ.filter (fun i : Fin q => l.1 ≤ i.1 ∧ i.1 < r.1) := by
    ext i
    simp only [I, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and, not_lt]
    exact and_comm
  have hsum : (∑ i ∈ I r \ I l, a i) = S r - S l := by
    apply eq_sub_of_add_eq
    exact Finset.sum_sdiff hsub
  rw [← hdiff, hsum]
  refine ⟨S r / (q : ℤ) - S l / (q : ℤ), ?_⟩
  rw [mul_sub]
  have hr := Int.emod_add_mul_ediv (S r) (q : ℤ)
  have hl := Int.emod_add_mul_ediv (S l) (q : ℤ)
  omega

/-- Sublattice-packed binary field `w'` placing `w(a)` at `m * a + r` and `0` elsewhere
(Section 3.2). -/
def packField {k m : ℕ} (_hm : 1 ≤ m) (r : Fin k → Fin m) (w : BinField k) : BinField k :=
  fun g =>
    if ∀ j : Fin k, g j % (m : ℤ) = (r j : ℤ) then
      w (fun j => g j / (m : ℤ))
    else 0

private theorem mem_simplexSet_iff {k n : ℕ} (x : Fin k → ℕ) :
    x ∈ simplexSet k n ↔ (∑ j : Fin k, x j) + k ≤ n := by
  unfold simplexSet
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [Fintype.mem_piFinset]
  intro j
  rw [Finset.mem_range]
  have hj : x j ≤ ∑ i : Fin k, x i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (x i)) (Finset.mem_univ j)
  omega

private theorem rem_add_mul_div {m : ℕ} (hm : 1 ≤ m)
    (x t : ℕ) (hx : x < m) :
    (x + m * t) / m = t := by
  apply Nat.le_antisymm
  · apply Nat.lt_succ_iff.mp
    rw [Nat.div_lt_iff_lt_mul hm, Nat.succ_mul, Nat.mul_comm t m]
    omega
  · rw [Nat.le_div_iff_mul_le hm, Nat.mul_comm t m]
    omega

/-- Exact simplex parity identity for scalar sublattice packing (Section 3.2):
for `n ≥ k + ∑_i r_i`, `L_n(w') = L_{k + ⌊(n - k - ∑_i r_i) / m⌋}(w)`. -/
theorem packField_simplexParity {k m : ℕ} (hm : 1 ≤ m)
    (r : Fin k → Fin m) (w : BinField k) (n : ℕ)
    (hn : k + ∑ j : Fin k, (r j).1 ≤ n) :
    simplexParity k n (packField hm r w) =
      simplexParity k (k + (n - k - ∑ j : Fin k, (r j).1) / m) w := by
  classical
  let e : (Fin k → ℕ) → (Fin k → ℕ) :=
    fun x j => (r j).1 + m * x j
  let N := k + (n - k - ∑ j : Fin k, (r j).1) / m
  have hdiv (x : Fin k → ℕ) (j : Fin k) :
      e x j / m = x j :=
    rem_add_mul_div hm _ _ (r j).isLt
  have hmod (x : Fin k → ℕ) (j : Fin k) :
      e x j % m = (r j).1 := by
    simp [e, Nat.mod_eq_of_lt (r j).isLt]
  have hinj : Function.Injective e := by
    intro x y h
    funext j
    have hh := congrArg (fun z : Fin k → ℕ => z j / m) h
    simpa only [hdiv] using hh
  have hmem (x : Fin k → ℕ) :
      e x ∈ simplexSet k n ↔ x ∈ simplexSet k N := by
    rw [mem_simplexSet_iff, mem_simplexSet_iff]
    dsimp only [N, e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hd :
        (∑ j : Fin k, x j) ≤ (n - k - ∑ j : Fin k, (r j).1) / m ↔
          (∑ j : Fin k, x j) * m ≤ n - k - ∑ j : Fin k, (r j).1 :=
      Nat.le_div_iff_mul_le hm
    rw [Nat.mul_comm _ m] at hd
    omega
  have hfield (x : Fin k → ℕ) :
      packField hm r w (fun j => (e x j : ℤ)) =
        w (fun j => (x j : ℤ)) := by
    have hres : ∀ j : Fin k, (e x j : ℤ) % (m : ℤ) = (r j : ℤ) := by
      intro j
      rw [← Int.natCast_emod, hmod]
    unfold packField
    rw [if_pos hres]
    congr 1
    funext j
    rw [← Int.natCast_ediv, hdiv]
  unfold simplexParity
  symm
  change (∑ x ∈ simplexSet k N, w (fun j => (x j : ℤ))) = _
  calc
    _ = ∑ i ∈ (simplexSet k N).image e,
          packField hm r w (fun j => (i j : ℤ)) := by
      rw [Finset.sum_image hinj.injOn]
      exact Finset.sum_congr rfl (fun x _ => (hfield x).symm)
    _ = ∑ i ∈ simplexSet k n,
          packField hm r w (fun j => (i j : ℤ)) := by
      apply Finset.sum_subset
      · intro i hi
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
        exact (hmem x).mpr hx
      · intro i hi hnot
        unfold packField
        apply if_neg
        intro hres
        let x : Fin k → ℕ := fun j => i j / m
        have hex : e x = i := by
          funext j
          have hj := hres j
          rw [← Int.natCast_emod] at hj
          have hj' : i j % m = (r j).1 := by exact_mod_cast hj
          change (r j).1 + m * (i j / m) = i j
          rw [← hj', Nat.mod_add_div]
        apply hnot
        exact Finset.mem_image.mpr
          ⟨x, (hmem x).mp (by rw [hex]; exact hi), hex⟩

private def initialSum (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, f i

private theorem initialSum_succ (f : ℕ → ℝ) (n : ℕ) :
    initialSum f (n + 1) = initialSum f n + f (n + 1) := by
  have he : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold initialSum
  rw [he, Finset.sum_insert (by simp), add_comm]

private theorem initialSum_bound (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1)
    (n l : ℕ) :
    |initialSum f (n + l) - initialSum f n| ≤ (l : ℝ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc, initialSum_succ, Nat.cast_succ]
    rw [show initialSum f (n + l) + f (n + l + 1) - initialSum f n =
      (initialSum f (n + l) - initialSum f n) + f (n + l + 1) by ring]
    exact (abs_add_le _ _).trans (add_le_add ih (hf _))

private theorem const_div_nat_tendsto (c : ℝ) :
    Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private theorem bounded_div_tendsto {t : ℕ → ℕ} (ht : Tendsto t atTop atTop)
    (u : ℕ → ℝ) (C : ℝ) (hu : ∀ n, |u n| ≤ C) :
    Tendsto (fun n => u n / (t n : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero_norm ?_ ((const_div_nat_tendsto C).comp ht)
  intro n
  change ‖u n / (t n : ℝ)‖ ≤ C / (t n : ℝ)
  rw [Real.norm_eq_abs, abs_div,
    abs_of_nonneg (show (0 : ℝ) ≤ (t n : ℝ) from Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (hu n) (Nat.cast_nonneg _)

private theorem block_mean_iff (P : ℕ → ℝ)
    (hP : ∀ n l : ℕ, |P (n + l) - P n| ≤ (l : ℝ))
    (s m : ℕ) (hm : 1 ≤ m) (L : ℝ) :
    Tendsto (fun n : ℕ => (1 / (n : ℝ)) * P n) atTop (𝓝 L) ↔
      Tendsto (fun n : ℕ => (P (s + m * n) - P s) / (n : ℝ))
        atTop (𝓝 ((m : ℝ) * L)) := by
  simp only [one_div, inv_mul_eq_div]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  constructor
  · intro h
    have hi : Tendsto (fun n : ℕ => s + m * n) atTop atTop := by
      refine tendsto_atTop.2 fun B => ?_
      filter_upwards [eventually_ge_atTop B] with n hn
      have hmn : n ≤ m * n := by
        simpa only [one_mul] using Nat.mul_le_mul_right n hm
      omega
    have hd : Tendsto (fun n : ℕ => (s : ℝ) / (n : ℝ) + (m : ℝ))
        atTop (𝓝 (m : ℝ)) := by
      simpa only [zero_add] using
        (const_div_nat_tendsto (s : ℝ)).add
          (tendsto_const_nhds (x := (m : ℝ)))
    have hlim := (hd.mul (h.comp hi)).sub (const_div_nat_tendsto (P s))
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hsn : (↑(s + m * n) : ℝ) ≠ 0 := by
      have hmn : 0 < m * n := Nat.mul_pos hm hn
      exact_mod_cast (show s + m * n ≠ 0 by omega)
    have hratio :
        (s : ℝ) / (n : ℝ) + (m : ℝ) =
          (↑(s + m * n) : ℝ) / (n : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul, add_div, mul_div_cancel_right₀ _ hn0]
    change ((s : ℝ) / (n : ℝ) + (m : ℝ)) *
        (P (s + m * n) / (↑(s + m * n) : ℝ)) - P s / (n : ℝ) =
      (P (s + m * n) - P s) / (n : ℝ)
    rw [hratio, sub_div]
    field_simp
  · intro h
    let t : ℕ → ℕ := fun n => (n - s) / m
    let r : ℕ → ℕ := fun n => (n - s) % m
    have ht : Tendsto t atTop atTop := by
      refine tendsto_atTop.2 fun B => ?_
      filter_upwards [eventually_ge_atTop (s + B * m)] with n hn
      change B ≤ (n - s) / m
      rw [Nat.le_div_iff_mul_le hm]
      omega
    have hr (n : ℕ) : r n < m := Nat.mod_lt _ hm
    have herr := bounded_div_tendsto ht
      (fun n => P (s + m * t n + r n) - P (s + m * t n))
      (m : ℝ) (by
        intro n
        exact (hP _ _).trans (by exact_mod_cast (hr n).le))
    have hnum : Tendsto (fun n =>
        (P (s + m * t n + r n) - P (s + m * t n)) / (t n : ℝ) +
        ((P (s + m * t n) - P s) / (t n : ℝ) + P s / (t n : ℝ)))
        atTop (𝓝 ((m : ℝ) * L)) := by
      simpa only [Function.comp_def, add_zero, zero_add] using
        herr.add ((h.comp ht).add ((const_div_nat_tendsto (P s)).comp ht))
    have hoff := bounded_div_tendsto ht
      (fun n => (↑(s + r n) : ℝ)) (↑(s + m) : ℝ) (by
        intro n
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast Nat.add_le_add_left (hr n).le s)
    have hden : Tendsto (fun n =>
        (↑(s + r n) : ℝ) / (t n : ℝ) + (m : ℝ)) atTop (𝓝 (m : ℝ)) := by
      simpa only [zero_add] using
        hoff.add (tendsto_const_nhds (x := (m : ℝ)))
    have hlim := hnum.div hden hm0
    rw [mul_comm (m : ℝ) L, mul_div_cancel_right₀ _ hm0] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop s,
      ht.eventually (eventually_ge_atTop 1)] with n hn htn
    have ht0 : (t n : ℝ) ≠ 0 := by
      exact_mod_cast (show t n ≠ 0 by omega)
    have hdec : s + m * t n + r n = n := by
      have he := Nat.mod_add_div (n - s) m
      dsimp only [t, r]
      omega
    have hn0 : (n : ℝ) ≠ 0 := by
      have hp := Nat.mul_pos hm htn
      exact_mod_cast (show n ≠ 0 by omega)
    have hratio :
        (↑(s + r n) : ℝ) / (t n : ℝ) + (m : ℝ) =
          (n : ℝ) / (t n : ℝ) := by
      calc
        _ = (↑(s + r n + m * t n) : ℝ) / (t n : ℝ) := by
          simp only [Nat.cast_add, Nat.cast_mul, add_div, mul_div_cancel_right₀ _ ht0]
        _ = _ := by rw [show s + r n + m * t n = n by omega]
    change ((P (s + m * t n + r n) - P (s + m * t n)) / (t n : ℝ) +
        ((P (s + m * t n) - P s) / (t n : ℝ) + P s / (t n : ℝ))) /
        ((↑(s + r n) : ℝ) / (t n : ℝ) + (m : ℝ)) =
      P n / (n : ℝ)
    rw [← add_div, sub_add_cancel, ← add_div, sub_add_cancel, hdec, hratio]
    field_simp

private theorem bitSign_abs_le (b : Bit) : |bitSign b| ≤ 1 := by
  unfold bitSign
  split <;> simp

/-- Packing preserves convergence of simplex averages (and preserves divergence):
`simplexAvg k · (packField hm r w)` converges iff `simplexAvg k · w` converges. -/
theorem packField_simplexAvg_converges_iff {k m : ℕ} (hm : 1 ≤ m)
    (r : Fin k → Fin m) (w : BinField k) :
    (∃ L : ℝ, Tendsto (fun N => simplexAvg k N (packField hm r w)) atTop (𝓝 L)) ↔
      (∃ L : ℝ, Tendsto (fun N => simplexAvg k N w) atTop (𝓝 L)) := by
  let f : ℕ → ℝ := fun n => bitSign (simplexParity k n (packField hm r w))
  let g : ℕ → ℝ := fun n => bitSign (simplexParity k n w)
  let s := k + (∑ j : Fin k, (r j).1) + (m - 1)
  have hf : ∀ n, |f n| ≤ 1 := fun _ => bitSign_abs_le _
  have hg : ∀ n, |g n| ≤ 1 := fun _ => bitSign_abs_le _
  have hstep (t i : ℕ) (hi : i < m) :
      f (s + m * t + i + 1) = g (k + t + 1) := by
    dsimp only [f, g]
    rw [packField_simplexParity hm r w _ (by dsimp only [s]; omega)]
    have he :
        s + m * t + i + 1 - k - (∑ j : Fin k, (r j).1) =
          i + m * (t + 1) := by
      dsimp only [s]
      rw [Nat.mul_succ]
      omega
    rw [he, rem_add_mul_div hm i (t + 1) hi, Nat.add_assoc]
  have hpart (t i : ℕ) (hi : i ≤ m) :
      initialSum f (s + m * t + i) =
        initialSum f (s + m * t) + (i : ℝ) * g (k + t + 1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc, initialSum_succ, ih (by omega),
        hstep t i (by omega), Nat.cast_succ]
      ring
  have hblock (t : ℕ) :
      initialSum f (s + m * t) - initialSum f s =
        (m : ℝ) * (initialSum g (k + t) - initialSum g k) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc s (m * t) m, hpart t m le_rfl,
        ← Nat.add_assoc k t 1, initialSum_succ]
      linarith
  apply exists_congr
  intro L
  change Tendsto (fun n : ℕ => (1 / (n : ℝ)) * initialSum f n) atTop (𝓝 L) ↔
    Tendsto (fun n : ℕ => (1 / (n : ℝ)) * initialSum g n) atTop (𝓝 L)
  have hgiff := block_mean_iff (initialSum g) (initialSum_bound g hg) k 1 le_rfl L
  simp only [one_mul, Nat.cast_one] at hgiff
  rw [block_mean_iff (initialSum f) (initialSum_bound f hf) s m hm L, hgiff]
  simp only [hblock, mul_div_assoc]
  constructor
  · intro h
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    simpa only [mul_comm (m : ℝ), mul_div_cancel_right₀ _ hm0] using
      h.div_const (m : ℝ)
  · intro h
    exact tendsto_const_nhds.mul h

/-- Scaled vertex digit sets `D_j = a * b^j * {0, e_1, ..., e_k}` used in Theorem 4.2. -/
def scaledVertexDigits (k a b : ℕ) (j : ℕ) : Finset (Lat k) :=
  Finset.univ.image fun v : Fin (k + 1) => ((a * b ^ j : ℕ) : ℤ) • vertexVec v

private def rowEval {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ)
    (x : Lat k) (i : Fin d) : ℝ :=
  ∑ j : Fin k, A i j * (x j : ℝ)

private theorem rowEval_sub {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ)
    (x y : Lat k) :
    rowEval A (x - y) = rowEval A x - rowEval A y := by
  funext i
  simp [rowEval, mul_sub, Finset.sum_sub_distrib]

private theorem rowEval_smul {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ)
    (c : ℤ) (x : Lat k) (i : Fin d) :
    rowEval A (c • x) i = (c : ℝ) * rowEval A x i := by
  simp only [rowEval, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem rowEval_sum {d k p : ℕ} (A : Matrix (Fin d) (Fin k) ℝ)
    (u : Fin p → Lat k) :
    rowEval A (∑ j : Fin p, u j) = ∑ j : Fin p, rowEval A (u j) := by
  funext i
  simp only [rowEval, Finset.sum_apply, Int.cast_sum, Finset.mul_sum]
  exact Finset.sum_comm

private theorem vertexVec_inj {k : ℕ} :
    Function.Injective (@vertexVec k) := by
  intro r s
  cases r using Fin.cases with
  | zero =>
    cases s using Fin.cases with
    | zero => exact fun _ => rfl
    | succ j =>
      intro h
      have hj := congrFun h j
      simp [vertexVec, basisVec] at hj
  | succ i =>
    cases s using Fin.cases with
    | zero =>
      intro h
      have hi := congrFun h i
      simp [vertexVec, basisVec] at hi
    | succ j =>
      intro h
      by_cases hij : i = j
      · subst j
        rfl
      · have hi := congrFun h i
        simp [vertexVec, basisVec, hij] at hi

private theorem vertexVec_entries {k : ℕ} (v : Fin (k + 1)) (i : Fin k) :
    vertexVec v i = 0 ∨ vertexVec v i = 1 := by
  cases v using Fin.cases with
  | zero => simp [vertexVec]
  | succ j =>
    by_cases h : i = j <;> simp [vertexVec, basisVec, h]

private theorem uniform_nat_bound {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ i, f i ≤ (n : ℝ) := by
  classical
  let t : ι → ℕ := fun i => Classical.choose (exists_nat_gt (f i))
  refine ⟨Finset.univ.sup t + 1, by omega, ?_⟩
  intro i
  have hi : f i < (t i : ℝ) :=
    Classical.choose_spec (exists_nat_gt (f i))
  have ht : t i ≤ Finset.univ.sup t :=
    Finset.le_sup (f := t) (Finset.mem_univ i)
  exact hi.le.trans (by exact_mod_cast (show t i ≤ Finset.univ.sup t + 1 by omega))

private theorem floor_close {x y : ℝ} (h : ⌊x⌋ = ⌊y⌋) :
    |x - y| < 1 := by
  have hx := Int.floor_le x
  have hy := Int.floor_le y
  have hx' := Int.lt_floor_add_one x
  have hy' := Int.lt_floor_add_one y
  rw [h] at hx hx'
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private theorem separated_digit_scales {d k : ℕ}
    (A : Matrix (Fin d) (Fin k) ℝ) (hsep : SeparatesVertices A) :
    ∃ a b : ℕ, 1 ≤ a ∧ 2 ≤ b ∧
      ∀ j : ℕ, ∀ x ∈ scaledVertexDigits k a b j,
        ∀ y ∈ scaledVertexDigits k a b j,
          (∀ i : Fin d,
            |rowEval A x i - rowEval A y i| ≤
              (b : ℝ) ^ j * ((b : ℝ) - 1)) ∧
          (x ≠ y → ∃ i : Fin d,
            (b : ℝ) ^ j ≤ |rowEval A x i - rowEval A y i|) := by
  classical
  let V : Fin (k + 1) → Fin d → ℝ := fun v => rowEval A (vertexVec v)
  obtain ⟨a, ha, ha'⟩ := uniform_nat_bound
    (fun z : Fin (k + 1) × Fin (k + 1) × Fin d =>
      1 / |V z.1 z.2.2 - V z.2.1 z.2.2|)
  obtain ⟨B, hB, hB'⟩ := uniform_nat_bound
    (fun z : Fin (k + 1) × Fin (k + 1) × Fin d =>
      (a : ℝ) * |V z.1 z.2.2 - V z.2.1 z.2.2|)
  let b := B + 1
  have hb : 2 ≤ b := by dsimp only [b]; omega
  have hb' : (b : ℝ) - 1 = (B : ℝ) := by simp [b]
  refine ⟨a, b, ha, hb, ?_⟩
  intro j x hx y hy
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hy
  have hcalc (i : Fin d) :
      |rowEval A (((a * b ^ j : ℕ) : ℤ) • vertexVec r) i -
       rowEval A (((a * b ^ j : ℕ) : ℤ) • vertexVec s) i| =
        (b : ℝ) ^ j * ((a : ℝ) * |V r i - V s i|) := by
    rw [rowEval_smul, rowEval_smul, ← mul_sub, abs_mul,
      Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _),
      Nat.cast_mul, Nat.cast_pow]
    dsimp only [V]
    ring
  constructor
  · intro i
    rw [hcalc, hb']
    exact mul_le_mul_of_nonneg_left (hB' (r, s, i)) (by positivity)
  · intro hne
    have hrs : r ≠ s := by
      intro h
      subst s
      exact hne rfl
    have hv : V r ≠ V s := fun h => hrs (hsep h)
    obtain ⟨i, hi⟩ : ∃ i, V r i ≠ V s i := by
      by_contra h
      apply hv
      funext i
      exact Classical.byContradiction (fun hh => h ⟨i, hh⟩)
    have hpos : 0 < |V r i - V s i| :=
      abs_pos.mpr (sub_ne_zero.mpr hi)
    have hlarge : 1 ≤ (a : ℝ) * |V r i - V s i| :=
      (div_le_iff₀ hpos).mp (ha' (r, s, i))
    refine ⟨i, ?_⟩
    rw [hcalc]
    exact le_mul_of_one_le_right (by positivity) hlarge

private theorem separated_digit_sums {d k b : ℕ}
    (A : Matrix (Fin d) (Fin k) ℝ) (D : ℕ → Finset (Lat k))
    (hstep : ∀ j : ℕ, ∀ x ∈ D j, ∀ y ∈ D j,
      (∀ i : Fin d, |rowEval A x i - rowEval A y i| ≤
        (b : ℝ) ^ j * ((b : ℝ) - 1)) ∧
      (x ≠ y → ∃ i : Fin d,
        (b : ℝ) ^ j ≤ |rowEval A x i - rowEval A y i|))
    (p : ℕ) (u v : Fin p → Lat k)
    (hu : ∀ j, u j ∈ D j.1) (hv : ∀ j, v j ∈ D j.1) :
    (∀ i : Fin d,
      |∑ j : Fin p, (rowEval A (u j) i - rowEval A (v j) i)| + 1 ≤
        (b : ℝ) ^ p) ∧
    ((∀ i : Fin d,
      |∑ j : Fin p, (rowEval A (u j) i - rowEval A (v j) i)| < 1) →
      u = v) := by
  induction p with
  | zero =>
    constructor
    · intro i
      simp
    · intro _
      funext j
      exact Fin.elim0 j
  | succ p ih =>
    let u' : Fin p → Lat k := fun j => u j.castSucc
    let v' : Fin p → Lat k := fun j => v j.castSucc
    obtain ⟨hbound, hinj⟩ := ih u' v'
      (fun j => hu j.castSucc) (fun j => hv j.castSucc)
    obtain ⟨hlast, hgap⟩ := hstep p
      (u (Fin.last p)) (hu (Fin.last p))
      (v (Fin.last p)) (hv (Fin.last p))
    let X : Fin d → ℝ := fun i =>
      ∑ j : Fin p, (rowEval A (u' j) i - rowEval A (v' j) i)
    let Y : Fin d → ℝ := fun i =>
      rowEval A (u (Fin.last p)) i - rowEval A (v (Fin.last p)) i
    have hx (i : Fin d) : |X i| + 1 ≤ (b : ℝ) ^ p := hbound i
    have hy (i : Fin d) : |Y i| ≤ (b : ℝ) ^ p * ((b : ℝ) - 1) :=
      hlast i
    simp only [Fin.sum_univ_castSucc]
    change (∀ i : Fin d, |X i + Y i| + 1 ≤ (b : ℝ) ^ (p + 1)) ∧
      ((∀ i : Fin d, |X i + Y i| < 1) → u = v)
    constructor
    · intro i
      rw [pow_succ]
      linarith [abs_add_le (X i) (Y i), hx i, hy i]
    · intro h
      have he : u (Fin.last p) = v (Fin.last p) := by
        by_contra hne
        obtain ⟨i, hi⟩ := hgap hne
        change (b : ℝ) ^ p ≤ |Y i| at hi
        have ht := abs_add_le (X i + Y i) (-X i)
        rw [abs_neg, show X i + Y i + -X i = Y i by ring] at ht
        linarith [hx i, h i]
      have he' : u' = v' := by
        apply hinj
        intro i
        have hzero : Y i = 0 := by simp [Y, he]
        have hi := h i
        rw [hzero, add_zero] at hi
        exact hi
      funext j
      exact Fin.lastCases (motive := fun j => u j = v j)
        he (fun i => congrFun he' i) j

private theorem scaled_digit_radius_bound (k a b : ℕ) (hb : 2 ≤ b) (p : ℕ) :
    digitRadius (scaledVertexDigits k a b) p ≤ (2 + a) * b ^ p := by
  have hd (j : ℕ) :
      (scaledVertexDigits k a b j).sup latSupNorm ≤ a * b ^ j := by
    apply Finset.sup_le
    intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    unfold latSupNorm
    apply Finset.sup_le
    intro i _
    rcases vertexVec_entries v i with hi | hi
    · simp [Pi.smul_apply, hi]
    · simp only [Pi.smul_apply, smul_eq_mul, hi, mul_one] <;>
        exact Nat.le_refl (a * b ^ j)
  induction p with
  | zero => simp [digitRadius]
  | succ p ih =>
    rw [digitRadius, Finset.sum_range_succ, ← Nat.add_assoc]
    change digitRadius (scaledVertexDigits k a b) p +
      (scaledVertexDigits k a b p).sup latSupNorm ≤ _
    calc
      _ ≤ (2 + a) * b ^ p + (2 + a) * b ^ p := by
        exact Nat.add_le_add ih
          ((hd p).trans (Nat.mul_le_mul_right _ (by omega)))
      _ = (2 + a) * b ^ p * 2 := by ring
      _ ≤ (2 + a) * b ^ p * b := Nat.mul_le_mul_left _ hb
      _ = (2 + a) * b ^ (p + 1) := by rw [pow_succ, mul_assoc]

private theorem log_nat_div_tendsto :
    Tendsto (fun p : ℕ => Real.log (p : ℝ) / (p : ℝ)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro x hx
    filter_upwards [eventually_ge_atTop 1] with p hp
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    exact hx.trans_le (div_nonneg (Real.log_nonneg hp') (Nat.cast_nonneg _))
  · intro ε hε
    have hhalf : 0 < ε / 2 := by linarith
    have ht := const_div_nat_tendsto (-Real.log (ε / 2))
    have he := (tendsto_order.1 ht).2 (ε / 2) hhalf
    filter_upwards [eventually_ge_atTop 1, he] with p hp h
    have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hlog := Real.log_le_sub_one_of_pos (mul_pos hhalf hp')
    rw [Real.log_mul hhalf.ne' hp'.ne'] at hlog
    rw [div_lt_iff₀ hp'] at h ⊢
    linarith

private theorem loglog_radius_tendsto (R : ℕ → ℕ) (a b : ℕ)
    (hb : 2 ≤ b) (hlo : ∀ p, 2 ≤ R p)
    (hhi : ∀ p, R p ≤ (2 + a) * b ^ p) :
    Tendsto (fun p : ℕ => Real.log (Real.log (R p : ℝ)) / (p : ℝ))
      atTop (𝓝 0) := by
  let C := Real.log (↑(2 + a) : ℝ) + Real.log (b : ℝ)
  have ha' : (1 : ℝ) < (↑(2 + a) : ℝ) := by
    exact_mod_cast (show 1 < 2 + a by omega)
  have hb' : (1 : ℝ) < (b : ℝ) := by
    exact_mod_cast (show 1 < b by omega)
  have hC : 0 < C := add_pos (Real.log_pos ha') (Real.log_pos hb')
  have hR (p : ℕ) : (2 : ℝ) ≤ (R p : ℝ) := by exact_mod_cast hlo p
  have hRpos (p : ℕ) : (1 : ℝ) < (R p : ℝ) := by linarith [hR p]
  have hlower := const_div_nat_tendsto (Real.log (Real.log 2))
  have hupper : Tendsto (fun p : ℕ =>
      (Real.log C + Real.log (p : ℝ)) / (p : ℝ)) atTop (𝓝 0) := by
    simp only [add_div]
    simpa only [add_zero] using
      (const_div_nat_tendsto (Real.log C)).add log_nat_div_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards with p
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
    exact Real.log_le_log (Real.log_pos (by norm_num : (1 : ℝ) < 2))
      (Real.log_le_log (by norm_num) (hR p))
  · filter_upwards [eventually_ge_atTop 1] with p hp
    have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hp0 : (0 : ℝ) < p := by linarith
    have ha0 : (0 : ℝ) < (↑(2 + a) : ℝ) := by linarith
    have hb0 : (0 : ℝ) < b := by linarith
    have hr : (R p : ℝ) ≤ (↑(2 + a) : ℝ) * (b : ℝ) ^ p := by
      exact_mod_cast hhi p
    have hlog := Real.log_le_log (show (0 : ℝ) < R p by linarith [hR p]) hr
    rw [Real.log_mul ha0.ne' (pow_ne_zero p hb0.ne'), Real.log_pow] at hlog
    have hlog' : Real.log (R p : ℝ) ≤ C * (p : ℝ) := by
      dsimp only [C]
      have hmul := mul_le_mul_of_nonneg_left hp' (Real.log_nonneg ha'.le)
      linarith
    have he := Real.log_le_log (Real.log_pos (hRpos p)) hlog'
    rw [Real.log_mul hC.ne' hp0.ne'] at he
    exact div_le_div_of_nonneg_right he hp0.le

/-- Forward injectivity of Theorem 4.2:
if `0, A e_1, ..., A e_k` are pairwise distinct, there exist positive integers `a, b` such that
`D_j = a b^j {0, e_1, ..., e_k}` is admissible and `s ↦ ⌊A s⌋` is injective on `F_p` for all `p`. -/
theorem exists_injective_floorProj_digits {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (A : Matrix (Fin d) (Fin k) ℝ) (hsep : SeparatesVertices A) :
    ∃ a b : ℕ, 1 ≤ a ∧ 2 ≤ b ∧
      AdmissibleDigits k (scaledVertexDigits k a b) ∧
      ∀ p : ℕ, Set.InjOn (floorProj A) (digitSumSet (scaledVertexDigits k a b) p : Set (Lat k)) := by
  classical
  obtain ⟨a, b, ha, hb, hstep⟩ := separated_digit_scales A hsep
  let D := scaledVertexDigits k a b
  have hsum (p : ℕ) :
      Set.InjOn (fun u : Fin p → Lat k => floorProj A (∑ j : Fin p, u j))
        (Fintype.piFinset (fun j : Fin p => D j.1) : Set (Fin p → Lat k)) := by
    intro u hu v hv he
    change u ∈ Fintype.piFinset (fun j : Fin p => D j.1) at hu
    change v ∈ Fintype.piFinset (fun j : Fin p => D j.1) at hv
    rw [Fintype.mem_piFinset] at hu hv
    apply (separated_digit_sums A D hstep p u v hu hv).2
    intro i
    have hfloor :
        ⌊rowEval A (∑ j : Fin p, u j) i⌋ =
          ⌊rowEval A (∑ j : Fin p, v j) i⌋ := congrFun he i
    have hc := floor_close hfloor
    rw [rowEval_sum, rowEval_sum, Finset.sum_apply, Finset.sum_apply] at hc
    rw [Finset.sum_sub_distrib]
    exact hc
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · refine ⟨⟨k + 1, ?_⟩, ?_, ?_, ?_⟩
    · intro j
      unfold scaledVertexDigits
      exact Finset.card_image_le.trans (by simp)
    · intro j r s hrs
      have ha0 : 0 < a := ha
      have hb0 : 0 < b := by omega
      have hc : ((a * b ^ j : ℕ) : ℤ) ≠ 0 := by positivity
      refine ⟨((a * b ^ j : ℕ) : ℤ) • vertexVec s,
        Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩,
        ((a * b ^ j : ℕ) : ℤ) • vertexVec r,
        Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩,
        ((a * b ^ j : ℕ) : ℤ), hc, ?_⟩
      rw [smul_sub]
    · intro p u hu v hv he
      exact hsum p hu hv (congrArg (floorProj A) he)
    · apply loglog_radius_tendsto (digitRadius (scaledVertexDigits k a b)) a b hb
      · intro p
        unfold digitRadius
        omega
      · exact scaled_digit_radius_bound k a b hb
  · intro p x hx y hy he
    change x ∈ digitSumSet D p at hx
    change y ∈ digitSumSet D p at hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    have huv := hsum p hu hv he
    rw [huv]

private theorem colliding_vertices {d k : ℕ}
    (A : Matrix (Fin d) (Fin k) ℝ) (hnotsep : ¬ SeparatesVertices A) :
    ∃ r s : Fin (k + 1), r < s ∧
      rowEval A (vertexVec r) = rowEval A (vertexVec s) := by
  by_contra h
  apply hnotsep
  intro r s he
  rcases lt_trichotomy r s with hrs | hrs | hrs
  · exact False.elim (h ⟨r, s, hrs, he⟩)
  · exact hrs
  · exact False.elim (h ⟨s, r, hrs, he.symm⟩)

private theorem digit_collision_card {d k M : ℕ} (hM : 1 ≤ M)
    (A : Matrix (Fin d) (Fin k) ℝ) (S : Finset (Lat k))
    (hcard : S.card ≤ M)
    (r s : Fin (k + 1)) (hrs : r < s)
    (he : rowEval A (vertexVec r) = rowEval A (vertexVec s))
    (hdiff : ∃ u ∈ S, ∃ v ∈ S, ∃ c : ℤ,
      c ≠ 0 ∧ u - v = c • (vertexVec s - vertexVec r)) :
    (S.image (rowEval A)).card * M ≤ (M - 1) * S.card := by
  classical
  obtain ⟨u, hu, v, hv, c, hc, huv⟩ := hdiff
  have hne : u ≠ v := by
    intro h
    subst v
    rw [sub_self] at huv
    apply hrs.ne
    apply vertexVec_inj
    funext i
    have hi := congrFun huv i
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hi
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hi.symm).resolve_left hc)).symm
  have hsame : rowEval A u = rowEval A v := by
    apply sub_eq_zero.mp
    rw [← rowEval_sub, huv]
    funext i
    rw [rowEval_smul, rowEval_sub, Pi.sub_apply, he]
    simp
  have hlt : (S.image (rowEval A)).card < S.card := by
    apply lt_of_le_of_ne Finset.card_image_le
    intro heq
    have hinj : Set.InjOn (rowEval A) (S : Set (Lat k)) :=
      Finset.card_image_iff.mp heq
    exact hne (hinj hu hv hsame)
  have hmul := Nat.mul_le_mul_right M
    (show (S.image (rowEval A)).card + 1 ≤ S.card from hlt)
  rw [Nat.add_mul, one_mul] at hmul
  have hM' : M - 1 + 1 = M := by omega
  have hprod : (M - 1 + 1) * S.card = M * S.card :=
    congrArg (fun n : ℕ => n * S.card) hM'
  rw [Nat.add_mul, one_mul, Nat.mul_comm M S.card] at hprod
  omega

private theorem digit_image_card_le {d k : ℕ}
    (A : Matrix (Fin d) (Fin k) ℝ) (D : ℕ → Finset (Lat k)) (p : ℕ) :
    ((digitSumSet D p).image (rowEval A)).card ≤
      ∏ j : Fin p, ((D j.1).image (rowEval A)).card := by
  classical
  let T := Fintype.piFinset
    (fun j : Fin p => (D j.1).image (rowEval A))
  have hsub : (digitSumSet D p).image (rowEval A) ⊆
      T.image (fun z : Fin p → (Fin d → ℝ) => ∑ j : Fin p, z j) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    rw [Fintype.mem_piFinset] at hu
    refine Finset.mem_image.mpr ⟨fun j => rowEval A (u j), ?_, ?_⟩
    · unfold T
      rw [Fintype.mem_piFinset]
      intro j
      exact Finset.mem_image.mpr ⟨u j, hu j, rfl⟩
    · exact (rowEval_sum A u).symm
  calc
    _ ≤ (T.image (fun z : Fin p → (Fin d → ℝ) => ∑ j : Fin p, z j)).card :=
      Finset.card_le_card hsub
    _ ≤ T.card := Finset.card_image_le
    _ = _ := by
      unfold T
      rw [Fintype.card_piFinset]

/-- Sharpness collision bound of Theorem 4.2:
if two vertices `0, A e_1, ..., A e_k` have the same image under `A`, then for any digit sequence
with `|D_j| ≤ M` satisfying the vertex-difference condition and unique sums, the image `A(F_p)`
has cardinality at most `(1 - 1/M)^p |F_p|` (written without division). -/
theorem collision_image_card_bound {d k M : ℕ} (hM : 1 ≤ M)
    (A : Matrix (Fin d) (Fin k) ℝ) (hnotsep : ¬ SeparatesVertices A)
    (D : ℕ → Finset (Lat k)) (hcard : ∀ j, (D j).card ≤ M)
    (hdiff : ∀ j : ℕ, ∀ r s : Fin (k + 1), r < s →
      ∃ u ∈ D j, ∃ v ∈ D j, ∃ c : ℤ, c ≠ 0 ∧ u - v = c • (vertexVec s - vertexVec r))
    (huniq : ∀ p : ℕ, Set.InjOn (fun u : Fin p → Lat k => ∑ j : Fin p, u j)
      (Fintype.piFinset fun j : Fin p => D j.1 : Set (Fin p → Lat k)))
    (p : ℕ) :
    let linA : Lat k → (Fin d → ℝ) := fun s r => ∑ j : Fin k, A r j * (s j : ℝ)
    ((digitSumSet D p).image linA).card * M ^ p ≤ (M - 1) ^ p * (digitSumSet D p).card := by
  classical
  change ((digitSumSet D p).image (rowEval A)).card * M ^ p ≤
    (M - 1) ^ p * (digitSumSet D p).card
  obtain ⟨r, s, hrs, he⟩ := colliding_vertices A hnotsep
  have hsingle (j : ℕ) :
      ((D j).image (rowEval A)).card * M ≤ (M - 1) * (D j).card :=
    digit_collision_card hM A (D j) (hcard j) r s hrs he (hdiff j r s hrs)
  have hsize : (digitSumSet D p).card = ∏ j : Fin p, (D j.1).card := by
    unfold digitSumSet
    rw [Finset.card_image_of_injOn (huniq p), Fintype.card_piFinset]
  calc
    _ ≤ (∏ j : Fin p, ((D j.1).image (rowEval A)).card) * M ^ p :=
      Nat.mul_le_mul_right _ (digit_image_card_le A D p)
    _ = ∏ j : Fin p, (((D j.1).image (rowEval A)).card * M) := by
      rw [Finset.prod_mul_distrib]
      simp
    _ ≤ ∏ j : Fin p, ((M - 1) * (D j.1).card) := by
      exact Finset.prod_le_prod (fun j _ => hsingle j.1)
    _ = (M - 1) ^ p * (digitSumSet D p).card := by
      rw [Finset.prod_mul_distrib, hsize]
      simp

end SimplexParity
end
