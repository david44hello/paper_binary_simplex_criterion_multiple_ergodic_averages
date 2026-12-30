-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.CarryEncode
public import Mathlib.Order.LiminfLimsup

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory Finset BigOperators
namespace SimplexParity

/-- Asymptotic tail oscillation `limsup a - liminf a` of a bounded real sequence `a : ℕ → ℝ`. -/
def tailOsc (a : ℕ → ℝ) : ℝ :=
  Filter.limsup a atTop - Filter.liminf a atTop

private def upperTails (a : ℕ → ℝ) : Set ℝ :=
  {t | ∀ᶠ n in atTop, a n ≤ t}

private def lowerTails (a : ℕ → ℝ) : Set ℝ :=
  {t | ∀ᶠ n in atTop, t ≤ a n}

private theorem upperTails_nonempty {a : ℕ → ℝ} {M : ℝ}
    (ha : ∀ n, |a n| ≤ M) : (upperTails a).Nonempty := by
  refine ⟨M, ?_⟩
  change ∀ᶠ n in atTop, a n ≤ M
  exact Filter.Eventually.of_forall fun n => (abs_le.mp (ha n)).2

private theorem lowerTails_nonempty {a : ℕ → ℝ} {M : ℝ}
    (ha : ∀ n, |a n| ≤ M) : (lowerTails a).Nonempty := by
  refine ⟨-M, ?_⟩
  change ∀ᶠ n in atTop, -M ≤ a n
  exact Filter.Eventually.of_forall fun n => (abs_le.mp (ha n)).1

private theorem seq_limsup_le {a : ℕ → ℝ} {M t : ℝ}
    (ha : ∀ n, |a n| ≤ M) (ht : ∀ᶠ n in atTop, a n ≤ t) :
    Filter.limsup a atTop ≤ t := by
  change sInf (upperTails a) ≤ t
  refine csInf_le ?_ (show t ∈ upperTails a from ht)
  refine ⟨-M, ?_⟩
  intro u hu
  change ∀ᶠ n in atTop, a n ≤ u at hu
  obtain ⟨n, hn⟩ := hu.exists
  exact (abs_le.mp (ha n)).1.trans hn

private theorem seq_le_liminf {a : ℕ → ℝ} {M t : ℝ}
    (ha : ∀ n, |a n| ≤ M) (ht : ∀ᶠ n in atTop, t ≤ a n) :
    t ≤ Filter.liminf a atTop := by
  change t ≤ sSup (lowerTails a)
  refine le_csSup ?_ (show t ∈ lowerTails a from ht)
  refine ⟨M, ?_⟩
  intro u hu
  change ∀ᶠ n in atTop, u ≤ a n at hu
  obtain ⟨n, hn⟩ := hu.exists
  exact hn.trans (abs_le.mp (ha n)).2

/-- A bounded real sequence converges iff its tail oscillation is zero. -/
theorem tendsto_iff_tailOsc_eq_zero {a : ℕ → ℝ} {M : ℝ} (hbdd : ∀ n, |a n| ≤ M) :
    (∃ L : ℝ, Tendsto a atTop (𝓝 L)) ↔ tailOsc a = 0 := by
  constructor
  · rintro ⟨L, hL⟩
    unfold tailOsc
    rw [hL.limsup_eq, hL.liminf_eq, sub_self]
  · intro h
    have heq : Filter.limsup a atTop = Filter.liminf a atTop :=
      sub_eq_zero.mp h
    refine ⟨Filter.liminf a atTop, tendsto_order.2 ⟨?_, ?_⟩⟩
    · intro t ht
      by_contra hn
      apply (not_le_of_gt ht)
      change sSup (lowerTails a) ≤ t
      refine csSup_le (lowerTails_nonempty hbdd) ?_
      intro u hu
      change ∀ᶠ n in atTop, u ≤ a n at hu
      apply le_of_not_gt
      intro htu
      exact hn (hu.mono fun n hnu => lt_of_lt_of_le htu hnu)
    · intro t ht
      rw [← heq] at ht
      by_contra hn
      apply (not_le_of_gt ht)
      change t ≤ sInf (upperTails a)
      refine le_csInf (upperTails_nonempty hbdd) ?_
      intro u hu
      change ∀ᶠ n in atTop, a n ≤ u at hu
      apply le_of_not_gt
      intro hut
      exact hn (hu.mono fun n hnu => lt_of_le_of_lt hnu hut)

private theorem tailOsc_sub_le_of_eventually {a b : ℕ → ℝ} {M c : ℝ}
    (ha : ∀ n, |a n| ≤ M) (hb : ∀ n, |b n| ≤ M)
    (hc : ∀ᶠ n in atTop, |a n - b n| ≤ c) :
    tailOsc a - tailOsc b ≤ 2 * c := by
  have hu : Filter.limsup a atTop - c ≤ Filter.limsup b atTop := by
    change Filter.limsup a atTop - c ≤ sInf (upperTails b)
    refine le_csInf (upperTails_nonempty hb) ?_
    intro t ht
    change ∀ᶠ n in atTop, b n ≤ t at ht
    apply sub_le_iff_le_add.mpr
    apply seq_limsup_le ha
    exact (hc.and ht).mono fun n hn => by
      have h := (abs_le.mp hn.1).2
      linarith [hn.2]
  have hl : Filter.liminf b atTop ≤ Filter.liminf a atTop + c := by
    change sSup (lowerTails b) ≤ Filter.liminf a atTop + c
    refine csSup_le (lowerTails_nonempty hb) ?_
    intro t ht
    change ∀ᶠ n in atTop, t ≤ b n at ht
    apply sub_le_iff_le_add.mp
    apply seq_le_liminf ha
    exact (hc.and ht).mono fun n hn => by
      have h := (abs_le.mp hn.1).1
      linarith [hn.2]
  unfold tailOsc
  linarith

/-- Stability of tail oscillation under perturbation:
`|tailOsc a - tailOsc b| ≤ 2 * limsup (fun n => |a n - b n|) atTop` for bounded sequences. -/
theorem abs_tailOsc_sub_le {a b : ℕ → ℝ} {M : ℝ}
    (ha : ∀ n, |a n| ≤ M) (hb : ∀ n, |b n| ≤ M) :
    |tailOsc a - tailOsc b| ≤ 2 * Filter.limsup (fun n => |a n - b n|) atTop := by
  let d : ℕ → ℝ := fun n => |a n - b n|
  have hd : ∀ n, |d n| ≤ M + M := by
    intro n
    dsimp only [d]
    rw [abs_abs, sub_eq_add_neg]
    refine (abs_add_le _ _).trans (add_le_add (ha n) ?_)
    rw [abs_neg]
    exact hb n
  have hhalf : |tailOsc a - tailOsc b| / 2 ≤ Filter.limsup d atTop := by
    change |tailOsc a - tailOsc b| / 2 ≤ sInf (upperTails d)
    refine le_csInf (upperTails_nonempty hd) ?_
    intro c hc
    change ∀ᶠ n in atTop, |a n - b n| ≤ c at hc
    have hc' : ∀ᶠ n in atTop, |b n - a n| ≤ c :=
      hc.mono fun n hn => by
        rw [abs_sub_comm]
        exact hn
    have h₁ := tailOsc_sub_le_of_eventually ha hb hc
    have h₂ := tailOsc_sub_le_of_eventually hb ha hc'
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  change |tailOsc a - tailOsc b| ≤ 2 * Filter.limsup d atTop
  linarith

private theorem prod_sub_bound {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1) :
    |∏ i ∈ s, u i| ≤ 1 ∧
      |(∏ i ∈ s, u i) - ∏ i ∈ s, v i| ≤ ∑ i ∈ s, |u i - v i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    constructor
    · rw [abs_mul]
      simpa only [one_mul] using
        mul_le_mul (hu i) ih.1 (abs_nonneg _) zero_le_one
    · have heq :
          u i * (∏ j ∈ s, u j) - v i * (∏ j ∈ s, v j) =
            (u i - v i) * (∏ j ∈ s, u j) +
              v i * ((∏ j ∈ s, u j) - ∏ j ∈ s, v j) := by ring
      rw [heq]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left ih.1 (abs_nonneg (u i - v i))
      · rw [abs_mul]
        refine le_trans (mul_le_mul_of_nonneg_right (hv i) (abs_nonneg _)) ?_
        rw [one_mul]
        exact ih.2

/-- Product telescoping bound for `multiAvg` with `[-1, 1]`-valued observations (Section 5):
`|multiAvg S f N x - multiAvg S g N x| ≤ ∑ j, (1 / N) ∑_{n=1}^N |f j (S_j^n x) - g j (S_j^n x)|`. -/
theorem abs_multiAvg_sub_le {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (f g : Fin k → X → ℝ)
    (hf : ∀ j x, |f j x| ≤ 1) (hg : ∀ j x, |g j x| ≤ 1) (N : ℕ) (x : X) :
    |multiAvg S f N x - multiAvg S g N x| ≤
      ∑ j : Fin k, (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, |f j ((S j)^[n] x) - g j ((S j)^[n] x)| := by
  have hN : (0 : ℝ) ≤ 1 / (N : ℝ) :=
    div_nonneg zero_le_one (Nat.cast_nonneg N)
  unfold multiAvg
  rw [← mul_sub, abs_mul, abs_of_nonneg hN, ← Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hN
  rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro n _
  exact (prod_sub_bound Finset.univ
    (fun j : Fin k => f j ((S j)^[n] x))
    (fun j : Fin k => g j ((S j)^[n] x))
    (fun j => hf j _) (fun j => hg j _)).2

/-- Two distinct unused sum-2 residue vectors in `Counter k` for `k ≥ 2` (Section 5, Theorem 5.1):
besides `resVec k 2`, there exist two distinct `r₁ ≠ r₂` in `Counter k` with coordinate sum `2`,
both distinct from `resVec k 2`. -/
theorem exists_two_unused_sum_two_residues {k : ℕ} (hk : 2 ≤ k) :
    ∃ r₁ r₂ : Counter k,
      r₁ ≠ r₂ ∧ r₁ ≠ resVec k 2 ∧ r₂ ≠ resVec k 2 ∧
      (∑ j : Fin k, (r₁ j).1) = 2 ∧ (∑ j : Fin k, (r₂ j).1) = 2 := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have h' : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let r₁ : Counter k := fun j =>
    ⟨if j = i₁ then 2 else 0, by split_ifs <;> omega⟩
  let r₂ : Counter k := fun j =>
    ⟨(if j = i₀ then 1 else 0) + (if j = i₁ then 1 else 0),
      by split_ifs <;> omega⟩
  have h₁ : (r₁ i₀).val = 0 := by simp [r₁, hne]
  have h₂ : (r₂ i₀).val = 1 := by simp [r₂, hne]
  have h₃ : (resVec k 2 i₀).val = 2 := by
    have ht : 2 < k + 1 := by omega
    simp only [resVec, i₀, Nat.zero_mul, Nat.sub_zero, dif_pos ht]
  refine ⟨r₁, r₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [h, h₂] at h₁
    omega
  · intro h
    rw [h, h₃] at h₁
    omega
  · intro h
    rw [h, h₃] at h₂
    omega
  · simp [r₁]
  · simp [r₂, Finset.sum_add_distrib]

private def packSite {k : ℕ} (a : Fin k → ℕ) (r : Counter k) : Fin k → ℕ :=
  fun j => (k + 1) * a j + (r j).val

private theorem packSite_exists {k : ℕ} (i : Fin k → ℕ) :
    ∃ a : Fin k → ℕ, ∃ r : Counter k, packSite a r = i := by
  refine ⟨fun j => i j / (k + 1),
    fun j => ⟨i j % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩, ?_⟩
  funext j
  change (k + 1) * (i j / (k + 1)) + i j % (k + 1) = i j
  rw [Nat.add_comm, Nat.mod_add_div]

private theorem packSite_injective {k : ℕ} (r : Counter k) :
    Function.Injective (fun a : Fin k → ℕ => packSite a r) := by
  intro a b h
  funext j
  have he : (k + 1) * a j + (r j).val =
      (k + 1) * b j + (r j).val := congrFun h j
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) (Nat.add_right_cancel he)

private theorem counter_update_zero {k : ℕ} (c : Counter k) (j : Fin k)
    (hc : c j = 0) : Function.update c j 0 = c := by
  funext i
  by_cases hi : i = j
  · subst i
    rw [Function.update_self]
    exact hc.symm
  · simp [Function.update_of_ne hi]

private theorem counter_update_twice {k : ℕ} (c : Counter k) (j : Fin k)
    (u v : Fin (k + 1)) :
    Function.update (Function.update c j u) j v = Function.update c j v := by
  funext i
  by_cases hi : i = j
  · subst i
    simp
  · simp [Function.update_of_ne hi]

private theorem carry_small {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (j : Fin k) (n : ℕ) (hn : n < k + 1)
    (x : X) (c : Counter k) (hc : c j = 0) :
    ((carryEquiv S j : Equiv.Perm (X × Counter k)) ^ n) (x, c) =
      (x, Function.update c j (⟨n, hn⟩ : Fin (k + 1))) := by
  induction n with
  | zero =>
    rw [pow_zero]
    change (x, c) = (x, Function.update c j (0 : Fin (k + 1)))
    rw [counter_update_zero c j hc]
  | succ n ih =>
    rw [pow_succ']
    change carryFun S j
      (((carryEquiv S j : Equiv.Perm (X × Counter k)) ^ n) (x, c)) = _
    rw [ih (by omega)]
    simp only [carryFun, Function.update_self, dif_pos hn, counter_update_twice]

private theorem carry_block {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (j : Fin k)
    (x : X) (c : Counter k) (hc : c j = 0) :
    ((carryEquiv S j : Equiv.Perm (X × Counter k)) ^ (k + 1)) (x, c) =
      (S j x, c) := by
  rw [pow_succ']
  change carryFun S j
    (((carryEquiv S j : Equiv.Perm (X × Counter k)) ^ k) (x, c)) = _
  rw [carry_small S j k (Nat.lt_succ_self k) x c hc]
  simp only [carryFun, Function.update_self, dif_neg (lt_irrefl (k + 1)),
    counter_update_twice]
  change (S j x, Function.update c j (0 : Fin (k + 1))) = (S j x, c)
  rw [counter_update_zero c j hc]

private theorem carry_packed_step {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (j : Fin k) (a : ℕ) (r : Fin (k + 1))
    (x : X) (c : Counter k) (hc : c j = 0) :
    ((carryEquiv S j : Equiv.Perm (X × Counter k)) ^
      (((k + 1) * a + r.val : ℕ) : ℤ)) (x, c) =
        (((S j : Equiv.Perm X) ^ a) x, Function.update c j r) := by
  let P : Equiv.Perm (X × Counter k) :=
    (carryEquiv S j : Equiv.Perm (X × Counter k))
  have hblock (y : X) : (P ^ (k + 1)) (y, c) = (S j y, c) :=
    carry_block S j y c hc
  have hmain : (P ^ ((k + 1) * a)) (x, c) =
      (((S j : Equiv.Perm X) ^ a) x, c) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.mul_succ, Nat.add_comm ((k + 1) * a), pow_add,
        pow_succ' (S j : Equiv.Perm X) a]
      change (P ^ (k + 1)) ((P ^ ((k + 1) * a)) (x, c)) = _
      rw [ih, hblock] <;> rfl
  rw [zpow_natCast, Nat.add_comm ((k + 1) * a), pow_add]
  change (P ^ r.val) ((P ^ ((k + 1) * a)) (x, c)) = _
  rw [hmain]
  exact carry_small S j r.val r.isLt _ c hc

private def basePoint {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (a : Fin k → ℕ) (x : X) : X :=
  (List.finRange k).foldl
    (fun y j => ((S j : Equiv.Perm X) ^ (a j)) y) x

private theorem carry_packed_fold {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (a : Fin k → ℕ) (r : Counter k)
    (js : List (Fin k)) :
    js.Nodup →
      ∀ (x : X) (c : Counter k), (∀ j ∈ js, c j = 0) →
        js.foldl (fun p j =>
          ((carryEquiv S j : Equiv.Perm (X × Counter k)) ^
            (packSite a r j : ℤ)) p) (x, c) =
          (js.foldl (fun y j => ((S j : Equiv.Perm X) ^ (a j)) y) x,
            fun i => if i ∈ js then r i else c i) := by
  induction js with
  | nil =>
    intro _ x c _
    simp
  | cons j js ih =>
    intro hn x c hc
    obtain ⟨hj, hjs⟩ := List.nodup_cons.mp hn
    have hcj : c j = 0 := hc j (by simp)
    have hc' : ∀ i ∈ js, Function.update c j (r j) i = 0 := by
      intro i hi
      have hij : i ≠ j := by
        intro h
        subst i
        exact hj hi
      rw [Function.update_of_ne hij]
      exact hc i (by simp [hi])
    have hstep :
        ((carryEquiv S j : Equiv.Perm (X × Counter k)) ^
          (packSite a r j : ℤ)) (x, c) =
          (((S j : Equiv.Perm X) ^ (a j)) x, Function.update c j (r j)) :=
      carry_packed_step S j (a j) (r j) x c hcj
    simp only [List.foldl_cons]
    rw [hstep, ih hjs _ _ hc']
    apply Prod.ext
    · rfl
    · funext i
      by_cases hi : i = j
      · subst i
        simp [hj]
      · simp [hi, Function.update_of_ne hi]

private theorem finRange_distinct (k : ℕ) : (List.finRange k).Nodup := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.finRange_succ, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨i, _, hi⟩ := List.mem_map.mp h
      exact Fin.succ_ne_zero i hi
    · apply ih.map
      intro i j h
      apply Fin.ext
      exact Nat.succ.inj (congrArg Fin.val h)

private def carrySite {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (x : X) (i : Fin k → ℕ) : X × Counter k :=
  actZ (carryEquiv S) (fun j => (i j : ℤ)) (x, 0)

private theorem carrySite_pack {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (x : X) (a : Fin k → ℕ) (r : Counter k) :
    carrySite S x (packSite a r) = (basePoint S a x, r) := by
  unfold carrySite actZ basePoint
  simpa only [List.mem_finRange, if_true] using
    (carry_packed_fold S a r (List.finRange k) (finRange_distinct k) x 0
      (by intro j _; rfl))

private theorem mem_simplexSet_iff {k l : ℕ} (i : Fin k → ℕ) :
    i ∈ simplexSet k l ↔ (∑ j : Fin k, i j) + k ≤ l := by
  rw [simplexSet, Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [Fintype.mem_piFinset]
  intro j
  apply Finset.mem_range.mpr
  have hj : i j ≤ ∑ t : Fin k, i t :=
    Finset.single_le_sum (fun t _ => Nat.zero_le (i t)) (Finset.mem_univ j)
  omega

private def packedBases (k l : ℕ) : Finset (Fin k → ℕ) :=
  (simplexSet k l).filter
    (fun a => (k + 1) * (∑ j : Fin k, a j) + 2 + k ≤ l)

private theorem mem_packedBases_iff {k l : ℕ}
    (a : Fin k → ℕ) (r : Counter k)
    (hs : (∑ j : Fin k, (r j).val) = 2) :
    a ∈ packedBases k l ↔ packSite a r ∈ simplexSet k l := by
  simp only [packedBases, Finset.mem_filter, mem_simplexSet_iff, packSite,
    Finset.sum_add_distrib, ← Finset.mul_sum, hs]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [Nat.add_mul, one_mul] at h
  omega

private theorem carry_residue_sum {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (x : X) (e : X → Bit) (l : ℕ)
    (r : Counter k) (hs : (∑ j : Fin k, (r j).val) = 2) :
    (∑ i ∈ simplexSet k l,
      if (carrySite S x i).2 = r then e (carrySite S x i).1 else 0) =
        ∑ a ∈ packedBases k l, e (basePoint S a x) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun a _ => packSite a r) ?_ ?_ ?_ ?_
  · intro a ha
    apply Finset.mem_filter.mpr
    refine ⟨(mem_packedBases_iff a r hs).mp ha, ?_⟩
    rw [carrySite_pack]
  · intro a _ b _ hab
    exact packSite_injective r hab
  · intro i hi
    obtain ⟨hi, hir⟩ := Finset.mem_filter.mp hi
    obtain ⟨a, s, hpack⟩ := packSite_exists i
    have hsr : s = r := by
      rw [← hpack, carrySite_pack] at hir
      exact hir
    subst s
    refine ⟨a, ?_, hpack⟩
    apply (mem_packedBases_iff a r hs).mpr
    rw [hpack]
    exact hi
  · intro a _
    rw [carrySite_pack]

/-- Exact cancellation of paired extra bits on two distinct sum-2 residues (Section 5, Theorem 5.1):
adding the same bit `e (actZ S a x)` to `carryObs` at both `r₁` and `r₂` (both of coordinate sum `2`,
distinct from `resVec k 2`) leaves `simplexParity k l` identically unchanged at zero initial counters
for every `l : ℕ`. -/
theorem paired_extra_bits_cancel {k : ℕ} (hk : 2 ≤ k) (sys : CommSystem k)
    (f : Fin k → sys.X → Bit) (e : sys.X → Bit)
    (r₁ r₂ : Counter k) (hrne : r₁ ≠ r₂)
    (hr₁ : r₁ ≠ resVec k 2) (hr₂ : r₂ ≠ resVec k 2)
    (hsum₁ : (∑ j : Fin k, (r₁ j).1) = 2) (hsum₂ : (∑ j : Fin k, (r₂ j).1) = 2)
    (x : sys.X) (l : ℕ) :
    let obs' : sys.X × Counter k → Bit := fun p =>
      carryObs sys.S f p + (if p.2 = r₁ ∨ p.2 = r₂ then e p.1 else 0)
    simplexParity k l (orbitArray (carryEquiv sys.S) obs' (x, 0)) =
      simplexParity k l (orbitArray (carryEquiv sys.S) (carryObs sys.S f) (x, 0)) := by
  let p : (Fin k → ℕ) → sys.X × Counter k := carrySite sys.S x
  let d : Counter k → (Fin k → ℕ) → Bit :=
    fun r i => if (p i).2 = r then e (p i).1 else 0
  have heq : (∑ i ∈ simplexSet k l, d r₁ i) =
      ∑ i ∈ simplexSet k l, d r₂ i :=
    (carry_residue_sum sys.S x e l r₁ hsum₁).trans
      (carry_residue_sum sys.S x e l r₂ hsum₂).symm
  have hsplit (i : Fin k → ℕ) :
      (if (p i).2 = r₁ ∨ (p i).2 = r₂ then e (p i).1 else 0) =
        d r₁ i + d r₂ i := by
    by_cases h : (p i).2 = r₁
    · simp [d, h, hrne]
    · simp [d, h]
  change (∑ i ∈ simplexSet k l,
      (carryObs sys.S f (p i) +
        (if (p i).2 = r₁ ∨ (p i).2 = r₂ then e (p i).1 else 0))) =
      ∑ i ∈ simplexSet k l, carryObs sys.S f (p i)
  simp only [hsplit, Finset.sum_add_distrib, heq, Bit.add_self, add_zero]

end SimplexParity
end
